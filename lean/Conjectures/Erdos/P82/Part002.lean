import Conjectures.Erdos.P82.Part001

section SourceMatrix82Prob
namespace Bounty.Regular82.Matrix82
open Finset Real
open scoped Classical
noncomputable section
variable {ι : Type} [Fintype ι]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exp_diff (s : ℝ) :
    av (fun b : Coin => exp ((diff b : ℝ) * s)) ≤ exp (s^2/2) := by
  have h : av (fun b : Coin => exp ((diff b : ℝ) * s)) = (1 + cosh s)/2 := by
    simp [av, Fintype.sum_prod_type, diff, cosh_eq]
    ring
  rw [h]
  linarith [cosh_le_exp_half_sq s, add_one_le_exp (s^2/2), sq_nonneg s]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem projection_exp (x : ι → ℝ) (s : ℝ) :
    av (fun a : Col ι => exp (s * value x a)) ≤ exp (s^2/2 * ∑ i, (x i)^2) := by
  have hh (a : Col ι) : exp (s * value x a) = ∏ i, exp ((diff (a i) : ℝ) * (s * x i)) := by
    rw [value, mul_sum, exp_sum]
    exact prod_congr rfl fun i _ => by rw [mul_left_comm]
  simp_rw [hh]
  rw [av_prod (fun i b => exp ((diff b : ℝ) * (s*x i)))]
  calc
    _ ≤ ∏ i, exp ((s*x i)^2 / 2) := by
      exact prod_le_prod₀ (by intro i _; unfold av; positivity) (fun i _ => exp_diff _)
    _ = _ := by
      rw [← exp_sum, mul_sum]
      congr 1
      exact sum_congr rfl fun i _ => by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def gauss (z : ℤ) := exp (-((z:ℝ)^2)/32)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem gauss_summable : Summable gauss := by
  have h : Summable (fun n : ℕ => exp (-((n:ℝ)^2)/32)) := by
    refine (Real.summable_exp_nat_mul_iff.mpr
      (show (-1/32:ℝ) < 0 by norm_num)).of_nonneg_of_le (fun _ => by positivity) fun n => ?_
    rw [exp_le_exp]
    have hn : (n:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide) n
    linarith
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa [gauss] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def momentConstant := exp (1/16) * ∑' z : ℤ, gauss z
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem momentConstant_nonneg : 0 ≤ momentConstant :=
  mul_nonneg (exp_pos _).le (tsum_nonneg fun _ => (exp_pos _).le)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem round_exp (t : ℝ) (S : Finset ℤ) (h : round t ∈ S) :
    exp (t^2/16) ≤ exp (1/16) * ∑ z ∈ S, exp (-((z:ℝ)^2)/16) * exp ((z/8:ℝ) * t) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (single_le_sum
    (f := fun z : ℤ => exp (-((z:ℝ)^2)/16) * exp ((z/8:ℝ) * t))
    (fun _ _ => by positivity) h) (exp_pos _).le)
  rw [← exp_add, ← exp_add, exp_le_exp]
  have ha := pow_le_pow_left₀ (abs_nonneg _) (abs_sub_round t) 2
  rw [sq_abs] at ha
  nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem projection_square_exp (x : ι → ℝ) (hx : ∑ i, (x i)^2 ≤ 4) :
    av (fun a : Col ι => exp ((value x a)^2/16)) ≤ momentConstant := by
  let S := univ.image (fun a : Col ι => round (value x a))
  have h (a : Col ι) : round (value x a) ∈ S := mem_image_of_mem _ (mem_univ a)
  refine (av_le (fun a => round_exp (value x a) S (h a))).trans ?_
  rw [av_mul, av_sum (f := fun (z : ℤ) (a : Col ι) =>
    exp (-((z:ℝ)^2)/16) * exp ((z/8:ℝ) * value x a)), momentConstant]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  refine (sum_le_sum (g := gauss) ?_).trans
    (gauss_summable.sum_le_tsum _ fun _ _ => (exp_pos _).le)
  intro z _
  rw [av_mul]
  refine (mul_le_mul_of_nonneg_left (projection_exp x _) (exp_pos _).le).trans ?_
  rw [← exp_add, gauss, exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left hx (sq_nonneg (z:ℝ))]
end
end Bounty.Regular82.Matrix82
namespace Bounty.Regular82.Matrix82
open Finset Real
open scoped Classical
noncomputable section
variable {ι κ : Type} [Fintype ι] [Fintype κ]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem test_product (g : Col ι → ℝ) (hg : ∀ a, 0 ≤ g a) {b : ℝ}
    (hb : av g ≤ exp b) (κ : Type) [Fintype κ] :
    av (fun Y : κ → Col ι => ∏ j, g (Y j)) ≤ exp (Fintype.card κ * b) := by
  rw [av_prod (fun _ : κ => g), prod_const, card_univ, exp_nat_mul]
  have hv : 0 ≤ av g := div_nonneg (sum_nonneg (fun a _ => hg a)) (by positivity)
  exact pow_le_pow_left₀ hv hb _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def lowerTest (x : ι → ℝ) (Y : κ → Col ι) : ℝ :=
  if (∀ i, |x i| ≤ 1/2) ∧ 1/256 ≤ ∑ i, (x i)^2 then
    exp ((Fintype.card κ:ℝ)/10000) * ∏ j, exp (-(td (value x (Y j)))^2)
  else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowerTest_nonneg (x : ι → ℝ) (Y : κ → Col ι) : 0 ≤ lowerTest x Y := by
  unfold lowerTest
  split <;> positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowerTest_av (x : ι → ℝ) :
    av (fun Y : κ → Col ι => lowerTest x Y) ≤ exp (-(Fintype.card κ:ℝ)/10000) := by
  by_cases h : (∀ i, |x i| ≤ 1/2) ∧ 1/256 ≤ ∑ i, (x i)^2
  · simp only [lowerTest, ite_eq_left h]
    rw [av_mul]
    refine (mul_le_mul_of_nonneg_left (test_product _ (fun _ => (exp_pos _).le)
      (small_ball x h.1 h.2) κ) (exp_pos _).le).trans_eq ?_
    rw [← exp_add]
    congr 1
    ring
  · simp only [lowerTest, ite_eq_right h, av_const]
    positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowerTest_bound (x : ι → ℝ) (Y : κ → Col ι) (ht : lowerTest x Y < 1)
    (hx : ∀ i, |x i| ≤ 1/2) (hl : 1/256 ≤ ∑ i, (x i)^2) :
    (Fintype.card κ:ℝ)/10000 ≤ ∑ j, (td (form (entry Y) x j))^2 := by
  rw [lowerTest, ite_eq_left ⟨hx,hl⟩, ← exp_sum, sum_neg_distrib, ← exp_add,
      exp_lt_one_iff] at ht
  change _ ≤ ∑ j, (td (value x (Y j)))^2
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def upperTest (b : ℝ) (x : ι → ℝ) (Y : κ → Col ι) : ℝ :=
  if ∑ i, (x i)^2 ≤ 1 then
    exp (-((momentConstant + 1) * exp (-b) * Fintype.card κ)) *
      ∏ j, (1 + exp (-b) * exp ((value x (Y j))^2/16))
  else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem upperTest_nonneg (b : ℝ) (x : ι → ℝ) (Y : κ → Col ι) :
    0 ≤ upperTest b x Y := by
  unfold upperTest
  split <;> positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem upperTest_av (b : ℝ) (x : ι → ℝ) :
    av (fun Y : κ → Col ι => upperTest b x Y) ≤ exp (-(exp (-b)*Fintype.card κ)) := by
  by_cases h : ∑ i, (x i)^2 ≤ 1
  · simp only [upperTest, ite_eq_left h]
    rw [av_mul]
    have ha : av (fun a : Col ι => 1 + exp (-b) * exp ((value x a)^2/16))
        ≤ exp (exp (-b)*momentConstant) := by
      rw [av_add, av_const, av_mul, add_comm]
      refine (add_le_add (mul_le_mul_of_nonneg_left
        (projection_square_exp x (by linarith)) (exp_pos _).le) le_rfl).trans (add_one_le_exp _)
    refine (mul_le_mul_of_nonneg_left (test_product _ (fun _ => by positivity)
      ha κ) (exp_pos _).le).trans_eq ?_
    rw [← exp_add]
    congr 1
    ring
  · simp only [upperTest, ite_eq_right h, av_const]
    positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem upperTest_bound (b : ℝ) (x : ι → ℝ) (Y : κ → Col ι) (ht : upperTest b x Y < 1)
    (hx : ∑ i, (x i)^2 ≤ 1) (S : Finset κ) :
    ∑ j ∈ S, (form (entry Y) x j)^2 ≤
      16 * ((momentConstant + 1) * exp (-b) * Fintype.card κ + b*S.card) := by
  let g := fun j => 1 + exp (-b) * exp ((value x (Y j))^2/16)
  have h : exp (∑ j ∈ S, (-b + (value x (Y j))^2/16)) ≤ ∏ j, g j := by
    rw [exp_sum]
    refine le_trans (b := ∏ j ∈ S, g j) (prod_le_prod₀ (fun _ _ => (exp_pos _).le)
      (fun j _ => ?_)) ?_
    · dsimp [g]
      rw [exp_add]
      linarith
    · exact prod_le_prod_of_subset_of_one_le₀ (subset_univ S)
        (fun _ _ => by unfold g; positivity) (fun j _ _ =>
          le_add_of_nonneg_right (by positivity))
  rw [upperTest, ite_eq_left hx] at ht
  have hs := (mul_le_mul_of_nonneg_left h
    (exp_pos (-((momentConstant + 1) * exp (-b) * Fintype.card κ))).le).trans_lt ht
  rw [← exp_add, exp_lt_one_iff, sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_div] at hs
  change ∑ j ∈ S, (value x (Y j))^2 ≤ _
  linarith
end
end Bounty.Regular82.Matrix82
namespace Bounty.Regular82.Matrix82
open Finset Real
open scoped Classical
noncomputable section
variable {ι κ : Type} [Fintype ι] [Fintype κ]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def score (b : ℝ) (Y : κ → Col ι) :=
  ∑ y : Grid ι, (lowerTest (point y) Y + upperTest 0 (point y) Y + upperTest b (point y) Y)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def errorRate (t q : ℕ) (b : ℝ) : ℝ :=
  (2 * (100000 * (t:ℝ) + 1 + 1))^t *
    (exp (-(q:ℝ)/10000) + exp (-(q:ℝ)) + exp (-(exp (-b)*q)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem point_nonneg (b : ℝ) (x : ι → ℝ) (Y : κ → Col ι) :
    0 ≤ lowerTest x Y + upperTest 0 x Y + upperTest b x Y :=
  /- term -/ add_nonneg (add_nonneg (lowerTest_nonneg x Y) (upperTest_nonneg _ x Y))
    (upperTest_nonneg _ x Y)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem score_nonneg (b : ℝ) (Y : κ → Col ι) : 0 ≤ score b Y :=
  sum_nonneg fun y _ => point_nonneg b (point y) Y
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem score_av (b : ℝ) :
    av (fun Y : κ → Col ι => score b Y) ≤ errorRate (Fintype.card ι) (Fintype.card κ) b := by
  let K : ℝ := exp (-(Fintype.card κ:ℝ)/10000) + exp (-(Fintype.card κ:ℝ)) +
    exp (-(exp (-b)*Fintype.card κ))
  unfold score
  rw [av_sum (f := fun y (Y : κ → Col ι) =>
    lowerTest (point y) Y + upperTest 0 (point y) Y + upperTest b (point y) Y)]
  refine le_trans (b := ∑ _ : Grid ι, K) (sum_le_sum fun y _ => ?_) ?_
  · rw [av_add, av_add]
    have h₀ := upperTest_av (κ := κ) 0 (point y)
    rw [neg_zero, exp_zero, one_mul] at h₀
    exact add_le_add (add_le_add (lowerTest_av _) h₀) (upperTest_av _ _)
  · rw [sum_const, card_univ, nsmul_eq_mul, grid_card]
    unfold mesh
    push_cast
    exact le_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def opConstant := 32 * (momentConstant + 1) + 2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem opConstant_pos : 0 < opConstant := by
  unfold opConstant
  linarith [momentConstant_nonneg]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Good (b : ℝ) (Z : ι → κ → ℤ) : Prop where
  bounded : ∀ i j, |Z i j| ≤ 1
  annulus : ∀ x : ι → ℝ, (∀ i, |x i| ≤ 1/2) → 1/64 ≤ ∑ i, (x i)^2 →
    (Fintype.card κ:ℝ)/20000 ≤ ∑ j, (td (form Z x j))^2
  upper : ∀ x : ι → ℝ, ∑ j, (form Z x j)^2 ≤
    opConstant * Fintype.card κ * ∑ i, (x i)^2
  restricted : ∀ (S : Finset κ) (x : ι → ℝ), ∑ j ∈ S, (form Z x j)^2 ≤
    (32*(momentConstant+1)*exp (-b)*Fintype.card κ + (32*b+2)*S.card) * ∑ i, (x i)^2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem good_of_score {b : ℝ} {Y : κ → Col ι} (h : score b Y < 1) : Good b (entry Y) := by
  have hz (i j) : |entry Y i j| ≤ 1 := diff_abs _
  have hs (y : Grid ι) : lowerTest (point y) Y + upperTest 0 (point y) Y +
      upperTest b (point y) Y < 1 :=
    lt_of_le_of_lt (single_le_sum (f := fun y : Grid ι =>
      lowerTest (point y) Y + upperTest 0 (point y) Y + upperTest b (point y) Y)
      (fun _ _ => point_nonneg _ _ _) (mem_univ _)) h
  refine ⟨hz, annulus_of_grid _ hz ?_, ?_, ?_⟩
  · intro y hy hy'
    have hv : lowerTest (point y) Y < 1 :=
      by linarith [hs y, upperTest_nonneg 0 (point y) Y, upperTest_nonneg b (point y) Y]
    exact lowerTest_bound (point y) Y hv hy hy'
  · apply upper_homogeneous
    intro x hx
    have hv (y : Grid ι) : upperTest 0 (point y) Y < 1 :=
      by linarith [hs y, lowerTest_nonneg (point y) Y, upperTest_nonneg b (point y) Y]
    have hb := upper_of_grid _ hz univ (fun y hy => upperTest_bound 0 _ _ (hv y) hy univ) x hx
    rw [card_univ, neg_zero, exp_zero] at hb
    unfold opConstant
    linarith
  · intro S
    apply upper_homogeneous
    intro x hx
    have hv (y : Grid ι) : upperTest b (point y) Y < 1 :=
      by linarith [hs y, lowerTest_nonneg (point y) Y, upperTest_nonneg 0 (point y) Y]
    have hb := upper_of_grid _ hz S (fun y hy => upperTest_bound b _ _ (hv y) hy S) x hx
    linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem failure_bound (b : ℝ) :
    av (fun Y : κ → Col ι => if Good b (entry Y) then (0:ℝ) else 1) ≤
      errorRate (Fintype.card ι) (Fintype.card κ) b := by
  refine le_trans (av_le ?_) (score_av b)
  intro Y
  split
  · exact score_nonneg b Y
  · rename_i h
    exact le_of_not_gt fun hh => h (good_of_score hh)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_good (ι κ : Type) [Fintype ι] [Fintype κ] (b : ℝ)
    (h : errorRate (Fintype.card ι) (Fintype.card κ) b < 1) :
    ∃ Z : ι → κ → ℤ, Good b Z := by
  by_contra! hf
  have he := failure_bound (ι := ι) (κ := κ) b
  simp only [hf, ↓reduceIte, av_const] at he
  exact not_lt_of_ge he h
end
end Bounty.Regular82.Matrix82
end SourceMatrix82Prob
section SourceMatrix82Exist
namespace Bounty.Regular82.Matrix82
open Finset Real
open scoped Classical
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem grid_exp_bound (t : ℕ) {a : ℝ} (ha : (t:ℝ) ≤ exp a) (ha' : 0 ≤ a) :
    (2 * (100000 * (t:ℝ) + 1 + 1))^t ≤ exp ((t:ℝ) * (200004 + a)) := by
  rw [exp_nat_mul, exp_add]
  apply pow_le_pow_left₀ (by positivity)
  have he : (200004:ℝ) ≤ exp 200004 := by linarith [add_one_le_exp 200004]
  have h' : 1 ≤ exp a := one_le_exp_iff.mpr ha'
  linarith [mul_le_mul_of_nonneg_right he (exp_pos a).le]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem error_lt (h : ℕ) :
    errorRate (2^h) (10000000000 * 2^h * (h+1)) 0 < 1 := by
  let t : ℕ := 2^h
  let q : ℕ := 10000000000 * 2^h * (h+1)
  have ht : (t:ℝ) ≤ exp h := by
    unfold t
    push_cast
    rw [← mul_one (h:ℝ), exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 1]) _
  have hg := grid_exp_bound t ht (Nat.cast_nonneg h)
  have hq : exp (-(q:ℝ)/10000) + exp (-(q:ℝ)) + exp (-(exp (-0)*q)) ≤
      exp 3 * exp (-(q:ℝ)/10000) := by
    rw [neg_zero, exp_zero, one_mul]
    have he : exp (-(q:ℝ)) ≤ exp (-(q:ℝ)/10000) := by
      rw [exp_le_exp]
      linarith [Nat.cast_nonneg (α := ℝ) q]
    have hx : 3 ≤ exp 3 := by linarith [add_one_le_exp 3]
    linarith [mul_le_mul_of_nonneg_right hx (exp_pos (-(q:ℝ)/10000)).le]
  unfold errorRate
  refine lt_of_le_of_lt (mul_le_mul hg hq (by positivity) (by positivity)) ?_
  rw [← exp_add, ← exp_add, exp_lt_one_iff]
  have hu : 1 ≤ (t:ℝ) := by exact_mod_cast (show 1 ≤ t from Nat.one_le_iff_ne_zero.mpr (by unfold t; positivity))
  have eq : (q:ℝ) = 10000000000 * t * ((h:ℝ)+1) := by
    unfold q t; push_cast; rfl
  rw [eq]
  linarith [show (0:ℝ) ≤ (t:ℝ) * h by positivity]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_aux : ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, ∀ (ι : Type) [Fintype ι],
    Fintype.card ι = 2^h → ∃ (N : ℕ) (Z : ι → Fin N → ℤ),
      (N : ℝ) ≤ C * (2:ℝ)^h * ((h:ℝ)+1) ∧ (∀ i j, |Z i j| ≤ 1) ∧
      (∀ u : ι → ℝ, (∑ i, (u i)^2) = 1 → (2:ℝ)^h ≤ ∑ j, |∑ i, (Z i j : ℝ) * u i|) ∧
      (∀ u : ι → ℝ, (∑ j, (∑ i, (Z i j : ℝ) * u i)^2) ≤ C * N * ∑ i, (u i)^2) := by
  let C := max (10000000000:ℝ) opConstant
  refine ⟨C, lt_of_lt_of_le opConstant_pos (le_max_right _ _), ?_⟩
  intro h ι _ hι
  let N := 10000000000 * 2^h * (h+1)
  have he : errorRate (Fintype.card ι) (Fintype.card (Fin N)) 0 < 1 := by
    rw [hι, Fintype.card_fin]; exact error_lt h
  obtain ⟨Z,hZ⟩ := exists_good ι (Fin N) 0 he
  have eq : (N:ℝ) = 10000000000 * (2:ℝ)^h * ((h:ℝ)+1) := by
    unfold N; push_cast; rfl
  refine ⟨N,Z,?_,hZ.bounded,?_,?_⟩
  · rw [eq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (by positivity)) (by positivity)
  · intro u hu
    refine le_trans ?_ (torus_support Z hZ.annulus u hu)
    rw [Fintype.card_fin, eq]
    linarith [show 0 < (2:ℝ)^h by positivity, show 0 ≤ (2:ℝ)^h * h by positivity]
  · intro u
    refine (hZ.upper u).trans ?_
    rw [Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (by positivity)) (by positivity)
end
end Bounty.Regular82.Matrix82
end SourceMatrix82Exist
section SourceMatrix82Rate
namespace Bounty.Regular82.Matrix82
open Finset Filter Real
open scoped Classical
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem choose_radius {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ b r : ℝ, 0 ≤ b ∧ 0 < r ∧ r ≤ 1/2 ∧
      32*(momentConstant+1)*exp (-b)+(32*b+2)*2048*opConstant*r^2 ≤ ρ := by
  let A := 32*(momentConstant+1)
  have ha : 0 < A := by unfold A; linarith [momentConstant_nonneg]
  let b := max 0 (-log (ρ/2/A))
  have hb : 0 ≤ b := le_max_left _ _
  have he : exp (-b) ≤ ρ/2/A := by
    rw [← le_log_iff_exp_le (by positivity), neg_le]
    exact le_max_right _ _
  let D := (32*b+2)*2048*opConstant
  have hd : 0 < D := by have := opConstant_pos; unfold D; positivity
  let r := min (1/2) (sqrt (ρ/2/D))
  have hr : 0 < r := by unfold r; positivity
  have hr' : r^2 ≤ ρ/2/D := by
    exact (Real.le_sqrt hr.le (by positivity : 0 ≤ ρ/2/D)).mp (min_le_right _ _)
  refine ⟨b,r,hb,hr,min_le_left _ _,?_⟩
  change A*exp (-b)+D*r^2 ≤ ρ
  linarith [(le_div_iff₀ ha).mp he, (le_div_iff₀ hd).mp hr']
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem grid_asymptotic {c : ℝ} (hc : 0 < c) :
    ∀ᶠ q : ℕ in atTop, ∀ t : ℕ, (t:ℝ) ≤ q / (log q)^3 →
      (2 * (100000 * (t:ℝ) + 1 + 1))^t ≤ exp (c * q / 2) := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hlog.eventually (eventually_ge_atTop 200004),
    hlog.eventually (eventually_ge_atTop (4/c)), eventually_gt_atTop (0:ℕ)] with q hl hs hq
  intro t ht
  change 200004 ≤ log q at hl
  change 4/c ≤ log q at hs
  have hl' : 1 ≤ log q := by linarith
  have hq' : 0 < (q:ℝ) := by positivity
  have hlog' : 0 < log q := by linarith
  have htq := (le_div_iff₀ (by positivity : 0 < (log q)^3)).mp ht
  have ha : (t:ℝ) ≤ exp (log q) := by
    rw [exp_log hq']
    exact (le_mul_of_one_le_right (Nat.cast_nonneg t) (one_le_pow₀ hl')).trans htq
  refine (grid_exp_bound t ha hlog'.le).trans (exp_le_exp.mpr ?_)
  have h₁ := mul_le_mul_of_nonneg_left ((div_le_iff₀ hc).mp hs) hlog'.le
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl' (by decide : (2:ℕ) ≤ 3)) hc.le
  have h₃ : 2*(200004+log q) ≤ c*(log q)^3 := by linarith
  linarith [mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α := ℝ) t),
    mul_le_mul_of_nonneg_left htq hc.le]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_error (b : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ q : ℕ in atTop, ∀ t : ℕ, (t:ℝ) ≤ q / (log q)^3 → errorRate t q b < δ := by
  let c := min (1/10000) (exp (-b))
  have hc : 0 < c := by unfold c; positivity
  have h₁ : c ≤ 1/10000 := min_le_left _ _
  have h₂ : c ≤ exp (-b) := min_le_right _ _
  have h₃ : c ≤ 1 := by linarith
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [grid_asymptotic hc,ht.eventually (eventually_gt_atTop
    (-(2*log (δ/3))/c))] with q hq hu
  intro t h
  have h₄ : exp (-(q:ℝ)/10000) + exp (-(q:ℝ)) + exp (-(exp (-b)*q)) ≤
      3 * exp (-(c*q)) := by
    have hq' := Nat.cast_nonneg (α := ℝ) q
    have he₁ : exp (-(q:ℝ)/10000) ≤ exp (-(c*q)) :=
      exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right h₁ hq'])
    have he₂ : exp (-(q:ℝ)) ≤ exp (-(c*q)) :=
      exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right h₃ hq'])
    have he₃ : exp (-(exp (-b)*q)) ≤ exp (-(c*q)) :=
      exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right h₂ hq'])
    linarith
  refine lt_of_le_of_lt (mul_le_mul (hq t h) h₄ (by positivity) (by positivity)) ?_
  rw [mul_left_comm, ← exp_add, mul_comm, ← lt_div_iff₀ (by norm_num : (0:ℝ)<3),
    ← lt_log_iff_exp_lt (by positivity)]
  linarith [(div_lt_iff₀ hc).mp hu]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem av_reindex_le {Ω : Type} {I J : Fintype Ω} {f g : Ω → ℝ} (h : ∀ a, f a ≤ g a) :
    @av Ω I ℝ _ f ≤ @av Ω J ℝ _ g := by
  rw [Subsingleton.elim I J]
  exact av_le h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_good (b : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ q : ℕ in atTop, ∀ t : ℕ, (t:ℝ) ≤ q / (log q)^3 →
      av (fun Y : Fin q → Col (Fin t) => if Good b (entry Y) then (0:ℝ) else 1) < δ := by
  filter_upwards [eventually_error b hδ] with q hq
  intro t ht
  have he := failure_bound (ι := Fin t) (κ := Fin q) b
  rw [Fintype.card_fin, Fintype.card_fin] at he
  exact lt_of_le_of_lt (av_reindex_le (fun _ => le_rfl)) (he.trans_lt (hq t ht))
end
end Bounty.Regular82.Matrix82
end SourceMatrix82Rate
section SourceMatrix82Word
namespace Bounty.Regular82.Matrix82
open Finset
open scoped Classical
noncomputable section
variable {Y : Type} {q : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def wordEquiv : (Fin q → Col Y) ≃ (Y → Bank.Word q) where
  toFun A y s j := if s then (A j y).1 else (A j y).2
  invFun w j y := (w y true j, w y false j)
  left_inv A := by rfl
  right_inv w := by funext y s j; cases s <;> rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem delta_word (A : Fin q → Col Y) (i : Y) (j : Fin q) :
    Bank.delta (wordEquiv A i) j = entry A i j := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem av_word [Fintype Y] (f : (Y → Bank.Word q) → ℝ) :
    av f = av (fun A => f (wordEquiv A)) := by
  unfold av
  rw [Equiv.sum_comp wordEquiv f, Fintype.card_congr wordEquiv]
end
end Bounty.Regular82.Matrix82
end SourceMatrix82Word
section SourceRoundBinomial
namespace Bounty.Regular82.Round82
open Real Set
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def τ : ℂ := 2 * π * Complex.I
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def wave (x u : ℝ) : ℂ := Complex.exp ((x : ℂ) * τ * u)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem wave_cont (x : ℝ) : Continuous (wave x) := by
  unfold wave
  fun_prop
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem wave_deriv (x u : ℝ) :
    HasDerivAt (wave x) (x * τ * wave x u) u := by
  unfold wave
  simpa [mul_comm] using
    (((hasDerivAt_id' u).ofReal_comp.const_mul ((x : ℂ) * τ)).cexp)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem wave_zero (x : ℝ) : wave x 0 = 1 := by simp [wave]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem wave_norm (x u : ℝ) : ‖wave x u‖ = 1 := by
  simp [wave, τ, Complex.norm_exp]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem wave_add (x y u : ℝ) : wave (x+y) u = wave x u * wave y u := by
  simp [wave, add_mul, Complex.exp_add]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem wave_one_period (u : ℝ) (k : ℤ) : wave 1 (u + k) = wave 1 u := by
  simp only [wave, Complex.ofReal_one, one_mul, Complex.ofReal_add, Complex.ofReal_intCast,
    mul_add, Complex.exp_add]
  rw [mul_comm τ (k : ℂ), τ, Complex.exp_int_mul_two_pi_mul_I, mul_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tau_norm : ‖τ‖ ≤ 8 := by
  simp only [τ, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, Complex.norm_ofNat]
  linarith [Real.pi_lt_four]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem wave_sub_one (u : ℝ) : ‖wave 1 u - 1‖ ≤ 8 * |u| := by
  have h := (convex_Icc (-|u|) |u|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := wave 1) (f' := fun t => τ * wave 1 t) (C := 8)
    (fun t _ => by simpa using (wave_deriv 1 t).hasDerivWithinAt)
    (fun t _ => by simpa [norm_mul, wave_norm] using tau_norm)
    (x := 0) (y := u) ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩
    ⟨neg_abs_le _, le_abs_self _⟩
  simpa [wave_zero] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def coeff (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => coeff x n * (x - n) / (n+1 : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coeff_next (x : ℝ) (n : ℕ) :
    (coeff x (n+1) : ℂ) * (n+1 : ℂ) = (coeff x n : ℂ) * (x - n : ℂ) := by
  have h : coeff x (n+1) * (n+1 : ℝ) = coeff x n * (x - n) :=
    div_mul_cancel₀ _ (by positivity)
  exact_mod_cast h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coeff_bound {x : ℝ} (hx : |x| ≤ 1) (n : ℕ) : |coeff x n| ≤ 1 := by
  induction n with
  | zero => simp [coeff]
  | succ n ih =>
    rw [coeff, abs_div, abs_mul, abs_of_pos (show 0 < (n : ℝ) + 1 by positivity),
      div_le_iff₀ (by positivity)]
    apply mul_le_mul ih _ (abs_nonneg _) zero_le_one
    calc
      _ ≤ |x| + |(n:ℝ)| := abs_sub _ _
      _ ≤ (n:ℝ) + 1 := by rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ n)]; linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def poly (x : ℝ) : ℕ → ℝ → ℂ
  | 0, _ => 1
  | n+1, u => poly x n u + coeff x (n+1) * (wave 1 u - 1)^(n+1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def centered (x : ℝ) (n : ℕ) (u : ℝ) : ℂ := wave (-x) u * poly x n u
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem poly_cont (x : ℝ) (n : ℕ) : Continuous (poly x n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact ih.add (continuous_const.mul (((wave_cont 1).sub continuous_const).pow _))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem poly_zero (x : ℝ) (n : ℕ) : poly x n 0 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [poly, ih]; simp [wave_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem poly_period (x u : ℝ) (k : ℤ) (n : ℕ) : poly x n (u + k) = poly x n u := by
  induction n with
  | zero => rfl
  | succ n ih => rw [poly, ih, wave_one_period, poly]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem centered_deriv (x u : ℝ) (n : ℕ) :
    HasDerivAt (centered x n)
      (τ * wave (-x) u * coeff x n * (n - x : ℂ) * (wave 1 u - 1)^n) u := by
  induction n with
  | zero =>
    have h : centered x 0 = wave (-x) := by ext; simp [centered, poly]
    rw [h]
    convert wave_deriv (-x) u using 1
    simp [coeff]
    ring
  | succ n ih =>
    have h : centered x (n+1) = fun v =>
        centered x n v + wave (-x) v * coeff x (n+1) * (wave 1 v - 1)^(n+1) := by
      funext v
      simp [centered, poly, mul_add, mul_assoc]
    rw [h]
    have hd := ((wave_deriv 1 u).sub_const 1).pow (n+1)
    convert ih.add (((wave_deriv (-x) u).mul_const (coeff x (n+1) : ℂ)).mul hd) using 1
    simp only [Complex.ofReal_neg, Complex.ofReal_one, Nat.cast_add, Nat.cast_one,
      Nat.add_sub_cancel, one_mul, Pi.pow_apply, pow_succ]
    linear_combination
      -τ * wave (-x) u * (wave 1 u - 1)^n * coeff_next x n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem centered_bound {x : ℝ} (hx : |x| ≤ 1) (n : ℕ) (u : ℝ) :
    ‖centered x n u - 1‖ ≤ (n+1 : ℝ) * (8 * |u|)^(n+1) := by
  let C := 8 * (n+1 : ℝ) * (8 * |u|)^n
  have bound : ∀ t ∈ Icc (-|u|) |u|,
      ‖τ * wave (-x) t * coeff x n * (n - x : ℂ) * (wave 1 t - 1)^n‖ ≤ C := by
    intro t ht
    have hdiff : ‖(n : ℂ) - x‖ ≤ (n:ℝ) + 1 := by
      apply (norm_sub_le _ _).trans
      simpa using hx
    simp only [norm_mul, norm_pow, wave_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hw := (wave_sub_one t).trans (mul_le_mul_of_nonneg_left
      (abs_le.mpr ht) (by norm_num : (0:ℝ) ≤ 8))
    have hc : ‖τ‖ * |coeff x n| ≤ 8 :=
      (mul_le_mul tau_norm (coeff_bound hx n) (abs_nonneg _) (by norm_num)).trans (by norm_num)
    exact mul_le_mul (mul_le_mul hc hdiff (norm_nonneg _) (by norm_num))
      (pow_le_pow_left₀ (norm_nonneg _) hw _) (by positivity) (by positivity)
  have h := (convex_Icc (-|u|) |u|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (centered_deriv x t n).hasDerivWithinAt) bound (x := 0) (y := u)
    ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩ ⟨neg_abs_le _, le_abs_self _⟩
  rw [show centered x n 0 = 1 by simp [centered, poly_zero, wave_zero], sub_zero,
    Real.norm_eq_abs] at h
  exact h.trans (by unfold C; rw [pow_succ]; exact le_of_eq (by ring))
end
end Bounty.Regular82.Round82
end SourceRoundBinomial
section SourceRoundBand
namespace Bounty.Regular82.Round82
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Band (m : ℕ) (f : ℝ → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (k : ι → ℤ) (a : ι → ℂ),
    (∀ i, |k i| ≤ (m:ℤ)) ∧ ∀ u, f u = ∑ i, a i * wave (k i) u
variable {m n : ℕ} {f g : ℝ → ℂ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Band.mono (hf : Band m f) (hm : m ≤ n) : Band n f := by
  obtain ⟨ι,t,k,a,hk,h⟩ := hf
  exact ⟨ι,t,k,a,fun i => (hk i).trans (by exact_mod_cast hm),h⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem band_wave (k : ℤ) (hk : |k| ≤ (m:ℤ)) : Band m (wave k) := by
  refine ⟨Unit,inferInstance,fun _ => k,fun _ => 1,fun _ => hk,fun u => ?_⟩
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem band_const (a : ℂ) : Band m (fun _ => a) := by
  refine ⟨Unit,inferInstance,fun _ => 0,fun _ => a,by simp,fun u => ?_⟩
  simp [wave]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Band.add (hf : Band m f) (hg : Band m g) : Band m (fun u => f u + g u) := by
  obtain ⟨ι,t,k,a,hk,h⟩ := hf
  obtain ⟨κ,s,l,b,hl,h'⟩ := hg
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim k l,Sum.elim a b,?_,fun u => ?_⟩
  · rintro (i|j)
    · exact hk i
    · exact hl j
  · simp [Fintype.sum_sum_type, h, h']
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Band.smul (hf : Band m f) (c : ℂ) : Band m (fun u => c * f u) := by
  obtain ⟨ι,t,k,a,hk,h⟩ := hf
  exact ⟨ι,t,k,fun i => c * a i,hk,fun u => by simp [h, Finset.mul_sum, mul_assoc]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Band.mul (hf : Band m f) (hg : Band n g) : Band (m+n) (fun u => f u * g u) := by
  obtain ⟨ι,t,k,a,hk,h⟩ := hf
  obtain ⟨κ,s,l,b,hl,h'⟩ := hg
  refine ⟨ι × κ,inferInstance,fun i => k i.1 + l i.2,fun i => a i.1 * b i.2,?_,fun u => ?_⟩
  · intro i
    rw [Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add (hk _) (hl _))
  · dsimp only
    rw [h, h', Fintype.sum_prod_type, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [Int.cast_add, wave_add]
    ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Band.pow (hf : Band m f) (n : ℕ) : Band (m*n) (fun u => f u ^ n) := by
  induction n with
  | zero => simpa using (band_const (m := 0) 1)
  | succ n ih =>
    rw [Nat.mul_succ]
    simpa only [pow_succ] using ih.mul hf
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem poly_band (x : ℝ) (n : ℕ) : Band n (poly x n) := by
  induction n with
  | zero => exact band_const 1
  | succ n ih =>
    have hw : Band 1 (wave 1) := by simpa using (band_wave (m:=1) 1 (by norm_num))
    have hsub : Band 1 (fun u => wave 1 u - 1) := by
      simpa [sub_eq_add_neg] using hw.add (band_const (-1))
    have hp : Band (n+1) (fun u => (wave 1 u - 1)^(n+1)) := by
      simpa only [one_mul] using hsub.pow (n+1)
    exact (ih.mono (Nat.le_succ n)).add (hp.smul (coeff x (n+1)))
end
end Bounty.Regular82.Round82
end SourceRoundBand
section SourceRoundDecay
namespace Bounty.Regular82.Round82
open Real
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def kernel (u : ℝ) : ℝ := cos (π * u)^2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem kernel_nonneg (u : ℝ) : 0 ≤ kernel u := sq_nonneg _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem kernel_bound (u : ℝ) : kernel u ≤ 1 := by
  simp [kernel, cos_sq', sq_nonneg]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem kernel_period (u : ℝ) (k : ℤ) : kernel (u+k) = kernel u := by
  simp only [kernel, cos_sq]
  rw [show 2 * (π * (u+k)) = 2 * (π * u) + k * (2 * π) by ring,
    cos_add_int_mul_two_pi]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem kernel_bound_exp {u : ℝ} (hu : |u| ≤ 1/2) :
    kernel u ≤ exp (-4 * u^2) := by
  have ht : |2 * (π * u)| ≤ π := by
    rw [abs_mul, abs_mul, abs_of_pos pi_pos, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    nlinarith [pi_pos]
  have hc := cos_le_one_sub_mul_cos_sq ht
  rw [show 2 / π ^ 2 * (2 * (π * u)) ^ 2 = 8 * u^2 by field_simp; ring] at hc
  rw [kernel, cos_sq]
  exact le_trans (by linarith : _ ≤ -4 * u^2 + 1) (add_one_le_exp _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem kernel_bound_corr {u : ℝ} (hu : |u| ≤ 1/2) :
    (8 * |u|) * kernel u ^ 5 ≤ 9/10 := by
  apply (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (kernel_nonneg u) (kernel_bound_exp hu) 5)
    (by positivity : (0:ℝ) ≤ 8 * |u|)).trans
  rw [← exp_nat_mul, show (↑(5:ℕ):ℝ) * (-4 * u^2) = -(20 * u^2) by norm_num; ring,
    exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  nlinarith [add_one_le_exp (20 * u^2), sq_nonneg (9 * |u| - 2), sq_abs u]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def φ (x : ℝ) (n : ℕ) (u : ℝ) : ℂ :=
  centered x n u * (kernel u : ℂ) ^ (7*n)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem φ_cont (x : ℝ) (n : ℕ) : Continuous (φ x n) := by
  have hk : Continuous (fun u => (kernel u : ℂ)) := by unfold kernel; fun_prop
  exact ((wave_cont (-x)).mul (poly_cont x n)).mul (hk.pow _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem φ_norm (x : ℝ) (n : ℕ) (u : ℝ) :
    ‖φ x n u‖ = ‖centered x n u‖ * kernel u ^ (7*n) := by
  simp [φ, norm_pow, Complex.norm_real, abs_of_nonneg (kernel_nonneg u)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem φ_period (x : ℝ) (n : ℕ) (u : ℝ) (k : ℤ) :
    ‖φ x n (u+k)‖ = ‖φ x n u‖ := by
  simp only [φ_norm, centered, norm_mul, wave_norm, kernel_period, poly_period]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem centered_near {x u : ℝ} (hx : |x| ≤ 1) (hu : |u| ≤ 1/16) (n : ℕ) :
    ‖centered x n u - 1‖ ≤ (n+1 : ℝ) * (1/2 : ℝ)^(n+1) := by
  apply (centered_bound hx n u).trans
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith : 8 * |u| ≤ 1 / 2) _) (by positivity)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem centered_decay {x u : ℝ} (hx : |x| ≤ 1) (hu : |u| ≤ 1/2) {n : ℕ} (hn : 41 ≤ n) :
    ‖centered x n u‖ * kernel u ^ (5*n) ≤ exp (4*n*u^2) := by
  have hc : ‖centered x n u‖ ≤ 1 + (n+1 : ℝ) * (8*|u|)^(n+1) := by
    have h := norm_sub_norm_le (centered x n u) 1
    rw [norm_one] at h
    linarith [centered_bound hx n u]
  have hk := kernel_nonneg u
  apply (mul_le_mul_of_nonneg_right hc (pow_nonneg hk _)).trans
  rw [add_mul, one_mul]
  have he : (n+1 : ℝ) * (8*|u|)^(n+1) * kernel u ^ (5*n) =
      ((n+1 : ℝ) * 64 * u^2) * ((8*|u|) * kernel u ^ 5)^(n-1) * kernel u ^ 5 := by
    rw [mul_pow (8*|u|) (kernel u ^ 5), ← pow_mul, show n+1 = 2 + (n-1) by omega, pow_add, mul_pow,
      sq_abs, show 5*n = 5*(n-1)+5 by omega, pow_add]
    ring
  rw [he]
  have hpow : ((8*|u|) * kernel u ^ 5)^(n-1) ≤ 1/32 := by
    apply (pow_le_pow_left₀ (by positivity) (kernel_bound_corr hu) (n-1)).trans
    apply (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 9/10) (by norm_num)
      (by omega : 40 ≤ n-1)).trans
    norm_num
  have hfac : (n+1 : ℝ) * 64 * u^2 * (1/32) ≤ 4*n*u^2 := by
    have hs : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg u)]
  refine le_trans ?_ (add_one_le_exp _)
  rw [add_comm (4 * (n:ℝ) * u^2)]
  exact add_le_add (pow_le_one₀ hk (kernel_bound _))
    ((mul_le_of_le_one_right (by positivity) (pow_le_one₀ hk (kernel_bound _))).trans
      ((mul_le_mul_of_nonneg_left hpow (by positivity)).trans hfac))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem φ_decay_local {x u : ℝ} (hx : |x| ≤ 1) (hu : |u| ≤ 1/2) {n : ℕ}
    (hn : 41 ≤ n) : ‖φ x n u‖ ≤ exp (-4*n*u^2) := by
  rw [φ_norm, show 7*n = 5*n + 2*n by omega, pow_add, ← mul_assoc]
  apply (mul_le_mul (centered_decay hx hu hn)
    (pow_le_pow_left₀ (kernel_nonneg u) (kernel_bound_exp hu) (2*n))
    (pow_nonneg (kernel_nonneg u) _) (exp_pos _).le).trans_eq
  rw [← exp_nat_mul, ← exp_add]
  congr 1
  push_cast
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem φ_decay {x : ℝ} (hx : |x| ≤ 1) {n : ℕ} (hn : 41 ≤ n) (u : ℝ) :
    ‖φ x n u‖ ≤ exp (-4*n*|u-round u|^2) := by
  have h := φ_period x n (u - round u) (round u)
  rw [sub_add_cancel] at h
  rw [h, sq_abs]
  exact φ_decay_local hx (abs_sub_round u) hn
end
end Bounty.Regular82.Round82
end SourceRoundDecay
section SourceRoundSupport
namespace Bounty.Regular82.Round82
open Real Matrix82
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem kernel_expansion (u : ℝ) : (kernel u : ℂ) =
    (1/2:ℂ) + (1/4:ℂ) * (wave 1 u + wave (-1) u) := by
  rw [kernel, cos_sq]
  push_cast
  rw [Complex.cos]
  unfold wave τ
  push_cast
  rw [show (2 * ((π:ℂ) * u)) * Complex.I =
    (1:ℂ) * (2 * (π:ℂ) * Complex.I) * u by ring]
  ring_nf
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem kernel_band : Band 1 (fun u => (kernel u : ℂ)) := by
  have h : Band 1 (wave 1) := by simpa using (band_wave (m:=1) 1 (by norm_num))
  have h' : Band 1 (wave (-1)) := by simpa using (band_wave (m:=1) (-1) (by norm_num))
  simpa only [kernel_expansion] using
    ((band_const (1/2 : ℂ)).add ((h.add h').smul (1/4)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem φ_support (x : ℝ) (n : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (k : ι → ℤ) (a : ι → ℂ),
      (∀ i, |k i| ≤ (↑(8*n):ℤ)) ∧
        ∀ u, φ x n u = ∑ i, a i * wave (k i - x) u := by
  have h := (poly_band x n).mul (kernel_band.pow (7*n))
  rw [show n + 1 * (7*n) = 8*n by omega] at h
  obtain ⟨ι,t,k,a,hk,hp⟩ := h
  refine ⟨ι,t,k,a,hk,fun u => ?_⟩
  dsimp only at hp
  rw [φ, centered, mul_assoc, hp u, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [sub_eq_add_neg, wave_add]
  ring
variable {ι κ : Type} [Fintype ι] [Fintype κ]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem wave_prod (Z : ι → κ → ℤ) (x : κ → ℝ) (d : ι → ℤ)
    (hd : ∀ i, ∑ j, (Z i j : ℝ) * x j = d i) (k : κ → ℤ) (v : ι → ℝ) :
    ∏ j, wave (k j - x j) (form Z v j) =
      ∏ i, wave (((∑ j, Z i j * k j) - d i : ℤ) : ℝ) (v i) := by
  simp only [wave, ← Complex.exp_sum]
  congr 1
  have hh (i : ι) : (((∑ j, Z i j * k j) - d i : ℤ) : ℝ) =
      ∑ j, (Z i j : ℝ) * (k j - x j) := by
    push_cast
    simp only [mul_sub, Finset.sum_sub_distrib, hd]
  simp only [hh, form, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def F (Z : ι → κ → ℤ) (x : κ → ℝ) (n : ℕ) (v : EuclideanSpace ℝ ι) : ℂ :=
  ∏ j, φ (x j) n (form Z v j)
omit [Fintype κ] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem form_cont (Z : ι → κ → ℤ) (j : κ) :
    Continuous (fun v : EuclideanSpace ℝ ι => form Z v j) := by
  unfold form
  fun_prop
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem F_cont (Z : ι → κ → ℤ) (x : κ → ℝ) (n : ℕ) : Continuous (F Z x n) := by
  exact continuous_finsetProd _ (fun j _ => (φ_cont _ _).comp (form_cont Z j))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem F_bound (Z : ι → κ → ℤ) {x : κ → ℝ} (hx : ∀ j, |x j| ≤ 1)
    {n : ℕ} (hn : 41 ≤ n) (v : EuclideanSpace ℝ ι) :
    ‖F Z x n v‖ ≤ exp (-4*n*∑ j, (td (form Z v j))^2) := by
  rw [F, Complex.norm_prod, Finset.mul_sum, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => φ_decay (hx j) hn _)
end
end Bounty.Regular82.Round82
end SourceRoundSupport
section SourceRoundOrth
namespace Bounty.Regular82.Round82
open MeasureTheory Set WithLp
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem wave_integral {k : ℤ} (hk : k ≠ 0) :
    ∫ u in Icc (-(1/2)) (1/2), wave k u = 0 := by
  have hτ : τ ≠ 0 := by
    unfold τ
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hc := mul_ne_zero (show (k : ℂ) ≠ 0 by exact_mod_cast hk) hτ
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  unfold wave
  push_cast
  rw [integral_exp_mul_complex hc]
  have he : Complex.exp ((k:ℂ) * τ * ((1/2:ℝ):ℂ)) =
      Complex.exp ((k:ℂ) * τ * ((-(1/2):ℝ):ℂ)) := by
    rw [show (k:ℂ) * τ * ((1/2:ℝ):ℂ) = (k:ℂ) * τ * ((-(1/2):ℝ):ℂ) + k * τ by
      push_cast; ring, Complex.exp_add]
    rw [τ, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [he, sub_self, zero_div]
variable {ι : Type} [Fintype ι]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def box (ι : Type) [Fintype ι] (r : ℝ) : Set (EuclideanSpace ℝ ι) :=
  ofLp ⁻¹' (Set.univ.pi fun _ : ι => Icc (-r) r)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem box_mem {x : EuclideanSpace ℝ ι} {r : ℝ} :
    x ∈ box ι r ↔ ∀ i, |x i| ≤ r := by
  exact ⟨fun h i => abs_le.mpr (h i (Set.mem_univ i)), fun h i _ => abs_le.mp (h i)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem box_compact (r : ℝ) : IsCompact (box ι r) := by
  have he : box ι r = (toLp 2) '' (Set.univ.pi fun _ : ι => Icc (-r) r) := by
    ext x
    constructor
    · exact fun h => ⟨ofLp x,h,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact hy
  rw [he]
  exact (isCompact_univ_pi (fun _ => isCompact_Icc)).image (PiLp.continuous_toLp _ _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem box_volume {r : ℝ} (hr : 0 ≤ r) :
    volume.real (box ι r) = (2*r)^Fintype.card ι := by
  have he : volume (box ι r) = volume (Set.univ.pi fun _ : ι => Icc (-r) r) :=
    (PiLp.volume_preserving_ofLp ι).measure_preimage
      (MeasurableSet.univ_pi (fun _ => measurableSet_Icc)).nullMeasurableSet
  rw [Measure.real,he,volume_pi_pi]
  simp [Real.volume_Icc, show r - -r = 2*r by ring, ENNReal.toReal_ofReal hr]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem integral_wave_prod (k : ι → ℤ) {i : ι} (hi : k i ≠ 0) :
    ∫ x in box ι (1/2), ∏ j, wave (k j) (x j) = 0 := by
  let g := fun x : ι → ℝ => ∏ j, wave (k j) (x j)
  have he := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp ι).setIntegral_preimage_emb
    (MeasurableEquiv.toLp 2 (ι → ℝ)).symm.measurableEmbedding g
    (Set.univ.pi fun _ : ι => Icc (-(1/2)) (1/2))
  refine he.trans ?_
  unfold g
  rw [volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod
      (fun j => wave (k j))]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  exact wave_integral hi
end
end Bounty.Regular82.Round82
end SourceRoundOrth
section SourceRoundInversion
namespace Bounty.Regular82.Round82
open MeasureTheory Matrix82
open scoped Classical
noncomputable section
variable {ι κ : Type} [Fintype ι] [Fintype κ] (Z : ι → κ → ℤ)
    (x : κ → ℝ) (d : ι → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem integral_extract (hd : ∀ i, ∑ j, (Z i j : ℝ) * x j = d i)
    (n m : ℕ) (hm : 8*n ≤ m)
    (hi : (∫ v in box ι (1/2), F Z x n v) ≠ 0) :
    ∃ c : κ → ℤ, (∀ j, |c j| ≤ (m:ℤ)) ∧ ∀ i, ∑ j, Z i j * c j = d i := by
  choose η t k a hk he using (fun j => φ_support (x j) n)
  letI : ∀ j, Fintype (η j) := t
  let freq := fun (p : ∀ j, η j) i => (∑ j, Z i j * k j (p j)) - d i
  let summand := fun (p : ∀ j, η j) (v : EuclideanSpace ℝ ι) =>
    (∏ j, a j (p j)) * ∏ i, wave (freq p i) (v i)
  have hF : F Z x n = fun v => ∑ p, summand p v := by
    funext v
    simp only [F, he]
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.prod_mul_distrib, wave_prod Z x d hd (fun j => k j (p j)) v]
  have hc (p : ∀ j, η j) : Continuous (summand p) := by
    unfold summand wave
    fun_prop
  by_contra h
  apply hi
  rw [hF, integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro p _
    have hf : ∃ i, freq p i ≠ 0 := by
      by_contra! hf
      exact h ⟨fun j => k j (p j),
        fun j => (hk j _).trans (by exact_mod_cast hm),fun i => sub_eq_zero.mp (hf i)⟩
    obtain ⟨i,hf⟩ := hf
    unfold summand
    rw [integral_const_mul, integral_wave_prod (freq p) hf, mul_zero]
  · intro p _
    exact (hc p).continuousOn.integrableOn_compact (box_compact _)
end
end Bounty.Regular82.Round82
end SourceRoundInversion
section SourceRoundExcess
namespace Bounty.Regular82.Round82
open Finset Real Matrix82 Metric WithLp
open scoped Classical
noncomputable section
variable {ι κ : Type} [Fintype ι] [Fintype κ] (Z : ι → κ → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coord_sq_sum (v : EuclideanSpace ℝ ι) :
    ‖v‖ ^ 2 = ∑ i, (v i)^2 := by
  simp [EuclideanSpace.norm_sq_eq]
omit [Fintype κ] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem form_sub (x y : EuclideanSpace ℝ ι) (j : κ) :
    form Z (x-y).ofLp j = form Z x j - form Z y j := by
  simp [form, mul_sub, Finset.sum_sub_distrib]
omit [Fintype κ] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem column_lip (j : κ) (hZ : ∀ i, |Z i j| ≤ 1)
    (x y : EuclideanSpace ℝ ι) :
    |form Z x j - form Z y j| ≤ Real.sqrt (Fintype.card ι) * ‖x - y‖ := by
  have hZ' : ∑ i, (Z i j : ℝ)^2 ≤ Fintype.card ι := by
    calc
      _ ≤ ∑ _ : ι, (1:ℝ) := Finset.sum_le_sum fun i _ => by
        have h : |(Z i j : ℝ)| ≤ 1 := by exact_mod_cast hZ i
        simpa using pow_le_one₀ (abs_nonneg _) h (n := 2)
      _ = _ := by simp
  rw [← form_sub]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity), coord_sq_sum]
  exact (Finset.sum_mul_sq_le_sq_mul_sq _ (fun i => (Z i j : ℝ)) (fun i => (x-y) i)).trans
    (mul_le_mul_of_nonneg_right hZ' (by positivity))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def clip (u : ℝ) := max (|u| - 1/32) 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clip_lip (u v : ℝ) : |clip u - clip v| ≤ |u-v| := by
  have h := abs_le.mp (abs_abs_sub_abs_le_abs_sub u v)
  unfold clip
  rw [abs_le]
  simp only [max_def]
  split_ifs <;> constructor <;> linarith [abs_nonneg (u-v)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Gvec (v : EuclideanSpace ℝ ι) : EuclideanSpace ℝ κ :=
  toLp 2 (fun j => clip (form Z v j))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def G (v : EuclideanSpace ℝ ι) : ℝ := ‖Gvec Z v‖
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem G_cont : Continuous (G Z) := by
  apply Continuous.norm
  apply (PiLp.continuous_toLp 2 (fun _ : κ => ℝ)).comp
    (f := fun v : EuclideanSpace ℝ ι => fun j => clip (form Z v j))
  apply continuous_pi
  intro j
  unfold clip form
  fun_prop
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem G_sq (v : EuclideanSpace ℝ ι) :
    G Z v ^ 2 = ∑ j, clip (form Z v j) ^ 2 :=
  coord_sq_sum _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem G_zero (v : EuclideanSpace ℝ ι) :
    G Z v = 0 ↔ ∀ j, |form Z v j| ≤ 1/32 := by
  rw [G, norm_eq_zero]
  constructor
  · intro h j
    have h' : clip (form Z v j) = 0 := congrArg (fun v : EuclideanSpace ℝ κ => v j) h
    exact sub_nonpos.mp ((le_max_left _ _).trans_eq h')
  · intro h
    ext j
    exact max_eq_right (sub_nonpos.mpr (h j))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def active (v : EuclideanSpace ℝ ι) : Finset κ :=
  Finset.univ.filter fun j => 1/32 < |form Z v j|
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem active_bound {B r : ℝ} (hB : 0 ≤ B)
    (hn : ∀ v : ι → ℝ, ∑ j, (form Z v j)^2 ≤ B * ∑ i, (v i)^2)
    {v : EuclideanSpace ℝ ι} (hv : v ∈ ball 0 r) :
    ((active Z v).card : ℝ) ≤ 1024 * B * r^2 := by
  have h : (active Z v).card * (1/1024:ℝ) ≤ ∑ j, (form Z v j)^2 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply le_trans (b := ∑ j ∈ active Z v, (form Z v j)^2)
    · apply Finset.sum_le_sum
      intro j hj
      have hj' : 1/32 < |form Z v j| := (Finset.mem_filter.mp hj).2
      nlinarith [sq_abs (form Z v j)]
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => sq_nonneg _)
  rw [mem_ball, dist_zero_right] at hv
  have h' := hn v
  rw [← coord_sq_sum] at h'
  have h'' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv.le 2) hB
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem G_lip {B r R : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hn : ∀ v : ι → ℝ, ∑ j, (form Z v j)^2 ≤ B * ∑ i, (v i)^2)
    (hres : ∀ s : Finset κ, (s.card:ℝ) ≤ 2048 * B * r^2 →
      ∀ v : ι → ℝ, ∑ j ∈ s, (form Z v j)^2 ≤ R^2 * ∑ i, (v i)^2)
    (v : EuclideanSpace ℝ ι) (hv : v ∈ ball 0 r)
    (w : EuclideanSpace ℝ ι) (hw : w ∈ ball 0 r) :
    |G Z v - G Z w| ≤ R * ‖v-w‖ := by
  let s := active Z v ∪ active Z w
  have hs : (s.card:ℝ) ≤ 2048 * B * r^2 := by
    have h : (s.card:ℝ) ≤ (active Z v).card + ((active Z w).card:ℝ) := by
      exact_mod_cast Finset.card_union_le (active Z v) (active Z w)
    linarith [active_bound Z hB hn hv, active_bound Z hB hn hw]
  apply (abs_norm_sub_norm_le (Gvec Z v) (Gvec Z w)).trans
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [coord_sq_sum, mul_pow, coord_sq_sum]
  apply le_trans _ (hres s hs (v-w).ofLp)
  rw [← Finset.sum_subset (Finset.subset_univ s) (f := fun j =>
    ((Gvec Z v - Gvec Z w) j)^2) ?_]
  · apply Finset.sum_le_sum
    intro j _
    rw [form_sub]
    have h := pow_le_pow_left₀ (abs_nonneg _) (clip_lip (form Z v j) (form Z w j)) 2
    rw [sq_abs, sq_abs] at h
    exact h
  · intro j _ hj
    simp [s, active] at hj
    change (clip (form Z v j) - clip (form Z w j))^2 = 0
    simp [clip, max_eq_right (sub_nonpos.mpr hj.1), max_eq_right (sub_nonpos.mpr hj.2)]
end
end Bounty.Regular82.Round82
end SourceRoundExcess
section SourceConvexLine
namespace Bounty.Regular82.Convexity
open MeasureTheory Set Filter Topology
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primitive {f : ℝ → ℝ} (hf : Continuous f) (a x : ℝ) :
    HasDerivAt (fun y => ∫ t in a..y, f t) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem integral_pos {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : Continuous f) (hf' : ∀ x ∈ Ioo a b, 0 < f x) :
    0 < ∫ t in a..b, f t := by
  let F (x : ℝ) := ∫ t in a..x, f t
  have hF : Continuous F := continuous_iff_continuousAt.2 fun x =>
    (primitive hf a x).continuousAt
  have hM : StrictMonoOn F (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a b) hF.continuousOn
    intro x hx
    rw [interior_Icc] at hx
    rw [show deriv F x = f x from (primitive hf a x).deriv]
    exact hf' _ hx
  simpa [F] using hM (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem quantile {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : Continuous f) (hf' : ∀ x ∈ Ioo a b, 0 < f x) :
    ∃ T : ℝ → ℝ, ContinuousOn T (Icc 0 1) ∧ T 0 = a ∧ T 1 = b ∧
      ∀ u ∈ Ioo (0 : ℝ) 1, T u ∈ Ioo a b ∧
        HasDerivAt T ((∫ t in a..b, f t) / f (T u)) u := by
  let A := ∫ t in a..b, f t
  have hA : 0 < A := integral_pos hab hf hf'
  let F (x : ℝ) := (∫ t in a..x, f t) / A
  have dF (x : ℝ) : HasDerivAt F (f x / A) x := (primitive hf a x).div_const A
  have hF : Continuous F := continuous_iff_continuousAt.2 fun x => (dF x).continuousAt
  have hM : StrictMonoOn F (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a b) hF.continuousOn
    intro x hx
    rw [interior_Icc] at hx
    rw [(dF x).deriv]
    exact div_pos (hf' _ hx) hA
  have ha : F a = 0 := by simp [F]
  have hb : F b = 1 := div_self hA.ne'
  have hS : Icc 0 1 ⊆ F '' Icc a b := by
    simpa only [ha, hb] using intermediate_value_Icc hab.le hF.continuousOn
  have hT (u : ℝ) : ∃ x : Icc a b, u ∈ Icc (0 : ℝ) 1 → F x = u := by
    by_cases hu : u ∈ Icc (0 : ℝ) 1
    · obtain ⟨x, hx, he⟩ := hS hu
      exact ⟨⟨x, hx⟩, fun _ => he⟩
    · exact ⟨⟨a, left_mem_Icc.2 hab.le⟩, fun h => (hu h).elim⟩
  choose T hT using hT
  let j : Icc a b → ℝ := F ∘ Subtype.val
  have hj : IsEmbedding j :=
    ((hF.comp continuous_subtype_val).isClosedEmbedding fun x y e =>
      Subtype.ext (hM.injOn x.property y.property e)).isEmbedding
  have hc : ContinuousOn T (Icc 0 1) := hj.continuousOn_iff.2 <|
    continuous_id.continuousOn.congr (fun u hu => hT u hu)
  have ht : ContinuousOn (fun u => (T u : ℝ)) (Icc 0 1) :=
    continuous_subtype_val.comp_continuousOn hc
  refine ⟨fun u => T u, ht, ?_, ?_, ?_⟩
  · exact hM.injOn (T 0).property (left_mem_Icc.2 hab.le)
      ((hT 0 (left_mem_Icc.2 zero_le_one)).trans ha.symm)
  · exact hM.injOn (T 1).property (right_mem_Icc.2 hab.le)
      ((hT 1 (right_mem_Icc.2 zero_le_one)).trans hb.symm)
  · intro u hu
    have e := hT u (Ioo_subset_Icc_self hu)
    have hx : (T u : ℝ) ∈ Ioo a b := by
      refine ⟨lt_of_le_of_ne (T u).property.1 ?_, lt_of_le_of_ne (T u).property.2 ?_⟩
      · intro he
        rw [← he, ha] at e
        exact hu.1.ne e
      · intro he
        rw [he, hb] at e
        exact hu.2.ne e.symm
    have hn : Icc (0 : ℝ) 1 ∈ 𝓝 u := Icc_mem_nhds hu.1 hu.2
    refine ⟨hx, ?_⟩
    simpa only [inv_div] using HasDerivAt.of_local_left_inverse (ht.continuousAt hn)
      (dF (T u)) (div_pos (hf' _ hx) hA).ne' (eventually_mem_set.mpr hn |>.mono hT)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem midpoint_deriv_bound {A B a b h : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hh : a * b ≤ h ^ 2) :
    A * B ≤ (h * ((A / a + B / b) / 2)) ^ 2 := by
  calc
    A * B = a * b * ((A / a) * (B / b)) := by field_simp
    _ ≤ a * b * ((A / a + B / b) / 2) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (mul_pos ha hb).le
      nlinarith [sq_nonneg (A / a - B / b)]
    _ ≤ h ^ 2 * ((A / a + B / b) / 2) ^ 2 :=
      mul_le_mul_of_nonneg_right hh (sq_nonneg _)
    _ = _ := (mul_pow _ _ _).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem midpoint_interval {f g h : ℝ → ℝ} {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (pf : ∀ x ∈ Ioo a b, 0 < f x) (pg : ∀ y ∈ Ioo c d, 0 < g y)
    (hm : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo c d, f x * g y ≤ h ((x+y)/2) ^ 2) :
    (∫ x in a..b, f x) * (∫ y in c..d, g y) ≤ (∫ z in (a+c)/2..(b+d)/2, h z) ^ 2 := by
  obtain ⟨T, ht, ht0, ht1, dt⟩ := quantile hab hf pf
  obtain ⟨U, hu, hu0, hu1, du⟩ := quantile hcd hg pg
  let M (s : ℝ) := (T s + U s) / 2
  let H (x : ℝ) := ∫ z in (a+c)/2..x, h z
  let D (s : ℝ) := H (M s)
  let D' (s : ℝ) := h (M s) *
    (((∫ x in a..b, f x) / f (T s) + (∫ y in c..d, g y) / g (U s)) / 2)
  have hH : Continuous H := continuous_iff_continuousAt.2 fun x =>
    (primitive hh _ x).continuousAt
  have hD : ContinuousOn D (Icc 0 1) :=
    hH.comp_continuousOn ((ht.add hu).div_const 2)
  have dD (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : HasDerivAt D (D' s) s :=
    (primitive hh ((a+c)/2) (M s)).comp s (((dt s hs).2.add (du s hs).2).div_const 2)
  obtain ⟨s, hs, e⟩ := exists_hasDerivAt_eq_slope D D' zero_lt_one hD dD
  simp only [D, H, M, ht0, ht1, hu0, hu1, intervalIntegral.integral_same,
    sub_zero, div_one] at e
  rw [← e]
  exact midpoint_deriv_bound (pf _ (dt s hs).1) (pg _ (du s hs).1)
    (hm _ (dt s hs).1 _ (du s hs).1)
end
end Bounty.Regular82.Convexity
end SourceConvexLine
section SourceConvexBall
namespace Bounty.Regular82.Convexity
open Set MeasureTheory Metric WithLp
open scoped Classical
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n : ℕ} {r : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem integrable_ball {f : Space n → ℝ} (hf : Continuous f) (r : ℝ) :
    IntegrableOn f (ball 0 r) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).mono_set
    ball_subset_closedBall
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def mid (x y : Space n) := (1/2 : ℝ) • (x+y)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mid_mem {x y : Space n} (hx : x ∈ ball 0 r) (hy : y ∈ ball 0 r) :
    mid x y ∈ ball 0 r := by
  rw [mid, smul_add]
  exact convex_ball (0 : Space n) r hx hy (by norm_num) (by norm_num) (by norm_num)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def join (x : Space n) (t : ℝ) : Space (n+1) :=
  toLp 2 (Fin.cons t x.ofLp : Fin (n+1) → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def width (r : ℝ) (x : Space n) : ℝ := Real.sqrt (r^2 - ‖x‖^2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def marg (r : ℝ) (f : Space (n+1) → ℝ) (x : Space n) : ℝ :=
  ∫ t in -width r x..width r x, f (join x t)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cont_join : Continuous (Function.uncurry (@join n)) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin (n+1) => ℝ)).comp
    (f := fun p : Space n × ℝ => (Fin.cons p.2 p.1.ofLp : Fin (n+1) → ℝ))
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]
    exact continuous_snd
  · simp only [Fin.cons_succ]
    exact (continuous_apply j).comp
      ((PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ)).comp continuous_fst)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cont_slice {f : Space (n+1) → ℝ} (hf : Continuous f) (x : Space n) :
    Continuous (fun t => f (join x t)) :=
  (hf.comp cont_join).comp (continuous_const.prodMk continuous_id)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cont_marg {f : Space (n+1) → ℝ} (hf : Continuous f) (r : ℝ) :
    Continuous (marg r f) := by
  have cw : Continuous (width (n := n) r) := by unfold width; fun_prop
  have hc : Continuous (Function.uncurry (fun x t => f (join x t))) := hf.comp cont_join
  have h₁ := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := 0) hc cw
  have h₂ := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := 0) hc cw.neg
  apply (h₁.sub h₂).congr
  intro x
  simp only [marg, Pi.sub_apply, Pi.neg_apply]
  rw [sub_eq_add_neg, ← intervalIntegral.integral_symm, add_comm,
    intervalIntegral.integral_add_adjacent_intervals ((cont_slice hf x).intervalIntegrable _ _)
      ((cont_slice hf x).intervalIntegrable _ _)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_join (x : Space n) (t : ℝ) :
    ‖join x t‖ ^ 2 = t ^ 2 + ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, EuclideanSpace.norm_sq_eq]
  simp [join, Real.norm_eq_abs]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem slice_iff (hr : 0 < r) (x : Space n) (t : ℝ) :
    join x t ∈ ball 0 r ↔ t ∈ Ioo (-width r x) (width r x) := by
  rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) hr.le, norm_join, mem_Ioo,
    ← abs_lt, width, Real.lt_sqrt (abs_nonneg _), sq_abs, lt_sub_iff_add_lt]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem width_pos {x : Space n} (hx : x ∈ ball 0 r) : 0 < width r x := by
  rw [mem_ball_zero_iff] at hx
  exact Real.sqrt_pos.2 (sub_pos.2 (sq_lt_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hx.le) |>.2 hx))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem width_mid {x y : Space n} (hx : x ∈ ball 0 r) (hy : y ∈ ball 0 r) :
    (width r x + width r y)/2 ≤ width r (mid x y) := by
  have hx' : width r x ^ 2 = r^2 - ‖x‖^2 :=
    Real.sq_sqrt (Real.sqrt_pos.1 (width_pos hx)).le
  have hy' : width r y ^ 2 = r^2 - ‖y‖^2 :=
    Real.sq_sqrt (Real.sqrt_pos.1 (width_pos hy)).le
  have hm : ‖mid x y‖ ≤ (‖x‖+‖y‖)/2 := by
    rw [mid, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    linarith [norm_add_le x y]
  have hm' := pow_le_pow_left₀ (norm_nonneg _) hm 2
  apply Real.le_sqrt_of_sq_le
  nlinarith only [hm', hx', hy', sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (width r x - width r y)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem join_mid (x y : Space n) (s t : ℝ) :
    mid (join x s) (join y t) = join (mid x y) ((s+t)/2) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [mid, join]; ring
  · simp [mid, join]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ball_integral_eq_marg (hr : 0 < r) {f : Space (n+1) → ℝ}
    (hf : Continuous f) :
    ∫ z in ball 0 r, f z = ∫ x in ball 0 r, marg r f x := by
  let F := (ball 0 r).indicator f
  have hF : Integrable F := (integrable_ball hf r).integrable_indicator measurableSet_ball
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
  have he : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
  let P := MeasurableEquiv.toLp 2 (Fin (n+1) → ℝ)
  have hP : MeasurePreserving P := PiLp.volume_preserving_toLp _
  have hi := (he.integrable_comp_emb e.measurableEmbedding).2
    ((hP.integrable_comp_emb P.measurableEmbedding).2 hF)
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
    ← hP.integral_comp' F, ← he.integral_comp', Measure.volume_eq_prod, integral_prod_symm (fun z => F (P (e z))) hi,
    ← (PiLp.volume_preserving_toLp (Fin n)).integral_comp
      (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with y
  let x : Space n := toLp 2 y
  have hcom (t : ℝ) : P (e (t,y)) = join x t := by
    simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.insertNth_zero', P, join, x]
    rfl
  change (∫ t, F (P (e (t,y)))) = (ball 0 r).indicator (marg r f) x
  have hw : 0 ≤ width r x := Real.sqrt_nonneg _
  have hs : (fun t => F (P (e (t,y)))) =
      (Ioo (-width r x) (width r x)).indicator (fun t => f (join x t)) := by
    ext t
    simp only [F, hcom, indicator, slice_iff hr]
  rw [hs, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (neg_le_self hw)]
  by_cases hx : x ∈ ball 0 r
  · rw [indicator_of_mem hx]; rfl
  · rw [indicator_of_notMem hx]
    have hz : width r x = 0 := by
      rw [mem_ball_zero_iff, not_lt] at hx
      exact Real.sqrt_eq_zero_of_nonpos (sub_nonpos.2 (pow_le_pow_left₀ hr.le hx 2))
    simp [hz]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pos_marg {f : Space (n+1) → ℝ} (hr : 0 < r) (hf : Continuous f)
    (pf : ∀ x ∈ ball 0 r, 0 < f x) (x : Space n) (hx : x ∈ ball 0 r) : 0 < marg r f x :=
  integral_pos (neg_lt_self (width_pos hx)) (cont_slice hf x)
    (fun t ht => pf _ ((slice_iff hr x t).2 ht))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nn_marg {h : Space (n+1) → ℝ} (ph : ∀ x, 0 ≤ h x) (x : Space n) :
    0 ≤ marg r h x :=
  intervalIntegral.integral_nonneg_of_forall (neg_le_self (Real.sqrt_nonneg _)) (fun _ => ph _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mid_marg (hr : 0 < r) {f g h : Space (n+1) → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (pf : ∀ x ∈ ball 0 r, 0 < f x) (pg : ∀ x ∈ ball 0 r, 0 < g x)
    (ph : ∀ z, 0 ≤ h z)
    (hm : ∀ x ∈ ball 0 r, ∀ y ∈ ball 0 r, f x * g y ≤ h (mid x y) ^ 2)
    (x : Space n) (hx : x ∈ ball 0 r) (y : Space n) (hy : y ∈ ball 0 r) :
    marg r f x * marg r g y ≤ marg r h (mid x y) ^ 2 := by
  have wx := width_pos hx
  have wy := width_pos hy
  have wz := width_mid hx hy
  refine (midpoint_interval (neg_lt_self wx) (neg_lt_self wy)
    (cont_slice hf x) (cont_slice hg y) (cont_slice hh (mid x y))
    (fun s hs => pf _ ((slice_iff hr x s).2 hs))
    (fun t ht => pg _ ((slice_iff hr y t).2 ht)) ?_).trans ?_
  · intro s hs t ht
    rw [← join_mid]
    exact hm _ ((slice_iff hr x s).2 hs) _ ((slice_iff hr y t).2 ht)
  · have he : (-width r x + -width r y)/2 ≤ (width r x + width r y)/2 := by linarith
    apply pow_le_pow_left₀ (intervalIntegral.integral_nonneg_of_forall he (fun _ => ph _))
    exact intervalIntegral.integral_mono_interval (by linarith) he wz
      (Filter.Eventually.of_forall (fun _ => ph _)) ((cont_slice hh _).intervalIntegrable _ _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem midpoint_integral (hr : 0 < r) {f g h : Space n → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (pf : ∀ x ∈ ball 0 r, 0 < f x) (pg : ∀ x ∈ ball 0 r, 0 < g x)
    (ph : ∀ z, 0 ≤ h z)
    (hm : ∀ x ∈ ball 0 r, ∀ y ∈ ball 0 r, f x * g y ≤ h (mid x y) ^ 2) :
    (∫ x in ball 0 r, f x) * (∫ y in ball 0 r, g y) ≤ (∫ z in ball 0 r, h z) ^ 2 := by
  induction n with
  | zero =>
    have he := hm 0 (mem_ball_self hr) 0 (mem_ball_self hr)
    simpa [volume_euclideanSpace_eq_dirac, setIntegral_dirac, mem_ball_self hr, mid] using he
  | succ n ih =>
    rw [ball_integral_eq_marg hr hf, ball_integral_eq_marg hr hg, ball_integral_eq_marg hr hh]
    exact ih (cont_marg hf _) (cont_marg hg _) (cont_marg hh _)
      (pos_marg hr hf pf) (pos_marg hr hg pg) (nn_marg ph) (mid_marg hr hf hg hh pf pg ph hm)
end
end Bounty.Regular82.Convexity
end SourceConvexBall
section SourceConvexConcentration
namespace Bounty.Regular82.Convexity
open Set MeasureTheory Metric Real
open scoped Classical
noncomputable section
variable {n : ℕ} {r β R a : ℝ} {V g : Space n → ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Strong (r β : ℝ) (V : Space n → ℝ) : Prop :=
  ∀ x ∈ ball 0 r, ∀ y ∈ ball 0 r, 2 * V (mid x y) + β * ‖x-y‖^2 / 4 ≤ V x + V y
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Lip (r R : ℝ) (g : Space n → ℝ) : Prop :=
  ∀ x ∈ ball 0 r, ∀ y ∈ ball 0 r, |g x - g y| ≤ R * ‖x-y‖
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def mass (r : ℝ) (V : Space n → ℝ) := ∫ x in ball 0 r, exp (-V x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def mean (r : ℝ) (V g : Space n → ℝ) :=
  (∫ x in ball 0 r, exp (-V x) * g x) / mass r V
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def tilt (r : ℝ) (V g : Space n → ℝ) (s : ℝ) :=
  ∫ x in ball 0 r, exp (-V x) * exp (s * g x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mass_pos (hr : 0 < r) (hV : Continuous V) : 0 < mass r V := by
  have hi := integrable_ball (show Continuous (fun x => exp (-V x)) by fun_prop) r
  apply (integral_pos_iff_support_of_nonneg (fun _ => (exp_pos _).le) hi).2
  have hs : Function.support (fun x => exp (-V x)) = univ := by
    ext x
    simp [Function.mem_support, exp_ne_zero]
  change 0 < (volume.restrict (ball 0 r)) (Function.support (fun x => exp (-V x)))
  rw [hs, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  exact measure_ball_pos _ _ hr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem young_bound {d a s : ℝ} (hb : 0 < β) (ha : |a| ≤ R * d) :
    s * a ≤ β * d^2 / 4 + s^2 * R^2 / β := by
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left ha (abs_nonneg s)).trans ?_
  rw [← sub_le_iff_le_add', le_div_iff₀ hb]
  nlinarith only [sq_nonneg (β*d - 2 * |s| * R),
    congrArg (fun t : ℝ => t * R^2) (sq_abs s)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tilt_point (hb : 0 < β) (hV : Strong r β V) (hg : Lip r R g)
    (s : ℝ) (x : Space n) (hx : x ∈ ball 0 r) (y : Space n) (hy : y ∈ ball 0 r) :
    (exp (-V x) * exp (s * g x)) * (exp (-V y) * exp (-s * g y)) ≤
    (exp (-V (mid x y)) * exp (s^2 * R^2 / β / 2)) ^ 2 := by
  rw [sq]
  simp only [← exp_add, exp_le_exp]
  linarith only [hV x hx y hy, young_bound (s := s) hb (hg x hx y hy)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tilt_pair (hr : 0 < r) (hb : 0 < β) (hV : Continuous V) (hg : Continuous g)
    (hv : Strong r β V) (hl : Lip r R g) (s : ℝ) :
    tilt r V g s * tilt r V g (-s) ≤ mass r V ^ 2 * exp (s^2 * R^2 / β) := by
  have hi := midpoint_integral (f := fun x => exp (-V x) * exp (s * g x))
    (g := fun x => exp (-V x) * exp (-s * g x))
    (h := fun x => exp (-V x) * exp (s^2 * R^2 / β / 2)) hr
    (by fun_prop) (by fun_prop) (by fun_prop) (fun _ _ => by positivity)
    (fun _ _ => by positivity) (fun _ => by positivity) (tilt_point hb hv hl s)
  rw [integral_mul_const (exp (s^2 * R^2 / β / 2)), mul_pow,
    sq (exp _), ← exp_add, add_halves] at hi
  exact hi
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tilt_nonneg (r : ℝ) (V g : Space n → ℝ) (s : ℝ) : 0 ≤ tilt r V g s :=
  integral_nonneg fun _ => mul_nonneg (exp_pos _).le (exp_pos _).le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem integral_tilt (hV : Continuous V) (hg : Continuous g) (r s : ℝ) :
    IntegrableOn (fun x => exp (-V x) * exp (s * g x)) (ball 0 r) :=
  integrable_ball (by fun_prop) _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tilt_center_lower (hr : 0 < r) (hV : Continuous V) (hg : Continuous g) (s : ℝ) :
    mass r V ≤ tilt r V (fun x => g x - mean r V g) s := by
  let m := mean r V g
  have hmg : (∫ x in ball 0 r, exp (-V x) * (g x - m)) = 0 := by
    simp only [mul_sub]
    rw [integral_sub (integrable_ball (by fun_prop) _) (integrable_ball (by fun_prop) _),
      integral_mul_const, sub_eq_zero]
    exact (mul_div_cancel₀ _ (mass_pos hr hV).ne').symm
  calc
    mass r V = ∫ x in ball 0 r, s * (exp (-V x) * (g x - m)) + exp (-V x) := by
      rw [integral_add (integrable_ball (by fun_prop) _) (integrable_ball (by fun_prop) _),
        integral_const_mul, hmg, mul_zero, zero_add]; rfl
    _ ≤ _ := by
      apply integral_mono (integrable_ball (by fun_prop) _)
        (integral_tilt hV (hg.sub continuous_const) _ _)
      intro x
      dsimp only
      convert mul_le_mul_of_nonneg_left (add_one_le_exp (s*(g x-m))) (exp_pos (-V x)).le using 1
      ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tilt_center (hr : 0 < r) (hb : 0 < β) (hV : Continuous V) (hg : Continuous g)
    (hv : Strong r β V) (hl : Lip r R g) (s : ℝ) :
    tilt r V (fun x => g x - mean r V g) s ≤ mass r V * exp (s^2 * R^2 / β) := by
  let f := fun x => g x - mean r V g
  have hL : Lip r R f := by
    intro x hx y hy
    simpa only [f, sub_sub_sub_cancel_right] using hl x hx y hy
  apply le_of_mul_le_mul_right _ (mass_pos hr hV)
  refine (mul_le_mul_of_nonneg_left (tilt_center_lower hr hV hg (-s))
    (tilt_nonneg _ _ _ _)).trans ?_
  refine (tilt_pair hr hb hV (hg.sub continuous_const) hv hL s).trans ?_
  exact le_of_eq (by ring)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def tailMass (r : ℝ) (V g : Space n → ℝ) (a : ℝ) :=
  ∫ x in ball 0 r ∩ {x | a < |g x|}, exp (-V x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem chernoff {s : ℝ} (hV : Continuous V) (hg : Continuous g)
    (hs : 0 ≤ s) (a r : ℝ) :
    tailMass r V g a * exp (s*a) ≤ tilt r V g s + tilt r V g (-s) := by
  let S := ball 0 r ∩ {x | a < |g x|}
  have hm : MeasurableSet S :=
    measurableSet_ball.inter (isOpen_lt continuous_const hg.abs).measurableSet
  have hi := integral_tilt hV hg r s
  have hj := integral_tilt hV hg r (-s)
  have hk := integrable_ball (show Continuous (fun x => exp (-V x)) by fun_prop) r
  unfold tilt tailMass
  rw [← integral_mul_const, ← integral_add hi hj]
  refine le_trans ?_ (setIntegral_mono_set (hi.add hj) (Filter.Eventually.of_forall
    (fun x => add_nonneg (mul_nonneg (exp_pos _).le (exp_pos _).le)
      (mul_nonneg (exp_pos _).le (exp_pos _).le))) (Filter.Eventually.of_forall
        (fun _ hx => (show _ ∈ S from hx).1)))
  apply setIntegral_mono_on ((hk.mono_set inter_subset_left).mul_const _) ((hi.add hj).mono_set
    inter_subset_left) hm
  intro x hx
  have he : exp (s * a) ≤ exp (s * |g x|) :=
    exp_le_exp.2 (mul_le_mul_of_nonneg_left hx.2.le hs)
  dsimp only [Pi.add_apply]
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rcases le_total 0 (g x) with h | h
  · rw [abs_of_nonneg h] at he
    exact he.trans (le_add_of_nonneg_right (exp_pos _).le)
  · rw [abs_of_nonpos h, mul_neg, ← neg_mul] at he
    exact he.trans (le_add_of_nonneg_left (exp_pos _).le)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem concentration (hr : 0 < r) (hb : 0 < β) (hR : 0 < R) (hV : Continuous V)
    (hg : Continuous g) (hv : Strong r β V) (hl : Lip r R g) (ha : 0 < a) :
    tailMass r V (fun x => g x - mean r V g) a ≤
      2 * mass r V * exp (-β * a^2 / (4 * R^2)) := by
  let s := β * a / (2 * R^2)
  apply le_of_mul_le_mul_right _ (exp_pos (s*a))
  refine (chernoff hV (hg.sub continuous_const) (show 0 ≤ s by unfold s; positivity) a r).trans ?_
  refine (add_le_add (tilt_center hr hb hV hg hv hl s) (tilt_center hr hb hV hg hv hl (-s))).trans ?_
  rw [neg_sq, ← two_mul, ← mul_assoc, mul_assoc (2 * _), ← exp_add]
  have he : -β * a^2 / (4 * R^2) + s * a = s ^ 2 * R ^ 2 / β := by
    unfold s
    field_simp
    ring
  rw [he]
end
end Bounty.Regular82.Convexity
end SourceConvexConcentration
section SourceRoundIntegral
namespace Bounty.Regular82.Round82
open MeasureTheory Metric Set Bounty.Regular82.Convexity Real
noncomputable section
variable {t : ℕ} {r : ℝ} {V H : Space t → ℝ} {f : Space t → ℂ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ball_box (hr : r ≤ 1/2) : ball (0 : Space t) r ⊆ box (Fin t) (1/2) := by
  intro x hx
  rw [box_mem]
  intro i
  have hi : (x i)^2 ≤ ‖x‖^2 := by
    rw [coord_sq_sum]
    exact Matrix82.coord_sq x i
  rw [mem_ball_zero_iff] at hx
  exact (le_of_sq_le_sq (by rwa [sq_abs]) (norm_nonneg _)).trans (hx.le.trans hr)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem box_ball {a : ℝ} (hr : 0 < r) (_ha : 0 ≤ a)
    (h : (t:ℝ)*a^2 < r^2) : box (Fin t) a ⊆ ball (0 : Space t) r := by
  intro x hx
  rw [mem_ball_zero_iff]
  have hh : ‖x‖^2 ≤ (t:ℝ)*a^2 := by
    rw [coord_sq_sum]
    have hs := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => pow_le_pow_left₀ (abs_nonneg _) (box_mem.mp hx i) 2)
    simpa using hs
  exact lt_of_pow_lt_pow_left₀ 2 hr.le (hh.trans_lt h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mass_box (hr : 0 < r) (hV : Continuous V) {a C : ℝ} (ha : 0 ≤ a)
    (h : (t:ℝ)*a^2 < r^2) (hb : ∀ x ∈ box (Fin t) a, V x ≤ C) :
    (2*a)^t * exp (-C) ≤ mass r V := by
  have hi := integrable_ball (show Continuous (fun x => exp (-V x)) by fun_prop) r
  have hm := box_ball hr ha h
  unfold mass
  refine le_trans ?_ (setIntegral_mono_set hi (Filter.Eventually.of_forall
    (fun _ => (exp_pos _).le)) (Filter.Eventually.of_forall hm))
  have hc := box_compact (ι := Fin t) a
  have hconst : IntegrableOn (fun _ : Space t => exp (-C)) (box (Fin t) a) :=
    continuous_const.continuousOn.integrableOn_compact hc
  have he := setIntegral_mono_on hconst (hi.mono_set hm) hc.measurableSet
    (fun x hx => exp_le_exp.mpr (neg_le_neg (hb x hx)))
  simpa only [setIntegral_const, box_volume ha, Fintype.card_fin, smul_eq_mul] using he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem inside_lower (hV : Continuous V) (hH : Continuous H) (hf : Continuous f)
    {K : ℝ} (hr : 0 < r)
    (hg : 7/8 * mass r V ≤ ∫ x in ball 0 r ∩ {x | H x = 0}, exp (-V x))
    (hs : (∫ x in ball 0 r, exp (-V x) * exp (K * H x ^ 2)) ≤ mass r V * (5/4))
    (hp : ∀ x, 2 * ({x | H x = 0} : Set (Space t)).indicator
        (fun x => exp (-V x)) x ≤
      (f x).re + 17/16 * (exp (-V x) * exp (K * H x ^ 2))) :
    mass r V / 4 < (∫ x in ball 0 r, f x).re := by
  have hm : MeasurableSet {x | H x = 0} := (isClosed_eq hH continuous_const).measurableSet
  have hi := integrable_ball (show Continuous (fun x => exp (-V x)) by fun_prop) r
  have hk := integrable_ball (show Continuous (fun x => exp (-V x) * exp (K * H x ^ 2)) by
    fun_prop) r
  have hj : Integrable f (volume.restrict (ball 0 r)) :=
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  have he := integral_mono ((Integrable.indicator hi hm).const_mul 2)
    (hj.re.add (hk.const_mul (17/16))) hp
  simp only [Pi.add_apply] at he
  rw [integral_const_mul, setIntegral_indicator hm, integral_add hj.re (hk.const_mul _),
    integral_const_mul, integral_re hj] at he
  rw [RCLike.re_to_complex] at he
  linarith [mass_pos hr hV]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem integral_nonzero (hf : Continuous f) (hr : r ≤ 1/2) {A : ℝ}
    (hA : 0 ≤ A) (hi : A < (∫ x in ball 0 r, f x).re)
    (ho : ∀ x ∈ box (Fin t) (1/2) \ ball 0 r, ‖f x‖ ≤ A) :
    (∫ x in box (Fin t) (1/2), f x) ≠ 0 := by
  have hc := box_compact (ι := Fin t) (1/2)
  have hfin : volume (box (Fin t) (1/2)) < ⊤ := hc.measure_lt_top
  have hfin' : volume (box (Fin t) (1/2) \ ball 0 r) < ⊤ :=
    lt_of_le_of_lt (measure_mono Set.sdiff_subset) hfin
  have hu := norm_setIntegral_le_of_norm_le_const hfin' ho
  have hμ : volume.real (box (Fin t) (1/2) \ ball 0 r) ≤ 1 := by
    refine (measureReal_mono Set.sdiff_subset hfin.ne).trans ?_
    rw [box_volume (by norm_num)]
    norm_num
  have h := hu.trans (mul_le_of_le_one_right hA hμ)
  intro he
  rw [setIntegral_sdiff measurableSet_ball (hf.continuousOn.integrableOn_compact hc)
    (ball_box hr), he, zero_sub, norm_neg] at h
  exact hi.not_ge ((Complex.re_le_norm _).trans h)
end
end Bounty.Regular82.Round82
end SourceRoundIntegral
section SourceConvexCos
namespace Bounty.Regular82.Convexity
open Set MeasureTheory Real
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def clip (t : ℝ) := max (-(1/2 : ℝ)) (min (1/2 : ℝ) t)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def slopeRem (t : ℝ) := tan (clip t) - clip t
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def remInt (x : ℝ) := ∫ t in (0:ℝ)..x, slopeRem t
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clip_mem (x : ℝ) : |clip x| ≤ 1/2 := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clip_bound (x : ℝ) : |clip x| ≤ |x| := by
  unfold clip
  rcases le_total x (1/2) with h | h
  · rw [min_eq_right h]
    rcases le_total (-(1/2 : ℝ)) x with h' | h'
    · rw [max_eq_right h']
    · rw [max_eq_left h', abs_of_neg (show -(1/2:ℝ) < 0 by norm_num),
        abs_of_neg (by linarith : x < 0)]
      linarith
  · rw [min_eq_left h, max_eq_right (by norm_num : -(1/2:ℝ) ≤ 1/2),
      abs_of_pos (by norm_num : (0:ℝ) < 1/2), abs_of_pos (by linarith : 0 < x)]
    exact h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem half_cos {x : ℝ} (hx : |x| ≤ 1/2) : 1/2 ≤ cos x := by
  have hb := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at hb
  linarith [one_sub_sq_div_two_le_cos (x := x)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pos_cos {x : ℝ} (hx : |x| ≤ 1/2) : 0 < cos x := by
  linarith [half_cos hx]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cont_slopeRem : Continuous slopeRem := by
  have hc : Continuous clip := by unfold clip; fun_prop
  exact continuous_iff_continuousAt.2 fun x =>
    (((hasDerivAt_tan (pos_cos (clip_mem x)).ne').continuousAt.comp
      (x := x) hc.continuousAt).sub hc.continuousAt)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mono_slopeRem : Monotone slopeRem := by
  let I := Icc (-(1/2 : ℝ)) (1/2)
  have hd : DifferentiableOn ℝ (fun x : ℝ => tan x - x) I := by
    intro x hx
    exact ((hasDerivAt_tan (pos_cos (abs_le.2 hx)).ne').sub (hasDerivAt_id x)).differentiableAt
      |>.differentiableWithinAt
  have hm : MonotoneOn (fun x : ℝ => tan x - x) I := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hd.continuousOn (hd.mono interior_subset)
    intro x hx
    have hp := pos_cos (abs_le.2 (show x ∈ I from interior_subset hx))
    rw [deriv_tan_sub_id x hp.ne', sub_nonneg, le_div_iff₀ (sq_pos_of_pos hp), one_mul]
    exact cos_sq_le_one _
  intro x y h
  exact hm (abs_le.1 (clip_mem x)) (abs_le.1 (clip_mem y))
    (max_le_max le_rfl (min_le_min le_rfl h))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem remInt_deriv (x : ℝ) : HasDerivAt remInt (slopeRem x) x :=
  intervalIntegral.integral_hasDerivAt_right (cont_slopeRem.intervalIntegrable _ _)
    cont_slopeRem.stronglyMeasurable.stronglyMeasurableAtFilter cont_slopeRem.continuousAt
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem remInt_diff : Differentiable ℝ remInt :=
  fun x => (remInt_deriv x).differentiableAt
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem remInt_mid (x y : ℝ) :
    2 * remInt ((x+y)/2) ≤ remInt x + remInt y := by
  have hm : Monotone (deriv remInt) := by
    simpa [show deriv remInt = slopeRem from funext fun t => (remInt_deriv t).deriv] using
      mono_slopeRem
  have h := (hm.convexOn_univ_of_deriv remInt_diff).2 (mem_univ x) (mem_univ y)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    show (1/2:ℝ)*x + 1/2*y = (x+y)/2 by ring] at h
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem interval_abs {t x : ℝ} (ht : t ∈ uIcc 0 x) : |t| ≤ |x| := by
  rw [abs_le]
  exact ⟨(le_min (neg_nonpos.2 (abs_nonneg _)) (neg_abs_le x)).trans ht.1,
    ht.2.trans (max_le (abs_nonneg _) (le_abs_self _))⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem remInt_upper (x : ℝ) : remInt x ≤ 3 * x^2 := by
  have hb (t : ℝ) (ht : t ∈ uIoc 0 x) : ‖slopeRem t‖ ≤ 3 * |x| := by
    have hh := (clip_bound t).trans (interval_abs (uIoc_subset_uIcc ht))
    have hc := half_cos (clip_mem t)
    have hy : |tan (clip t)| ≤ 2 * |clip t| := by
      rw [tan_eq_sin_div_cos, abs_div, abs_of_pos (pos_cos (clip_mem t)),
        div_le_iff₀ (pos_cos (clip_mem t))]
      nlinarith only [abs_sin_le_abs (x := clip t), mul_le_mul_of_nonneg_left hc
        (abs_nonneg (clip t))]
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (by linarith)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [Real.norm_eq_abs, sub_zero, mul_assoc, ← sq, sq_abs] at h
  exact (le_abs_self _).trans h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem remInt_eq {x : ℝ} (hx : |x| ≤ 1/2) :
    remInt x = -log (cos x) - x^2/2 := by
  let f := fun t => -log (cos t) - t^2/2
  have hd (t : ℝ) (ht : t ∈ uIcc 0 x) : HasDerivAt f (slopeRem t) t := by
    have hu := (interval_abs ht).trans hx
    have he : clip t = t := by
      unfold clip
      rw [min_eq_right (abs_le.1 hu).2, max_eq_right (abs_le.1 hu).1]
    have hc := (hasDerivAt_cos t).log (pos_cos hu).ne'
    convert hc.neg.sub (((hasDerivAt_id' t).pow 2).div_const 2) using 1
    simp only [slopeRem, he, tan_eq_sin_div_cos]
    push_cast
    ring
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (cont_slopeRem.intervalIntegrable _ _)
  simpa [remInt, f] using e
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def cosPot (u : ℝ) := (π*u)^2 + remInt (π*u) + remInt (-(π*u))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cosPot_even (u : ℝ) : cosPot (-u) = cosPot u := by
  simp only [cosPot, mul_neg, neg_neg, neg_sq]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cosPot_continuous : Continuous cosPot := by
  have hc := remInt_diff.continuous
  unfold cosPot
  fun_prop
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cosPot_upper (u : ℝ) : cosPot u ≤ 7 * π^2 * u^2 := by
  unfold cosPot
  nlinarith only [remInt_upper (π*u), remInt_upper (-(π*u))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cosPot_mid (u v : ℝ) :
    2 * cosPot ((u+v)/2) + π^2 * (u-v)^2/2 ≤ cosPot u + cosPot v := by
  unfold cosPot
  rw [show π * ((u+v)/2) = (π*u+π*v)/2 by ring,
    show -((π*u+π*v)/2) = (-(π*u) + -(π*v))/2 by ring]
  linarith only [remInt_mid (π*u) (π*v), remInt_mid (-(π*u)) (-(π*v))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cosPot_exp {u : ℝ} (hu : |u| ≤ 1/8) : exp (-cosPot u) = cos (π*u)^2 := by
  have hc : |π*u| ≤ 1/2 := by
    rw [abs_mul, abs_of_pos pi_pos]
    nlinarith [mul_le_mul_of_nonneg_left hu pi_pos.le, pi_lt_four]
  unfold cosPot
  rw [remInt_eq hc, remInt_eq (show |-(π*u)| ≤ 1/2 from (abs_neg _).trans_le hc),
    cos_neg, neg_sq]
  rw [show -((π*u)^2 + (-log (cos (π*u)) - (π*u)^2/2) +
    (-log (cos (π*u)) - (π*u)^2/2)) = log (cos (π*u)) + log (cos (π*u)) by ring,
    exp_add, exp_log (pos_cos hc), sq]
end
end Bounty.Regular82.Convexity
end SourceConvexCos
section SourceConvexPotential
namespace Bounty.Regular82.Convexity
open MeasureTheory Set Metric Real Finset Matrix82
open scoped Classical
noncomputable section
variable {ι κ : Type} [Fintype ι] [Fintype κ] {t : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def potential (Z : ι → κ → ℤ) (n : ℕ) (v : EuclideanSpace ℝ ι) : ℝ :=
  (7*n:ℝ) * ∑ j, cosPot (form Z v j)
omit [Fintype κ] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem continuous_form (Z : ι → κ → ℤ) (j : κ) :
    Continuous (fun v : EuclideanSpace ℝ ι => form Z v j) := by
  unfold form
  exact continuous_finsetSum _ fun i _ => continuous_const.mul
    ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem potential_continuous (Z : ι → κ → ℤ) (n : ℕ) :
    Continuous (potential Z n) :=
  continuous_const.mul (continuous_finsetSum _ fun j _ =>
    cosPot_continuous.comp (continuous_form Z j))
omit [Fintype κ] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem neg_form (Z : ι → κ → ℤ) (v : EuclideanSpace ℝ ι) (j : κ) :
    form Z (-v).ofLp j = -form Z v j := by
  simp [form, sum_neg_distrib]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem potential_even (Z : ι → κ → ℤ) (n : ℕ) (v : EuclideanSpace ℝ ι) :
    potential Z n (-v) = potential Z n v := by
  simp only [potential, neg_form, cosPot_even]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem potential_upper (Z : ι → κ → ℤ) (n : ℕ) (v : EuclideanSpace ℝ ι) :
    potential Z n v ≤ 49 * π^2 * n * ∑ j, (form Z v j)^2 := by
  unfold potential
  refine (mul_le_mul_of_nonneg_left
    (sum_le_sum (fun j _ => cosPot_upper (form Z v j))) (by positivity)).trans_eq ?_
  rw [← mul_sum]
  ring
omit [Fintype κ] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sub_form (Z : ι → κ → ℤ) (v w : EuclideanSpace ℝ ι) (j : κ) :
    form Z (v-w).ofLp j = form Z v j - form Z w j := by
  simp [form, mul_sub, sum_sub_distrib]
omit [Fintype κ] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mid_form (Z : Fin t → κ → ℤ) (v w : Space t) (j : κ) :
    form Z (mid v w) j = (form Z v j + form Z w j)/2 := by
  simp only [form, mid, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
    ← sum_add_distrib, sum_div]
  apply sum_congr rfl
  intro i _
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem potential_strong (Z : Fin t → κ → ℤ) (n : ℕ) (r : ℝ) {A : ℝ}
    (hlow : ∀ u : Fin t → ℝ, A * (∑ i, (u i)^2) ≤ ∑ j, (form Z u j)^2) :
    Strong r (14 * n * π^2 * A) (potential Z n) := by
  intro x _ y _
  have ha : A * ‖x-y‖^2 ≤ ∑ j, (form Z (x-y).ofLp j)^2 := by
    simpa only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using hlow (x-y).ofLp
  have hb (j : κ) :
      2 * cosPot (form Z (mid x y) j) + (π^2 / 2) * (form Z (x-y).ofLp j)^2 ≤
        cosPot (form Z x j) + cosPot (form Z y j) := by
    rw [mid_form, sub_form]
    linarith only [cosPot_mid (form Z x j) (form Z y j)]
  have h := sum_le_sum (s := univ) (fun j _ => hb j)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum] at h
  unfold potential
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ (7:ℝ)*n by positivity),
    mul_le_mul_of_nonneg_left ha (show 0 ≤ (7:ℝ)*n * (π^2/2) by positivity)]
omit [Fintype κ] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem form_lip (Z : Fin t → κ → ℤ) (r : ℝ) (j : κ)
    (hz : ∀ i, |(Z i j : ℝ)| ≤ 1) :
    Lip r (√(t : ℝ)) (fun x => form Z x j) := by
  intro x _ y _
  have hh : (∑ i, (Z i j : ℝ)^2) ≤ (t : ℝ) := by
    calc
      _ ≤ ∑ _ : Fin t, (1:ℝ) := by
        apply sum_le_sum
        intro i _
        simpa using pow_le_pow_left₀ (abs_nonneg _) (hz i) 2
      _ = _ := by simp
  rw [← sub_form, ← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, mul_pow,
    sq_sqrt (by positivity), EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  exact (sum_mul_sq_le_sq_mul_sq univ (fun i => (Z i j:ℝ)) (fun i => (x-y) i)).trans
    (mul_le_mul_of_nonneg_right hh (by positivity))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mean_zero (r : ℝ) {V g : Space t → ℝ}
    (hV : ∀ x, V (-x) = V x) (hg : ∀ x, g (-x) = -g x) : mean r V g = 0 := by
  let F := (ball 0 r).indicator (fun x => exp (-V x) * g x)
  have ho (x : Space t) : F (-x) = -F x := by
    simp only [F, indicator, mem_ball_zero_iff, norm_neg, hV, hg, mul_neg]
    split <;> simp
  have he := integral_neg_eq_self F volume
  simp_rw [ho] at he
  rw [integral_neg] at he
  rw [mean, ← integral_indicator measurableSet_ball]
  exact div_eq_zero_iff.2 (Or.inl (show (∫ x, F x) = 0 by linarith))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mean_form (Z : Fin t → κ → ℤ) (n : ℕ) (r : ℝ) (j : κ) :
    mean r (potential Z n) (fun x => form Z x j) = 0 :=
  mean_zero r (potential_even Z n) (fun x => neg_form Z x j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem form_concentration (Z : Fin t → κ → ℤ) (n : ℕ) {r β a : ℝ}
    (hr : 0 < r) (hb : 0 < β) (ht : 0 < t) (ha : 0 < a)
    (hv : Strong r β (potential Z n)) (j : κ) (hz : ∀ i, |(Z i j : ℝ)| ≤ 1) :
    tailMass r (potential Z n) (fun x => form Z x j) a ≤
      2 * mass r (potential Z n) * exp (-β * a^2 / (4 * t)) := by
  have h := concentration hr hb (sqrt_pos.2 (by exact_mod_cast ht)) (potential_continuous Z n)
    (continuous_form Z j) hv (form_lip Z r j hz) ha
  simpa only [mean_form, sub_zero, sq_sqrt (Nat.cast_nonneg _)] using h
end
end Bounty.Regular82.Convexity
end SourceConvexPotential
section SourceRoundRatio
namespace Bounty.Regular82.Round82
open Real Matrix82 Convexity Finset
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def err (n : ℕ) : ℝ := (n+1:ℝ) * (1/2:ℝ)^(n+1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def loss (n : ℕ) : ℝ := 196 * n * π^2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ratio (x : ℝ) (n : ℕ) (u : ℝ) : ℂ :=
  φ x n u * exp (7*n*cosPot u)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ratio_eq {u : ℝ} (hu : |u| ≤ 1/8) (x : ℝ) (n : ℕ) :
    ratio x n u = centered x n u := by
  have h : kernel u ^ (7*n) * exp (7*n*cosPot u) = 1 := by
    rw [kernel, ← cosPot_exp hu, ← exp_nat_mul, ← exp_add]
    push_cast
    rw [show 7 * (n:ℝ) * -cosPot u + 7*n*cosPot u = 0 by ring, exp_zero]
  rw [ratio, φ, mul_assoc, ← Complex.ofReal_pow, ← Complex.ofReal_mul, h,
    Complex.ofReal_one, mul_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ratio_near {x u : ℝ} (hx : |x| ≤ 1) (hu : |u| ≤ 1/16) (n : ℕ) :
    ‖ratio x n u - 1‖ ≤ err n := by
  rw [ratio_eq (by linarith : |u| ≤ 1/8)]
  exact centered_near hx hu n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ratio_bound {x : ℝ} (hx : |x| ≤ 1) (u : ℝ) {n : ℕ} (hn : 41 ≤ n) :
    ‖ratio x n u‖ ≤ exp (err n + loss n * clip u ^ 2) := by
  by_cases hu : |u| ≤ 1/16
  · have h := norm_sub_norm_le (ratio x n u) 1
    rw [norm_one] at h
    have hl : 0 ≤ loss n * clip u ^ 2 := by unfold loss; positivity
    apply le_trans _ (add_one_le_exp _)
    linarith [ratio_near hx hu n]
  · have hp : u^2 ≤ 4 * clip u ^ 2 := by
      rw [clip, max_eq_left (by linarith : 0 ≤ |u| - 1/32)]
      nlinarith [sq_abs u, mul_nonneg (by linarith : 0 ≤ |u| - 1/16)
        (abs_nonneg u)]
    have he : ‖φ x n u‖ ≤ 1 := by
      refine (φ_decay hx hn u).trans (Real.exp_le_one_iff.mpr ?_)
      exact mul_nonpos_of_nonpos_of_nonneg (by simp) (sq_nonneg _)
    rw [ratio, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    apply (mul_le_of_le_one_left (exp_pos _).le he).trans
    apply exp_le_exp.mpr
    apply le_add_of_nonneg_of_le (by unfold err; positivity)
    unfold loss
    linarith only [mul_le_mul_of_nonneg_left (cosPot_upper u) (by positivity : 0 ≤ 7*(n:ℝ)),
      mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 49 * (n:ℝ) * π^2)]
variable {ι κ : Type} [Fintype ι] [Fintype κ] (Z : ι → κ → ℤ)
    {x : κ → ℝ} {n : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prod_ratio (x : κ → ℝ) (n : ℕ) (v : EuclideanSpace ℝ ι) :
    ∏ j, ratio (x j) n (form Z v j) =
      F Z x n v * exp (potential Z n v) := by
  simp only [ratio, F, potential, Finset.prod_mul_distrib, Finset.mul_sum, Real.exp_sum,
    Complex.ofReal_prod]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ratio_good (hx : ∀ j, |x j| ≤ 1)
    (hc : exp (Fintype.card κ * err n) ≤ 17/16)
    {v : EuclideanSpace ℝ ι} (hv : G Z v = 0) :
    15/16 * exp (-potential Z n v) ≤ (F Z x n v).re := by
  let a := fun j => ratio (x j) n (form Z v j)
  have h : ‖∏ j, a j - 1‖ ≤ 1/16 := by
    have he := Finset.norm_prod_one_add_sub_one_le Finset.univ (fun j => a j - 1)
    simp only [show ∀ j, 1 + (a j - 1) = a j from fun j => by ring] at he
    apply he.trans
    apply le_trans _ (by linarith : exp (Fintype.card κ * err n) - 1 ≤ 1/16)
    refine sub_le_sub ?_ le_rfl
    apply Real.exp_le_exp.mpr
    have hh := sum_le_sum (s := Finset.univ) (fun j _ => ratio_near (hx j)
      (show |form Z v j| ≤ 1/16 by linarith [(G_zero Z v).mp hv j]) n)
    simpa only [sum_const, card_univ, nsmul_eq_mul] using hh
  have h' := (Complex.abs_re_le_norm _).trans h
  unfold a at h'
  rw [prod_ratio, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero] at h'
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  linarith [(abs_le.mp h').1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ratio_global (hx : ∀ j, |x j| ≤ 1) (hn : 41 ≤ n)
    (hc : exp (Fintype.card κ * err n) ≤ 17/16)
    (v : EuclideanSpace ℝ ι) :
    ‖F Z x n v‖ ≤ 17/16 * (exp (-potential Z n v) * exp (loss n * G Z v ^ 2)) := by
  have h := Finset.prod_le_prod₀ (s := Finset.univ)
    (fun j _ => norm_nonneg (ratio (x j) n (form Z v j)))
    (fun j _ => ratio_bound (hx j) _ hn)
  rw [← Complex.norm_prod, prod_ratio, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (exp_pos _), ← Real.exp_sum, sum_add_distrib, sum_const, card_univ,
    nsmul_eq_mul, ← mul_sum, ← G_sq, exp_add] at h
  have h' := h.trans (mul_le_mul_of_nonneg_right hc (exp_pos _).le)
  rw [exp_neg, mul_comm (exp _)⁻¹, ← mul_assoc, ← div_eq_mul_inv,
    le_div_iff₀ (exp_pos _)]
  exact h'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pointwise (hx : ∀ j, |x j| ≤ 1) (hn : 41 ≤ n)
    (hc : exp (Fintype.card κ * err n) ≤ 17/16)
    (v : EuclideanSpace ℝ ι) :
    2 * ({w | G Z w = 0} : Set (EuclideanSpace ℝ ι)).indicator
        (fun w => exp (-potential Z n w)) v ≤
      (F Z x n v).re + 17/16 * (exp (-potential Z n v) * exp (loss n * G Z v ^ 2)) := by
  by_cases h : G Z v = 0
  · rw [Set.indicator_of_mem (show v ∈ {w | G Z w = 0} from h), h]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Real.exp_zero, mul_one]
    linarith [ratio_good Z hx hc h]
  · rw [Set.indicator_of_notMem (show v ∉ {w | G Z w = 0} from h), mul_zero]
    linarith [(abs_le.mp ((Complex.abs_re_le_norm _).trans (ratio_global Z hx hn hc v))).1]
end
end Bounty.Regular82.Round82
end SourceRoundRatio
