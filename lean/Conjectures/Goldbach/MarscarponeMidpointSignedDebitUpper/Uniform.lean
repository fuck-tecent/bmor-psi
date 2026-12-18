import Conjectures.Goldbach.MarscarponeMidpointSignedDebitUpper.Twist

namespace SignedDebit
open Filter Finset MidpointWindow MidpointRows
open scoped Topology Classical
noncomputable section

structure Case (B : ℝ) where
  N : ℕ
  q : ℕ
  inst : Fact q.Prime
  hq : eligible B N q

variable {B : ℝ}

instance (j : Case B) : Fact j.q.Prime := j.inst

def seq (B : ℝ) := comap (@Case.N B) atTop

theorem tendN : Tendsto (fun j : Case B => (j.N:ℝ)) (seq B) atTop :=
  tendsto_natCast_atTop_atTop.comp tendsto_comap

theorem qsmall (B : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ (q : ℕ) [Fact q.Prime], eligible B N q →
      (q:ℝ) ≤ (N:ℝ)^(1/4:ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop B (show 0 < (1/4:ℝ) by norm_num)).comp_tendsto
    tendsto_natCast_atTop_atTop
  filter_upwards [h.def one_pos] with N hN
  intro q inst hq
  apply hq.2.1.trans
  change ‖Real.log N ^ B‖ ≤ 1 * ‖(N:ℝ)^(1/4:ℝ)‖ at hN
  rw [one_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)^(1/4:ℝ))] at hN
  exact (le_abs_self _).trans hN

theorem mod_size (B : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ (q : ℕ) [Fact q.Prime], eligible B N q →
      0 < N*q ∧ ((N*q:ℕ):ℝ) ≤ (N:ℝ)^(2:ℝ) := by
  filter_upwards [qsmall B,eventually_ge_atTop (2:ℕ)] with N hs hn
  intro q inst hq
  refine ⟨Nat.mul_pos (by omega) inst.out.pos,?_⟩
  have hn₁ : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hq' := (hs q hq).trans (Real.rpow_le_rpow_of_exponent_le hn₁
    (show (1/4:ℝ) ≤ 1 by norm_num))
  rw [Real.rpow_one] at hq'
  rw [Nat.cast_mul,Real.rpow_two,sq]
  exact mul_le_mul_of_nonneg_left hq' (Nat.cast_nonneg N)

theorem size_case : ∀ᶠ j : Case B in seq B, 0 < j.N*j.q ∧
    ((j.N*j.q:ℕ):ℝ) ≤ (j.N:ℝ)^(2:ℝ) := by
  filter_upwards [(tendsto_comap (f := @Case.N B)).eventually (mod_size B)] with j hj
  exact hj j.q j.hq

theorem twist_limit {x y : ℝ} (hx : k ≤ x) (hxy : x < y) (hy : y ≤ yStar) (cl : ℝ → Prop) :
    Tendsto (fun j : Case B => ∑ p ∈ cell j.N cl x y, signq j.q p / p)
      (seq B) (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := sign_reciprocal
  have hk : 0 < k := by norm_num [k]
  have hgap : 0 < k-1/8 := by norm_num [k]
  have he := ((isLittleO_log_rpow_rpow_atTop 2 hgap).tendsto_div_nhds_zero.comp
    (tendN (B := B))).const_mul (2*C)
  rw [mul_zero] at he
  apply squeeze_zero_norm' _ he
  filter_upwards [(tendsto_comap (f := @Case.N B)).eventually (qsmall B),
    tendN.eventually_gt_atTop 1,((tendsto_rpow_atTop hk).comp tendN).eventually_ge_atTop 10]
    with j hq hN hlarge
  let X : ℝ := j.N
  let n := ⌊X^(1/4:ℝ)⌋₊
  let A := primeCut (X^x) (cl x)
  let R := primeCut (X^y) (cl y)
  change 1 < X at hN
  change 10 ≤ X^k at hlarge
  have hX : 0 < X := by linarith
  have har : A ≤ R := cut_mono hN hxy cl
  have hqn : j.q ≤ n := Nat.le_floor (hq j.q j.hq)
  have hrn : R ≤ n := Nat.le_floor ((cutoff_le (by positivity : 0 < X^y) (cl y)).trans
    (Real.rpow_le_rpow_of_exponent_le hN.le (hy.trans (by norm_num [yStar]))))
  have ha : X^k / 2 ≤ (A:ℝ) := by
    have hb : X^x ≤ ((A+1:ℕ):ℝ) := le_of_not_gt fun hh =>
      (Nat.not_succ_le_self A) (cutoff_lt (by positivity) hh (cl x))
    push_cast at hb
    linarith [Real.rpow_le_rpow_of_exponent_le hN.le hx]
  have ha' : 4 ≤ A := by exact_mod_cast (show (4:ℝ) ≤ A by linarith)
  have ht := h j.q j.hq.1 n A R hqn ha' har hrn
  have hset : cell X cl x y = (Ioc A R).filter Nat.Prime := by
    ext p
    rw [cell_iff,mem_filter,mem_Ioc,and_comm]
  have hn : (n:ℝ) ≤ X^(1/4:ℝ) := Nat.floor_le (by positivity)
  have hs : Real.sqrt n ≤ X^(1/8:ℝ) := by
    apply (Real.sqrt_le_sqrt hn).trans_eq
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hX.le]
    norm_num
  have hn' : (n:ℝ) ≤ X := hn.trans ((Real.rpow_le_rpow_of_exponent_le hN.le
    (by norm_num : (1/4:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have hl := Real.log_le_log (by exact_mod_cast (show 0 < n by omega) : (0:ℝ) < n) hn'
  change ‖∑ p ∈ cell X cl x y, signq j.q p / p‖ ≤ 2*C * (Real.log X ^ (2:ℝ)/X^(k-1/8))
  rw [Real.norm_eq_abs,hset,Real.rpow_two,Real.rpow_sub hX]
  refine ht.trans ?_
  calc
    _ ≤ C*X^(1/8:ℝ)*Real.log X ^2 / (X^k/2) :=
      div_le_div₀ (by positivity)
        (mul_le_mul (mul_le_mul_of_nonneg_left hs hC.le)
          (pow_le_pow_left₀ (Real.log_natCast_nonneg n) hl 2) (sq_nonneg _) (by positivity))
        (by positivity) ha
    _ = _ := by field_simp

theorem inert_limit {x y : ℝ} (hx : k ≤ x) (hxy : x < y) (hy : y ≤ yStar) (cl : ℝ → Prop) :
    Tendsto (fun j : Case B => ∑ p ∈ clean j.N (j.N*j.q) cl x y, (1-signq j.q p)/p)
      (seq B) (𝓝 (Real.log (y/x))) := by
  have hx₀ := lt_of_lt_of_le (by norm_num [k] : 0 < k) hx
  have h₁ := clean_limit tendN (size_case (B := B)) hx₀ cl (fun _ p => 1/(p:ℝ))
    (Eventually.of_forall fun _ _ _ => le_of_eq (abs_of_nonneg (by positivity)))
    ((cell_limit hx₀ hxy cl).comp tendN)
  have h₂ := clean_limit tendN (size_case (B := B)) hx₀ cl (fun j p => signq j.q p/p)
    (Eventually.of_forall fun j p _ => by
      rw [abs_div,abs_of_nonneg (show (0:ℝ) ≤ p from Nat.cast_nonneg p)]
      exact div_le_div_of_nonneg_right (sign_bound _ _) (Nat.cast_nonneg _))
    (twist_limit hx hxy hy cl)
  simpa only [sub_zero,sub_div,sum_sub_distrib] using h₁.sub h₂

end
end SignedDebit
