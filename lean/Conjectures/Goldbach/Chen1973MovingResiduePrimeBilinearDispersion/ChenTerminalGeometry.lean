import Mathlib
open Finset Filter
namespace ChenMoving

def terminalLevel (X P : ℕ) := Nat.log 2 (X/P)+1

theorem terminal_level_bounds {X P : ℕ} (hp : 0<P) (hx : P≤X) :
    X/P < 2^terminalLevel X P ∧ P*2^terminalLevel X P ≤ 2*X ∧
    ∀ q m : ℕ, P≤q → m≤(X-1)/q → m≤2^terminalLevel X P := by
  have hpos : 0<X/P := Nat.div_pos hx hp
  have low := Nat.lt_pow_succ_log_self (by decide : 1<2) (X/P)
  have high := Nat.pow_log_le_self 2 hpos.ne'
  refine ⟨low,?_,?_⟩
  · calc
      P*2^terminalLevel X P = 2*(P*2^(Nat.log 2 (X/P))) := by
        rw [terminalLevel,pow_succ]; ring
      _ ≤ 2*(P*(X/P)) := by gcongr
      _ ≤ 2*X := by gcongr; exact Nat.mul_div_le X P
  · intro q m hq hm
    exact hm.trans (((Nat.div_le_div_right (Nat.sub_le X 1)).trans
      (Nat.div_le_div_left hq hp)).trans low.le)

theorem nat_log_two_growth (X : ℕ) (hx : 1≤X) :
    (Nat.log 2 X:ℝ) ≤ 2*Real.log (X:ℝ) := by
  have b := Real.natLog_le_logb X 2
  have hr : 0 ≤ Real.log (X:ℝ) := Real.log_nonneg (by exact_mod_cast hx)
  have d : (1/2:ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h ⊢
    linarith
  change _ ≤ Real.log (X:ℝ)/Real.log 2 at b
  apply b.trans
  apply (div_le_iff₀ (by positivity : 0<Real.log 2)).mpr
  nlinarith only [mul_le_mul_of_nonneg_left d hr]

theorem terminal_level_log_bound {X P : ℕ} (hx : 1≤X) :
    ((terminalLevel X P:ℕ):ℝ)+1 ≤ 2*Real.log (X:ℝ)+2 := by
  have a : (Nat.log 2 (X/P):ℝ) ≤ Nat.log 2 X := by
    exact_mod_cast Nat.log_mono_right (b:=2) (Nat.div_le_self X P)
  unfold terminalLevel
  push_cast
  linarith [nat_log_two_growth X hx]

theorem mem_binary_interval {q : ℕ} (hq : 0<q) :
    q∈Ioc (2^(Nat.log 2 q)-1) ((2^(Nat.log 2 q)-1)+2^(Nat.log 2 q)) := by
  have low := Nat.pow_log_le_self 2 hq.ne'
  have high := Nat.lt_pow_succ_log_self (by decide : 1<2) q
  have pos : 0<2^(Nat.log 2 q) := by positivity
  rw [pow_succ] at high
  exact mem_Ioc.mpr ⟨by omega, by omega⟩

theorem terminal_balance (a : ℝ) :
    ∀ᶠ X : ℕ in atTop, ∀ P : ℕ, 0<P →
      (X:ℝ)^(1/10:ℝ) ≤ 2*(P:ℝ) → (P:ℝ) ≤ (X:ℝ)^(1/3:ℝ) →
      P ≤ X ∧
      1 ≤ (Real.log (X:ℝ))^(-a)*Real.sqrt (P:ℝ) ∧
      1 ≤ (Real.log (X:ℝ))^(-a)*Real.sqrt ((2^terminalLevel X P:ℕ):ℝ) := by
  have small := (isLittleO_log_rpow_rpow_atTop (2*a) (show 0<(1/10:ℝ) by norm_num)).bound
    (c:=1/2) (by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop (R:=ℝ) small,eventually_ge_atTop 2] with X h hX
  intro P hP lo hi
  have x1 : (1:ℝ) ≤ X := by exact_mod_cast (show 1≤X by omega)
  have lp : 0<Real.log (X:ℝ) := Real.log_pos (by exact_mod_cast (show 1<X by omega))
  have ln := Real.rpow_nonneg lp.le (2*a)
  have xn := Real.rpow_nonneg (Nat.cast_nonneg X) (1/10:ℝ)
  change ‖(Real.log (X:ℝ))^(2*a)‖ ≤ 1/2*‖(X:ℝ)^(1/10:ℝ)‖ at h
  rw [Real.norm_eq_abs,abs_of_nonneg ln,Real.norm_eq_abs,abs_of_nonneg xn] at h
  have sq : ((Real.log (X:ℝ))^a)^2 ≤ P := by
    rw [show ((Real.log (X:ℝ))^a)^2 = (Real.log (X:ℝ))^(2*a) by
      rw [mul_comm (2:ℝ) a,Real.rpow_mul lp.le,Real.rpow_two]]
    linarith
  have root : (Real.log (X:ℝ))^a ≤ Real.sqrt (P:ℝ) := by
    nlinarith only [sq,Real.sq_sqrt (Nat.cast_nonneg P),Real.sqrt_nonneg (P:ℝ),
      Real.rpow_nonneg lp.le a]
  have hp' : 1 ≤ (Real.log (X:ℝ))^(-a)*Real.sqrt (P:ℝ) := by
    rw [Real.rpow_neg lp.le,inv_mul_eq_div]
    exact (one_le_div (Real.rpow_pos_of_pos lp a)).mpr root
  have ps : (P:ℝ) ≤ Real.sqrt (X:ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact hi.trans (Real.rpow_le_rpow_of_exponent_le x1 (by norm_num))
  have p2 : P*P ≤ X := by
    exact_mod_cast (show (P:ℝ)*(P:ℝ) ≤ X by
      simpa [Real.mul_self_sqrt (Nat.cast_nonneg X)] using
        (mul_le_mul ps ps (Nat.cast_nonneg P) (Real.sqrt_nonneg _)))
  have hpx : P≤X := (Nat.le_mul_of_pos_right P hP).trans p2
  have pdiv : P≤X/P := (Nat.le_div_iff_mul_le hP).mpr p2
  have hk : P≤2^terminalLevel X P := pdiv.trans (terminal_level_bounds hP hpx).1.le
  refine ⟨hpx,hp',hp'.trans ?_⟩
  gcongr

theorem occupied_terminal_block (a : ℝ) :
    ∀ᶠ X : ℕ in atTop, ∀ j q : ℕ,
      q ∈ Ico ⌈(X:ℝ)^(1/10:ℝ)⌉₊ ⌈(X:ℝ)^(1/3:ℝ)⌉₊ →
      2^j ≤ q → q < 2*2^j →
      let P := 2^j; let k := terminalLevel X P; let τ := (Real.log (X:ℝ))^(-a)
      P≤X ∧ P*2^k ≤ 2*X ∧
      1 ≤ τ*Real.sqrt (P:ℝ) ∧ 1 ≤ τ*Real.sqrt ((2^k:ℕ):ℝ) ∧
      ((k:ℝ)+1 ≤ 2*Real.log (X:ℝ)+2) ∧
      ∀ q' m : ℕ, P≤q' → m≤(X-1)/q' → m≤2^k := by
  filter_upwards [terminal_balance a,eventually_ge_atTop 1] with X h hx
  intro j q hq hlow hhigh P k τ
  have bounds := mem_Ico.mp hq
  have p : 0<P := by dsimp [P]; positivity
  have p1 : (X:ℝ)^(1/10:ℝ) ≤ 2*(P:ℝ) :=
    (Nat.ceil_le.mp bounds.1).trans (by exact_mod_cast hhigh.le)
  have p2 : (P:ℝ) ≤ (X:ℝ)^(1/3:ℝ) :=
    (show (P:ℝ)≤q by exact_mod_cast hlow).trans (Nat.lt_ceil.mp bounds.2).le
  obtain ⟨hpx,b₁,b₂⟩ := h P p p1 p2
  obtain ⟨_,vol,den⟩ := terminal_level_bounds p hpx
  exact ⟨hpx,vol,b₁,b₂,terminal_level_log_bound hx,den⟩

theorem sum_prime_dyadic_blocks {M : Type*} [AddCommMonoid M]
    (X : ℕ) (S : Finset ℕ) (top : ∀ q∈S, q≤X) (f : ℕ→M) :
    (∑q∈S, f q) = ∑ j∈range (Nat.log 2 X+1), ∑q∈S.filter (fun q => Nat.log 2 q=j), f q := by
  exact (sum_fiberwise_of_maps_to (fun q hq =>
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (top q hq)))) f).symm

end ChenMoving
