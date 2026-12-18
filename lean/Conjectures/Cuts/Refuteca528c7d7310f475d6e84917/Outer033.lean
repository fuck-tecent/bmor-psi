import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer032

/-
Adapted from famininoo/singmaster-lean (commit d645e6b0d695ce6121d4e5594a84c00d60c6ecdd),
Apache-2.0. Also carries upstream adaptations from openai/math (d8a83e95, Apache-2.0)
and razeghi71/SingmasterBounds (6bbbb938, Copyright 2026 Mohammad Razeghi, Apache-2.0).
Changes: packed and adapted for v4.36.0 and static guard compliance.
-/

section Src303

noncomputable section
namespace Singmaster.Transport.Schedule
open Real Filter Finset
variable {s : ℕ} [NeZero s] {A L Z δ : ℝ} {i n : ℕ}

def turn (s : ℕ) := 1 + 1/(32*(s:ℝ))
def atten (s : ℕ) := (turn s)⁻¹
def extent (s : ℕ) := 1 / (1 - atten s)
def level (s : ℕ) (L : ℝ) (i : ℕ) := ratio s ^ i * L
def headroom (s : ℕ) (A : ℝ) := exp (-A/(32*s))
def weight (s : ℕ) (A δ : ℝ) (n i : ℕ) :=
  headroom s A * (atten s ^ i + atten s ^ (n-i)) + δ

theorem nat_pos (s : ℕ) [NeZero s] : (0:ℝ) < s := by exact_mod_cast NeZero.pos s
theorem nat_one (s : ℕ) [NeZero s] : (1:ℝ) ≤ s := by exact_mod_cast (NeZero.pos s : 1 ≤ s)

theorem ratio_pos (s : ℕ) [NeZero s] : 0 < ratio s := zero_lt_one.trans (ratio_gt s)
theorem ratio_le (s : ℕ) [NeZero s] : ratio s ≤ 2 := by
  have := nat_one s
  unfold ratio
  linarith only [(div_le_one (by linarith : (0:ℝ) < 8*s)).mpr
    (by linarith : (1:ℝ) ≤ 8*s)]

theorem turn_gt (s : ℕ) [NeZero s] : 1 < turn s := by
  have := nat_pos s
  exact lt_add_of_pos_right _ (by positivity)

theorem turn_pos (s : ℕ) [NeZero s] : 0 < turn s := zero_lt_one.trans (turn_gt s)
theorem turn_sq (s : ℕ) [NeZero s] : turn s ^ 2 ≤ ratio s := by
  have hs := nat_one s
  have hp := nat_pos s
  unfold ratio turn
  field_simp
  nlinarith

theorem atten_pos (s : ℕ) [NeZero s] : 0 < atten s := inv_pos.mpr (turn_pos s)
theorem atten_lt (s : ℕ) [NeZero s] : atten s < 1 := inv_lt_one_of_one_lt₀ (turn_gt s)

theorem extent_pos (s : ℕ) [NeZero s] : 0 < extent s :=
  one_div_pos.mpr (sub_pos.mpr (atten_lt s))

theorem atten_le_one (s : ℕ) [NeZero s] (n : ℕ) : atten s ^ n ≤ 1 :=
  pow_le_one₀ (atten_pos s).le (atten_lt s).le

theorem atten_sum (s : ℕ) [NeZero s] (n : ℕ) :
    ∑ i ∈ range n, atten s ^ i ≤ extent s := by
  rw [extent,le_div_iff₀ (sub_pos.mpr (atten_lt s)),mul_sub,mul_one]
  have h := geom_sum_mul (atten s) n
  rw [mul_sub,mul_one] at h
  linarith only [h,pow_nonneg (atten_pos s).le n]

theorem reverse_sum (s : ℕ) [NeZero s] (n : ℕ) :
    ∑ i ∈ range n, atten s ^ (n-i) ≤ extent s := by
  apply le_trans _ (atten_sum s n)
  rw [← sum_range_reflect (fun i => atten s ^ i)]
  exact sum_le_sum fun i hi => pow_le_pow_of_le_one (atten_pos s).le (atten_lt s).le
    (by omega : n-1-i ≤ n-i)

theorem weight_sum (s : ℕ) [NeZero s] (A δ : ℝ) (n : ℕ) :
    ∑ i ∈ range n, weight s A δ n i ≤ headroom s A * (2*extent s) + n*δ := by
  simp only [weight,sum_add_distrib,← Finset.mul_sum,sum_const,card_range,nsmul_eq_mul]
  exact add_le_add_left
    (mul_le_mul_of_nonneg_left (by linarith only [atten_sum s n,reverse_sum s n])
      (exp_pos _).le) _

@[simp] theorem level_zero (s : ℕ) (L : ℝ) : level s L 0 = L := by simp [level]
theorem level_next (s : ℕ) (L : ℝ) (i : ℕ) :
    level s L (i+1) = ratio s * level s L i := by
  unfold level; rw [pow_succ']; ring

theorem level_growth (s : ℕ) (L : ℝ) (i : ℕ) :
    level s L (i+1) = growth s (level s L i) := by
  rw [level_next]; unfold growth gap ratio; ring

theorem level_le (hL : 0 ≤ L) (hi : i ≤ n) : level s L i ≤ level s L n :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (ratio_gt s).le hi) hL

theorem le_level (hL : 0 ≤ L) (i : ℕ) : L ≤ level s L i := by
  simpa only [level_zero] using level_le (s:=s) hL (Nat.zero_le i)

theorem level_pos (hL : 0 < L) (i : ℕ) : 0 < level s L i := hL.trans_le (le_level hL.le _)

theorem level_scale (hL : 0 ≤ L) (hi : i ≤ n) :
    level s L i ≤ level s L n * (atten s ^ (n-i))^2 := by
  rw [atten,inv_pow,inv_pow,← div_eq_mul_inv]
  apply (le_div_iff₀ (pow_pos (pow_pos (turn_pos _) _) _)).mpr
  rw [← pow_mul,Nat.mul_comm, pow_mul]
  have h₁ : (turn s ^ 2) ^ (n-i) ≤ ratio s ^ (n-i) :=
    pow_le_pow_left₀ (sq_nonneg _) (turn_sq _) _
  apply (mul_le_mul_of_nonneg_left h₁ (hL.trans (le_level hL i))).trans
  rw [level, level, mul_right_comm, ← pow_add, Nat.add_sub_of_le hi]

theorem weight_left (hδ : 0 ≤ δ) (n i : ℕ) :
    headroom s A * atten s ^ i ≤ weight s A δ n i :=
  le_add_of_le_of_nonneg
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg (atten_pos _).le _))
      (exp_pos _).le) hδ

theorem weight_right (hδ : 0 ≤ δ) (n i : ℕ) :
    headroom s A * atten s ^ (n-i) ≤ weight s A δ n i :=
  le_add_of_le_of_nonneg
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg (atten_pos _).le _))
      (exp_pos _).le) hδ

theorem weight_pos (hδ : 0 ≤ δ) (n i : ℕ) :
    0 < weight s A δ n i :=
  (mul_pos (exp_pos _) (pow_pos (atten_pos s) i)).trans_le (weight_left hδ n i)

theorem weight_floor (s : ℕ) [NeZero s] (A δ : ℝ) (n i : ℕ) : δ ≤ weight s A δ n i := by
  have := atten_pos s
  apply le_add_of_nonneg_left
  unfold headroom
  positivity

theorem weight_cap (hδ : δ ≤ headroom s A) (n i : ℕ) :
    weight s A δ n i ≤ 3*headroom s A := by
  have h := mul_le_mul_of_nonneg_left
    (add_le_add (atten_le_one s i) (atten_le_one s (n-i))) (exp_pos (-A/(32*s))).le
  unfold weight headroom at *
  linarith only [h,hδ]

theorem reciprocal_weight (hδ : 0 ≤ δ) (hL : 0 ≤ L) (hi : i ≤ n) :
    level s L i / weight s A δ n i ≤
      (level s L n / headroom s A) * atten s ^ (n-i) := by
  have hh : 0 < headroom s A := exp_pos _
  have hn := hL.trans (le_level (s:=s) hL n)
  rw [div_le_iff₀ (weight_pos hδ n i)]
  apply (level_scale hL hi).trans
  calc
    _ = level s L n / headroom s A * atten s ^ (n-i) *
        (headroom s A * atten s ^ (n-i)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (weight_right hδ n i)
      (mul_nonneg (div_nonneg hn hh.le) (pow_nonneg (atten_pos _).le _))

theorem level_drift (hA : 32*(s:ℝ) ≤ A) (hL : A ≤ L) (i : ℕ) :
    headroom s (level s L i) ≤ headroom s A * atten s ^ i := by
  have hs := nat_pos s
  have hp : 0 < L := by linarith
  induction i with
  | zero =>
    rw [level_zero,pow_zero,mul_one]
    exact exp_monotone (div_le_div_of_nonneg_right (neg_le_neg hL) (by positivity))
  | succ i ih =>
    rw [pow_succ,← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (atten_pos _).le)
    have h₀ := le_level (s:=s) hp.le i
    have h₁ : 1 / (32*(s:ℝ)) ≤ gap s (level s L i) / (32*s) :=
      div_le_div_of_nonneg_right ((le_div_iff₀ (by positivity)).mpr
        (by linarith)) (by positivity)
    have hc : turn s ≤ exp (gap s (level s L i) / (32*s)) := by
      unfold turn
      linarith only [h₁,add_one_le_exp (gap s (level s L i)/(32*s))]
    rw [level_growth,headroom,headroom,growth,neg_add,add_div,exp_add]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    rw [neg_div, exp_neg, atten]
    exact inv_anti₀ (turn_pos s) hc

theorem weight_local (hA : 32*(s:ℝ) ≤ A) (hL : A ≤ L)
    (hδ : 0 ≤ δ) (n i : ℕ) :
    headroom s (level s L i) ≤ weight s A δ n i :=
  (level_drift hA hL i).trans (weight_left hδ n i)

theorem enough {q F C : ℝ} (hδ : 0 ≤ δ) (hL : 1 ≤ L) (hi : i ≤ n)
    (hq : 0 < q) (hend : level s L n ≤ C * q) (hC : 0 < C)
    (h : C * F^2 ≤ headroom s A ^ 2 * q) : F ≤ weight s A δ n i * q := by
  have hh : 0 < headroom s A := exp_pos _
  have hn := (zero_le_one.trans hL).trans (le_level (s:=s) (zero_le_one.trans hL) n)
  have hw := weight_pos (s:=s) (A:=A) hδ n i
  have ha : headroom s A ^ 2 ≤ level s L n * (weight s A δ n i)^2 := by
    calc
      _ ≤ level s L i * headroom s A ^ 2 := le_mul_of_one_le_left (sq_nonneg _)
        (hL.trans (le_level (zero_le_one.trans hL) _))
      _ ≤ level s L n * (atten s ^ (n-i))^2 * headroom s A ^ 2 :=
        mul_le_mul_of_nonneg_right (level_scale (zero_le_one.trans hL) hi) (sq_nonneg _)
      _ = level s L n * (headroom s A * atten s ^ (n-i))^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (mul_nonneg hh.le (pow_nonneg (atten_pos _).le _)) (weight_right hδ n i) _) hn
  have ht : C * F^2 ≤ C * (weight s A δ n i * q)^2 := by
    calc
      _ ≤ _ := h
      _ ≤ C*q*(weight s A δ n i)^2*q :=
        mul_le_mul_of_nonneg_right (ha.trans (mul_le_mul_of_nonneg_right hend (sq_nonneg _))) hq.le
      _ = _ := by ring
  exact le_of_sq_le_sq (le_of_mul_le_mul_left ht hC) (mul_nonneg hw.le hq.le)

theorem exists_level (s : ℕ) [NeZero s] (hL : 0 < L) (hZ : L ≤ Z) :
    ∃ n : ℕ, Z ≤ level s L n ∧ level s L n ≤ ratio s * Z := by
  have ex : ∃ n : ℕ, Z ≤ level s L n := by
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (Z/L) (ratio_gt s)
    exact ⟨n,(div_le_iff₀ hL).mp hn.le⟩
  refine ⟨Nat.find ex,Nat.find_spec ex,?_⟩
  cases he : Nat.find ex with
  | zero =>
    rw [level_zero]
    exact hZ.trans (le_mul_of_one_le_left (hL.le.trans hZ) (ratio_gt _).le)
  | succ n =>
    rw [level_next]
    exact mul_le_mul_of_nonneg_left
      (lt_of_not_ge (Nat.find_min ex (show n < Nat.find ex from by omega))).le (ratio_pos _).le

theorem level_total (hL : 0 ≤ L) (n : ℕ) :
    ∑ i ∈ range n, level s L i ≤ level s L n * extent s := by
  have hn := hL.trans (le_level (s:=s) hL n)
  apply le_trans _ (mul_le_mul_of_nonneg_left (reverse_sum s n) hn)
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i hi
  refine (level_scale hL (mem_range.mp hi).le).trans (mul_le_mul_of_nonneg_left ?_ hn)
  rw [sq]
  exact mul_le_of_le_one_right (pow_nonneg (atten_pos _).le _) (atten_le_one ..)

theorem reciprocal_total (hδ : 0 ≤ δ) (hL : 0 ≤ L) (n : ℕ) :
    ∑ i ∈ range n, level s L i / weight s A δ n i ≤
      level s L n / headroom s A * extent s := by
  have hn := hL.trans (le_level (s:=s) hL n)
  apply le_trans _ (mul_le_mul_of_nonneg_left (reverse_sum s n) (div_nonneg hn (exp_pos _).le))
  rw [Finset.mul_sum]
  exact sum_le_sum fun i hi => reciprocal_weight hδ hL (mem_range.mp hi).le

theorem count_sq (hL : 1 ≤ L) (n : ℕ) :
    (n:ℝ)^2 ≤ (32*(s:ℝ))^2 * level s L n := by
  have hs := nat_pos s
  have h₁ : (n:ℝ) / (32*(s:ℝ)) ≤ turn s ^ n := by
    have ha := one_add_mul_le_pow
      ((show (-2:ℝ) ≤ 0 by norm_num).trans (by positivity : (0 : ℝ) ≤ 1 / (32*s))) n
    rw [← mul_one_div]
    exact le_trans (le_add_of_nonneg_left zero_le_one) ha
  have h₂ := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ n / (32*(s:ℝ))) h₁ 2
  rw [← pow_mul,Nat.mul_comm n, pow_mul, div_pow, div_le_iff₀ (by positivity)] at h₂
  apply h₂.trans
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (sq_nonneg _) (turn_sq _) _).trans
    (le_mul_of_one_le_right (pow_nonneg (ratio_pos s).le _) hL)) (sq_nonneg _)

theorem log_count (hL : 1 ≤ L) (n : ℕ) {q : ℝ} (hq : 0 < q) :
    n * log q ≤ (32*(s:ℝ))^2 * level s L n + q := by
  have ha := log_le_sub_one_of_pos (sqrt_pos.mpr hq)
  rw [log_sqrt hq.le] at ha
  have hb := mul_le_mul_of_nonneg_left (show log q ≤ 2*√q from by linarith) (Nat.cast_nonneg n)
  nlinarith only [hb, sq_nonneg ((n:ℝ) - √q), sq_sqrt hq.le, count_sq (s:=s) hL n]

def stepsCoeff (s : ℕ) := 400 / log (ratio s)

theorem steps_pos (s : ℕ) [NeZero s] : 0 < stepsCoeff s :=
  div_pos (by norm_num) (log_pos (ratio_gt _))

theorem tail_steps {X H : ℝ} (hX : 1 ≤ X) (hH : 0 < H)
    (hn : level s (exp (-388*X)*H) n ≤ 2*H) : (n:ℝ) ≤ stepsCoeff s * X := by
  have hr := ratio_pos s
  have hb := le_of_mul_le_mul_right ((mul_assoc ..).trans_le hn) hH
  have hp : 0 < ratio s ^ n * exp (-388*X) := by positivity
  have hl := log_le_log hp hb
  rw [log_mul (by positivity) (by positivity),log_pow, log_exp] at hl
  rw [stepsCoeff,div_mul_eq_mul_div,le_div_iff₀ (log_pos (ratio_gt s))]
  linarith only [hl,hX,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

end Singmaster.Transport.Schedule
end

end Src303

section Src304

noncomputable section
namespace Singmaster.Transport.Schedule
open Singmaster.Graph Real Filter Finset

variable {σ : Type} [Fintype σ] {s : ℕ} [NeZero s] {P : Profile σ s}
  {ω T : ℝ}

def nodesCoeff (s : ℕ) := 2 * cap s + 2
def nodesLog (s : ℕ) := log (nodesCoeff s)
def noise (σ : Type) [Fintype σ] (s : ℕ) (a : ℝ) := 8*W₀ σ s/a + 1

theorem nodes_ge (s : ℕ) [NeZero s] : 1 ≤ nodesCoeff s := by
  unfold nodesCoeff; linarith only [cap_pos s]

theorem nodes_pos (s : ℕ) [NeZero s] : 0 < nodesCoeff s := zero_lt_one.trans_le (nodes_ge s)
theorem nodesLog_nonneg (s : ℕ) [NeZero s] : 0 ≤ nodesLog s := log_nonneg (nodes_ge s)

theorem noise_pos (σ : Type) [Fintype σ] (s : ℕ) {a : ℝ} (ha : 0 < a) :
    0 < noise σ s a := by unfold noise; positivity

theorem w_ge (σ : Type) [Fintype σ] (s : ℕ) [NeZero s] : (1:ℝ) ≤ W₀ σ s := by
  exact_mod_cast (slot_card_pos (σ:=σ) (s:=s) : 1 ≤ Fintype.card (Slot σ s))

theorem q_ge (P : Profile σ s) : 0 < P.q := lt_of_lt_of_le slot_card_pos P.enough

structure Thin (P : Profile σ s) (ω : ℝ) : Prop where
  pos : 0 < ω
  small : ω ≤ 1
  thin : 4*W₀ σ s*ω ≤ P.a
  many : 2*W₀ σ s ≤ ω*P.q

def size (s : ℕ) (ω : ℝ) := ⌈(2*cap s+1)/ω^2⌉₊
def orders (q : ℕ) (ω : ℝ) := ⌊ω*q⌋₊

namespace Thin
variable (h : Thin P ω)

include h in
theorem two : 2 ≤ ω*P.q := by linarith only [h.many, w_ge σ s]

include h in
theorem orders_lower : ω*P.q/2 ≤ (orders P.q ω:ℝ) := by
  unfold orders
  linarith only [Nat.sub_one_lt_floor (ω*P.q), h.two]

include h in
theorem orders_pos : 0 < orders P.q ω := by
  have : (0:ℝ) < orders P.q ω := by linarith only [h.orders_lower,h.two]
  exact_mod_cast this

omit [NeZero s] in
include h in
theorem orders_upper : (orders P.q ω:ℝ) ≤ ω*P.q :=
  Nat.floor_le (mul_nonneg h.pos.le (Nat.cast_nonneg _))

include h in
theorem size_pos : 0 < size s ω := by
  have := h.pos
  have := cap_pos s
  exact Nat.ceil_pos.mpr (by positivity)

include h in
theorem size_upper : (size s ω:ℝ) ≤ nodesCoeff s/ω^2 := by
  have hp := h.pos
  have hc := cap_pos s
  apply (Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ (2*cap s+1)/ω^2)).le.trans
  have hh : ω^2 ≤ 1 := pow_le_one₀ hp.le h.small
  unfold nodesCoeff
  field_simp
  linarith

include h in
theorem enough : cap s * P.q ≤ ω*(size s ω * (orders P.q ω:ℝ)) := by
  have hp := h.pos
  have hc := cap_pos s
  calc
    _ ≤ ω*((2*cap s+1)/ω^2*(ω*P.q/2)) := by
      field_simp
      linarith
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (Nat.le_ceil _) h.orders_lower (by positivity) (Nat.cast_nonneg _)) hp.le

def mesh : Mesh P :=
  ⟨size s ω,orders P.q ω,ω,
    ⟨one_pos,P.pos,P.small,q_ge P,h.pos.le,h.thin,
      by linarith only [h.many, w_ge σ s],h.orders_upper,
      by rw [Nat.cast_one,one_mul,degreeCap_cast]; exact h.enough⟩,h.size_pos,h.orders_pos⟩

include h in
theorem volume : (h.mesh.m:ℝ)*h.mesh.ν ≤ nodesCoeff s / ω * P.q := by
  apply (mul_le_mul h.size_upper h.orders_upper (Nat.cast_nonneg _) (by
    have := nodes_pos s; have := h.pos; positivity)).trans
  have := h.pos
  apply le_of_eq
  field_simp

include h in
theorem fee (hT : 0 ≤ T) : h.mesh.fee T ≤ 6*(nodesCoeff s / ω * P.q)*(T+1) := by
  unfold Mesh.fee axisCost
  rw [mul_assoc 6]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h.volume (by norm_num)) (by positivity)

include h in
theorem err : h.mesh.err = noise σ s P.a * ω := by
  change 8*W₀ σ s*ω/P.a+ω = (8*W₀ σ s/P.a+1)*ω
  ring

include h in
theorem nodes {L : ℝ} (hL : 0 ≤ L) (hh : headroom s L ≤ ω) :
    (h.mesh.m:ℝ) ≤ exp (nodesLog s + L/16) := by
  rw [exp_add,nodesLog,exp_log (nodes_pos s)]
  have hp := h.pos
  have hl : exp (-L/32) ≤ ω := by
    apply le_trans _ hh
    apply exp_monotone
    rw [neg_div,neg_div,neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hL (by norm_num) (by linarith only [nat_one s])
  apply h.size_upper.trans
  apply le_trans (div_le_div_of_nonneg_left (nodes_pos s).le (by positivity)
    (pow_le_pow_left₀ (exp_pos _).le hl 2))
  rw [← exp_nat_mul,show (↑(2:ℕ):ℝ)*(-L/32) = -(L/16) by push_cast; ring,exp_neg,div_inv_eq_mul]

include h in
theorem nodes_cap {X : ℝ} (hx : exp (-X) ≤ ω) :
    (h.mesh.m:ℝ) ≤ exp (nodesLog s + 2*X) := by
  rw [exp_add,nodesLog,exp_log (nodes_pos s)]
  apply h.size_upper.trans
  apply le_trans (div_le_div_of_nonneg_left (nodes_pos s).le (by positivity)
    (pow_le_pow_left₀ (exp_pos _).le hx 2))
  rw [← exp_nat_mul,show (↑(2:ℕ):ℝ)* -X= -(2*X) by push_cast; ring,exp_neg,div_inv_eq_mul]

include h in
theorem log_slots {T : ℝ} (hm : (h.mesh.m:ℝ) ≤ exp T) :
    log (Fintype.card h.mesh.Slots) ≤ T + log P.q := by
  have h₁ : (0:ℝ) < h.mesh.m := by exact_mod_cast h.mesh.nodes
  have h₂ : (0:ℝ) < h.mesh.ν := by exact_mod_cast h.mesh.orders
  have hv : (h.mesh.ν:ℝ) ≤ P.q :=
    h.orders_upper.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) h.small)
  change log (Fintype.card (Fin h.mesh.m × Fin h.mesh.ν)) ≤ _
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,log_prod_nat h.mesh.nodes h.mesh.orders]
  exact add_le_add ((log_le_iff_le_exp h₁).mpr hm) (log_le_log h₂ hv)

include h in
theorem precision {X : ℝ} (hx : 1 ≤ X) (hw : exp (-X) ≤ ω)
    {b : ℕ} (hb : (b:ℝ) ≤ exp (-9*X)*P.q) : (b:ℝ) ≤ exp (-X)*h.mesh.ν := by
  have hq : (0:ℝ) ≤ P.q := Nat.cast_nonneg _
  have hd : 2*exp (-9*X) ≤ exp (-X)*exp (-X) := by
    rw [← exp_add]
    apply (mul_le_mul_of_nonneg_right
      (show (2:ℝ) ≤ exp (7*X) by linarith only [hx,add_one_le_exp (7*X)]) (exp_pos _).le).trans
    rw [← exp_add,show 7*X+ -9*X = -X + -X by ring]
  apply hb.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left h.orders_lower (exp_pos _).le)
  have hs := mul_le_mul_of_nonneg_right (hd.trans
    (mul_le_mul_of_nonneg_left hw (exp_pos _).le)) hq
  linarith only [hs]

include h in
theorem precision_nat {X : ℝ} (hx : 1 ≤ X) (hw : exp (-X) ≤ ω)
    {b : ℕ} (hb : (b:ℝ) ≤ exp (-9*X)*P.q) : b ≤ h.mesh.ν := by
  exact_mod_cast (h.precision hx hw hb).trans (mul_le_of_le_one_left
    (Nat.cast_nonneg h.mesh.ν) (exp_le_one_iff.mpr (by linarith)))

end Thin
end Singmaster.Transport.Schedule
end

end Src304

section Src305

noncomputable section
namespace Singmaster.Transport.Schedule
open Singmaster.Graph Real Finset

variable {σ : Type} [Fintype σ] [DecidableEq σ] {s : ℕ} [NeZero s] {P : Profile σ s}
  {ω T Y δ L A : ℝ} {Gm : Geometry σ s}

structure Ample (Gm : Geometry σ s) (a A : ℝ) : Prop where
  big : 32*(s:ℝ) ≤ A
  logA : 1 + log Gm.A ≤ A
  logN : 4*nodesLog s ≤ A
  small : 3*headroom s A ≤ 1
  thin : 4*W₀ σ s*(3*headroom s A) ≤ a

theorem Ample.one {a : ℝ} (h : Ample Gm a A) : 1 ≤ A := by
  linarith only [h.big,nat_one s]

theorem Ample.nonneg {a : ℝ} (h : Ample Gm a A) : 0 ≤ A := zero_le_one.trans h.one

theorem Ample.up {a : ℝ} (h : Ample Gm a A) (hle : A ≤ L) : Ample Gm a L := by
  have hp := nat_pos s
  have hw : headroom s L ≤ headroom s A :=
    exp_monotone (div_le_div_of_nonneg_right (neg_le_neg hle) (by positivity))
  exact ⟨h.big.trans hle,h.logA.trans hle,h.logN.trans hle,
    le_trans (by gcongr) h.small,le_trans (by gcongr) h.thin⟩

def drive (Gm : Geometry σ s) (L : ℝ) := 2*L + 1 + log Gm.A
def feeCoeff (Gm : Geometry σ s) := Gm.n * (24 * nodesCoeff s)
def rimCoeff (Gm : Geometry σ s) := (Box.cost σ s Gm.c₀:ℝ)*exp 1
def offCoeff (Gm : Geometry σ s) := offsetCost σ s Gm.c₀ Gm.A * exp (nodesLog s)
def lossCoeff (Gm : Geometry σ s) (a : ℝ) :=
  Gm.n * (offCoeff Gm + noise σ s a + offCoeff Gm) + rimCoeff Gm
def cardCoeff (σ : Type) [Fintype σ] (s : ℕ) := (5:ℝ)*W₀ σ s + 1

theorem feeCoeff_nonneg (Gm : Geometry σ s) : 0 ≤ feeCoeff Gm := by
  have := nodes_pos s
  unfold feeCoeff; positivity

theorem rimCoeff_nonneg (Gm : Geometry σ s) : 0 ≤ rimCoeff Gm := by
  unfold rimCoeff; positivity

theorem offCoeff_nonneg (Gm : Geometry σ s) : 0 ≤ offCoeff Gm := by
  unfold offCoeff offsetCost; positivity

theorem lossCoeff_nonneg (Gm : Geometry σ s) {a : ℝ} (ha : 0 < a) :
    0 ≤ lossCoeff Gm a := by
  have := offCoeff_nonneg Gm
  have := noise_pos σ s ha
  have := rimCoeff_nonneg Gm
  unfold lossCoeff; positivity

theorem cardCoeff_nonneg (σ : Type) [Fintype σ] (s : ℕ) : 0 ≤ cardCoeff σ s := by
  unfold cardCoeff; positivity

structure Funded (Gm : Geometry σ s) (P : Profile σ s) (L ω : ℝ)  : Prop extends Thin P ω where
  room : Ample Gm P.a L
  floor : headroom s L ≤ ω

namespace Funded
variable (f : Funded Gm P L ω)
include f

theorem nonneg : 0 ≤ L := f.room.nonneg
theorem drive_pos : 0 ≤ drive Gm L := by
  unfold drive
  linarith only [f.nonneg,log_natCast_nonneg Gm.A]

theorem drive_le : drive Gm L + 1 ≤ 4*L := by
  unfold drive; linarith only [f.room.logA, f.room.one]

theorem node_margin : nodesLog s ≤ 15*L/16 := by linarith only [f.room.logN, f.nonneg]
theorem node_drive : (f.toThin.mesh.m:ℝ) ≤ exp (drive Gm L) := by
  apply (f.toThin.nodes f.nonneg f.floor).trans
  apply exp_monotone
  unfold drive
  linarith only [f.room.logN, f.nonneg,log_natCast_nonneg Gm.A]

theorem step_drive : ((Gm.A*radius (growth s L):ℕ):ℝ) ≤ exp (drive Gm L) := by
  have ha : (0:ℝ) < Gm.A := by exact_mod_cast Gm.factor_pos
  have hn := f.nonneg.trans (le_growth s f.nonneg)
  have hg : growth s L ≤ 2*L := by
    have eq : growth s L = ratio s * L := by unfold growth gap ratio; ring
    rw [eq]; exact mul_le_mul_of_nonneg_right (ratio_le s) f.nonneg
  rw [Nat.cast_mul,drive,exp_add,exp_log ha,mul_comm]
  exact mul_le_mul_of_nonneg_right
    ((radius_le hn).trans (exp_monotone (by linarith only [hg]))) ha.le

theorem fee :
    (Gm.n:ℝ)*f.toThin.mesh.fee (drive Gm L) ≤ feeCoeff Gm * P.q * (L / ω) := by
  have hp := f.pos
  have hc := nodes_pos s
  apply (mul_le_mul_of_nonneg_left (f.toThin.fee f.drive_pos) (Nat.cast_nonneg _)).trans
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left f.drive_le (by positivity : 0 ≤ 6*(nodesCoeff s/ω*P.q)))
    (Nat.cast_nonneg Gm.n))
  unfold feeCoeff
  apply le_of_eq; ring

theorem off :
    Gm.off L (nodesLog s) ≤ offCoeff Gm * ω := by
  have hs := nat_pos s
  have h₁ : -13*L/16 ≤ -L/(32*s) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [f.nonneg,mul_le_mul_of_nonneg_left (nat_one s) f.nonneg]
  exact mul_le_mul_of_nonneg_left ((exp_monotone h₁).trans f.floor) (offCoeff_nonneg Gm)

theorem tail : Gm.lossTail L ≤ rimCoeff Gm * ω := by
  have hs := nat_pos s
  have h₁ : L-growth s L ≤ -L/(32*s) := by
    unfold growth gap; field_simp; linarith only [f.nonneg]
  exact mul_le_mul_of_nonneg_left ((exp_monotone h₁).trans f.floor) (rimCoeff_nonneg Gm)

theorem err : Gm.stepErr L (nodesLog s) f.toThin.mesh.err ≤ lossCoeff Gm P.a * ω := by
  rw [Geometry.stepErr, f.toThin.err]
  apply (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add_left f.off _) f.off) (Nat.cast_nonneg Gm.n)) f.tail).trans
  unfold lossCoeff; apply le_of_eq; ring

theorem log_length :
    log (Fintype.card (Geometry.LengthSpace f.toThin.mesh L)) ≤ cardCoeff σ s * L + log P.q := by
  have ha := log_card_level (σ:=σ) (s:=s) f.nonneg
  have hb := log_card_level (σ:=σ) (s:=s) (f.nonneg.trans (le_growth s f.nonneg))
  have hc := f.toThin.log_slots (f.toThin.nodes f.nonneg f.floor)
  have hd : growth s L ≤ 2*L := by
    rw [show growth s L = ratio s * L from by unfold growth gap ratio; ring]
    exact mul_le_mul_of_nonneg_right (ratio_le s) f.nonneg
  change log (Fintype.card (Level σ s (growth s L) × Level σ s L × f.toThin.mesh.Slots)) ≤ _
  rw [log_card_prod, log_card_prod]
  have h₁ := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (W₀ σ s))
  have h₂ := mul_le_mul_of_nonneg_left f.room.one (Nat.cast_nonneg (W₀ σ s))
  unfold cardCoeff W₀ at *
  linarith only [ha,hb,hc,h₁,h₂,f.node_margin]

end Funded

structure Account (Gm : Geometry σ s) (P : Profile σ s) (A L δ : ℝ) (n : ℕ) : Prop where
  room : Ample Gm P.a A
  first : A ≤ L
  pos : 0 ≤ δ
  small : δ ≤ headroom s A
  many : ∀ i < n, 2*(W₀ σ s:ℝ) ≤ weight s A δ n i * P.q

namespace Account
variable {n : ℕ} (h : Account Gm P A L δ n)
include h

theorem one : 1 ≤ L := h.room.one.trans h.first
theorem nonneg : 0 ≤ L := zero_le_one.trans h.one

theorem funded {i : ℕ} (hi : i < n) :
    Funded Gm P (level s L i) (weight s A δ n i) := by
  have hl := h.first.trans (le_level (s:=s) h.nonneg i)
  have hw := weight_cap h.small n i
  exact ⟨⟨weight_pos h.pos n i,hw.trans h.room.small,
    (mul_le_mul_of_nonneg_left hw (by positivity)).trans h.room.thin,h.many i hi⟩,
    h.room.up hl,weight_local h.room.big h.first h.pos n i⟩

omit h in
theorem make {C : ℝ} (ha : Ample Gm P.a A) (hl : A ≤ L)
    (hd : 0 ≤ δ) (hd' : δ ≤ headroom s A) (hc : 0 < C)
    (hend : level s L n ≤ C*P.q) (hq : C*(2*(W₀ σ s:ℝ))^2 ≤ headroom s A^2*P.q) :
    Account Gm P A L δ n :=
  ⟨ha,hl,hd,hd',fun i hi => enough hd (ha.one.trans hl) hi.le
    (by exact_mod_cast q_ge P) hend hc hq⟩

end Account
end Singmaster.Transport.Schedule
end

end Src305

section Src306

noncomputable section
namespace Singmaster.Transport.Schedule
open Singmaster.Graph OAI.NumberTheory.ABC.Transport Real Finset

variable {σ : Type} [Fintype σ] [DecidableEq σ] {s : ℕ} [NeZero s] {P : Profile σ s}
  {ω T Y δ L A Z : ℝ} {Gm : Geometry σ s} {n : ℕ}

def Passage (C : Routing (Γ σ s) (ℝ × ℝ)) (L Z : ℝ) (h : ℝ × ℝ) (r d : ℝ) : Prop :=
  ∃ m : ℕ, log m ≤ d ∧ C.Shuttle (box : Level σ s L → Γ σ s)
    (box : Level σ s Z → Γ σ s) h r m

def cardRate (σ : Type) [Fintype σ] (s : ℕ) :=
  2*(W₀ σ s:ℝ) + cardCoeff σ s * extent s + (32*(s:ℝ))^2
def feeRate (Gm : Geometry σ s) (A : ℝ) :=
  feeCoeff Gm / headroom s A * extent s
def packet (s : ℕ) (A δ : ℝ) (n : ℕ) :=
  headroom s A * (2*extent s) + n*δ

theorem feeRate_nonneg (Gm : Geometry σ s) (A : ℝ) : 0 ≤ feeRate Gm A :=
  mul_nonneg (div_nonneg (feeCoeff_nonneg _) (exp_pos _).le) (extent_pos _).le

theorem cardRate_nonneg (σ : Type) [Fintype σ] (s : ℕ) [NeZero s] :
    0 ≤ cardRate σ s := by
  have := extent_pos s
  have := cardCoeff_nonneg σ s
  unfold cardRate; positivity

namespace Passage
variable {C : Routing (Γ σ s) (ℝ × ℝ)} {h k : ℝ × ℝ} {r t d f : ℝ}

theorem mono (u : Passage C L Y h r d) (hh : h ≤ k) (hr : r ≤ t) (hd : d ≤ f) :
    Passage C L Y k t f := by
  obtain ⟨m,hm,h₀⟩ := u
  exact ⟨m,hm.trans hd,h₀.mono hh hr⟩

theorem trans (u : Passage C L Y h r d) (v : Passage C Y Z k t f) :
    Passage C L Z (h+k) (r+t) (d+f) := by
  obtain ⟨m,hm,h₀⟩ := u
  obtain ⟨n,hn,h₁⟩ := v
  exact ⟨m*n,(log_prod_nat h₀.pos h₁.pos).trans_le (add_le_add hm hn),h₀.trans h₁⟩

theorem refl (C : Routing (Γ σ s) (ℝ × ℝ)) (hL : 0 ≤ L) :
    Passage C L L 0 0 (W₀ σ s * (1+L)) :=
  ⟨_,log_card_level hL,Routing.Shuttle.refl C _⟩

theorem chain (hL : 0 ≤ L) (a b c d : ℕ → ℝ)
    (u : ∀ i < n, Passage C (level s L i) (growth s (level s L i))
      (a i,b i) (c i) (d i)) :
    Passage C L (level s L n) (∑ i ∈ range n, a i,∑ i ∈ range n, b i)
      (∑ i ∈ range n, c i) (W₀ σ s*(1+L) + ∑ i ∈ range n, d i) := by
  induction n with
  | zero =>
    simp only [level_zero,range_zero,sum_empty,add_zero]
    exact refl C hL
  | succ n ih =>
    have hv := (ih fun i hi => u i (by omega)).trans (u n (by omega))
    simp only [level_growth,sum_range_succ,← add_assoc]
    exact hv

end Passage

namespace Account
variable (h : Account Gm P A L δ n)
include h

theorem entropy :
    W₀ σ s * (1+L) + ∑ i ∈ range n, (cardCoeff σ s * level s L i + log P.q) ≤
      cardRate σ s * level s L n + P.q := by
  rw [sum_add_distrib,← Finset.mul_sum,sum_const,card_range,nsmul_eq_mul]
  have h₁ := mul_le_mul_of_nonneg_left
    (show 1+L ≤ 2*level s L n by linarith only [h.one,le_level (s:=s) h.nonneg n])
    (Nat.cast_nonneg (W₀ σ s))
  have h₂ := mul_le_mul_of_nonneg_left (level_total (s:=s) h.nonneg n) (cardCoeff_nonneg σ s)
  have h₃ := log_count (s:=s) h.one n (show (0:ℝ) < P.q by exact_mod_cast q_ge P)
  unfold cardRate
  linarith only [h₁,h₂,h₃]

theorem fees :
    ∑ i ∈ range n, feeCoeff Gm * P.q * (level s L i / weight s A δ n i) ≤
      feeRate Gm A * P.q * level s L n := by
  rw [← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left (reciprocal_total (s:=s) (A:=A) h.pos h.nonneg n)
    (mul_nonneg (feeCoeff_nonneg _) (Nat.cast_nonneg P.q))).trans
  unfold feeRate; apply le_of_eq; ring

theorem trek {C : Routing (Γ σ s) (ℝ × ℝ)} {F G E : ℝ} (hE : 0 ≤ E)
    (walk : ∀ i < n,
      Passage C (level s L i) (growth s (level s L i))
        (feeCoeff Gm * P.q * (level s L i / weight s A δ n i) + F, G)
        (E * weight s A δ n i) (cardCoeff σ s * level s L i + log P.q)) :
    Passage C L (level s L n) (feeRate Gm A * P.q * level s L n + n * F, n * G)
      (E * packet s A δ n) (cardRate σ s * level s L n + P.q) := by
  have v := Passage.chain h.nonneg _ _ _ _ walk
  refine v.mono ⟨?_,?_⟩ ?_ h.entropy
  · simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
    exact add_le_add_left h.fees _
  · simp only [sum_const,card_range,nsmul_eq_mul,le_refl]
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (weight_sum s A δ n) hE

theorem ordinary {R : Type} [CommRing R] [IsDomain R] [CharZero R] :
    Passage (simple R P) L (level s L n) (feeRate Gm A * P.q * level s L n,0)
      (lossCoeff Gm P.a * packet s A δ n) (cardRate σ s * level s L n + P.q) := by
  have t : ∀ i < n, Passage (simple R P) (level s L i) (growth s (level s L i))
      (feeCoeff Gm * P.q * (level s L i / weight s A δ n i) + 0, 0)
      (lossCoeff Gm P.a * weight s A δ n i)
      (cardCoeff σ s * level s L i + log P.q) := by
    intro i hi
    let f := h.funded hi
    have v := Geometry.simple_step (Gm:=Gm) (m:=f.toThin.mesh) (R:=R)
      f.nonneg f.node_margin (f.toThin.nodes f.nonneg f.floor) f.drive_pos f.node_drive f.step_drive
    refine ⟨_,f.log_length,v.mono ⟨?_,?_⟩ f.err⟩
    · simp only [Geometry.stepH,Prod.smul_fst,add_zero]
      simpa only [nsmul_eq_mul] using f.fee
    · simp [Geometry.stepH]
  simpa only [mul_zero,add_zero] using h.trek (lossCoeff_nonneg Gm P.pos) t

end Account
end Singmaster.Transport.Schedule
end

end Src306

section Src307

noncomputable section
namespace Singmaster.Transport.Schedule
open Singmaster.Graph OAI.NumberTheory.ABC.Transport Real Finset

variable {σ I R : Type} [Fintype σ] [DecidableEq σ] {s K n : ℕ} [NeZero s]
  {P : Profile σ s} {Gm : Geometry σ s} {w : Window P} {ℓ : I → ℕ}
  {X T A L ω : ℝ}

def baseCost (q : ℕ) (T X : ℝ) := q*T/exp (-X)
def unitCost (s : ℕ) := 1+12*nodesCoeff s
def fillCost (Gm : Geometry σ s) := Gm.nr * unitCost s
def extraCost (Gm : Geometry σ s) := Gm.n * (2*fillCost Gm + unitCost s)
def fillLoss (Gm : Geometry σ s) (a : ℝ) :=
  Gm.nr * (noise σ s a + dimCap σ s a + 2 * offsetCost σ s Gm.c₀ 1)
def extraLoss (Gm : Geometry σ s) (a : ℝ) :=
  lossCoeff Gm a + Gm.n * (2*fillLoss Gm a + dimCap σ s a)

theorem dim_nonneg (σ : Type) [Fintype σ] (s : ℕ) [NeZero s] {a : ℝ} (ha : 0 < a) :
    0 ≤ dimCap σ s a := by
  unfold dimCap; have := cap_pos s; positivity

theorem baseCost_nonneg (q : ℕ) (X : ℝ) (hT : 0 ≤ T) : 0 ≤ baseCost q T X := by
  unfold baseCost; positivity

theorem unitCost_nonneg (s : ℕ) [NeZero s] : 0 ≤ unitCost s := by
  unfold unitCost; have := nodes_pos s; positivity

theorem fillCost_nonneg (Gm : Geometry σ s) : 0 ≤ fillCost Gm := by
  unfold fillCost; have := unitCost_nonneg s; positivity

theorem extraCost_nonneg (Gm : Geometry σ s) : 0 ≤ extraCost Gm := by
  unfold extraCost; have := unitCost_nonneg s; have := fillCost_nonneg Gm; positivity

theorem fillLoss_nonneg (Gm : Geometry σ s) {a : ℝ} (ha : 0 < a) : 0 ≤ fillLoss Gm a := by
  have := noise_pos σ s ha
  have := dim_nonneg σ s ha
  unfold fillLoss offsetCost; positivity

theorem extraLoss_nonneg (Gm : Geometry σ s) {a : ℝ} (ha : 0 < a) : 0 ≤ extraLoss Gm a := by
  have := lossCoeff_nonneg Gm ha
  have := fillLoss_nonneg Gm ha
  have := dim_nonneg σ s ha
  unfold extraLoss; positivity

omit [DecidableEq σ] in
theorem low_fee (h : Thin P ω) (hT : 1 ≤ T) (hw : exp (-X) ≤ ω) :
    baseCost P.q T X + h.mesh.fee T ≤ unitCost s * baseCost P.q T X := by
  have ht := zero_le_one.trans hT
  have hp := h.pos
  have hc := nodes_pos s
  apply (add_le_add_right (h.fee ht) (baseCost P.q T X)).trans
  apply le_trans (b:=baseCost P.q T X + 6 * (nodesCoeff s / exp (-X) * P.q) * (2*T))
  · have : T+1 ≤ 2*T := by linarith only [hT]
    gcongr
  unfold baseCost unitCost
  apply le_of_eq; ring

structure Reserve (w : Window P) (Gm : Geometry σ s) (ℓ : I → ℕ) (K : ℕ) (X T : ℝ) : Prop where
  room : w.Room ℓ K
  depth : ∀ i, (Window.modulus s (ℓ i):ℝ) + exp (nodesLog s + 2*X) ≤ K
  precision : (w.b:ℝ) ≤ exp (-9*X)*P.q
  x : 1 ≤ X
  t : 1 ≤ T
  travel : w.T = T
  weight : w.W = baseCost P.q T X
  fee : w.fee ≤ fillCost Gm * baseCost P.q T X
  leak : w.err ≤ fillLoss Gm P.a * exp (-X)

namespace Reserve
variable (c : Reserve w Gm ℓ K X T)
include c

theorem step_fee (f : Funded Gm P L ω) (hw : exp (-X) ≤ ω) :
    Gm.stepH (w.lineFee f.toThin.mesh (drive Gm L)) ≤
      (feeCoeff Gm * P.q * (L / ω) + extraCost Gm * baseCost P.q T X,
        extraCost Gm * baseCost P.q T X) := by
  have ht := baseCost_nonneg P.q X (zero_le_one.trans c.t)
  have hut := mul_nonneg (unitCost_nonneg s) ht
  have h₀ := mul_le_mul_of_nonneg_left c.fee (Nat.cast_nonneg Gm.n)
  have h₁ := mul_le_mul_of_nonneg_left
    (low_fee f.toThin c.t hw) (Nat.cast_nonneg Gm.n)
  have h₂ := mul_nonneg (Nat.cast_nonneg Gm.n) hut
  constructor
  · simp only [Geometry.stepH,Prod.smul_fst,Window.lineFee,Prod.fst_add]
    rw [nsmul_eq_mul]
    unfold extraCost
    linarith only [h₀,h₂,f.fee]
  · simp only [Geometry.stepH,Prod.smul_snd,Window.lineFee,Prod.snd_add,c.weight,c.travel]
    rw [nsmul_eq_mul]
    unfold extraCost
    linarith only [h₀,h₁]

theorem step_error (f : Funded Gm P L ω) (hw : exp (-X) ≤ ω) :
    Gm.stepErr L (nodesLog s) (w.lineErr f.toThin.mesh (exp (-X))) ≤
      extraLoss Gm P.a * ω := by
  have h₁ := mul_le_mul_of_nonneg_left
    (c.leak.trans (mul_le_mul_of_nonneg_left hw (fillLoss_nonneg Gm P.pos)))
    (Nat.cast_nonneg Gm.n)
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (dim_nonneg σ s P.pos))
    (Nat.cast_nonneg Gm.n)
  have h₃ := f.err
  unfold Geometry.stepErr at *
  unfold Window.lineErr extraLoss
  linarith only [h₁,h₂,h₃]

theorem travel_step [CommRing R] [IsDomain R] [CharZero R] (f : Funded Gm P L ω)
    (hw : exp (-X) ≤ ω) :
    Passage (w.route R ℓ) L (growth s L)
      (feeCoeff Gm * P.q * (L / ω) + extraCost Gm * baseCost P.q T X,
        extraCost Gm * baseCost P.q T X)
      (extraLoss Gm P.a * ω) (cardCoeff σ s * L + log P.q) := by
  have hk (i : I) : Window.modulus s (ℓ i) + f.toThin.mesh.m ≤ K := by
    exact_mod_cast (add_le_add_right (f.toThin.nodes_cap hw)
      (Window.modulus s (ℓ i):ℝ)).trans (c.depth i)
  have p := Geometry.folded_step (Gm:=Gm) (m:=f.toThin.mesh) (R:=R)
    f.nonneg f.node_margin (f.toThin.nodes f.nonneg f.floor) f.drive_pos f.node_drive f.step_drive
    c.room hk (f.toThin.precision_nat c.x hw c.precision) (f.toThin.precision c.x hw c.precision)
  exact ⟨_, f.log_length, p.mono (c.step_fee f hw) (c.step_error f hw)⟩

theorem folded [CommRing R] [IsDomain R] [CharZero R]
    (h : Account Gm P A L (exp (-X)) n) :
    Passage (w.route R ℓ) L (level s L n)
      (feeRate Gm A * P.q * level s L n + n * (extraCost Gm * baseCost P.q T X),
        n * (extraCost Gm * baseCost P.q T X))
      (extraLoss Gm P.a * packet s A (exp (-X)) n)
      (cardRate σ s * level s L n + P.q) :=
  h.trek (extraLoss_nonneg Gm P.pos) fun _ hi => c.travel_step (h.funded hi) (weight_floor ..)

end Reserve
end Singmaster.Transport.Schedule
end

end Src307

section Src308

noncomputable section
namespace Singmaster.Transport.Schedule
open Singmaster.Graph OAI.NumberTheory.ABC.Transport Real

variable {σ I : Type} [Fintype σ] [DecidableEq σ] {s K M b : ℕ} [NeZero s]
  {P : Profile σ s} {Gm : Geometry σ s} {ℓ : I → ℕ}
  {X B T : ℝ}

structure Storage (Gm : Geometry σ s) (ℓ : I → ℕ) (X B T : ℝ) (M K : ℕ) : Prop where
  x : 1 ≤ X
  t : 1 ≤ T
  ample : nodesLog s + 2*X ≤ B/2
  snug : nodesLog s + 2*X ≤ T
  m : 0 < M
  big : gain σ s * ((gain σ s+1)*(Gm.Ar*M)) ≤ radius B
  steps : (Gm.Ar*M:ℕ) ≤ exp T
  pos : ∀ i, 0 < ℓ i
  prime : ∀ i, (ℓ i).Coprime Gm.c₀
  cost : ∀ i, log (ℓ i) ≤ T
  depth : ∀ i, (Window.modulus s (ℓ i):ℝ) + exp (nodesLog s + 2*X) ≤ K
  bound : ∀ i, (gain σ s+1)*(Gm.c₀*Window.modulus s (ℓ i) + K) ≤ M

namespace Storage
variable (v : Storage Gm ℓ X B T M K) (f : Thin P (exp (-X)))
  (hb : 0 < b) (hb' : (b:ℝ) ≤ exp (-9*X)*P.q)

include v in
theorem buffer : 1 ≤ B := by
  linarith only [v.ample,v.x,nodesLog_nonneg s]

include v hb' in
theorem width (i : I) : (ℓ i:ℝ)^b ≤ exp (baseCost P.q T X) := by
  have hl : (0:ℝ) < ℓ i := by exact_mod_cast v.pos i
  have hq : (b:ℝ) ≤ P.q := hb'.trans (mul_le_of_le_one_left (Nat.cast_nonneg _)
    (exp_le_one_iff.mpr (by linarith only [v.x])))
  apply (log_le_iff_le_exp (pow_pos hl _)).mp
  rw [log_pow]
  apply (mul_le_mul hq (v.cost i) (log_natCast_nonneg _) (Nat.cast_nonneg _)).trans
  exact le_div_self (mul_nonneg (Nat.cast_nonneg P.q) (zero_le_one.trans v.t))
    (exp_pos _) (exp_le_one_iff.mpr (by linarith only [v.x]))

def window : Window P where
  geom := Gm
  mesh := f.mesh
  B := B
  Bpos := zero_le_one.trans v.buffer
  M := M
  Mpos := v.m
  big := v.big
  margin := (f.nodes_cap (X:=X) le_rfl).trans (exp_monotone v.ample)
  T := T
  Tpos := zero_le_one.trans v.t
  steps := v.steps
  nodes := (f.nodes_cap (X:=X) le_rfl).trans (exp_monotone v.snug)
  b := b
  bpos := hb
  bmax := f.precision_nat v.x le_rfl hb'
  ε := exp (-X)
  precision := f.precision v.x le_rfl hb'
  W := baseCost P.q T X
  Wpos := baseCost_nonneg P.q X (zero_le_one.trans v.t)

theorem reserve : Reserve (v.window f hb hb') Gm ℓ K X T := by
  have hfee := low_fee f v.t (X:=X) le_rfl
  have hoff : exp (-B/2) ≤ exp (-X) := exp_monotone
    (by linarith only [v.ample,nodesLog_nonneg s,v.x])
  refine ⟨⟨fun i => ⟨v.pos i,v.prime i,v.width hb' i⟩,v.bound⟩,
    v.depth,hb',v.x,v.t,rfl,rfl,?_,?_⟩
  · change (Gm.nr:ℝ)*(baseCost P.q T X + f.mesh.fee T) ≤ Gm.nr * unitCost s * baseCost P.q T X
    rw [mul_assoc (Gm.nr:ℝ) (unitCost s)]
    exact mul_le_mul_of_nonneg_left hfee (Nat.cast_nonneg _)
  · change (Gm.nr:ℝ)*(f.mesh.err + dimCap σ s P.a*exp (-X) +
      2*(offsetCost σ s Gm.c₀ 1 * exp (-B/2))) ≤ _
    rw [f.err,fillLoss]
    have ha : 0 ≤ offsetCost σ s Gm.c₀ 1 := by unfold offsetCost; positivity
    have hu := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hoff ha) (Nat.cast_nonneg Gm.nr)
    linarith only [hu]

theorem log_pad :
    log (Fintype.card (v.window f hb hb').Pad) ≤ cardCoeff σ s * B + log P.q := by
  have hl := f.log_slots ((f.nodes_cap (X:=X) le_rfl).trans (exp_monotone v.ample))
  have hu := log_card_level (σ:=σ) (s:=s) (zero_le_one.trans v.buffer)
  have hv := mul_le_mul_of_nonneg_left v.buffer (Nat.cast_nonneg (W₀ σ s))
  change log (Fintype.card (f.mesh.Slots × Level σ s B)) ≤ _
  rw [log_card_prod]
  unfold cardCoeff W₀ at *
  linarith only [hl,hu,hv,v.buffer,(Nat.cast_nonneg (Fintype.card (Slot σ s)) : (0:ℝ) ≤ _)]

end Storage
end Singmaster.Transport.Schedule
end

end Src308

section Src309

noncomputable section
namespace Singmaster.Transport.Schedule
open Singmaster.Graph Real Filter
open scoped Topology

variable {σ : Type} [Fintype σ] [DecidableEq σ] {s j : ℕ} [NeZero s]
  {Gm : Geometry σ s} {a κ X A B C D Y Z : ℝ}

theorem scale_ge (C : ℝ) (hA : 0 < A) : ∀ᶠ x : ℝ in atTop, C ≤ A*x := by
  filter_upwards [eventually_ge_atTop (C/A)] with x hx
  exact (div_le_iff₀' hA).mp hx

theorem exp_gain (C : ℝ) (h : Y < Z) :
    ∀ᶠ x : ℝ in atTop, C * exp (Y*x) ≤ exp (Z*x) := by
  filter_upwards [scale_ge C (sub_pos.mpr h)] with x hx
  rw [← le_div_iff₀ (exp_pos _), ← exp_sub, ← sub_mul]
  exact hx.trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))

theorem radius_gain (C : ℕ) (hY : 0 ≤ Y) (h : Y < Z) :
    ∀ᶠ x : ℝ in atTop, ((C*radius (Y*x):ℕ):ℝ) ≤ exp (Z*x) := by
  filter_upwards [eventually_ge_atTop (0:ℝ), exp_gain ((C:ℝ)*exp 1) h] with x hx he
  rw [Nat.cast_mul]
  apply (mul_le_mul_of_nonneg_left (radius_le (mul_nonneg hY hx)) (Nat.cast_nonneg C)).trans
  rwa [exp_add,← mul_assoc]

theorem radius_reserve (C : ℕ) (hY : 0 ≤ Y) (h : Y < Z) :
    ∀ᶠ x : ℝ in atTop, C*radius (Y*x) ≤ radius (Z*x) := by
  filter_upwards [radius_gain C hY h] with x hx
  exact_mod_cast hx.trans (exp_le_radius _)

theorem slow_fade (C D : ℝ) (hA : 0 < A) :
    ∀ᶠ x : ℝ in atTop, (C + D*x) * exp (-x) ≤ A := by
  have h₀ := tendsto_exp_neg_atTop_nhds_zero.const_mul C
  have h₁ := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul D
  filter_upwards [(h₀.add h₁).eventually_lt_const
    (show C*0 + D*0 < A by simpa using hA)] with x hx
  simp only [pow_one] at hx
  linarith only [hx]

theorem fast_fade (C : ℝ) (hD : 0 < D) (hA : 0 < A) :
    ∀ᶠ x : ℝ in atTop, C*exp (-D*x) ≤ A := by
  have h : Tendsto (fun x => D*x) atTop atTop :=
    Tendsto.const_mul_atTop hD (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id)
  have hh : ∀ᶠ x : ℝ in atTop, C*exp (-x) ≤ A := by
    simpa using slow_fade C 0 hA
  simpa only [neg_mul] using h.eventually hh

theorem ample_eventually (Gm : Geometry σ s) (ha : 0 < a) :
    ∀ᶠ B : ℝ in atTop, Ample Gm a (lo σ s B) := by
  have hw : (0:ℝ) < W₀ σ s := zero_lt_one.trans_le (w_ge _ _)
  have hs := nat_pos s
  let D := (2*(W₀ σ s:ℝ))⁻¹
  have hd : 0 < D := by unfold D; positivity
  have hf : 0 < D / (32*s) := by positivity
  filter_upwards [scale_ge (32*(s:ℝ)) hd,scale_ge (1+log Gm.A) hd,
    scale_ge (4*nodesLog s) hd,fast_fade 3 hf one_pos,
    fast_fade (4*W₀ σ s*3) hf ha] with B h₀ h₁ h₂ h₃ h₄
  have he : lo σ s B = D*B := by unfold lo D; ring
  have he' : headroom s (D*B) = exp (-(D/(32*s))*B) := by unfold headroom; congr 1; ring
  rw [he]
  exact ⟨h₀,h₁,h₂,by rwa [he'],by rwa [he',← mul_assoc]⟩

omit [DecidableEq σ] in
theorem alpha_bound (σ : Type) [Fintype σ] (s : ℕ) [NeZero s]
    (hB : 0 ≤ B) :
    headroom s (lo σ s B) ≤ exp ((-(2*lambda σ s))*B) := by
  have hw : (0:ℝ) < W₀ σ s := zero_lt_one.trans_le (w_ge _ _)
  have hs := nat_pos s
  apply exp_monotone
  unfold lo lambda
  field_simp
  linarith

omit [DecidableEq σ] in
theorem beta_bound (hk : 0 < κ) (hj : 2*(κ+1) ≤ ratio s^j * lambda σ s)
    (hB : 0 ≤ B) : headroom s (hi σ s j B) ≤ exp ((-(κ+1))*B) := by
  have hr := pow_pos (ratio_pos s) j
  have h₀ := (exp_le_exp.mp (alpha_bound σ s hB))
  apply exp_monotone
  calc
    _ = ratio s^j * (-lo σ s B/(32*s)) := by unfold hi; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₀ hr.le
    _ = -(2*(ratio s^j*lambda σ s))*B := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hk,hj]) hB

structure Policy (Gm : Geometry σ s) (a κ : ℝ) (j : ℕ) (B : ℝ) : Prop where
  pos : 0 < B
  room : Ample Gm a (lo σ s B)
  shared : lossCoeff Gm a * packet s (lo σ s B) 0 j ≤ exp (-lambda σ s * B)
  usual : lossCoeff Gm a * (headroom s (hi σ s j B) * (2*extent s)) ≤ exp (-κ*B)/16
  special : extraLoss Gm a * (headroom s (hi σ s j B) * (2*extent s)) ≤ exp (-κ*B)/16

omit [DecidableEq σ] in
theorem fee_margin (hκ : 0 < κ) (hj : 2*(κ+1) ≤ ratio s^j * lambda σ s)
    {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ B : ℝ in atTop,
      C*(headroom s (hi σ s j B) * (2*extent s)) ≤ exp (-κ*B)/16 := by
  have hs := extent_pos s
  filter_upwards [eventually_ge_atTop (0:ℝ),
    exp_gain (16*C*(2*extent s)) (show -(κ+1) < -κ by linarith)] with B hB hu
  have hx := mul_le_mul_of_nonneg_left (beta_bound hκ hj hB)
    (by positivity : 0 ≤ 16*C*(2*extent s))
  linarith only [hx,hu]

theorem policy (Gm : Geometry σ s) (ha : 0 < a) (hκ : 0 < κ)
    (hj : 2*(κ+1) ≤ ratio s^j * lambda σ s) :
    ∀ᶠ B : ℝ in atTop, Policy Gm a κ j B := by
  have hc := lossCoeff_nonneg Gm ha
  have hd := extraLoss_nonneg Gm ha
  have hs := extent_pos s
  have he : -(2*lambda σ s) < -lambda σ s := by linarith only [lambda_pos σ s]
  filter_upwards [eventually_gt_atTop (0:ℝ),ample_eventually Gm ha,
    exp_gain (lossCoeff Gm a * (2*extent s)) he,fee_margin hκ hj hc,fee_margin hκ hj hd]
    with B hB hu h₀ h₁ h₂
  refine ⟨hB,hu,?_,h₁,h₂⟩
  simp only [packet,mul_zero,add_zero]
  have h := mul_le_mul_of_nonneg_left (alpha_bound σ s hB.le) (by positivity :
    0 ≤ lossCoeff Gm a * (2*extent s))
  linarith only [h,h₀]

theorem Policy.low_high (d : Policy Gm a κ j B) : lo σ s B ≤ hi σ s j B :=
  le_mul_of_one_le_left d.room.nonneg (one_le_pow₀ (ratio_gt s).le)

theorem Policy.high (d : Policy Gm a κ j B) : Ample Gm a (hi σ s j B) :=
  d.room.up d.low_high

end Singmaster.Transport.Schedule
end

end Src309
