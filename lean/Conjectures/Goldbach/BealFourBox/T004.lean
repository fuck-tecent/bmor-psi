import Mathlib
import Conjectures.Goldbach.BealFourBox.B000
import Conjectures.Goldbach.BealFourBox.B007
import Conjectures.Goldbach.BealFourBox.B008
import Conjectures.Goldbach.BealFourBox.B013
import Conjectures.Goldbach.BealFourBox.F000
import Conjectures.Goldbach.BealFourBox.F001
import Conjectures.Goldbach.BealFourBox.L005
import Conjectures.Goldbach.BealFourBox.T001
import Conjectures.Goldbach.BealFourBox.T003
import Conjectures.Goldbach.BealFourBox.W001

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

-- OAI.NumberTheory.Beal.Width.Setup
section
noncomputable section
namespace OAI.NumberTheory.Beal.Width
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Filter Matrix
open scoped BigOperators
section
structure Setup (K : Type) [Field K] [NumberField K] (D : ℕ) where
  angle : Angle
  q : ℕ
  pos : 0 < q
  aux : FinPlace K
  L : Low K D
  S : Shape aux D q
variable {K : Type} [Field K] [NumberField K] {D : ℕ}
namespace Setup
variable (P : Setup K D)
instance : NeZero P.q := ⟨P.pos.ne'⟩
def stage : Stage K P.q := ⟨P.L.δ, P.S.M⟩
def packet {A : Type} (l : A → Leaf K P.q) : Packet K P.q A :=
  ⟨P.angle, P.stage, l⟩
def mix (x : Fin P.q → 𝓞 K) (z : P.L.Digits P.q) (j : Fin P.q) : 𝓞 K :=
  D * x j + P.L.signal z j
open scoped Classical in
def expand (l : Leaf K P.q) : Leaf K P.q :=
  ⟨l.α × P.L.Digits P.q, fun x => P.mix (l.sig x.1) x.2⟩
def leaf (n : ℕ) : Leaf K P.q :=
  Nat.rec P.S.leaf (fun _ => P.expand) n
def family : Family K := ⟨P.q, P.angle, P.stage, P.leaf⟩
theorem leaf_zero : P.leaf 0 = P.S.leaf := rfl
theorem leaf_succ (n) : P.leaf (n+1) = P.expand (P.leaf n) := rfl
include P in
theorem D_two : (2 : ℝ) ≤ D := by exact_mod_cast P.L.gt
include P in
theorem D_pos : (0 : ℝ) < D := two_pos.trans_le P.D_two
theorem width_expand (l) : (P.expand l).width = l.width + log D := by
  have hc : Fintype.card (P.expand l).α = Fintype.card l.α * (D ^ (finrank ℚ K)) ^ P.q := by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card (l.α × P.L.Digits P.q) = _
    rw [Nat.card_prod, P.L.card_digits, Nat.card_eq_fintype_card]
  have hD := P.D_pos
  have he : 0 < (finrank ℚ K) := Module.finrank_pos
  rw [Leaf.width, Leaf.width, hc, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    log_mul (by positivity) (by positivity), log_pow, log_pow, add_div, ← mul_assoc,
    mul_div_cancel_left₀ _ (mul_ne_zero (Nat.cast_ne_zero.mpr P.pos.ne')
      (Nat.cast_ne_zero.mpr he.ne'))]
theorem width (n) : (P.leaf n).width = start P.aux + n * log D := by
  induction n with
  | zero => rw [leaf_zero, Shape.width _ P.pos, Nat.cast_zero, zero_mul, add_zero]
  | succ n ih =>
    rw [leaf_succ, width_expand, ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc]
structure Static (g : Rate) (ε : ℝ) : Prop where
  q_lo : g.n 10000000 ≤ P.q
  q_hi : P.q ≤ g.n 100000000
  m_le (i : P.L.ι) : P.L.m i ≤ g.n 1
  step_log : (finrank ℚ K) * log D ≤ g.r 1
  launch_log : log (Nat.card (Res P.aux)) ≤ g.r 1
  width_zero : (P.leaf 0).width ≤ g.r 10
  shaped (n : ℕ) : (P.leaf n).Shaped ε
  tame (n : ℕ) : P.stage.Tame (P.leaf n) (g.r 10)
end Setup
end
variable {K : Type} [Field K] [NumberField K] {D : ℕ}
namespace Setup
variable (P : Setup K D)
section
variable {B : ℝ} (hB : 0 ≤ B) (hlo : ∀ z : P.L.Digits P.q, Small B (P.L.signal z))
include hB hlo
private theorem margin_mix (x z j σ) :
    ‖embO σ (P.mix x z j)‖ + B ≤ D * (‖embO σ (x j)‖ + B) := by
  rw [mix, map_add, map_mul, map_natCast]
  refine (add_le_add_left (norm_add_le ..) _).trans ?_
  rw [norm_mul, Complex.norm_natCast, mul_add, add_assoc]
  exact add_le_add_right
    ((add_le_add_left (hlo z j σ) _).trans (by rw [← two_mul]; gcongr; exact P.D_two)) _
private theorem power_mix (x z) :
    power B (P.mix x z) ≤ (D : ℝ) ^ 2 * power B x := by
  simp only [power, Finset.mul_expect]
  refine Finset.expect_le_expect fun j _ => Finset.expect_le_expect fun σ _ => ?_
  rw [mul_add, mul_one, ← mul_pow]
  exact add_le_add (one_le_pow₀ (one_le_two.trans P.D_two))
    (pow_le_pow_left₀ (by positivity) (P.margin_mix hB hlo x z j σ) _)
open scoped Classical in
private theorem power_expand (l : Leaf K P.q) :
    𝔼 y, power B ((P.expand l).sig y) ≤ (D : ℝ) ^ 2 * 𝔼 x, power B (l.sig x) := by
  change 𝔼 y : l.α × P.L.Digits P.q, power B (P.mix (l.sig y.1) y.2) ≤ _
  rw [← Finset.univ_product_univ, Finset.expect_product, Finset.mul_expect]
  exact Finset.expect_le_expect fun x _ =>
    Finset.expect_le Finset.univ_nonempty (fun z _ => P.power_mix hB hlo (l.sig x) z)
variable {C ε : ℝ} (hs : P.S.Bounds B ε C)
include hs
private theorem power_le (n) :
    𝔼 x, power B ((P.leaf n).sig x) ≤ exp ((P.leaf n).width + sphereTerm K + ε) ^ 2 := by
  induction n with
  | zero =>
    rw [leaf_zero, P.S.width P.pos]
    exact hs.power_le
  | succ n ih =>
    rw [leaf_succ, width_expand]
    refine (P.power_expand hB hlo _).trans <|
      (mul_le_mul_of_nonneg_left ih (sq_nonneg _)).trans_eq ?_
    rw [add_comm _ (log D), add_assoc (log D), add_assoc (log D), exp_add (log D),
      exp_log P.D_pos, mul_pow]
private theorem shaped (n) : (P.leaf n).Shaped ε := by
  rw [Leaf.Shaped, div_le_iff₀' two_pos, log_le_iff_le_exp (by positivity),
    two_mul, exp_add, ← pow_two, add_sub_assoc]
  refine le_trans ?_ (P.power_le hB hlo hs n)
  calc
    _ = 𝔼 x, 𝔼 i, 𝔼 σ : K →+* ℂ, (1 + ‖embO σ ((P.leaf n).sig x i)‖ ^ 2) := by
      simp only [Finset.expect_add_distrib, Fintype.expect_const]
      congr 1
      refine Eq.trans ?_ (Finset.expect_comm ..).symm
      exact Finset.expect_congr rfl fun _ _ => Finset.expect_comm ..
    _ ≤ _ := by
      unfold power
      gcongr
      exact le_add_of_nonneg_right hB
private theorem signal_le {R : ℝ} (hR : 0 ≤ R) (hR' : C + B ≤ R) (n x) :
    Small (R * exp (P.leaf n).width) ((P.leaf n).sig x) := by
  intro j σ
  refine (le_add_of_nonneg_right hB).trans ?_
  induction n with
  | zero =>
    have e : 1 ≤ exp (start P.aux) := one_le_exp_iff.mpr (by
      unfold start
      exact div_nonneg (log_nonneg (by exact_mod_cast Fintype.card_pos)) (by positivity))
    refine (add_le_add_left (hs.signal x j σ) _).trans (hR'.trans ?_)
    rw [leaf_zero, P.S.width P.pos]
    exact le_mul_of_one_le_right hR e
  | succ n ih =>
    refine (P.margin_mix hB hlo ((P.leaf n).sig x.1) x.2 j σ).trans <|
      (mul_le_mul_of_nonneg_left (ih x.1) P.D_pos.le).trans_eq ?_
    rw [leaf_succ, width_expand, exp_add, exp_log P.D_pos, mul_comm (D : ℝ), mul_assoc]
end
section
variable {R : ℝ} (hR : 1 ≤ R) (hq : (P.q : ℝ) ≤ R)
include hR hq
omit hR in
private theorem sum_le {f : Fin P.q → 𝓞 K} {σ : K →+* ℂ} {u : ℝ} (hu : 0 ≤ u)
    (h : ∀ i, ‖embO σ (f i)‖ ≤ u) :
    ‖embO σ (∑ i, f i)‖ ≤ R * u := by
  rw [map_sum]
  refine (norm_sum_le_of_le _ (fun i _ => h i)).trans ?_
  simpa using mul_le_mul_of_nonneg_right hq hu
private theorem gate_le (hM : ∀ i, Small R (P.S.M i)) (hd : ∀ σ, ‖embO σ P.L.δ‖ ≤ R)
    {x y : Fin P.q → 𝓞 K} {u : ℝ} (hu : 0 ≤ u)
    (hx : Small (R * u) x) (hy : Small (R * u) y) :
    Small (R ^ 9 * u ^ 2) (P.stage.gate x y) := by
  have hR₀ := zero_le_one.trans hR
  let V := R * (R * (R * u))
  have hV : 0 ≤ V := by positivity
  intro k σ
  have hv (z : Fin P.q → 𝓞 K) (hz : Small (R * u) z) (i) :
      ‖embO σ ((P.stage.M *ᵥ z) i)‖ ≤ V := by
    rw [mulVec, dotProduct]
    refine P.sum_le hq (by positivity) (fun j => ?_)
    rw [map_mul, norm_mul]
    exact mul_le_mul (hM i j σ) (hz j σ) (norm_nonneg _) hR₀
  rw [Stage.gate, Stage.mul, show R ^ 9 * u ^ 2 = R * (R * (R * (V * V))) by unfold V; ring]
  refine P.sum_le hq (by positivity) (fun i =>
    P.sum_le hq (by positivity) (fun j => ?_))
  have h := mul_le_mul (hv x hx i) (hv y hy j) (norm_nonneg _) hV
  split_ifs
  · rw [map_mul, norm_mul]
    exact h.trans (le_mul_of_one_le_left (by positivity) hR)
  · rw [map_mul, norm_mul, map_mul, norm_mul]
    exact mul_le_mul (hd σ) h (by positivity) hR₀
  · rw [map_zero, norm_zero]
    positivity
private theorem tame {B ε C c : ℝ} (hB : 0 ≤ B)
    (hlo : ∀ z : P.L.Digits P.q, Small B (P.L.signal z))
    (hs : P.S.Bounds B ε C)
    (hR' : C + B ≤ R) (hd : ∀ σ, ‖embO σ P.L.δ‖ ≤ R) (hc : R ^ 9 ≤ exp c)
    (n : ℕ) : P.stage.Tame (P.leaf n) c := by
  have hx := P.signal_le hB hlo hs (zero_le_one.trans hR) hR' n
  constructor
  · intro σ x i
    rw [exp_add, mul_comm]
    exact (hx x i σ).trans (mul_le_mul_of_nonneg_right
      ((le_self_pow₀ hR (by decide)).trans hc) (exp_pos _).le)
  · intro σ x y i
    rw [exp_add, two_mul, exp_add, ← pow_two, mul_comm]
    have hM : ∀ i, Small R (P.S.M i) := fun i j τ =>
      (hs.mat i j τ).trans ((le_add_of_nonneg_right hB).trans hR')
    exact (P.gate_le hR hq hM hd (exp_pos _).le (hx x) (hx y) i σ).trans
      (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
end
end Setup
private theorem rate_pow (g : Rate) :
    g.r 100000000 ^ 9 ≤ exp (g.r 10) := by
  have hp := g.r_pos 1
  rw [g.r_pow, ← log_le_iff_le_exp (g.r_pos _), g.log_r]
  have h1 : ((100000000 * (9 : ℤ) : ℤ) : ℝ) ≤ g.r 1 :=
    le_trans (by norm_num) g.big.le
  exact le_trans (mul_le_mul_of_nonneg_left (log_le_self (by positivity)) (by positivity))
    ((mul_le_mul_of_nonneg_right h1 (by positivity)).trans (by
      rw [← g.r_add]; exact g.r_strictMono.monotone (by decide)))
theorem exists_setup (hD : 1 < D) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ g in atTop, ∀ a : Angle, ∃ P : Setup K D, P.angle = a ∧ P.Static g ε := by
  obtain ⟨L⟩ := low_exists (K := K) hD
  obtain ⟨B, hB, hlo⟩ := L.bound_signal
  obtain ⟨v, C, _hC, b, hb, hs⟩ := exists_shapes (K := K) (one_pos.trans hD) hB hε
  obtain ⟨M, hM⟩ := Finite.exists_le L.m
  obtain ⟨E, hE⟩ := Finite.exists_le fun σ => ‖embO σ L.δ‖
  filter_upwards [Rate.big_n b, Rate.big_n M, Rate.big_r E,
    Rate.big_r (C + B), Rate.big_r (start v), Rate.big_r (log (Nat.card (Res v))),
    Rate.big_r (finrank ℚ K * log D)] with g hb' hm he hc hw hl hd a
  obtain ⟨S, hS⟩ := hs _ (g.n_pos 10000000)
  let P : Setup K D := ⟨a, _, Nat.mul_pos (g.n_pos _) hb, v, L, S⟩
  have hq : P.q ≤ g.n 100000000 := (Nat.mul_le_mul_left _ hb').trans (by
    rw [← g.n_add]; exact g.n_strictMono.monotone (by decide))
  have hr : g.r 1 ≤ g.r 100000000 := g.r_strictMono.monotone (by decide)
  refine ⟨P, rfl, {
    q_lo := Nat.le_mul_of_pos_right _ hb
    q_hi := hq
    m_le := fun i => (hM i).trans hm
    step_log := hd
    launch_log := hl
    width_zero := ?_
    shaped := P.shaped hB hlo hS
    tame := P.tame ?_ ?_ hB hlo hS (hc.trans hr)
      (fun σ => (hE σ).trans (he.trans hr)) (rate_pow g)
  }⟩
  · rw [P.leaf_zero, P.S.width P.pos]
    exact hw.trans (g.r_strictMono.monotone (by decide))
  · rw [← g.r_zero]
    exact g.r_strictMono.monotone (by decide)
  · exact (Nat.cast_le (α := ℝ)).mpr hq |>.trans_eq (g.cast_n _)
end OAI.NumberTheory.Beal.Width
end
end

-- OAI.NumberTheory.Beal.Width.Algebra
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Width
open NumberField Matrix
variable {K : Type} [Field K] {q : ℕ}
def twist (S : Stage K q) (k i j : Fin q) : 𝓞 K :=
  if i.val + j.val = k.val then 1 else if i.val + j.val = k.val + q then S.δ else 0
theorem mul_sum (S : Stage K q) (x y) (k) :
    S.mul x y k = ∑ i, ∑ j, twist S k i j * (x i * y j) := by
  simp [Stage.mul, twist, ite_mul]
variable [NumberField K] {D : ℕ}
namespace Setup
variable (P : Setup K D)
theorem gate_mix (x y z w k) :
    P.stage.gate (P.mix x z) (P.mix y w) k =
      D ^ 2 * P.stage.gate x y k +
      D * P.stage.gate x (P.L.signal w) k +
      P.stage.gate (P.L.signal z) (P.mix y w) k := by
  have h (x z) : P.mix x z = (D : 𝓞 K) • x + P.L.signal z := rfl
  simp only [Stage.gate, mul_sum, h, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
theorem launch_red (x : Bool × Fin P.S.d → Res P.aux) (k : Fin P.q) :
    Res.red P.aux (P.stage.gate (P.S.sig (fun i => x (false, i)))
      (P.S.sig (fun i => x (true, i))) k) = Segre.coeff x k := by
  have h := P.S.len
  have hd : P.S.d ≤ P.q := by omega
  have miss (i : Fin P.q) (hi : i ∉ Set.range (Fin.castLE hd)) :
      ¬i.val < P.S.d := fun e => hi ⟨⟨_, e⟩, rfl⟩
  simp only [Stage.gate, mul_sum, map_sum, map_mul, stage, P.S.target, Segre.coeff]
  symm
  refine Fintype.sum_of_injective _ (Fin.castLE_injective hd) _ _ (fun i hi => ?_) (fun i => ?_)
  · simp [miss i hi]
  refine Fintype.sum_of_injective _ (Fin.castLE_injective hd) _ _ (fun j hj => ?_) (fun j => ?_)
  · simp [miss j hj]
  have e : i.val + j.val ≠ k.val + P.q := by omega
  by_cases a : i.val + j.val = k.val
  · simp [twist, a]
  · simp [twist, a, e]
def slot (a : ℕ) : Fin P.q := ⟨a % P.q, Nat.mod_lt _ P.pos⟩
private theorem twist_slot (r a b : ℕ) :
    ∃ c : ℕ, (a + b) / P.q = a / P.q + b / P.q + c ∧
      twist P.stage (P.slot r) (P.slot a) (P.slot b) =
        if (a + b) % P.q = r % P.q then P.L.δ ^ c else 0 := by
  refine ⟨_, Nat.add_div P.pos, ?_⟩
  have hr := Nat.mod_lt r P.pos
  simp only [twist, slot, stage, Nat.add_mod_eq_sub]
  by_cases hc : a % P.q + b % P.q < P.q
  · simp [hc, not_le.mpr hc, show a % P.q + b % P.q ≠ r % P.q + P.q by omega]
  · have he : a % P.q + b % P.q - P.q = r % P.q ↔
        a % P.q + b % P.q = r % P.q + P.q := by omega
    simp [hc, le_of_not_gt hc, he, show a % P.q + b % P.q ≠ r % P.q by omega]
    split <;> simp_all
abbrev N (i : P.L.ι) := P.L.len P.q i
abbrev Idx (i : P.L.ι) := Fin (P.N i) ⊕ Fin P.q
def deg {i : P.L.ι} : P.Idx i → ℕ
  | .inl a => a.val
  | .inr j => P.N i + j.val
variable (i : P.L.ι)
def term (x : Fin P.q → 𝓞 K) (z : P.L.Digits P.q) : P.Idx i → 𝓞 K
  | .inl a => P.L.δ ^ (a.val / P.q) * P.L.rep i (z i a)
  | .inr j =>
      (P.stage.M *ᵥ P.mix x z) j -
        ∑ k : Fin (P.L.m i), P.L.δ ^ k.val * P.L.rep i (z i (finProdFinEquiv (k, j)))
private theorem term_mem (x z) (a : P.Idx i) :
    P.term i x z a ∈ P.L.prime i ^ (P.deg a / P.q) := by
  cases a with
  | inl a => exact Ideal.mul_mem_right _ _ (P.L.delta_pow_mem i _)
  | inr j =>
    have hd : (P.N i + j.val) / P.q = P.L.m i := by
      rw [N, Low.len, mul_comm, Nat.mul_add_div P.pos, Nat.div_eq_of_lt j.isLt, add_zero]
    rw [term, deg, hd]
    have h : (P.stage.M *ᵥ P.mix x z) j - P.L.signal z j ∈ P.L.prime i ^ P.L.m i := by
      refine (P.L.dvd_iff _).mp ?_ i
      rw [← sub_add_sub_cancel _ (P.mix x z j)]
      exact dvd_add (dvd_trans (dvd_pow_self _ two_ne_zero) (P.S.sub_dvd ..))
        (by rw [mix, add_sub_cancel_right]; exact dvd_mul_right _ _)
    rw [← sub_add_sub_cancel _ (P.L.signal z j)]
    exact add_mem h (P.L.signal_lead z j i)
private theorem sum_term (x z) (j : Fin P.q) :
    (∑ a, if P.slot (P.deg a) = j then P.term i x z a else 0) =
      (P.stage.M *ᵥ P.mix x z) j := by
  have s1 (k : Fin (P.L.m i)) (j : Fin P.q) :
      P.slot (finProdFinEquiv (k, j)).val = j :=
    congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (k, j))
  have s2 (j : Fin P.q) : P.slot (P.N i + j.val) = j := by
    ext
    rw [slot]
    change _ % _ = _
    rw [N, Low.len, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  have s3 (k : Fin (P.L.m i)) (j : Fin P.q) :
      (finProdFinEquiv (k, j)).val / P.q = k.val :=
    congrArg (fun a => a.1.val) (finProdFinEquiv.symm_apply_apply (k, j))
  rw [Fintype.sum_sum_type, ← Equiv.sum_comp (finProdFinEquiv
    (m := P.L.m i) (n := P.q)), Fintype.sum_prod_type]
  simp only [deg, term, s1, s2, s3, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, add_sub_cancel]
def contrib (x y : Fin P.q → 𝓞 K) (z w : P.L.Digits P.q) (r : ℕ)
    (a b : P.Idx i) : 𝓞 K :=
  twist P.stage (P.slot r) (P.slot (P.deg a)) (P.slot (P.deg b)) *
    (P.term i x z a * P.term i y w b)
private theorem gate_contrib (x y) (z w) (r : ℕ) :
    P.stage.gate (P.mix x z) (P.mix y w) (P.slot r) =
      ∑ a, ∑ b, P.contrib i x y z w r a b := by
  have row (j : Fin P.q) :
      (∑ k, twist P.stage (P.slot r) j k *
        ((P.stage.M *ᵥ P.mix x z) j * (P.stage.M *ᵥ P.mix y w) k)) =
      ∑ b, twist P.stage (P.slot r) j (P.slot (P.deg b)) *
        ((P.stage.M *ᵥ P.mix x z) j * P.term i y w b) := by
    simp only [← P.sum_term i y w, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    simp
  simp only [Stage.gate, mul_sum, row]
  rw [Finset.sum_comm]
  refine Eq.trans ?_ (Finset.sum_comm (f := fun b a => P.contrib i x y z w r a b))
  refine Finset.sum_congr rfl (fun b _ => ?_)
  simp only [← P.sum_term i x z, Finset.sum_mul, Finset.mul_sum, ite_mul, zero_mul, mul_ite,
    mul_zero]
  rw [Finset.sum_comm]
  simp [contrib]
private theorem contrib_high (x y) (z w) (r : ℕ) (a b : P.Idx i)
    (h : r < P.deg a + P.deg b) :
    P.L.clip i (r / P.q) (P.contrib i x y z w r a b) = 0 := by
  obtain ⟨c, hc, ht⟩ := P.twist_slot r (P.deg a) (P.deg b)
  rw [contrib, ht]
  split
  · rename_i he
    have hs : r / P.q < (P.deg a + P.deg b) / P.q := by
      apply lt_of_not_ge
      intro hf
      have e := Nat.mul_le_mul_left P.q hf
      apply h.not_ge
      simpa only [Nat.mod_add_div] using Nat.add_le_add he.le e
    rw [Low.clip_zero]
    apply Ideal.pow_le_pow_right hs
    rw [hc, pow_add, pow_add, mul_comm _ (_ ^ c)]
    exact Ideal.mul_mem_mul (P.L.delta_pow_mem ..)
      (Ideal.mul_mem_mul (P.term_mem ..) (P.term_mem ..))
  · rw [zero_mul, map_zero]
private theorem contrib_head (x y) (z w) (r : ℕ) (a b : Fin (P.N i)) (h : a.val + b.val = r) :
    P.L.clip i (r / P.q) (P.contrib i x y z w r (.inl a) (.inl b)) =
      P.L.insertLast i (r / P.q) (z i a * w i b) := by
  obtain ⟨c, hc, ht⟩ := P.twist_slot r a.val b.val
  rw [contrib, deg, deg, term, term, ht, ite_eq_left (by rw [h])]
  conv_rhs =>
    rw [← P.L.red_rep i (z i a), ← P.L.red_rep i (w i b), ← map_mul, Low.insertLast_red]
  rw [h] at hc
  congr 1
  rw [hc, pow_add, pow_add]
  ac_rfl
end Setup
def wi (n a : ℕ) := 2 * n - 1 - 2 * a
def wo (n r : ℕ) := 2 * n - 1 - r
namespace Setup
variable (P : Setup K D) (i : P.L.ι)
theorem carry (x : Bool → Fin P.q → 𝓞 K) (z : Bool → P.L.Digits P.q)
    (r : ℕ) (hr : r < 2 * P.N i - 1) :
    P.L.clip i (r / P.q)
      (P.stage.gate (P.mix (x false) (z false)) (P.mix (x true) (z true)) (P.slot r)) =
    P.L.insertLast i (r / P.q) (Segre.coeff (fun v : Bool × Fin (P.N i) => z v.1 i v.2) r) +
      ∑ a, ∑ b,
        if 2 * wo (P.N i) r < wi (P.N i) (P.deg a) + wi (P.N i) (P.deg b) then
          P.L.clip i (r / P.q) (P.contrib i (x false) (x true) (z false) (z true) r a b)
        else 0 := by
  rw [P.gate_contrib i, ← sub_eq_iff_eq_add, eq_comm]
  simp only [Segre.coeff, map_sum, ← Finset.sum_sub_distrib]
  have high (a : P.Idx i) (ha : a ∉ Set.range Sum.inl) : P.N i ≤ P.deg a := by
    cases a with
    | inl a => exact (ha ⟨_, rfl⟩).elim
    | inr j => exact Nat.le_add_right ..
  unfold wo wi
  refine Fintype.sum_of_injective _ Sum.inl_injective _ _ ?_ (fun a => ?_)
  · intro a ha
    refine Finset.sum_eq_zero fun b _ => ?_
    split
    · exact sub_self _
    rw [sub_zero]
    exact P.contrib_high i _ _ _ _ _ _ _ (by have := high a ha; omega)
  refine Fintype.sum_of_injective _ Sum.inl_injective _ _ ?_ (fun b => ?_)
  · intro b hb
    split
    · exact sub_self _
    rw [sub_zero]
    exact P.contrib_high i _ _ _ _ _ _ _ (by have := high b hb; omega)
  rw [deg, deg]
  split
  · rename_i h
    rw [ite_eq_right (by omega), sub_zero, P.contrib_head _ _ _ _ _ _ _ _ h]
  rw [map_zero]
  split
  · exact (sub_self _).symm
  rw [sub_zero]
  exact (P.contrib_high i _ _ _ _ _ _ _ (by rw [deg, deg]; omega)).symm
end Setup
end OAI.NumberTheory.Beal.Width
end
end
end

-- OAI.NumberTheory.Beal.Width.Gradient
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Width
open Real
def ig (n : ℕ) (s : ℝ) (a : ℕ) := 2 * s * wi n a
def og (n : ℕ) (s H : ℝ) (r : ℕ) := 2 * s * wo n r + H
def widen (g : Angle) (x : ℝ) := (1 + 2 * g.η) * x
def cap (g : Angle) (n : ℕ) (H : ℝ) (a : ℕ) := widen g (ig n (2 * H) a + H)
def center (n : ℕ) (s : ℝ) := 2 * s * n
variable {n : ℕ} {s H : ℝ}
theorem ig_nonneg (hs : 0 ≤ s) (n a : ℕ) : 0 ≤ ig n s a := by
  unfold ig; positivity
theorem ig_lb (hs : 0 ≤ s) (a : Fin n) : 2 * s ≤ ig n s a :=
  le_mul_of_one_le_right (by positivity) (by exact_mod_cast (show 1 ≤ wi n a by unfold wi; omega))
theorem ig_high {a : ℕ} (ha : n ≤ a) : ig n s a = 0 := by
  rw [ig, show wi n a = 0 by unfold wi; omega, Nat.cast_zero, mul_zero]
theorem og_nonneg (hs : 0 ≤ s) (hH : 0 ≤ H) (n r : ℕ) : 0 ≤ og n s H r := by
  unfold og; positivity
theorem center_nonneg (hs : 0 ≤ s) (n : ℕ) : 0 ≤ center n s := by
  unfold center; positivity
theorem ig_rev (s) (a : Fin n) :
    ig n s a + ig n s a.rev = 2 * center n s := by
  have h : wi n a + wi n a.rev = 2 * n := by
    unfold wi
    rw [Fin.val_rev]
    omega
  rw [ig, ig, ← mul_add, ← Nat.cast_add, h, Nat.cast_mul, Nat.cast_ofNat, center]
  ring
theorem og_rev (s H) (r : Fin (2 * n - 1)) :
    og n s H r + og n s H r.rev = 2 * (center n s + H) := by
  have h : wo n r + wo n r.rev = 2 * n := by
    unfold wo
    rw [Fin.val_rev]
    omega
  rw [og, og, add_add_add_comm, ← mul_add, ← Nat.cast_add, h, Nat.cast_mul, Nat.cast_ofNat,
    center]
  ring
@[simp] theorem og_zero (n : ℕ) (H : ℝ) (r : ℕ) : og n 0 H r = H := by simp [og]
@[simp] theorem ig_zero (n a : ℕ) : ig n 0 a = 0 := by simp [ig]
theorem correction_le (hs : 0 ≤ s) (hs' : H ≤ s) {a b r : ℕ}
    (h : 2 * wo n r < wi n a + wi n b) :
    2 * og n s H r ≤ ig n s a + ig n s b := by
  have h' : (2 : ℝ) * wo n r + 1 ≤ wi n a + (wi n b : ℝ) := by exact_mod_cast h
  unfold og ig
  linarith only [hs', mul_le_mul_of_nonneg_left h' hs]
theorem leading_eq (s H) (a b : Fin n) :
    2 * og n s H (a.val + b.val) = (ig n s a + H) + (ig n s b + H) := by
  have h : wi n a + wi n b = 2 * wo n (a.val + b.val) := by unfold wi wo; omega
  rw [og, ig, ig, add_add_add_comm _ H, ← mul_add, ← Nat.cast_add, h, Nat.cast_mul, Nat.cast_ofNat]
  ring
variable (g : Angle)
@[simp] theorem widen_zero : widen g 0 = 0 := mul_zero _
theorem widen_mono : Monotone (widen g) :=
  fun _ _ h => mul_le_mul_of_nonneg_left h (by have := g.pos; positivity)
theorem le_widen (hx : 0 ≤ s) : s ≤ widen g s :=
  le_mul_of_one_le_left hx (by linarith [g.pos])
theorem widen_compensates (hx : 0 ≤ s) :
    s ≤ (1 - g.η) * widen g s := by
  rw [widen, ← mul_assoc]
  apply le_mul_of_one_le_left hx
  linarith only [mul_nonneg g.pos.le (show 0 ≤ 1 - 2 * g.η by linarith [g.small])]
theorem le_cap (hH : 0 ≤ H) (n a : ℕ) : widen g (ig n (2 * H) a) ≤ cap g n H a :=
  widen_mono g (le_add_of_nonneg_right hH)
theorem cap_nonneg (hH : 0 ≤ H) (n a : ℕ) : 0 ≤ cap g n H a := by
  rw [← widen_zero g]
  exact (widen_mono g (ig_nonneg (by positivity) n a)).trans (le_cap g hH n a)
theorem coeff_rev {F : Type} [NonUnitalNonAssocSemiring F] (x : Bool × Fin n → F)
    (r : Fin (2 * n - 1)) :
    Segre.coeff (fun v => x (v.1, v.2.rev)) r = Segre.coeff x r.rev := by
  unfold Segre.coeff
  refine Fintype.sum_equiv Fin.revPerm _ _ (fun a =>
    Fintype.sum_equiv Fin.revPerm _ _ (fun b => ?_))
  have e : a.val + b.val = r.val ↔ a.rev.val + b.rev.val = r.rev.val := by
    rw [Fin.val_rev, Fin.val_rev, Fin.val_rev]
    omega
  simp only [e]
  rfl
def seg (n : ℕ) (H h : ℝ) :=
  H * g.ω * h * (2 * n * (1 - 10 * g.η) - √(2 * (n : ℝ)))
def val (n : ℕ) (H h : ℝ) :=
  seg g n H h + center n H * g.ω * (2 * n * h)
def spent (n : ℕ) (H h : ℝ) :=
  ∑ v : Bool × Fin n, cap g n H v.2 * g.ω * h
def gain (n : ℕ) (H h : ℝ) :=
  2 * val g n H h - spent g n H h
private theorem sum_ig (n : ℕ) (s : ℝ) :
    ∑ a : Fin n, ig n s a = n * center n s := by
  apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 from two_ne_zero)
  calc
    _ = (∑ a : Fin n, ig n s a) + ∑ a : Fin n, ig n s a.rev := by
      rw [two_mul, Fintype.sum_equiv Fin.revPerm (fun a : Fin n => ig n s a.rev)
        (fun a => ig n s a) (fun _ => rfl)]
    _ = _ := by
      simp only [← Finset.sum_add_distrib, ig_rev, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
theorem spent_eq (n : ℕ) (H h : ℝ) :
    spent g n H h = 2 * n * H * (4 * n + 1) * (1 + 2 * g.η) * g.ω * h := by
  rw [spent, Fintype.sum_prod_type]
  dsimp only
  rw [Finset.sum_const, ← Finset.sum_mul, ← Finset.sum_mul]
  simp only [cap, widen, ← Finset.mul_sum, Finset.sum_add_distrib, sum_ig, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Fintype.card_bool, Nat.cast_ofNat]
  unfold center
  ring
def loss (u : ℝ) := (22 * g.η + 4 * (g.η * u)) * u + 2 * √u
theorem gain_eq (n : ℕ) (H h : ℝ) :
    gain g n H h =
      g.ω * h * (2 * n * H - H * loss g (2 * n)) := by
  rw [gain, val, seg, center, spent_eq, loss]
  ring
theorem gain_le_seg (n : ℕ) {H h : ℝ} (hH : 0 ≤ H) (hh : 0 ≤ h) :
    gain g n H h ≤ seg g n H h := by
  have e : 2 * (n : ℝ) - loss g (2 * n) ≤
      2 * n * (1 - 10 * g.η) - √(2 * (n : ℝ)) := by
    have hp := g.pos
    unfold loss
    linarith only [show 0 ≤ (12 * g.η + 4 * (g.η * (2 * n))) * (2 * n) + √(2 * (n : ℝ))
      by positivity]
  rw [gain_eq, mul_comm _ H, ← mul_sub, ← mul_assoc, mul_comm _ H, ← mul_assoc, seg]
  exact mul_le_mul_of_nonneg_left e (by have := g.omega_pos; positivity)
open NumberField WindowPrice
variable {K : Type} [Field K] [NumberField K] {D : ℕ}
def Setup.totalGain (P : Setup K D) (H : ℝ) :=
  ∑ i, gain P.angle (P.N i) H (log (Nat.card (P.L.k i)))
structure Run (P : Setup K D) (A : Type) [Fintype A] [DecidableEq A] where
  H : ℝ
  nonneg : 0 ≤ H
  l : A → Leaf K P.q
  B : Matrix A A (𝓞 K)
  unit : IsUnit B
  h : A → ℝ
  depth_le : ∀ a, h a ≤ H
  s : A → Multiset (Slot K)
  top : ℝ
  top_le : top ≤ H
namespace Run
variable {P : Setup K D} {A : Type} [Fintype A] [DecidableEq A] (r : Run P A)
def old := P.packet r.l
def large := P.packet (fun a => P.expand (r.l a))
def base := r.old.markers r.s r.top + r.old.taps r.B r.h
def core := r.large.markers r.s r.top + r.large.taps r.B r.h
def reserve := r.large.taps r.B (fun _ => r.H) (D ^ 2)
end Run
structure Pricing (c : Cost K) : Prop where
  launch {D : ℕ} (P : Setup K D) (t : ℝ) (ht : 0 ≤ t) :
    seg P.angle P.S.d t (log (Nat.card (Res P.aux))) ≤
      c ((P.packet (fun _ : Unit => P.S.leaf)).taps 1 (fun _ => t))
  step {D : ℕ} {P : Setup K D} {A : Type} [Fintype A] [DecidableEq A] (r : Run P A) :
    c r.base + Fintype.card A * P.totalGain r.H ≤ c (r.core + r.reserve)
  reserve {q : ℕ} {A : Type} [Fintype A] (P : Packet K q A) (base : Test K P.env)
      (B : Matrix A A (𝓞 K)) (h : A → ℝ) (H : ℝ) (hh : ∀ a, h a ≤ H)
      (m : ℕ) (hm : m ≠ 0) :
    c (base + P.taps B h + P.taps B (fun _ => H) m) ≤ c (base + P.taps B h) +
      P.angle.ω * q * ∑ a, ((H - h a) * (Module.finrank ℚ K * Real.log m))
end OAI.NumberTheory.Beal.Width
end
end
end

-- OAI.NumberTheory.Beal.Width.Cross
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Width
open ProbeCalculus Cone
private theorem weight_lb (g : Angle) {x y r : ℝ}
    (hx : x ∈ g.left) (hy : y ∈ g.right) (hr : r ∈ g.mid) :
    (1 - g.η) / 2 ≤ (y-r)/(y-x) ∧ (1 - g.η) / 2 ≤ (r-x)/(y-x) := by
  have hxy : 0 < y - x := sub_pos.mpr <| hx.2.trans_lt (g.left_lt_right.trans_le hy.1)
  have e := g.radii (r₁ := (y-r)/(y-x)) (r₂ := (r-x)/(y-x))
    hx hy hr zero_le_one (by field_simp; ring) (by field_simp; ring)
  rw [mul_one] at e
  exact ⟨e.1.1, e.2.1⟩
theorem exists_site (g : Angle) {s t h : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hh : 2 * h ≤ s + t) :
    ∃ a : Plane,
      (∀ r ∈ g.left, temp r a ≤ widen g s) ∧
      (∀ r ∈ g.right, temp r a ≤ widen g t) ∧
      ∀ r ∈ g.mid, h ≤ temp r a := by
  let X := g.right.lo - g.left.lo
  let Y := g.right.hi - g.left.hi
  have hx : 0 < X := sub_pos.mpr (g.left.lt.trans g.left_lt_right)
  have hy : 0 < Y := sub_pos.mpr (g.left_lt_right.trans g.right.lt)
  let u : Plane := WithLp.toLp 2 ![-1/X, g.right.lo/X]
  let v : Plane := WithLp.toLp 2 ![1/Y, -g.left.hi/Y]
  let a := widen g s • u + widen g t • v
  have hws := hs.trans (le_widen g hs)
  have hwt := ht.trans (le_widen g ht)
  have e (r) : temp r a =
      widen g s * ((g.right.lo - r) / X) + widen g t * ((r - g.left.hi) / Y) := by
    simp [a, temp, u, v]
    ring
  refine ⟨a, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · rw [e]
    have hp := mul_nonpos_of_nonneg_of_nonpos hwt
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr.2) hy.le)
    exact (add_le_of_nonpos_right hp).trans (mul_le_of_le_one_right hws
      ((div_le_one hx).mpr (sub_le_sub_left hr.1 _)))
  · rw [e]
    have hp := mul_nonpos_of_nonneg_of_nonpos hws
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr.1) hx.le)
    exact (add_le_of_nonpos_left hp).trans (mul_le_of_le_one_right hwt
      ((div_le_one hy).mpr (sub_le_sub_right hr.2 _)))
  · rw [e]
    have hs' := mul_le_mul_of_nonneg_left
      (weight_lb g g.left.lo_mem g.right.lo_mem hr).1 hws
    have ht' := mul_le_mul_of_nonneg_left
      (weight_lb g g.left.hi_mem g.right.hi_mem hr).2 hwt
    refine le_trans ?_ (add_le_add hs' ht')
    linarith only [hh, widen_compensates g hs, widen_compensates g ht]
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {X Y : Type}
structure Side (W : World L) (g : Angle) (b : Bool) (s : ℝ)
    (x : W.Val (fun _ => X)) : Prop where
  nonneg : 0 ≤ s
  typed : W.Typed (g.side b) x
  high : W.At (up (widen g s)) x
namespace Side
variable {W : World L} {g : Angle} {b : Bool} {s t h : ℝ}
  {x : W.Val (fun _ => X)} {y : W.Val (fun _ => Y)}
theorem lower (hx : Side W g b s x) (ht : 0 ≤ t) (hle : t ≤ s) : Side W g b t x :=
  ⟨ht, hx.typed, hx.high.cool (by simpa using widen_mono g hle)⟩
theorem floor (hx : Side W g b s x) : W.At 0 x := by
  simpa using (hx.lower le_rfl hx.nonneg).high
theorem all (hx : Side W g b s x) : W.Typed g.all x := hx.typed.mono (g.side_le b)
theorem combine (hx : Side W g false s x) (hy : Side W g true t y)
    (hh : 2 * h ≤ s + t) {G : ι → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    (f : ∀ i, X → Y → G i) :
    W.Has (Probe.mask (I := g.all) g.mid 0 (up h)) (fun i w => f i (x i w) (y i w)) := by
  obtain ⟨a, ha, hb, hc⟩ := exists_site g hx.nonneg hy.nonneg hh
  have typed := hx.all.map₂ hy.all f
  have hx' := hx.high.cool_on (b := a) hx.typed (by simpa using ha)
  have hy' := hy.high.cool_on (b := a) hy.typed (by simpa using hb)
  have site := World.has_tap.mpr ⟨typed, hx'.map₂ hy' f⟩
  rw [← Probe.focus_tap _ g.mid_le] at site
  exact (site.change_focus g.mid_le (hx.floor.map₂ hy.floor f)).mono
    (Probe.mask_mono g.mid_le (by simpa using hc))
open NumberField
theorem combine_exact (hx : Side W g false s x) (hy : Side W g true t y)
    (hh : 2 * h ≤ s + t) {K : Type} [Field K] (f : X → Y → 𝓞 K) :
    W.HasTapMod g.cut h 0 (fun i w => f (x i w) (y i w)) where
  typed := hx.all.map₂ hy.all (fun _ => f)
  floor := hx.floor.map₂ hy.floor (fun _ => f)
  send φ _ := hx.combine hy hh (fun i a b => φ i (f a b))
end Side
end OAI.NumberTheory.Beal.Width
end
end
end

-- OAI.NumberTheory.Beal.Width.Prefixes
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Width
open ProbeCalculus Cone NumberField
variable {K : Type} [Field K] [NumberField K] {D : ℕ}
variable {P : Setup K D} {A : Type} [Fintype A] [DecidableEq A] (r : Run P A)
namespace Setup
variable (P)
abbrev CO (i : P.L.ι) := Fin (2 * P.N i - 1)
def inp (s : ℝ) (i : P.L.ι) (j : Fin (P.N i)) :=
  widen P.angle (ig (P.N i) s j)
def bump (H : ℝ) (i : P.L.ι) (j : Fin (P.N i)) :=
  cap P.angle (P.N i) H j
end Setup
namespace Run
def ori (z : r.large.Assign) : r.old.Assign := fun a b => (z a b).1
def digits (a : A) (i : P.L.ι) (z : r.large.Assign)
    (j : Bool × Fin (P.N i)) : P.L.k i :=
  (z a j.1).2 i j.2
def pfx (a : A) (i : P.L.ι) (k : P.CO i) (z : r.large.Assign) :=
  P.L.clip i (k.val / P.q) (r.large.out a (P.slot k) z)
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
def mask {G : ι → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    (s : ℝ) (i : P.L.ι) (k : P.CO i) : Probe L P.angle.all G :=
  Probe.mask P.angle.mid 0 (up (og (P.N i) s r.H k))
variable (W : World L) (x : W.Val (fun _ => r.large.Assign))
def Given (h : ∀ i, Fin (P.N i) → ℝ) : Prop :=
  ∀ a i (j : Bool × Fin (P.N i)),
    W.At (up (h i j.2)) (fun z w => r.digits a i (x z w) j)
def Prefixes (s : ℝ) : Prop :=
  ∀ a i k, W.Has (r.mask s i k) (fun z w => r.pfx a i k (x z w))
structure Loaded (s : ℝ) : Prop where
  ax : W.Assigns (fun _ => r.large.env) x
  high : r.H ≤ s
  given : r.Given W x (P.inp s)
variable {r W x} {s : ℝ}
private theorem typed
    (hx : W.Assigns (fun _ => r.large.env) x)
    (a : A) (b : Bool) {Y : Type} (f : (r.large.leaf a).α → Y) :
    W.Typed (P.angle.side b) (fun z w => f (x z w a b)) :=
  hx.typed (.of_forall fun _ => (r.large.typed_proj a b).post f)
private theorem has_sum {Y : Type} [Finite Y] [AddCommGroup Y]
    {I : Sector} {T : Probe L I (fun _ => Y)}
    {J : Type} [Fintype J] {f : J → W.Val (fun _ => Y)}
    (hf : ∀ j, W.Has T (f j)) :
    W.Has T (fun i w => ∑ j, f j i w) := by
  simpa only [← Finset.sum_apply] using
    World.has_sum (d := Finset.univ) fun j _ => hf j
private theorem has_iff_of_sub {Y : Type} [Finite Y] [AddCommGroup Y]
    {I : Sector} {T : Probe L I (fun _ => Y)}
    {f g : W.Val (fun _ => Y)} (h : W.Has T (f - g)) :
    W.Has T f ↔ W.Has T g :=
  ⟨fun hf => by simpa using hf.sub h, fun hg => by simpa using h.add hg⟩
namespace Loaded
variable (h : r.Loaded W x s)
include h
theorem nonneg : 0 ≤ s := r.nonneg.trans h.high
theorem bottom (a : A) (b : Bool) {Y : Type} (f : (r.large.leaf a).α → Y) :
    Side W P.angle b 0 (fun z w => f (x z w a b)) where
  nonneg := le_rfl
  typed := typed h.ax a b f
  high := by rw [widen_zero, up_zero]; exact h.ax.zero.map (fun _ y => f (y a b))
theorem low (a : A) (b : Bool) {Y : Type} (f : P.L.Digits P.q → Y) :
    Side W P.angle b (2 * r.H) (fun z w => f (x z w a b).2) where
  nonneg := mul_nonneg two_pos.le r.nonneg
  typed := typed h.ax a b (fun y => f y.2)
  high := by
    have hw : W.At (up (widen P.angle (2 * r.H))) (fun z w => (x z w a b).2) := by
      refine World.at_pi.mpr fun i => World.at_pi.mpr fun j => (h.given a i (b, j)).cool ?_
      simp only [temp_up]
      exact fun _ => widen_mono _ ((by gcongr; exact h.high : 2 * r.H ≤ 2 * s).trans
        (ig_lb h.nonneg j))
    exact hw.map (fun _ => f)
private theorem part (a : A) (i : P.L.ι) (b : Bool) (d : P.Idx i) :
    Side W P.angle b (ig (P.N i) s (P.deg d)) (fun z w =>
      P.term i ((r.l a).sig (x z w a b).1) (x z w a b).2 d) := by
  cases d with
  | inr j =>
    rw [Setup.deg, ig_high (Nat.le_add_right ..)]
    exact h.bottom a b (fun y => P.term i ((r.l a).sig y.1) y.2 (.inr j))
  | inl j =>
    exact ⟨ig_nonneg h.nonneg ..,
      typed h.ax a b (fun y => P.term i ((r.l a).sig y.1) y.2 (.inl j)),
      (h.given a i (b, j)).map (fun _ p => P.L.δ ^ (j.val / P.q) * P.L.rep i p)⟩
theorem prefix_iff (a : A) (i : P.L.ι) (k : P.CO i) :
    W.Has (r.mask s i k) (fun z w => r.pfx a i k (x z w)) ↔
      W.Has (r.mask s i k) (fun z w => Segre.coeff (r.digits a i (x z w)) k) := by
  let ins := P.L.insertLast i (k.val / P.q)
  refine Iff.trans (b := W.Has (r.mask s i k)
    (fun z w => ins (Segre.coeff (r.digits a i (x z w)) k))) (has_iff_of_sub ?_)
    ⟨World.has_mask_of_injective P.angle.mid_le (fun _ => ins)
        (.of_forall fun _ => P.L.insertLast_inj ..), fun hy =>
      hy.mask_map P.angle.mid_le (fun _ => ins)⟩
  let X z w b := (r.l a).sig (x z w a b).1
  let Z z w b := (x z w a b).2
  let c (d e : P.Idx i) z w :=
    if 2 * wo (P.N i) k < wi (P.N i) (P.deg d) + wi (P.N i) (P.deg e) then
      P.L.clip i (k.val / P.q) (P.contrib i (X z w false) (X z w true)
        (Z z w false) (Z z w true) k d e)
    else 0
  suffices W.Has (r.mask s i k) (fun z w => ∑ d, ∑ e, c d e z w) by
    refine this.congr (.of_forall fun z => funext fun w => ?_)
    rw [Pi.sub_apply, Pi.sub_apply, eq_sub_iff_add_eq, add_comm]
    exact (P.carry i (X z w) (Z z w) k k.isLt).symm
  refine has_sum fun d => has_sum fun e => ?_
  unfold c
  split
  · rename_i hh
    exact (h.part a i false d).combine (h.part a i true e)
      (correction_le h.nonneg h.high hh)
      (fun _ u v => P.L.clip _ _ (twist P.stage (P.slot k) (P.slot (P.deg d))
        (P.slot (P.deg e)) * (u * v)))
  · exact World.has_zero
end Loaded
theorem of_bump (hx : W.Assigns (fun _ => r.large.env) x)
    (hb : r.Given W x (P.bump r.H)) :
    r.Loaded W x (2 * r.H) ∧ r.Prefixes W x (2 * r.H) := by
  have hl : r.Loaded W x (2 * r.H) := by
    refine ⟨hx, by linarith [r.nonneg], fun a i j => (hb a i j).cool fun _ => ?_⟩
    rw [temp_up, temp_up]
    exact le_cap _ r.nonneg ..
  refine ⟨hl, fun a i k => (hl.prefix_iff ..).mpr ?_⟩
  have side (b) (j : Fin (P.N i)) :
      Side W P.angle b (ig (P.N i) (2 * r.H) j + r.H)
        (fun z w => r.digits a i (x z w) (b, j)) :=
    ⟨add_nonneg (ig_nonneg hl.nonneg ..) r.nonneg,
      typed hx a b (fun y => y.2 i j), hb a i (b, j)⟩
  unfold Segre.coeff
  refine has_sum fun d => has_sum fun e => ?_
  split
  · rename_i he
    exact (side false d).combine (side true e)
      (by rw [← he, leading_eq]) (fun _ => (· * ·))
  · exact World.has_zero
end Run
end OAI.NumberTheory.Beal.Width
end
end
end

-- OAI.NumberTheory.Beal.Width.Core
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Width
open ProbeCalculus Cone NumberField OAI.NumberTheory.Transcendence.Arith WindowPrice
variable {K : Type} [Field K] [NumberField K] {D : ℕ}
variable {P : Setup K D} {A : Type} [Fintype A] [DecidableEq A] {r : Run P A}
variable {v : FinPlace K} {L : ScaledModel v 0} {W : World L.series}
namespace Run
variable {x : W.Val (fun _ => r.large.Assign)}
theorem prefixes_zero (hx : W.Sees (r.reserve.read L) x) : r.Prefixes W x 0 := by
  intro a i k
  have hp := (r.large.sees_taps.mp hx).2
  have ho : W.HasTapMod P.angle.cut r.H (D ^ 2)
      (fun z w => r.large.out a (P.slot k) (x z w)) :=
    (World.hasTapMod_mulVec_iff (x := fun z w a => r.large.out a (P.slot k) (x z w))
      r.unit).mp (fun a => hp a (P.slot k)) a
  rw [mask, og_zero]
  apply ho.send (fun _ => (P.L.clip i (k.val / P.q)).toAddMonoidHom)
  intro _ _
  rw [map_nsmul, nsmul_eq_mul, P.L.prefix_char, zero_mul]
  rw [Nat.div_lt_iff_lt_mul P.pos, mul_assoc]
  exact k.isLt.trans_le (Nat.sub_le ..)
include P in
private theorem D_ne : (D : 𝓞 K) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt P.L.gt)
namespace Loaded
variable {s : ℝ} (h : r.Loaded W x s)
include h
private theorem out_sub {t : ℝ} (ht : t ≤ r.H) (a : A) (j : Fin P.q) :
    W.HasTapMod P.angle.cut t 0 (fun z w =>
      r.large.out a j (x z w) - (D : 𝓞 K) ^ 2 * r.old.out a j (r.ori (x z w))) := by
  have first := (h.bottom a false (fun y => (r.l a).sig y.1)).combine_exact
    (h.low a true P.L.signal) (h := t) (by linarith) (fun u v => (D : 𝓞 K) * P.stage.gate u v j)
  have second := (h.low a false P.L.signal).combine_exact
    (h.bottom a true (r.large.leaf a).sig) (h := t) (by linarith)
    (fun u v => P.stage.gate u v j)
  refine (first.add second).congr (.of_forall fun z => funext fun w => ?_)
  rw [eq_sub_iff_add_eq, add_comm, Pi.add_apply, Pi.add_apply, ← add_assoc]
  exact (P.gate_mix ((r.l a).sig _) ((r.l a).sig _) _ _ j).symm
private theorem row_iff {t : ℝ} (ht : t ≤ r.H) (u : A → 𝓞 K) (j : Fin P.q) :
    W.HasTapMod P.angle.cut t 0 (fun z w => r.large.row u j (x z w)) ↔
      W.HasTapMod P.angle.cut t 0 (fun z w => r.old.row u j (r.ori (x z w))) := by
  let d := (D : 𝓞 K) ^ 2
  let p := fun z w => r.large.row u j (x z w)
  let q := fun z w => d * r.old.row u j (r.ori (x z w))
  have hs : W.HasTapMod P.angle.cut t 0 (p - q) := by
    refine (World.hasTapMod_pointwise_sum (s := Finset.univ) fun a _ =>
      (h.out_sub ht a j).mul_left (u a)).congr (.of_forall fun z => funext fun w => ?_)
    simp only [Pi.sub_apply, p, q, d, Packet.row, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  refine Iff.trans (b := W.HasTapMod P.angle.cut t 0 q) ?_
    ⟨fun hq => hq.of_mul (pow_ne_zero _ (D_ne (P := P))), fun hy => hy.mul_left d⟩
  change W.HasTapMod _ _ _ p ↔ _
  exact ⟨fun hp => by simpa using hp.sub hs, fun hq => by simpa using hs.add hq⟩
variable [L.WindowLaws]
private theorem realizesProfile_iff (a : A) (b : Bool) (j : Fin P.q) (σ : K ≃ₐ[ℚ] K)
    (I : Band) :
    L.RealizesProfile W (.full (P.angle.side b)) (I.up 0 r.top)
        (fun z w => σ • r.large.sig a b j (x z w)) ↔
      L.RealizesProfile W (.full (P.angle.side b)) (I.up 0 r.top)
        (fun z w => σ • r.old.sig a b j (r.ori (x z w))) := by
  let new := fun z w => σ • r.large.sig a b j (x z w)
  let old := fun z w => σ • r.old.sig a b j (r.ori (x z w))
  let y := (D : 𝓞 K) • old
  let c := Cut.full (P.angle.side b)
  let f := I.up 0 r.top
  have e : new - y = (fun z w => σ • P.L.signal (x z w a b).2 j) := by
    funext z w
    let o := r.old.sig a b j (r.ori (x z w))
    change σ • ((D : 𝓞 K) * o + _) - (D : 𝓞 K) * σ • o = _
    rw [← nsmul_eq_mul, ← nsmul_eq_mul, smul_add, smul_comm σ D, add_sub_cancel_left]
  have hs : L.RealizesProfile W c f (new - y) := by
    rw [e]
    have hl := h.low a b (fun g => σ • P.L.signal g j)
    refine ScaledModel.RealizesProfile.up_of_exact (World.hasTapMod_of_at hl.typed hl.floor hl.high
      (fun _ _ => ?_)) I
    rw [temp_up]
    exact (r.top_le.trans (by linarith [r.nonneg])).trans
      (le_widen _ (show 0 ≤ 2 * r.H by linarith [r.nonneg]))
  change L.RealizesProfile _ c f new ↔ L.RealizesProfile _ c f old
  refine Iff.trans (b := L.RealizesProfile W c f y)
    ⟨fun hn => by simpa using hn.sub hs, fun hy => by simpa using hs.add hy⟩ ?_
  have nn (u) : 0 ≤ f u := by
    by_cases hu : u ∈ I
    · rw [show f u = _ from I.up_of_mem 0 r.top hu]
      exact le_max_left ..
    · exact (I.up_of_notMem 0 r.top hu).ge
  have hr : Profile.Radial 0 f := (I.window_up ..).toRadial
  unfold y
  rw [ScaledModel.RealizesProfile.smul_iff hr (D_ne (P := P))]
  simp [nn]
theorem core_iff :
    W.Sees (r.core.read L) x ↔ W.Sees (r.base.read L) (fun z w => r.ori (x z w)) := by
  have hx : W.Assigns (fun _ => r.old.env) (fun z w => r.ori (x z w)) :=
    h.ax.map (.of_forall fun _ _ _ _ e a b hr => congrArg Prod.fst (e a b hr))
  rw [base, core, Test.read_add, Test.read_add, World.sees_sup, World.sees_sup]
  refine and_congr ?_ ?_
  · rw [Packet.sees_markers, Packet.sees_markers, and_iff_right h.ax, and_iff_right hx]
    exact forall_congr' fun a => forall_congr' fun _ => forall_congr' fun _ =>
      forall_congr' fun b => forall_congr' fun j => h.realizesProfile_iff a b j _ _
  · rw [Packet.sees_taps, Packet.sees_taps, and_iff_right h.ax, and_iff_right hx]
    exact forall_congr' fun a => forall_congr' fun j => h.row_iff (r.depth_le a) _ j
end Loaded
end Run
end OAI.NumberTheory.Beal.Width
end
end
end

-- OAI.NumberTheory.Beal.Segre.Read
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Segre
open Cone ProbeCalculus Filter
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable (g : Angle) (n : ℕ) {R : ι → Type}
variable [∀ i, CommRing (R i)] [∀ i, Finite (R i)]
abbrev envs (g : Angle) (n : ℕ) (R : ι → Type) :=
  fun i => env g n (R i)
abbrev Sides (L : Series u) (g : Angle) (R : ι → Type)
    [∀ i, CommRing (R i)] [∀ i, Finite (R i)] :=
  ∀ b, Probe L (g.side b) R
def inputs (A : Sides L g R) : Read L (envs g n R) :=
  Finset.univ.sup fun i : Bool × Fin n => (A i.1).read fun _ x => x i
variable {g n}
abbrev Vector (W : World L) (n : ℕ) (R : ι → Type) :=
  W.Val fun i => Bool × Fin n → R i
abbrev get (W : World L) (x : Vector W n R) (i : Bool × Fin n) : W.Val R :=
  fun z w => x z w i
abbrev prodCoeff (W : World L) (x : Vector W n R) (k : ℕ) : W.Val R :=
  fun z w => coeff (x z w) k
omit [∀ i, CommRing (R i)] [∀ i, Finite (R i)] in
lemma typed_input (i : Bool × Fin n) :
    ∀ᶠ z in u, (env g n (R z)).Typed (g.side i.1) (fun x => x i) :=
  Eventually.of_forall fun _ _ _ h => h i le_rfl
omit [∀ i, Finite (R i)] in
lemma typed_output (k : ℕ) :
    ∀ᶠ z in u, (env g n (R z)).Typed g.all (fun x => coeff x k) :=
  Eventually.of_forall fun _ => typed _
variable {x y : Vector W n R} {P Q : Probe L g.all R}
lemma sees_outputs :
    W.Sees (outputs g n P) x ↔ W.Assigns (envs g n R) x ∧
      ∀ k : Fin (2*n-1), W.Has P (prodCoeff W x k) := by
  rw [outputs, World.sees_finset_sup]
  apply and_congr_right
  intro hx
  simp only [World.sees_read (typed_output _), hx, true_and, Finset.mem_univ, forall_true_left]
lemma sees_inputs {A : Sides L g R} :
    W.Sees (inputs g n A) x ↔ W.Assigns (envs g n R) x ∧
      ∀ i, W.Has (A i.1) (get W x i) := by
  rw [inputs, World.sees_finset_sup]
  apply and_congr_right
  intro hx
  simp only [World.sees_read (typed_input _), hx, true_and, Finset.mem_univ, forall_true_left]
lemma assigns_iff :
    W.Assigns (envs g n R) x ↔
      ∀ i, W.Has (Probe.tap 0 : Probe L (g.side i.1) R) (get W x i) := by
  simp only [World.assigns_pi, World.assigns_atom, World.has_tap]
lemma outputs_sup :
    outputs g n (P ⊔ Q) = outputs g n P ⊔ outputs g n Q := by
  refine Read.ext fun W x hx => ?_
  simp only [World.sees_sup, sees_outputs, hx, true_and, World.has_sup, forall_and]
lemma outputs_le (h : P ≤ Q) : outputs g n P ≤ outputs g n Q := by
  rw [← sup_eq_right, ← outputs_sup, sup_eq_right.mpr h]
lemma outputs_cost_le (P Q : Probe L g.all R) :
    (outputs g n P).cost ≤ (outputs g n Q).cost + (2*n-1) • P.defect Q := by
  have h : (outputs g n P).UB (outputs g n Q)
      (∑ _ : Fin (2*n-1), P.defect Q) :=
    Read.ub_finset_sup (fun k _ => Probe.read_ub (typed_output k) _ _)
  simpa using h.cost
lemma inputs_tap_zero (g : Angle) (n : ℕ) :
    inputs g n (fun _ => Probe.tap 0 : Sides L g R) = ⊥ := by
  refine Read.ext fun W x _ => ?_
  rw [World.sees_bot, sees_inputs, ← assigns_iff, and_self]
lemma inputs_cost (A : Sides L g R) :
    (inputs g n A).cost = ∑ i : Bool × Fin n, (A i.1).defect (Probe.tap 0) := by
  let F (i : Bool × Fin n) : Read L (fun z => Env.atom (g.side i.1) (R z)) :=
    (A i.1).read (fun _ => id)
  have he : inputs g n A = Read.pi F := by
    unfold inputs Read.pi
    refine Finset.sup_congr rfl fun i _ => ?_
    symm
    exact Read.comap_read (B := envs g n R) (f := fun _ x => x i)
      (.of_forall fun _ _ _ _ h => h i) (.of_forall fun _ => Env.typed_atom)
      (g := fun _ => id) (A i.1)
  rw [he, Read.pi_cost]
  exact Finset.sum_congr rfl fun i _ => Probe.cost_read_id (A i.1)
lemma has_coeff_diff
    (h : ∀ i j, W.Has P
      (get W x (false,i) * get W x (true,j) - get W y (false,i) * get W y (true,j))) (k : ℕ) :
    W.Has P (prodCoeff W x k - prodCoeff W y k) := by
  let p (x : Vector W n R) (i j) := get W x (false,i) * get W x (true,j)
  let q (x : Vector W n R) (i j : Fin n) := if i.val+j.val=k then p x i j else 0
  have he (x : Vector W n R) : prodCoeff W x k = ∑ i, ∑ j, q x i j := by
    funext z w
    simp only [prodCoeff, coeff, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      unfold q; split <;> rfl
  rw [he, he, ← Finset.sum_sub_distrib]
  refine World.has_sum fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine World.has_sum fun j _ => ?_
  unfold q
  split
  · exact h i j
  · rw [sub_zero]
    exact World.has_zero
lemma has_coeff
    (h : ∀ i j, W.Has P (get W x (false,i) * get W x (true,j))) (k : ℕ) :
    W.Has P (prodCoeff W x k) := by
  have hz : prodCoeff W (0 : Vector W n R) k = 0 := by
    funext z w
    simp [prodCoeff, coeff]
  rw [← sub_zero (prodCoeff W x k), ← hz]
  apply has_coeff_diff
  intro i j
  change W.Has P (_ - 0 * 0)
  rw [mul_zero, sub_zero]
  exact h i j
lemma outputs_le_inputs (A : Sides L g R)
    (h : ∀ (W : World L) (x y : W.Val R),
      W.Has (A false) x → W.Has (A true) y → W.Has P (x*y)) :
    outputs g n P ≤ inputs g n A :=
  Read.le_iff.mpr fun W _ hx =>
    let ha := sees_inputs.mp hx
    sees_outputs.mpr ⟨ha.1, fun k => has_coeff
      (fun i j => h W _ _ (ha.2 (false,i)) (ha.2 (true,j))) k⟩
lemma inputs_ub (A : Sides L g R) :
    (inputs g n A).UB ⊥ (inputs g n A).cost := by
  rw [inputs_cost, ← inputs_tap_zero g n]
  exact Read.ub_finset_sup fun i _ => Probe.read_ub (typed_input i) _ _
end OAI.NumberTheory.Beal.Segre
end
end
end

-- OAI.NumberTheory.Beal.Width.Pure
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Width
open ProbeCalculus Cone Filter
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
theorem up_mid {a b c : ℝ} (h : a + b = 2 * c) :
    up c = (1 - (1:ℝ)/2) • up a + ((1:ℝ)/2) • up b := by
  rw [← up_mul, ← up_mul, ← up_add]
  congr 1
  linarith
namespace Pure
variable (L) (g : Angle) (n : ℕ) (F : Type) [Field F] [Finite F]
abbrev Reading := Read L (fun _ => Segre.env g n F)
def digits (h : Fin n → ℝ) : Reading L g n F :=
  Finset.univ.sup fun i : Bool × Fin n =>
    Read.tap (up (h i.2)) fun _ x => x i
def pair (h : Fin n → ℝ) (k : Fin (2*n-1) → ℝ) : Reading L g n F :=
  digits L g n F h ⊔
  Finset.univ.sup fun r =>
    (Probe.mask (I := g.all) g.mid 0 (up (k r))).read fun _ x => Segre.coeff x r
variable {L g n F} {x : W.Val (fun _ => Bool × Fin n → F)}
  {h : Fin n → ℝ} {k : Fin (2*n-1) → ℝ}
theorem sees_digits (hx : W.Assigns (fun _ => Segre.env g n F) x) :
    W.Sees (digits L g n F h) x ↔ ∀ i : Bool × Fin n,
      W.At (up (h i.2)) (fun j w => x j w i) := by
  simp only [digits, World.sees_finset_sup, World.sees_tap, Finset.mem_univ, forall_true_left,
    hx, true_and]
theorem sees_pair (hx : W.Assigns (fun _ => Segre.env g n F) x) :
    W.Sees (pair L g n F h k) x ↔
      (∀ i : Bool × Fin n, W.At (up (h i.2)) (fun j w => x j w i)) ∧
      ∀ r, W.Has (Probe.mask (I := g.all) g.mid 0 (up (k r))) (fun j w => Segre.coeff (x j w) r) := by
  simp only [pair, World.sees_sup, sees_digits hx, World.sees_finset_sup, Finset.mem_univ,
    forall_true_left, World.sees_read (Segre.typed_output _), hx, true_and]
theorem interp_digits {p q : Fin n → ℝ} (e : ∀ i, p i + q i = 2 * h i) :
    Read.Interp (1/2) (digits L g n F p) (digits L g n F q) (digits L g n F h) :=
  Read.interp_finset_sup fun i _ => Read.interp_tap _ (up_mid (e i.2))
variable (L g n F)
theorem cost_digits (hh : ∀ i, 0 ≤ h i) :
    (digits L g n F h).cost =
      Asymptotic.const u (∑ i : Bool × Fin n, h i.2 * g.ω * Real.log (Nat.card F)) := by
  let A (i : Bool × Fin n) (_ : ι) := Env.atom (g.side i.1) F
  let d (i) : Read L (A i) := Read.tap (up (h i.2)) (fun _ => id)
  have he : digits L g n F h = Read.pi d := by
    refine Read.ext fun W x hx => ?_
    have hx' := World.assigns_pi.mp hx
    simp only [sees_digits hx, World.sees_pi, d, World.sees_tap, A, hx', true_and, id_eq]
  rw [he, Read.pi_cost, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold d A
  rw [Read.cost_tap_id_atom_up (hh i.2), Angle.mass_side, mul_comm g.ω]
private theorem raise_le (c H : ℝ) (hc : 0 ≤ c) :
    (Segre.taps L g n F H).raise c ≤ pair L g n F (fun _ => c) (fun _ => c + H) := by
  refine Read.le_iff.mpr fun W x hx => ?_
  obtain ⟨hi, ho⟩ := (sees_pair hx.assigns).mp hx
  have hs : (W.shift (-up c)).Assigns (fun _ => Segre.env g n F) x := by
    rw [World.assigns_shift_iff hx.assigns, neg_neg, World.at_pi]
    exact hi
  rw [World.sees_raise hc, Segre.taps, Segre.sees_outputs]
  refine ⟨hs, fun r => ?_⟩
  have hr := (World.has_shift (a := -up c)).mpr (ho r)
  rw [Probe.shift_mask _ _ _ g.mid_le, up_add, add_comm (up c), add_neg_cancel_right] at hr
  exact hr.change_focus g.mid_le (hs.zero.map fun _ y => Segre.coeff y r)
private theorem cost_rev_le (h : Fin n → ℝ) (k : Fin (2*n-1) → ℝ) :
    (pair L g n F (fun i => h i.rev) (fun r => k r.rev)).cost ≤
      (pair L g n F h k).cost := by
  let f : (Bool × Fin n → F) → (Bool × Fin n → F) := fun x i => x (i.1, i.2.rev)
  have inv : Function.Involutive f := fun x => funext fun i => by simp [f]
  let A (_ : ι) := Segre.env g n F
  have he (j) : (A j).Local (A j) f := fun _ _ _ h i => h (i.1, i.2.rev)
  have hi (j) : (A j).IsIso (A j) inv.toPerm := fun _ x y =>
    ⟨fun h => he j h, fun h => by simpa only [inv x, inv y] using (he j (x := f x) (x' := f y) h)⟩
  refine le_trans (Read.cost_mono ?_)
    (Read.cost_comap (Eventually.of_forall hi) (pair L g n F h k)).le
  refine Read.le_iff.mpr fun W x hx => (sees_pair hx.assigns).mpr ?_
  have hx' := ((World.sees_comap (Eventually.of_forall he)).mp hx).2
  obtain ⟨hi, ho⟩ := (sees_pair hx'.assigns).mp hx'
  exact ⟨fun i => by simpa [f] using hi (i.1, i.2.rev),
    fun r => by simpa only [f, coeff_rev, Fin.rev_rev] using ho r.rev⟩
def plus (H : ℝ) : Reading L g n F :=
  pair L g n F (fun i => ig n H i) (fun r => og n H H r)
theorem val_le (sat : Segre.Saturated L) {H : ℝ} (hH : 0 ≤ H) :
    Asymptotic.const u (val g n H (Real.log (Nat.card F))) ≤ (plus L g n F H).cost := by
  let p (i : Fin n) := ig n H i
  let t (r : Fin (2*n-1)) := og n H H r
  let hi := plus L g n F H
  let rev := pair L g n F (fun i => p i.rev) (fun r => t r.rev)
  let c := center n H
  let mid := pair L g n F (fun _ => c) (fun _ => c + H)
  have hc : 0 ≤ c := center_nonneg hH n
  have interp : Read.Interp (1/2) hi rev mid :=
    (interp_digits (ig_rev H)).sup <| Read.interp_finset_sup fun r _ =>
      Read.interp_read_mask (Segre.typed_output _) g.mid_le (up_mid (og_rev H H r))
  have hcost : mid.cost ≤ hi.cost := by
    calc
      _ ≤ _ := interp.cost ⟨by norm_num, by norm_num⟩
      _ ≤ (1 - (1:ℝ)/2) • hi.cost + ((1:ℝ)/2) • hi.cost := add_le_add le_rfl <|
        smul_le_smul_of_nonneg_left (cost_rev_le L g n F p t) (by norm_num)
      _ = hi.cost := by rw [← add_smul, sub_add_cancel, one_smul]
  refine le_trans ?_ ((Read.cost_mono (raise_le L g n F c H hc)).trans hcost)
  rw [Read.cost_raise _ hc, val, map_add]
  refine add_le_add (sat g n F H hH) (le_of_eq ?_)
  rw [Read.cost_tap_id_pi]
  simp only [Read.cost_tap_id_atom_up hc, Angle.mass_side, ← map_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul, Nat.cast_ofNat, c]
  congr 1
  ring
end Pure
end OAI.NumberTheory.Beal.Width
end
end
end

-- OAI.NumberTheory.Beal.Width.Step
section
noncomputable section
namespace OAI.NumberTheory.Beal.Width
open ProbeCalculus Cone NumberField OAI.NumberTheory.Transcendence.Arith WindowPrice Filter
namespace Run
variable {K : Type} [Field K] [NumberField K] {D : ℕ}
variable {P : Setup K D} {A : Type} [Fintype A] [DecidableEq A] (r : Run P A)
variable {v : FinPlace K} (L : ScaledModel v 0) {W : World L.series}
variable {x : W.Val (fun _ => r.large.Assign)}
abbrev Request := Read L.series (fun _ => r.large.env)
def path (s : ℝ) : r.Request L :=
  r.core.read L ⊔
    ((Finset.univ.sup fun a => Finset.univ.sup fun i =>
      Finset.univ.sup fun j : Bool × Fin (P.N i) =>
        Read.tap (up (P.inp s i j.2)) fun _ x => r.digits a i x j) ⊔
    (Finset.univ.sup fun a => Finset.univ.sup fun i =>
      Finset.univ.sup fun k => (r.mask s i k).read (fun _ => r.pfx a i k)))
theorem pfx_typed (a i k) : ∀ᶠ _ : L.ι in L.U, r.large.env.Typed P.angle.all (r.pfx a i k) :=
  .of_forall fun _ => r.large.typed _
theorem interp_path :
    Read.Interp (1/2) (r.path L 0) (r.path L (2 * r.H)) (r.path L r.H) := by
  refine Read.Interp.sup (Read.interp_refl _ (r.core.read L)) (Read.Interp.sup ?_ ?_)
  · exact Read.interp_finset_sup fun _ _ => Read.interp_finset_sup fun _ _ =>
      Read.interp_finset_sup fun _ _ => Read.interp_tap _
        (up_mid (by unfold Setup.inp widen ig; ring))
  · exact Read.interp_finset_sup fun _ _ => Read.interp_finset_sup fun _ _ =>
      Read.interp_finset_sup fun _ _ => Read.interp_read_mask (r.pfx_typed L ..)
        P.angle.mid_le (up_mid (by unfold og; ring))
theorem sees_path {s : ℝ} (hx : W.Assigns (fun _ => r.large.env) x) :
    W.Sees (r.path L s) x ↔ W.Sees (r.core.read L) x ∧
      r.Given W x (P.inp s) ∧ r.Prefixes W x s := by
  simp only [path, World.sees_sup, World.sees_finset_sup, Finset.mem_univ, forall_true_left,
    World.sees_tap, World.sees_read (r.pfx_typed L ..), hx, true_and]
  rfl
def separate : r.large.Assign ≃
    r.old.Assign × (A → ∀ i, Bool × Fin (P.N i) → P.L.k i) where
  toFun x := (r.ori x, fun a i => r.digits a i x)
  invFun x a b := (x.1 a b, fun i j => x.2 a i (b, j))
  left_inv _ := rfl
  right_inv _ := rfl
abbrev sepEnv := r.old.env.prod (Env.pi fun _ : A =>
  Env.pi fun i => Segre.env P.angle (P.N i) (P.L.k i))
theorem iso : r.large.env.IsIso r.sepEnv r.separate := by
  intro I x y
  refine ⟨fun h => ⟨fun a b hr => congrArg Prod.fst (h a b hr),
    fun a i j hr => congrArg (fun z => z.2 i j.2) (h a j.1 hr)⟩, ?_⟩
  exact fun h a b hr => Prod.ext (h.1 a b hr)
    (funext fun i => funext fun j => h.2 a i (b, j) hr)
theorem assigns_digits (hx : W.Assigns (fun _ => r.large.env) x) (a i) :
    W.Assigns (fun _ => Segre.env P.angle (P.N i) (P.L.k i))
      (fun z w => r.digits a i (x z w)) :=
  hx.map (.of_forall fun _ _ _ _ h => (r.iso.local h).2 a i)
def independent (T : ∀ i, Pure.Reading L.series P.angle (P.N i) (P.L.k i)) :
    r.Request L :=
  ((r.base.read L).prod (Read.pi fun _ : A => Read.pi T)).comap (fun _ => r.separate)
theorem cost_independent (T) :
    (r.independent L T).cost =
      (r.base.read L).cost + ∑ _a : A, ∑ i, (T i).cost := by
  rw [independent, Read.cost_comap (.of_forall fun _ => r.iso),
    Read.prod_cost, Read.pi_cost]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ => Read.pi_cost T)
theorem sees_independent (hx : W.Assigns (fun _ => r.large.env) x) (T) :
    W.Sees (r.independent L T) x ↔
      W.Sees (r.base.read L) (fun z w => r.ori (x z w)) ∧
      ∀ a i, W.Sees (T i) (fun z w => r.digits a i (x z w)) := by
  rw [independent, World.sees_comap (.of_forall fun _ => r.iso.local),
    and_iff_right hx, World.sees_prod, World.sees_pi]
  simp only [World.sees_pi]
  rfl
theorem left : r.path L 0 ≤ (r.core + r.reserve).read L := by
  rw [Test.read_add]
  refine Read.le_iff.mpr fun W x hx => ?_
  have h := World.sees_sup.mp hx
  refine (r.sees_path L hx.assigns).mpr ⟨h.1, fun a i j => ?_, prefixes_zero h.2⟩
  rw [Setup.inp, ig_zero, widen_zero, up_zero]
  exact hx.assigns.zero.map (fun _ x => r.digits a i x j)
variable [L.WindowLaws]
theorem middle :
    r.independent L (fun _ => Pure.plus L.series _ _ _ r.H) ≤ r.path L r.H := by
  refine Read.le_iff.mpr fun W x hx => ?_
  have hxa := hx.assigns
  obtain ⟨hc, hd, hp⟩ := (r.sees_path L hxa).mp hx
  have h : r.Loaded W x r.H := ⟨hxa, le_rfl, hd⟩
  refine (r.sees_independent L hxa _).mpr ⟨h.core_iff.mp hc,
    fun a i => (Pure.sees_pair (r.assigns_digits L hxa a i)).mpr
      ⟨fun j => ?_, fun k => (h.prefix_iff a i k).mp (hp a i k)⟩⟩
  exact (hd a i j).cool fun _ => by
    rw [temp_up, temp_up]
    exact le_widen _ (ig_nonneg r.nonneg ..)
theorem right :
    r.path L (2 * r.H) ≤
      r.independent L (fun i => Pure.digits L.series _ _ _ (P.bump r.H i)) := by
  refine Read.le_iff.mpr fun W x hx => ?_
  have hxa := hx.assigns
  obtain ⟨hb, ht⟩ := (r.sees_independent L hxa _).mp hx
  obtain ⟨h, hp⟩ := of_bump hxa
    (fun a i => (Pure.sees_digits (r.assigns_digits L hxa a i)).mp (ht a i))
  exact (r.sees_path L hxa).mpr ⟨h.core_iff.mpr hb, h.given, hp⟩
omit [L.WindowLaws] in
private theorem twice {x y z : Asymptotic L.U}
    (h : y ≤ (1 - (1:ℝ)/2) • x + ((1:ℝ)/2) • z) :
    y + y - z ≤ x := by
  rw [sub_le_iff_le_add]
  refine (add_le_add h h).trans_eq ?_
  rw [add_add_add_comm, ← add_smul, ← add_smul]
  norm_num
theorem step (sat : Segre.Saturated L.series) :
    (r.base.read L).cost + Asymptotic.const L.U (Fintype.card A * P.totalGain r.H) ≤
      ((r.core + r.reserve).read L).cost := by
  have h := twice L (((r.interp_path L).mono (r.left L) (r.right L) (r.middle L)).cost
    ⟨by norm_num, by norm_num⟩)
  rw [cost_independent, cost_independent, add_add_add_comm, add_sub_add_comm, add_sub_cancel_right] at h
  refine le_trans (add_le_add le_rfl ?_) h
  rw [show Fintype.card A * P.totalGain r.H = ∑ _a : A, ∑ i,
    gain P.angle (P.N i) r.H (Real.log (Nat.card (P.L.k i))) by simp [Setup.totalGain]]
  simp only [map_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun i _ => ?_
  rw [gain, two_mul, map_sub, map_add]
  have hp := Pure.val_le L.series P.angle (P.N i) (P.L.k i) sat r.nonneg
  exact sub_le_sub (add_le_add hp hp) (Pure.cost_digits _ _ _ _
    (h := P.bump r.H i) (fun j => cap_nonneg _ r.nonneg _ j)).le
end Run
end OAI.NumberTheory.Beal.Width
end
end

-- OAI.NumberTheory.Beal.Width.Reduction
section
noncomputable section
namespace OAI.NumberTheory.Beal.Width
open Real Filter NumberField Module
variable {g : Rate}
private def ρ (g : Rate) := g.r (-2000000)
private theorem loss_bound {a : Angle} (ha : a.η = g.r (-1000000000)) {H : ℝ}
    (hH : 0 ≤ H) (hh : H ≤ g.r 500000) {u : ℝ} (lo : g.r 10000000 ≤ u)
    (hi : u ≤ g.r 200000000) :
    H * loss a u ≤ u * ρ g := by
  have u0 := (g.r_pos _).trans_le lo
  have e : a.η ≤ g.r (-5000000) := by
    rw [ha]
    exact g.r_strictMono.monotone (by decide)
  have eu : a.η * u ≤ g.r (-5000000) :=
    (mul_le_mul_of_nonneg_left hi a.pos.le).trans (by
      rw [ha, ← g.r_add]
      exact g.r_strictMono.monotone (by decide))
  have s : √u ≤ g.r (-5000000) * u := by
    rw [g.r_neg, le_inv_mul_iff₀ (g.r_pos _)]
    have h : g.r 5000000 ≤ √u := by
      rw [le_sqrt (g.r_pos _).le u0.le, g.r_pow]
      exact lo
    exact (mul_le_mul_of_nonneg_right h (sqrt_nonneg _)).trans_eq (mul_self_sqrt u0.le)
  have b : loss a u ≤ 28 * g.r (-5000000) * u := by
    calc
      _ ≤ (22 * g.r (-5000000) + 4 * g.r (-5000000)) * u + 2 * (g.r (-5000000) * u) := by
        unfold loss
        gcongr
      _ = _ := by ring
  have c : 28 ≤ g.r 1 := le_trans (by norm_num) g.big.le
  refine (mul_le_mul_of_nonneg_left b hH).trans ?_
  rw [← mul_assoc, mul_comm u]
  apply mul_le_mul_of_nonneg_right _ u0.le
  calc
    _ ≤ g.r 500000 * (g.r 1 * g.r (-5000000)) := by
      exact mul_le_mul hh (mul_le_mul_of_nonneg_right c (g.r_pos _).le)
        (mul_nonneg (by norm_num) (g.r_pos _).le) (g.r_pos _).le
    _ ≤ ρ g := by
      rw [← g.r_add, ← g.r_add]
      exact g.r_strictMono.monotone (by decide)
private theorem gain_bound {a : Angle} (ha : a.η = g.r (-1000000000)) {H : ℝ}
    (hH : 0 ≤ H) (hh : H ≤ g.r 500000) {n : ℕ} (lo : g.r 10000000 ≤ 2 * n)
    (hi : 2 * n ≤ g.r 200000000) (F : Type) [Finite F] [Nonempty F] :
    a.ω * log (Nat.card F) * (2 * n * (H - ρ g)) ≤ gain a n H (log (Nat.card F)) := by
  have h := mul_nonneg a.omega_pos.le
    (log_nonneg (show (1 : ℝ) ≤ Nat.card F by exact_mod_cast Nat.card_pos))
  rw [gain_eq, mul_sub (2 * _)]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (loss_bound ha hH hh lo hi) _) h
variable {K : Type} [Field K] [NumberField K] {D : ℕ} {c : Cost K}
private theorem start_eq (P : Setup K D) :
    2 * (finrank ℚ K) * (P.leaf 0).width = log (Nat.card (Res P.aux)) := by
  have he : 0 < (finrank ℚ K) := Module.finrank_pos
  rw [P.leaf_zero, P.S.width P.pos, start, mul_div_cancel₀ _ (by positivity),
    Nat.card_eq_fintype_card]
section
variable (P : Setup K D) {ε : ℝ} (hs : P.Static g ε)
include hs
private theorem q_lo : g.r 10000000 ≤ P.q :=
  (g.cast_n 10000000).symm.le.trans (Nat.cast_le.mpr hs.q_lo)
private theorem q_hi : (P.q : ℝ) ≤ g.r 100000000 :=
  (Nat.cast_le.mpr hs.q_hi).trans_eq (g.cast_n 100000000)
private theorem N_lo (i) : g.r 10000000 ≤ 2 * P.N i := by
  refine (q_lo P hs).trans ?_
  exact_mod_cast (show P.q ≤ 2 * P.N i from
    (Nat.le_mul_of_pos_left _ (P.L.pos i)).trans (Nat.le_mul_of_pos_left _ two_pos))
private theorem N_hi (i) : 2 * P.N i ≤ g.r 200000000 := by
  rw [Setup.N, Low.len, Nat.cast_mul]
  have h2 : 2 ≤ g.r 1 := le_trans (by norm_num) g.big.le
  have hm : (P.L.m i : ℝ) ≤ g.r 1 := (Nat.cast_le.mpr (hs.m_le i)).trans_eq (g.cast_n 1)
  have hq := q_hi P hs
  calc
    _ ≤ g.r 1 * (g.r 1 * g.r 100000000) := by gcongr
    _ ≤ _ := by
      rw [← g.r_add, ← g.r_add]
      exact g.r_strictMono.monotone (by decide)
omit hs in
private theorem absorb (t w : ℝ) (hw : 2 * (finrank ℚ K) * w ≤ g.r 600000) :
    t * 2 * (finrank ℚ K) * w - g.r (-10000) ≤ 2 * (finrank ℚ K) * w * (t - ρ g) := by
  rw [mul_sub, show t * 2 * ((finrank ℚ K) : ℝ) * w = 2 * (finrank ℚ K) * w * t by ring]
  refine sub_le_sub_left ?_ _
  exact (mul_le_mul_of_nonneg_right hw (g.r_pos _).le).trans (by
    rw [← g.r_add]
    exact g.r_strictMono.monotone (by decide))
private theorem step_absorb : 2 * (finrank ℚ K) * log D ≤ g.r 2 := by
  have h2 : 2 ≤ g.r 1 := le_trans (by norm_num) g.big.le
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hs.step_log two_pos.le).trans <|
    (mul_le_mul_of_nonneg_right h2 (g.r_pos _).le).trans_eq (g.r_add 1 1).symm
private theorem launch_absorb (n) (hn : n ≤ g.n 510000) :
    2 * (finrank ℚ K) * (P.leaf n).width ≤ g.r 600000 := by
  have h2 : 2 ≤ g.r 1 := le_trans (by norm_num) g.big.le
  have hn' : (n : ℝ) ≤ g.r 510000 := (Nat.cast_le.mpr hn).trans_eq (g.cast_n _)
  rw [P.width, ← P.S.width P.pos, ← P.leaf_zero, mul_add, start_eq, mul_left_comm _ (n : ℝ)]
  calc
    _ ≤ g.r 1 + n * g.r 2 := add_le_add hs.launch_log
      (mul_le_mul_of_nonneg_left (step_absorb P hs) (Nat.cast_nonneg _))
    _ ≤ g.r 510002 + g.r 510000 * g.r 2 := add_le_add (g.r_strictMono.monotone (by decide))
        (mul_le_mul_of_nonneg_right hn' (g.r_pos _).le)
    _ ≤ _ := by
      rw [← g.r_add]
      change g.r 510002 + g.r 510002 ≤ _
      rw [← two_mul]
      refine (mul_le_mul_of_nonneg_right h2 (g.r_pos _).le).trans ?_
      rw [← g.r_add]
      exact g.r_strictMono.monotone (by decide)
variable (ha : P.angle.η = g.r (-1000000000))
include ha
private theorem total {H : ℝ} (hH : 0 ≤ H) (hh : H ≤ g.r 500000) :
    P.angle.ω * P.q * (2 * (finrank ℚ K) * log D * (H - ρ g)) ≤ P.totalGain H := by
  rw [mul_assoc (2 : ℝ) ((finrank ℚ K) : ℝ), ← P.L.log_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  refine le_trans ?_ (gain_bound ha hH hh (N_lo P hs i) (N_hi P hs i) (P.L.k i))
  rw [Setup.N, Low.len, Nat.cast_mul]
  exact le_of_eq (by ring)
end
section
variable (hp : Pricing c) (P : Setup K D)
include hp
private def solo (n : ℕ) (t : ℝ) :=
  (P.packet (fun _ : Unit => P.leaf n)).taps 1 (fun _ => t)
private theorem solo_gain (n) {t} (ht : 0 ≤ t) :
    c (solo P n t) + P.totalGain t ≤ c (solo P (n + 1) t) := by
  let r : Run P Unit :=
    ⟨t, ht, fun _ => P.leaf n, 1, isUnit_one, fun _ => t, fun _ => le_rfl,
      fun _ => 0, t, le_rfl⟩
  have hD : D ≠ 0 := (one_pos.trans P.L.gt).ne'
  have h₂ : c (r.core + r.reserve) ≤ c r.core := by
    simpa [r, Run.core, Run.reserve] using hp.reserve r.large
      (r.large.markers r.s r.top) r.B r.h r.H r.depth_le (D ^ 2) (pow_ne_zero _ hD)
  have h := (hp.step r).trans h₂
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at h
  have m {q : ℕ} (p : Packet K q Unit) : p.markers r.s r.top = 0 :=
    Finset.sum_eq_zero (fun _ _ => by simp [r])
  rw [Run.base, Run.core, m, zero_add, m, zero_add] at h
  exact h
variable {ε : ℝ} (hs : P.Static g ε) (ha : P.angle.η = g.r (-1000000000))
include hs ha
private theorem solo_bound (t) (ht : 0 ≤ t) (hh : t ≤ g.r 500000) (n) :
    P.angle.ω * P.q * (2 * (finrank ℚ K) * (P.leaf n).width * (t - ρ g)) ≤ c (solo P n t) := by
  induction n with
  | zero =>
    have hlog : 0 ≤ log (Nat.card (Res P.aux)) :=
      log_nonneg (by exact_mod_cast Nat.card_pos)
    refine le_trans ?_ ((gain_le_seg _ _ ht hlog).trans (hp.launch P t ht))
    have hd : (2 : ℝ) * P.S.d = P.q := by exact_mod_cast P.S.len.symm
    refine le_trans ?_ (gain_bound ha ht hh (by rw [hd]; exact q_lo P hs)
      (by rw [hd]; exact (q_hi P hs).trans (g.r_strictMono.monotone (by decide))) _)
    rw [hd, start_eq]
    exact le_of_eq (by ring)
  | succ n ih =>
    refine le_trans ?_ ((add_le_add ih (total P hs ha ht hh)).trans (solo_gain hp P n ht))
    rw [P.leaf_succ, P.width_expand, ← mul_add, ← add_mul, ← mul_add]
private theorem good : P.family.Good c g D ε := by
  have hω := mul_nonneg P.angle.omega_pos.le (Nat.cast_nonneg P.q)
  exact {
    q_lo := hs.q_lo
    q_hi := hs.q_hi
    eta_eq := ha
    dvd_pow := P.L.dvd_delta_pow
    width_zero := hs.width_zero
    width_eq := fun n => (P.width n).trans (by
      rw [Setup.family]; dsimp; rw [P.leaf_zero, P.S.width P.pos])
    shaped := hs.shaped
    tame := hs.tame
    launch := fun n hn t ht hh =>
      (mul_le_mul_of_nonneg_left (absorb t _ (launch_absorb P hs n hn)) hω).trans
        (solo_bound hp P hs ha t ht (hh.trans (g.r_strictMono.monotone (by decide))) n)
    step := by
      intro A _ _ n B hB s top htop h hh _ _ H
      let r : Run P A := ⟨H, (g.r_pos _).le, fun a => P.leaf (n a), B, hB, h, hh, s, top, htop⟩
      refine (add_le_add le_rfl ?_).trans (hp.step r)
      rw [mul_comm _ (Fintype.card A : ℝ), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      exact (mul_le_mul_of_nonneg_left (absorb H _ ((step_absorb P hs).trans
            (g.r_strictMono.monotone (by decide)))) hω).trans (total P hs ha r.nonneg le_rfl)
  }
end
theorem Pricing.eventual (hp : Pricing c) (D : ℕ) (hD : 1 < D) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ g in atTop, ∃ F : Family K, F.Good c g D ε := by
  filter_upwards [exists_setup (K := K) hD hε, Rate.small (by norm_num : (0:ℝ) < 1/10)]
    with g h hs
  obtain ⟨a, ha⟩ := Angle.exists_angle (g.r_pos (-1000000000))
    ((g.r_strictMono.monotone (by decide)).trans hs)
  obtain ⟨P, rfl, hP⟩ := h a
  exact ⟨_, good hp P hP ha⟩
end OAI.NumberTheory.Beal.Width
end
end

-- OAI.NumberTheory.Beal.Segre.Mesh
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Segre
open Cone Profile MeasureTheory Set
structure Mesh where
  J : Type
  [fin : Fintype J]
  [ne : Nonempty J]
  h : J → ℝ
  s : J → ℝ
  e : J → ℝ
  inj : Function.Injective h
  hpos : ∀ j, 0 < h j
  spos : ∀ j, 0 < s j
  enonneg : ∀ j, 0 ≤ e j
  ele : ∀ j, e j ≤ s j
instance instMeshFin (m : Mesh) : Fintype m.J := m.fin
instance instMeshNe (m : Mesh) : Nonempty m.J := m.ne
namespace Mesh
variable (M : Mesh)
def so (j : M.J) : ℝ := 2 * M.s j - M.e j
lemma sopos (j : M.J) : 0 < M.so j := by
  unfold so; linarith [M.spos j, M.ele j]
def G : ℝ → ℝ := roof M.h M.s
def F : ℝ → ℝ := roof M.h M.so
def G2 (r : ℝ) : ℝ := 2 * M.G r
def residual (w : ℝ → ℝ) (r : ℝ) : ℝ := max 0 (2 * M.F r - w r)
lemma radial_G : Radial 0 M.G := radial_roof M.h M.s M.spos
lemma radial_F : Radial 0 M.F := radial_roof M.h M.so M.sopos
lemma radial_G2 : Radial 0 M.G2 := by
  unfold G2
  simpa using M.radial_G.const_mul (show (0:ℝ) ≤ 2 by norm_num)
lemma continuousAt_G2 {r : ℝ} (hr : 0 < r) : ContinuousAt M.G2 r :=
  continuousAt_const.mul (continuousAt_roof _ _ hr)
lemma radial_residual {w : ℝ → ℝ} (hw : Radial 0 w) : Radial 0 (M.residual w) := by
  have h : Radial 0 (fun r => 2 * M.F r) := by
    simpa using M.radial_F.const_mul (show (0:ℝ) ≤ 2 by norm_num)
  exact h.of_le (measurable_const.max (h.measurable.sub hw.measurable))
    (fun _ _ => le_max_left ..)
    (fun _ hr => max_le (h.le hr) (sub_le_self _ (hw.le hr)))
lemma residual_mid (w : ℝ → ℝ) (r : ℝ) :
    M.F r ≤ (1 - 1/2)*w r + (1/2)*M.residual w r := by
  linarith [show 2*M.F r - w r ≤ M.residual w r from le_max_right ..]
def exposure (j : M.J) : ℝ := ∫ r, load M.h M.s j r ∂logHaar
lemma exposure_nonneg (j : M.J) : 0 ≤ M.exposure j :=
  integral_nonneg_of_ae (logHaar_ae_pos.mono fun _ hr => load_nonneg _ _ _ hr)
def gain : ℝ := ∑ j, M.e j * M.exposure j
def gap (j : M.J) (r : ℝ) : ℝ := r*M.G r - (r*M.h j - M.s j)
lemma gap_nonneg (j : M.J) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ M.gap j r := by
  unfold gap G
  rcases hr.eq_or_lt with rfl | hr
  · simpa using (M.spos j).le
  · rw [sub_nonneg, ← div_le_iff₀' hr, sub_div, mul_div_cancel_left₀ _ hr.ne']
    exact line_le_roof ..
def Fits (g : Angle) (D : Band) (t : ℝ) : Prop :=
  ∀ x ∈ g.left, ∀ y ∈ g.right, ∀ z r₁ r₂ r : ℝ,
    0 ≤ r₁ → 0 ≤ r₂ → 0 < r → r₁ + r₂ = r → r₁*x + r₂*y = r*z →
    ∀ j, M.gap j r₁ + M.gap j r₂ < M.e j →
      z ∈ Ioo g.wide.lo g.wide.hi ∧ r ∈ D ∧ 2 * M.e j ≤ r * t
variable {M} {g : Angle} {D : Band} {t : ℝ}
lemma Fits.energy (h : M.Fits g D t) (K : Sector)
    {w : ℝ → ℝ} (hw : Radial 0 w)
    (ok : ∀ z ∈ K, z ∈ Ioo g.wide.lo g.wide.hi → ∀ r ∈ D, t ≤ w r) :
    EnergyLe g.left g.right K M.G2 M.G2 (M.residual w) := by
  intro x hx y hy z hz r₁ r₂ r h₁ h₂ hr hadd hs
  unfold residual G2
  rw [mul_max_of_nonneg _ _ hr.le, mul_zero, max_le_iff]
  have hn : 0 ≤ r₁ * (2 * M.G r₁) + r₂ * (2 * M.G r₂) := add_nonneg (mul_nonneg h₁ (mul_nonneg zero_le_two (roof_nonneg ..)))
      (mul_nonneg h₂ (mul_nonneg zero_le_two (roof_nonneg ..)))
  refine ⟨hn, ?_⟩
  unfold F
  have hw0 : 0 ≤ r * w r := mul_nonneg hr.le (hw.le hr)
  rcases roof_choice M.h M.so r with he | ⟨j,he⟩
  · rw [he]
    linarith only [hw0,hn]
  have hh : 2 * M.e j ≤ 2 * (M.gap j r₁ + M.gap j r₂) + r * w r := by
    rcases lt_or_ge (M.gap j r₁ + M.gap j r₂) (M.e j) with ha | ha
    · obtain ⟨hz',hr',he'⟩ := h x hx y hy z _ _ _ h₁ h₂ hr hadd hs j ha
      exact he'.trans ((mul_le_mul_of_nonneg_left (ok z hz hz' r hr') hr.le).trans
        (le_add_of_nonneg_left (mul_nonneg zero_le_two
          (add_nonneg (M.gap_nonneg j h₁) (M.gap_nonneg j h₂)))))
    · exact (mul_le_mul_of_nonneg_left ha zero_le_two).trans (le_add_of_nonneg_right hw0)
  rw [he, mul_sub, mul_left_comm, mul_sub, mul_div_cancel₀ _ hr.ne', so]
  unfold gap at hh
  subst r
  linear_combination hh
lemma gain_ge (M : Mesh) (A : Band) (c : ℝ)
    (h : ∀ r ∈ A, ∃ j, M.G r = M.h j - M.s j / r ∧ c * r ≤ M.e j) :
    A.len * c ≤ M.gain := by
  classical
  let p (j : M.J) (r : ℝ) := M.e j * load M.h M.s j r
  have hp (j) : Integrable (p j) logHaar :=
    (Segre.exposure _ _ M.inj j (M.hpos j) (M.spos j)).1.const_mul _
  have hn (j) {r : ℝ} (hr : 0 < r) : 0 ≤ p j r :=
    mul_nonneg (M.enonneg j) (load_nonneg _ _ _ hr)
  calc
    _ = ∫ r, (A : Set ℝ).indicator (fun _ => c) r ∂logHaar := by
        rw [integral_indicator A.measurableSet, setIntegral_const, A.logHaar_real, smul_eq_mul]
    _ ≤ ∫ r, ∑ j, p j r ∂logHaar := by
        apply integral_mono_ae
        · exact (integrable_indicator_iff A.measurableSet).mpr
            (integrableOn_const A.logHaar_lt_top.ne)
        · exact integrable_finsetSum _ fun j _ => hp j
        · filter_upwards [logHaar_ae_pos] with r hr
          by_cases hr' : r ∈ (A : Set ℝ)
          · obtain ⟨j,hj,hc⟩ := h r hr'
            unfold G at hj
            refine le_trans ?_ (Finset.single_le_sum (fun i _ => hn i hr) (Finset.mem_univ j))
            unfold p
            rw [indicator_of_mem hr', load, ite_eq_left hj, ← div_eq_mul_inv]
            exact (le_div_iff₀ hr).mpr hc
          · rw [indicator_of_notMem hr']
            exact Finset.sum_nonneg fun i _ => hn i hr
    _ = _ := by
        rw [integral_finsetSum _ (fun j _ => hp j)]
        simp only [p, integral_const_mul, gain, exposure]
end Mesh
end OAI.NumberTheory.Beal.Segre
end
end
end

-- OAI.NumberTheory.Beal.Segre.Content
section
namespace OAI.NumberTheory.Beal.Segre
open Submodule
variable {R : Type*} [CommRing R]
noncomputable section
variable {m n : ℕ}
private def cont {ι : Type*} (x : ι → R) : Submodule ℤ R :=
  span ℤ (Set.range x)
private theorem elt {ι : Type*} (x : ι → R) (i : ι) : x i ∈ cont x :=
  subset_span (Set.mem_range_self i)
private theorem cont_le {ι : Type*} {x : ι → R} {C : Submodule ℤ R}
    (h : ∀ i, x i ∈ C) : cont x ≤ C :=
  span_le.mpr (Set.range_subset_iff.mpr h)
private theorem cont_zero (x : Fin 0 → R) : cont x = 0 :=
  le_antisymm (cont_le fun i => Fin.elim0 i) bot_le
private theorem cont_succ (x : Fin (m+1) → R) :
    cont x = cont (Fin.tail x) + ℤ ∙ (x 0) := by
  rw [Submodule.add_eq_sup]
  apply le_antisymm
  · refine cont_le <| Fin.cases ?_ ?_
    · exact mem_sup_right (mem_span_singleton_self _)
    · exact fun i => mem_sup_left (elt (Fin.tail x) i)
  · exact sup_le (cont_le fun i => elt x i.succ)
      ((span_singleton_le_iff_mem ..).mpr (elt x 0))
private def conv0 (x : Fin m → R) (y : Fin n → R) (k : ℕ) : R :=
  ∑ i : Fin m, ∑ j : Fin n,
    if (i : ℕ) + (j : ℕ) = k then x i * y j else 0
private theorem conv0_comm (x : Fin m → R) (y : Fin n → R) :
    conv0 x y = conv0 y x := by
  ext
  unfold conv0
  rw [Finset.sum_comm]
  simp [add_comm, mul_comm]
private theorem first_term (x : Fin (m+1) → R) (y : Fin (n+1) → R) :
    (ℤ ∙ (x 0)) * (ℤ ∙ (y 0)) ≤ cont (conv0 x y) := by
  have he : conv0 x y 0 = x 0*y 0 := by
    simp [conv0, Fin.sum_univ_succ]
  rw [span_mul_span, Set.singleton_mul_singleton, span_singleton_le_iff_mem, ← he]
  exact elt _ _
private theorem tail (x : Fin (m+1) → R) (y : Fin n → R) :
    cont (conv0 (Fin.tail x) y) ≤ cont (conv0 x y) + (ℤ ∙ (x 0)) * cont y := by
  refine cont_le fun k => ?_
  let c := ∑ j : Fin n, if (j:ℕ) = k+1 then x 0 * y j else 0
  have he : conv0 (Fin.tail x) y k = conv0 x y (k+1) - c := by
    unfold conv0
    rw [Fin.sum_univ_succ]
    simp [c, Fin.tail, add_right_comm _ 1]
  rw [he, Submodule.add_eq_sup]
  refine Submodule.sub_mem _ (mem_sup_left <| elt _ _) (mem_sup_right ?_)
  refine Submodule.sum_mem _ fun j _ => ?_
  split
  · exact mul_mem_mul (mem_span_singleton_self _) (elt _ _)
  · exact Submodule.zero_mem _
section
variable {S : Type*} [IdemCommSemiring S]
private theorem expand {a A A' : S} (h : A = A' + a) (k : ℕ) :
    A^(k+1) ≤ A'^(k+1) + a*A^k := by
  have h' : A' ≤ A := h ▸ le_self_add
  induction k with
  | zero => simp [h]
  | succ k ih =>
    rw [pow_succ, show A^(k+1)*A = A^(k+1)*A' + a*A^(k+1) by rw [mul_comm a, ← mul_add, h]]
    apply add_le _ le_add_self
    refine (mul_le_mul_left ih _).trans ?_
    rw [add_mul, ← pow_succ, mul_assoc, pow_succ A]
    exact add_le_add le_rfl (mul_le_mul_right (mul_le_mul_right h' _) _)
private theorem step {A A' B B' C a b : S}
    (hA : A = A' + a) (hB : B = B' + b) (hab : a*b ≤ C)
    (ihA : A'^(n+1+1)*B ≤ A'^(n+1)*(C+a*B))
    (ihB : A^(n+1)*B' ≤ A^n*(C+b*A)) :
    A^(n+1+1)*B ≤ A^(n+1)*C := by
  have ha : a ≤ A := hA ▸ le_add_self
  have h' : A' ≤ A := hA ▸ le_self_add
  have H : A^(n+1)*(a*B) ≤ A^(n+1)*C := by
    rw [hB, mul_add, mul_add]
    apply add_le _ (mul_le_mul_right hab _)
    rw [mul_left_comm]
    refine (mul_le_mul_right ihB a).trans ?_
    rw [mul_left_comm, pow_succ, mul_assoc]
    apply mul_le_mul_right
    rw [mul_add, ← mul_assoc _ b, mul_comm (a*b)]
    exact add_le (mul_le_mul_left ha _) (mul_le_mul_right hab _)
  refine (mul_le_mul_left (expand hA (n+1)) B).trans ?_
  rw [add_mul, mul_comm a, mul_assoc]
  apply add_le _ H
  refine ihA.trans ((mul_le_mul_left (pow_le_pow_left' h' (n+1)) _).trans ?_)
  rw [mul_add]
  exact add_le le_rfl H
end
private theorem extract (x : Fin m → R) (y : Fin n → R) :
    cont x ^ (n+1) * cont y ≤ cont x ^ n * cont (conv0 x y) := by
  induction m generalizing n with
  | zero =>
    rw [cont_zero x, pow_succ, mul_zero, zero_mul]
    exact bot_le
  | succ m ih =>
    induction n with
    | zero =>
      rw [cont_zero y, mul_zero]
      exact bot_le
    | succ n ih' =>
      apply step (cont_succ x) (cont_succ y) (first_term x y)
      · exact (ih _ _).trans (mul_le_mul_right (tail x y) _)
      · refine (ih' _).trans (mul_le_mul_right ?_ _)
        rw [conv0_comm, conv0_comm x y]
        exact tail y x
section
variable {S : Type*} [IdemCommSemiring S]
private theorem extract_all {A B C c D : S} {i j d : ℕ}
    (h : A^(n+1)*B ≤ A^n*C)
    (hA : A ≤ D) (hB : B ≤ D) (hC : c*C ≤ D)
    (h1 : 1 ≤ D) (hm : D*D ≤ D)
    (hd : d ≤ min (i-n) j) :
    c^d*(A^i*B^j) ≤ D := by
  induction d generalizing i j with
  | zero =>
    have hp (x : S) (hx : x ≤ D) (l : ℕ) : x^l ≤ D := by
      induction l with
      | zero => simpa only [pow_zero]
      | succ _ ih => rw [pow_succ]; exact (mul_le_mul' ih hx).trans hm
    rw [pow_zero, one_mul]
    exact (mul_le_mul' (hp _ hA i) (hp _ hB j)).trans hm
  | succ d ih =>
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (show n+1 ≤ i by omega)
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ j by omega)
    have hh := ih (i := n+u) (j := v) (by omega)
    rw [pow_add A] at hh
    rw [pow_succ c, pow_add A, pow_add B, pow_one, mul_mul_mul_comm _ (A^u)]
    refine (mul_le_mul_right (mul_le_mul_left h _) _).trans ?_
    refine le_of_eq_of_le ?_ ((mul_le_mul' hh hC).trans hm)
    ac_rfl
end
private theorem monomial (x : Fin n → R) (k : Fin n → ℕ) (t : Finset (Fin n)) :
    ∏ i ∈ t, (x i)^k i ∈ cont x ^ (∑ i ∈ t, k i) := by
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, pow_zero]
    exact Submodule.one_le.mp le_rfl
  | @insert i t h ih =>
    rw [Finset.prod_insert h, Finset.sum_insert h, pow_add]
    exact mul_mem_mul (pow_mem_pow _ (elt _ _) _) ih
theorem synthesize (D : Subring R) (x : Bool × Fin n → R)
    (hx : ∀ i, x i ∈ D) (r : R) (hc : ∀ i : Fin (2*n-1), r * coeff x i ∈ D)
    (k : Bool × Fin n → ℕ) {d : ℕ}
    (hd : d ≤ min ((∑ i, k (false,i))-n) (∑ i, k (true,i))) :
    r^d * ∏ i, (x i)^k i ∈ D := by
  let f (b : Bool) (i : Fin n) := x (b, i)
  let D' := AddSubgroup.toIntSubmodule D.toAddSubgroup
  have hA (b) : cont (f b) ≤ D' := cont_le fun i => hx (b, i)
  have hC : (ℤ ∙ r) * cont (coeff x) ≤ D' := by
    rw [cont, span_mul_span, span_le]
    rintro t ⟨s, hs, _, ⟨i,rfl⟩, rfl⟩
    have hs' : s = r := hs
    subst s
    change r * coeff x i ∈ D
    rcases lt_or_ge i (2*n-1) with hi | hi
    · exact hc ⟨i,hi⟩
    · rw [coeff_of_ge _ hi, mul_zero]
      exact D.zero_mem
  rw [Fintype.prod_prod_type, Fintype.prod_bool, mul_comm (∏ i, _)]
  apply extract_all (extract (f false) (f true)) (hA _) (hA _) hC
      (Submodule.one_le.mpr D.one_mem)
      (Submodule.mul_le.mpr fun _ ha _ hb => D.mul_mem ha hb) hd
  exact mul_mem_mul (pow_mem_pow _ (mem_span_singleton_self _) _)
    (mul_mem_mul (monomial _ _ _) (monomial _ _ _))
end
end OAI.NumberTheory.Beal.Segre
end
