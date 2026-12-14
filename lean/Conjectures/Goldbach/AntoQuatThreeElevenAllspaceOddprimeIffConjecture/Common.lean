import Mathlib

-- Apache-2.0. Adapted from the Goldbach community AgocQuatThreeFiveAllspaceOddprimeIffConjecture.

section

-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,3,5,15).

namespace Q311
structure Params where
  D : ℕ
  A : ℕ
  a : ℕ
  b : ℕ
  b4 : ℕ
  d : ℕ
  c : ℤ
  c' : ℤ
  b₂ : ℤ
  b₃ : ℤ
  bt : ℤ
  hD : 0 < D
  hA : 0 < A
  ha : 0 < a
  hb : 0 < b
  hb4 : 0 < b4
  hd : 0 < d
  hcop : Nat.Coprime D c.natAbs
  hcop' : Nat.Coprime D c'.natAbs
  hsmall : ∀ p : ℕ, p.Prime → p ≤ 10^12 → p ∣ D
  hbad : ∀ p : ℕ, p.Prime → p ∣ D → p ∣ a
  hsupp4 : ∀ p : ℕ, p.Prime → p ∣ b4 → p ∣ D
  hsupp : ∀ p : ℕ, p.Prime → p ∣ a * b * A → p ∣ D

def Params.F (P : Params) (u v z t : ℤ) : ℤ :=
  (P.a : ℤ) * u ^ 2 + u + (P.b : ℤ) * v ^ 2 + P.b₂ * v + (P.b4 : ℤ) * z ^ 2 +
    P.b₃ * z + (P.d : ℤ) * t ^ 2 + P.bt * t

def Params.left (P : Params) (u v z t : ℤ) : ℤ := P.c + P.D * P.F u v z t
def Params.right (P : Params) (u v z t : ℤ) : ℤ := P.c' + P.D * (P.F u v z t - P.A * t)

def Success (P : Params) : Prop :=
  ∃ u v z t : ℤ, 2 < P.left u v z t ∧ (P.left u v z t).natAbs.Prime ∧
    2 < P.right u v z t ∧ (P.right u v z t).natAbs.Prime
end Q311

end

section

-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,3,5,15).
-- Quadratic sums adapted from bowenzhu433-tech, goldbach-proofs 712a92994,
-- AgfQuatOneThreeMaximalAllspaceUniversalConjecture, Core and Tracks 1, 2 and 4.

open scoped BigOperators
namespace Q311MaxCore
structure QuadParams where
  D : ℕ
  hD : 0 < D
  B : ℕ
  hB : 0 < B
  B4 : ℕ
  hB4 : 0 < B4
  b₂ : ℤ
  b₃ : ℤ
  w : ℕ → ℤ → ℂ

def QuadParams.A (P : QuadParams) := P.D
def QuadParams.b₁ (_ : QuadParams) : ℤ := 1
def QuadParams.c (_ : QuadParams) : ℤ := 0

def QuadParams.trip (P : QuadParams) : QuadParams :=
  {P with D := P.B, hD := P.hB}

theorem QuadParams.tripA (P : QuadParams) : P.trip.A = P.B := rfl

def QuadParams.trip4 (P : QuadParams) : QuadParams :=
  {P with D := P.B4, hD := P.hB4}

theorem QuadParams.trip4A (P : QuadParams) : P.trip4.A = P.B4 := rfl

noncomputable def QuadParams.f (P : QuadParams) (b : ℤ) (x : ℝ) : ℝ :=
  (P.A : ℝ) * x ^ 2 + (b : ℝ) * x

def QuadParams.fInt (P : QuadParams) (b : ℤ) (x : ℤ) : ℤ :=
  (P.A : ℤ) * x ^ 2 + b * x

def QuadParams.FInt (P : QuadParams) (x₁ x₂ x₃ : ℤ) : ℤ :=
  P.c + P.fInt P.b₁ x₁ + P.trip.fInt P.b₂ x₂ + P.trip4.fInt P.b₃ x₃

def QuadParams.W (P : QuadParams) := P.A + P.B + P.B4
def QuadParams.V (P : QuadParams) := 6 * (P.A + P.B + P.B4)
def QuadParams.lo (P : QuadParams) (T : ℕ) := 3 * P.W * T ^ 2 / 4
def QuadParams.hi (P : QuadParams) (T : ℕ) := 5 * P.W * T ^ 2

def QuadParams.U (P : QuadParams) (T : ℕ) : ℕ :=
  P.V * T ^ 2

noncomputable def L (T : ℕ) : ℝ :=
  Real.log (2 * (T : ℝ))

noncomputable def Qcut (T : ℕ) : ℕ :=
  Nat.floor ((L T) ^ 20)

noncomputable def Δ (T : ℕ) : ℝ :=
  (L T) ^ 20 / ((T : ℝ) ^ 2)

noncomputable def e (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * t)

noncomputable def QuadParams.S (P : QuadParams) (b : ℤ) (T : ℕ) (α : ℝ) : ℂ :=
  ∑ t ∈ Finset.Ioc (T : ℤ) (2 * (T : ℤ)), e (α * (P.fInt b t : ℝ))

noncomputable def QuadParams.Psum (P : QuadParams) (T : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (0 : ℤ) ((P.U T : ℕ) : ℤ), P.w T n * e (-(n : ℝ) * α)

noncomputable def QuadParams.Gsum (P : QuadParams) (b : ℤ) (a q : ℕ) : ℂ :=
  ∑ r ∈ Finset.range q, e ((a : ℝ) * (P.fInt b (r : ℤ) : ℝ) / (q : ℝ))

noncomputable def QuadParams.Iint (P : QuadParams) (b : ℤ) (T : ℕ) (β : ℝ) : ℂ :=
  ∫ x in (T : ℝ)..(2 * (T : ℝ)), e (β * P.f b x)

noncomputable def QuadParams.Jint (P : QuadParams) (T : ℕ) (β : ℝ) : ℂ :=
  ∫ t in ((P.lo T : ℕ) : ℝ)..((P.hi T : ℕ) : ℝ), e (-β * t)

def QuadParams.Bounded (P : QuadParams) (T : ℕ) : Prop :=
  ∀ n ∈ Finset.Icc (0 : ℤ) ((P.U T : ℕ) : ℤ), ‖P.w T n‖ ≤ L T ^ 3

noncomputable def QuadParams.cq (P : QuadParams) (M : ℕ → ℕ → ℂ) (q : ℕ) : ℂ :=
  ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
    M q a * P.Gsum P.b₁ a q * P.trip.Gsum P.b₂ a q * P.trip4.Gsum P.b₃ a q / ((q:ℂ)^3)

noncomputable def QuadParams.integrand (P : QuadParams) (T : ℕ) (α : ℝ) : ℂ :=
  e ((P.c : ℝ) * α) * P.S P.b₁ T α * P.trip.S P.b₂ T α * P.trip4.S P.b₃ T α * P.Psum T α

noncomputable def QuadParams.Rcount (P : QuadParams) (T : ℕ) : ℂ :=
  ∫ α in (-2 * Δ T)..(1 - 2 * Δ T), P.integrand T α

noncomputable def QuadParams.archMain (P : QuadParams) (T : ℕ) : ℂ :=
  ∫ β in (-Δ T)..(Δ T),
    e ((P.c : ℝ) * β) * P.Iint P.b₁ T β * P.trip.Iint P.b₂ T β * P.trip4.Iint P.b₃ T β * P.Jint T β

noncomputable def majorArc (T a q : ℕ) : Set ℝ :=
  Set.Icc ((a : ℝ) / (q : ℝ) - Δ T) ((a : ℝ) / (q : ℝ) + Δ T)

noncomputable def majorSet (T : ℕ) : Set ℝ :=
  ⋃ q ∈ Finset.Icc 1 (Qcut T),
    ⋃ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), majorArc T a q

end Q311MaxCore

namespace Q311
open Q311MaxCore
def Params.plan (P : Params) (w : ℕ → ℤ → ℂ) : QuadParams :=
  ⟨P.a, P.ha, P.b, P.hb, P.b4, P.hb4, P.b₂, P.b₃, w⟩
def Params.W (P : Params) := P.a + P.b + P.b4
def Params.lo (P : Params) (T : ℕ) := 3 * P.W * T ^ 2 / 4
def Params.hi (P : Params) (T : ℕ) := 5 * P.W * T ^ 2
def Params.g (P : Params) (t : ℤ) : ℤ := P.d*t^2 + P.bt*t

noncomputable def H (T : ℕ) : ℕ := ⌊L T ^ 1000⌋₊
noncomputable def θ (n : ℤ) : ℝ := if n.natAbs.Prime then Real.log (n.natAbs:ℝ) else 0

end Q311

end

section

-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,3,5,15).

namespace Q311
open scoped Classical

noncomputable def M (P : Params) (q a : ℕ) : ℂ :=
  ∑ i ∈ Finset.range q, ∑ j ∈ Finset.range q,
    Q311MaxCore.e ((a:ℝ) / q * ((P.g j : ℝ) - (i:ℝ))) *
      (if IsUnit ((P.c' + (P.D:ℤ)*((i:ℤ) - P.A*(j:ℤ)) : ℤ) : ZMod (P.D * P.A * q))
       then ((P.D:ℂ)*P.A)/(P.D * P.A * q).totient else 0) *
      (if IsUnit ((P.c + (P.D:ℤ)*(i:ℤ) : ℤ) : ZMod (P.D*q))
       then (P.D:ℂ)/(P.D*q).totient else 0)

end Q311

end

section

-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,3,5,15).
-- Quadratic sums adapted from bowenzhu433-tech, goldbach-proofs 712a92994,
-- AgfQuatOneThreeMaximalAllspaceUniversalConjecture, Core and Tracks 1, 2 and 4.

namespace Q311
open Q311MaxCore Finset Filter
open scoped Classical
noncomputable section

def Params.Ns (P : Params) (T : ℕ) : Finset ℕ := Ioc (P.lo T) (P.hi T)
def Ts (T : ℕ) : Finset ℕ := Icc 1 (H T)
def Params.pn (P : Params) (n : ℕ) : ℤ := P.c + P.D * (n:ℤ)
def Params.pt (P : Params) (n t : ℕ) : ℤ := P.c' + (P.D:ℤ) * ((n:ℤ) - P.A * (t:ℤ))
def Params.freq (P : Params) (n t : ℕ) : ℤ := (n:ℤ) - P.g t
def Params.mass (P : Params) (n t : ℕ) : ℂ :=
  (θ (P.pn n) : ℂ) * (θ (P.pt n t) : ℂ)

def Params.ww (P : Params) (T : ℕ) (s : ℤ) : ℂ :=
  (∑ t ∈ Ts T, ∑ n ∈ P.Ns T, if P.freq n t = s then P.mass n t else 0) / (H T : ℂ)

def Params.poly (P : Params) := P.plan P.ww

namespace Joint
lemma h4_norm_e (t : ℝ) : ‖e t‖ = 1 := by
  unfold e
  have h : (2 : ℂ) * ↑Real.pi * Complex.I * ↑t = ↑(2 * Real.pi * t) * Complex.I := by
    push_cast; ring
  rw [h]; exact Complex.norm_exp_ofReal_mul_I _

lemma h4_e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma h4_e_zero : e 0 = 1 := by simp [e]

lemma h4_e_int (n : ℤ) : e (n : ℝ) = 1 := by
  unfold e
  have h : (2 : ℂ) * ↑Real.pi * Complex.I * ↑(n : ℝ) = ↑n * (2 * ↑Real.pi * Complex.I) := by
    push_cast; ring
  rw [h]; exact Complex.exp_int_mul_two_pi_mul_I n

lemma h4_e_add_int (x : ℝ) (n : ℤ) : e (x + (n : ℝ)) = e x := by
  rw [h4_e_add, h4_e_int, mul_one]

lemma h4_e_pow (x : ℝ) (k : ℕ) : (e x) ^ k = e ((k : ℝ) * x) := by
  unfold e; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma h4_norm_exp_I_sub_one (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  set z : ℂ := Complex.exp ((θ : ℂ) * Complex.I) - 1
  have hre : z.re = Real.cos θ - 1 := by simp [z, Complex.exp_ofReal_mul_I_re]
  have him : z.im = Real.sin θ := by simp [z, Complex.exp_ofReal_mul_I_im]
  have hsq : ‖z‖ ^ 2 = 4 * (Real.sin (θ / 2)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    have h1 := Real.sin_sq_add_cos_sq θ
    have h2 : Real.cos θ = 1 - 2 * (Real.sin (θ / 2)) ^ 2 := by
      have hc := Real.cos_two_mul (θ / 2)
      have hs := Real.sin_sq_add_cos_sq (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at hc; linarith
    nlinarith
  have hsin : (Real.sin (θ / 2)) ^ 2 ≤ (θ / 2) ^ 2 := by
    have h1 := Real.abs_sin_le_abs (x := θ / 2)
    have h2 : |Real.sin (θ / 2)| ^ 2 ≤ |θ / 2| ^ 2 := by
      nlinarith [abs_nonneg (Real.sin (θ / 2)), abs_nonneg (θ / 2)]
    simpa [sq_abs] using h2
  have hle : ‖z‖ ^ 2 ≤ |θ| ^ 2 := by rw [sq_abs]; nlinarith
  nlinarith [norm_nonneg z, abs_nonneg θ]

lemma h4_norm_e_sub_e (x y : ℝ) : ‖e x - e y‖ ≤ 2 * Real.pi * |x - y| := by
  have hfac : e x - e y = e y * (e (x - y) - 1) := by
    rw [mul_sub, mul_one, ← h4_e_add, add_sub_cancel]
  rw [hfac, norm_mul, h4_norm_e, one_mul]
  have heq : e (x - y) = Complex.exp (↑(2 * Real.pi * (x - y)) * Complex.I) := by
    unfold e; congr 1; push_cast; ring
  rw [heq]
  calc ‖Complex.exp (↑(2 * Real.pi * (x - y)) * Complex.I) - 1‖
      ≤ |2 * Real.pi * (x - y)| := h4_norm_exp_I_sub_one _
    _ = 2 * Real.pi * |x - y| := by rw [abs_mul, abs_of_pos (by positivity)]

lemma h4_tendsto_two_mul_nat :
    Tendsto (fun T : ℕ => 2 * (T : ℝ)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b; obtain ⟨N, hN⟩ := exists_nat_gt b
  exact ⟨N, fun n hn => by
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith⟩

lemma h4_tendsto_L : Tendsto L atTop atTop :=
  Real.tendsto_log_atTop.comp h4_tendsto_two_mul_nat

lemma h4_eventually_L_ge (M : ℝ) : ∀ᶠ T : ℕ in atTop, M ≤ L T :=
  (tendsto_atTop.mp h4_tendsto_L) M

lemma h4_eventually_L_rpow_le (k α ε : ℝ) (hα : 0 < α) (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, (L T) ^ k ≤ ε * (T : ℝ) ^ α := by
  set c : ℝ := ε / (2 : ℝ) ^ α
  have h1 := h4_tendsto_two_mul_nat.eventually
    ((isLittleO_log_rpow_rpow_atTop k hα).bound (by positivity : 0 < c))
  filter_upwards [h1, eventually_ge_atTop 2] with T hT hT2
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have h2T : (1 : ℝ) < 2 * (T : ℝ) := by
    have : (2 : ℝ) ≤ T := by exact_mod_cast hT2
    linarith
  have hLpos : 0 < L T := Real.log_pos h2T
  change ‖(L T) ^ k‖ ≤ c * ‖(2 * (T : ℝ)) ^ α‖ at hT
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hLpos k),
    abs_of_pos (Real.rpow_pos_of_pos (by linarith) α),
    Real.mul_rpow (by norm_num) hTpos.le] at hT
  have h2α : (2 : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) α).ne'
  calc (L T) ^ k ≤ c * ((2 : ℝ) ^ α * (T : ℝ) ^ α) := hT
    _ = ε * (T : ℝ) ^ α := by dsimp [c]; field_simp [h2α]

end Joint
open Joint

structure Ready (P : Params) (T : ℕ) : Prop where
  ht : 4 ≤ T
  hL : 10 ≤ L T
  hpow : L T ^ 2001 ≤ (T:ℝ)
  hp : P.d + P.bt.natAbs ≤ L T
  hA : 2 * P.A ≤ T
  hc : P.c.natAbs ≤ T
  hc' : P.c'.natAbs ≤ T
  hw : 5 * P.D * P.W ≤ T

lemma eventually_ready (P : Params) : ∀ᶠ T in atTop, Ready P T := by
  filter_upwards [eventually_ge_atTop 4, h4_eventually_L_ge 10,
    h4_eventually_L_rpow_le 2001 1 1 (by norm_num) (by norm_num),
    h4_eventually_L_ge (P.d + (P.bt.natAbs:ℝ)), eventually_ge_atTop (2 * P.A),
    eventually_ge_atTop P.c.natAbs, eventually_ge_atTop P.c'.natAbs,
    eventually_ge_atTop (5 * P.D * P.W)] with T ht hl hp hd ha hc hk hw
  rw [one_mul, Real.rpow_one, show (2001 : ℝ) = ((2001:ℕ):ℝ) by norm_num,
    Real.rpow_natCast] at hp
  exact ⟨ht, hl, hp, hd, ha, hc, hk, hw⟩

namespace Ready
variable {P : Params} {T : ℕ} (h : Ready P T)
include h
lemma logpos : 0 < L T := lt_of_lt_of_le (by norm_num) h.hL
lemma hpos : 0 < H T := Nat.floor_pos.mpr (one_le_pow₀ (by linarith [h.hL]))

lemma shift_le (t : ℕ) (ht : t ∈ Ts T) :
    t ≤ T ∧ |P.g t| ≤ (T:ℤ) := by
  obtain ⟨ht1,ht2⟩ := Finset.mem_Icc.mp ht
  have hl : 1 ≤ L T := by linarith [h.hL]
  have htL : (t:ℝ) ≤ (L T)^1000 :=
    (show (t:ℝ) ≤ ↑(H T) by exact_mod_cast ht2).trans
      (Nat.floor_le (by positivity))
  have hTL : (t:ℝ) ≤ T := htL.trans ((pow_le_pow_right₀ hl (by decide : 1000 ≤ 2001)).trans h.hpow)
  refine ⟨by exact_mod_cast hTL, ?_⟩
  have hbd : (P.d + P.bt.natAbs) * t^2 ≤ T := by
    have h : ((P.d:ℝ) + P.bt.natAbs) * (t:ℝ)^2 ≤ T := by
      calc
        _ ≤ L T * (L T^1000)^2 := by
          gcongr
          exact h.hp
        _ = L T^2001 := by rw [← pow_mul, ← pow_succ']
        _ ≤ _ := h.hpow
    exact_mod_cast h
  have hs : (t:ℤ) ≤ (t:ℤ)^2 := by
    have ht1' : 1 ≤ (t:ℤ) := by exact_mod_cast ht1
    rw [sq]; exact le_mul_of_one_le_left (by omega) ht1'
  unfold Params.g
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg P.d), abs_of_nonneg (sq_nonneg (t:ℤ)),
    abs_of_nonneg (Int.natCast_nonneg _), ← Int.natCast_natAbs]
  calc
    _ ≤ (P.d:ℤ) * (t:ℤ)^2 + P.bt.natAbs * (t:ℤ)^2 := by gcongr
    _ = ((P.d:ℤ) + P.bt.natAbs) * (t:ℤ)^2 := by ring
    _ ≤ _ := by exact_mod_cast hbd

omit h in
lemma window (n : ℕ) (hn : n ∈ P.Ns T) :
    2 * T ^ 2 < n ∧ n ≤ 5 * P.W * T ^ 2 := by
  obtain ⟨hna,hnb⟩ := Finset.mem_Ioc.mp hn
  have hw : 3 ≤ P.W := by unfold Params.W; have := P.ha; have := P.hb; have := P.hb4; omega
  have hh := Nat.mul_le_mul_right (T^2) (Nat.mul_le_mul_left 3 hw)
  refine ⟨?_,hnb⟩
  unfold Params.lo at hna
  omega

lemma freq_mem (n : ℕ) (hn : n ∈ P.Ns T) (t : ℕ) (ht : t ∈ Ts T) :
    P.freq n t ∈ Finset.Icc (0 : ℤ) (P.poly.U T : ℤ) := by
  obtain ⟨hg,hg'⟩ := abs_le.mp (h.shift_le t ht).2
  obtain ⟨hn1,hn2⟩ := window n hn
  have hw : 1 ≤ P.W := by unfold Params.W; have := P.ha; omega
  have hw' : T ≤ P.W * T^2 :=
    (show T ≤ T^2 by nlinarith).trans (Nat.le_mul_of_pos_left _ hw)
  have hi : n + T ≤ P.poly.U T := by
    change n + T ≤ 6 * P.W * T^2
    linarith
  have := Nat.le_mul_self T
  rw [Finset.mem_Icc, Params.freq]
  simp only [sq] at hn1
  omega

lemma size (n : ℕ) (hn : n ∈ P.Ns T) (t : ℕ) (ht : t ∈ Ts T) :
    (2 < P.pn n ∧ P.pn n ≤ (2 * (T:ℤ))^3) ∧
    (2 < P.pt n t ∧ P.pt n t ≤ (2 * (T:ℤ))^3) := by
  obtain ⟨hn1,hn2⟩ := window n hn
  have htT := (h.shift_le t ht).1
  have ha : P.A*t ≤ T^2 := by
    rw [sq]
    exact Nat.mul_le_mul (by have := h.hA; omega) htT
  have hup : P.D * n ≤ T ^ 3 := by
    calc
      _ ≤ P.D * (5 * P.W * T ^ 2) := Nat.mul_le_mul_left _ hn2
      _ = 5 * P.D * P.W * T ^ 2 := by ring
      _ ≤ T * T ^ 2 := Nat.mul_le_mul_right _ h.hw
      _ = _ := by ring
  have hpn : (n : ℤ) ≤ P.D * (n : ℤ) := by exact_mod_cast Nat.le_mul_of_pos_left n P.hD
  have hpt : (n : ℤ) - P.A * (t : ℤ) ≤ P.D * ((n : ℤ) - P.A * (t : ℤ)) := by
    apply le_mul_of_one_le_left (sub_nonneg.mpr (by exact_mod_cast (show P.A*t ≤ n by omega)))
    exact_mod_cast P.hD
  have hlt : T+2 < T^2 := by nlinarith [h.ht]
  have hhi : T ≤ T^3 := by nlinarith [Nat.mul_le_mul_left T (show 1 ≤ T^2 by omega)]
  have hlo : (P.D:ℤ) * ((n:ℤ) - P.A*(t:ℤ)) ≤ P.D*(n:ℤ) :=
    mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
  have hc := h.hc
  have hc' := h.hc'
  have hupper : (2 * (T:ℤ))^3 = 8 * ↑(T^3) := by push_cast; ring
  unfold Params.pn Params.pt
  rw [hupper]
  simp only [← Nat.cast_mul] at hpn hpt hlo ⊢
  omega

omit h in
lemma theta_bound {m : ℤ} (hm : 2 < m) (hx : m ≤ (2 * (T:ℤ)) ^ 3) :
    ‖(θ m:ℂ)‖ ≤ 3 * L T := by
  have hm1 : 1 ≤ (m.natAbs:ℝ) := by exact_mod_cast (show 1 ≤ m.natAbs by omega)
  have hm2 : (m.natAbs:ℝ) ≤ (2*(T:ℝ))^3 := by
    exact_mod_cast (show (m.natAbs:ℤ) ≤ (2 * (T:ℤ)) ^ 3 by omega)
  have hm3 := Real.log_le_log (by linarith : 0 < (m.natAbs:ℝ)) hm2
  rw [Real.log_pow] at hm3
  unfold θ
  rw [Complex.norm_real, Real.norm_eq_abs]
  split
  · rw [abs_of_nonneg (Real.log_nonneg hm1)]
    simpa [L] using hm3
  · rw [abs_zero]
    rw [show Real.log (2 * (T:ℝ)) = L T by rfl] at hm3
    rw [Nat.cast_ofNat] at hm3
    exact (Real.log_nonneg hm1).trans hm3

lemma mass_le (n : ℕ) (hn : n ∈ P.Ns T) (t : ℕ) (ht : t ∈ Ts T) :
    ‖P.mass n t‖ ≤ L T ^ 3 := by
  obtain ⟨hp,hq⟩ := h.size n hn t ht
  rw [Params.mass, norm_mul]
  exact (mul_le_mul (theta_bound hp.1 hp.2) (theta_bound hq.1 hq.2)
    (norm_nonneg _) (by have := h.logpos; positivity)).trans
    (by nlinarith only [mul_le_mul_of_nonneg_right (by linarith [h.hL] : 9 ≤ L T) (sq_nonneg (L T))])

end Ready
end
end Q311

end

section

-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,3,5,15).

namespace Q311
open Q311MaxCore Finset Filter
open scoped Classical
noncomputable section

theorem polyBounded (P : Params) : ∀ᶠ T : ℕ in atTop, P.poly.Bounded T := by
  filter_upwards [eventually_ready P] with T h k _
  have ht0 : (0 : ℝ) < H T := by exact_mod_cast h.hpos
  have ht1 : (Ts T).card = H T := by simp [Ts, Nat.card_Icc]
  have hs (t : ℕ) (ht : t ∈ Ts T) :
      ‖∑ n ∈ P.Ns T, if P.freq n t = k then P.mass n t else 0‖ ≤ L T ^ 3 := by
    by_cases hk : ∃ n ∈ P.Ns T, P.freq n t = k
    · obtain ⟨n,hn,he⟩ := hk
      rw [Finset.sum_eq_single_of_mem n hn, ite_eq_left he]
      · exact h.mass_le n hn t ht
      · intro m _ hmn
        rw [ite_eq_right]
        exact fun he' => hmn (by unfold Params.freq at he he'; omega)
    · rw [Finset.sum_eq_zero]
      · rw [norm_zero]; have := h.logpos; positivity
      · exact fun n hn => ite_eq_right (fun he => hk ⟨n,hn,he⟩)
  change ‖P.ww T k‖ ≤ _
  rw [Params.ww, norm_div, Complex.norm_natCast, div_le_iff₀ ht0]
  exact (norm_sum_le _ _).trans ((sum_le_sum hs).trans (by
    rw [sum_const, nsmul_eq_mul, ht1, mul_comm]))

theorem poly_expand (P : Params) (T : ℕ) (h : Ready P T) (α : ℝ) :
    P.poly.Psum T α * (H T : ℂ) =
      ∑ n ∈ P.Ns T, ∑ t ∈ Ts T, P.mass n t * e (-(P.freq n t : ℝ) * α) := by
  let S := Finset.Icc (0 : ℤ) (P.poly.U T : ℤ)
  have hh : (H T:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h.hpos.ne'
  change (∑ k ∈ S, P.ww T k * e (-(k:ℝ)*α)) * (H T:ℂ) = _
  have h₁ (k : ℤ) :
      P.ww T k * e (-(k:ℝ)*α) * (H T:ℂ) =
        ∑ n ∈ P.Ns T, ∑ t ∈ Ts T,
          (if P.freq n t = k then P.mass n t else 0) * e (-(k:ℝ)*α) := by
    rw [mul_right_comm, Params.ww, div_mul_cancel₀ _ hh, Finset.sum_comm]
    simp only [Finset.sum_mul]
  rw [Finset.sum_mul]
  simp_rw [h₁]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun n hn => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun t ht => ?_
  simp only [ite_mul, zero_mul, sum_ite_eq, ite_eq_left (show P.freq n t ∈ S from h.freq_mem n hn t ht)]

end
end Q311

end

section

-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,3,5,15).

namespace Q311
open Q311MaxCore Finset Filter Joint
open scoped Classical
noncomputable section

def PC (P : Params) (q a i j : ℕ) (T : ℕ) (β : ℝ) : ℂ :=
  Q311MaxCore.e ((a:ℝ)/q * ((P.g j:ℝ) - (i:ℝ))) *
    (∑ n ∈ (Ioc (P.lo T) (P.hi T)).filter (fun n : ℕ => (n:ZMod q) = i),
      ((θ (P.pn n):ℂ) * e (-β*(n:ℝ))) *
        (∑ t ∈ (Icc 1 (H T)).filter (fun t : ℕ => (t:ZMod q) = j), (θ (P.pt n t):ℂ)))

private lemma phase_sum_fiber (s : Finset ℕ) {q : ℕ} (hq : 0 < q) (f : ℕ → ℂ) :
    (∑ x ∈ s, f x) =
      ∑ i ∈ range q, ∑ x ∈ s.filter (fun n : ℕ => (n : ZMod q) = i), f x := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single_of_mem (x % q) (mem_range.mpr (Nat.mod_lt _ hq))]
  · rw [ite_eq_left ((ZMod.natCast_eq_natCast_iff' _ _ _).mpr (Nat.mod_mod _ _).symm)]
  · intro i hi hne
    apply ite_eq_right
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (mem_range.mp hi)]
    exact Ne.symm hne

private lemma phase_eq (P : Params) {q a n t i j : ℕ} (hq : 0 < q)
    (hn : (n : ZMod q) = i) (ht : (t : ZMod q) = j) :
    e ((a:ℝ)/q * ((P.g t:ℝ) - (n:ℝ))) =
    e ((a:ℝ)/q * ((P.g j:ℝ) - (i:ℝ))) := by
  have hmod : (((P.g t - n) - (P.g j - i) : ℤ) : ZMod q) = 0 := by
    simp only [Params.g, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow,
      Int.cast_natCast, hn, ht, sub_self]
  obtain ⟨r, hr⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hmod
  have heq : (P.g t:ℝ) - (n:ℝ) = ((P.g j:ℝ) - (i:ℝ)) + (q:ℝ) * (r:ℝ) := by
    have hr' := congrArg (fun z : ℤ => (z : ℝ)) hr
    push_cast at hr'
    linarith
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  rw [heq, mul_add, show (a:ℝ) / q * ((q:ℝ) * (r:ℝ)) = (((a:ℤ) * r : ℤ) : ℝ) by
    push_cast
    field_simp]
  exact h4_e_add_int _ _

private def phaseMain (P : Params) (q a : ℕ) (β : ℝ) (n t : ℕ) : ℂ :=
  P.mass n t * e ((a:ℝ)/q * ((P.g t:ℝ) - (n:ℝ)) + -β*(n:ℝ))

lemma partition_phase_main (P : Params) (T q a : ℕ) (β : ℝ) (hq : 0 < q) :
    (∑ n ∈ P.Ns T, ∑ t ∈ Ts T, phaseMain P q a β n t) =
      ∑ i ∈ range q, ∑ j ∈ range q, PC P q a i j T β := by
  rw [phase_sum_fiber (P.Ns T) hq]
  refine sum_congr rfl fun i _ => ?_
  calc
    _ = ∑ n ∈ (P.Ns T).filter (fun n : ℕ => (n : ZMod q) = i),
        ∑ j ∈ range q, ∑ t ∈ (Ts T).filter (fun t : ℕ => (t : ZMod q) = j),
          phaseMain P q a β n t :=
      sum_congr rfl (fun n _ => phase_sum_fiber (Ts T) hq (phaseMain P q a β n))
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      simp only [PC, mul_sum, Params.Ns, Ts]
      refine sum_congr rfl fun n hn => sum_congr rfl fun t ht => ?_
      rw [phaseMain, h4_e_add, phase_eq P hq (mem_filter.mp hn).2 (mem_filter.mp ht).2,
        Params.mass]
      ring

private lemma phase_budget (P : Params) (T : ℕ) (h : Ready P T) :
    L T ^ 3 * (2 * Real.pi * (Δ T * (T:ℝ))) ≤ 1 / L T ^ 200 := by
  have hT : (0:ℝ) < T := by exact_mod_cast (show 0 < T by have := h.ht; omega)
  have hl := h.logpos
  have hh : 2 * Real.pi * (L T)^223 ≤ (T:ℝ) := by
    calc
      _ ≤ L T * (L T)^223 :=
        mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four, h.hL]) (by positivity)
      _ = L T ^ 224 := by rw [← pow_succ']
      _ ≤ L T ^ 2001 := pow_le_pow_right₀ (by linarith [h.hL]) (by decide)
      _ ≤ _ := h.hpow
  unfold Δ
  field_simp
  linarith only [hh]

private lemma phase_point (P : Params) (T q a : ℕ) (β : ℝ)
    (h : Ready P T) (hβ : |β| ≤ Δ T)
    (n : ℕ) (hn : n ∈ P.Ns T) (t : ℕ) (ht : t ∈ Ts T) :
    ‖P.mass n t * e (-(P.freq n t:ℝ) * ((a:ℝ)/q+β)) - phaseMain P q a β n t‖ ≤
      1 / L T ^ 200 := by
  have hg : |(P.g t:ℝ)| ≤ T := by exact_mod_cast (h.shift_le t ht).2
  have hr : -(P.freq n t:ℝ) * ((a:ℝ)/q+β) -
      ((a:ℝ)/q * ((P.g t:ℝ) - (n:ℝ)) + -β*(n:ℝ)) = β * (P.g t:ℝ) := by
    simp only [Params.freq, Int.cast_sub, Int.cast_natCast]
    ring
  rw [phaseMain, ← mul_sub, norm_mul]
  refine le_trans ?_ (phase_budget P T h)
  refine mul_le_mul (h.mass_le n hn t ht) ?_ (norm_nonneg _) (by have := h.logpos; positivity)
  refine (h4_norm_e_sub_e _ _).trans ?_
  rw [hr, abs_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul hβ hg (abs_nonneg _) ((abs_nonneg _).trans hβ)) (by positivity)

theorem partition_phase (P : Params) (T q a : ℕ) (β : ℝ)
    (h : Ready P T) (hq : 0 < q) (hβ : |β| ≤ Δ T) :
    ‖(∑ n ∈ P.Ns T, ∑ t ∈ Ts T, P.mass n t * e (-(P.freq n t:ℝ) * ((a:ℝ)/q+β))) -
      (∑ i ∈ range q, ∑ j ∈ range q, PC P q a i j T β)‖ ≤
      (5*(P.W:ℝ)) * H T * (T:ℝ)^2 / L T ^ 200 := by
  rw [← partition_phase_main P T q a β hq, ← sum_sub_distrib]
  have hs : ((P.Ns T).card : ℝ) ≤ 5 * (P.W:ℝ) * (T:ℝ)^2 := by
    have hs' : (P.Ns T).card ≤ 5 * P.W * T^2 := by
      rw [Params.Ns, Nat.card_Ioc, Params.hi]
      exact Nat.sub_le _ _
    exact_mod_cast hs'
  have hh : (Ts T).card = H T := by simp [Ts]
  calc
    _ ≤ ∑ n ∈ P.Ns T, ∑ _t ∈ Ts T, (1:ℝ) / L T ^ 200 := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
      rw [← sum_sub_distrib]
      exact (norm_sum_le _ _).trans (sum_le_sum (phase_point P T q a β h hβ n hn))
    _ = ((P.Ns T).card:ℝ) * ((H T:ℝ) * (1 / L T ^ 200)) := by
      rw [sum_const, sum_const, hh, nsmul_eq_mul, nsmul_eq_mul]
    _ ≤ (5 * (P.W:ℝ) * (T:ℝ)^2) * ((H T:ℝ) * (1 / L T ^ 200)) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by ring

end
end Q311

end

section

-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,3,5,15).

namespace Q311
open Q311MaxCore Finset Filter
open scoped Classical
noncomputable section

def D2 (P : Params) (q i j : ℕ) : ℂ :=
  if IsUnit ((P.c' + (P.D:ℤ) * ((i:ℤ) - P.A*(j:ℤ)) : ℤ) : ZMod (P.D*P.A*q))
  then (P.D:ℂ) * P.A / (P.D*P.A*q).totient else 0

def D1 (P : Params) (q i : ℕ) : ℂ :=
  if IsUnit ((P.c + (P.D:ℤ)*(i:ℤ) : ℤ) : ZMod (P.D*q))
  then (P.D:ℂ) / (P.D*q).totient else 0

def tile (P : Params) (q a i j : ℕ) : ℂ :=
  e ((a:ℝ)/q * ((P.g j:ℝ) - (i:ℝ))) * D2 P q i j * D1 P q i

theorem M_tiles (P : Params) (q a : ℕ) :
    M P q a = ∑ i ∈ Finset.range q, ∑ j ∈ Finset.range q, tile P q a i j := rfl

def TileBound (P : Params) (C : ℝ) (T : ℕ) : Prop :=
  ∀ q ∈ Icc 1 (Qcut T), ∀ a ∈ (range q).filter (fun a => Nat.Coprime a q),
  ∀ β : ℝ, |β| ≤ Δ T → ∀ i ∈ range q, ∀ j ∈ range q,
    ‖PC P q a i j T β - tile P q a i j * P.poly.Jint T β * (H T:ℂ)‖ ≤
    C * H T * (T:ℝ)^2 / (L T)^200

end
end Q311

end
