import Conjectures.Goldbach.AntoQuatTwoSevenAllspaceOddprimeIffConjecture.Q27Base

-- Adapted from ji-jia, goldbach-proofs 9c332a37d, Q25Weights.
-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,2,7,14).
-- Quadratic sums adapted from bowenzhu433-tech, goldbach-proofs 712a92994,
-- AgfQuatOneThreeMaximalAllspaceUniversalConjecture, Core and Tracks 1, 2 and 4.

namespace Q27
open Q27MaxCore Finset Filter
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
end Q27
