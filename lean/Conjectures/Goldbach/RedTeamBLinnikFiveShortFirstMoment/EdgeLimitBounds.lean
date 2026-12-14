import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.EdgeDefs

/-!
Rounding down the cyclic length and the block count. The discarded end of the
interval has bounded length. As 2^(20*L) ≤ n, even (2^L)^5 fits in one cycle
for sufficiently large L. The comparisons between logarithms and powers use
the approach of the #2753 authors in BlueLinnikSubpowerTripleVariance.AlignedSpectrum.
-/

namespace Five.Line
open Filter GBLin.Fiber

private theorem log_height {n L : ℕ} (h : 20 ≤ L) (hn : 0 < n)
    (hl : L = Nat.log 2 n / 20) : Real.log n ≤ 16 * (L : ℝ) := by
  have hn' : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < n)
    (show (n : ℝ) ≤ 2 ^ (Nat.log 2 n + 1) by exact_mod_cast hn'.le)
  rw [Real.log_pow] at hlog
  have hlen : ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ 21 * (L : ℝ) := by
    exact_mod_cast (show Nat.log 2 n + 1 ≤ 21*L by omega)
  refine hlog.trans ?_
  have h2 : Real.log 2 ≤ 0.7 := by linarith [Real.log_two_lt_d9]
  exact (mul_le_mul hlen h2 (Real.log_nonneg (by norm_num)) (by positivity)).trans
    (by linarith [Nat.cast_nonneg (α := ℝ) L])

private theorem edge_power {n L : ℕ} (hn : 0 < n) (hl : L = Nat.log 2 n / 20)
    {Q : ℕ} [NeZero Q] (hQ : 4 * Q ≤ L) :
    (2^L)^5 ≤ n / (2*Q) := by
  refine (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0 < 2) (NeZero.pos Q))).mpr ?_
  calc
    (2^L)^5 * (2*Q) ≤ (2^L)^5 * 2^L :=
      Nat.mul_le_mul_left _ ((show 2*Q ≤ L by omega).trans L.lt_two_pow_self.le)
    _ = 2^(L*6) := by rw [pow_mul, pow_succ _ 5]
    _ ≤ 2^Nat.log 2 n := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ n := Nat.pow_log_le_self 2 hn.ne'

private theorem edge_cost {n Q T L : ℕ} (hL : 8192 ≤ L)
    (hl : Real.log n ≤ 16 * (L : ℝ))
    (hT : (2^L)^5 ≤ T) (hrem : n - 2*Q*T ≤ 2^L) :
    2 * ((n - 2*Q*T : ℕ) + 5*2^L + 1 : ℝ) * (Real.log n)^2 ≤ 0.0005 * (T:ℝ) := by
  let X : ℝ := 2^L
  have hX : 0 < X := by unfold X; positivity
  have lh : (L : ℝ) ≤ X := by unfold X; exact_mod_cast L.lt_two_pow_self.le
  have hbig : 8192 ≤ X := (show (8192:ℝ) ≤ L by exact_mod_cast hL).trans lh
  have hr : ((n - 2*Q*T : ℕ) : ℝ) ≤ X := by unfold X; exact_mod_cast hrem
  have hT' : X^5 ≤ (T : ℝ) := by unfold X; exact_mod_cast hT
  have hlog : Real.log n ≤ 16 * X := hl.trans (by gcongr)
  have hbb : 3584 ≤ 0.0005 * X^2 := by nlinarith [sq_nonneg (X - 8192)]
  calc
    _ ≤ 2 * (7*X) * (16*X)^2 := by
      refine mul_le_mul ?_ (pow_le_pow_left₀ (Real.log_natCast_nonneg _) hlog 2)
        (sq_nonneg _) (by positivity)
      change 2 * (((n - 2*Q*T : ℕ) : ℝ) + 5*X + 1) ≤ 2 * (7*X)
      linarith
    _ = 3584 * X^3 := by ring
    _ ≤ (0.0005 * X^2) * X^3 := by gcongr
    _ = 0.0005 * X^5 := by ring
    _ ≤ _ := by gcongr

private theorem edge_aligned {N t L : ℕ} (ht : t ≤ L) (ht' : L ≤ 2*t)
    (hL : 8192 ≤ L) (hlog : Real.log N ≤ 16 * (L:ℝ)) (hN : (2^L)^5 ≤ N) :
    ((Real.log N)^3 ≤ 8 * (t:ℝ)^4 ∧ (2:ℝ)^t ≤ (N:ℝ)^(0.2805:ℝ)) ∧
      Real.log N ≤ 32 * (t:ℝ) := by
  have ht'' : (4096:ℝ) ≤ t := by exact_mod_cast (show 4096 ≤ t by omega)
  have hlog' : Real.log N ≤ 32 * (t:ℝ) :=
    hlog.trans (by exact_mod_cast (show 16*L ≤ 32*t by omega))
  refine ⟨⟨?_, ?_⟩, hlog'⟩
  · refine (pow_le_pow_left₀ (Real.log_natCast_nonneg _) hlog' 3).trans ?_
    linear_combination 8 * (t:ℝ)^3 * ht''
  · have hbase : (1:ℝ) ≤ 2^L := one_le_pow₀ (by norm_num)
    calc
      (2:ℝ)^t ≤ 2^L := pow_le_pow_right₀ (by norm_num) ht
      _ ≤ ((2:ℝ)^L) ^ ((5:ℝ) * 0.2805) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hbase
          (show (1:ℝ) ≤ 5 * 0.2805 by norm_num)
      _ = (((2:ℝ)^L) ^ 5) ^ (0.2805:ℝ) := by
        rw [show (5:ℝ) = ((5:ℕ):ℝ) by norm_num, Real.rpow_natCast_mul (by positivity)]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hN) (by norm_num)

/-- The rounded parameters meet the hypotheses of the cyclic and physical estimates.
The two bounds in the last line allow conversion to the original normalisation. -/
theorem edge_rounding (Q d K : ℕ) [NeZero Q] [NeZero d] :
    ∀ᶠ n : ℕ in atTop, let L := Nat.log 2 n / 20
                        let T := n / (2*Q)
                        let m := L / d
                        K ≤ T ∧ 0 < T ∧ 0 < m ∧
                        aligned d m (2*Q) T ∧ Real.log ((2*Q*T:ℕ):ℝ) ≤ 32*((d*m:ℕ):ℝ) ∧
                        2*Q*T ≤ n ∧ d*m ≤ L ∧ 5*2^L < n ∧
                        2 * ((n - 2*Q*T : ℕ) + 5*2^L + 1 : ℝ) * (Real.log n)^2 ≤
                          0.0005 * (T:ℝ) ∧
                        n ≤ 4*Q*T ∧ L ≤ 2*d*m := by
  have hlen : ∀ᶠ n : ℕ in atTop, 8192 + 4*Q + 2*d + K ≤ Nat.log 2 n / 20 := by
    filter_upwards [eventually_ge_atTop (2^(20*(8192 + 4*Q + 2*d + K)))] with n hn
    have : 20*(8192 + 4*Q + 2*d + K) ≤ Nat.log 2 n :=
      Nat.le_log_of_pow_le (by decide) hn
    omega
  filter_upwards [hlen, eventually_gt_atTop 0] with n hlen hn
  let L := Nat.log 2 n / 20
  let T := n / (2*Q)
  let m := L / d
  have hL : 8192 ≤ L := by unfold L; omega
  have hK : K ≤ L := by unfold L; omega
  have hQ : 4 * Q ≤ L := by unfold L; omega
  have hd : 2 * d ≤ L := by unfold L; omega
  have hQ0 : 0 < Q := NeZero.pos Q
  have hd0 : 0 < d := NeZero.pos d
  have hpow : (2^L)^5 ≤ T := edge_power hn rfl hQ
  have hXT : 2^L ≤ T := (Nat.le_self_pow (by decide : 5 ≠ 0) _).trans hpow
  have hLT : L ≤ T := L.lt_two_pow_self.le.trans hXT
  have hT : 0 < T := by omega
  have hm : 0 < m := Nat.div_pos (by omega) hd0
  have hN : 2*Q*T ≤ n := Nat.mul_div_le n (2*Q)
  have hl : d*m ≤ L := Nat.mul_div_le L d
  have hrem : n - 2*Q*T < 2*Q := by
    have he : n < 2*Q*(T+1) := Nat.lt_mul_div_succ n (by positivity : 0 < 2*Q)
    rw [Nat.mul_succ] at he
    omega
  have hrem' : n - 2*Q*T ≤ 2^L := (show n - 2*Q*T ≤ L by omega).trans L.lt_two_pow_self.le
  have hN' : T ≤ 2*Q*T := Nat.le_mul_of_pos_left _ (by omega)
  have hl' : L ≤ 2*(d*m) := by
    have he : L < d*(m+1) := Nat.lt_mul_div_succ L hd0
    rw [Nat.mul_succ] at he
    omega
  have hlog := log_height (L := L) (by omega) hn rfl
  have hs : 5*2^L < n := by
    have hp : 5 < 2^L := (show 5 ≤ L by omega).trans_lt L.lt_two_pow_self
    calc
      _ < (2^L)^2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_right hp (by positivity)
      _ ≤ (2^L)^5 := Nat.pow_le_pow_right (by positivity) (by decide)
      _ ≤ n := hpow.trans (hN'.trans hN)
  have ha := edge_aligned hl hl' hL ((Real.log_le_log
    (by positivity : 0 < ((2*Q*T:ℕ):ℝ)) (by exact_mod_cast hN : ((2*Q*T:ℕ):ℝ) ≤ n)).trans hlog)
    (hpow.trans hN')
  refine ⟨hK.trans hLT, hT, hm, ha.1, ha.2, hN, hl, hs,
    edge_cost hL hlog hpow hrem', ?_, ?_⟩
  · change n ≤ 4*Q*T
    have hh : 4*Q*T = 2*(2*Q*T) := by ring
    omega
  · change L ≤ 2*d*m
    rw [mul_assoc]
    exact hl'

end Five.Line
