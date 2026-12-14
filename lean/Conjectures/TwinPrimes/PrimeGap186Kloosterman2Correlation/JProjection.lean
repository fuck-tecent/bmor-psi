import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.JDisk

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.JProjection.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/-! The constant projection and contracting homotopy on a weighted sequence of
matrix columns. The formulas apply to any complete ultrametric coefficient ring.
The geometric bound also works for bounded columns without a vanishing tail. -/

noncomputable section
namespace Dwork.Birch.JDisk
open Filter Topology
open scoped Matrix.Norms.Elementwise

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [NormedCommRing R]

def prev (D : Matrix ι ι R) (x : ℕ → Matrix ι ι R) (n : ℕ) :=
  if n = 0 then 0 else D * x (n-1)

def nabla (N D : Matrix ι ι R) (x : ℕ → Matrix ι ι R) (n : ℕ) :=
  K N n * x n + prev D x n

def row (N J : Matrix ι ι R) (x : ℕ → Matrix ι ι R) (n : ℕ) :=
  ∑' t, C (K N n) J t * x (n+t)

def P (N J : Matrix ι ι R) (x : ℕ → Matrix ι ι R) := row N J x 0

def L (N J : Matrix ι ι R) (x : ℕ → Matrix ι ι R) (n : ℕ) :=
  J * row N J x (n+1)

def constCol (A : Matrix ι ι R) (n : ℕ) := if n = 0 then A else 0

def OnDisk (u : ℝ) (x : ℕ → Matrix ι ι R) :=
  Tendsto (fun i => ‖x i‖ * u ^ i) atTop (𝓝 0)

variable {N J D : Matrix ι ι R} {x : ℕ → Matrix ι ι R} {u b c : ℝ}

omit [DecidableEq ι] in
theorem OnDisk.bounded (hx : OnDisk u x) : ∃ c : ℝ, ∀ n, ‖x n‖ * u ^ n ≤ c := by
  obtain ⟨c, hc⟩ := (show Tendsto _ _ _ from hx).bddAbove_range
  exact ⟨c, fun n => hc (Set.mem_range_self n)⟩

omit [DecidableEq ι] in
@[simp] theorem prev_succ (D : Matrix ι ι R) (x : ℕ → Matrix ι ι R) (n : ℕ) :
    prev D x (n+1) = D * x n := by simp [prev]

theorem row_zero (N J : Matrix ι ι R) (x : ℕ → Matrix ι ι R) :
    row N J x 0 = ∑' i, C N J i * x i := by simp [row]

theorem P_const (N J A : Matrix ι ι R) : P N J (constCol A) = A := by
  rw [P, row_zero, tsum_eq_single 0]
  · simp [constCol]
  · intro i hi
    simp [constCol, hi]

variable [IsUltrametricDist R] [NormOneClass R]

private theorem row_term_le (hu : 0 < u) (hN : ‖N‖ ≤ 1) (hJ : ‖J‖ ≤ b)
    (n : ℕ) (hx : ∀ i, n ≤ i → ‖x i‖ * u ^ i ≤ c) (t : ℕ) :
    ‖C (K N n) J t * x (n+t)‖ ≤ (c / u ^ n) * (b/u)^t := by
  have hb := (norm_nonneg J).trans hJ
  have h := (le_div_iff₀ (pow_pos hu _)).mpr (hx (n+t) (Nat.le_add_right n t))
  refine (norm_mat_mul_le _ _).trans ((mul_le_mul (norm_C (norm_K hN n) hJ t)
    h (norm_nonneg _) (pow_nonneg hb _)).trans_eq ?_)
  rw [pow_add, div_pow]
  field_simp

theorem norm_row_le (hu : 0 < u) (hbu : b < u) (hN : ‖N‖ ≤ 1) (hJ : ‖J‖ ≤ b)
    (n : ℕ) (hx : ∀ i, n ≤ i → ‖x i‖ * u ^ i ≤ c) :
    ‖row N J x n‖ * u ^ n ≤ c := by
  let _ : IsUltrametricDist (Matrix ι ι R) := mat_ultra
  have hc : 0 ≤ c := le_trans (by positivity) (hx n le_rfl)
  have hb := (norm_nonneg J).trans hJ
  rw [← le_div_iff₀ (pow_pos hu n)]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun t => ?_
  exact (row_term_le hu hN hJ n hx t).trans (mul_le_of_le_one_right
    (by positivity) (pow_le_one₀ (by positivity) (div_le_one_of_le₀ hbu.le hu.le)))

theorem row_onDisk (hu : 0 < u) (hbu : b < u) (hN : ‖N‖ ≤ 1) (hJ : ‖J‖ ≤ b)
    (hx : OnDisk u x) : OnDisk u (row N J x) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun n =>
    ha.trans_le (by positivity), ?_⟩
  intro ε hε
  obtain ⟨n, hn⟩ := eventually_atTop.1 (hx.eventually_lt_const (half_pos hε))
  filter_upwards [eventually_ge_atTop n] with m hm
  exact (norm_row_le hu hbu hN hJ m (fun i hi => (hn i (hm.trans hi)).le)).trans_lt
    (half_lt_self hε)

theorem L_onDisk (hu : 0 < u) (hbu : b < u) (hN : ‖N‖ ≤ 1) (hJ : ‖J‖ ≤ b)
    (hx : OnDisk u x) : OnDisk u (L N J x) := by
  have hrow : Tendsto (fun n => ‖row N J x (n+1)‖ * u ^ (n+1)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr (row_onDisk hu hbu hN hJ hx)
  have ht := hrow.const_mul (‖J‖ / u)
  rw [mul_zero] at ht
  refine squeeze_zero (fun _ => by positivity) (fun n => ?_) ht
  refine (mul_le_mul_of_nonneg_right (norm_mat_mul_le J _) (pow_nonneg hu.le n)).trans_eq ?_
  rw [pow_succ]
  field_simp

omit [NormOneClass R] in
theorem nabla_onDisk (hu : 0 < u) (hK : ∀ i, ‖K N i‖ ≤ 1) (D : Matrix ι ι R)
    (hx : OnDisk u x) : OnDisk u (nabla N D x) := by
  have h₁ := (tendsto_add_atTop_iff_nat 1).mpr (show Tendsto _ _ _ from hx)
  have h₂ := (show Tendsto _ _ _ from hx).const_mul (‖D‖ * u)
  rw [mul_zero] at h₂
  have ht := h₁.add h₂
  rw [add_zero] at ht
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine squeeze_zero (fun _ => by positivity) (fun n => ?_) ht
  rw [nabla, prev_succ]
  refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg hu.le _)).trans ?_
  rw [add_mul]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right ((norm_mat_mul_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hK _))) (by positivity)
  · refine (mul_le_mul_of_nonneg_right (norm_mat_mul_le _ _) (pow_nonneg hu.le _)).trans_eq ?_
    rw [pow_succ]
    ring

variable [CompleteSpace R]

theorem summable_row (hu : 0 < u) (hbu : b < u) (hN : ‖N‖ ≤ 1) (hJ : ‖J‖ ≤ b)
    (hx : ∀ i, ‖x i‖ * u ^ i ≤ c) (n : ℕ) :
    Summable (fun t => C (K N n) J t * x (n+t)) := by
  let _ : CompleteSpace (Matrix ι ι R) := mat_complete
  have hb := (norm_nonneg J).trans hJ
  have hg := summable_geometric_of_lt_one (div_nonneg hb hu.le) ((div_lt_one hu).mpr hbu)
  exact Summable.of_norm_bounded (hg.mul_left (c / u ^ n))
    (row_term_le hu hN hJ n (fun i _ => hx i))

theorem row_split (hu : 0 < u) (hbu : b < u) (hN : ‖N‖ ≤ 1) (hJ : ‖J‖ ≤ b)
    (hx : ∀ i, ‖x i‖ * u ^ i ≤ c) (n : ℕ) :
    row N J x n = x n - K N n * J * row N J x (n+1) := by
  have hn := summable_row hu hbu hN hJ hx n
  have hs := summable_row hu hbu hN hJ hx (n+1)
  rw [row, hn.tsum_eq_zero_add, C_zero, one_mul, add_zero, row,
    ← hs.tsum_mul_left, sub_eq_add_neg, ← tsum_neg]
  congr 1
  refine tsum_congr fun t => ?_
  rw [C_tail, neg_mul, mul_assoc, show n + (t+1) = n + 1 + t by omega]

theorem hasSum_row_nabla (hu : 0 < u) (hbu : b < u) (hN : ‖N‖ ≤ 1) (hJ : ‖J‖ ≤ b)
    (hJD : J * D = 1) (hx : ∀ i, ‖x i‖ * u ^ i ≤ c) (n : ℕ) :
    HasSum (fun t => C (K N n) J t * nabla N D x (n+t)) (prev D x n) := by
  let f := fun i => K N i * x i
  have hf (i : ℕ) : ‖f i‖ * u ^ i ≤ c :=
    (mul_le_mul_of_nonneg_right ((norm_mat_mul_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_K hN i))) (pow_nonneg hu.le i)).trans (hx i)
  have hs := (summable_row hu hbu hN hJ hf n).hasSum
  let g := fun t => C (K N n) J t * prev D x (n+t)
  have hg : HasSum g (-(∑' t, C (K N n) J t * f (n+t)) + ∑ i ∈ Finset.range 1, g i) := by
    refine (hasSum_nat_add_iff 1).mp (hs.neg.congr_fun fun t => ?_)
    dsimp only [f, g]
    rw [← add_assoc n t 1, prev_succ, C_succ, K_add, neg_mul, mul_assoc _ J,
      ← mul_assoc J, hJD, one_mul, mul_assoc]
  have ht := hs.add hg
  rw [← add_assoc, add_neg_cancel, zero_add, Finset.sum_range_one] at ht
  simpa only [g, f, nabla, mul_add, Nat.add_zero, C_zero, one_mul] using ht

theorem P_nabla (hu : 0 < u) (hbu : b < u) (hN : ‖N‖ ≤ 1) (hJ : ‖J‖ ≤ b)
    (hJD : J * D = 1) (hx : OnDisk u x) : P N J (nabla N D x) = 0 := by
  obtain ⟨_, hf⟩ := hx.bounded
  exact (hasSum_row_nabla hu hbu hN hJ hJD hf 0).tsum_eq.trans (by simp [prev])

theorem L_nabla (hu : 0 < u) (hbu : b < u) (hN : ‖N‖ ≤ 1) (hJ : ‖J‖ ≤ b)
    (hJD : J * D = 1) (hx : OnDisk u x) : L N J (nabla N D x) = x := by
  obtain ⟨_, hf⟩ := hx.bounded
  funext i
  rw [L, row, (hasSum_row_nabla hu hbu hN hJ hJD hf (i+1)).tsum_eq,
    prev_succ, ← mul_assoc, hJD, one_mul]

theorem nabla_L_add_const_P (hu : 0 < u) (hbu : b < u) (hN : ‖N‖ ≤ 1) (hJ : ‖J‖ ≤ b)
    (hDJ : D * J = 1) (hx : OnDisk u x) :
    nabla N D (L N J x) + constCol (P N J x) = x := by
  obtain ⟨_, hf⟩ := hx.bounded
  funext i
  have h := row_split hu hbu hN hJ hf i
  rw [Pi.add_apply, nabla, L, ← mul_assoc]
  cases i with
  | zero =>
    rw [constCol, ite_eq_left rfl, prev, ite_eq_left rfl, add_zero, P, h]
    abel
  | succ i =>
    rw [prev_succ, L, ← mul_assoc D, hDJ, one_mul, h, constCol, ite_eq_right (Nat.succ_ne_zero _)]
    abel


theorem P_nabla_const (hu : 0 < u) (hbu : b < u) (hN : ‖N‖ ≤ 1) (hJ : ‖J‖ ≤ b)
    (hJD : J * D = 1) (hx : OnDisk u x) (A : Matrix ι ι R) :
    P N J (nabla N D x + constCol A) = A := by
  obtain ⟨_, hf⟩ := hx.bounded
  have hs := hasSum_row_nabla hu hbu hN hJ hJD hf 0
  have he : HasSum (fun t => C (K N 0) J t * constCol A (0+t)) A := by
    have hh := hasSum_single (f := fun t => C (K N 0) J t * constCol A (0+t)) 0
      (fun i hi => by simp [constCol,hi])
    simpa [constCol] using hh
  have ht := (hs.add he).tsum_eq
  simpa only [P, row, Pi.add_apply, mul_add, show prev D x 0 = 0 by simp [prev], zero_add]
    using ht

omit [IsUltrametricDist R] [NormOneClass R] [CompleteSpace R] in
theorem L_add_const (N J : Matrix ι ι R) (x : ℕ → Matrix ι ι R) (A : Matrix ι ι R) :
    L N J (x + constCol A) = L N J x := by
  funext i
  simp [L, row, constCol]

/-- The constant term and the exact part are unique independent coordinates. -/
def splitDisk (hu : 0 < u) (hbu : b < u) (hN : ‖N‖ ≤ 1) (hJ : ‖J‖ ≤ b)
    (hJD : J * D = 1) (hDJ : D * J = 1) :
    {x : ℕ → Matrix ι ι R // OnDisk u x} ≃
      Matrix ι ι R × {x : ℕ → Matrix ι ι R // OnDisk u x} where
  toFun x := (P N J x.1, ⟨L N J x.1, L_onDisk hu hbu hN hJ x.2⟩)
  invFun y := ⟨nabla N D y.2.1 + constCol y.1, by
    have h := nabla_onDisk hu (norm_K hN) D y.2.2
    refine (show Tendsto _ _ _ from h).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [constCol, hn.ne']⟩
  left_inv x := Subtype.ext (nabla_L_add_const_P hu hbu hN hJ hDJ x.2)
  right_inv y := Prod.ext (P_nabla_const hu hbu hN hJ hJD y.2.2 y.1)
    (Subtype.ext ((L_add_const N J _ y.1).trans (L_nabla hu hbu hN hJ hJD y.2.2)))

end Dwork.Birch.JDisk
