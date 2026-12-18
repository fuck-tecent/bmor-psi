import Conjectures.Goldbach.Gh004ReciprocalEnergySecondCorrection.Harm
open Finset Filter Topology
namespace GHE
noncomputable section

def av (n : ℕ) (f : ℕ → ℝ) := (∑ i ∈ range n, f i) / n

variable {n : ℕ} {f g : ℕ → ℝ}

lemma ac (h : ∀ i < n, f i = g i) : av n f = av n g := by
  unfold av
  rw [sum_congr rfl (show ∀ i ∈ range n, f i = g i from fun i hi => h i (mem_range.mp hi))]
lemma am (h : ∀ i < n, f i ≤ g i) : av n f ≤ av n g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i hi => h i (mem_range.mp hi)) (by positivity)
lemma az (h : ∀ i < n, 0 ≤ f i) : 0 ≤ av n f :=
  div_nonneg (sum_nonneg fun i hi => h i (mem_range.mp hi)) (by positivity)
lemma aa (n : ℕ) (f g : ℕ → ℝ) : av n (fun i => f i + g i) = av n f + av n g := by
  simp [av,sum_add_distrib,add_div]
lemma asub (n : ℕ) (f g : ℕ → ℝ) : av n (fun i => f i - g i) = av n f - av n g := by
  simp [av,sum_sub_distrib,sub_div]
lemma ak (n : ℕ) (a : ℝ) (f : ℕ → ℝ) : av n (fun i => a * f i) = a * av n f := by
  simp [av,← mul_sum,mul_div_assoc]
lemma aconst (hn : 0 < n) (a : ℝ) : av n (fun _ => a) = a := by
  simp [av]; field_simp
lemma ar (n : ℕ) (f : ℕ → ℝ) : av n (fun i => f (rev n i)) = av n f := by
  unfold av; rw [reflsum]
lemma aabs (n : ℕ) (f : ℕ → ℝ) : |av n f| ≤ av n (fun i => |f i|) := by
  unfold av
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)
lemma abnd (hn : 0 < n) {v : ℝ} (h : ∀ i < n, f i ≤ v) : av n f ≤ v :=
  (am (g := fun _ => v) h).trans_eq (aconst hn _)

lemma Htop : Tendsto H atTop atTop := by
  by_contra hh
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp (by
    simp only [Nat.cast_add, Nat.cast_one]
    exact (summable_iff_not_tendsto_nat_atTop_of_nonneg fun i => (up i).le).mpr hh))
lemma ctop : Tendsto c atTop atTop := by
  refine tendsto_atTop.2 fun a => ?_
  filter_upwards [Htop.eventually (eventually_ge_atTop ((a+3)/2))] with n hn
  unfold c; linarith
lemma Blim : Tendsto B atTop (𝓝 z) := by
  have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  simp [one_div] at h
  unfold B
  simpa [B,u,z,one_div] using h.tendsto_sum_nat
lemma Tlim : Tendsto T atTop (𝓝 t) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 3))
  have h' : Summable fun i => u i ^ 3 := by simpa [u,one_div] using h
  exact h'.hasSum.tendsto_sum_nat
lemma Bt (i : ℕ) : 0 ≤ B i := sum_nonneg fun _ _ => sq_nonneg _
lemma Btail (i : ℕ) : 0 ≤ z - B i ∧ z - B i ≤ 2*u i := by
  have h : ∀ j ≥ i, B i ≤ B j ∧ B j + 2*u j ≤ B i + 2*u i := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact ⟨le_rfl, le_rfl⟩
    | succ j hj ih =>
      have a : u j ^ 2 + 2*u (j+1) ≤ 2*u j := by
        unfold u; push_cast; field_simp; linarith
      rw [Bs]
      exact ⟨ih.1.trans (le_add_of_nonneg_right (sq_nonneg _)), by linarith [ih.2]⟩
  constructor
  · exact sub_nonneg.mpr (ge_of_tendsto Blim (eventually_atTop.2 ⟨i, fun j hj => (h j hj).1⟩))
  · have hh := le_of_tendsto Blim (b := B i + 2*u i) (eventually_atTop.2 ⟨i, fun j hj => by
      linarith [(h j hj).2, up j]⟩)
    linarith
lemma zbound : 0 ≤ z ∧ z ≤ 2 := by simpa [u] using Btail 0
lemma B2 (i : ℕ) : B i ≤ 2 := by linarith [(Btail i).1, zbound.2]

lemma decpow {x y : ℝ} (hy : 0 ≤ y) (h : y ≤ x) (k : ℕ) :
    x^(k+1)-y^(k+1) ≤ ((k:ℝ)+1)*x^k*(x-y) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hx := hy.trans h
    have ht := pow_le_pow_left₀ hy h (k+1)
    push_cast
    rw [pow_succ x (k+1), pow_succ y (k+1)]
    have h1 := mul_le_mul_of_nonneg_left ih hx
    have h2 := mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr h)
    rw [pow_succ x k] at h1 h2 ⊢
    linarith only [h1,h2]

lemma Xs (n i : ℕ) : X n (i+1) = X n i - u i := by unfold X; rw [Hs]; ring
lemma tel (n k : ℕ) :
    ∑ i ∈ range n, ((i:ℝ)+1) * (X n i^(k+1) - X n (i+1)^(k+1)) =
      ∑ i ∈ range n, X n i^(k+1) := by
  have h := sum_range_sub' (fun i => (i:ℝ)*X n i^(k+1)) n
  have h0 : X n n = 0 := sub_self _
  simp only [Nat.cast_zero,zero_mul,h0,zero_pow (Nat.succ_ne_zero k),mul_zero,sub_zero] at h
  rw [← sub_eq_zero, ← sum_sub_distrib, ← h]
  apply sum_congr rfl
  intro i _
  push_cast
  ring

lemma Xm (n k : ℕ) : (∑ i ∈ range n, X n i ^ k) ≤ (k.factorial:ℝ)*n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← tel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ (k:ℝ)+1))
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have hh : i+1 ≤ n := mem_range.mp hi
    have hd := decpow (show 0 ≤ X n (i+1) from sub_nonneg.mpr (hm hh))
      (show X n (i+1) ≤ X n i by rw [Xs]; exact sub_le_self _ (up _).le) k
    refine (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ (i:ℝ)+1)).trans_eq ?_
    rw [Xs, sub_sub_cancel]
    linear_combination ((k:ℝ)+1)*X n i^k * um i

lemma Hsmall (k : ℕ) : Tendsto (fun n => H n ^ k / (n:ℝ)) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun n => div_nonneg (pow_nonneg (hp n) _) (by positivity))
    _ (tendsto_const_nhds (x := ((k+1).factorial:ℝ)) |>.div_atTop Htop)
  filter_upwards [eventually_gt_atTop 0, Htop.eventually (eventually_gt_atTop 0)] with n hn h
  rw [div_le_div_iff₀ (by positivity) h, ← pow_succ]
  have ha := single_le_sum (f := fun i => X n i ^ (k+1))
    (fun i hi => pow_nonneg (xp (mem_range.mp hi)) _) (mem_range.mpr hn)
  simpa [X] using ha.trans (Xm n (k+1))

lemma Xmean (hn : 0 < n) : av n (X n) = 1 := by
  have h := tel n 0
  simp only [zero_add,pow_one, Xs, sub_sub_cancel, um, sum_const, card_range, nsmul_eq_mul, mul_one] at h
  unfold av; rw [← h]; field_simp
lemma Ymean (hn : 0 < n) : av n (Y n) = 1 := (ar n (X n)).trans (Xmean hn)
lemma bmean (hn : 0 < n) : av n (b n) = 0 := by
  unfold b
  rw [asub, aa, Xmean hn, Ymean hn, aconst hn]
  norm_num
lemma Xtwo (hn : 0 < n) : av n (fun i => X n i ^ 2) = 2 - H n / n := by
  have h := tel n 1
  have he (i : ℕ) : ((i:ℝ)+1)*(X n i^2-X n (i+1)^2) = 2*X n i-u i := by
    rw [Xs]
    linear_combination (2*X n i-u i)*um i
  simp only [he] at h
  change av n (fun i => X n i ^ 2) = 2 - av n u
  rw [show av n (fun i => X n i ^ 2) = av n (fun i => 2*X n i-u i) by unfold av; rw [h],
    asub, ak, Xmean hn, mul_one]
