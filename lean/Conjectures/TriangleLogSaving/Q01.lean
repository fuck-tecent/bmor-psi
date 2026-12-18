import Mathlib
import Conjectures.TriangleLogSaving.Am22

/- We use the verified D02aV2 dyadic estimate, D02dV2 discrete mass
decomposition, and Am22 edge estimate. The summable majorant below
extends the flat-budget argument of Am22 to arbitrary T ≥ 1.
The second difference swaps h and d. The convolution identities are adapted from verified W10. -/
/- Local energy estimate from our accepted W01, included here pending publication. -/
namespace WindowCoarse
open Finset ZUpper ZLayer

lemma lower {X H : ℝ} (hh : 0 < H) (hx : H ≤ X) :
    1/2 ≤ Real.log (2*X/H) := by
  have h : 2 ≤ 2*X/H := (le_div_iff₀ hh).mpr (by linarith)
  exact le_trans (by linarith [Real.log_two_gt_d9] : (1:ℝ)/2 ≤ Real.log 2)
    (Real.log_le_log (by norm_num) h)

lemma budgetAll : ∃ D : ℝ, 0 < D ∧ ∀ Y T : ℝ, 1 ≤ T → ∀ L : ℕ,
    budget Y T L ≤ D * Real.log (2*T)^2 := by
  let r := 1/Real.sqrt 2
  have hr : 0 < r := by unfold r; positivity
  have h1 : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg hr.le]
    exact (div_lt_one (by positivity : (0:ℝ) < Real.sqrt 2)).mpr
      ((Real.lt_sqrt zero_le_one).mpr (by norm_num))
  let f := fun j : ℕ => (j:ℝ)^2 * r^j + 4 * r^j
  have hf : Summable f := (summable_pow_mul_geometric_of_norm_lt_one 2 h1).add
    ((summable_geometric_of_norm_lt_one h1).mul_left 4)
  have hp : ∀ j, 0 ≤ f j := by intro j; unfold f; positivity
  have ht : 0 ≤ ∑' j, f j := tsum_nonneg hp
  have hc := crudeC_pos
  refine ⟨crudeC + 10 * crudeC * (∑' j, f j), by positivity, ?_⟩
  intro Y T hT L
  have hT0 : 0 < T := by linarith
  have hl := Real.log_nonneg hT
  unfold budget fee
  rw [add_mul]
  apply add_le_add
  · exact (div_le_iff₀ hT0).mpr ((f_crude Y hT).trans_eq (by ring))
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hf.sum_le_tsum (range L) (fun i _ => hp i))
        (by positivity : 0 ≤ 10*crudeC)) (sq_nonneg _))
    rw [mul_sum, sum_mul]
    apply sum_le_sum
    intro j _
    have hb : 1 ≤ (2:ℝ)^j*T := one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by norm_num)) hT
    have hlog : Real.log (4*((2:ℝ)^j*T))^2 ≤
        2*((j:ℝ)^2+4)*Real.log (2*T)^2 := by
      have h : Real.log (4*((2:ℝ)^j*T)) ≤ ((j:ℝ)+2)*Real.log (2*T) := by
        rw [show 4*((2:ℝ)^j*T) = 2^(j+2)*T by ring,
          Real.log_mul (by positivity) hT0.ne', Real.log_pow,
          Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hT0.ne']
        push_cast
        nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) hl]
      refine (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) h 2).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ((j:ℝ)-2)]) (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_left
      ((AMSharp.risk_upper hb Y).trans (mul_le_mul_of_nonneg_left hlog (by positivity)))
      (pow_nonneg hr.le j)).trans_eq (by unfold f r; ring)

lemma coarseJ (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ X H : ℝ, 2 ≤ X → 1 ≤ H → H ≤ X →
    Jc X H ≤ C*H*X*Real.log (2*X/H)^2 := by
  obtain ⟨C,hc,he⟩ := final_est rh
  obtain ⟨D,hd,hd'⟩ := budgetAll
  refine ⟨C*(2*D+32),by positivity,?_⟩
  intro X H hx hh hhx
  have hx0 : 0 < X := by linarith
  have hh0 : 0 < H := by linarith
  obtain ⟨L,hL,hL'⟩ := dyadic_ceil hx
  obtain ⟨m,hm,hm'⟩ := exists_nat_pow_near ((one_le_div hh0).mpr hhx)
    (by norm_num : (1:ℝ)<2)
  have hlow : X/(2*H) < (2:ℝ)^m := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hh0, pow_succ] at hm'
    linarith
  have hmain := (he X H m L hx hh hhx hlow hm hL hL').2.2
  apply hmain.trans
  have ht : 1 ≤ (2:ℝ)^m := one_le_pow₀ (by norm_num)
  have hb (Y : ℝ) : budget Y (2^m) (L-m) ≤ D*Real.log (2*X/H)^2 := by
    refine (hd' Y _ ht _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) (Real.log_le_log (by positivity) ?_) 2) hd.le)
    rw [mul_div_assoc]
    linarith
  have hlog : Real.log (2*X)^2 ≤ 8*X := by
    have hw := Real.log_le_rpow_div (show 0 ≤ 2*X by positivity) (by norm_num : (0:ℝ)<1/2)
    rw [← Real.sqrt_eq_rpow] at hw
    have hs := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hw 2
    nlinarith [Real.sq_sqrt (show 0 ≤ 2*X by positivity)]
  have h0 : 8 ≤ 32*Real.log (2*X/H)^2 := by nlinarith [lower hh0 hhx]
  have herr : Real.log (2*X)^2 ≤ H*X*(32*Real.log (2*X/H)^2) := by
    refine hlog.trans ?_
    nlinarith [mul_le_mul_of_nonneg_left h0 (show 0 ≤ H*X by positivity),
      mul_le_mul_of_nonneg_right hh hx0.le]
  exact (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (add_le_add (hb X) (hb (2*X)))
      (by positivity : 0 ≤ H*X)) herr) hc.le).trans_eq (by ring)

private noncomputable def z (a : ℕ) : ℝ := ArithmeticFunction.vonMangoldt a - 1
private noncomputable def D (h x : ℕ) := ∑ a ∈ Finset.Ioc (x-h) x, z a
private noncomputable def E (x : ℕ) := ∑ a ∈ Finset.Icc 1 x, z a
private noncomputable def M (h n : ℕ) := ∑ x ∈ Finset.Ico 1 n, D h x * D h (n-x)
private noncomputable def C (n : ℕ) := ∑ x ∈ Finset.Ico 1 n, E x * E (n-x)
private lemma dPrefix (h x : ℕ) : D h x = E x - E (x-h) := by
  have ep (j : ℕ) : E j = ∑ a ∈ Ioc 0 j, z a := by
    unfold E
    rw [← Finset.Icc_add_one_left_eq_Ioc, zero_add]
  rw [ep, ep, ← sum_Ioc_consecutive z (Nat.zero_le (x-h)) (Nat.sub_le x h)]
  unfold D
  ring

private lemma cShift (n a b : ℕ) :
    (∑ x ∈ Ico 1 n, E (x-a) * E (n-x-b)) = C (n-(a+b)) := by
  have ez : E 0 = 0 := by simp [E]
  calc
    _ = ∑ x ∈ Ico (1+a) (n-b), E (x-a) * E (n-x-b) := by
      symm
      apply sum_subset
      · intro x hx
        simp only [mem_Ico] at hx ⊢
        omega
      · intro x _ hx
        simp only [mem_Ico] at hx
        by_cases ha : x ≤ a
        · rw [Nat.sub_eq_zero_of_le ha, ez, zero_mul]
        · rw [show n-x-b = 0 by omega, ez, mul_zero]
    _ = C (n-(a+b)) := by
      unfold C
      refine sum_bij' (fun x _ => x-a) (fun y _ => y+a) ?_ ?_ ?_ ?_ ?_
      · intro x hx
        simp only [mem_Ico] at hx ⊢
        omega
      · intro y hy
        simp only [mem_Ico] at hy ⊢
        omega
      · intro x hx
        simp only [mem_Ico] at hx
        omega
      · intro y _
        exact Nat.add_sub_cancel y a
      · intro x hx
        simp only [mem_Ico] at hx
        rw [show n-x-b = n-(a+b)-(x-a) by omega]

private lemma gridTotal (N h : ℕ) :
    (∑ r ∈ wid N h, grid N r) ≤ (N:ℝ)*2 := by
  have sub : wid N h ⊆ range N :=
    (filter_subset _ _).trans (filter_subset _ _)
  refine (sum_le_sum_of_subset_of_nonneg sub (fun r _ _ => by unfold grid; positivity)).trans ?_
  simp only [grid, div_eq_mul_inv, ← mul_sum, ← inv_pow]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [geom_sum_eq (by norm_num : (2:ℝ)⁻¹ ≠ 1)]
  rw [div_le_iff_of_neg (by norm_num : (2:ℝ)⁻¹-1 < 0)]
  linarith [show 0 ≤ ((2:ℝ)⁻¹)^N by positivity]

private lemma energy (rh : RiemannHypothesis) :
    ∃ A : ℝ, 0 < A ∧ ∀ N h : ℕ, 1 ≤ h → h ≤ N →
      (∑ x ∈ Ico 1 N, (D h x)^2) ≤ A*h*N*Real.log (2*(N:ℝ)/h)^2 := by
  obtain ⟨K,hK,hedge⟩ := AMSharp.sharp rh
  obtain ⟨B,hB,hj⟩ := coarseJ rh
  refine ⟨400*K+2*B, by positivity, ?_⟩
  intro N h hh hn
  have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hn' : (h:ℝ) ≤ N := by exact_mod_cast hn
  have hh0 : (0:ℝ) < h := by linarith
  let L := Real.log (2*(N:ℝ)/h)
  have hl : 1/2 ≤ L := lower hh0 hn'
  have hsum : (∑ x ∈ Ico 1 N, (D h x)^2) ≤ mass err N h := by
    simp only [dPrefix]
    change (∑ x ∈ Ico 1 N, (diff err h x)^2) ≤ ∑ x ∈ range (N+1), (diff err h x)^2
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)
    intro x hx
    simp only [mem_Ico, mem_range] at hx ⊢
    omega
  refine hsum.trans ((mass_split N h hh).trans ?_)
  have near : 4 * (∑ m ∈ Icc 1 (5*h), err m^2) ≤ 400*K*h*N*L^2 := by
    have u := hedge (5*h) (by omega)
    push_cast at u
    change 4 * edgeE (5*h) ≤ _
    have hsq : (h:ℝ)^2 ≤ h*N := by nlinarith
    have hfour : 1 ≤ 4*L^2 := by nlinarith
    have v := mul_le_mul_of_nonneg_left hfour (show 0 ≤ K*h*N by positivity)
    linarith only [u,v,mul_le_mul_of_nonneg_left hsq hK.le]
  have far : (∑ r ∈ wid N h, Jc (grid N r) (h:ℝ)) ≤ B*h*L^2*((N:ℝ)*2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (gridTotal N h) (by positivity : 0 ≤ B*h*L^2))
    rw [mul_sum]
    apply sum_le_sum
    intro r hr
    obtain ⟨hr',hg⟩ := mem_filter.mp hr
    have hx : 2 ≤ grid N r := (mem_filter.mp hr').2
    have ht : 0 < grid N r := by linarith
    have hl' : 0 ≤ Real.log (2*grid N r/h) := by linarith [lower hh0 hg]
    have hup : Real.log (2*grid N r/h) ≤ L := Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_right (by linarith [grid_le N r]) hh0.le)
    exact (hj _ _ hx hh' hg).trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl' hup 2)
      (by positivity : 0 ≤ B*h*grid N r)).trans_eq (by ring))
  exact (add_le_add near far).trans_eq (by unfold L; ring)

end WindowCoarse
/- The discrete convolution, dyadic packing and terminal scale arguments
are adapted from the verified W10 module (Goldbach proofs, d79ffede2).
We assign equality at the cutoff to the long scales. In the remaining
middle range the bad-scale hypothesis pays for the exact logarithmic
weight from W01, while good indices each cost at most K log N. -/
namespace BadLayers
open Finset

private noncomputable def z (a : ℕ) : ℝ := ArithmeticFunction.vonMangoldt a - 1
private noncomputable def D (h x : ℕ) := ∑ a ∈ Finset.Ioc (x-h) x, z a
private noncomputable def E (x : ℕ) := ∑ a ∈ Finset.Icc 1 x, z a
private noncomputable def M (h n : ℕ) := ∑ x ∈ Finset.Ico 1 n, D h x * D h (n-x)
private noncomputable def C (n : ℕ) := ∑ x ∈ Finset.Ico 1 n, E x * E (n-x)
private noncomputable def S (n : ℕ) := ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 (n-a), z a*z b
private noncomputable def avg (n h : ℕ) := (∑ j ∈ Finset.range h, S (n-j))/(h:ℝ)
private noncomputable def layer (n h : ℕ) := avg n h - avg n (2*h)
private noncomputable def mid (N : ℕ) (L : ℝ) := (range N).filter fun i =>
  4*2^i ≤ N ∧ L ≤ (2:ℝ)^i ∧ (2:ℝ)^i*L^2 < N
private noncomputable def normM (N h n : ℕ) := M h n / ((h:ℝ)*N)
private noncomputable def inds (N : ℕ) := (range N).filter (fun i => 2 * 2^i ≤ N)
private noncomputable def total (N : ℕ) := ∑ i ∈ inds N, |layer N (2^i)|

private lemma dPrefix (h x : ℕ) : D h x = E x - E (x-h) := by
  have ep (j : ℕ) : E j = ∑ a ∈ Ioc 0 j, z a := by
    unfold E
    rw [← Finset.Icc_add_one_left_eq_Ioc, zero_add]
  rw [ep, ep, ← sum_Ioc_consecutive z (Nat.zero_le (x-h)) (Nat.sub_le x h)]
  unfold D
  ring

private lemma cShift (n a b : ℕ) :
    (∑ x ∈ Ico 1 n, E (x-a) * E (n-x-b)) = C (n-(a+b)) := by
  have ez : E 0 = 0 := by simp [E]
  calc
    _ = ∑ x ∈ Ico (1+a) (n-b), E (x-a) * E (n-x-b) := by
      symm
      apply sum_subset
      · intro x hx
        simp only [mem_Ico] at hx ⊢
        omega
      · intro x _ hx
        simp only [mem_Ico] at hx
        by_cases ha : x ≤ a
        · rw [Nat.sub_eq_zero_of_le ha, ez, zero_mul]
        · rw [show n-x-b = 0 by omega, ez, mul_zero]
    _ = C (n-(a+b)) := by
      unfold C
      refine sum_bij' (fun x _ => x-a) (fun y _ => y+a) ?_ ?_ ?_ ?_ ?_
      · intro x hx
        simp only [mem_Ico] at hx ⊢
        omega
      · intro y hy
        simp only [mem_Ico] at hy ⊢
        omega
      · intro x hx
        simp only [mem_Ico] at hx
        omega
      · intro y _
        exact Nat.add_sub_cancel y a
      · intro x hx
        simp only [mem_Ico] at hx
        rw [show n-x-b = n-(a+b)-(x-a) by omega]

private lemma sDiff (n : ℕ) : S n = C n - C (n-1) := by
  have hs := cShift n 1 0
  simp only [Nat.sub_zero, Nat.add_zero] at hs
  rw [← hs]
  unfold C S
  rw [← sum_sub_distrib]
  calc
    _ = ∑ a ∈ Icc 1 n, z a * E (n-a) := by
      simp only [E, mul_sum]
    _ = ∑ a ∈ Ico 1 n, z a * E (n-a) := by
      symm
      apply sum_subset
      · intro a ha
        simp only [mem_Ico, mem_Icc] at ha ⊢
        omega
      · intro a ha hna
        simp only [mem_Ico, mem_Icc] at ha hna
        simp [show a = n by omega, E]
    _ = _ := by
      refine sum_congr rfl ?_
      intro a ha
      have h1 := (mem_Ico.mp ha).1
      have hD : D 1 a = z a := by
        unfold D
        have hi : Ioc (a-1) a = {a} := by
          ext i
          simp only [mem_Ioc, mem_singleton]
          omega
        rw [hi, sum_singleton]
      rw [← sub_mul, ← dPrefix, hD]

private lemma avg_eq (n h : ℕ) (_hh : 0<h) (_hn : h ≤ n) :
    avg n h = (C n - C (n-h))/(h:ℝ) := by
  have hsum (k : ℕ) : (∑ j ∈ range k, S (n-j)) = C n - C (n-k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ih, sDiff, Nat.sub_sub]
      ring
  unfold avg
  rw [hsum]

private lemma layer_eq (n h : ℕ) (hh : 0<h) (hn : 2*h ≤ n) :
    layer n h = M h n / (2*(h:ℝ)) := by
  have h₁ := cShift n h 0
  have h₂ := cShift n 0 h
  have h₃ := cShift n h h
  simp only [Nat.sub_zero, Nat.add_zero, Nat.zero_add] at h₁ h₂
  have hm : M h n = C n - C (n-h) - (C (n-h) - C (n-2*h)) := by
    unfold M
    simp only [dPrefix, sub_mul, mul_sub, sum_sub_distrib]
    rw [h₁, h₂, h₃, ← two_mul]; rfl
  rw [layer, avg_eq n h hh (by omega), avg_eq n (2*h) (by omega) hn, hm]
  push_cast
  have hp : (h:ℝ) ≠ 0 := by positivity
  field_simp; ring

private lemma controlC (N n : ℕ) (hn : n ≤ N) :
    |C n| ≤ ∑ x ∈ Ico 1 N, (D N x)^2 := by
  have href : (∑ x ∈ Ico 1 n, E (n-x)^2) = ∑ x ∈ Ico 1 n, E x^2 := by
    refine sum_bij' (fun x _ => n-x) (fun y _ => n-y) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    all_goals intro i hi; simp only [mem_Ico] at hi ⊢; omega
  have hs : (∑ x ∈ Ico 1 n, E x^2) ≤ ∑ x ∈ Ico 1 N, (D N x)^2 := by
    calc
      _ = ∑ x ∈ Ico 1 n, (D N x)^2 := by
        apply sum_congr rfl
        intro x hx
        have h : x ≤ N := (mem_Ico.mp hx).2.le.trans hn
        rw [dPrefix, Nat.sub_eq_zero_of_le h, show E 0 = 0 by simp [E], sub_zero]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico le_rfl hn)
        (fun i _ _ => sq_nonneg _)
  unfold C
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hp : (∑ x ∈ Ico 1 n, |E x * E (n-x)|) ≤
      ∑ x ∈ Ico 1 n, (E x^2 + E (n-x)^2) / 2 := by
    apply sum_le_sum
    intro x _
    rw [abs_mul]
    have h := sq_nonneg (|E x| - |E (n-x)|)
    rw [sub_sq, sq_abs, sq_abs] at h
    linarith
  rw [← sum_div, sum_add_distrib, href] at hp
  linarith

private lemma zMass (N : ℕ) : (∑ a ∈ range N, |z a|) ≤ 40*(N:ℝ) := by
  calc
    _ ≤ ∑ a ∈ range N, (ArithmeticFunction.vonMangoldt a + 1) := by
      apply sum_le_sum
      intro a _
      have hp : 0 ≤ ArithmeticFunction.vonMangoldt a := ArithmeticFunction.vonMangoldt_nonneg
      unfold z
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
      have h4 : Real.log 4 ≤ 3 := by
        linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)]
      have e := mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg (α := ℝ) N)
      linarith [Chebyshev.sum_range_vonMangoldt_le N, Nat.cast_nonneg (α := ℝ) N]

private lemma dMass (N h : ℕ) :
    (∑ x ∈ Ico 1 N, |D h x|) ≤ (h:ℝ)*(40*N) := by
  calc
    _ ≤ ∑ x ∈ Ico 1 N, ∑ a ∈ range N, if a ∈ Ioc (x-h) x then |z a| else 0 := by
      apply sum_le_sum
      intro x hx
      rw [← sum_filter]
      unfold D
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum_of_subset_of_nonneg ?_
        (fun a _ _ => abs_nonneg _))
      intro a ha
      exact mem_filter.mpr ⟨mem_range.mpr ((mem_Ioc.mp ha).2.trans_lt (mem_Ico.mp hx).2), ha⟩
    _ = ∑ a ∈ range N, ∑ x ∈ Ico 1 N, if a ∈ Ioc (x-h) x then |z a| else 0 := sum_comm
    _ ≤ ∑ a ∈ range N, (h:ℝ)*|z a| := by
      apply sum_le_sum
      intro a _
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      apply Nat.cast_le.mpr
      have hs : ((Ico 1 N).filter fun x => a ∈ Ioc (x-h) x) ⊆ Ico a (a+h) := by
        intro x hx
        have hax := mem_Ioc.mp (mem_filter.mp hx).2
        exact mem_Ico.mpr ⟨hax.2, by omega⟩
      simpa only [Nat.card_Ico, Nat.add_sub_cancel_left] using card_le_card hs
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (zMass N) (Nat.cast_nonneg h)

private lemma shortM (N h : ℕ) (hN : 16 ≤ N) (hl : 2 ≤ Real.log N) :
    |M h N| ≤ 40*(h:ℝ)^2*N*Real.log N := by
  have hl0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hb (x : ℕ) (hx : x ≤ N) : |D h x| ≤ (h:ℝ)*Real.log N := by
    unfold D
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _a ∈ Ioc (x-h) x, Real.log N := by
        apply sum_le_sum
        intro a ha
        obtain ⟨ha1,ha2⟩ := mem_Ioc.mp ha
        have ha0 : (0:ℝ) < a := Nat.cast_pos.mpr (by omega)
        have hU : ArithmeticFunction.vonMangoldt a ≤ Real.log N :=
          ArithmeticFunction.vonMangoldt_le_log.trans
            (Real.log_le_log ha0 (Nat.cast_le.mpr (ha2.trans hx)))
        have hL : 0 ≤ ArithmeticFunction.vonMangoldt a := ArithmeticFunction.vonMangoldt_nonneg
        unfold z
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      _ ≤ _ := by
        rw [sum_const, Nat.card_Ioc, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hl0
  unfold M
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x ∈ Ico 1 N, |D h x| * ((h:ℝ)*Real.log N) := by
      apply sum_le_sum
      intro x _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hb _ (Nat.sub_le N x)) (abs_nonneg _)
    _ = (∑ x ∈ Ico 1 N, |D h x|) * ((h:ℝ)*Real.log N) := (sum_mul _ _ _).symm
    _ ≤ ((h:ℝ)*(40*N)) * ((h:ℝ)*Real.log N) :=
      mul_le_mul_of_nonneg_right (dMass N h) (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 650000 in
private lemma geoCap (s : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ i, 0 ≤ f i) (gap : ∀ i j : ℕ, i ≠ j → 2*f i ≤ f j ∨ 2*f j ≤ f i)
    (K : ℝ) (hk : 0 ≤ K) (cap : ∀ i ∈ s, f i ≤ K) : ∑ i ∈ s, f i ≤ 2*K := by
  classical
  induction s using Finset.strongInductionOn generalizing K with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hn
    · simp [hk]
    obtain ⟨j,hj,hm⟩ := s.exists_max_image f hn
    have aux := ih (s.erase j) (erase_ssubset hj) (f j/2) (div_nonneg (hf j) (by norm_num))
    rw [← add_sum_erase _ _ hj]
    have h := aux (by
      intro i hi
      obtain ⟨hne,hmem⟩ := mem_erase.mp hi
      rcases gap i j hne with h | h <;> linarith [hm i hmem, hf j])
    linarith [cap j hj]

private lemma gap2 (i j : ℕ) (h : i < j) : 2*(2:ℝ)^i ≤ 2^j := by
  rw [mul_comm, ← pow_succ]
  exact pow_le_pow_right₀ (by norm_num) h

private lemma logSize (N : ℕ) (hn : 16 ≤ N) :
    2 ≤ Real.log N ∧ ( (mid N (Real.log N)).card : ℝ) ≤ 2 * Real.log N := by
  have hlog := Real.log_le_log (by norm_num : (0:ℝ)<2^4) (show (2:ℝ)^4 ≤ N by norm_num; exact hn)
  rw [Real.log_pow] at hlog
  norm_num at hlog
  have low := Real.log_two_gt_d9
  refine ⟨by linarith, ?_⟩
  let k := Nat.log 2 N
  have ss : mid N (Real.log N) ⊆ range k := by
    intro i hi
    have hei := (mem_filter.mp hi).2.1
    rw [mem_range]
    apply Nat.succ_le_iff.mp
    exact Nat.le_log_of_pow_le (by decide) (by rw [pow_succ]; omega)
  have hk : (2:ℝ)^k ≤ N := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
  have ht := Real.log_le_log (by positivity) hk
  rw [Real.log_pow] at ht
  have hc := card_le_card ss
  rw [card_range] at hc
  have hr : ((mid N (Real.log N)).card : ℝ) ≤ k := by exact_mod_cast hc
  nlinarith [show (0:ℝ) ≤ k by positivity]

private lemma prodBound (N : ℕ) (A : ℝ) (hn : 16 ≤ N) (ha : 0 < A)
    (he : ∀ h : ℕ, 1 ≤ h → h ≤ N →
      (∑ x ∈ Ico 1 N, (D h x)^2) ≤ A*h*N*(Real.log (2*(N:ℝ)/h))^2)
    (n : ℕ) (hnn : n ≤ N) : |C n| ≤ A*(N:ℝ)^2 := by
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  refine (controlC N n hnn).trans ((he N (by omega) le_rfl).trans ?_)
  rw [mul_div_cancel_right₀ _ hp.ne', mul_assoc A (N:ℝ), ← sq]
  have hl := Real.log_two_lt_d9
  have hu : (Real.log 2)^2 ≤ 1 := by nlinarith [Real.log_two_gt_d9]
  exact mul_le_of_le_one_right (by positivity) hu

private lemma avgBound (N h : ℕ) (A : ℝ)
    (hp : 0 < h) (hh : h ≤ N) (hc : ∀ n ≤ N, |C n| ≤ A*(N:ℝ)^2) :
    |avg N h| ≤ 2*A*(N:ℝ)^2/h := by
  rw [avg_eq N h hp hh, abs_div, Nat.abs_cast]
  refine div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_) (by positivity)
  linarith only [hc N le_rfl, hc (N-h) (Nat.sub_le _ _)]

private lemma broad (N h : ℕ) (A : ℝ) (ha : 0 < A)
    (hp : 0 < h) (hh : 2*h ≤ N) (hc : ∀ n ≤ N, |C n| ≤ A*(N:ℝ)^2) :
    |layer N h| ≤ 4*A*(N:ℝ)^2/h := by
  have e := avgBound N h A hp (by omega) hc
  have d := avgBound N (2*h) A (by omega) hh hc
  have w : |avg N (2*h)| ≤ 2*A*(N:ℝ)^2/h :=
    d.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (Nat.cast_le.mpr (by omega)))
  exact (abs_sub _ _).trans ((add_le_add e w).trans_eq (by ring))

private lemma geomLarge (s : Finset ℕ) (N : ℕ) (A L : ℝ) (ha : 0 < A)
    (h : ∀ i ∈ s, (N:ℝ) ≤ 2^i * L^2) :
    ∑ i ∈ s, 4*A*(N:ℝ)^2/(2:ℝ)^i ≤ 8*A*N*L^2 := by
  have step (i j : ℕ) (hij : i < j) :
      2*(4*A*(N:ℝ)^2/(2:ℝ)^j) ≤ 4*A*N^2/2^i := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (gap2 i j hij)
      (show 0 ≤ 4*A*(N:ℝ)^2 by positivity)]
  rw [show 8*A*(N:ℝ)*L^2 = 2*(4*A*N*L^2) by ring]
  refine geoCap s _ (fun i => by positivity) ?_ _ (by positivity) ?_
  · intro i j ne
    exact (lt_or_gt_of_ne ne).elim (fun w => Or.inr (step i j w)) (fun w => Or.inl (step j i w))
  · intro i hi
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (h i hi) (show 0 ≤ 4*A*(N:ℝ) by positivity)]

private lemma geomShort (s : Finset ℕ) (N : ℕ) (L : ℝ) (hl : 2 ≤ L)
    (h : ∀ i ∈ s, (2:ℝ)^i ≤ L) :
    (∑ i ∈ s, 20*(2:ℝ)^i*N*L) ≤ 40*N*L^2 := by
  have lp : 0 < L := by linarith
  have step (i j : ℕ) (hij : i < j) :
      2*(20*(2:ℝ)^i*N*L) ≤ 20*2^j*N*L := by
    linarith only [mul_le_mul_of_nonneg_right (gap2 i j hij)
      (show 0 ≤ 20*(N:ℝ)*L by positivity)]
  rw [show 40*(N:ℝ)*L^2 = 2*(20*N*L^2) by ring]
  refine geoCap s _ (fun i => by positivity) ?_ _ (by positivity) ?_
  · intro i j ne
    exact (lt_or_gt_of_ne ne).elim (fun w => Or.inl (step i j w)) (fun w => Or.inr (step j i w))
  · intro i hi
    linarith only [mul_le_mul_of_nonneg_right (h i hi) (show 0 ≤ 20*(N:ℝ)*L by positivity)]

set_option maxHeartbeats 900000 in
private lemma pack (N : ℕ) (A B : ℝ) (hn : 16 ≤ N) (ha : 0 < A)
    (hc : ∀ n ≤ N, |C n| ≤ A*(N:ℝ)^2)
    (hv : (∑ i ∈ mid N (Real.log N), |normM N (2^i) N|) ≤
       (2*(1+A)+4*B)*(Real.log N)^2) :
    total N ≤ (40+8*A+(2*(1+A)+4*B)/2)*N*(Real.log N)^2 := by
  let L := Real.log N
  have hl : 2 ≤ L := (logSize N hn).1
  have hp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  let s := (inds N).filter fun i => (2:ℝ)^i < L
  let t := (inds N).filter fun i => (N:ℝ) ≤ 2^i * L^2
  have hs : (∑ i ∈ s, |layer N (2^i)|) ≤ 40*N*L^2 := by
    refine le_trans (sum_le_sum ?_) (geomShort s N L hl (fun _ hi => (mem_filter.mp hi).2.le))
    intro i hi
    have hn' := (mem_filter.mp (mem_filter.mp hi).1).2
    rw [layer_eq N _ (by positivity) hn', abs_div, abs_of_pos (by positivity : (0:ℝ)<2*((2^i:ℕ):ℝ)),
      div_le_iff₀ (by positivity)]
    have ss := shortM N (2^i) hn hl
    push_cast at ss ⊢
    unfold L
    linarith only [ss]
  have ht : (∑ i ∈ t, |layer N (2^i)|) ≤ 8*A*N*L^2 := by
    refine le_trans (sum_le_sum ?_) (geomLarge t N A L ha (fun _ hi => (mem_filter.mp hi).2))
    intro i hi
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      broad N (2^i) A ha (by positivity) (mem_filter.mp (mem_filter.mp hi).1).2 hc
  have hm : (∑ i ∈ mid N L, |layer N (2^i)|) ≤ (2*(1+A)+4*B)*L^2 * ((N:ℝ)/2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hv (show (0:ℝ) ≤ N/2 by positivity))
    rw [sum_mul]
    refine sum_le_sum fun i hi => le_of_eq ?_
    have hn' := (mem_filter.mp hi).2.1
    rw [layer_eq N _ (by positivity) (by omega), normM, abs_div, abs_div,
        abs_of_pos (by positivity : (0:ℝ)<2*((2^i:ℕ):ℝ)),
        abs_of_pos (by positivity : (0:ℝ)<((2^i:ℕ):ℝ)*N)]
    field_simp
  have hi : inds N ⊆ s ∪ t ∪ mid N L := by
    intro i hi
    by_cases h : (2:ℝ)^i < L
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hi,h⟩))
    by_cases w : (N:ℝ) ≤ 2^i*L^2
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hi,w⟩))
    have r : 4*(2:ℕ)^i ≤ N := by
      have a := le_trans (mul_le_mul_of_nonneg_left (show 4 ≤ L^2 by nlinarith) (show 0 ≤ (2:ℝ)^i by positivity)) (lt_of_not_ge w).le
      rw [mul_comm] at a
      exact_mod_cast a
    exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hi).1,r,le_of_not_gt h,lt_of_not_ge w⟩)
  let f := fun i : ℕ => |layer N (2^i)|
  have bound (u v : Finset ℕ) : ∑ i ∈ u ∪ v, f i ≤ (∑ i ∈ u, f i) + ∑ i ∈ v, f i := by
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg (fun i _ => abs_nonneg _))
  change (∑ i ∈ inds N, f i) ≤ _*N*L^2
  refine (sum_le_sum_of_subset_of_nonneg hi (fun i _ _ => abs_nonneg _)).trans
    ((bound _ _).trans ((add_le_add (bound _ _) le_rfl).trans ?_))
  exact (add_le_add (add_le_add hs ht) hm).trans_eq (by ring)

private lemma lastScale (N : ℕ) (A : ℝ) (hn : 16 ≤ N) (ha : 0 < A)
    (hc : ∀ n ≤ N, |C n| ≤ A*(N:ℝ)^2) :
    |S N| ≤ 4*A*N + total N := by
  let k := Nat.log 2 N
  have hk : 2^k ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hn' : N < 2^k * 2 := by
    rw [← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  have hk' : k ≤ N := Nat.log_le_self 2 N
  have small : |avg N (2^k)| ≤ 4*A*N := by
    refine (avgBound N (2^k) A (by positivity) hk hc).trans ?_
    rw [div_le_iff₀ (by positivity)]
    have ht : (N:ℝ) ≤ ((2^k:ℕ):ℝ)*2 := by exact_mod_cast hn'.le
    linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*A*(N:ℝ) by positivity)]
  have sub : range k ⊆ inds N := by
    intro i hi
    have h := mem_range.mp hi
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
    rw [mul_comm, ← pow_succ]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans hk
  have tel : S N = avg N (2^k) + ∑ i ∈ range k, layer N (2^i) := by
    have h := sum_range_sub' (fun i => avg N (2^i)) k
    simp only [pow_zero, pow_succ', show avg N 1 = S N by simp [avg]] at h
    unfold layer
    rw [h]
    ring
  rw [tel]
  apply (abs_add_le _ _).trans
  exact add_le_add small ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => abs_nonneg _)))

private lemma extend (f : ℕ → ℝ) (K : ℝ)
    (h : ∀ n : ℕ, 16 ≤ n → f n ≤ K*n*(Real.log n)^2) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → f n ≤ c*n*(Real.log n)^2 := by
  let b (n : ℕ) := |f n / ((n:ℝ)*(Real.log n)^2)|
  let c := |K| + 1 + ∑ n ∈ range 16, b n
  have nz : 0 ≤ ∑ n ∈ range 16, b n := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨c, by unfold c; positivity, ?_⟩
  intro n hn
  by_cases q : 16 ≤ n
  · refine (h n q).trans ?_
    have le : K ≤ c := by unfold c; linarith [le_abs_self K]
    gcongr
  · have hn' : (1:ℝ) < n := by exact_mod_cast (show 1<n by omega)
    have hp := Real.log_pos hn'
    rw [mul_assoc c, ← div_le_iff₀ (by positivity)]
    have l : b n ≤ ∑ i ∈ range 16, b i :=
      single_le_sum (f := b) (fun i _ => abs_nonneg _) (mem_range.mpr (by omega : n<16))
    exact (le_abs_self _).trans (l.trans (le_add_of_nonneg_left (by positivity)))

end BadLayers

namespace BadLayers
open Finset

private lemma mirrorBound (N h : ℕ) :
    |M h N| ≤ ∑ x ∈ Ico 1 N, (D h x)^2 := by
  have href : (∑ x ∈ Ico 1 N, D h (N-x)^2) = ∑ x ∈ Ico 1 N, D h x^2 := by
    refine sum_bij' (fun x _ => N-x) (fun y _ => N-y) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    all_goals intro i hi; simp only [mem_Ico] at hi ⊢; omega
  unfold M
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hp : (∑ x ∈ Ico 1 N, |D h x * D h (N-x)|) ≤
      ∑ x ∈ Ico 1 N, (D h x^2 + D h (N-x)^2) / 2 := by
    apply sum_le_sum
    intro x _
    rw [abs_mul]
    have q := sq_nonneg (|D h x| - |D h (N-x)|)
    rw [sub_sq, sq_abs, sq_abs] at q
    linarith
  rw [← sum_div, sum_add_distrib, href] at hp
  linarith

end BadLayers
open BadLayers Finset


theorem Conjectures.TriangleLogSaving.Q01 : ((
  let D := fun h x : ℕ => ∑ a ∈ Finset.Ioc (x-h) x, (ArithmeticFunction.vonMangoldt a - 1)

  let M := fun N h : ℕ => ∑ x ∈ Finset.Ico 1 N, D h x * D h (N-x)
  ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∀ N : ℕ, 3 ≤ N →
   let bad := (Finset.range N).filter fun i =>
    (2:ℝ)^i * (Real.log N)^2 < N ∧ C*2^i*N*Real.log N < |M N (2^i)|
   (∑ i ∈ bad, (Real.log (2*(N:ℝ)/2^i))^2) ≤ B*(Real.log N)^2
) →
(
  RiemannHypothesis →
  (
    let z := fun n : ℕ => ArithmeticFunction.vonMangoldt n - (1 : ℝ)
    let S := fun n : ℕ => ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 (n-a), z a * z b
    let A := fun n h : ℕ => (∑ j ∈ Finset.range h, S (n-j)) / (h : ℝ)
    let L := fun n h : ℕ => A n h - A n (2*h)
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
     (∑ i ∈ (Finset.range n).filter (fun i => 2 * 2^i ≤ n), |L n (2^i)|) ≤ C*n*(Real.log n)^2
  ) ∧
  (
    let z : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n - 1
      let S : ℕ → ℝ := fun N =>
        ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N - a), z a * z b
      ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
        |S N| ≤ C * (N : ℝ) * (Real.log (N : ℝ)) ^ 2
  )
)) := by
  intro hyp rh
  obtain ⟨A, hA, hD⟩ := WindowCoarse.energy rh
  obtain ⟨K, B, hK, hB, hF⟩ := hyp
  let J := K+A*B
  let H := 40+8*A+(2*(1+A)+4*J)/2
  have aux (N : ℕ) (hn : 16 ≤ N) : ∀ n ≤ N, |C n| ≤ A*(N:ℝ)^2 :=
    prodBound N A hn hA (hD N)
  have ht (N : ℕ) (hn : 16 ≤ N) : total N ≤ H*N*(Real.log N)^2 := by
    apply pack N A J hn hA (aux N hn)
    obtain ⟨hl, hs⟩ := logSize N hn
    have hp : 0 < Real.log N := by linarith

    let L := Real.log N
    let I := mid N L
    let bad := (range N).filter fun i =>
      (2:ℝ)^i * L^2 < N ∧ K*2^i*N*L < |M (2^i) N|
    let weight := fun i : ℕ => (Real.log (2*(N:ℝ)/2^i))^2
    have cost : (∑ i ∈ bad, weight i) ≤ B*L^2 := hF N (by omega)
    have hpay : (∑ i ∈ I, if i ∈ bad then weight i else 0) ≤ B*L^2 := by
      rw [← sum_filter]
      exact (sum_le_sum_of_subset_of_nonneg
        (fun _ hi => (mem_filter.mp hi).2) (fun _ _ _ => sq_nonneg _)).trans cost
    have hn0 : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hu : (∑ i ∈ I, |normM N (2^i) N|) ≤
        ∑ i ∈ I, (K*L + A*(if i ∈ bad then weight i else 0)) := by
      apply sum_le_sum
      intro i hi
      have h4 : 4*2^i ≤ N := (mem_filter.mp hi).2.1
      rw [normM, abs_div, abs_of_pos (by positivity : 0 < ((2^i:ℕ):ℝ)*N)]
      by_cases e : i ∈ bad
      · rw [if_pos e]
        refine le_trans ?_ (le_add_of_nonneg_left (by unfold L; positivity))
        rw [div_le_iff₀ (by positivity)]
        refine (mirrorBound N (2^i)).trans (((hD N) (2^i)
          (Nat.one_le_iff_ne_zero.mpr (by positivity)) (by omega)).trans_eq ?_)
        unfold weight
        push_cast
        ring
      · rw [if_neg e,mul_zero,add_zero,div_le_iff₀ (by positivity)]
        have q : |M (2^i) N| ≤ K*2^i*N*L := le_of_not_gt fun h =>
          e (mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.2.2,h⟩)
        exact q.trans_eq (by push_cast; ring)
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at hu
    refine hu.trans ?_
    change (I.card:ℝ) ≤ 2*L at hs
    have u := mul_le_mul_of_nonneg_right hs (show 0 ≤ K*L by unfold L; positivity)
    have v := mul_le_mul_of_nonneg_left hpay hA.le
    change _ ≤ (2*(1+A)+4*J)*L^2
    unfold J
    linarith only [u,v,sq_nonneg L,show 0 ≤ A*L^2 by positivity,
      show 0 ≤ K*L^2 by positivity,show 0 ≤ A*B*L^2 by positivity]
  refine ⟨BadLayers.extend total H ht, BadLayers.extend (fun n => |S n|) (4*A+H) ?_⟩
  intro n hn
  have hlog := (logSize n hn).1
  have q := mul_le_mul_of_nonneg_left (show 1 ≤ (Real.log n)^2 by nlinarith)
    (show 0 ≤ 4*A*(n:ℝ) by positivity)
  exact (lastScale n A hn hA (aux n hn)).trans (by linarith only [ht n hn, q])
