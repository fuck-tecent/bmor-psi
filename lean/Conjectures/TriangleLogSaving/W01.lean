import Mathlib
import Conjectures.TriangleLogSaving.Am22

/- We use the verified D02aV2 dyadic estimate, D02dV2 discrete mass
decomposition, and Am22 edge estimate. The summable majorant below
extends the flat-budget argument of Am22 to arbitrary T ≥ 1.
The second difference swaps h and d. The convolution identities are adapted from verified W10. -/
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

private lemma mirrorEq (h n : ℕ) : M h n = C n - C (n-h) - (C (n-h) - C (n-2*h)) := by
  have h₁ := cShift n h 0
  have h₂ := cShift n 0 h
  have h₃ := cShift n h h
  simp only [Nat.sub_zero, Nat.add_zero, Nat.zero_add] at h₁ h₂
  unfold M
  simp only [dPrefix, sub_mul, mul_sub, sum_sub_distrib]
  rw [h₁, h₂, h₃, ← two_mul]; rfl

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

private lemma move (N h d : ℕ) (hd : d ≤ h) (hn : 4*h ≤ N) :
    M h (N+d) + M h (N-d) - 2*M h N =
      M d (N+d) - 2*M d (N+d-h) + M d (N+d-2*h) := by
  simp only [mirrorEq]
  rw [show N+d-d=N by omega, show N+d-2*d=N-d by omega,
    show N+d-h-d=N-h by omega, show N+d-h-2*d=N-d-h by omega,
    show N+d-2*h-d=N-2*h by omega, show N+d-2*h-2*d=N-d-2*h by omega]
  ring

end WindowCoarse
open WindowCoarse Finset


theorem Conjectures.TriangleLogSaving.W01 : (RiemannHypothesis →
let z : ℕ → ℝ := fun a => ArithmeticFunction.vonMangoldt a - 1
let D := fun h x : ℕ => ∑ a ∈ Finset.Ioc (x-h) x, z a
let M := fun h n : ℕ => ∑ x ∈ Finset.Ico 1 n, D h x * D h (n-x)
∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 16 ≤ N →
(∀ h : ℕ, 1 ≤ h → h ≤ N →
 (∑ x ∈ Finset.Ico 1 N, (D h x)^2) ≤ C*h*N*(Real.log (2*(N:ℝ)/h))^2) ∧
(∀ h d : ℕ, 4*h ≤ N → 1 ≤ d → d ≤ h →
 |M h (N+d) + M h (N-d) - 2*M h N| ≤ C*d*N*(Real.log N)^2)) := by
  intro rh
  obtain ⟨A,hA,hE⟩ := energy rh
  refine ⟨32*A, by positivity, ?_⟩
  intro N hn
  constructor
  · intro h hh hN
    exact (hE N h hh hN).trans (by gcongr; linarith)
  intro h d h4 hd hdh
  change |M h (N+d) + M h (N-d) - 2*M h N| ≤ _
  rw [move N h d hdh h4]
  have hn' : (16:ℝ) ≤ N := by exact_mod_cast hn
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := by linarith
  have hn0 : (0:ℝ) < N := by linarith
  have hlog : Real.log (2*((2*N:ℕ):ℝ)/d) ≤ 2*Real.log N := by
    rw [show 2*Real.log (N:ℝ) = Real.log ((N:ℝ)^2) by rw [Real.log_pow]; norm_num]
    apply Real.log_le_log (by positivity)
    refine (div_le_self (by positivity) hd').trans ?_
    push_cast
    nlinarith
  have hpos : 0 ≤ Real.log (2*((2*N:ℕ):ℝ)/d) := by
    have h := lower hd0 (show (d:ℝ) ≤ ((2*N:ℕ):ℝ) by exact_mod_cast (show d ≤ 2*N by omega))
    linarith
  have bound (j : ℕ) (hj : j ≤ 2*N) : |M d j| ≤ 8*A*d*N*Real.log N^2 := by
    apply (mirrorBound j d).trans
    have sub : Ico 1 j ⊆ Ico 1 (2*N) := Ico_subset_Ico le_rfl hj
    refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)).trans ?_
    exact (hE (2*N) d hd (by omega)).trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hpos hlog 2) (by positivity : 0 ≤ A*d*((2*N:ℕ):ℝ))).trans_eq
        (by push_cast; ring))
  have a := abs_le.mp (bound (N+d) (by omega))
  have b := abs_le.mp (bound (N+d-h) (by omega))
  have c := abs_le.mp (bound (N+d-2*h) (by omega))
  apply abs_le.mpr
  constructor <;> linarith only [a.1,a.2,b.1,b.2,c.1,c.2]



