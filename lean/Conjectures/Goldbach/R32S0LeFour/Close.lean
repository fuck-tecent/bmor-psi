import Conjectures.Goldbach.R32S0LeFour.Sound
import Conjectures.Goldbach.RhSchoenfeldPsi

namespace FourPrime

theorem prime_between_of_theta_lt {a b : ℕ} (hab : a ≤ b)
    (ht : Chebyshev.theta a < Chebyshev.theta b) :
    ∃ p : ℕ, p.Prime ∧ a < p ∧ p ≤ b := by
  by_contra hn
  push Not at hn
  have he : Nat.primesLE b = Nat.primesLE a := by
    ext p
    simp only [Nat.mem_primesLE]
    constructor
    · intro hp
      exact ⟨by have := hn p hp.2; omega, hp.2⟩
    · intro hp
      exact ⟨hp.1.trans hab, hp.2⟩
  rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log, he] at ht
  exact (lt_irrefl _ ht)

/-- General endpoint-error bridge, independent of all numerical cutoffs.
    Supply stronger endpoint and prime-power estimates to enlarge the range. -/
theorem prime_between_of_psi_bounds {a b : ℕ} {E1 E2 P : ℝ}
    (hab : a ≤ b)
    (ha : |Chebyshev.psi a - a| ≤ E1)
    (hb : |Chebyshev.psi b - b| ≤ E2)
    (hloss : Chebyshev.psi b - Chebyshev.theta b ≤ P)
    (hgap : E1 + E2 + P < (b : ℝ) - a) :
    ∃ p : ℕ, p.Prime ∧ a < p ∧ p ≤ b := by
  have hta := Chebyshev.theta_le_psi (a : ℝ)
  have hau := (abs_le.mp ha).2
  have hbl := (abs_le.mp hb).1
  apply prime_between_of_theta_lt hab
  linarith

theorem fixed_scale_weight (rh : RiemannHypothesis) {T B H Z W : ℝ}
    (hT : 50 ≤ T) (hB : T ≤ B) (hlog0 : 1 ≤ B / Real.pi)
    (hlog : Real.log (B / Real.pi) ≤ H)
    (hZ : H^2 / (2 * Real.pi) ≤ Z)
    (hbudget : (T + 1/2) * ((Z + 9/20) / T) ≤ W) :
    (T + 1/2) * SchoenfeldRH.zeroSumW B ≤ W := by
  have hsq : Real.log (B / Real.pi)^2 ≤ H^2 := by
    have := Real.log_nonneg hlog0
    gcongr
  have hd : Real.log (B / Real.pi)^2 / (2 * Real.pi) ≤ Z :=
    (div_le_div_of_nonneg_right hsq (by positivity)).trans hZ
  have hz := SchoenfeldRH.zeroSumW_le_of_RH' rh B (by linarith)
  have hw := SchoenfeldRH.zeroSumW_nonneg B
  have htw : T * SchoenfeldRH.zeroSumW B ≤ Z + 9/20 := by
    have ht := mul_le_mul_of_nonneg_right hB hw
    linarith
  have hdiv : SchoenfeldRH.zeroSumW B ≤ (Z + 9/20) / T := by
    apply (le_div_iff₀ (by linarith : 0 < T)).mpr
    nlinarith
  exact (mul_le_mul_of_nonneg_left hdiv (by linarith)).trans hbudget

/-- Uniform fixed-lambda psi error, parameterized by the endpoint, root,
    zero-sum weight, and the final arithmetic budget. -/
theorem fixed_scale_error (rh : RiemannHypothesis) {m : ℕ} {N lam R W E : ℝ}
    (hm : 2 ≤ m) (hmN : (m : ℝ) ≤ N) (hlam : 2 < lam)
    (hne : ∀ k : ℕ, lam ≠ 2 * k)
    (hroot : Real.sqrt m ≤ R) (hW : 0 ≤ W)
    (hwm : lam * SchoenfeldRH.zeroSumW (lam - 1/2) ≤ W)
    (hwp : lam * SchoenfeldRH.zeroSumW (lam + 1/2) ≤ W)
    (hbudget : N / (lam - 1) + (R+1) * W + 3 ≤ E) :
    |Chebyshev.psi m - m| ≤ E := by
  have hu := SchoenfeldRH.psi_sub_le_of_RH rh m hm lam hlam
  have hl := SchoenfeldRH.sub_psi_le_of_RH rh m hm lam hlam hne
  have htu := mul_le_mul_of_nonneg_left hwm (Real.sqrt_nonneg (m : ℝ))
  have htl := mul_le_mul_of_nonneg_left hwp (by positivity : 0 ≤ Real.sqrt m + 1)
  have hd : (m : ℝ) / (lam - 1) ≤ N / (lam - 1) :=
    div_le_div_of_nonneg_right hmN (by linarith)
  have hd' : (m : ℝ) / (lam + 1) ≤ N / (lam - 1) := by
    calc
      _ ≤ (m : ℝ) / (lam - 1) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg m) (by linarith) (by linarith)
      _ ≤ _ := hd
  have hr := mul_le_mul_of_nonneg_right hroot hW
  have hr' := mul_le_mul_of_nonneg_right (show Real.sqrt m + 1 ≤ R+1 by linarith) hW
  apply abs_le.mpr
  constructor <;> nlinarith

/-- A parameterized Costa-Pereira prime-power loss estimate. -/
theorem prime_power_loss_of_roots {x R2 R3 R5 P : ℝ}
    (hx : 0 ≤ x) (h2 : 0 ≤ R2) (h3 : 0 ≤ R3) (h5 : 0 ≤ R5)
    (hb2 : x ≤ R2^2) (hb3 : x ≤ R3^3) (hb5 : x ≤ R5^5)
    (hbudget : 5.4 * (R2+R3+R5) ≤ P) :
    Chebyshev.psi x - Chebyshev.theta x ≤ P := by
  have hc : Real.log 4 + 4 ≤ (5.4 : ℝ) := by
    have hh := Real.log_two_lt_d9
    have he : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
      norm_num
    linarith
  have hb (j : ℕ) (hj : 0 < j) (v : ℝ) (hv : 0 ≤ v) (hvx : x ≤ v^j) :
      Chebyshev.psi (x ^ (j : ℝ)⁻¹) ≤ 5.4 * v := by
    have hr : x ^ (j : ℝ)⁻¹ ≤ v := by
      apply (Real.rpow_inv_le_iff_of_pos hx hv (by exact_mod_cast hj)).mpr
      simpa only [Real.rpow_natCast] using hvx
    calc
      _ ≤ (Real.log 4 + 4) * x ^ (j : ℝ)⁻¹ :=
        Chebyshev.psi_le_const_mul_self (Real.rpow_nonneg hx _)
      _ ≤ _ := by gcongr
  have hp2 := hb 2 (by decide) R2 h2 hb2
  have hp3 := hb 3 (by decide) R3 h3 hb3
  have hp5 := hb 5 (by decide) R5 h5 hb5
  have hs := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  norm_num at hp2 hp3 hp5
  linarith

/-- Combine uniform psi and prime-power budgets into a natural prime window. -/
theorem prime_window_of_fixed_error {N L B : ℕ} {E P : ℝ}
    (herr : ∀ m : ℕ, 2 ≤ m → m ≤ N → |Chebyshev.psi m - m| ≤ E)
    (hloss : ∀ x : ℝ, 0 ≤ x → x ≤ N → Chebyshev.psi x - Chebyshev.theta x ≤ P)
    (hB : 4 ≤ B) (hL : B + 3 ≤ L)
    (hbudget : 2*E + P < (B : ℝ) - 4)
    {n : ℕ} (hn : L < n) (hu : n ≤ N) :
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p+4 ≤ n ∧ n ≤ p+B := by
  let a := n - B
  let b := n - 4
  have ha : 3 ≤ a := by dsimp [a]; omega
  have hab : a ≤ b := by dsimp [a,b]; omega
  have hb : b ≤ N := by dsimp [b]; omega
  have hgap : E + E + P < (b : ℝ) - a := by
    have he : (a : ℝ) + ((B : ℝ) - 4) = b := by
      exact_mod_cast (show a + (B-4) = b by dsimp [a,b]; omega)
    linarith
  obtain ⟨p,hp,hpa,hpb⟩ := prime_between_of_psi_bounds hab
    (herr a (by omega) (hab.trans hb)) (herr b (by omega) hb)
    (hloss b (by positivity) (by exact_mod_cast hb)) hgap
  exact ⟨p,hp,by omega,by dsimp [b] at hpb; omega,by dsimp [a] at hpa; omega⟩

private theorem weight_handoff (rh : RiemannHypothesis) {B : ℝ}
    (hB : 730000000 ≤ B) (hB' : B ≤ 730000001) :
    730000000.5 * SchoenfeldRH.zeroSumW B ≤ 59.8 := by
  have hpi := Real.pi_pos
  have h0 : 1 ≤ B / Real.pi := (one_le_div hpi).mpr (by linarith [Real.pi_lt_d2])
  have hv : B / Real.pi ≤ 2^27 * (101/100)^56 := by
    apply (div_le_iff₀ hpi).mpr
    linarith [Real.pi_gt_d2]
  have hl := Real.log_le_log (by linarith : 0 < B / Real.pi) hv
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hl
  have hstep := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 101/100)
  norm_num at hl
  have hlog : Real.log (B / Real.pi) ≤ 19.3 := by linarith [Real.log_two_lt_d9]
  have hZ : (19.3 : ℝ)^2 / (2 * Real.pi) ≤ 59.32 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
    nlinarith [Real.pi_gt_d2]
  have hw := fixed_scale_weight rh (T := 730000000) (H := 19.3) (Z := 59.32) (W := 59.8)
    (by norm_num) hB h0 hlog hZ (by norm_num)
  norm_num at hw ⊢
  exact hw

private theorem handoff_error (rh : RiemannHypothesis) {m : ℕ} (hm : 2 ≤ m)
    (hu : m ≤ 20000000000000000000) : |Chebyshev.psi m - m| ≤ 295000000000 := by
  have huR : (m : ℝ) ≤ 20000000000000000000 := by exact_mod_cast hu
  have hr : Real.sqrt m ≤ 4473000000 := by
    rw [Real.sqrt_le_iff]
    constructor <;> norm_num
    linarith
  have hne : ∀ k : ℕ, (730000000.5 : ℝ) ≠ 2*k := by
    intro k he
    have hh : (1460000001 : ℝ) = 4*k := by linarith
    have hhN : 1460000001 = 4*k := by exact_mod_cast hh
    omega
  exact fixed_scale_error rh (N := 20000000000000000000) (lam := 730000000.5)
    (R := 4473000000) (W := 59.8) hm huR (by norm_num) hne hr (by norm_num)
    (weight_handoff rh (by norm_num) (by norm_num))
    (weight_handoff rh (by norm_num) (by norm_num)) (by norm_num)

theorem handoff_window (rh : RiemannHypothesis) {n : ℕ}
    (hl : 625000000003 < n) (hu : n ≤ 20000000000000000000) :
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p+4 ≤ n ∧ n ≤ p+625000000000 := by
  apply prime_window_of_fixed_error (E := 295000000000) (P := 25000000000)
    (fun m hm hu => handoff_error rh hm hu) ?_ (by norm_num) (by norm_num) (by norm_num) hl hu
  intro x hx hux
  norm_num at hux
  apply prime_power_loss_of_roots (R2 := 4473000000) (R3 := 3000000) (R5 := 10000)
    hx (by norm_num) (by norm_num) (by norm_num)
  all_goals norm_num
  all_goals linarith

theorem four_add_three {m : ℕ} (ho : Odd m) (hm : Four m) : Four (m+3) := by
  obtain ⟨l,hl,hp,hs⟩ := hm
  by_cases h : l.length < 4
  · refine ⟨3 :: l, by simp only [List.length_cons]; omega, ?_, ?_⟩
    · intro p hmem
      rcases List.mem_cons.mp hmem with he | he
      · exact .inr (he.symm ▸ Nat.prime_three)
      · exact hp p he
    · rw [List.sum_cons, hs, Nat.add_comm]
  have hall (xs : List ℕ) (hx : ∀ a ∈ xs, Odd a) : xs.sum % 2 = xs.length % 2 := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      have ha := Nat.odd_iff.mp (hx a List.mem_cons_self)
      have ht := ih (fun b hb => hx b (List.mem_cons_of_mem a hb))
      rw [List.sum_cons, List.length_cons]
      omega
  have hex : ∃ a ∈ l, a = 0 ∨ a = 2 := by
    by_contra hn
    have hh := hall l (by
      intro a ha
      rcases hp a ha with hz | hpr
      · exact (hn ⟨a,ha,.inl hz⟩).elim
      · exact hpr.odd_of_ne_two (fun he => hn ⟨a,ha,.inr he⟩))
    rw [hs] at hh
    rw [Nat.odd_iff] at ho
    omega
  obtain ⟨a,ha,he⟩ := hex
  obtain ⟨u,v,huv⟩ := List.append_of_mem ha
  subst l
  refine ⟨u ++ (a+3) :: v, ?_, ?_, ?_⟩
  · simpa only [List.length_append, List.length_cons] using hl
  · intro p hmem
    simp only [List.mem_append, List.mem_cons] at hmem
    rcases hmem with hu | heq | hv
    · exact hp p (List.mem_append_left _ hu)
    · subst p
      right
      rcases he with rfl | rfl <;> decide
    · exact hp p (List.mem_append_right _ (List.mem_cons_of_mem _ hv))
  · simp only [List.sum_append, List.sum_cons] at hs ⊢
    omega

theorem four_of_pair_choice {n p : ℕ} (hp : p.Prime)
    (ha : p + 4 ≤ n) (pairs : Pair (n-p) ∨ Pair (n-p-2)) : Four n := by
  rcases pairs with ⟨q,r,hq,hr,he⟩ | ⟨q,r,hq,hr,he⟩
  · exact of_triple_add (t := 0) (.inl rfl) (by omega) ⟨p,q,r,hp,hq,hr,by omega⟩
  · exact of_triple_add (.inr Nat.prime_two) (by omega) ⟨p,q,r,hp,hq,hr,by omega⟩


theorem close_with_bounds (rh : RiemannHypothesis)
    (adj : ∀ e : ℕ, Even e → 4 ≤ e → e ≤ 625000000000 → Pair e ∨ Pair (e-2))
    (tail : ∀ n : ℕ, 20000000000000000000 ≤ n → Odd n → Triple n) :
    ∀ n : ℕ, 2 ≤ n → ∃ l : List ℕ, l.length ≤ 4 ∧
      (∀ p ∈ l, p = 0 ∨ p.Prime) ∧ l.sum = n := by
  have oddFour (n : ℕ) (hn : 2 ≤ n) (ho : Odd n) : Four n := by
    by_cases hs : n ≤ 9
    · exact small hn hs
    by_cases ht : 20000000000000000000 ≤ n
    · exact of_triple_add (t := 0) (.inl rfl) (by omega) (tail n ht ho)
    have hw : ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p+4 ≤ n ∧ n ≤ p+625000000000 := by
      rcases le_or_gt n 625000000003 with hl | hl
      · exact ⟨3, Nat.prime_three, by decide, by omega, by omega⟩
      · exact handoff_window rh hl (by omega)
    obtain ⟨p,hp,h2,ha,hb⟩ := hw
    have he := Nat.Odd.sub_odd ho (hp.odd_of_ne_two (by omega))
    exact four_of_pair_choice hp ha (adj _ he (by omega) (by omega))
  intro n hn
  by_cases hs : n ≤ 9
  · exact small hn hs
  rcases Nat.even_or_odd n with he | ho
  · have ho : Odd (n-3) := by rw [Nat.even_iff] at he; rw [Nat.odd_iff]; omega
    have hf := four_add_three ho (oddFour (n-3) (by omega) ho)
    rw [Nat.sub_add_cancel (by omega : 3 ≤ n)] at hf
    exact hf
  · exact oddFour n hn ho

end FourPrime
