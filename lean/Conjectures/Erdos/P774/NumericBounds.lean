import Mathlib

namespace Conjectures.Erdos.P774

private theorem choose_mul_pow_le (N s : ℕ) (cap : ℝ) (hc : 0 ≤ cap) :
    (N.choose s : ℝ) * cap ^ s ≤ (N : ℝ) ^ s * Real.exp cap := by
  have hf : 0 < (s.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos s
  have hd := Nat.descFactorial_le_pow N s
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hd
  calc
    _ = ((s.factorial : ℝ) * N.choose s) * (cap ^ s / s.factorial) := by field_simp
    _ ≤ _ := mul_le_mul (by exact_mod_cast hd) (Real.pow_div_factorial_le_exp cap hc s)
      (by positivity) (by positivity)

theorem choose_le_exp_pow (N s : ℕ) (hs : 1 ≤ s) (hsN : s ≤ N) :
    (Nat.choose N s : ℝ) ≤ (Real.exp 1 * (N : ℝ) / (s : ℝ)) ^ s := by
  clear hsN
  have hspos : (0 : ℝ) < s := by exact_mod_cast hs
  rw [div_pow, le_div_iff₀ (by positivity), mul_pow, ← Real.exp_nat_mul, mul_one,
    mul_comm (Real.exp _)]
  exact choose_mul_pow_le N s s hspos.le

def intBall (a B : ℕ) : Finset (Fin a → ℤ) :=
  (Fintype.piFinset (fun _ : Fin a => Finset.Icc (-(B : ℤ)) (B : ℤ))).filter
    (fun q => (∑ k : Fin a, (q k).natAbs) ≤ B)

theorem mem_intBall_iff (a B : ℕ) (q : Fin a → ℤ) :
    q ∈ intBall a B ↔ (∑ k : Fin a, (q k).natAbs) ≤ B := by
  rw [intBall, Finset.mem_filter, Fintype.mem_piFinset, and_iff_right_of_imp]
  intro hsum idx
  have hcoord : (q idx).natAbs ≤ B := le_trans
    (Finset.single_le_sum (f := fun k => (q k).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ idx)) hsum
  rw [Finset.mem_Icc]
  omega

theorem card_intBall_le (a B : ℕ) : (intBall a B).card ≤ Nat.choose (2 * a + B) B := by
  let encode : (Fin a → ℤ) → Option (Fin a ⊕ Fin a) → ℕ := fun q slot =>
    match slot with
    | none => B - ∑ k, (q k).natAbs
    | some (.inl k) => (q k).toNat
    | some (.inr k) => (-q k).toNat
  have mass (q : ↥(intBall a B)) : ∑ idx, encode q.val idx = B := by
    rw [Fintype.sum_option, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    change B - (∑ k, (q.val k).natAbs) + (∑ k, ((q.val k).toNat + (-q.val k).toNat)) = B
    simp only [show ∀ z : ℤ, z.toNat + (-z).toNat = z.natAbs from by intro z; omega]
    exact Nat.sub_add_cancel ((mem_intBall_iff a B q.val).mp q.property)
  let pack := (Sym.equivNatSumOfFintype (Option (Fin a ⊕ Fin a)) B).symm
  let code : ↥(intBall a B) → Sym (Option (Fin a ⊕ Fin a)) B :=
    fun q => pack ⟨encode q.val, mass q⟩
  have hinj : Function.Injective code := by
    intro left right heq
    have he : encode left.val = encode right.val := congrArg Subtype.val (pack.injective heq)
    apply Subtype.ext
    funext idx
    have hp : (left.val idx).toNat = (right.val idx).toNat := congrFun he (some (.inl idx))
    have hn : (-left.val idx).toNat = (-right.val idx).toNat := congrFun he (some (.inr idx))
    omega
  calc
    _ = Fintype.card ↥(intBall a B) := by simp
    _ ≤ Fintype.card (Sym (Option (Fin a ⊕ Fin a)) B) := Fintype.card_le_of_injective code hinj
    _ = _ := by
      rw [Sym.card_sym_eq_choose, Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
      congr 1
      omega

private theorem log_choose_budget (extra slots : ℕ) (size cap : ℝ)
    (hsize : 0 < size) (hc : 0 < cap) (he : (extra : ℝ) ≤ size) (hs : (slots : ℝ) ≤ cap) :
    Real.log ((extra + slots).choose slots : ℝ) ≤ cap * (1 + Real.log (1 + size / cap)) := by
  have hbase : 1 ≤ 1 + size / cap := le_add_of_nonneg_right (by positivity)
  have hchoose : 0 < ((extra + slots).choose slots : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_left slots extra)
  have hbound : ((extra + slots).choose slots : ℝ) ≤ Real.exp cap * (1 + size / cap) ^ slots := by
    apply (mul_le_mul_iff_left₀ (pow_pos hc slots)).mp
    refine (choose_mul_pow_le (extra + slots) slots cap hc.le).trans ?_
    rw [mul_assoc, ← mul_pow, mul_comm _ (Real.exp _), add_mul, one_mul,
      div_mul_cancel₀ _ hc.ne', Nat.cast_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by linarith only [he, hs]) _) (Real.exp_pos _).le
  have hlog := Real.log_le_log hchoose hbound
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow] at hlog
  rw [mul_add, mul_one]
  exact hlog.trans (add_le_add_right (mul_le_mul_of_nonneg_right hs (Real.log_nonneg hbase)) _)

theorem log_choose_le_left (a B_nat : ℕ) (D B : ℝ) (hD : 0 < D) (hB : 0 < B)
    (ha : (2 * a : ℝ) ≤ D) (hBn : (B_nat : ℝ) ≤ B) :
    Real.log (Nat.choose (2 * a + B_nat) B_nat : ℝ) ≤ B * (1 + Real.log (1 + D / B)) := by
  exact log_choose_budget (2 * a) B_nat D B hD hB (by simpa using ha) hBn

theorem log_choose_le_right (a B_nat : ℕ) (D B : ℝ) (hD : 0 < D) (hB : 0 < B)
    (ha : (2 * a : ℝ) ≤ D) (hBn : (B_nat : ℝ) ≤ B) :
    Real.log (Nat.choose (2 * a + B_nat) B_nat : ℝ) ≤ D * (1 + Real.log (1 + B / D)) := by
  rw [← Nat.choose_symm_add, Nat.add_comm (2 * a)]
  exact log_choose_budget B_nat (2 * a) B D hB hD hBn (by simpa using ha)

private theorem message_log_factor (base : ℝ) (hb : 8 ≤ base) :
    1 + Real.log (1 + 4 * base ^ 2) + Real.log (2 * base) ≤ base ^ 2 := by
  have hp : 0 < base := by linarith
  have hlog := Real.log_le_log (by positivity : 0 < 1 + 4 * base ^ 2)
    (show 1 + 4 * base ^ 2 ≤ 5 * base ^ 2 by nlinarith)
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog
  rw [Real.log_mul (by norm_num) hp.ne']
  norm_num at hlog
  nlinarith [Real.log_le_sub_one_of_pos hp, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5),
    Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem message_count_bound (m u v : ℕ) (hm : 32 ≤ m) (hv : 1 ≤ v) (huv : u ≤ 2 * v) :
    let b := 2 ^ m
    let r := b ^ 4
    let M := b ^ 2 * v
    (Nat.choose (2 * r * u + M) M : ℝ) * (2 * (b : ℝ)) ^ M ≤ Real.exp ((r : ℝ) * (v : ℝ)) := by
  intro b r M
  have hb : (8 : ℝ) ≤ b := by
    change (8 : ℝ) ≤ ((2 ^ m : ℕ) : ℝ)
    push_cast
    exact le_trans (by norm_num : (8 : ℝ) ≤ 2 ^ 3) (pow_le_pow_right₀ (by norm_num) (by omega))
  have hbp : (0 : ℝ) < b := by linarith
  have hM : (0 : ℝ) < M := by unfold M; positivity
  have hsize : ((2 * r * u : ℕ) : ℝ) ≤ 4 * (b : ℝ) ^ 2 * M := by
    have hu : (u : ℝ) ≤ 2 * (v : ℝ) := by exact_mod_cast huv
    unfold M r
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2 * (b : ℝ) ^ 4)]
  have hc : (0 : ℝ) < (Nat.choose (2 * r * u + M) M : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_left M (2 * r * u))
  have hl := log_choose_budget (2 * r * u) M (4 * (b : ℝ) ^ 2 * M) M (by positivity) hM hsize le_rfl
  rw [mul_div_cancel_right₀ _ hM.ne'] at hl
  apply (Real.log_le_iff_le_exp (by positivity)).mp
  rw [Real.log_mul hc.ne' (by positivity), Real.log_pow]
  calc
    _ ≤ (M : ℝ) * (1 + Real.log (1 + 4 * (b : ℝ) ^ 2) + Real.log (2 * (b : ℝ))) := by
      rw [mul_add _ (1 + _)]
      exact add_le_add_left hl _
    _ ≤ (M : ℝ) * (b : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (message_log_factor b hb) hM.le
    _ = _ := by unfold M r; push_cast; ring

private theorem finite_tail_bound (weight cost : ℕ → ℝ) (lo : ℕ) (terms : Finset ℕ)
    (hterms : ∀ idx ∈ terms, lo ≤ idx) (hcost : ∀ idx, 0 ≤ cost idx)
    (hweight : ∀ idx, 0 ≤ weight idx)
    (hstep : ∀ idx, weight idx ≤ cost idx - cost (idx + 1)) :
    ∑ idx ∈ terms, weight idx ≤ cost lo := by
  let hi := lo + terms.sup id + 1
  have hle : lo ≤ hi := by unfold hi; omega
  have hsub : terms ⊆ Finset.Ico lo hi := by
    intro idx hidx
    have hb : idx ≤ terms.sup id := Finset.le_sup (f := id) hidx
    exact Finset.mem_Ico.mpr ⟨hterms idx hidx, by unfold hi; omega⟩
  calc
    _ ≤ ∑ idx ∈ Finset.Ico lo hi, weight idx :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun idx _ _ => hweight idx)
    _ ≤ ∑ idx ∈ Finset.Ico lo hi, (cost idx - cost (idx + 1)) :=
      Finset.sum_le_sum fun idx _ => hstep idx
    _ = cost lo - cost hi := by
      rw [← neg_sub (cost hi), ← Finset.sum_Ico_sub cost hle, ← Finset.sum_neg_distrib]
      simp only [neg_sub]
    _ ≤ cost lo := sub_le_self _ (hcost hi)

private theorem log_dyadic_le (power : ℕ) :
    Real.log (1 + (2 : ℝ) ^ power) ≤ (power : ℝ) + 1 := by
  have hpow : (1 : ℝ) ≤ 2 ^ power := one_le_pow₀ (by norm_num)
  have hstep : 1 + (2 : ℝ) ^ power ≤ 2 ^ (power + 1) := by rw [pow_succ]; linarith
  refine (Real.log_le_log (by positivity) hstep).trans ?_
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one]
  exact mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])

private theorem hidden_tail_le (v : ℕ) (lo : ℕ) (terms : Finset ℕ)
    (hterms : ∀ d ∈ terms, lo ≤ d) :
    (∑ d ∈ terms, (4 * (v : ℝ) / (2 : ℝ) ^ d) * (1 + Real.log (1 + (2 : ℝ) ^ (2 * d)))) ≤
      16 * (v : ℝ) * ((lo : ℝ) + 2) / 2 ^ lo := by
  apply finite_tail_bound _ (fun idx => 16 * (v : ℝ) * ((idx : ℝ) + 2) / 2 ^ idx) lo terms hterms
  · intro idx; positivity
  · intro idx
    exact mul_nonneg (by positivity) (add_nonneg zero_le_one
      (Real.log_nonneg (le_add_of_nonneg_right (by positivity))))
  · intro idx
    have hl := log_dyadic_le (2 * idx)
    push_cast at hl
    refine (mul_le_mul_of_nonneg_left (add_le_add_right hl 1)
      (by positivity : 0 ≤ 4 * (v : ℝ) / 2 ^ idx)).trans ?_
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    apply le_of_eq
    ring

private theorem dyadic_growth (m : ℕ) (hm : 32 ≤ m) : 100 * ((m : ℝ) + 1) ≤ (2 : ℝ) ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ idx _ ih => rw [pow_succ, Nat.cast_succ]; linarith [Nat.cast_nonneg (α := ℝ) idx]

theorem hidden_sums_log_bound (m v : ℕ) (hm : 32 ≤ m) (hv : 1 ≤ v)
    (S_minus S_plus : Finset ℕ) (hSm : ∀ d ∈ S_minus, 2 * m ≤ d)
    (hSp : ∀ d ∈ S_plus, 2 * m ≤ d) :
    let b : ℝ := (2 : ℝ) ^ m
    (4 * (v : ℝ) / b ^ 2) * (1 + Real.log (1 + b ^ 2)) +
      (∑ d ∈ S_minus, (4 * (v : ℝ) / (2 : ℝ) ^ d) * (1 + Real.log (1 + (2 : ℝ) ^ (2 * d)))) +
      (∑ d ∈ S_plus, (4 * (v : ℝ) / (2 : ℝ) ^ d) * (1 + Real.log (1 + (2 : ℝ) ^ (2 * d)))) ≤
        (v : ℝ) / b := by
  intro b
  have hb : 0 < b := by unfold b; positivity
  have hl : Real.log (1 + b ^ 2) ≤ (m : ℝ) * 2 + 1 := by
    unfold b
    rw [← pow_mul]
    simpa using log_dyadic_le (m * 2)
  have hc := mul_le_mul_of_nonneg_left (add_le_add_right hl 1)
    (by positivity : 0 ≤ 4 * (v : ℝ) / b ^ 2)
  have hpow : (2 : ℝ) ^ (2 * m) = b ^ 2 := by rw [Nat.mul_comm, pow_mul]
  have ht := add_le_add (add_le_add hc (hidden_tail_le v _ _ hSm)) (hidden_tail_le v _ _ hSp)
  rw [hpow] at ht
  refine ht.trans ?_
  push_cast
  have hg : 72 * ((m : ℝ) + 1) ≤ b := by
    have hg' : 100 * ((m : ℝ) + 1) ≤ b := dyadic_growth m hm
    linarith [Nat.cast_nonneg (α := ℝ) m]
  field_simp
  linarith only [hg]

private theorem event_exponent_le (δ trials width count : ℝ) (m : ℕ)
    (hmass : 32 ≤ δ * (m : ℝ)) (ht : 0 ≤ trials) (hc : 0 ≤ count) (hw : width ≤ 2 * count) :
    trials * count + 2 * trials * width * Real.log 3 + 2 * trials * count +
      Real.log ((2 : ℝ) ^ m) * (-(δ * trials * count / 2)) ≤ -3 * trials * count := by
  have hcomp := Real.log_le_log (by norm_num : (0 : ℝ) < 3 ^ 4)
    (by norm_num : (3 : ℝ) ^ 4 ≤ 2 ^ 7)
  rw [Real.log_pow, Real.log_pow] at hcomp
  norm_num at hcomp
  have htwo : (2 : ℝ) / 3 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hcoeff : 3 + 4 * Real.log 3 - δ * (m : ℝ) * Real.log 2 / 2 ≤ -3 := by
    linarith only [hcomp, htwo, mul_le_mul_of_nonneg_right hmass
      (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]
  have hwidth := mul_le_mul_of_nonneg_left hw
    (mul_nonneg ht (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)))
  rw [Real.log_pow]
  linarith only [hwidth, mul_le_mul_of_nonneg_right hcoeff (mul_nonneg ht hc)]

theorem event_prob_bound (δ : ℝ) (m u v : ℕ) (hδ0 : 0 < δ) (hm : 32 ≤ m)
    (hδm : 32 ≤ δ * (m : ℝ)) (hv : 1 ≤ v) (huv : u ≤ 2 * v) :
    let b : ℝ := (2 : ℝ) ^ m
    let r : ℕ := (2 ^ m) ^ 4
    Real.exp ((r : ℝ) * (v : ℝ)) * (3 : ℝ) ^ (2 * r * u) *
      (Real.exp ((v : ℝ) / b)) ^ (2 * r * (2 ^ m)) * b ^ (-(δ * (r : ℝ) * (v : ℝ) / 2)) ≤
      Real.exp (-(3 : ℝ) * (r : ℝ) * (v : ℝ)) := by
  intro b r
  clear hδ0 hm
  have hb : 0 < b := by unfold b; positivity
  have hthree : (3 : ℝ) ^ (2 * r * u) = Real.exp ((2 * r * u : ℕ) * Real.log 3) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have htarget : Real.exp ((v : ℝ) / b) ^ (2 * r * (2 ^ m)) = Real.exp (2 * (r : ℝ) * v) := by
    rw [← Real.exp_nat_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
    change Real.exp (2 * (r : ℝ) * b * ((v : ℝ) / b)) = _
    rw [mul_assoc, mul_div_cancel₀ _ hb.ne']
  rw [hthree, htarget, Real.rpow_def_of_pos hb, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_exp, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
  exact event_exponent_le δ r u v m hδm (by positivity) (by positivity) (by exact_mod_cast huv)

private theorem nat_le_dyadic (idx : ℕ) : idx ≤ 2 ^ idx := by
  induction idx with
  | zero => simp
  | succ idx ih =>
    rw [pow_succ]
    have : 0 < 2 ^ idx := by positivity
    omega

private theorem overflow_term_le (r idx : ℕ) (hr : 2 ≤ r) :
    (6 : ℝ) * (idx : ℝ) ^ 2 * Real.exp (-(3 : ℝ) * r * idx) ≤ 6 * (1 / 16 : ℝ) ^ idx := by
  have hidx : (idx : ℝ) ≤ (2 : ℝ) ^ idx := by exact_mod_cast nat_le_dyadic idx
  have hs : (idx : ℝ) ^ 2 ≤ 4 ^ idx := by
    refine (pow_le_pow_left₀ (by positivity) hidx 2).trans_eq ?_
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  have hlarge : (64 : ℝ) ≤ Real.exp 6 := by
    have hex := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
      (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) ≤ Real.exp 1) 6
    rw [← Real.exp_nat_mul] at hex
    norm_num at hex
    exact hex
  have hexp : Real.exp (-(3 : ℝ) * r * idx) ≤ (1 / 64 : ℝ) ^ idx := by
    have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
    calc
      _ ≤ Real.exp ((idx : ℝ) * (-6)) := Real.exp_le_exp.mpr (by
        nlinarith [mul_le_mul_of_nonneg_right hr' (Nat.cast_nonneg (α := ℝ) idx)])
      _ ≤ _ := by
        rw [Real.exp_nat_mul, Real.exp_neg, ← one_div (Real.exp 6)]
        exact pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (by norm_num) hlarge) idx
  calc
    _ ≤ 6 * (4 : ℝ) ^ idx * (1 / 64 : ℝ) ^ idx := by gcongr
    _ = _ := by rw [mul_assoc, ← mul_pow]; norm_num

theorem total_overflow_lt_one (r n : ℕ) (hr : 2 ≤ r) :
    ∑ v ∈ Finset.Icc 1 n, (6 : ℝ) * (v : ℝ) ^ 2 * Real.exp (-(3 : ℝ) * (r : ℝ) * (v : ℝ)) < 1 := by
  refine lt_of_le_of_lt (finite_tail_bound _ (fun idx => 12 * (1 / 16 : ℝ) ^ idx) 1
    (Finset.Icc 1 n) (fun _ hidx => (Finset.mem_Icc.mp hidx).1) (by intro idx; positivity)
    (by intro idx; positivity) ?_) (by norm_num)
  intro idx
  refine (overflow_term_le r idx hr).trans ?_
  rw [pow_succ]
  linarith [show 0 ≤ (1 / 16 : ℝ) ^ idx by positivity]

theorem count_valid_i_le (n L v : ℕ) (hn : 1 ≤ n) (hL : 2 ^ (L - 1) ≤ n) (hv : 1 ≤ v) :
    (Finset.univ.filter (fun i : Fin L => n < 2 ^ (i.val + 1) * v)).card ≤ 3 * v := by
  clear hn
  refine le_trans (Finset.card_le_card_of_injOn (fun idx : Fin L => L - (idx.val + 1))
    (t := Finset.range (3 * v)) ?_ ?_) (Finset.card_range _).le
  · intro idx hidx
    have hlt := (Finset.mem_filter.mp hidx).2
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hnot
    change ¬ L - (idx.val + 1) < 3 * v at hnot
    have hsum : idx.val + 1 + v ≤ L - 1 := by omega
    apply (not_le_of_gt hlt)
    calc
      _ ≤ 2 ^ (idx.val + 1) * 2 ^ v := Nat.mul_le_mul_left _ (nat_le_dyadic v)
      _ = 2 ^ (idx.val + 1 + v) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (L - 1) := pow_le_pow_right₀ (by norm_num) hsum
      _ ≤ n := hL
  · intro left _ right _ heq
    apply Fin.ext
    change L - (left.val + 1) = L - (right.val + 1) at heq
    omega

end Conjectures.Erdos.P774
