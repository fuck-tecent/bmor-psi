import Mathlib
namespace Wp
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
  4*2^i ≤ N ∧ L ≤ (2:ℝ)^i ∧ (2:ℝ)^i*L^2 ≤ N
private noncomputable def normM (N h n : ℕ) := M h n / ((h:ℝ)*N)
private noncomputable def freq (N h : ℕ) (u : ℝ) :=
  ((((Icc 1 h).filter fun d => u < |normM N h (N+d)|).card:ℝ) +
  (((Icc 1 h).filter fun d => u < |normM N h (N-d)|).card:ℝ)) / (h:ℝ)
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
private lemma tail (N : ℕ) (L A B : ℝ) (hN : 0 < N) (hL : 2 ≤ L)
    (hA : 0 < A) (_hB : 0 < B)
    (hd : ∀ h d : ℕ, 4*h ≤ N → 1 ≤ d → d ≤ h →
      |M h (N+d) + M h (N-d) - 2*M h N| ≤ A*d*N*L^2)
    (hb : ∀ u : ℝ, L ≤ u → (∑ i ∈ mid N L, freq N (2^i) u) ≤ B*L^2/u^2)
    (u : ℝ) (hu : L ≤ u) :
    (((mid N L).filter fun i => u+A*L < |normM N (2^i) N|).card:ℝ) ≤
      2*B*L^3/u^2 := by
  have lp : 0 < L := by linarith
  have step (h : ℕ) (hh : 4*h ≤ N) (hl : L ≤ (h:ℝ))
      (hc : u+A*L < |normM N h N|) : 1 ≤ 2*L*freq N h u := by
    have hp : 0 < (h:ℝ) := lp.trans_le hl
    have hpN : 0 < (h:ℝ)*N := by positivity
    let k := ⌊(h:ℝ)/L⌋₊
    have hk : 1 ≤ k := Nat.floor_pos.mpr ((one_le_div lp).mpr hl)
    have kh : k ≤ h := Nat.floor_le_of_le (div_le_self hp.le (by linarith))
    let P := (Icc 1 h).filter fun d => u < |normM N h (N+d)|
    let Q := (Icc 1 h).filter fun d => u < |normM N h (N-d)|
    have sub : Icc 1 k ⊆ P ∪ Q := by
      intro d hde
      obtain ⟨d1, dk⟩ := mem_Icc.mp hde
      have dh := dk.trans kh
      have dj : d ∈ Icc 1 h := mem_Icc.mpr ⟨d1, dh⟩
      simp only [P, Q, mem_union, mem_filter, dj, true_and]
      by_contra! bad
      obtain ⟨bp, bq⟩ := bad
      have dhL : (d:ℝ)*L ≤ h := (le_div_iff₀ lp).mp
        ((Nat.cast_le.mpr dk).trans (Nat.floor_le (by positivity)))
      have err : |M h (N+d) + M h (N-d) - 2*M h N| ≤ A*L*((h:ℝ)*N) := by
        refine (hd h d hh d1 dh).trans ?_
        linarith only [mul_le_mul_of_nonneg_left dhL
          (show 0 ≤ A*L*N by positivity)]
      simp only [normM, abs_div, abs_of_pos hpN] at hc bp bq
      have p' := abs_le.mp ((div_le_iff₀ hpN).mp bp)
      have q' := abs_le.mp ((div_le_iff₀ hpN).mp bq)
      have e' := abs_le.mp err
      apply (not_le.mpr ((lt_div_iff₀ hpN).mp hc))
      have hpos : 0 ≤ A*L*((h:ℝ)*N) := by positivity
      exact abs_le.mpr ⟨by linarith only [p'.1, q'.1, e'.2, hpos],
        by linarith only [p'.2, q'.2, e'.1, hpos]⟩
    have card : k ≤ P.card + Q.card := by
      simpa only [Nat.card_Icc, Nat.add_sub_cancel] using
        (card_le_card sub).trans (card_union_le P Q)
    have low : (h:ℝ)/L ≤ 2*((P.card:ℝ)+Q.card) := by
      have sk : (h:ℝ)/L < (k:ℝ)+1 := Nat.lt_floor_add_one _
      have kc : (k:ℝ) ≤ (P.card:ℝ)+Q.card := by exact_mod_cast card
      have ko : (1:ℝ) ≤ k := by exact_mod_cast hk
      linarith only [sk, kc, ko]
    change 1 ≤ 2*L*(((P.card:ℝ)+Q.card)/(h:ℝ))
    rw [← mul_div_assoc, le_div_iff₀ hp]
    linarith only [(div_le_iff₀ lp).mp low]
  let J := (mid N L).filter fun i => u+A*L < |normM N (2^i) N|
  calc
    (J.card:ℝ) = ∑ _i ∈ J, (1:ℝ) := by simp
    _ ≤ ∑ i ∈ J, 2*L*freq N (2^i) u := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨hmi, hc⟩ := mem_filter.mp hi
      obtain ⟨_, hh, hl, _⟩ := mem_filter.mp hmi
      exact step (2^i) hh (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hl) hc
    _ ≤ ∑ i ∈ mid N L, 2*L*freq N (2^i) u := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro i _ _
      unfold freq
      positivity
    _ ≤ 2*L*(B*L^2/u^2) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hb u hu) (by positivity)
    _ = 2*B*L^3/u^2 := by ring

private lemma weakSum (I : Finset ℕ) (f : ℕ → ℝ) (L A B : ℝ)
    (hl : 2 ≤ L) (ha : 0 < A) (hb : 0 < B) (hs : (I.card:ℝ) ≤ 2*L)
    (ht : ∀ u : ℝ, L ≤ u →
       (((I.filter fun i => u+A*L < f i).card:ℝ)) ≤ 2*B*L^3/u^2) :
    (∑ i ∈ I, f i) ≤ (2*(1+A)+4*B)*L^2 := by
  have lp : 0 < L := by linarith
  let t : ℕ → ℝ := fun k => (2:ℝ)^k * L
  let F : ℕ → ℝ := fun k => ∑ i ∈ I, min (f i) (t k + A*L)
  have step (k : ℕ) : F (k+1) - F k ≤ 2*B*L^2*(1/(2:ℝ))^k := by
    have ht0 : L ≤ t k := le_mul_of_one_le_left lp.le (one_le_pow₀ (by norm_num))
    have hsuc : t (k+1) = 2*t k := by unfold t; rw [pow_succ]; ring
    have hp : 0 < t k := by linarith
    let J := I.filter fun i => t k + A*L < f i
    calc
      _ ≤ ∑ i ∈ I, if t k + A*L < f i then t k else 0 := by
        unfold F
        rw [← sum_sub_distrib]
        refine sum_le_sum fun i _ => ?_
        rw [hsuc]
        split_ifs with h
        · rw [min_eq_right h.le]
          linarith [min_le_right (f i) (2*t k+A*L)]
        · rw [min_eq_left (le_of_not_gt h)]
          linarith [min_le_left (f i) (2*t k+A*L)]
      _ = (J.card : ℝ) * t k := by rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ 2*B*L^3/(t k)^2 * t k := mul_le_mul_of_nonneg_right (ht _ ht0) hp.le
      _ = _ := by
        unfold t
        rw [div_pow, one_pow]
        field_simp
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (∑ i ∈ I, |f i|) (by norm_num : (1:ℝ)<2)
  have top : F m = ∑ i ∈ I, f i := by
    refine sum_congr rfl fun i hi => min_eq_left ?_
    have q : (2:ℝ)^m ≤ t m := le_mul_of_one_le_right (by positivity) (by linarith)
    exact (le_abs_self _).trans ((single_le_sum (f := fun i => |f i|)
      (fun i _ => abs_nonneg _) hi).trans (hm.le.trans (q.trans (le_add_of_nonneg_right (by positivity)))))
  have low : F 0 ≤ 2*L*(L+A*L) := by
    calc
      _ ≤ ∑ _i ∈ I, (L+A*L) := sum_le_sum fun i _ => by
        simpa only [t, pow_zero, one_mul] using min_le_right (f i) (t 0+A*L)
      _ ≤ _ := by rw [sum_const, nsmul_eq_mul]; gcongr
  have g := sum_le_sum (s := range m) (fun i _ => step i)
  rw [sum_range_sub, top, ← mul_sum] at g
  nlinarith only [g, low, mul_le_mul_of_nonneg_left (sum_geometric_two_le m)
    (show 0 ≤ 2*B*L^2 by positivity)]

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
  let t := (inds N).filter fun i => (N:ℝ) < 2^i * L^2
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
    refine le_trans (sum_le_sum ?_) (geomLarge t N A L ha (fun _ hi => (mem_filter.mp hi).2.le))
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
    by_cases w : (N:ℝ) < 2^i*L^2
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hi,w⟩))
    have r : 4*(2:ℕ)^i ≤ N := by
      have a := le_trans (mul_le_mul_of_nonneg_left (show 4 ≤ L^2 by nlinarith) (show 0 ≤ (2:ℝ)^i by positivity)) (le_of_not_gt w)
      rw [mul_comm] at a
      exact_mod_cast a
    exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hi).1,r,le_of_not_gt h,le_of_not_gt w⟩)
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

end Wp
open Wp



theorem Conjectures.TriangleLogSaving.W06 : ((
  RiemannHypothesis →
  let z : ℕ → ℝ := fun a => ArithmeticFunction.vonMangoldt a - 1
  let D := fun h x : ℕ => ∑ a ∈ Finset.Ioc (x-h) x, z a
  let M := fun h n : ℕ => ∑ x ∈ Finset.Ico 1 n, D h x * D h (n-x)
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 16 ≤ N →
  (∀ h : ℕ, 1 ≤ h → h ≤ N →
   (∑ x ∈ Finset.Ico 1 N, (D h x)^2) ≤ C*h*N*(Real.log (2*(N:ℝ)/h))^2) ∧
  (∀ h d : ℕ, 4*h ≤ N → 1 ≤ d → d ≤ h →
   |M h (N+d) + M h (N-d) - 2*M h N| ≤ C*d*N*(Real.log N)^2)
) →
(
  RiemannHypothesis →
  let z : ℕ → ℝ := fun a => ArithmeticFunction.vonMangoldt a - 1
  let D := fun h x : ℕ => ∑ a ∈ Finset.Ioc (x-h) x, z a
  let M := fun h n : ℕ => ∑ x ∈ Finset.Ico 1 n, D h x * D h (n-x)
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 16 ≤ N →
  let L := Real.log N
  let I := (Finset.range N).filter fun i =>
    4*2^i ≤ N ∧ L ≤ (2:ℝ)^i ∧ (2:ℝ)^i*L^2 ≤ N
  let A := fun h n : ℕ => M h n / ((h:ℝ)*N)
  ∀ u : ℝ, L ≤ u →
   (∑ i ∈ I, let h := 2^i
             let J := Finset.Icc 1 h
             (((J.filter fun d => u < |A h (N+d)|).card:ℝ) +
              ((J.filter fun d => u < |A h (N-d)|).card:ℝ)) / (h:ℝ))
     ≤ C*L^2/u^2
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
  intro h₁ h₂ rh
  obtain ⟨A, hA, hD⟩ := h₁ rh
  obtain ⟨B, hB, hF⟩ := h₂ rh
  let K := 40+8*A+(2*(1+A)+4*B)/2
  have aux (N : ℕ) (hn : 16 ≤ N) : ∀ n ≤ N, |C n| ≤ A*(N:ℝ)^2 :=
    prodBound N A hn hA (hD N hn).1
  have ht (N : ℕ) (hn : 16 ≤ N) : total N ≤ K*N*(Real.log N)^2 := by
    obtain ⟨hl, hs⟩ := logSize N hn
    apply pack N A B hn hA (aux N hn)
    exact weakSum _ _ _ _ _ hl hA hB hs
      (tail N (Real.log N) A B (by omega) hl hA hB (hD N hn).2 (hF N hn))
  refine ⟨Wp.extend total K ht, Wp.extend (fun n => |S n|) (4*A+K) ?_⟩
  intro n hn
  have hlog := (logSize n hn).1
  have q := mul_le_mul_of_nonneg_left (show 1 ≤ (Real.log n)^2 by nlinarith)
    (show 0 ≤ 4*A*(n:ℝ) by positivity)
  exact (lastScale n A hn hA (aux n hn)).trans (by linarith only [ht n hn, q])
