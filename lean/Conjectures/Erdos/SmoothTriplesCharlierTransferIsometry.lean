import Mathlib

theorem Conjectures.Erdos.SmoothTriplesCharlierTransferIsometry : (by
  classical
  exact
    let ψ := fun (μ : ℝ) (n k : ℕ) =>
      Real.sqrt ((n.factorial : ℝ) / μ ^ n) *
        ∑ i ∈ Finset.range (n + 1), (k.choose i : ℝ) * (-μ) ^ (n-i) / ((n-i).factorial : ℝ)
    let w := fun (μ : ℝ) (k : ℕ) => Real.exp (-μ) * μ ^ k / (k.factorial : ℝ)
    ∀ (V r : ℝ), 0 < V → 0 < r → ∀ (N : ℕ) (a : ℕ → ℝ),
      let b := fun j : ℕ => ∑ k ∈ Finset.range (N+1), (k.choose j : ℝ) * a k
      let c := fun n : ℕ => Real.exp (-r*V) *
        ∑ k ∈ Finset.range (N+1), a k * (1+r)^k * ψ ((1+r)*V) n k
      HasSum (fun n : ℕ => (c n)^2)
        (∑ k ∈ Finset.range (N+1), w ((1+r)*V) k * (a k / w V k)^2) ∧
      HasSum (fun n : ℕ => (r/(1+r))^n * (c n)^2)
        (∑ j ∈ Finset.range (N+1), (Real.exp (-r*V) * r^j * b j)^2 / w (r*V) j)) := by
  classical
  dsimp only
  intro V r hV hr N a
  let x := (1+r)*V
  have hx : 0 < x := by unfold x; positivity
  let E (n : ℕ) := (-x)^n / (n.factorial : ℝ)
  let F (k n : ℕ) := ∑ i ∈ Finset.range (n+1), (k.choose i : ℝ) * E (n-i)
  have fzero (k : ℕ) : F k 0 = 1 := by simp [F, E]
  have fbase (n : ℕ) : F 0 n = E n := by
    unfold F
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos n))]
    · simp
    · intro i _ hi
      rw [Nat.choose_eq_zero_of_lt (by omega : 0 < i)]
      simp
  have fs (k n : ℕ) : F (k+1) (n+1) = F k (n+1) + F k n := by
    unfold F
    conv_lhs => rw [Finset.sum_range_succ']
    conv_rhs => lhs; rw [Finset.sum_range_succ']
    simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, Nat.succ_sub_succ_eq_sub,
      Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, Finset.sum_add_distrib]
    ring
  have fd (k n : ℕ) : ((n:ℝ)+1) * F k (n+1) =
      -x * F k n + (k:ℝ) * F (k-1) n := by
    induction k generalizing n with
    | zero =>
      rw [fbase, fbase]
      have hn : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
      simp only [E, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
        Nat.cast_zero, zero_mul, add_zero, pow_succ]
      field_simp
    | succ k ih =>
      rw [fs, mul_add, ih, Nat.succ_sub_one, Nat.cast_succ]
      cases n with
      | zero => simp only [fzero]; ring
      | succ n =>
        rw [fs k n, Nat.cast_succ]
        have ht := ih n
        cases k with
        | zero =>
          simp only [Nat.cast_zero, zero_mul, add_zero] at ht ⊢
          linear_combination ht
        | succ k =>
          simp only [Nat.succ_sub_one, fs k n] at ht ⊢
          linear_combination ht
  let P (u : ℝ) (k j : ℕ) := (k.choose j : ℝ) * u^(k-j)
  have pz (u : ℝ) (k j : ℕ) (h : k < j) : P u k j = 0 := by
    simp [P, Nat.choose_eq_zero_of_lt h]
  have ps (u : ℝ) (k j : ℕ) :
      P u (k+1) (j+1) = u * P u k (j+1) + P u k j := by
    unfold P
    rw [Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ_eq_sub]
    by_cases h : j < k
    · rw [show k-j = k-(j+1)+1 by omega, pow_succ]
      ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : k < j+1)]
      simp
  have pd (u : ℝ) (k j : ℕ) :
      ((j:ℝ)+1) * P u k (j+1) = (k:ℝ) * P u (k-1) j := by
    induction k generalizing j with
    | zero => simp [pz u 0 (j+1) (by omega)]
    | succ k ih =>
      rw [ps, Nat.succ_sub_one, Nat.cast_succ]
      have ht := ih j
      cases j with
      | zero =>
        cases k with
        | zero => simp [P]
        | succ k =>
          simp only [Nat.succ_sub_one, Nat.cast_zero, zero_add, one_mul] at ht ⊢
          rw [ht]
          simp only [P, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, pow_succ]
          ring
      | succ j =>
        have hb := ih j
        cases k with
        | zero => simp [pz u 0 (j+1) (by omega), pz u 0 (j+1+1) (by omega)]
        | succ k =>
          simp only [Nat.succ_sub_one, Nat.cast_succ] at ht hb ⊢
          linear_combination u * ht + hb - ((k:ℝ)+1) * ps u k j
  let S := Finset.range (N+1)
  let K (u d : ℝ) (k l : ℕ) :=
    ∑ j ∈ S, P u k j * P u l j * (j.factorial : ℝ) * d^j
  have ks (u d : ℝ) (k l : ℕ) (hk : k < N) :
      K u d (k+1) l = u * K u d k l + d * l * K u d k (l-1) := by
    let g (j : ℕ) := P u k j * P u (l-1) j * (j.factorial : ℝ) * d^j
    have hg : K u d k (l-1) = ∑ j ∈ Finset.range N, g j := by
      change (∑ j ∈ Finset.range (N+1), g j) = _
      rw [Finset.sum_range_succ]
      simp [g, pz u k N hk]
    rw [hg]
    unfold K S
    conv_lhs => rw [Finset.sum_range_succ']
    conv_rhs => lhs; rhs; rw [Finset.sum_range_succ']
    rw [mul_add]
    rw [show P u (k+1) 0 = u * P u k 0 by simp [P, pow_succ, mul_comm]]
    rw [add_right_comm (u * ∑ j ∈ Finset.range N,
      P u k (j+1) * P u l (j+1) * ((j+1).factorial : ℝ) * d^(j+1))]
    congr 1
    · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      unfold g
      rw [ps, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
      linear_combination P u k j * (j.factorial : ℝ) * d^j * d * pd u l j
    · ring
  let H (d : ℝ) (k l n : ℕ) :=
    (n.factorial : ℝ) * d^n * F k n * F l n
  have kernel (d : ℝ) (k l : ℕ) (hk : k ≤ N) (hl : l ≤ N) :
      HasSum (H d k l) (Real.exp (d*x^2) * K (1-d*x) d k l) := by
    let u := 1-d*x
    let A := fun i j => Real.exp (d*x^2) * K u d i j
    let Q := fun i j => HasSum (H d i j) (A i j)
    have symmQ (i j : ℕ) (h : Q i j) : Q j i := by
      have he : H d j i = H d i j := by
        funext n
        unfold H
        ring
      have ha : A j i = A i j := by
        unfold A K
        congr 1
        apply Finset.sum_congr rfl
        intro m _
        rw [mul_comm (P u j m) (P u i m)]
      unfold Q
      rw [he, ha]
      exact h
    have step (i j : ℕ) (hi : i < N) (h : Q i j) (hb : Q i (j-1)) :
        Q (i+1) j := by
      let T := fun n => H d (i+1) j n - H d i j n
      have ht : HasSum T (A (i+1) j - A i j) := by
        rw [← hasSum_nat_add_iff' 1]
        have hz : T 0 = 0 := by simp [T, H, fzero]
        rw [Finset.sum_range_one, hz, sub_zero]
        unfold Q at h hb
        have hs := (h.mul_left (-d*x)).add (hb.mul_left (d*j))
        have ha : A (i+1) j - A i j = -d*x * A i j + d*j * A i (j-1) := by
          unfold A
          rw [ks u d i j hi]
          unfold u
          ring
        rw [ha]
        have he : (fun n => T (n+1)) =
            fun n => -d*x * H d i j n + d*j * H d i (j-1) n := by
          funext n
          unfold T H
          rw [fs, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
          linear_combination (n.factorial : ℝ) * d^n * d * F i n * fd j n
        rw [he]
        exact hs
      unfold Q at h ⊢
      have hs := ht.add h
      simpa only [T, sub_add_cancel] using hs
    have base : Q 0 0 := by
      have ha : A 0 0 = Real.exp (d*x^2) := by
        unfold A K S
        rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos N))]
        · simp [P]
        · intro i _ hi
          simp [pz u 0 i (by omega)]
      have he : H d 0 0 = fun n : ℕ => (d*x^2)^n / (n.factorial : ℝ) := by
        funext n
        unfold H
        rw [fbase]
        unfold E
        rw [mul_pow, show (x^2)^n = ((-x)^n)^2 by
          rw [← pow_mul, ← pow_mul, Nat.mul_comm n 2, pow_mul, pow_mul (-x), neg_sq]]
        have hf : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
        field_simp
      unfold Q
      rw [ha, he]
      simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (d*x^2)
    have first (i : ℕ) (hi : i ≤ N) : Q i 0 := by
      induction i with
      | zero => exact base
      | succ i ih => exact step i 0 (by omega) (ih (by omega)) (ih (by omega))
    have allQ (i : ℕ) : i ≤ N → ∀ j : ℕ, j ≤ N → Q i j := by
      induction i with
      | zero =>
        intro _ j hj
        exact symmQ j 0 (first j hj)
      | succ i ih =>
        intro hi j hj
        exact step i j (by omega) (ih (by omega) j hj) (ih (by omega) (j-1) (by omega))
    exact allQ k hk l hl
  let B (k : ℕ) := Real.exp (-r*V) * a k * (1+r)^k
  let C (n : ℕ) := Real.exp (-r*V) *
    ∑ k ∈ S, a k * (1+r)^k * (Real.sqrt ((n.factorial : ℝ) / x^n) * F k n)
  have sumH (f : ℕ → ℕ → ℝ) (z : ℕ → ℝ) (s : Finset ℕ)
      (h : ∀ k ∈ s, HasSum (f k) (z k)) :
      HasSum (fun n => ∑ k ∈ s, f k n) (∑ k ∈ s, z k) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact hasSum_zero
    | @insert k s hk ih =>
      simp only [Finset.sum_insert hk]
      exact (h k (Finset.mem_insert_self _ _)).add
        (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))
  have expandSq (f : ℕ → ℝ) (z : ℝ) :
      z * (∑ k ∈ S, B k * f k)^2 =
      ∑ k ∈ S, ∑ l ∈ S, B k * B l * (z * f k * f l) := by
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    ring
  have master (t : ℝ) :
      HasSum (fun n => t^n * (C n)^2)
        (∑ j ∈ S, Real.exp (t*x) * (j.factorial : ℝ) * (t/x)^j *
          (∑ k ∈ S, B k * P (1-t) k j)^2) := by
    let d := t/x
    have hd : d*x = t := div_mul_cancel₀ _ hx.ne'
    have hd' : d*x^2 = t*x := by rw [sq, ← mul_assoc, hd]
    let Z (k l : ℕ) := B k * B l * (Real.exp (t*x) * K (1-t) d k l)
    let G (k l n : ℕ) := B k * B l * H d k l n
    have hsum : HasSum (fun n => ∑ k ∈ S, ∑ l ∈ S, G k l n)
        (∑ k ∈ S, ∑ l ∈ S, Z k l) := by
      apply sumH (fun k n => ∑ l ∈ S, G k l n) (fun k => ∑ l ∈ S, Z k l) S
      intro k hk
      apply sumH (G k) (Z k) S
      intro l hl
      have h := kernel d k l (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
        (Nat.le_of_lt_succ (Finset.mem_range.mp hl))
      rw [hd', hd] at h
      exact h.mul_left (B k * B l)
    have he : (fun n => t^n * (C n)^2) =
        fun n => ∑ k ∈ S, ∑ l ∈ S, G k l n := by
      funext n
      have hc : C n = Real.sqrt ((n.factorial : ℝ) / x^n) *
          ∑ k ∈ S, B k * F k n := by
        unfold C B
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      have hn : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
      rw [hc, mul_pow, Real.sq_sqrt (show 0 ≤ (n.factorial : ℝ) / x^n by positivity), ← mul_assoc,
        show t^n * ((n.factorial : ℝ) / x^n) = (n.factorial : ℝ) * d^n by
          unfold d; rw [div_pow]; ring]
      exact expandSq (fun k => F k n) _
    rw [he]
    have hz : (∑ j ∈ S, Real.exp (t*x) * (j.factorial : ℝ) * d^j *
          (∑ k ∈ S, B k * P (1-t) k j)^2) =
        ∑ k ∈ S, ∑ l ∈ S, Z k l := by
      have ex (j : ℕ) := expandSq (fun k => P (1-t) k j)
        (Real.exp (t*x) * (j.factorial : ℝ) * d^j)
      simp_rw [ex]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l _
      unfold Z K
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hz]
    exact hsum
  have hfrozen (n k : ℕ) :
      (∑ i ∈ Finset.range (n+1), (k.choose i : ℝ) * (-((1+r)*V))^(n-i) /
        ((n-i).factorial : ℝ)) = F k n := by
    unfold F E x
    simp only [mul_div_assoc]
  simp_rw [hfrozen]
  have hp : 0 < 1+r := by positivity
  let w (v : ℝ) (j : ℕ) := Real.exp (-v) * v^j / (j.factorial : ℝ)
  let b (j : ℕ) := ∑ k ∈ S, (k.choose j : ℝ) * a k
  constructor
  · change HasSum (fun n => (C n)^2) (∑ j ∈ S, w x j * (a j / w V j)^2)
    have h := master 1
    simp only [one_pow, one_mul, sub_self] at h
    have hz : (∑ j ∈ S, Real.exp x * (j.factorial : ℝ) * (1/x)^j *
        (∑ k ∈ S, B k * P 0 k j)^2) =
        ∑ j ∈ S, w x j * (a j / w V j)^2 := by
      apply Finset.sum_congr rfl
      intro j hj
      have hb : (∑ k ∈ S, B k * P 0 k j) = B j := by
        rw [Finset.sum_eq_single_of_mem j hj]
        · simp [P]
        · intro i _ hi
          rcases lt_or_gt_of_ne hi with hij | hij
          · rw [pz 0 i j hij, mul_zero]
          · simp [P, zero_pow (by omega : i-j ≠ 0)]
      rw [hb]
      have hex : Real.exp x = Real.exp V * Real.exp (r*V) := by
        rw [← Real.exp_add]
        congr 1
        unfold x
        ring
      have hpow : x^j = (1+r)^j * V^j := mul_pow _ _ _
      unfold B w
      rw [div_pow, one_pow, neg_mul, Real.exp_neg, Real.exp_neg x, Real.exp_neg V,
        hex, hpow]
      have hjp : (0:ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
      field_simp
    rw [← hz]
    exact h
  · change HasSum (fun n => (r/(1+r))^n * (C n)^2)
      (∑ j ∈ S, (Real.exp (-r*V) * r^j * b j)^2 / w (r*V) j)
    let t := r/(1+r)
    have ht : t*x = r*V := by unfold t x; field_simp
    have hu : 1-t = (1+r)⁻¹ := by unfold t; field_simp; ring
    have hd : t/x = r / ((1+r)^2 * V) := by unfold t x; field_simp
    have h := master t
    rw [ht, hu, hd] at h
    have hz : (∑ j ∈ S, Real.exp (r*V) * (j.factorial : ℝ) *
        (r / ((1+r)^2 * V))^j * (∑ k ∈ S, B k * P (1+r)⁻¹ k j)^2) =
        ∑ j ∈ S, (Real.exp (-r*V) * r^j * b j)^2 / w (r*V) j := by
      apply Finset.sum_congr rfl
      intro j _
      have hb : (∑ k ∈ S, B k * P (1+r)⁻¹ k j) =
          Real.exp (-r*V) * (1+r)^j * b j := by
        unfold b
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        by_cases hj : j ≤ k
        · unfold B P
          rw [inv_pow, show (1+r)^k = (1+r)^j * (1+r)^(k-j) by
            rw [← pow_add, Nat.add_sub_of_le hj]]
          field_simp
        · simp [P, Nat.choose_eq_zero_of_lt (lt_of_not_ge hj)]
      rw [hb]
      unfold w
      rw [Real.exp_neg (r*V), div_pow, mul_pow ((1+r)^2) V, mul_pow r V,
        ← pow_mul (1+r), Nat.mul_comm 2 j, pow_mul]
      have hjp : (0:ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
      field_simp
    rw [← hz]
    exact h
