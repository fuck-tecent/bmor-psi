import Mathlib

private lemma clamp_diff_eq {a b u v : ℝ} (hba : b ≤ a) (huv : u ≤ v) :
    max b (min a v) - max b (min a u) = max 0 (min a v - max b u) := by
  simp only [min_def, max_def]
  split_ifs <;> linarith

private lemma clamp_min_sub_eq {x y B : ℝ} (hxy : x ≤ y) :
    max x (min y B) - x = min y B - min x B := by
  simp only [min_def, max_def]
  split_ifs <;> linarith

private lemma piStar_row_prefix {n : ℕ} (q : Fin n → ℝ) (hq : ∀ j : Fin n, 0 ≤ q j)
    (a b : ℝ) (hba : b ≤ a) (hb0 : 0 ≤ b) (K : ℕ) (hK : K ≤ n) :
    let G : Fin n → ℝ := fun j => Finset.sum (Finset.univ.filter (fun j' : Fin n => j' ≤ j)) q
    let Gprev : Fin n → ℝ := fun j => Finset.sum (Finset.univ.filter (fun j' : Fin n => j' < j)) q
    Finset.sum (Finset.univ.filter (fun j : Fin n => (j : ℕ) < K))
      (fun j => max 0 (min a (G j) - max b (Gprev j))) =
      max b (min a (Finset.sum (Finset.univ.filter (fun j : Fin n => (j : ℕ) < K)) q)) - b := by
  classical
  intro G Gprev
  induction K with
  | zero =>
    simp [min_eq_right (le_trans hb0 hba), max_eq_left hb0]
  | succ K ih =>
    have hKn : K < n := hK
    let k0 : Fin n := ⟨K, hKn⟩
    have hsplit : Finset.univ.filter (fun j : Fin n => (j : ℕ) < K + 1) =
        insert k0 (Finset.univ.filter (fun j : Fin n => (j : ℕ) < K)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hj
        by_cases heq : (j : ℕ) = K
        · left; exact Fin.ext heq
        · right; omega
      · rintro (rfl | hj)
        · simp [k0]
        · omega
    have hk0_mem : k0 ∉ Finset.univ.filter (fun j : Fin n => (j : ℕ) < K) := by
      simp [k0]
    have hprev_eq : Gprev k0 =
        Finset.sum (Finset.univ.filter (fun j : Fin n => (j : ℕ) < K)) q := by
      dsimp [Gprev]
      congr 1
    have hcur_eq : G k0 = Gprev k0 + q k0 := by
      dsimp [G, Gprev]
      have hset : Finset.univ.filter (fun j' : Fin n => j' ≤ k0) =
          insert k0 (Finset.univ.filter (fun j' : Fin n => j' < k0)) := by
        ext j'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        exact le_iff_eq_or_lt
      rw [hset, Finset.sum_insert (by simp), add_comm]
    rw [hsplit, Finset.sum_insert hk0_mem, ih (Nat.le_of_lt hK), Finset.sum_insert hk0_mem,
      ← hprev_eq, add_comm (q k0), ← hcur_eq]
    have hle : Gprev k0 ≤ G k0 := by rw [hcur_eq]; linarith [hq k0]
    rw [← clamp_diff_eq hba hle]
    ring

private lemma piStar_col_prefix {m : ℕ} (p : Fin m → ℝ) (hp : ∀ i : Fin m, 0 ≤ p i)
    (a b : ℝ) (hba : b ≤ a) (hb0 : 0 ≤ b) (L : ℕ) (hL : L ≤ m) :
    let F : Fin m → ℝ := fun i => Finset.sum (Finset.univ.filter (fun i' : Fin m => i' ≤ i)) p
    let Fprev : Fin m → ℝ := fun i => Finset.sum (Finset.univ.filter (fun i' : Fin m => i' < i)) p
    Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < L))
      (fun i => max 0 (min (F i) a - max (Fprev i) b)) =
      max b (min a (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < L)) p)) - b := by
  have h := piStar_row_prefix p hp a b hba hb0 L hL
  dsimp only at h ⊢
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [min_comm, max_comm (Finset.sum (Finset.univ.filter (fun i' : Fin m => i' < i)) p) b]

private lemma sum_min_F_sub_Fprev {m : ℕ} (p : Fin m → ℝ) (_hp : ∀ i : Fin m, 0 ≤ p i)
    (B : ℝ) (hB0 : 0 ≤ B) (a : ℕ) (ha : a ≤ m) :
    let F : Fin m → ℝ := fun i => Finset.sum (Finset.univ.filter (fun i' : Fin m => i' ≤ i)) p
    let Fprev : Fin m → ℝ := fun i => Finset.sum (Finset.univ.filter (fun i' : Fin m => i' < i)) p
    Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < a))
      (fun i => min (F i) B - min (Fprev i) B) =
      min (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < a)) p) B := by
  classical
  intro F Fprev
  induction a with
  | zero =>
    simp [min_eq_left hB0]
  | succ a ih =>
    have ham : a < m := ha
    let i0 : Fin m := ⟨a, ham⟩
    have hsplit : Finset.univ.filter (fun i : Fin m => (i : ℕ) < a + 1) =
        insert i0 (Finset.univ.filter (fun i : Fin m => (i : ℕ) < a)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro h
        by_cases heq : (i : ℕ) = a
        · left; exact Fin.ext heq
        · right; omega
      · rintro (rfl | h)
        · dsimp [i0]; omega
        · omega
    have hi0_mem : i0 ∉ Finset.univ.filter (fun i : Fin m => (i : ℕ) < a) := by simp [i0]
    have hprev : Fprev i0 = Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < a)) p := by
      dsimp [Fprev]; congr 1
    have hcur : F i0 = Fprev i0 + p i0 := by
      dsimp [F, Fprev]
      have hset : Finset.univ.filter (fun i' : Fin m => i' ≤ i0) =
          insert i0 (Finset.univ.filter (fun i' : Fin m => i' < i0)) := by
        ext i'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        exact le_iff_eq_or_lt
      rw [hset, Finset.sum_insert (by simp), add_comm]
    rw [hsplit, Finset.sum_insert hi0_mem, ih (Nat.le_of_lt ha), Finset.sum_insert hi0_mem,
      ← hprev, add_comm (p i0), ← hcur]
    ring

private lemma sum_by_parts_2d {m n : ℕ} (Δ : Fin m → Fin n → ℝ) (Φ : Fin m → Fin n → ℝ)
    (hrow : ∀ i : Fin m, Finset.sum Finset.univ (fun j : Fin n => Δ i j) = 0)
    (hcol : ∀ j : Fin n, Finset.sum Finset.univ (fun i : Fin m => Δ i j) = 0) :
    let S : ℕ → ℕ → ℝ := fun a b =>
      Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < a)) (fun i =>
        Finset.sum (Finset.univ.filter (fun j : Fin n => (j : ℕ) < b)) (fun j => Δ i j))
    let Φext : ℕ → ℕ → ℝ := fun a b =>
      if ha : a < m then if hb : b < n then Φ ⟨a, ha⟩ ⟨b, hb⟩ else 0 else 0
    Finset.sum Finset.univ (fun i : Fin m => Finset.sum Finset.univ (fun j : Fin n => Δ i j * Φ i j)) =
      Finset.sum (Finset.Ico 1 m) (fun a =>
        Finset.sum (Finset.Ico 1 n) (fun b =>
          S a b * (Φext (a - 1) (b - 1) + Φext a b - Φext (a - 1) b - Φext a (b - 1)))) := by
  classical
  intro S Φext
  have hS0_l : ∀ b : ℕ, S 0 b = 0 := fun b => by
    dsimp [S]
    simp
  have hS0_r : ∀ a : ℕ, S a 0 = 0 := fun a => by
    dsimp [S]
    simp
  have hSm : ∀ b : ℕ, S m b = 0 := fun b => by
    dsimp [S]
    have huniv : Finset.univ.filter (fun i : Fin m => (i : ℕ) < m) = Finset.univ := by
      ext i; simp
    rw [huniv, Finset.sum_comm]
    exact Finset.sum_eq_zero (fun j _ => hcol j)
  have hSn : ∀ a : ℕ, S a n = 0 := fun a => by
    dsimp [S]
    have huniv : Finset.univ.filter (fun j : Fin n => (j : ℕ) < n) = Finset.univ := by
      ext j; simp
    rw [huniv]
    exact Finset.sum_eq_zero (fun i _ => hrow i)
  have hΔ : ∀ i : Fin m, ∀ j : Fin n,
      Δ i j = S (i.1 + 1) (j.1 + 1) - S i.1 (j.1 + 1) - S (i.1 + 1) j.1 + S i.1 j.1 := by
    intro i j
    have hsi : ∀ b : ℕ, S (i.1 + 1) b - S i.1 b =
        Finset.sum (Finset.univ.filter (fun j' : Fin n => (j' : ℕ) < b)) (fun j' => Δ i j') := by
      intro b
      dsimp [S]
      have hset : Finset.univ.filter (fun i' : Fin m => (i' : ℕ) < i.1 + 1) =
          insert i (Finset.univ.filter (fun i' : Fin m => (i' : ℕ) < i.1)) := by
        ext i'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro h
          by_cases heq : i'.1 = i.1
          · left; exact Fin.ext heq
          · right; omega
        · rintro (rfl | h) <;> omega
      rw [hset, Finset.sum_insert (by simp)]
      ring
    have hcomb : S (i.1 + 1) (j.1 + 1) - S i.1 (j.1 + 1) - S (i.1 + 1) j.1 + S i.1 j.1 =
        (S (i.1 + 1) (j.1 + 1) - S i.1 (j.1 + 1)) - (S (i.1 + 1) j.1 - S i.1 j.1) := by ring
    rw [hcomb, hsi (j.1 + 1), hsi j.1]
    have hsetj : Finset.univ.filter (fun j' : Fin n => (j' : ℕ) < j.1 + 1) =
        insert j (Finset.univ.filter (fun j' : Fin n => (j' : ℕ) < j.1)) := by
      ext j'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro h
        by_cases heq : j'.1 = j.1
        · left; exact Fin.ext heq
        · right; omega
      · rintro (rfl | h) <;> omega
    rw [hsetj, Finset.sum_insert (by simp)]
    ring
  by_cases hm0 : m = 0
  · subst hm0
    simp
  by_cases hn0 : n = 0
  · subst hn0
    simp
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
  have hLHS : Finset.sum Finset.univ (fun i : Fin m => Finset.sum Finset.univ (fun j : Fin n => Δ i j * Φ i j)) =
      Finset.sum Finset.univ (fun i : Fin m => Finset.sum Finset.univ (fun j : Fin n =>
        S (i.1 + 1) (j.1 + 1) * Φ i j)) -
      Finset.sum Finset.univ (fun i : Fin m => Finset.sum Finset.univ (fun j : Fin n =>
        S i.1 (j.1 + 1) * Φ i j)) -
      Finset.sum Finset.univ (fun i : Fin m => Finset.sum Finset.univ (fun j : Fin n =>
        S (i.1 + 1) j.1 * Φ i j)) +
      Finset.sum Finset.univ (fun i : Fin m => Finset.sum Finset.univ (fun j : Fin n =>
        S i.1 j.1 * Φ i j)) := by
    simp only [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [hΔ i j]
    ring
  have h1 : Finset.sum Finset.univ (fun i : Fin m => Finset.sum Finset.univ (fun j : Fin n =>
      S (i.1 + 1) (j.1 + 1) * Φ i j)) =
      Finset.sum (Finset.Ico 1 m) (fun a => Finset.sum (Finset.Ico 1 n) (fun b =>
        S a b * Φext (a - 1) (b - 1))) := by
    have ha_sum : Finset.sum Finset.univ (fun i : Fin m =>
        Finset.sum Finset.univ (fun j : Fin n => S (i.1 + 1) (j.1 + 1) * Φ i j)) =
        Finset.sum (Finset.Ico 1 (m + 1)) (fun a =>
          Finset.sum (Finset.Ico 1 (n + 1)) (fun b => S a b * Φext (a - 1) (b - 1))) := by
      refine Finset.sum_bij (fun i _ => i.1 + 1) ?_ ?_ ?_ ?_
      · intro i _; simp only [Finset.mem_Ico]; exact ⟨by omega, by omega⟩
      · intro a _ b _ h; exact Fin.ext (by omega)
      · intro a ha; simp only [Finset.mem_Ico] at ha; exact ⟨⟨a - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
      · intro i _
        refine Finset.sum_bij (fun j _ => j.1 + 1) ?_ ?_ ?_ ?_
        · intro j _; simp only [Finset.mem_Ico]; exact ⟨by omega, by omega⟩
        · intro a _ b _ h; exact Fin.ext (by omega)
        · intro b hb; simp only [Finset.mem_Ico] at hb; exact ⟨⟨b - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
        · intro j _; simp [Φext, i.isLt, j.isLt]
    rw [ha_sum]
    have htop : Finset.Ico 1 (m + 1) = insert m (Finset.Ico 1 m) := by
      ext a; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [htop, Finset.sum_insert (by simp)]
    have hm_zero : Finset.sum (Finset.Ico 1 (n + 1))
        (fun b => S m b * Φext (m - 1) (b - 1)) = 0 :=
      Finset.sum_eq_zero (fun b _ => by rw [hSm b, zero_mul])
    rw [hm_zero, zero_add]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    have htopb : Finset.Ico 1 (n + 1) = insert n (Finset.Ico 1 n) := by
      ext b; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [htopb, Finset.sum_insert (by simp), hSn a, zero_mul, zero_add]
  have h2 : Finset.sum Finset.univ (fun i : Fin m => Finset.sum Finset.univ (fun j : Fin n =>
      S i.1 (j.1 + 1) * Φ i j)) =
      Finset.sum (Finset.Ico 1 m) (fun a => Finset.sum (Finset.Ico 1 n) (fun b =>
        S a b * Φext a (b - 1))) := by
    have ha_sum : Finset.sum Finset.univ (fun i : Fin m =>
        Finset.sum Finset.univ (fun j : Fin n => S i.1 (j.1 + 1) * Φ i j)) =
        Finset.sum (Finset.Ico 0 m) (fun a =>
          Finset.sum (Finset.Ico 1 (n + 1)) (fun b => S a b * Φext a (b - 1))) := by
      refine Finset.sum_bij (fun i _ => i.1) ?_ ?_ ?_ ?_
      · intro i _; simp only [Finset.mem_Ico]; exact ⟨Nat.zero_le _, i.isLt⟩
      · intro a _ b _ h; exact Fin.ext h
      · intro a ha; simp only [Finset.mem_Ico] at ha; exact ⟨⟨a, ha.2⟩, Finset.mem_univ _, rfl⟩
      · intro i _
        refine Finset.sum_bij (fun j _ => j.1 + 1) ?_ ?_ ?_ ?_
        · intro j _; simp only [Finset.mem_Ico]; exact ⟨by omega, by omega⟩
        · intro a _ b _ h; exact Fin.ext (by omega)
        · intro b hb; simp only [Finset.mem_Ico] at hb; exact ⟨⟨b - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
        · intro j _; simp [Φext, i.isLt, j.isLt]
    rw [ha_sum]
    have hbot : Finset.Ico 0 m = insert 0 (Finset.Ico 1 m) := by
      ext a; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hbot, Finset.sum_insert (by simp)]
    have h0_zero : Finset.sum (Finset.Ico 1 (n + 1)) (fun b => S 0 b * Φext 0 (b - 1)) = 0 :=
      Finset.sum_eq_zero (fun b _ => by rw [hS0_l b, zero_mul])
    rw [h0_zero, zero_add]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    have htopb : Finset.Ico 1 (n + 1) = insert n (Finset.Ico 1 n) := by
      ext b; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [htopb, Finset.sum_insert (by simp), hSn a, zero_mul, zero_add]
  have h3 : Finset.sum Finset.univ (fun i : Fin m => Finset.sum Finset.univ (fun j : Fin n =>
      S (i.1 + 1) j.1 * Φ i j)) =
      Finset.sum (Finset.Ico 1 m) (fun a => Finset.sum (Finset.Ico 1 n) (fun b =>
        S a b * Φext (a - 1) b)) := by
    have ha_sum : Finset.sum Finset.univ (fun i : Fin m =>
        Finset.sum Finset.univ (fun j : Fin n => S (i.1 + 1) j.1 * Φ i j)) =
        Finset.sum (Finset.Ico 1 (m + 1)) (fun a =>
          Finset.sum (Finset.Ico 0 n) (fun b => S a b * Φext (a - 1) b)) := by
      refine Finset.sum_bij (fun i _ => i.1 + 1) ?_ ?_ ?_ ?_
      · intro i _; simp only [Finset.mem_Ico]; exact ⟨by omega, by omega⟩
      · intro a _ b _ h; exact Fin.ext (by omega)
      · intro a ha; simp only [Finset.mem_Ico] at ha; exact ⟨⟨a - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
      · intro i _
        refine Finset.sum_bij (fun j _ => j.1) ?_ ?_ ?_ ?_
        · intro j _; simp only [Finset.mem_Ico]; exact ⟨Nat.zero_le _, j.isLt⟩
        · intro a _ b _ h; exact Fin.ext h
        · intro b hb; simp only [Finset.mem_Ico] at hb; exact ⟨⟨b, hb.2⟩, Finset.mem_univ _, rfl⟩
        · intro j _; simp [Φext, i.isLt, j.isLt]
    rw [ha_sum]
    have htop : Finset.Ico 1 (m + 1) = insert m (Finset.Ico 1 m) := by
      ext a; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [htop, Finset.sum_insert (by simp)]
    have hm_zero : Finset.sum (Finset.Ico 0 n) (fun b => S m b * Φext (m - 1) b) = 0 :=
      Finset.sum_eq_zero (fun b _ => by rw [hSm b, zero_mul])
    rw [hm_zero, zero_add]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    have hbotb : Finset.Ico 0 n = insert 0 (Finset.Ico 1 n) := by
      ext b; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hbotb, Finset.sum_insert (by simp), hS0_r a, zero_mul, zero_add]
  have h4 : Finset.sum Finset.univ (fun i : Fin m => Finset.sum Finset.univ (fun j : Fin n =>
      S i.1 j.1 * Φ i j)) =
      Finset.sum (Finset.Ico 1 m) (fun a => Finset.sum (Finset.Ico 1 n) (fun b =>
        S a b * Φext a b)) := by
    have ha_sum : Finset.sum Finset.univ (fun i : Fin m =>
        Finset.sum Finset.univ (fun j : Fin n => S i.1 j.1 * Φ i j)) =
        Finset.sum (Finset.Ico 0 m) (fun a =>
          Finset.sum (Finset.Ico 0 n) (fun b => S a b * Φext a b)) := by
      refine Finset.sum_bij (fun i _ => i.1) ?_ ?_ ?_ ?_
      · intro i _; simp only [Finset.mem_Ico]; exact ⟨Nat.zero_le _, i.isLt⟩
      · intro a _ b _ h; exact Fin.ext h
      · intro a ha; simp only [Finset.mem_Ico] at ha; exact ⟨⟨a, ha.2⟩, Finset.mem_univ _, rfl⟩
      · intro i _
        refine Finset.sum_bij (fun j _ => j.1) ?_ ?_ ?_ ?_
        · intro j _; simp only [Finset.mem_Ico]; exact ⟨Nat.zero_le _, j.isLt⟩
        · intro a _ b _ h; exact Fin.ext h
        · intro b hb; simp only [Finset.mem_Ico] at hb; exact ⟨⟨b, hb.2⟩, Finset.mem_univ _, rfl⟩
        · intro j _; simp [Φext, i.isLt, j.isLt]
    rw [ha_sum]
    have hbot : Finset.Ico 0 m = insert 0 (Finset.Ico 1 m) := by
      ext a; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hbot, Finset.sum_insert (by simp)]
    have h0_zero : Finset.sum (Finset.Ico 0 n) (fun b => S 0 b * Φext 0 b) = 0 :=
      Finset.sum_eq_zero (fun b _ => by rw [hS0_l b, zero_mul])
    rw [h0_zero, zero_add]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    have hbotb : Finset.Ico 0 n = insert 0 (Finset.Ico 1 n) := by
      ext b; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hbotb, Finset.sum_insert (by simp), hS0_r a, zero_mul, zero_add]
  rw [hLHS, h1, h2, h3, h4]
  simp only [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  ring

theorem Conjectures.Goldbach.LorentzTchenComonotoneRearrangement : (∀ (m n : ℕ) (Φ : Fin m → Fin n → ℝ), (∀ (i₁ i₂ : Fin m) (j₁ j₂ : Fin n), i₁ ≤ i₂ → j₁ ≤ j₂ → Φ i₁ j₂ + Φ i₂ j₁ ≤ Φ i₁ j₁ + Φ i₂ j₂) → ∀ (p : Fin m → ℝ) (q : Fin n → ℝ), (∀ i : Fin m, 0 ≤ p i) → (∀ j : Fin n, 0 ≤ q j) → Finset.sum Finset.univ p = Finset.sum Finset.univ q → let F : Fin m → ℝ := fun i => Finset.sum (Finset.univ.filter (fun i' : Fin m => i' ≤ i)) p; let Fprev : Fin m → ℝ := fun i => Finset.sum (Finset.univ.filter (fun i' : Fin m => i' < i)) p; let G : Fin n → ℝ := fun j => Finset.sum (Finset.univ.filter (fun j' : Fin n => j' ≤ j)) q; let Gprev : Fin n → ℝ := fun j => Finset.sum (Finset.univ.filter (fun j' : Fin n => j' < j)) q; let πStar : Fin m → Fin n → ℝ := fun i j => max 0 (min (F i) (G j) - max (Fprev i) (Gprev j)); (∀ i : Fin m, ∀ j : Fin n, 0 ≤ πStar i j) ∧ (∀ i : Fin m, Finset.sum Finset.univ (fun j : Fin n => πStar i j) = p i) ∧ (∀ j : Fin n, Finset.sum Finset.univ (fun i : Fin m => πStar i j) = q j) ∧ (∀ (π : Fin m → Fin n → ℝ), (∀ i : Fin m, ∀ j : Fin n, 0 ≤ π i j) → (∀ i : Fin m, Finset.sum Finset.univ (fun j : Fin n => π i j) = p i) → (∀ j : Fin n, Finset.sum Finset.univ (fun i : Fin m => π i j) = q j) → Finset.sum Finset.univ (fun i : Fin m => Finset.sum Finset.univ (fun j : Fin n => π i j * Φ i j)) ≤ Finset.sum Finset.univ (fun i : Fin m => Finset.sum Finset.univ (fun j : Fin n => πStar i j * Φ i j)))) := by
  classical
  intro m n Φ hΦ p q hp hq hpq
  dsimp only
  let F : Fin m → ℝ := fun i => Finset.sum (Finset.univ.filter (fun i' : Fin m => i' ≤ i)) p
  let Fprev : Fin m → ℝ := fun i => Finset.sum (Finset.univ.filter (fun i' : Fin m => i' < i)) p
  let G : Fin n → ℝ := fun j => Finset.sum (Finset.univ.filter (fun j' : Fin n => j' ≤ j)) q
  let Gprev : Fin n → ℝ := fun j => Finset.sum (Finset.univ.filter (fun j' : Fin n => j' < j)) q
  let πStar : Fin m → Fin n → ℝ := fun i j => max 0 (min (F i) (G j) - max (Fprev i) (Gprev j))
  have hnonneg : ∀ i : Fin m, ∀ j : Fin n, 0 ≤ πStar i j := fun i j => le_max_left 0 _
  have hrow : ∀ i : Fin m, Finset.sum Finset.univ (fun j : Fin n => πStar i j) = p i := by
    intro i
    have hF : F i = Fprev i + p i := by
      dsimp [F, Fprev]
      have hset : Finset.univ.filter (fun i' : Fin m => i' ≤ i) =
          insert i (Finset.univ.filter (fun i' : Fin m => i' < i)) := by
        ext i'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        exact le_iff_eq_or_lt
      rw [hset, Finset.sum_insert (by simp), add_comm]
    have hba : Fprev i ≤ F i := by rw [hF]; linarith [hp i]
    have hb0 : 0 ≤ Fprev i := Finset.sum_nonneg (fun _ _ => hp _)
    have hpre := piStar_row_prefix q hq (F i) (Fprev i) hba hb0 n (le_refl n)
    have huniv : Finset.univ.filter (fun j : Fin n => (j : ℕ) < n) = Finset.univ := by
      ext j; simp
    rw [huniv] at hpre
    have hFi_le : F i ≤ Finset.sum Finset.univ q := by
      rw [← hpq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => hp _)
    rw [hpre, min_eq_left hFi_le, max_eq_right hba, hF]
    ring
  have hcol : ∀ j : Fin n, Finset.sum Finset.univ (fun i : Fin m => πStar i j) = q j := by
    intro j
    have hG : G j = Gprev j + q j := by
      dsimp [G, Gprev]
      have hset : Finset.univ.filter (fun j' : Fin n => j' ≤ j) =
          insert j (Finset.univ.filter (fun j' : Fin n => j' < j)) := by
        ext j'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        exact le_iff_eq_or_lt
      rw [hset, Finset.sum_insert (by simp), add_comm]
    have hba : Gprev j ≤ G j := by rw [hG]; linarith [hq j]
    have hb0 : 0 ≤ Gprev j := Finset.sum_nonneg (fun _ _ => hq _)
    have hpre := piStar_col_prefix p hp (G j) (Gprev j) hba hb0 m (le_refl m)
    have huniv : Finset.univ.filter (fun i : Fin m => (i : ℕ) < m) = Finset.univ := by
      ext i; simp
    rw [huniv] at hpre
    have hGj_le : G j ≤ Finset.sum Finset.univ p := by
      rw [hpq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => hq _)
    rw [hpre, min_eq_left hGj_le, max_eq_right hba, hG]
    ring
  refine ⟨hnonneg, hrow, hcol, fun π hπ hπr hπc => ?_⟩
  let Δ : Fin m → Fin n → ℝ := fun i j => πStar i j - π i j
  have hΔr : ∀ i : Fin m, Finset.sum Finset.univ (fun j : Fin n => Δ i j) = 0 := by
    intro i; simp [Δ, Finset.sum_sub_distrib, hrow i, hπr i]
  have hΔc : ∀ j : Fin n, Finset.sum Finset.univ (fun i : Fin m => Δ i j) = 0 := by
    intro j; simp [Δ, Finset.sum_sub_distrib, hcol j, hπc j]
  have hdiff : Finset.sum Finset.univ (fun i : Fin m => Finset.sum Finset.univ (fun j : Fin n => πStar i j * Φ i j)) -
      Finset.sum Finset.univ (fun i : Fin m => Finset.sum Finset.univ (fun j : Fin n => π i j * Φ i j)) =
      Finset.sum Finset.univ (fun i : Fin m => Finset.sum Finset.univ (fun j : Fin n => Δ i j * Φ i j)) := by
    simp only [Δ, sub_mul, Finset.sum_sub_distrib]
  rw [← sub_nonneg, hdiff, sum_by_parts_2d Δ Φ hΔr hΔc]
  refine Finset.sum_nonneg (fun a ha => Finset.sum_nonneg (fun b hb => ?_))
  simp only [Finset.mem_Ico] at ha hb
  have hS_nonneg : 0 ≤ Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < a)) (fun i =>
      Finset.sum (Finset.univ.filter (fun j : Fin n => (j : ℕ) < b)) (fun j => Δ i j)) := by
    simp only [Δ, Finset.sum_sub_distrib, sub_nonneg]
    have hπ_sum : Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < a)) (fun i =>
        Finset.sum (Finset.univ.filter (fun j : Fin n => (j : ℕ) < b)) (fun j => π i j)) ≤
        min (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < a)) p)
            (Finset.sum (Finset.univ.filter (fun j : Fin n => (j : ℕ) < b)) q) := by
      refine le_min ?_ ?_
      · calc Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < a)) (fun i =>
              Finset.sum (Finset.univ.filter (fun j : Fin n => (j : ℕ) < b)) (fun j => π i j))
            ≤ Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < a)) (fun i =>
                Finset.sum Finset.univ (fun j : Fin n => π i j)) :=
              Finset.sum_le_sum (fun i _ =>
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hπ i j))
          _ = Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < a)) p :=
              Finset.sum_congr rfl (fun i _ => hπr i)
      · rw [Finset.sum_comm]
        calc Finset.sum (Finset.univ.filter (fun j : Fin n => (j : ℕ) < b)) (fun j =>
              Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < a)) (fun i => π i j))
            ≤ Finset.sum (Finset.univ.filter (fun j : Fin n => (j : ℕ) < b)) (fun j =>
                Finset.sum Finset.univ (fun i : Fin m => π i j)) :=
              Finset.sum_le_sum (fun j _ =>
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hπ i j))
          _ = Finset.sum (Finset.univ.filter (fun j : Fin n => (j : ℕ) < b)) q :=
              Finset.sum_congr rfl (fun j _ => hπc j)
    refine le_trans hπ_sum ?_
    let B := Finset.sum (Finset.univ.filter (fun j : Fin n => (j : ℕ) < b)) q
    have hB0 : 0 ≤ B := Finset.sum_nonneg (fun _ _ => hq _)
    have hsum_i : Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < a)) (fun i =>
        Finset.sum (Finset.univ.filter (fun j : Fin n => (j : ℕ) < b)) (fun j => πStar i j)) =
        Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < a)) (fun i =>
          min (F i) B - min (Fprev i) B) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hF : F i = Fprev i + p i := by
        dsimp [F, Fprev]
        have hset : Finset.univ.filter (fun i' : Fin m => i' ≤ i) =
            insert i (Finset.univ.filter (fun i' : Fin m => i' < i)) := by
          ext i'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          exact le_iff_eq_or_lt
        rw [hset, Finset.sum_insert (by simp), add_comm]
      have hba : Fprev i ≤ F i := by rw [hF]; linarith [hp i]
      have hb0 : 0 ≤ Fprev i := Finset.sum_nonneg (fun _ _ => hp _)
      have hpre := piStar_row_prefix q hq (F i) (Fprev i) hba hb0 b (le_of_lt hb.2)
      dsimp only at hpre
      change Finset.sum (Finset.univ.filter (fun j : Fin n => (j : ℕ) < b)) (fun j => πStar i j) = _
      rw [hpre]
      exact clamp_min_sub_eq hba
    rw [hsum_i]
    have hfin := sum_min_F_sub_Fprev p hp B hB0 a (le_of_lt ha.2)
    dsimp only at hfin
    rw [hfin]
  have hΦ_nonneg : 0 ≤ (if ha1 : a - 1 < m then if hb1 : b - 1 < n then Φ ⟨a - 1, ha1⟩ ⟨b - 1, hb1⟩ else 0 else 0) +
      (if ha2 : a < m then if hb2 : b < n then Φ ⟨a, ha2⟩ ⟨b, hb2⟩ else 0 else 0) -
      (if ha1 : a - 1 < m then if hb2 : b < n then Φ ⟨a - 1, ha1⟩ ⟨b, hb2⟩ else 0 else 0) -
      (if ha2 : a < m then if hb1 : b - 1 < n then Φ ⟨a, ha2⟩ ⟨b - 1, hb1⟩ else 0 else 0) := by
    have ha1 : a - 1 < m := by omega
    have hb1 : b - 1 < n := by omega
    simp only [ha1, hb1, ha.2, hb.2, dite_true]
    have hsup := hΦ ⟨a - 1, ha1⟩ ⟨a, ha.2⟩ ⟨b - 1, hb1⟩ ⟨b, hb.2⟩
      (by simp [Fin.le_def]) (by simp [Fin.le_def])
    linarith
  exact mul_nonneg hS_nonneg hΦ_nonneg
