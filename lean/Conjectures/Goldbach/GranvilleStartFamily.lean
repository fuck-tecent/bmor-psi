import Mathlib

theorem Conjectures.Goldbach.GranvilleStartFamily : (by
  classical
  exact ∀ (N : ℝ) (H Y : ℕ),
    2 ≤ N → 5 ≤ H →
    let x := N ^ (2 : ℕ)
    let S := (Finset.Icc (Nat.ceil (N / (3 * (H : ℝ))))
      (Nat.floor (N / (2 * (H : ℝ))))).filter (fun m => m ∈ Nat.smoothNumbers Y)
    let I := Finset.Icc (Nat.ceil (2 * (H : ℝ) * N)) (Nat.floor (4 * (H : ℝ) * N))
    let J := fun m : ℕ =>
      let a := Nat.ceil (x / (m : ℝ))
      Finset.Ico a (a + H)
    (∀ m ∈ S, (J m).card = H ∧ J m ⊆ I ∧
      ∀ n ∈ J m, |x / (n : ℝ) - (m : ℝ)| ≤ 1 / (H : ℝ) ∧
        ∀ i ∈ Finset.Icc 1 H,
          x < ((m * (n + i) : ℕ) : ℝ) ∧ ((m * (n + i) : ℕ) : ℝ) ≤ x + N) ∧
      Set.PairwiseDisjoint (S : Set ℕ) J) := by
  classical
  intro N H Y hN hH x S I J
  have np : 0 < N := by linarith
  have hp : (5:ℝ) ≤ H := by exact_mod_cast hH
  have hp' : (0:ℝ) < H := by linarith
  have aux (m : ℕ) (hm : m ∈ S) (n : ℕ) (hn : n ∈ J m) :
      n ∈ I ∧ |x / (n:ℝ) - m| ≤ 1 / (H:ℝ) ∧ ∀ i ∈ Finset.Icc 1 H,
        x < ((m*(n+i):ℕ):ℝ) ∧ ((m*(n+i):ℕ):ℝ) ≤ x + N := by
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
    have ml := Nat.ceil_le.mp lo
    have mu := (Nat.le_floor_iff (by positivity : 0 ≤ N/(2*(H:ℝ)))).mp hi
    have mp : (0:ℝ) < m := lt_of_lt_of_le (by positivity) ml
    have ml' := (div_le_iff₀ (by positivity : (0:ℝ) < 3*H)).mp ml
    have mu' := (le_div_iff₀ (by positivity : (0:ℝ) < 2*H)).mp mu
    obtain ⟨low,high⟩ := Finset.mem_Ico.mp hn
    have nl : x/(m:ℝ) ≤ n := Nat.ceil_le.mp low
    have nu : (n:ℝ) < x/(m:ℝ) + H := by
      have q := Nat.ceil_lt_add_one (by positivity : 0 ≤ x/(m:ℝ))
      have r : (n:ℝ)+1 ≤ (Nat.ceil (x/(m:ℝ)):ℝ)+H := by exact_mod_cast high
      linarith
    have xl := (div_le_iff₀ mp).mp nl
    have xu := (lt_div_iff₀ mp).mp (show (n:ℝ)-H < x/m by linarith)
    have left : 2*(H:ℝ)*N ≤ n := by
      apply le_trans _ nl
      rw [le_div_iff₀ mp]
      unfold x
      nlinarith [mul_le_mul_of_nonneg_right mu' np.le]
    have right : (n:ℝ) ≤ 4*H*N := by
      have hh : x/(m:ℝ) ≤ 3*H*N := by
        rw [div_le_iff₀ mp]
        unfold x
        nlinarith [mul_le_mul_of_nonneg_right ml' np.le]
      nlinarith
    have pn : (0:ℝ) < n := lt_of_lt_of_le (by positivity) left
    refine ⟨Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr left,Nat.le_floor right⟩,?_,?_⟩
    · rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ pn).mpr (by nlinarith))),neg_sub,
        sub_le_iff_le_add',← sub_le_iff_le_add, le_div_iff₀ pn]
      rw [sub_mul,div_mul_eq_mul_div,one_mul]
      have q : (m:ℝ)*H ≤ n/(H:ℝ) := by rw [le_div_iff₀ hp'];nlinarith [mul_le_mul_of_nonneg_right mu' hp'.le]
      nlinarith
    intro i hi
    obtain ⟨a,b⟩ := Finset.mem_Icc.mp hi
    have ai : (0:ℝ) < i := by exact_mod_cast (by omega : 0 < i)
    have bi : (i:ℝ) ≤ H := by exact_mod_cast b
    push_cast
    constructor
    · nlinarith [mul_pos mp ai]
    nlinarith [mul_le_mul_of_nonneg_left bi mp.le]
  constructor
  · intro m hm
    refine ⟨?_,fun n hn => (aux m hm n hn).1,fun n hn => (aux m hm n hn).2⟩
    simp [J]
  intro m hm k hk ne
  apply Finset.disjoint_left.mpr
  intro n hn hn'
  obtain ⟨a,b⟩ := abs_le.mp (aux m hm n hn).2.1
  obtain ⟨c,d⟩ := abs_le.mp (aux k hk n hn').2.1
  have bound : 1/(H:ℝ) ≤ 1/5 := by rw [div_le_div_iff₀ hp' (by norm_num)];linarith
  rcases lt_or_gt_of_ne ne with l|l
  · have : (m:ℝ)+1 ≤ k := by exact_mod_cast l
    linarith
  have : (k:ℝ)+1 ≤ m := by exact_mod_cast l
  linarith
