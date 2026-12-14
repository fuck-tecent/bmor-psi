import Mathlib

open Finset

-- Telescoping the logarithm with the endpoint correction bounds the reference mass.
private lemma egHarm (x : ℝ) (hx : 0 < x) (k : ℕ) :
    ∑ i : Fin k, 1 / (x + i.val) ≤ Real.log (x+k) - Real.log x + 1/x := by
  let f := fun i : ℕ => Real.log (x+i) - 1/(x+i)
  have hstep (i : ℕ) : 1/(x+i) ≤ f (i+1) - f i := by
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < (x+i)/(x+i+1))
    rw [Real.log_div (by positivity) (by positivity)] at h
    have e : (x+i)/(x+i+1)-1 = -(1/(x+i+1)) := by field_simp; ring
    rw [e] at h
    dsimp [f]
    rw [Nat.cast_add,Nat.cast_one,← add_assoc]
    linarith
  rw [Fin.sum_univ_eq_sum_range (fun i => 1/(x+i))]
  refine (sum_le_sum (s := range k) (fun i _ => hstep i)).trans ?_
  rw [sum_range_sub]
  simp only [f,Nat.cast_zero,add_zero]
  linarith [show 0 ≤ 1/(x+k) by positivity]

private lemma egLog {x C : ℝ} (hx : 0 < x) (hc : 0 ≤ C)
    (k : ℕ) (hk : (k:ℝ) ≤ (Real.exp 1-1)*x + C) :
    ∑ i : Fin k, 1 / (x + i.val) ≤ 1 + (C+1)/x := by
  have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hl := Real.log_le_sub_one_of_pos (by positivity : 0 < (x+k)/(Real.exp 1*x))
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) hx.ne',
    Real.log_exp] at hl
  have hh : (x+k)/(Real.exp 1*x)-1 ≤ C/x := by
    rw [sub_le_iff_le_add]
    field_simp
    nlinarith
  refine (egHarm x hx k).trans ?_
  rw [add_div]
  linarith

private lemma egSpacing {k : ℕ} {d : Fin k → ℕ} (hd : StrictMono d)
    (i j : Fin k) (hij : i ≤ j) : d i + j.val ≤ d j + i.val := by
  suffices h : ∀ n : ℕ, ∀ hn : n < k, i.val ≤ n → d i + n ≤ d ⟨n,hn⟩ + i.val by
    exact h j.val j.isLt hij
  intro n
  induction n with
  | zero =>
    intro hn hi
    have e : i = ⟨0,hn⟩ := Fin.ext (show i.val = 0 by omega)
    subst i; simp
  | succ n ih =>
    intro hn hi
    by_cases h : i.val ≤ n
    · have hn' : n < k := by omega
      have := ih hn' h
      have := hd (show (⟨n,hn'⟩ : Fin k) < ⟨n+1,hn⟩ from Nat.lt_succ_self n)
      omega
    · have e : i = ⟨n+1,hn⟩ := Fin.ext (show i.val = n+1 by omega)
      subst i; simp

private lemma egShift {N k : ℕ} {d : Fin k → ℕ} (hd : StrictMono d)
    (hN : ∀ i, N ≤ d i) (i : Fin k) : N+i.val ≤ d i := by
  have hi : 0 < k := Nat.zero_lt_of_lt i.isLt
  have hh := egSpacing hd ⟨0,hi⟩ i (Nat.zero_le _)
  have h := hN ⟨0,hi⟩
  simp only [add_zero] at hh
  exact (Nat.add_le_add_right h _).trans hh

-- Every denominator beyond the reference interval pays at least the size of the tail,
-- before the displacement is capped.
private lemma egMany {N k : ℕ} {d : Fin k → ℕ} (hd : StrictMono d)
    (hk : k ≤ 3*N) :
    (univ.filter fun i => N+k ≤ d i).card ^ 2 ≤
      3 * ∑ i, min (d i - (N+i.val)) N := by
  let S := univ.filter fun i => N+k ≤ d i
  let g (i : Fin k) := min (d i - (N+i.val)) N
  have hh (i : Fin k) (hi : i ∈ S) : S.card ≤ 3 * g i := by
    let j := S.min' ⟨i,hi⟩
    have hj : N+k ≤ d j := (mem_filter.mp (S.min'_mem _)).2
    have he := egSpacing hd j i (S.min'_le i hi)
    have hbound : S.card ≤ k-j.val := by
      rw [← Nat.card_Ico]
      exact card_le_card_of_injOn Fin.val (fun u hu => mem_Ico.mpr
        ⟨show j ≤ u from S.min'_le _ hu,u.isLt⟩) (fun _ _ _ _ e => Fin.ext e)
    unfold g
    omega
  calc
    S.card ^ 2 = ∑ _ ∈ S, S.card := by simp [sq]
    _ ≤ ∑ i ∈ S, 3 * g i := sum_le_sum hh
    _ ≤ ∑ i, 3 * g i := sum_le_univ_sum_of_nonneg (by intros; omega)
    _ = _ := (mul_sum _ _ _).symm

private lemma egCost {x y u n : ℝ} (hx : 0 < x) (hx' : x ≤ 4*n) (h : x+u ≤ y)
    (hu : 0 ≤ u) (hu' : u ≤ n) :
    u / (20*n^2) ≤ 1/x - 1/y := by
  have hn : 0 < n := by linarith
  have h0 : 0 < x+u := by linarith
  have hb : x*(x+u) ≤ 20*n^2 := by
    calc
      _ ≤ 4*n*(5*n) := by gcongr; linarith
      _ = _ := by ring
  calc
    _ ≤ u / (x*(x+u)) := div_le_div_of_nonneg_left hu (by positivity) hb
    _ = 1/x - 1/(x+u) := by field_simp; ring
    _ ≤ _ := sub_le_sub_left (one_div_le_one_div_of_le h0 h) _

private lemma egTotal {N k : ℕ} {C : ℝ} {d : Fin k → ℕ} (hn : 0 < N)
    (hc : 0 ≤ C) (hk : (k:ℝ) ≤ (Real.exp 1-1)*N + C) (hk' : k ≤ 3*N)
    (hd : StrictMono d) (hN : ∀ i, N ≤ d i) (hs : (∑ i, 1/(d i:ℚ)) = 1) :
    ((∑ i, min (d i - (N+i.val)) N : ℕ):ℝ) ≤ 20*(C+1)*N := by
  have hn' : 0 < (N:ℝ) := by positivity
  have h1 : ∑ i, 1/(d i:ℝ) = 1 := by
    simpa using congrArg (fun q : ℚ => (q:ℝ)) hs
  have hp (i : Fin k) :
      (min (d i - (N+i.val)) N : ℕ) / (20*(N:ℝ)^2) ≤
        1/((N:ℝ)+i.val) - 1/(d i:ℝ) := by
    have hle := egShift hd hN i
    apply egCost (by positivity)
    · exact_mod_cast (show N+i.val ≤ 4*N by omega)
    · exact_mod_cast (show N+i.val+min (d i - (N+i.val)) N ≤ d i by omega)
    · exact Nat.cast_nonneg _
    · exact Nat.cast_le.mpr (min_le_right _ _)
  have hm := sum_le_sum (s := univ) (fun i _ => hp i)
  rw [← sum_div, sum_sub_distrib,h1,← Nat.cast_sum] at hm
  have he := egLog hn' hc k hk
  have hq := hm.trans (sub_le_iff_le_add.mpr (show
      ∑ i : Fin k, 1 / ((N:ℝ) + i.val) ≤ (C+1)/N + 1 from
        he.trans (add_comm _ _).le))
  rw [div_le_iff₀ (by positivity)] at hq
  convert hq using 1
  field_simp

theorem Conjectures.Erdos.RedEgyptianBoundedOverheadRigidity : (by
  classical
  exact
    ∀ C : ℝ, 0 ≤ C → ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ k : ℕ, (k:ℝ) ≤ (Real.exp 1-1)*N + C →
      ∀ d : Fin k → ℕ, StrictMono d → (∀ i, N ≤ d i) →
        (∑ i, 1/(d i:ℚ))=1 →
        ((∑ i, min (d i - (N+i.val)) N : ℕ):ℝ) ≤ K*N ∧
        (((Finset.univ.filter fun i => N+k ≤ d i).card : ℝ)) ≤ K*Real.sqrt N) := by
  intro C hc
  refine ⟨60*(C+1),by positivity,⌈C⌉₊+1,?_⟩
  intro N hN k hk d hd hmin hsum
  have hC : C ≤ (N : ℝ) := (Nat.le_ceil C).trans (by exact_mod_cast (by omega : ⌈C⌉₊ ≤ N))
  have hn : 0 < N := by omega
  have hn' : 0 < (N:ℝ) := by positivity
  have hk' : k ≤ 3*N := by
    have h : (k:ℝ) ≤ 3*N := by
      nlinarith [Real.exp_one_lt_d9]
    exact_mod_cast h
  have h := egTotal hn hc hk hk' hd hmin hsum
  refine ⟨h.trans (by nlinarith),?_⟩
  have bound : ((Finset.univ.filter fun i => N+k ≤ d i).card : ℝ)^2 ≤
      3 * ((∑ i, min (d i - (N+i.val)) N : ℕ):ℝ) := by
    exact_mod_cast (egMany (N := N) hd hk')
  have hsq : 3 * (20*(C+1)*N) ≤ (60*(C+1)*Real.sqrt N)^2 := by
    rw [mul_pow,Real.sq_sqrt hn'.le]
    have he : 3 * (20*(C+1)) ≤ (60*(C+1))^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right he hn'.le]
  apply le_of_sq_le_sq _ (by positivity)
  exact bound.trans ((mul_le_mul_of_nonneg_left h (by norm_num)).trans hsq)
