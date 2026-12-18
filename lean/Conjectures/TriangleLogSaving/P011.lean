import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open scoped BigOperators Classical

def p011DirMul (f g : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ k ∈ Nat.divisors n, f k * g (n / k)

def p011Factor (m : ℕ) (b : ℤ) (n : ℕ) : ℤ :=
  if m < 2 then (if n = 1 then 1 else 0)
  else if 1 ≤ n ∧ n = m ^ (Nat.log m n) then
    let e : ℕ := Nat.log m n
    (∏ j ∈ Finset.range e, (b + (j : ℤ))) / (Nat.factorial e : ℤ)
  else 0

def p011Prod (b : ℕ → ℤ) (N : ℕ) : ℕ → ℤ :=
  Nat.rec (fun n => if n = 1 then (1 : ℤ) else 0)
    (fun k acc => if k + 1 < 2 then acc else p011DirMul acc (p011Factor (k + 1) (b (k + 1)))) N

lemma p011Prod_succ (b : ℕ → ℤ) (k : ℕ) :
    p011Prod b (k + 1) =
      if k + 1 < 2 then p011Prod b k
      else p011DirMul (p011Prod b k) (p011Factor (k + 1) (b (k + 1))) := by
  rfl

lemma p011Factor_one (m : ℕ) (b : ℤ) : p011Factor m b 1 = 1 := by
  unfold p011Factor
  by_cases hm : m < 2
  · simp [hm]
  · have hlog : Nat.log m 1 = 0 := Nat.log_one_right m
    have hpow : m ^ Nat.log m 1 = 1 := by rw [hlog]; simp
    simp [hm, hpow, Nat.factorial]

lemma p011Factor_self (m : ℕ) (b : ℤ) (hm : 2 ≤ m) : p011Factor m b m = b := by
  unfold p011Factor
  have hm0 : ¬ m < 2 := by omega
  have hm1 : 1 < m := by omega
  have hlog : Nat.log m m = 1 := by
    have h := Nat.log_pow (b := m) hm1 1
    simpa using h
  have hcond : 1 ≤ m ∧ m = m ^ Nat.log m m := by
    constructor
    · omega
    · rw [hlog]; simp
  rw [if_neg hm0, if_pos hcond]
  dsimp only
  rw [hlog]
  simp [Nat.factorial]

lemma p011Factor_zero_of_between (m : ℕ) (b : ℤ) (n : ℕ)
    (hm : 2 ≤ m) (h1 : 1 < n) (h2 : n < m) : p011Factor m b n = 0 := by
  unfold p011Factor
  have hm0 : ¬ m < 2 := by omega
  have hlog : Nat.log m n = 0 := Nat.log_of_lt h2
  have hne : n ≠ m ^ Nat.log m n := by
    rw [hlog, Nat.pow_zero]
    omega
  simp [hm0, hne]

lemma p011DirMul_factor_self (P : ℕ → ℤ) (b : ℤ) (m : ℕ) (hm : 2 ≤ m) :
    p011DirMul P (p011Factor m b) m = P m + P 1 * b := by
  unfold p011DirMul
  have hmpos : 0 < m := by omega
  have hmem_m : m ∈ Nat.divisors m := Nat.mem_divisors_self m (by omega)
  rw [← Finset.add_sum_erase (Nat.divisors m) (fun k => P k * p011Factor m b (m / k)) hmem_m]
  have hmm : m / m = 1 := Nat.div_self hmpos
  rw [hmm, p011Factor_one]
  have hmem_1 : 1 ∈ (Nat.divisors m).erase m := by
    rw [Finset.mem_erase]
    constructor
    · omega
    · exact Nat.one_mem_divisors.mpr (by omega)
  rw [← Finset.add_sum_erase ((Nat.divisors m).erase m) (fun k => P k * p011Factor m b (m / k)) hmem_1]
  have hm1 : m / 1 = m := Nat.div_one m
  have hFm : p011Factor m b m = b := p011Factor_self m b hm
  rw [hm1, hFm]
  have hrest : (∑ x ∈ ((Nat.divisors m).erase m).erase 1, P x * p011Factor m b (m / x)) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.mem_erase] at hx
    rw [Finset.mem_erase] at hx
    have hxdiv : x ∣ m := Nat.dvd_of_mem_divisors hx.2.2
    have hxne1 : x ≠ 1 := hx.1
    have hxnem : x ≠ m := hx.2.1
    have hxpos : 0 < x := Nat.pos_of_mem_divisors hx.2.2
    have hxlt : x < m := by
      have hle : x ≤ m := Nat.le_of_dvd hmpos hxdiv
      omega
    have hqxpos : 0 < m / x := Nat.div_pos (Nat.le_of_dvd hmpos hxdiv) hxpos
    have hqxne1 : m / x ≠ 1 := by
      intro hq
      have hxm : x = m := by
        have h := Nat.mul_div_cancel' hxdiv
        rw [hq, mul_one] at h
        exact h
      omega
    have hqx1 : 1 < m / x := by omega
    have hqxlt : m / x < m := by
      have hx1 : 1 < x := by omega
      exact Nat.div_lt_self hmpos hx1
    have hzero : p011Factor m b (m / x) = 0 := p011Factor_zero_of_between m b (m / x) hm hqx1 hqxlt
    rw [hzero, mul_zero]
  rw [hrest, add_zero]
  ring

lemma p011DirMul_factor_of_lt (P : ℕ → ℤ) (b : ℤ) (m n : ℕ)
    (hm : 2 ≤ m) (hn1 : 1 ≤ n) (hnlt : n < m) :
    p011DirMul P (p011Factor m b) n = P n := by
  unfold p011DirMul
  have hnpos : 0 < n := by omega
  have hnmem : n ∈ Nat.divisors n := Nat.mem_divisors_self n (by omega)
  rw [← Finset.add_sum_erase (Nat.divisors n) (fun k => P k * p011Factor m b (n / k)) hnmem]
  have hnn : n / n = 1 := Nat.div_self hnpos
  rw [hnn, p011Factor_one]
  have hrest : (∑ x ∈ (Nat.divisors n).erase n, P x * p011Factor m b (n / x)) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.mem_erase] at hx
    have hxdiv : x ∣ n := Nat.dvd_of_mem_divisors hx.2
    have hxne : x ≠ n := hx.1
    have hxpos : 0 < x := Nat.pos_of_mem_divisors hx.2
    have hxle : x ≤ n := Nat.le_of_dvd hnpos hxdiv
    have hxlt : x < n := by omega
    have hqxpos : 0 < n / x := Nat.div_pos hxle hxpos
    have hqxne1 : n / x ≠ 1 := by
      intro hq
      have hxn : x = n := by
        have h := Nat.mul_div_cancel' hxdiv
        rw [hq, mul_one] at h
        exact h
      omega
    have hqx1 : 1 < n / x := by omega
    have hqxlt : n / x < m := by
      have hle : n / x ≤ n := Nat.div_le_self n x
      omega
    have hzero : p011Factor m b (n / x) = 0 :=
      p011Factor_zero_of_between m b (n / x) hm hqx1 hqxlt
    rw [hzero, mul_zero]
  rw [hrest, add_zero, mul_one]

def p011State (d : ℕ → ℤ) : ℕ → ((ℕ → ℤ) × (ℕ → ℤ)) :=
  fun N => Nat.rec
    ((fun _ : ℕ => (0 : ℤ)), (fun n : ℕ => if n = 1 then (1 : ℤ) else 0))
    (fun k acc =>
      let prev := acc
      if k + 1 < 2 then prev
      else
        let c : ℤ := d (k + 1) - prev.2 (k + 1)
        (Function.update prev.1 (k + 1) c,
          p011DirMul prev.2 (p011Factor (k + 1) c))) N

def p011B (d : ℕ → ℤ) (m : ℕ) : ℤ := (p011State d m).1 m

lemma p011State_succ_zero (d : ℕ → ℤ) : p011State d 0 =
    ((fun _ : ℕ => (0 : ℤ)), (fun n : ℕ => if n = 1 then (1 : ℤ) else 0)) := by
  rfl

lemma p011State_succ_one (d : ℕ → ℤ) : p011State d 1 = p011State d 0 := by
  simp [p011State]

lemma p011State_snd_one (d : ℕ → ℤ) (N : ℕ) : (p011State d N).2 1 = 1 := by
  induction N with
  | zero => simp [p011State]
  | succ k ih =>
    by_cases h : k + 1 < 2
    · have hk0 : k = 0 := by omega
      subst hk0
      simp [p011State]
    · have hm : 2 ≤ k + 1 := by omega
      have hsnd : (p011State d (k + 1)).2 =
          p011DirMul (p011State d k).2
            (p011Factor (k + 1) (d (k + 1) - (p011State d k).2 (k + 1))) := by
        simp [p011State, h]
      rw [hsnd]
      rw [p011DirMul_factor_of_lt _ _ (k + 1) 1 hm (by omega) (by omega)]
      exact ih

lemma p011State_fst_succ (d : ℕ → ℤ) (k : ℕ) (hk : 1 ≤ k) :
    (p011State d (k + 1)).1 =
      Function.update (p011State d k).1 (k + 1)
        (d (k + 1) - (p011State d k).2 (k + 1)) := by
  have h : ¬ (k + 1 < 2) := by omega
  simp [p011State, h]

lemma p011B_zero (d : ℕ → ℤ) : p011B d 0 = 0 := by
  simp [p011B, p011State]

lemma p011B_one (d : ℕ → ℤ) : p011B d 1 = 0 := by
  simp [p011B, p011State]

lemma p011B_ge_two (d : ℕ → ℤ) {m : ℕ} (hm : 2 ≤ m) :
    p011B d m = d m - (p011State d (m - 1)).2 m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  rw [p011B, p011State_fst_succ d k hk, Function.update_self]
  rfl

lemma p011Prod_eq_state (d : ℕ → ℤ) (N : ℕ) :
    p011Prod (p011B d) N = (p011State d N).2 := by
  induction N with
  | zero => rfl
  | succ k ih =>
    rw [p011Prod_succ]
    by_cases h : k + 1 < 2
    · simp [p011State, h, ih]
    · have hm : 2 ≤ k + 1 := by omega
      have hk : 1 ≤ k := by omega
      have hsnd : (p011State d (k + 1)).2 =
          p011DirMul (p011State d k).2
            (p011Factor (k + 1) (d (k + 1) - (p011State d k).2 (k + 1))) := by
        simp [p011State, h]
      have hB : p011B d (k + 1) = d (k + 1) - (p011State d k).2 (k + 1) := by
        simpa [Nat.add_sub_cancel] using p011B_ge_two d (m := k + 1) hm
      simp [h, ih, hsnd, hB]

lemma p011Prod_succ_eq (b : ℕ → ℤ) {m : ℕ} (hm : 2 ≤ m) :
    p011Prod b m = p011DirMul (p011Prod b (m - 1)) (p011Factor m (b m)) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hk : ¬ (k + 1 < 2) := by omega
  rw [show k + 1 - 1 = k by omega]
  rw [p011Prod_succ, if_neg hk]

lemma p011Prod_one (b : ℕ → ℤ) (N : ℕ) : p011Prod b N 1 = 1 := by
  induction N with
  | zero => simp [p011Prod]
  | succ k ih =>
    rw [p011Prod_succ]
    by_cases h : k + 1 < 2
    · simp [h, ih]
    · have hm : 2 ≤ k + 1 := by omega
      have hconv : p011DirMul (p011Prod b k) (p011Factor (k + 1) (b (k + 1))) 1 =
          p011Prod b k 1 := by
        rw [p011DirMul_factor_of_lt _ _ (k + 1) 1 hm (by omega) (by omega)]
      simp [h, hconv, ih]

lemma p011Prod_congr {b1 b2 : ℕ → ℤ} :
    ∀ N : ℕ, (∀ k ≤ N, b1 k = b2 k) → p011Prod b1 N = p011Prod b2 N := by
  intro N
  induction N with
  | zero => intro h; simp [p011Prod]
  | succ k ih =>
    intro h
    rw [p011Prod_succ b1, p011Prod_succ b2]
    by_cases hlt : k + 1 < 2
    · have hle : ∀ j ≤ k, b1 j = b2 j := fun j hj => h j (by omega)
      have hk := ih hle
      simp [hlt, hk]
    · have hle : ∀ j ≤ k, b1 j = b2 j := fun j hj => h j (by omega)
      have hk := ih hle
      have hnew : b1 (k + 1) = b2 (k + 1) := h (k + 1) le_rfl
      simp [hlt, hk, hnew]

lemma p011State_prod_matches (d : ℕ → ℤ) (hd : d 1 = 1) :
    ∀ N : ℕ, 1 ≤ N → ∀ n : ℕ, 1 ≤ n → n ≤ N → (p011State d N).2 n = d n := by
  intro N
  induction N with
  | zero => intro h; omega
  | succ k ih =>
    intro hN n hn1 hnN
    by_cases hk0 : k = 0
    · subst hk0
      have hn : n = 1 := by omega
      subst hn
      rw [p011State_snd_one d 1, hd]
    · have hk : 1 ≤ k := by omega
      have hnot : ¬ (k + 1 < 2) := by omega
      have hsnd : (p011State d (k + 1)).2 =
          p011DirMul (p011State d k).2
            (p011Factor (k + 1) (d (k + 1) - (p011State d k).2 (k + 1))) := by
        simp [p011State, hnot]
      by_cases hneq : n = k + 1
      · subst hneq
        rw [hsnd]
        have hconv := p011DirMul_factor_self (p011State d k).2
            (d (k + 1) - (p011State d k).2 (k + 1)) (k + 1) (by omega)
        rw [hconv]
        have hP1 : (p011State d k).2 1 = 1 := p011State_snd_one d k
        rw [hP1]
        ring
      · have hnk : n ≤ k := by omega
        have hnlt : n < k + 1 := by omega
        rw [hsnd]
        have hconv := p011DirMul_factor_of_lt (p011State d k).2
            (d (k + 1) - (p011State d k).2 (k + 1)) (k + 1) n (by omega) hn1 hnlt
        rw [hconv]
        exact ih (by omega) n hn1 hnk

theorem Conjectures.TriangleLogSaving.P011 :
    ∀ (d : ℕ → ℤ), d 1 = 1 →
      let dirMul : (ℕ → ℤ) → (ℕ → ℤ) → (ℕ → ℤ) := fun f g n =>
        ∑ k ∈ Nat.divisors n, f k * g (n / k)
      let factor : ℕ → ℤ → (ℕ → ℤ) := fun m b n =>
        if m < 2 then (if n = 1 then 1 else 0)
        else if 1 ≤ n ∧ n = m ^ (Nat.log m n) then
          let e : ℕ := Nat.log m n
          (∏ j ∈ Finset.range e, (b + (j : ℤ))) / (Nat.factorial e : ℤ)
        else 0
      ∃! b : ℕ → ℤ,
        b 0 = 0 ∧ b 1 = 0 ∧
        ∀ N : ℕ, 1 ≤ N →
          let prodN : ℕ → ℤ :=
            Nat.rec (fun n => if n = 1 then (1 : ℤ) else 0)
              (fun k acc => if k + 1 < 2 then acc else dirMul acc (factor (k + 1) (b (k + 1)))) N
          ∀ n : ℕ, 1 ≤ n → n ≤ N → prodN n = d n := by
  intro d hd
  dsimp only
  change ∃! b : ℕ → ℤ,
    b 0 = 0 ∧ b 1 = 0 ∧
      ∀ N : ℕ, 1 ≤ N →
        ∀ n : ℕ, 1 ≤ n → n ≤ N → p011Prod b N n = d n
  refine ⟨p011B d, ?_, ?_⟩
  · refine ⟨p011B_zero d, p011B_one d, ?_⟩
    intro N hN n hn1 hnN
    rw [p011Prod_eq_state]
    exact p011State_prod_matches d hd N hN n hn1 hnN
  · intro b' hb'
    funext m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        rw [hb'.1, p011B_zero]
      · by_cases hm1 : m = 1
        · subst hm1
          rw [hb'.2.1, p011B_one]
        · have hm2 : 2 ≤ m := by omega
          have hpre : ∀ k < m, b' k = p011B d k := fun k hk => ih k hk
          have hcongr : p011Prod b' (m - 1) = p011Prod (p011B d) (m - 1) :=
            p011Prod_congr (b1 := b') (b2 := p011B d) (m - 1)
              (fun k hk => hpre k (by omega))
          have hb'm : p011Prod b' m m = d m := hb'.2.2 m (by omega) m (by omega) le_rfl
          have hb0m : p011Prod (p011B d) m m = d m := by
            rw [p011Prod_eq_state]
            exact p011State_prod_matches d hd m (by omega) m (by omega) le_rfl
          have hstep_b' : p011Prod b' m m = p011Prod b' (m - 1) m + b' m := by
            rw [p011Prod_succ_eq b' (by omega)]
            rw [p011DirMul_factor_self _ _ m (by omega)]
            rw [p011Prod_one b' (m - 1)]
            ring
          have hstep_b0 : p011Prod (p011B d) m m =
              p011Prod (p011B d) (m - 1) m + p011B d m := by
            rw [p011Prod_succ_eq (p011B d) (by omega)]
            rw [p011DirMul_factor_self _ _ m (by omega)]
            rw [p011Prod_one (p011B d) (m - 1)]
            ring
          have hP : p011Prod b' (m - 1) m = p011Prod (p011B d) (m - 1) m := by
            rw [hcongr]
          rw [hstep_b'] at hb'm
          rw [hstep_b0] at hb0m
          linarith
