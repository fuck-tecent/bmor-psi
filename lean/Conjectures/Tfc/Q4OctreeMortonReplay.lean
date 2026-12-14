import Mathlib

theorem Conjectures.Tfc.Q4OctreeMortonReplay : (by
  classical
  exact
    let V := Fin 3 → ℝ
    let decode := fun (depth code : ℕ) (i : Fin 3) =>
      (Finset.range depth).sum (fun j => if code.testBit (3*j+i.val) then 2^j else 0)
    ∀ (depth code : Fin 1863 → ℕ) (eligible : V → Prop) (ref : V),
      (∀ i, depth i ≤ 10 ∧ code i < 8^(depth i)) →
      let start := fun i : Fin 1863 => code i*8^(10-depth i)
      let stop := fun i : Fin 1863 => (code i+1)*8^(10-depth i)
      start 0 = 0 → stop (Fin.last 1862) = 8^10 →
      (∀ i : Fin 1862, stop i.castSucc = start i.succ) →
      (∀ i x, (∀ j : Fin 3,
        (decode (depth i) (code i) j : ℝ)/2^(depth i) ≤ x j ∧
        x j ≤ ((decode (depth i) (code i) j : ℝ)+1)/2^(depth i)) →
        eligible x → x=ref) →
      ∀ x : V, (∀ j, 0 ≤ x j ∧ x j ≤ 1) → eligible x → x=ref) := by
  intro V dec dep code eligible ref hd start stop h0 hend hadj hlocal x hx he
  have step (n c : ℕ) (i : Fin 3) :
      dec (n+1) c i = 2 * dec n (c/8) i + (if c.testBit i.val then 1 else 0 : ℝ) := by
    unfold dec
    rw [Finset.sum_range_succ', Finset.mul_sum]
    simp only [Nat.mul_zero, zero_add, pow_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    have hb : (c/8).testBit (3*j+i.val) = c.testBit (3*(j+1)+i.val) := by
      change (c/2^3).testBit _ = _
      rw [Nat.testBit_div_two_pow, show 3*j+i.val+3 = 3*(j+1)+i.val by omega]
    rw [hb, pow_succ']
    split <;> simp
  have chooseBits (f : Fin 3 → Bool) :
      ∃ v : ℕ, v < 8 ∧ ∀ i : Fin 3, v.testBit i.val = f i := by
    have all : ∀ a b d : Bool, ∃ v : Fin 8,
        v.val.testBit 0 = a ∧ v.val.testBit 1 = b ∧ v.val.testBit 2 = d := by decide
    obtain ⟨v, h, k, l⟩ := all (f 0) (f 1) (f 2)
    refine ⟨v.val, v.isLt, ?_⟩
    intro i
    fin_cases i
    · exact h
    · exact k
    · exact l
  let box := fun (n c : ℕ) => ∀ i : Fin 3,
    (dec n c i : ℝ) ≤ x i * 2^n ∧ x i * 2^n ≤ (dec n c i : ℝ)+1
  have cover (n : ℕ) : ∃ c : ℕ, c < 8^n ∧ box n c := by
    induction n with
    | zero =>
      refine ⟨0, by simp, fun i => ?_⟩
      simpa [dec] using hx i
    | succ n ih =>
      obtain ⟨c, hc, hbox⟩ := ih
      let f : Fin 3 → Bool := fun i => decide ((dec n c i : ℝ)*2+1 ≤ x i * 2^(n+1))
      obtain ⟨v,hv,hbit⟩ := chooseBits f
      refine ⟨8*c+v, by rw [pow_succ]; omega, fun i => ?_⟩
      have hb : (8*c+v).testBit i.val = f i := by
        have hm : (8*c+v) % 2^3 = v := by omega
        have ht := Nat.testBit_mod_two_pow (8*c+v) 3 i.val
        rw [hm, hbit, decide_eq_true i.isLt, Bool.true_and] at ht
        exact ht.symm
      rw [step, hb, show (8*c+v)/8 = c by omega]
      have hi := hbox i
      unfold f
      by_cases h : (dec n c i : ℝ)*2+1 ≤ x i * 2^(n+1)
      · simp only [h, decide_true, ↓reduceIte]
        rw [pow_succ] at h ⊢
        constructor <;> linarith
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
        rw [pow_succ] at h ⊢
        constructor <;> linarith
  have parent (d c : ℕ) (h : box (d+1) c) : box d (c/8) := by
    intro i
    have hi := h i
    rw [step, pow_succ] at hi
    split at hi <;> constructor <;> linarith
  have prefixBox (d k c : ℕ) (h : box (d+k) c) : box d (c/8^k) := by
    induction k generalizing c with
    | zero => simpa using h
    | succ k ih =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      exact ih (c/8) (parent (d+k) c h)
  obtain ⟨c, hc, hb⟩ := cover 10
  have find (i : Fin 1863) (hlt : c < stop i) :
      ∃ j : Fin 1863, start j ≤ c ∧ c < stop j := by
    induction i using Fin.induction with
    | zero => exact ⟨0, by rw [h0]; exact Nat.zero_le _, hlt⟩
    | succ i ih =>
      by_cases h : start i.succ ≤ c
      · exact ⟨i.succ, h, hlt⟩
      · exact ih (by rw [hadj]; exact Nat.lt_of_not_le h)
  obtain ⟨j, lo, hi⟩ := find (Fin.last 1862) (by rw [hend]; exact hc)
  have eq : c / 8^(10-dep j) = code j := Nat.div_eq_of_lt_le lo hi
  have hj := prefixBox (dep j) (10-dep j) c (by rw [Nat.add_sub_of_le (hd j).1]; exact hb)
  rw [eq] at hj
  refine hlocal j x (fun i => ?_) he
  exact ⟨(div_le_iff₀ (by positivity)).2 (hj i).1, (le_div_iff₀ (by positivity)).2 (hj i).2⟩
