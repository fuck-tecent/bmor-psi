import Mathlib

set_option maxHeartbeats 1800000 in
theorem Conjectures.Erdos.BealStollHalvingOperatorAndHilbertReciprocity : ((∀ (a b c : ℤ) (p : ℕ), Odd p →
  let H := a ^ 4 - a ^ 3 * b + a ^ 2 * b ^ 2 - a * b ^ 3 + b ^ 4
  (a + b) * H = a ^ 5 + b ^ 5 ∧
  5 * (a ^ 2 + b ^ 2) ^ 2 = 4 * H + (a + b) ^ 4 ∧
  (a ^ 5 + b ^ 5 = c ^ p → Int.gcd a b = 1 → ¬ (5 : ℤ) ∣ c → Int.gcd (a + b) H = 1) ∧
  (∀ u v : ℤ, a + b = u ^ p → H = v ^ p → u ≠ 0 →
    let X := (v : ℚ) / (u : ℚ) ^ 4
    let Y := ((a ^ 2 + b ^ 2 : ℤ) : ℚ) / ((a + b : ℤ) : ℚ) ^ 2
    5 * Y ^ 2 = 4 * X ^ p + 1 ∧ (X = 1 ∧ (Y = 1 ∨ Y = -1) → a * b = 0))) ∧
(∀ g : ℕ,
  let M := fun (w : Fin g → ZMod 2) (i : Fin g) =>
    w i + if Odd i.val then
      w ⟨(i.val - 1) / 2, Nat.lt_of_le_of_lt (Nat.div_le_self _ 2)
        (Nat.lt_of_le_of_lt (Nat.sub_le _ 1) i.isLt)⟩ else 0
  let star : Fin g → ZMod 2 := fun i => if Even (padicValNat 2 (i.val + 1)) then 1 else 0
  (∀ v w, M (v + w) = M v + M w) ∧
  (∀ (c : ZMod 2) w, M (c • w) = c • M w) ∧ Function.Bijective M ∧
  (∀ hg : 0 < g,
    let e : Fin g → ZMod 2 := Pi.single (⟨g - 1, Nat.sub_lt hg Nat.one_pos⟩ : Fin g) 1
    M e = e) ∧
  M star = (fun _ => 1) ∧ (∀ w, M w = (fun _ => 1) ↔ w = star)) ∧
(let L5 : Matrix (Fin 4) (Fin 3) (ZMod 2) := !![1,1,0; 1,0,1; 0,0,0; 1,1,0]
 let h_inf : Fin 4 → ZMod 2 := ![0,1,1,1]
 let h_1 : Fin 4 → ZMod 2 := ![1,1,1,1]
 let h_2 : Fin 4 → ZMod 2 := ![0,0,0,1]
 let parity := fun e : Fin 3 → ZMod 2 => e 0 + e 1 + e 2 = 0
 (∀ e, parity e → L5.mulVec e = 0 → e = 0) ∧
 (¬ ∃ e, parity e ∧ L5.mulVec e = h_inf) ∧
 (¬ ∃ e, parity e ∧ L5.mulVec e = h_1) ∧
 (¬ ∃ e, parity e ∧ L5.mulVec e = h_2))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b c p _
    let H := a ^ 4 - a ^ 3 * b + a ^ 2 * b ^ 2 - a * b ^ 3 + b ^ 4
    have h₁ : (a + b) * H = a ^ 5 + b ^ 5 := by dsimp [H]; ring
    have h₂ : 5 * (a ^ 2 + b ^ 2) ^ 2 = 4 * H + (a + b) ^ 4 := by dsimp [H]; ring
    refine ⟨h₁, h₂, ?_, ?_⟩
    · intro hc hg hn
      have h5 : Prime (5 : ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 5)
      have hnd : ¬ (5 : ℤ) ∣ a + b := by
        intro hd
        have he : (5 : ℤ) ∣ c ^ p := by
          rw [← hc, ← h₁]
          exact dvd_mul_of_dvd_left hd H
        exact hn (h5.dvd_of_dvd_pow he)
      have hs : IsCoprime (a + b) (5 : ℤ) := by
        have hn0 : (a + b) % 5 ≠ 0 := fun h => hnd (Int.dvd_of_emod_eq_zero h)
        rcases (show (a + b) % 5 = 1 ∨ (a + b) % 5 = 2 ∨ (a + b) % 5 = 3 ∨
                     (a + b) % 5 = 4 by omega) with h | h | h | h
        · exact ⟨1, -((a + b) / 5), by omega⟩
        · exact ⟨-2, 2 * ((a + b) / 5) + 1, by omega⟩
        · exact ⟨2, -2 * ((a + b) / 5) - 1, by omega⟩
        · exact ⟨-1, (a + b) / 5 + 1, by omega⟩
      have hb : IsCoprime (a + b) b := by
        obtain ⟨x, y, hxy⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hg
        exact ⟨x, y - x, by linear_combination hxy⟩
      have hcop : IsCoprime (a + b) (5 * b ^ 4) := hs.mul_right hb.pow_right
      obtain ⟨x, y, hxy⟩ := hcop
      apply Int.isCoprime_iff_gcd_eq_one.mp
      refine ⟨x - y * (a ^ 3 - 2 * a ^ 2 * b + 3 * a * b ^ 2 - 4 * b ^ 3), y, ?_⟩
      linear_combination hxy
    · intro u v hu hv hu0
      have hv' : (H : ℚ) = (v : ℚ) ^ p := by exact_mod_cast hv
      have hu' : (a : ℚ) + b = (u : ℚ) ^ p := by exact_mod_cast hu
      have huq : (u : ℚ) ≠ 0 := by exact_mod_cast hu0
      have hne : (a : ℚ) + b ≠ 0 := by rw [hu']; exact pow_ne_zero p huq
      have hpow : ((v : ℚ) / (u : ℚ) ^ 4) ^ p = (H : ℚ) / ((a : ℚ) + b) ^ 4 := by
        rw [div_pow, ← pow_mul, mul_comm 4 p, pow_mul, ← hu', ← hv']
      have hq : 5 * ((a : ℚ) ^ 2 + (b : ℚ) ^ 2) ^ 2 =
          4 * (H : ℚ) + ((a : ℚ) + b) ^ 4 := by exact_mod_cast h₂
      dsimp only
      push_cast
      constructor
      · rw [hpow, div_pow, ← pow_mul, show 2 * 2 = (4 : ℕ) by decide]
        field_simp
        linarith only [hq]
      · rintro ⟨_, hY | hY⟩
        · have he := (div_eq_iff (pow_ne_zero 2 hne)).mp hY
          have hz : (a : ℚ) * b = 0 := by linarith only [he]
          exact_mod_cast hz
        · have he := (div_eq_iff (pow_ne_zero 2 hne)).mp hY
          exfalso
          linarith only [he, sq_nonneg (a : ℚ), sq_nonneg (b : ℚ), sq_pos_of_ne_zero hne]
  · intro g
    let j : Fin g → Fin g := fun i =>
      ⟨(i.val - 1) / 2, Nat.lt_of_le_of_lt (Nat.div_le_self _ 2)
         (Nat.lt_of_le_of_lt (Nat.sub_le _ 1) i.isLt)⟩
    let M := fun (w : Fin g → ZMod 2) (i : Fin g) =>
      w i + if Odd i.val then w (j i) else 0
    let w₀ : Fin g → ZMod 2 := fun i => if Even (padicValNat 2 (i.val + 1)) then 1 else 0
    have lower (i : Fin g) (hi : Odd i.val) : (j i).val < i.val := by
      dsimp [j]
      rw [Nat.odd_iff] at hi
      omega
    have inj : Function.Injective M := by
      intro v w hvw
      funext i
      suffices h : ∀ n : ℕ, ∀ k : Fin g, k.val = n → v k = w k from h i.val i rfl
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro k hk
        have h := congrFun hvw k
        by_cases ho : Odd k.val
        · have he := ih (j k).val (by rw [← hk]; exact lower k ho) (j k) rfl
          simp only [M, ho, ↓reduceIte, he] at h
          exact add_right_cancel h
        · simpa only [M, ho, ↓reduceIte, add_zero] using h
    have hstar : M w₀ = (fun _ => 1) := by
      funext i
      by_cases ho : Odd i.val
      · have he : i.val + 1 = 2 * ((j i).val + 1) := by
          dsimp [j]
          rw [Nat.odd_iff] at ho
          omega
        have hv : padicValNat 2 (i.val + 1) = 1 + padicValNat 2 ((j i).val + 1) := by
          rw [he, Nat.padicValNat_def, Nat.padicValNat_def,
            Nat.multiplicity_mul (by decide : (2 : ℕ) ≠ 0) (by omega : (j i).val + 1 ≠ 0),
            Nat.multiplicity_self (by decide : 1 < (2 : ℕ))]
        have flip : Even (1 + padicValNat 2 ((j i).val + 1)) ↔
            ¬ Even (padicValNat 2 ((j i).val + 1)) := by
          rw [Nat.even_iff, Nat.even_iff]
          omega
        by_cases h : Even (padicValNat 2 ((j i).val + 1))
        · simp [M, w₀, ho, hv, flip, h]
        · simp [M, w₀, ho, hv, flip, h]
      · have hd : ¬ 2 ∣ i.val + 1 := by rw [Nat.odd_iff] at ho; omega
        have hv : padicValNat 2 (i.val + 1) = 0 := by
          rw [Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd hd]
        simp [M, w₀, ho, hv]
    refine ⟨?_, ?_, ⟨inj, Finite.surjective_of_injective inj⟩, ?_, hstar, ?_⟩
    · intro v w
      change M (v + w) = M v + M w
      funext i
      by_cases hi : Odd i.val
      · simp only [M, Pi.add_apply, hi, ↓reduceIte]
        abel
      · simp [M, hi]
    · intro c w
      change M (c • w) = c • M w
      funext i
      by_cases hi : Odd i.val
      · simp [M, hi, mul_add]
      · simp [M, hi]
    · intro hg
      let k : Fin g := ⟨g - 1, Nat.sub_lt hg Nat.one_pos⟩
      let e : Fin g → ZMod 2 := Pi.single k 1
      change M e = e
      funext i
      by_cases hi : Odd i.val
      · have ne : j i ≠ k := by
          have hl := lower i hi
          intro he
          rw [he] at hl
          dsimp [k] at hl
          omega
        have hz : e (j i) = 0 := Pi.single_eq_of_ne ne _
        simp [M, hi, hz]
      · simp [M, hi]
    · intro w
      change M w = (fun _ => 1) ↔ w = w₀
      rw [← hstar, inj.eq_iff]
  · let L : Matrix (Fin 4) (Fin 3) (ZMod 2) := !![1,1,0; 1,0,1; 0,0,0; 1,1,0]
    have row (e : Fin 3 → ZMod 2) :
        L.mulVec e 0 = e 0 + e 1 ∧ L.mulVec e 1 = e 0 + e 2 ∧
        L.mulVec e 2 = 0 ∧ L.mulVec e 3 = e 0 + e 1 := by
      simp [L, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro e he heq
      change L.mulVec e = 0 at heq
      have ha := row e
      rw [heq] at ha
      have test : ∀ x y z : ZMod 2, x + y + z = 0 → 0 = x + y → 0 = x + z →
          x = 0 ∧ y = 0 ∧ z = 0 := by decide
      obtain ⟨h0, h1, h2⟩ := test (e 0) (e 1) (e 2) he ha.1 ha.2.1
      funext i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
    · rintro ⟨e, _, h⟩
      have he : L.mulVec e 2 = 1 := congrFun h 2
      exact zero_ne_one ((row e).2.2.1.symm.trans he)
    · rintro ⟨e, _, h⟩
      have he : L.mulVec e 2 = 1 := congrFun h 2
      exact zero_ne_one ((row e).2.2.1.symm.trans he)
    · rintro ⟨e, _, h⟩
      have he : L.mulVec e 0 = 0 := congrFun h 0
      have hf : L.mulVec e 3 = 1 := congrFun h 3
      exact zero_ne_one (he.symm.trans ((row e).1.trans ((row e).2.2.2.symm.trans hf)))
