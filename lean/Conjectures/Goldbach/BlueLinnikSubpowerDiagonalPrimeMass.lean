import Mathlib
import Conjectures.Goldbach.BlueSubpowerLinnikTripleDiagonalCount

theorem Conjectures.Goldbach.BlueLinnikSubpowerDiagonalPrimeMass : (by
  classical
  exact
    let w := fun p : ℕ => if p.Prime then Real.log (p : ℝ) else 0
    let s := fun (a : Fin 3 → ℕ) => ∑ i, (2 : ℕ)^(a i)
    ∀ ε : ℝ, 0<ε → ∃ N₀ : ℕ, 16≤N₀ ∧ ∀ N≥N₀, Even N →
      ∀ L : ℕ, (Nat.log 2 N)^3 ≤ L^4 → L≤Nat.log 2 N →
        let K := Fintype.piFinset (fun _ : Fin 3 => Finset.Icc 1 L)
        let P := (K.product K).filter (fun z => s z.1 = s z.2)
        (∑ z ∈ P, ∑ m ∈ (Finset.range (N+1)).filter Odd,
           w (m-s z.1)*w (m-s z.2)) ≤ ε*(N : ℝ)*(L : ℝ)^6) := by
  classical
  intro w s ε hε
  let B : ℕ := max 1 ⌈(144/ε)^4⌉₊
  refine ⟨max 16 (2^B),le_max_left ..,?_⟩
  intro N hN _ L hL _ K P
  let k := Nat.log 2 N
  have hN16 : 16 ≤ N := (le_max_left ..).trans hN
  have hNreal : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hBk : B ≤ k := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr ((le_max_right ..).trans hN)
  have hkpos : 1 ≤ k := (le_max_left 1 _).trans hBk
  have hlog : Real.log N ≤ 2*(k:ℝ) := by
    have hnat := (Nat.lt_pow_succ_log_self (by decide : 1<2) N).le
    have h := Real.log_le_log (by positivity : (0:ℝ)<N) (show (N:ℝ)≤(2:ℝ)^(k+1) by exact_mod_cast hnat)
    rw [Real.log_pow] at h
    have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hkpos
    push_cast at h
    linarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ (k:ℝ)+1 by positivity)]
  have hw (t : ℕ) (ht : t ≤ N) : 0 ≤ w t ∧ w t ≤ 2*(k:ℝ) := by
    dsimp [w]
    split_ifs with hp
    · exact ⟨Real.log_nonneg (by exact_mod_cast hp.one_le),
        (Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast ht)).trans hlog⟩
    · exact ⟨le_rfl,by positivity⟩
  have each (z : (Fin 3 → ℕ) × (Fin 3 → ℕ)) :
      (∑ m ∈ (Finset.range (N+1)).filter Odd, w (m-s z.1)*w (m-s z.2)) ≤
        ((N:ℝ)+1)*(2*(k:ℝ))^2 := by
    calc
      _ ≤ ∑ _m ∈ (Finset.range (N+1)).filter Odd, (2*(k:ℝ))^2 := by
        apply Finset.sum_le_sum
        intro m hm
        have h : m ≤ N := by have := Finset.mem_range.mp (Finset.mem_filter.mp hm).1; omega
        rw [sq]
        exact mul_le_mul (hw _ ((Nat.sub_le ..).trans h)).2 (hw _ ((Nat.sub_le ..).trans h)).2
          (hw _ ((Nat.sub_le ..).trans h)).1 (by positivity)
      _ ≤ _ := by
        simp only [Finset.sum_const,nsmul_eq_mul]
        gcongr
        exact_mod_cast (Finset.card_filter_le (Finset.range (N+1)) Odd).trans_eq (Finset.card_range _)
  have hcard : (P.card:ℝ) ≤ 18*(L:ℝ)^3 := by
    exact_mod_cast Conjectures.Goldbach.BlueSubpowerLinnikTripleDiagonalCount L
  have hsmall : 144*(k:ℝ)^2 ≤ ε*(L:ℝ)^3 := by
    have hbase : (144/ε)^4 ≤ (k:ℝ) := (Nat.le_ceil _).trans
      (by exact_mod_cast ((le_max_right ..).trans hBk : ⌈(144/ε)^4⌉₊ ≤ k))
    rw [div_pow,div_le_iff₀ (by positivity)] at hbase
    have hkL : (k:ℝ)^3 ≤ (L:ℝ)^4 := by exact_mod_cast hL
    apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by positivity)
    calc
      _ = (144:ℝ)^4*(k:ℝ)^8 := by ring
      _ ≤ ((k:ℝ)*ε^4)*(k:ℝ)^8 := mul_le_mul_of_nonneg_right hbase (by positivity)
      _ = ε^4*((k:ℝ)^3)^3 := by ring
      _ ≤ ε^4*((L:ℝ)^4)^3 := by gcongr
      _ = _ := by ring
  calc
    _ ≤ ∑ _z ∈ P, ((N:ℝ)+1)*(2*(k:ℝ))^2 := Finset.sum_le_sum fun z _ => each z
    _ = (P.card:ℝ)*(((N:ℝ)+1)*(2*(k:ℝ))^2) := by simp
    _ ≤ (18*(L:ℝ)^3)*((2*(N:ℝ))*(2*(k:ℝ))^2) := by gcongr <;> linarith
    _ = ((N:ℝ)*(L:ℝ)^3)*(144*(k:ℝ)^2) := by ring
    _ ≤ ((N:ℝ)*(L:ℝ)^3)*(ε*(L:ℝ)^3) := mul_le_mul_of_nonneg_left hsmall (by positivity)
    _ = _ := by ring
