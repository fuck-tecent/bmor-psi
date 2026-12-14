import Mathlib
open Finset
private theorem compareD (a d n b : ℝ) (ha : 0 < a) (hd : 0 ≤ d) (hd' : d ≤ a+1)
    (ha4 : 4 ≤ a) (hn : 0 < n) (hb : 0 < b) :
    b/32*n*d^3 ≤ a^3/2*(b*(n/2)) := by
  have h : d^3 ≤ (2*a)^3 := by gcongr; linarith
  nlinarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ n*b by positivity)]
set_option maxHeartbeats 750000 in

theorem Conjectures.Goldbach.LinnikThreeCarryExceptionTransfer : (by
  classical
  exact
    let w : ℕ → ℝ := fun p => if p.Prime then Real.log (p : ℝ) else 0
    let R : ℕ → ℝ := fun m => ∑ p ∈ Finset.range (m+1), w p * w (m-p)
    let d : (Fin 3 → ℕ) → ℕ := fun e => 2*2^(e 0) + 2^(e 1) + 2^(e 2)
    let L := fun n : ℕ => Nat.log 2 n / 4
    let S := fun n : ℕ =>
      let A := Fintype.piFinset (fun _ : Fin 3 => Finset.Icc 1 (L n))
      ∑ e ∈ A.filter (fun e => d e + 4 ≤ n), R (n-d e)
    ∀ (X : ℕ) (b : ℝ), 65536 ≤ X → 0 < b →
      let B := fun Y : ℕ => (Finset.Ioc (Y/2) Y).filter fun m =>
        Even m ∧ R m < b * (m : ℝ)
      ((Finset.Ioc X (2*X)).filter fun n => Even n ∧
        S n < b/32 * (n : ℝ) * (L n : ℝ)^3).card ≤
          2 * ((B X).card + (B (2*X)).card)) := by
  classical
  intro w R d L S X b hX hb B
  let A := Fintype.piFinset (fun _ : Fin 3 => Icc 1 (L X))
  let E := (Ioc X (2*X)).filter fun n => Even n ∧ S n < b/32*(n:ℝ)*(L n:ℝ)^3
  let U := B X ∪ B (2*X)
  have ca : A.card = (L X)^3 := by simp [A,Fintype.card_piFinset]
  have ll : 4 ≤ L X := by
    have h : 16 ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by decide) hX
    unfold L; omega
  have hd (e : Fin 3 → ℕ) (he : e ∈ A) : 2*d e ≤ X ∧ Even (d e) := by
    have k (j : Fin 3) := mem_Icc.mp (Fintype.mem_piFinset.mp he j)
    have k' (j : Fin 3) : (2:ℕ)^(e j) ≤ 2^(L X) := Nat.pow_le_pow_right (by decide) (k j).2
    have hx : (2:ℕ)^(L X+3) ≤ X :=
      (Nat.pow_le_pow_right (by decide) (show L X+3 ≤ Nat.log 2 X by unfold L at *; omega)).trans
        (Nat.pow_log_le_self 2 (by omega))
    rw [pow_add] at hx
    have hv (j : Fin 3) : Even (2^(e j)) := even_two.pow_of_ne_zero (by have := k j; omega)
    unfold d
    exact ⟨by have := k' 0; have := k' 1; have := k' 2; omega,
      ((even_two.mul_right _).add (hv 1)).add (hv 2)⟩
  have wn (p : ℕ) : 0 ≤ w p := by
    unfold w; split
    · rename_i h
      exact Real.log_nonneg (by exact_mod_cast h.one_le)
    · exact le_rfl
  have rn (m : ℕ) : 0 ≤ R m := sum_nonneg fun _ _ => mul_nonneg (wn _) (wn _)
  have row (n : ℕ) (hn : n ∈ E) :
      A.card ≤ 2 * (A.filter fun e => n-d e ∈ U).card := by
    obtain ⟨hi,hn',hs⟩ := mem_filter.mp hn
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hi
    have l₁ : L X ≤ L n := Nat.div_le_div_right (Nat.log_mono_right h₁.le)
    have l₂ : L n ≤ L X+1 := by
      have h := Nat.log_mono_right (b := 2) h₂
      rw [mul_comm 2 X, Nat.log_mul_base (by decide) (by omega)] at h
      unfold L; omega
    let G := A.filter fun e => n-d e ∉ U
    have bound : (G.card:ℝ)*(b*((n:ℝ)/2)) ≤ S n := by
      rw [← nsmul_eq_mul,← sum_const]
      unfold S
      refine le_trans (b := ∑ e ∈ G,R (n-d e)) (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => rn _))
      · intro e he
        obtain ⟨ha,hg⟩ := mem_filter.mp he
        obtain ⟨hl,he'⟩ := hd e ha
        have hg' : b * ((n-d e:ℕ):ℝ) ≤ R (n-d e) := by
          by_contra! bad
          apply hg
          apply mem_union.mpr
          by_cases hx : n-d e ≤ X
          · exact Or.inl (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hx⟩,(Nat.even_sub (by omega)).mpr (iff_of_true hn' he'),bad⟩)
          · exact Or.inr (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,(Nat.even_sub (by omega)).mpr (iff_of_true hn' he'),bad⟩)
        apply le_trans _ hg'
        apply mul_le_mul_of_nonneg_left _ hb.le
        rw [div_le_iff₀ (by norm_num : (0:ℝ)<2)]
        exact_mod_cast (show n ≤ (n-d e)*2 by omega)
      · intro e he
        have ha := (mem_filter.mp he).1
        have hl := (hd e ha).1
        refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun j => ?_),by omega⟩
        exact Icc_subset_Icc le_rfl l₁ (Fintype.mem_piFinset.mp ha j)
    have h := (bound.trans_lt hs).trans_le (compareD (L X) (L n) n b
      (by exact_mod_cast (show 0 < L X by omega)) (by positivity)
      (by exact_mod_cast l₂) (by exact_mod_cast ll) (by exact_mod_cast (show 0 < n by omega)) hb)
    have k := lt_of_mul_lt_mul_right h (by positivity)
    have gc : G.card * 2 < A.card := by
      rw [ca]
      exact_mod_cast (lt_div_iff₀ (by norm_num : (0:ℝ)<2)).mp k
    have hs' : (A.filter fun e => n-d e ∈ U).card + G.card = A.card := card_filter_add_card_filter_not _
    omega
  have col (e : Fin 3 → ℕ) (he : e ∈ A) :
      (E.filter fun n => n-d e ∈ U).card ≤ U.card := by
    apply card_le_card_of_injOn (fun n => n-d e) (fun n hn => (mem_filter.mp hn).2)
    intro n hn m hm eq
    have h₁ := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hn).1).1).1
    have h₂ := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hm).1).1).1
    have h := (hd e he).1
    dsimp at eq; omega
  have dbl : (∑ n ∈ E,(A.filter fun e => n-d e ∈ U).card) =
      ∑ e ∈ A,(E.filter fun n => n-d e ∈ U).card := by
    simp only [Finset.card_filter]
    rw [sum_comm]
  change E.card ≤ _
  apply le_of_mul_le_mul_left _ (show 0 < A.card by rw [ca]; exact pow_pos (by omega) _)
  calc
    _ = ∑ _n ∈ E,A.card := by simp [mul_comm]
    _ ≤ ∑ n ∈ E,2*(A.filter fun e => n-d e ∈ U).card := sum_le_sum row
    _ = 2 * ∑ e ∈ A,(E.filter fun n => n-d e ∈ U).card := by rw [← mul_sum,dbl]
    _ ≤ 2 * ∑ _e ∈ A,U.card := Nat.mul_le_mul_left _ (sum_le_sum col)
    _ = A.card*(2*U.card) := by rw [sum_const,smul_eq_mul]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (card_union_le _ _))
