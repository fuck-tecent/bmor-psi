import Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.RelativeSzemeredi
import Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.LinearForms
import Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.PrimeDensity

namespace GreenTao
noncomputable section
open Finset BigOperators

/-! ## Assembly: from the interface blocks to the frozen statement -/

/-- `Finset.filter` cardinality does not depend on the decidability instance. -/
theorem filter_card_congr_dec {α : Type*} (s : Finset α) (P : α → Prop)
    (d1 d2 : DecidablePred P) :
    (@Finset.filter α P d1 s).card = (@Finset.filter α P d2 s).card := by
  congr 1
  ext x
  simp only [Finset.mem_filter]

/-- Sums over `ZMod N` of a function of the canonical representative. -/
theorem sum_zmod_val_eq (N : ℕ) [NeZero N] (F : ℕ → ℝ) :
    ∑ x : ZMod N, F x.val = ∑ n ∈ range N, F n := by
  refine Finset.sum_nbij' (fun x => x.val) (fun n => (n : ZMod N)) ?_ ?_ ?_ ?_ ?_
  · intro x _
    exact Finset.mem_range.mpr (ZMod.val_lt x)
  · intro n _
    exact Finset.mem_univ _
  · intro x _
    exact ZMod.natCast_zmod_val x
  · intro n hn
    exact ZMod.val_cast_of_lt (Finset.mem_range.mp hn)
  · intro x _
    rfl

/-- Integer lift of a residue: `((y.val : ℤ) : ZMod N) = y`. -/
theorem intCast_val_eq (N : ℕ) [NeZero N] (y : ZMod N) : (((y.val : ℕ) : ℤ) : ZMod N) = y := by
  rw [Int.cast_natCast]
  exact ZMod.natCast_zmod_val y

/-- Wraparound removal: a progression of residues whose representatives all lie in the window
`2 v < N` is a genuine progression of natural numbers (possibly reversed). -/
theorem wrap_ap (N k : ℕ) [NeZero N] (hk : 1 ≤ k) (P : ℕ → Prop) (x d : ZMod N) (hd : d ≠ 0)
    (hwin : ∀ j < k, 2 * (x + (j : ZMod N) * d).val < N ∧ P (x + (j : ZMod N) * d).val) :
    ∃ a e : ℕ, 1 ≤ e ∧ ∀ j < k, P (a + j * e) := by
  set v : ℕ → ℕ := fun j => (x + (j : ZMod N) * d).val with hv
  set D : ℤ := if 2 * d.val < N then (d.val : ℤ) else (d.val : ℤ) - N with hD
  have hDcast : ((D : ℤ) : ZMod N) = d := by
    by_cases h : 2 * d.val < N
    · simp only [hD, h, ↓reduceIte]
      exact intCast_val_eq N d
    · simp only [hD, h, ↓reduceIte]
      push_cast
      rw [ZMod.natCast_self, sub_zero]
      exact ZMod.natCast_zmod_val d
  have hdlt : d.val < N := ZMod.val_lt d
  have hDb : 2 * |D| ≤ (N : ℤ) := by
    by_cases h : 2 * d.val < N
    · simp only [hD, h, ↓reduceIte]
      rw [abs_of_nonneg (by positivity)]
      omega
    · simp only [hD, h, ↓reduceIte]
      rw [abs_of_nonpos (by omega)]
      omega
  have hstep : ∀ j, j + 1 < k → (v (j + 1) : ℤ) = v j + D := by
    intro j hj
    have h1 := (hwin (j + 1) hj).1
    have h0 := (hwin j (by omega)).1
    have hcast : (((v (j + 1) : ℤ) - v j - D : ℤ) : ZMod N) = 0 := by
      push_cast
      rw [hDcast]
      simp only [hv]
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      push_cast
      ring
    have hdvd : (N : ℤ) ∣ ((v (j + 1) : ℤ) - v j - D) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp hcast
    have habs : |((v (j + 1) : ℤ) - v j - D)| < (N : ℤ) := by
      have e1 : (2 * v (j + 1) : ℤ) < N := by exact_mod_cast h1
      have e0 : (2 * v j : ℤ) < N := by exact_mod_cast h0
      have hD1 := le_abs_self D
      have hD2 := neg_abs_le D
      rw [abs_lt]
      constructor <;> omega
    have := Int.eq_zero_of_abs_lt_dvd hdvd habs
    linarith
  have hform : ∀ j, j < k → (v j : ℤ) = v 0 + j * D := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      rw [hstep j hj, ih (by omega)]
      push_cast
      ring
  have hDne : D ≠ 0 := by
    intro h0
    by_cases h : 2 * d.val < N
    · simp only [hD, h, ↓reduceIte] at h0
      have : d.val = 0 := by exact_mod_cast h0
      exact hd ((ZMod.val_eq_zero d).mp this)
    · simp only [hD, h, ↓reduceIte] at h0
      omega
  rcases lt_or_gt_of_ne hDne with hneg | hpos
  · refine ⟨v (k - 1), (-D).toNat, by omega, ?_⟩
    intro j hj
    have hk1 : k - 1 - j < k := by omega
    have hP := (hwin (k - 1 - j) hk1).2
    have e1 := hform (k - 1) (by omega)
    have e2 := hform (k - 1 - j) hk1
    have heq : v (k - 1) + j * (-D).toNat = v (k - 1 - j) := by
      have hjle : j ≤ k - 1 := by omega
      have hcast1 : ((k - 1 - j : ℕ) : ℤ) = ((k - 1 : ℕ) : ℤ) - j := by
        push_cast [Nat.sub_sub, hjle]
        omega
      have htn : (((-D).toNat : ℕ) : ℤ) = -D := Int.toNat_of_nonneg (by omega)
      have : ((v (k - 1) + j * (-D).toNat : ℕ) : ℤ) = ((v (k - 1 - j) : ℕ) : ℤ) := by
        push_cast
        rw [htn, e1, e2, hcast1]
        ring
      exact_mod_cast this
    rw [heq]
    exact hP
  · refine ⟨v 0, D.toNat, by omega, ?_⟩
    intro j hj
    have hP := (hwin j hj).2
    have e := hform j hj
    have heq : v 0 + j * D.toNat = v j := by
      have htn : ((D.toNat : ℕ) : ℤ) = D := Int.toNat_of_nonneg (by omega)
      have : ((v 0 + j * D.toNat : ℕ) : ℤ) = ((v j : ℕ) : ℤ) := by
        push_cast
        rw [htn, e]
      exact_mod_cast this
    rw [heq]
    exact hP

/-- The transference core: every relatively dense set of primes contains a nontrivial
`k`-term progression. -/
theorem part2_core (k : ℕ) (hk : 3 ≤ k) (A : ℕ → Prop) [DecidablePred A]
    (hA : ∀ n, A n → n.Prime) (δ : ℝ) (hδ : 0 < δ)
    (hdens : ∀ X₀ : ℕ, ∃ X : ℕ, 2 ≤ X ∧ X₀ ≤ X ∧
      δ * (((Finset.Icc 1 X).filter Nat.Prime).card : ℝ) ≤
        (((Finset.Icc 1 X).filter A).card : ℝ)) :
    ∃ a d : ℕ, 1 ≤ d ∧ ∀ j < k, A (a + j * d) := by
  obtain ⟨δ', hδ', hdt⟩ := density_transfer k hk A hA δ hδ hdens
  obtain ⟨c, η, N₁, hc, hη, hRS⟩ := relative_szemeredi k hk δ' hδ'
  obtain ⟨w₀, hLF⟩ := gtNu_linear_forms k hk η hη
  obtain ⟨N₀, hLFw⟩ := hLF (max w₀ k) (le_max_left _ _)
  obtain ⟨N, b, hNp, hNM, hbW, hbcop, hGk, hdensN⟩ :=
    hdt (max w₀ k) (le_max_right _ _) (max N₀ N₁) c hc
  have : NeZero N := ⟨hNp.ne_zero⟩
  set w := max w₀ k with hw
  set W := gtW w with hW
  set R := gtR k N with hR
  set G := selbergG W R with hG
  set S := gtWindow k A w N b with hS
  have hG0 : 0 ≤ G := selbergG_nonneg W R
  set f : ZMod N → ℝ := fun x => if x.val ∈ S then G else 0 with hf
  have hfG : ∀ x, 0 ≤ f x ∧ f x ≤ G := by
    intro x
    by_cases hx : x.val ∈ S
    · simp only [hf, hx, ↓reduceIte]
      exact ⟨hG0, le_refl G⟩
    · simp only [hf, hx, ↓reduceIte]
      exact ⟨le_refl 0, hG0⟩
  have hfν : ∀ x, 0 ≤ f x ∧ f x ≤ gtNu k w N b x := by
    intro x
    by_cases hx : x.val ∈ S
    · have hmem := hx
      simp only [hS, gtWindow, Finset.mem_filter] at hmem
      obtain ⟨_, _, hAx, hRx⟩ := hmem
      have hprime := hA _ hAx
      refine ⟨(hfG x).1, ?_⟩
      simp only [hf, hx, ↓reduceIte, gtNu]
      rw [selbergNu_of_prime W R b x.val hprime hRx]
    · simp only [hf, hx, ↓reduceIte]
      exact ⟨le_refl 0, selbergNu_nonneg _ _ _ _⟩
  have hSsub : S ⊆ range N := Finset.filter_subset _ _
  have hsum : ∑ x : ZMod N, f x = G * (S.card : ℝ) := by
    have h1 := sum_zmod_val_eq N (fun n => if n ∈ S then G else 0)
    simp only [hf]
    rw [h1, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hSsub, Finset.sum_const,
      nsmul_eq_mul]
    ring
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hNp.pos
  have havg : δ' ≤ avg N f := by
    unfold avg
    rw [hsum, le_div_iff₀ hNpos]
    linarith [hdensN]
  have hcount := hRS N hNp (le_of_max_le_right hNM) (gtNu k w N b) f
    (hLFw N hNp (le_of_max_le_left hNM) b hbW hbcop) hfν havg
  have hex : ∃ x d : ZMod N, d ≠ 0 ∧ ∀ j < k, f (x + (j : ZMod N) * d) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hzero : ∀ x d : ZMod N, d ≠ 0 → ∏ j ∈ range k, f (x + (j : ZMod N) * d) = 0 := by
      intro x d hd
      obtain ⟨j, hj, hfj⟩ := hcon x d hd
      exact Finset.prod_eq_zero (Finset.mem_range.mpr hj) hfj
    have hsum_le : ∑ x : ZMod N, ∑ d : ZMod N, ∏ j ∈ range k, f (x + (j : ZMod N) * d) ≤
        (N : ℝ) * G ^ k := by
      calc ∑ x : ZMod N, ∑ d : ZMod N, ∏ j ∈ range k, f (x + (j : ZMod N) * d)
          = ∑ x : ZMod N, ∏ j ∈ range k, f (x + (j : ZMod N) * 0) := by
            apply Finset.sum_congr rfl
            intro x _
            rw [Finset.sum_eq_single (0 : ZMod N)]
            · intro d _ hd
              exact hzero x d hd
            · intro h
              exact absurd (Finset.mem_univ _) h
        _ ≤ ∑ _x : ZMod N, G ^ k := by
            apply Finset.sum_le_sum
            intro x _
            simp only [mul_zero, add_zero]
            rw [Finset.prod_const, Finset.card_range]
            exact pow_le_pow_left₀ (hfG x).1 (hfG x).2 k
        _ = (N : ℝ) * G ^ k := by
            rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    unfold apCount at hcount
    rw [le_div_iff₀ (by positivity)] at hcount
    have h2 : c * (N : ℝ) ^ 2 ≤ (N : ℝ) * G ^ k := le_trans hcount hsum_le
    have h3 : (N : ℝ) * G ^ k < (N : ℝ) * (c * N) := mul_lt_mul_of_pos_left hGk hNpos
    nlinarith
  obtain ⟨x, d, hd, hxd⟩ := hex
  have hwin : ∀ j < k, 2 * (x + (j : ZMod N) * d).val < N ∧ (x + (j : ZMod N) * d).val ∈ S := by
    intro j hj
    have hne := hxd j hj
    by_cases hm : (x + (j : ZMod N) * d).val ∈ S
    · refine ⟨?_, hm⟩
      have hm' := hm
      simp only [hS, gtWindow, Finset.mem_filter] at hm'
      exact hm'.2.1
    · exact absurd (by simp only [hf, hm, ↓reduceIte]) hne
  obtain ⟨a, e, he, hae⟩ := wrap_ap N k (by omega) (fun n => n ∈ S) x d hd hwin
  have hWpos : 0 < W := TZPS.primorial_pos w
  refine ⟨W * a + b, W * e, ?_, ?_⟩
  · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hWpos.ne' (by omega))
  · intro j hj
    have hm := hae j hj
    simp only [hS, gtWindow, Finset.mem_filter] at hm
    obtain ⟨_, _, hAm, _⟩ := hm
    have heq : W * (a + j * e) + b = W * a + b + j * (W * e) := by ring
    rw [← heq]
    exact hAm

/-- Part 2 with the lower bound `N₀ ≤ a`, by discarding the first `N₀` terms of a longer
progression. -/
theorem part2_full (A : ℕ → Prop) [DecidablePred A] (hA : ∀ n, A n → n.Prime)
    (hd : ∃ δ : ℝ, 0 < δ ∧ ∀ X₀ : ℕ, ∃ X : ℕ, 2 ≤ X ∧ X₀ ≤ X ∧
      δ * (((Finset.Icc 1 X).filter Nat.Prime).card : ℝ) ≤
        (((Finset.Icc 1 X).filter A).card : ℝ))
    (k N₀ : ℕ) (hk : 3 ≤ k) :
    ∃ a d : ℕ, N₀ ≤ a ∧ 1 ≤ d ∧ ∀ j ∈ Finset.range k, A (a + j * d) := by
  obtain ⟨δ, hδ, hdens⟩ := hd
  obtain ⟨a, d, hd1, hAP⟩ := part2_core (k + N₀) (by omega) A hA δ hδ hdens
  refine ⟨a + N₀ * d, d, ?_, hd1, ?_⟩
  · nlinarith
  · intro j hj
    rw [Finset.mem_range] at hj
    have h := hAP (N₀ + j) (by omega)
    have heq : a + (N₀ + j) * d = a + N₀ * d + j * d := by ring
    rwa [heq] at h

/-- The frozen statement, unconditionally. -/
theorem main_uncond :
    letI := Classical.propDecidable;
    (∀ (k N₀ : ℕ), 3 ≤ k →
      ∃ (a d : ℕ), N₀ ≤ a ∧ 1 ≤ d ∧
        ∀ j ∈ Finset.range k, (a + j * d).Prime) ∧
    (∀ (A : ℕ → Prop),
      (∀ n : ℕ, A n → n.Prime) →
      (∃ δ : ℝ, 0 < δ ∧
        ∀ X₀ : ℕ, ∃ X : ℕ, 2 ≤ X ∧ X₀ ≤ X ∧
          δ * (((Finset.Icc 1 X).filter (fun p : ℕ => p.Prime)).card : ℝ) ≤
        (((Finset.Icc 1 X).filter (fun p : ℕ => A p)).card : ℝ)) →
      ∀ (k N₀ : ℕ), 3 ≤ k →
        ∃ (a d : ℕ), N₀ ≤ a ∧ 1 ≤ d ∧
          ∀ j ∈ Finset.range k, A (a + j * d)) := by
  have hP2 : ∀ (A : ℕ → Prop) (dA : DecidablePred A), (∀ n : ℕ, A n → n.Prime) →
      (∃ δ : ℝ, 0 < δ ∧ ∀ X₀ : ℕ, ∃ X : ℕ, 2 ≤ X ∧ X₀ ≤ X ∧
        δ * ((@Finset.filter ℕ (fun p : ℕ => p.Prime)
          (fun p => Classical.propDecidable (Nat.Prime p)) (Finset.Icc 1 X)).card : ℝ) ≤
        ((@Finset.filter ℕ (fun p : ℕ => A p) dA (Finset.Icc 1 X)).card : ℝ)) →
      ∀ (k N₀ : ℕ), 3 ≤ k → ∃ (a d : ℕ), N₀ ≤ a ∧ 1 ≤ d ∧
        ∀ j ∈ Finset.range k, A (a + j * d) := by
    intro A dA hA hdens k N₀ hk
    obtain ⟨δ, hδ, hX⟩ := hdens
    refine @part2_full A dA hA ⟨δ, hδ, fun X₀ => ?_⟩ k N₀ hk
    obtain ⟨X, hX2, hXX, hineq⟩ := hX X₀
    refine ⟨X, hX2, hXX, ?_⟩
    rw [filter_card_congr_dec (Finset.Icc 1 X) Nat.Prime _
      (fun p => Classical.propDecidable (Nat.Prime p))]
    exact hineq
  refine ⟨?_, fun A hA hdens k N₀ hk => hP2 A (fun p => Classical.propDecidable (A p)) hA hdens
    k N₀ hk⟩
  intro k N₀ hk
  exact hP2 Nat.Prime (fun p => Classical.propDecidable (Nat.Prime p)) (fun n hn => hn)
    ⟨1, one_pos, fun X₀ => ⟨max X₀ 2, le_max_right _ _, le_max_left _ _, by rw [one_mul]⟩⟩
    k N₀ hk

end
end GreenTao
