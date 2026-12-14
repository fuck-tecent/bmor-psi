import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.TaperVariation

/-!
Harmonic sums on fibers of the prime-field frequencies. For either sign
there is at most one representative of a given residue in a block of length q.
The initial block is estimated separately from the harmonic tail.
-/
noncomputable section
namespace Dwork.FKM
open Finset

private lemma abs_congr {q : ℕ} {i j : ℤ} (hij : (i:ZMod q) = (j:ZMod q))
    (hs : decide (0 ≤ i) = decide (0 ≤ j)) : i.natAbs ≡ j.natAbs [MOD q] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  have h : 0 ≤ i ↔ 0 ≤ j := by simpa using hs
  have he (n : ℤ) : (n.natAbs:ZMod q) = ↑|n| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs]
  rw [he, he]
  by_cases hi : 0 ≤ i
  · rw [abs_of_nonneg hi, abs_of_nonneg (h.mp hi), hij]
  rw [abs_of_nonpos (le_of_not_ge hi), abs_of_nonpos (le_of_not_ge (mt h.mpr hi)),
    Int.cast_neg, Int.cast_neg, hij]

private lemma progression {q D : ℕ} {S : Finset ℤ} {A B : ℝ} {f : ℤ → ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hD : ∀ i ∈ S, i ∈ Icc (-D:ℤ) D)
    (hr : ∀ i ∈ S, ∀ j ∈ S, (i:ZMod q) = (j:ZMod q))
    (hb : ∀ i ∈ S, i.natAbs / q = 0 → f i ≤ B)
    (ha : ∀ i ∈ S, f i * ((i.natAbs / q : ℕ):ℝ) ≤ A) :
    (∑ i ∈ S, f i) ≤ 2 * (B + A * (1 + Real.log D)) := by
  let g (i : ℤ) := (decide (0 ≤ i), i.natAbs / q)
  let u (x : Bool × ℕ) : ℝ := if x.2 = 0 then B else A * (x.2:ℝ)⁻¹
  let J := insert 0 (Icc 1 D)
  have hi : Set.InjOn g (↑S : Set ℤ) := by
    intro i hi j hj h
    have hs := congrArg Prod.fst h
    have hq : i.natAbs / q = j.natAbs / q := congrArg Prod.snd h
    have hm : i.natAbs % q = j.natAbs % q := abs_congr (hr i hi j hj) hs
    have he : i.natAbs = j.natAbs := by
      calc
        _ = _ := (Nat.mod_add_div i.natAbs q).symm
        _ = _ := by rw [hm, hq, Nat.mod_add_div]
    have ht : 0 ≤ i ↔ 0 ≤ j := by simpa [g] using hs
    omega
  have hsub : S.image g ⊆ (univ : Finset Bool) ×ˢ J := by
    intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    refine mem_product.mpr ⟨mem_univ _, ?_⟩
    have he := mem_Icc.mp (hD j hj)
    have hd := Nat.div_le_self j.natAbs q
    simp only [J, g, mem_insert, mem_Icc]
    rcases Nat.eq_zero_or_pos (j.natAbs / q) with h|h
    · exact Or.inl h
    · exact Or.inr ⟨h,hd.trans (by omega)⟩
  calc
    _ ≤ ∑ i ∈ S, u (g i) := by
      refine sum_le_sum fun i h => ?_
      simp only [u, g]
      split
      · exact hb i h ‹_›
      · rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        exact ha i h
    _ = ∑ x ∈ S.image g, u x := (sum_image hi).symm
    _ ≤ ∑ x ∈ (univ : Finset Bool) ×ˢ J, u x := by
      refine sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => ?_
      unfold u
      split <;> positivity
    _ ≤ _ := by
      have hh := harmonic_le_one_add_log D
      rw [harmonic_eq_sum_Icc] at hh
      push_cast at hh
      rw [sum_product]
      have he (b : Bool) : (∑ k ∈ J, u (b,k)) ≤ B + A * (1 + Real.log D) := by
        rw [show J = insert 0 (Icc 1 D) by rfl, sum_insert (by simp)]
        refine add_le_add (by simp [u]) (le_trans ?_ (mul_le_mul_of_nonneg_left hh hA))
        rw [mul_sum]
        exact sum_le_sum fun k hk => by simp [u, Nat.ne_of_gt (show 0 < k from (mem_Icc.mp hk).1)]
      simpa only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_bool, Nat.cast_ofNat] using (sum_le_sum (s := (univ : Finset Bool)) fun b _ => he b)

private lemma cast_abs (j : ℤ) : (j.natAbs:ℝ) = |((-j:ℤ):ℝ)| := by
  rw [Int.cast_neg, abs_neg, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

variable {p c l D : ℕ} [Fact p.Prime] [Fact c.Prime] {M C : ℝ} {S : Finset ℤ}

omit [Fact p.Prime] in
private lemma same_class (hp : (p:ZMod c) ≠ 0) (hl : (l:ZMod c) ≠ 0)
    {x : ZMod c} (hx : ∀ j ∈ S, (l:ZMod c) / ((p:ZMod c) * j) = x)
    (i : ℤ) (hi : i ∈ S) (j : ℤ) (hj : j ∈ S) : (i:ZMod c) = (j:ZMod c) := by
  have h := (hx i hi).trans (hx j hj).symm
  rw [div_eq_mul_inv, div_eq_mul_inv] at h
  exact mul_left_cancel₀ hp (inv_injective (mul_left_cancel₀ hl h))

theorem weights_all (hM : 1 ≤ M) (hc : (c:ℝ) ≤ 2*C) (hD : p*c ≤ D)
    (hS : ∀ j ∈ S, j ∈ Icc (-D:ℤ) D ∧ (j:ZMod c) ≠ 0) :
    (∑ j ∈ S, ‖twHat ((p:ℝ)*c) (4*M) 0 (-j)‖) ≤ 80 * p * C * (1 + Real.log D) := by
  have hp0 := (Fact.out : p.Prime).pos
  have hc0 := (Fact.out : c.Prime).pos
  have hQ : 0 < (p:ℝ)*c := by positivity
  have hlog : 0 ≤ Real.log D := Real.log_nonneg (by exact_mod_cast
    (show 1 ≤ D from le_trans (show 0 < p*c by positivity) hD))
  refine (progression (q := 1) (A := 20*((p:ℝ)*c)) (B := 0) (by positivity)
    le_rfl (fun i hi => (hS i hi).1) (fun _ _ _ _ => Subsingleton.elim _ _) ?_ ?_).trans ?_
  · intro i hi h
    have he : i = 0 := by simpa using h
    exact ((hS i hi).2 (by rw [he, Int.cast_zero])).elim
  · intro i _
    rw [Nat.div_one, cast_abs]
    exact norm_twHat_mul_le hQ (by linarith) _
  · rw [zero_add, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) p)]

theorem weights_class (hM : 1 ≤ M) (hD : p*c ≤ D)
    (hp : (p:ZMod c) ≠ 0) (hl : (l:ZMod c) ≠ 0)
    (hS : ∀ j ∈ S, j ∈ Icc (-D:ℤ) D ∧ (j:ZMod c) ≠ 0)
    {x : ZMod c} (hx : ∀ j ∈ S, (l:ZMod c) / ((p:ZMod c) * j) = x) :
    (∑ j ∈ S, ‖twHat ((p:ℝ)*c) (4*M) 0 (-j)‖) ≤ 80 * (M + p) * (1 + Real.log D) := by
  have hp0 := (Fact.out : p.Prime).pos
  have hc0 := (Fact.out : c.Prime).pos
  have hQ : 0 < (p:ℝ)*c := by positivity
  have hlog : 0 ≤ Real.log D := Real.log_nonneg (by exact_mod_cast
    (show 1 ≤ D from le_trans (show 0 < p*c by positivity) hD))
  refine (progression (q := c) (A := 20*(p:ℝ)) (B := 24*M) (by positivity)
    (by linarith) (fun i hi => (hS i hi).1) (same_class hp hl hx) ?_ ?_).trans ?_
  · intro i _ _
    exact (norm_twHat_le hQ (by linarith : 1/2 ≤ 4*M) 0 (-i)).trans (by linarith)
  · intro i _
    have hq : ((i.natAbs / c : ℕ):ℝ) * c ≤ |((-i:ℤ):ℝ)| := by
      rw [← cast_abs]
      exact_mod_cast Nat.div_mul_le_self i.natAbs c
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (c:ℝ))
    rw [mul_assoc, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hq (norm_nonneg _)).trans
      (norm_twHat_mul_le hQ (by linarith) _)
  · nlinarith [mul_nonneg (by linarith : 0 ≤ M) hlog,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) p) hlog, Nat.cast_nonneg (α := ℝ) p]

theorem weights_both (hM : 1 ≤ M) (hD : D ≤ 2*p*c)
    (hp : (p:ZMod c) ≠ 0) (hl : (l:ZMod c) ≠ 0)
    (hS : ∀ j ∈ S, j ∈ Icc (-D:ℤ) D ∧ (j:ZMod c) ≠ 0)
    {x : ZMod c} (hx : ∀ j ∈ S, (l:ZMod c) / ((p:ZMod c) * j) = x)
    {r : ZMod p} (hr : ∀ j ∈ S, (j:ZMod p) = r) :
    (∑ j ∈ S, ‖twHat ((p:ℝ)*c) (4*M) 0 (-j)‖) ≤ 120 * M := by
  have hp0 := (Fact.out : p.Prime).pos
  have hc0 := (Fact.out : c.Prime).pos
  have hQ : 0 < (p:ℝ)*c := by positivity
  have hco : p.Coprime c := ((Fact.out : c.Prime).coprime_iff_not_dvd.mpr
    (mt (ZMod.natCast_eq_zero_iff p c).mpr hp)).symm
  refine (progression (q := p*c) (D := 2*p*c) (A := 0) (B := 24*M) le_rfl
    (by linarith) ?_ ?_ ?_ ?_).trans ?_
  · intro i hi
    have h := mem_Icc.mp (hS i hi).1
    rw [mem_Icc]
    omega
  · intro i hi j hj
    rw [ZMod.intCast_eq_intCast_iff, Nat.cast_mul]
    have h₁ := (ZMod.intCast_eq_intCast_iff i j p).mp ((hr i hi).trans (hr j hj).symm)
    have h₂ := (ZMod.intCast_eq_intCast_iff i j c).mp (same_class hp hl hx i hi j hj)
    rw [Int.modEq_iff_dvd] at h₁ h₂ ⊢
    exact (show IsCoprime (p:ℤ) (c:ℤ) from hco.isCoprime).mul_dvd h₁ h₂
  · intro i _ _
    exact (norm_twHat_le hQ (by linarith : 1/2 ≤ 4*M) 0 (-i)).trans (by linarith)
  · intro i _
    by_cases h : i.natAbs / (p*c) = 0
    · simp [h]
    have hq := (Nat.le_div_iff_mul_le (by positivity : 0 < p*c)).mp
      (show 1 ≤ i.natAbs / (p*c) from Nat.pos_of_ne_zero h)
    have he : (p:ℝ)*c ≤ |((-i:ℤ):ℝ)| := by
      rw [← cast_abs]
      rw [one_mul] at hq
      exact_mod_cast hq
    rw [twHat_vanish (by linarith), norm_zero, zero_mul]
  · rw [zero_mul]
    linarith

end Dwork.FKM
