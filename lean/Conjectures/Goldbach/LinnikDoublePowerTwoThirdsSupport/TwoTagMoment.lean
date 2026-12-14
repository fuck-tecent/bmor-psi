import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoTagDigit

/- TwoTagMoment -/
section

/-! A closed second moment for symmetric quadratic forms on ordered slots.
Prepending one slot transforms the linear coefficients. In the degree-k
term this gives an additional k+1 copies of the next coefficient. -/

namespace Lin2.Tag

open Finset

namespace Quad

variable {ι : Type} [Fintype ι]

private def tailA (a : ι → ℤ) (b : ι → ι → ℤ) (i : ι) : ι → ℤ :=
  fun j => a j + 2 * b i j

private def t (u : ι → ℤ) (b : ι → ι → ℤ) (i : ι) := ∑ j, u j * b i j

private def xt (u a : ι → ℤ) (b : ι → ι → ℤ) (i : ι) := ∑ j, u j * a j * b i j

private def vt (u : ι → ℤ) (b : ι → ι → ℤ) (i : ι) := ∑ j, u j * b i j ^ 2

private def shifted (u a : ι → ℤ) (b : ι → ι → ℤ) (i : ι) : Stats :=
  stats u (tailA a b i) b

variable (u a : ι → ℤ) (b : ι → ι → ℤ)

private theorem shift_a (i : ι) :
    (shifted u a b i).a = (stats u a b).a + 2 * t u b i := by
  change (∑ j, u j * (a j + 2 * b i j)) = (∑ j, u j * a j) + 2 * ∑ j, u j * b i j
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intros
  ring

private theorem shift_aa (i : ι) :
    (shifted u a b i).aa = (stats u a b).aa + 4 * xt u a b i + 4 * vt u b i := by
  change (∑ j, u j * (a j + 2 * b i j)^2) =
    (∑ j, u j * (a j)^2) + 4 * (∑ j, u j * a j * b i j) + 4 * ∑ j, u j * b i j^2
  rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intros
  ring

private theorem shift_ab (i : ι) :
    (shifted u a b i).ab = (stats u a b).ab + 2 * xt u (t u b) b i := by
  change (∑ j, u j * (a j + 2 * b i j) * t u b j) =
    (∑ j, u j * a j * t u b j) + 2 * ∑ j, u j * t u b j * b i j
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intros
  ring

private theorem sum_xt (hb : ∀ i j, b i j = b j i) :
    ∑ i, u i * xt u a b i = (stats u a b).ab := by
  unfold xt
  simp_rw [mul_sum]
  rw [sum_comm]
  change _ = ∑ j, u j * a j * ∑ i, u i * b j i
  apply sum_congr rfl
  intro j _
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [hb i j]
  ring

private theorem sum_xt_t (hb : ∀ i j, b i j = b j i) :
    ∑ i, u i * xt u (t u b) b i = (stats u a b).cross := by
  rw [sum_xt u (t u b) b hb]
  change (∑ i, u i * t u b i * t u b i) = ∑ i, u i * t u b i ^ 2
  simp only [mul_assoc, sq]

private def p1 (M : Stats) (c : ℤ) := 2*c*M.a + M.aa
private def p2 (M : Stats) (c : ℤ) := M.a^2 + 4*M.ab + 2*M.bb + 2*c*M.b
private def p3 (M : Stats) := 2*M.a*M.b + 4*M.cross
private def p4 (M : Stats) := M.b^2

private theorem zero_step (c : ℤ) :
    (∑ i, u i * (c + a i)^2) =
      (stats u a b).weight * c^2 + p1 (stats u a b) c := by
  have h (i) : u i * (c + a i)^2 =
      u i * c^2 + (u i * a i) * (2*c) + u i * a i^2 := by ring
  simp only [h, sum_add_distrib, ← sum_mul]
  unfold p1
  change _ = (∑ i, u i) * c^2 + (2*c*(∑ i, u i * a i) + ∑ i, u i * a i^2)
  ring

private theorem one_step (hb : ∀ i j, b i j = b j i) (c : ℤ) :
    (∑ i, u i * p1 (shifted u a b i) (c + a i)) =
      (stats u a b).weight * p1 (stats u a b) c + 2 * p2 (stats u a b) c := by
  let M := stats u a b
  have h (i) : u i * p1 (shifted u a b i) (c + a i) =
      u i * p1 M c + (u i * a i) * (2*M.a) + (u i * t u b i) * (4*c)
        + (u i * a i * t u b i)*4 + (u i * xt u a b i)*4 + (u i * vt u b i)*4 := by
    unfold p1
    rw [shift_a, shift_aa]
    dsimp only [M]
    ring
  simp only [h, sum_add_distrib, ← sum_mul]
  rw [sum_xt u a b hb]
  change M.weight * p1 M c + M.a * (2*M.a) + M.b * (4*c) +
    M.ab*4 + M.ab*4 + M.bb*4 = M.weight * p1 M c + 2 * p2 M c
  unfold p2
  ring

private theorem two_step (hb : ∀ i j, b i j = b j i) (c : ℤ) :
    (∑ i, u i * p2 (shifted u a b i) (c + a i)) =
      (stats u a b).weight * p2 (stats u a b) c + 3 * p3 (stats u a b) := by
  let M := stats u a b
  have h (i) : u i * p2 (shifted u a b i) (c + a i) =
      u i * p2 M c + (u i * t u b i) * (4*M.a) + (u i * t u b i^2)*4 +
        (u i * xt u (t u b) b i)*8 + (u i * a i) * (2*M.b) := by
    unfold p2
    rw [shift_a, shift_ab]
    change u i * ((M.a + 2 * t u b i)^2 + 4 * (M.ab + 2 * xt u (t u b) b i) +
      2*M.bb + 2*(c + a i)*M.b) = _
    ring
  simp only [h, sum_add_distrib, ← sum_mul]
  rw [sum_xt_t u a b hb]
  change M.weight * p2 M c + M.b * (4*M.a) + M.cross*4 + M.cross*8 +
    M.a * (2*M.b) = M.weight * p2 M c + 3 * p3 M
  unfold p3
  ring

private theorem three_step :
    (∑ i, u i * p3 (shifted u a b i)) =
      (stats u a b).weight * p3 (stats u a b) + 4 * p4 (stats u a b) := by
  let M := stats u a b
  have h (i) : u i * p3 (shifted u a b i) =
      u i * p3 M + (u i * t u b i) * (4*M.b) := by
    unfold p3
    rw [shift_a]
    change u i * (2*(M.a + 2 * t u b i)*M.b + 4*M.cross) = _
    ring
  simp only [h, sum_add_distrib, ← sum_mul]
  change M.weight * p3 M + M.b * (4*M.b) = M.weight * p3 M + 4 * p4 M
  unfold p4
  ring

private def part (w : ℤ) (h k : ℕ) (p : ℤ) :=
  p * w^(h-k) * (h.descFactorial k : ℤ)

private theorem moment_eq (M : Stats) (c : ℤ) (h : ℕ) :
    moment M c h = part M.weight h 0 (c^2) + part M.weight h 1 (p1 M c) +
      part M.weight h 2 (p2 M c) + part M.weight h 3 (p3 M) +
      part M.weight h 4 (p4 M) := by
  unfold moment part p1 p2 p3 p4
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero]
  by_cases hh : 3 ≤ h
  · rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
    simp only [Nat.cast_mul, Nat.cast_sub hh, Nat.cast_sub (show 2 ≤ h by omega),
      Nat.cast_sub (show 1 ≤ h by omega), Nat.cast_one, Nat.cast_ofNat]
    ring
  · interval_cases h <;> norm_num
    ring

private theorem part_succ (w p : ℤ) (h k : ℕ) :
    part w (h+1) (k+1) p =
      part w h (k+1) (w*p) + part w h k (((k:ℤ)+1)*p) := by
  unfold part
  rw [Nat.succ_descFactorial_succ, Nat.descFactorial_succ h]
  by_cases hk : k < h
  · simp only [Nat.succ_sub_succ_eq_sub, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.cast_sub hk.le]
    rw [show h - k = h - (k+1) + 1 by omega, pow_succ]
    ring
  · obtain rfl | h' := (le_of_not_gt hk).eq_or_lt
    · simp
      ring
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr h', Nat.sub_eq_zero_of_le h'.le]

private theorem sum_part (w : ℤ) (h k : ℕ) (v : ι → ℤ) :
    (∑ i, u i * part w h k (v i)) = part w h k (∑ i, u i * v i) := by
  simp only [part, sum_mul, mul_assoc]

private theorem four_step :
    (∑ i, u i * p4 (shifted u a b i)) = (stats u a b).weight * p4 (stats u a b) := by
  exact (sum_mul univ u (p4 (stats u a b))).symm

private theorem step (hb : ∀ i j, b i j = b j i) (c : ℤ) (h : ℕ) :
    (∑ i, u i * moment (shifted u a b i) (c + a i) h) = moment (stats u a b) c (h+1) := by
  have hw (i) : (shifted u a b i).weight = (stats u a b).weight := rfl
  have ha (w : ℤ) (k : ℕ) (p q : ℤ) :
      part w h k (p+q) = part w h k p + part w h k q := by simp only [part, add_mul]
  have h0 (w p : ℤ) : part w (h+1) 0 p = part w h 0 (w*p) := by
    simp [part, pow_succ]
    ring
  simp only [moment_eq, hw, mul_add, sum_add_distrib, sum_part]
  rw [zero_step u a b, one_step u a b hb, two_step u a b hb, three_step u a b, four_step u a b]
  rw [h0, part_succ _ _ h 0, part_succ _ _ h 1, part_succ _ _ h 2, part_succ _ _ h 3]
  simp only [ha, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_add, one_mul,
    show (1:ℤ)+1 = 2 by norm_num, show (2:ℤ)+1 = 3 by norm_num, show (3:ℤ)+1 = 4 by norm_num]
  simp only [Nat.reduceAdd]
  ac_rfl

omit [Fintype ι] in
private theorem prepend (hb : ∀ i j, b i j = b j i) (c : ℤ)
    {h : ℕ} (i : ι) (x : Fin h → ι) :
    form a b c (Fin.cons i x) = form (tailA a b i) b (c + a i) x := by
  simp only [form, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ↓reduceIte,
    Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _), Fin.succ_inj, tailA]
  simp_rw [sum_add_distrib, ← mul_sum, hb (x _) i]
  ring

theorem moment_sum (hb : ∀ i j, b i j = b j i) (c : ℤ) (h : ℕ) :
    moment (stats u a b) c h =
      ∑ x : Fin h → ι, (∏ i, u (x i)) * (form a b c x)^2 := by
  induction h generalizing a c with
  | zero => simp [moment, form]
  | succ h ih =>
    rw [← step u a b hb c h, ← (Fin.consEquiv (fun _ : Fin (h+1) => ι)).sum_comp,
      Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    rw [shifted, ih, mul_sum]
    apply sum_congr rfl
    intro x _
    change u i * _ = (∏ k : Fin (h+1), u ((Fin.cons i x : Fin (h+1) → ι) k)) * form a b c (Fin.cons i x)^2
    rw [prepend a b hb, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, mul_assoc]

end Quad

theorem Row.moment_packed (R : Row) (h : ℕ) :
    moment R.packed (2 * (R.g0 : ℤ) - 4 * h * D) h =
      ∑ x : Fin h → Fin R.width,
        (∏ j, (R.w (x j).val : ℤ) * (Z : ℤ)^(x j).val) *
          R.Y (fun j => (x j).val) ^ 2 := by
  unfold Row.packed Row.Y
  apply Quad.moment_sum
  intro i j
  rw [Nat.add_comm]

end Lin2.Tag

end
