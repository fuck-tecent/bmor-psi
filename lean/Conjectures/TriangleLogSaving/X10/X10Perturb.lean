import Conjectures.TriangleLogSaving.X10.X10Bridge
import Conjectures.TriangleLogSaving.X10.BaseX

open scoped BigOperators Topology
open Filter Polynomial Finset
namespace X10
noncomputable section

theorem uniform_word_box (d : ℕ) (A B : Finset (Fin d)) (u v : Fin d → Bool) :
  (∑ x : Fin d → Bool, ∑ y : Fin d → Bool,
    if (∀ i ∈ A, x i = u i) ∧ (∀ j ∈ B, y j = v j)
    then 1/((2:ℝ)^d)^2 else 0) = 1/(2:ℝ)^(A.card+B.card) := by
  classical
  let L := fun x : Fin d → Bool => ∀ i ∈ A, x i = u i
  let R := fun y : Fin d → Bool => ∀ j ∈ B, y j = v j
  let K : ℝ := 1/((2:ℝ)^d)^2
  have hsep : (∑ x, ∑ y, if L x ∧ R y then K else 0) =
      ∑ x, if L x then (∑ y, if R y then K else 0) else 0 := by
    refine sum_congr rfl (fun x _ => ?_)
    by_cases hx : L x <;> simp [hx]
  change (∑ x, ∑ y, if L x ∧ R y then K else 0) = _
  rw [hsep, ← sum_filter L, ← sum_filter R]
  simp only [sum_const, nsmul_eq_mul, card_fixed, L, R, Nat.cast_pow,
    Nat.cast_ofNat, K]
  have hA : A.card ≤ d := by simpa using A.card_le_univ
  have hB : B.card ≤ d := by simpa using B.card_le_univ
  have hden : ((2:ℝ)^d)^2 ≠ 0 := by positivity
  have hb : (2:ℝ)^(A.card+B.card) ≠ 0 := by positivity
  have hp : (2:ℝ)^(d-A.card) * (2:ℝ)^(d-B.card) * (2:ℝ)^(A.card+B.card) =
      ((2:ℝ)^d)^2 := by
    rw [← pow_add, ← pow_add, ← pow_mul]
    congr 1
    omega
  field_simp
  nlinarith only [hp]

lemma uniform_int_box (d : ℕ) (A B : Finset (Fin d)) (u v : Fin d → Bool) :
  (∑ x : Fin (2^d), ∑ y : Fin (2^d),
    if (∀ i ∈ A, x.val.testBit i.val = u i) ∧ (∀ j ∈ B, y.val.testBit j.val = v j)
    then 1/((2:ℝ)^d)^2 else 0) = 1/(2:ℝ)^(A.card+B.card) := by
  rw [← box_pull d (fun _ _ => 1/((2:ℝ)^d)^2) A B u v]
  exact uniform_word_box d A B u v

lemma sum_nat₂ (M : ℕ) (E : ℕ → ℕ → ℝ) :
  (∑ x : Fin M, ∑ y : Fin M, E x.val y.val) = quad M E := by
  unfold quad
  calc
    _ = ∑ x : Fin M, ∑ y ∈ range M, E x.val y := by
      exact sum_congr rfl (fun x _ => Fin.sum_univ_eq_sum_range (E x.val) M)
    _ = _ := Fin.sum_univ_eq_sum_range (fun x => ∑ y ∈ range M, E x y) M

lemma fin_bits_zero (d b : ℕ) (E : ℕ → ℕ → ℝ) (he : Bits (2^d) b E)
    (A B : Finset (Fin d)) (hAB : A.card+B.card ≤ b) (u v : Fin d → Bool) :
    (∑ x : Fin (2^d), ∑ y : Fin (2^d), if
      (∀ i ∈ A, x.val.testBit i.val = u i) ∧ (∀ j ∈ B, y.val.testBit j.val = v j)
      then E x.val y.val else 0) = 0 := by
  classical
  let u' : ℕ → Bool := fun n => if h : n < d then u ⟨n,h⟩ else false
  let v' : ℕ → Bool := fun n => if h : n < d then v ⟨n,h⟩ else false
  let A' := A.map Fin.valEmbedding
  let B' := B.map Fin.valEmbedding
  have ha (x : ℕ) :
      (∀ i ∈ A, x.testBit i.val = u i) ↔ (∀ i ∈ A', x.testBit i = u' i) := by
    constructor
    · intro h i hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
      simpa [u',j.isLt] using h j hj
    · intro h i hi
      simpa [u', i.isLt] using h i.val (Finset.mem_map.mpr ⟨i,hi,rfl⟩)
  have hb (y : ℕ) :
      (∀ i ∈ B, y.testBit i.val = v i) ↔ (∀ i ∈ B', y.testBit i = v' i) := by
    constructor
    · intro h i hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
      simpa [v',j.isLt] using h j hj
    · intro h i hi
      simpa [v', i.isLt] using h i.val (Finset.mem_map.mpr ⟨i,hi,rfl⟩)
  simp only [ha, hb]
  exact (sum_nat₂ (2^d) (fun x y => if (∀ i ∈ A', x.testBit i = u' i) ∧
    (∀ i ∈ B', y.testBit i = v' i) then E x y else 0)).trans
      (he A' B' (by simpa [A',B'] using hAB) u' v')

def perturb (d : ℕ) (E : ℕ → ℕ → ℝ) (s : ℝ) : MatrixFin d :=
  fun x y => (1+s*E x.val y.val)/((2:ℝ)^d)^2

theorem perturb_ok (d b q : ℕ) (E : ℕ → ℕ → ℝ) (hE : Lifted (2^d) b q E)
    (s : ℝ) (hs : |s| ≤ 1) : intOk d b (perturb d E s) := by
  classical
  have h₂ : 0 < (2:ℝ)^d := by positivity
  have hsq : 0 < ((2:ℝ)^d)^2 := by positivity
  refine ⟨?_,?_,?_⟩
  · intro x y
    have hab : |s*E x.val y.val| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul hs (hE.1 _ x.isLt _ y.isLt) (abs_nonneg _) zero_le_one).trans_eq
        (by norm_num)
    exact ⟨div_nonneg (by linarith [(abs_le.mp hab).1]) hsq.le,
      div_le_div_of_nonneg_right (by linarith [(abs_le.mp hab).2]) hsq.le⟩
  · intro x
    have hrow : ∑ y : Fin (2^d), E x.val y.val = 0 :=
      (Fin.sum_univ_eq_sum_range (E x.val) (2^d)).trans (hE.2.1 _ x.isLt).1
    have hcol : ∑ y : Fin (2^d), E y.val x.val = 0 :=
      (Fin.sum_univ_eq_sum_range (fun y => E y x.val) (2^d)).trans (hE.2.1 _ x.isLt).2
    constructor
    · simp only [perturb, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
        hrow, mul_zero, add_zero, sum_const, Fintype.card_fin, Finset.card_univ,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_one]
      field_simp
    · simp only [perturb, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
        hcol, mul_zero, add_zero, sum_const, Fintype.card_fin, Finset.card_univ,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_one]
      field_simp
  · intro A B hAB u v
    let p (x y : Fin (2^d)) := (∀ i ∈ A, x.val.testBit i.val = u i) ∧
        (∀ j ∈ B, y.val.testBit j.val = v j)
    let K := ((2:ℝ)^d)^2
    change (∑ x, ∑ y, if p x y then (1+s*E x.val y.val)/K else 0) = _
    have hsplit (x y : Fin (2^d)) :
        (if p x y then (1+s*E x.val y.val)/K else 0) =
          (if p x y then 1/K else 0) + s/K*(if p x y then E x.val y.val else 0) := by
        by_cases h : p x y
        · simp only [h, ite_true]
          ring
        · simp [h]
    simp only [hsplit, sum_add_distrib, ← mul_sum]
    have hz := fin_bits_zero d b E hE.2.2.1 A B hAB u v
    change (∑ x, ∑ y, if p x y then E x.val y.val else 0) = 0 at hz
    rw [hz,mul_zero,add_zero]
    exact uniform_int_box d A B u v

theorem perturb_mom (d b q : ℕ) (E : ℕ → ℕ → ℝ) (hE : Lifted (2^d) b q E)
    (k : ℤ) (j : ℕ) (hj : j ≤ q) :
    mom d (perturb d E 1) k j = mom d (perturb d E (-1)) k j := by
  classical
  let Z : ℝ := (2:ℝ)^d
  let p : ℝ[X] := (Polynomial.C (1/(2*Z))*Polynomial.X)^j
  have hp : p.natDegree ≤ q := by
    have hbase : (Polynomial.C (1/(2*Z))*Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    calc
      p.natDegree ≤ j*(Polynomial.C (1/(2*Z))*Polynomial.X).natDegree := Polynomial.natDegree_pow_le
      _ ≤ j*1 := Nat.mul_le_mul_left _ hbase
      _ ≤ q := by simpa using hj
  have hev (x y : ℕ) : p.eval ((x:ℝ)+y) = (((x:ℝ)+y)/(2*Z))^j := by
    dsimp [p]
    rw [Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    congr 1
    ring
  have hz : (∑ x : Fin (2^d), ∑ y : Fin (2^d), if (x.val:ℤ)-y.val=k
      then E x.val y.val * p.eval ((x.val:ℝ)+y.val) else 0) = 0 :=
    (sum_nat₂ (2^d) (fun x y => if (x:ℤ)-y=k then E x y * p.eval ((x:ℝ)+y) else 0)).trans
      (hE.2.2.2.1 k p hp)
  have heq (x y : Fin (2^d)) :
      (if (x.val:ℤ)-y.val=k then perturb d E 1 x y * (((x.val:ℝ)+y.val)/(2*Z))^j else 0) -
      (if (x.val:ℤ)-y.val=k then perturb d E (-1) x y * (((x.val:ℝ)+y.val)/(2*Z))^j else 0) =
        (2/Z^2) * (if (x.val:ℤ)-y.val=k then E x.val y.val * p.eval ((x.val:ℝ)+y.val) else 0) := by
    split_ifs
    · rw [hev]
      simp only [perturb, ← show Z = (2:ℝ)^d by rfl]
      ring
    · simp
  apply sub_eq_zero.mp
  let a (x y : Fin (2^d)) : ℝ := if (x.val:ℤ)-y.val=k then
    perturb d E 1 x y * (((x.val:ℝ)+y.val)/(2*Z))^j else 0
  let b' (x y : Fin (2^d)) : ℝ := if (x.val:ℤ)-y.val=k then
    perturb d E (-1) x y * (((x.val:ℝ)+y.val)/(2*Z))^j else 0
  change (∑ x, ∑ y, a x y) - (∑ x, ∑ y, b' x y) = 0
  have hsub (x y : Fin (2^d)) : a x y - b' x y =
      (2/Z^2) * (if (x.val:ℤ)-y.val=k then E x.val y.val * p.eval ((x.val:ℝ)+y.val) else 0) := heq x y
  simp_rw [← sum_sub_distrib, hsub, ← Finset.mul_sum]
  rw [hz, mul_zero]

theorem perturb_tri (d b q : ℕ) (E : ℕ → ℕ → ℝ) (hE : Lifted (2^d) b q E) :
    1/(2:ℝ)^b < tri d (perturb d E 1) - tri d (perturb d E (-1)) := by
  classical
  let Z : ℝ := (2:ℝ)^d
  have hZ : 0 < Z := by positivity
  have hs : (∑ x : Fin (2^d), ∑ y : Fin (2^d),
      if x.val + y.val < 2^d then E x.val y.val else 0) = tr (2^d) E :=
    sum_nat₂ (2^d) (fun x y => if x+y < 2^d then E x y else 0)
  have heq (x y : Fin (2^d)) :
    (if x.val+y.val < 2^d then perturb d E 1 x y else 0) -
    (if x.val+y.val < 2^d then perturb d E (-1) x y else 0) =
      (2/Z^2) * (if x.val+y.val < 2^d then E x.val y.val else 0) := by
    split_ifs
    · simp only [perturb, ← show Z = (2:ℝ)^d by rfl]
      ring
    · simp
  have hdiff :
      tri d (perturb d E 1) - tri d (perturb d E (-1)) = (2/Z^2) * tr (2^d) E := by
    unfold tri
    rw [← sum_sub_distrib]
    simp_rw [← sum_sub_distrib, heq, ← Finset.mul_sum]
    rw [hs]
  rw [hdiff, div_mul_eq_mul_div, lt_div_iff₀ (by positivity : 0 < Z^2)]
  have hT := hE.2.2.2.2
  change ((↑((2:ℕ)^d):ℝ)^2)/(2*(2:ℝ)^b) < _ at hT
  push_cast at hT
  change Z^2/(2*(2:ℝ)^b) < _ at hT
  have hB : 0 < (2:ℝ)^b := by positivity
  have ht := (div_lt_iff₀ (show 0 < 2*(2:ℝ)^b by positivity)).mp hT
  rw [div_mul_eq_mul_div, div_lt_iff₀ hB, one_mul]
  calc
    Z^2 < tr (2^d) E * (2*(2:ℝ)^b) := ht
    _ = 2 * tr (2^d) E * (2:ℝ)^b := by ring

theorem not_good_of_lifted (d b q j : ℕ) (E : ℕ → ℕ → ℝ) (hE : Lifted (2^d) b q E)
    (hj : j ≤ q) : ¬ intGood d b j := by
  intro h
  have hg := h (perturb d E 1) (perturb d E (-1))
    (perturb_ok d b q E hE 1 (by norm_num)) (perturb_ok d b q E hE (-1) (by norm_num))
    (fun k i hi => perturb_mom d b q E hE k i (hi.trans hj))
  exact (not_lt_of_ge ((abs_le.mp hg).2)) (perturb_tri d b q E hE)

end
end X10

