import Conjectures.Goldbach.Ogp13DominantTail.OgDefs
import Conjectures.Erdos.SkolemMergedTail

namespace OG
open Polynomial Finset

private theorem eval_poly (z : ℂ) (P : List ℤ) : aeval z (poly P) = val z P := by
  simp only [poly, val, map_sum, map_mul, map_pow, map_intCast, aeval_X]

private theorem rational_row {P : List ℤ} {z : ℂ} (hp : Irreducible (poly P))
    (ha : val z P = 0) (d r : ℕ) (t : List ℤ) :
    ∃ f : Fin (P.length + 1) → ℚ,
      ∑ j, algebraMap ℚ ℂ (f j) * z^j.val = (d:ℂ)⁻¹ * z^r * val z t := by
  let p : ℚ[X] := C ((d:ℚ)⁻¹) * X^r * poly t
  have hr : (p % poly P).natDegree < P.length + 1 := by
    refine Nat.lt_succ_of_le ((natDegree_le_natDegree (degree_mod_lt p hp.ne_zero).le).trans ?_)
    unfold poly
    refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    exact natDegree_mul_le.trans (by simpa using (mem_range.mp hi).le)
  have he := congrArg (aeval z) (EuclideanDomain.mod_add_div p (poly P))
  rw [map_add, map_mul, eval_poly, ha, zero_mul, add_zero] at he
  refine ⟨fun j => (p % poly P).coeff j.val, ?_⟩
  rw [aeval_eq_sum_range' hr, ← Fin.sum_univ_eq_sum_range] at he
  simp only [Algebra.smul_def] at he
  refine he.trans ?_
  simp only [p, map_mul, map_pow, aeval_C, map_inv₀, map_natCast, aeval_X, eval_poly]

private abbrev Slots (P : List ℤ) (c : Data) := Fin (P.length + 1) × Fin c.length

private noncomputable def coord {P : List ℤ} {c : Data} (z : ℂ) (u : ℕ → ℝ)
    (n : ℕ) (i : Slots P c) : ℂ := z ^ i.1.val * u (n + i.2.val)

private theorem rows_exist {P : List ℤ} {α : ℝ} {d : ℕ} {c v : Data} {u : ℕ → ℝ}
    (hp : Irreducible (poly P)) (ha : val α P = 0)
    (hd : 0 < d) (hu : Rec α d c v u) (i : Slots P c) :
    ∃ f : Slots P c → ℚ, ∀ n : ℕ,
      ∑ j, algebraMap ℚ ℂ (f j) * coord α u n j = coord α u (n+1) i := by
  by_cases hi : i.2.val + 1 < c.length
  · let next : Slots P c := (i.1, ⟨i.2.val + 1, hi⟩)
    refine ⟨fun j => if j = next then 1 else 0, fun n => ?_⟩
    rw [sum_eq_single next]
    · simp [coord, next, show n + 1 + i.2.val = n + (i.2.val + 1) by omega]
    · intro j _ hj
      simp [hj]
    · simp
  choose f hf using fun j : Fin c.length => rational_row hp ha d i.1.val (c.getD j.val [])
  refine ⟨fun j => f j.2 j.1, fun n => ?_⟩
  rw [Fintype.sum_prod_type_right]
  have hrec := hu.2 n
  rw [← Fin.sum_univ_eq_sum_range] at hrec
  calc
    _ = (d:ℂ)⁻¹ * (α:ℂ)^i.1.val *
        ∑ j : Fin c.length, val α (c.getD j.val []) * u (n + j.val) := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      simp only [coord, ← mul_assoc]
      rw [← sum_mul, hf j]
    _ = _ := by
      rw [← hrec, coord, show n + 1 + i.2.val = n + c.length by omega]
      have hd' : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
      field_simp

theorem matrix_rep {P : List ℤ} {α : ℝ} {d : ℕ} {c v : Data} {u : ℕ → ℝ}
    (hp : Irreducible (poly P)) (ha : val α P = 0)
    (hd : 0 < d) (hk : 0 < c.length) (hu : Rec α d c v u) :
    ∃ (M : Matrix (Fin (width P c)) (Fin (width P c)) ℚ)
      (w : CobaltSkolem.V (width P c)) (i : Fin (width P c)),
        ∀ n : ℕ, (CobaltSkolem.op M ^ n) w i = (u n : ℂ) := by
  choose f hf using rows_exist hp ha hd hu
  have hcard : Fintype.card (Slots P c) = width P c := by simp [Slots, width]
  let e := (Fintype.equivFinOfCardEq hcard).symm
  let M : Matrix (Fin (width P c)) (Fin (width P c)) ℚ :=
    Matrix.of fun i j => f (e i) (e j)
  let w (n : ℕ) : CobaltSkolem.V (width P c) := fun i => coord α u n (e i)
  have hw (n : ℕ) : (CobaltSkolem.op M ^ n) (w 0) = w n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih]
      funext i
      rw [CobaltSkolem.op, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
      refine Eq.trans ?_ (hf (e i) n)
      exact Fintype.sum_equiv e _ _ fun _ => rfl
  refine ⟨M, w 0, e.symm (0, ⟨0,hk⟩), fun n => ?_⟩
  rw [hw]
  simp [w, coord]

end OG
