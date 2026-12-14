import Conjectures.Goldbach.Ff17MeanSquare
import Mathlib
import Conjectures.Goldbach.Ff17TruncatedSeries

theorem Conjectures.Goldbach.Ff17Exceptions : (by
  classical
  exact
    let ok := fun (n m : ℕ) (H : Polynomial (ZMod 2)) =>
      H ≠ 0 ∧ Polynomial.X * (Polynomial.X + 1) ∣ H ∧
      (if m = n then H.natDegree < n else H.natDegree = n)
    let prime := fun (l : ℕ) (f : Polynomial (ZMod 2)) => f.natDegree = l ∧ Irreducible f
    let R := fun (n m : ℕ) (H : Polynomial (ZMod 2)) =>
      (n : ℝ) * m * (({f | prime n f ∧ prime m (H-f)} : Set (Polynomial (ZMod 2))).ncard : ℝ)
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, n < 2*m → m ≤ n →
      (({H | ok n m H ∧ R n m H = 0} : Set (Polynomial (ZMod 2))).ncard : ℝ)
        ≤ C * (n : ℝ)^3 * (2 : ℝ)^((3*n)/2 - m)) := by
  classical
  intro ok prime R
  have fin (n : ℕ) (s : Set (Polynomial (ZMod 2))) (h : ∀ p ∈ s, p.natDegree ≤ n) :
      s.Finite := by
    let v : s → Fin (n+1) → ZMod 2 := fun p i => p.val.coeff i.val
    apply Finite.of_injective v
    intro p q hpq
    apply Subtype.ext
    ext i
    by_cases hi : i < n+1
    · exact congrFun hpq ⟨i,hi⟩
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((h _ p.property).trans_lt (by omega : n < i)),
          Polynomial.coeff_eq_zero_of_natDegree_lt ((h _ q.property).trans_lt (by omega : n < i))]
  have ms := Conjectures.Goldbach.Ff17MeanSquare
  obtain ⟨C,hC,N,hN⟩ := ms
  obtain ⟨M,hM⟩ := Conjectures.Goldbach.Ff17TruncatedSeries
  refine ⟨1024*C,by positivity, max N M, ?_⟩
  intro n hn m hm hmn
  let E := {H : Polynomial (ZMod 2) | ok n m H ∧ R n m H = 0}
  have deg (H : Polynomial (ZMod 2)) (h : ok n m H) : H.natDegree ≤ n := by
    have h' := h.2.2
    split at h' <;> omega
  have fe := fin n E (fun H h => deg H h.1)
  let T := {p : Polynomial (ZMod 2) | Irreducible p ∧ p.natDegree ≤ n/2}
  have ft := fin (n/2) T fun p h => h.2
  let P := ft.toFinset
  have hp : ∀ p, p ∈ P ↔ Irreducible p ∧ p.natDegree ≤ n/2 := fun _ => ft.mem_toFinset
  have ha := hN n (le_of_max_le_left hn) m hm hmn P hp fe.toFinset
    (fun H h => (fe.mem_toFinset.mp h).1)
  let w := fun (H p : Polynomial (ZMod 2)) =>
      let v := (2 : ℝ)^p.natDegree - 1
      if p ∣ H then 1/v else -1/v^2
  let S := fun (H : Polynomial (ZMod 2)) =>
      ∑ D ∈ P.powerset.filter (fun D => (∑ p ∈ D, p.natDegree) ≤ n/2), ∏ p ∈ D, w H p
  have bd : (E.ncard:ℝ) * ((2:ℝ)^m/32)^2 ≤ C * (n:ℝ)^3 * 2^(m+(3*n)/2) := by
    rw [Set.ncard_eq_toFinset_card E fe]
    calc
      _ = ∑ _H ∈ fe.toFinset, ((2:ℝ)^m/32)^2 := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ ∑ H ∈ fe.toFinset, (R n m H - 2^m * S H)^2 := by
        refine Finset.sum_le_sum fun H h => ?_
        obtain ⟨ho,hr⟩ := fe.mem_toFinset.mp h
        have hl : (1:ℝ)/32 ≤ S H := hM n (le_of_max_le_right hn) P H
          (fun p h => ((hp p).mp h).1) ho.1 (deg H ho) ho.2.1
        rw [hr,zero_sub,neg_sq,div_eq_mul_one_div]
        gcongr
      _ ≤ _ := ha
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ((2:ℝ)^m/32)^2)
  apply bd.trans
  have he : m + (3*n)/2 = ((3*n)/2-m) + m*2 := by omega
  rw [he,pow_add,pow_mul]
  exact le_of_eq (by ring)
