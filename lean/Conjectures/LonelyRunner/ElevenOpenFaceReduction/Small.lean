import Mathlib
open scoped Classical
namespace EFace

theorem small : (by
  classical
  exact
    let feasible : ℕ → (Fin 10 → ℕ) → (Fin 10 → ℚ) → ℕ → Prop := fun h a φ j =>
      j < h ∧ ∀ i,
        let x := Int.fract (φ i + (j : ℚ) * (a i : ℚ) / (h : ℚ))
        (1 : ℚ) / 20 < x ∧ x < (19 : ℚ) / 20
    ∀ ten : ℕ → (Fin 10 → ℕ) → (Fin 10 → ℚ) → Option ℕ,
    (∀ (h : ℕ) (a : Fin 10 → ℕ) (φ : Fin 10 → ℚ), 0 < h →
      ((ten h a φ = none) ↔ ¬ ∃ j : ℕ, feasible h a φ j) ∧
      (∀ j, ten h a φ = some j → feasible h a φ j)) →
    ∀ (h : ℕ) (a : Fin 11 → ℕ) (φ : Fin 11 → ℚ), 0 < h →
    let d : Fin 11 → ℕ := fun i => h / Nat.gcd h (a i)
    let onGrid : ℕ → Prop := fun j => j < h ∧
      ∀ i, let y := Int.fract (φ i + (j : ℚ) * (a i : ℚ) / (h : ℚ))
           (1 : ℚ) / 20 < y ∧ y < (19 : ℚ) / 20
    let x : Fin 11 → ℕ → ℚ := fun i j =>
        Int.fract (φ i + (j : ℚ) * (a i : ℚ) / (h : ℚ))
    let good : Fin 11 → ℕ → Prop := fun i j =>
        (1 : ℚ) / 20 < x i j ∧ x i j < (19 : ℚ) / 20
    (∃ i, d i ≤ 150000) →
        ∃ (i : Fin 11) (f : Fin 10 → Fin 11),
          d i ≤ 150000 ∧ Function.Injective f ∧ (∀ k, f k ≠ i) ∧
          let child : ℕ → Option ℕ := fun z =>
            ten (h / d i) (fun k => a (f k)) (fun k => x (f k) z)
          let C := ((Finset.range (d i)).filter (good i)).biUnion (fun z =>
            match child z with
            | none => (∅ : Finset ℕ)
            | some t => {z + d i * t})
          C.card ≤ 150000 ∧ (∀ j ∈ C, onGrid j) ∧
          ((∃ j, onGrid j) ↔ C.Nonempty)) := by
  intro feasible ten hten h a φ hh d onGrid x good hs
  obtain ⟨i,hi⟩ := hs
  let n := d i
  let q := h/n
  have hg : n * Nat.gcd h (a i) = h := Nat.div_mul_cancel (Nat.gcd_dvd_left h (a i))
  have hn : 0 < n := Nat.pos_of_ne_zero (fun e => by rw [e,zero_mul] at hg; omega)
  have eq : n*q=h := Nat.mul_div_cancel' ⟨_,hg.symm⟩
  have hq : 0 < q := Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at eq; omega)
  have dv : q ∣ a i := by
    have e : q = Nat.gcd h (a i) := Nat.eq_of_mul_eq_mul_left hn (eq.trans hg.symm)
    rw [e]
    exact Nat.gcd_dvd_right _ _
  have shift (j : Fin 11) (z t : ℕ) :
      x j (z+n*t) = Int.fract (x j z + (t:ℚ)*(a j:ℚ)/(q:ℚ)) := by
    unfold x
    rw [Int.fract_fract_add,← eq]
    push_cast
    congr 1
    field_simp
    ring
  have period (z t : ℕ) : good i (z+n*t) ↔ good i z := by
    have e : (t:ℚ)*(a i:ℚ)/(q:ℚ) = ((t*(a i/q):ℕ):ℚ) := by
      have e' : ((a i / q:ℕ):ℚ) * q = (a i:ℚ) := by exact_mod_cast Nat.div_mul_cancel dv
      rw [Nat.cast_mul,div_eq_iff (by positivity),mul_assoc,e']
    unfold good
    rw [shift,e,Int.fract_add_natCast,show Int.fract (x i z) = x i z by simp [x]]
  let f : Fin 10 → Fin 11 := i.succAbove
  refine ⟨i,f,hi,Fin.succAbove_right_injective,Fin.succAbove_ne i,?_⟩
  intro child C
  have card : C.card ≤ 150000 := by
    unfold C
    refine le_trans (Finset.card_biUnion_le_card_mul _ _ 1 ?_) ?_
    · intro z _
      split <;> simp
    · rw [mul_one]
      exact (Finset.card_filter_le _ _).trans ((Finset.card_range _).le.trans hi)
  have ok (j : ℕ) (hj : j ∈ C) : onGrid j := by
    obtain ⟨z,hz,hj⟩ := Finset.mem_biUnion.mp hj
    obtain ⟨hr,gh⟩ := Finset.mem_filter.mp hz
    have hz := Finset.mem_range.mp hr
    cases he : child z with
    | none => simp [he] at hj
    | some t =>
      simp only [he,Finset.mem_singleton] at hj
      subst j
      obtain ⟨ht,hk⟩ := (hten q (fun k => a (f k)) (fun k => x (f k) z) hq).2 t he
      constructor
      · calc
          _ < n*(t+1) := by rw [Nat.mul_succ]; change z+n*t < n*t+n; omega
          _ ≤ n*q := Nat.mul_le_mul_left _ ht
          _ = h := eq
      · intro r
        change good r (z+n*t)
        by_cases hri : r=i
        · subst r
          exact (period z t).mpr gh
        obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hri
        unfold good
        rw [shift]
        exact hk k
  refine ⟨card,ok,?_,fun ⟨j,hj⟩ => ⟨j,ok j hj⟩⟩
  rintro ⟨j,hj,hall⟩
  let z := j % n
  let t := j / n
  have hz : z<n := Nat.mod_lt _ hn
  have ht : t<q := (Nat.div_lt_iff_lt_mul hn).mpr (by rw [mul_comm,eq]; exact hj)
  have ej : z+n*t = j := Nat.mod_add_div _ _
  have all (r : Fin 11) : good r (z+n*t) := by rw [ej]; exact hall r
  have mem : z ∈ ((Finset.range (d i)).filter (good i)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hz,(period z t).mp (all i)⟩
  cases e : child z with
  | none =>
    exfalso
    apply (hten q (fun k => a (f k)) (fun k => x (f k) z) hq).1.mp e
    refine ⟨t,ht,?_⟩
    intro k
    have h := all (f k)
    unfold good at h
    rw [shift] at h
    exact h
  | some r =>
    exact ⟨z+n*r,Finset.mem_biUnion.mpr ⟨z,mem,by simp [e,n]⟩⟩

end EFace
