import Conjectures.LonelyRunner.TenOpenFaceCompression.Defs

namespace TFace
open scoped Classical

private lemma pick (n : ℕ) (child : ℕ → Option ℕ) :
    ∃ out : Option ℕ, ((out = none) ↔ ∀ z < n, child z = none) ∧
      (∀ k, out = some k → ∃ z < n, ∃ t, child z = some t ∧ k = z+n*t) := by
  by_cases h : ∀ z < n, child z = none
  · exact ⟨none,iff_of_true rfl h,by simp⟩
  push Not at h
  obtain ⟨z,hz,he⟩ := h
  obtain ⟨t,ht⟩ := Option.ne_none_iff_exists'.mp he
  refine ⟨some (z+n*t), ⟨by simp,fun no => (he (no z hz)).elim⟩,?_⟩
  intro k hk
  exact ⟨z,hz,t,ht,(Option.some.inj hk).symm⟩

private lemma limits (r : ℕ) (hr : 0 < r) (hu : r ≤ 10) :
    1 ≤ lim (r-1) ∧ cap r * lim (r-1) ≤ lim r := by
  interval_cases r <;> decide +kernel

lemma goodShift {h q n : ℕ} (hn : 0<n) (hq : 0<q) (eq : n*q=h)
    (a : Fin 10 → ℕ) (φ : Fin 10 → ℚ) (j : Fin 10) (z t : ℕ) :
    good h a φ j (z+n*t) ↔ good q a (fun k => x h a φ k z) j t := by
  have e : x h a φ j (z+n*t) = x q a (fun k => x h a φ k z) j t := by
    unfold x
    rw [← eq]
    push_cast
    field_simp
    ring
  unfold good
  rw [e]

lemma goodPeriod {h q n : ℕ} (hn : 0<n) (hq : 0<q) (eq : n*q=h)
    (a : Fin 10 → ℕ) (φ : Fin 10 → ℚ) (i : Fin 10) (dv : q ∣ a i) (z t : ℕ) :
    good h a φ i (z+n*t) ↔ good h a φ i z := by
  have e : (t:ℚ)*(a i:ℚ)/(q:ℚ) = ((t*(a i/q):ℕ):ℚ) := by
    have e' : ((a i / q:ℕ):ℚ) * q = (a i:ℚ) := by exact_mod_cast Nat.div_mul_cancel dv
    rw [Nat.cast_mul,div_eq_iff (by positivity),mul_assoc,e']
  rw [goodShift hn hq eq]
  unfold good x
  rw [e,Int.fract_add_natCast]

theorem small (f : Run) (h : ℕ) (a : Fin 10 → ℕ) (φ : Fin 10 → ℚ) (S : Finset (Fin 10))
    (hh : 0<h)
    (ih : ∀ (g : ℕ) (ψ : Fin 10 → ℚ) (T : Finset (Fin 10)),
      0<g → T.card < S.card → Spec g a ψ T (f g a ψ T).1 (f g a ψ T).2)
    (hs : ∃ i ∈ S, d h a i ≤ cap S.card) :
    ∃ out count, Spec h a φ S out count ∧ Small f h a φ S out count := by
  obtain ⟨i,hi,ci⟩ := hs
  let n := d h a i
  let q := h/n
  have hg : n * Nat.gcd h (a i) = h := Nat.div_mul_cancel (Nat.gcd_dvd_left h (a i))
  have hn : 0 < n := Nat.pos_of_ne_zero (fun e => by rw [e,zero_mul] at hg; omega)
  have eq : n*q=h := Nat.mul_div_cancel' ⟨_,hg.symm⟩
  have hq : 0 < q := Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at eq; omega)
  have dv : q ∣ a i := by
    have e : q = Nat.gcd h (a i) := Nat.eq_of_mul_eq_mul_left hn (eq.trans hg.symm)
    rw [e]
    exact Nat.gcd_dvd_right _ _
  let shift := fun z k => x h a φ k z
  let T := S.erase i
  let child := fun z => if good h a φ i z then (f q a (shift z) T).1 else none
  let cost := fun z => if good h a φ i z then (f q a (shift z) T).2 else 1
  obtain ⟨out,noneEq,someEq⟩ := pick n child
  have spec (z : ℕ) := ih q (shift z) T hq (Finset.card_erase_lt_of_mem hi)
  have valid (k : ℕ) (hk : out = some k) : k < h ∧ ok h a φ S k := by
    obtain ⟨z,hz,t,he,rfl⟩ := someEq k hk
    unfold child at he
    split at he
    · rename_i g
      obtain ⟨ht,hk⟩ := (spec z).2.1 t he
      constructor
      · calc
          _ < n*(t+1) := by rw [Nat.mul_succ]; omega
          _ ≤ n*q := Nat.mul_le_mul_left _ ht
          _ = h := eq
      · intro j hj
        by_cases e : j = i
        · subst j
          exact (goodPeriod hn hq eq a φ i dv z t).mpr g
        · exact (goodShift hn hq eq a φ j z t).mpr (hk j (Finset.mem_erase.mpr ⟨e,hj⟩))
    · contradiction
  refine ⟨out,∑ z ∈ Finset.range n, cost z,⟨?_,valid,?_⟩,i,hi,ci,noneEq,someEq,rfl⟩
  · constructor
    · rintro he ⟨j,hj,hall⟩
      let z := j % n
      let t := j / n
      have hz : z<n := Nat.mod_lt _ hn
      have ht : t<q := (Nat.div_lt_iff_lt_mul hn).mpr (by rw [mul_comm,eq]; exact hj)
      have ej : z+n*t = j := Nat.mod_add_div _ _
      have all (r : Fin 10) (hr : r ∈ S) : good h a φ r (z+n*t) := by rw [ej]; exact hall r hr
      have g := (goodPeriod hn hq eq a φ i dv z t).mp (all i hi)
      have e := noneEq.mp he z hz
      rw [show child z = (f q a (shift z) T).1 by simp [child,g]] at e
      apply (spec z).1.mp e
      refine ⟨t,ht,?_⟩
      intro k hk
      exact (goodShift hn hq eq a φ k z t).mp (all k (Finset.mem_erase.mp hk).2)
    · intro hno
      cases ho : out with
      | none => rfl
      | some k => exact (hno ⟨k,valid k ho⟩).elim
  · have hpos : 0 < S.card := Finset.card_pos.mpr ⟨i,hi⟩
    have htop : S.card ≤ 10 := by simpa using Finset.card_le_univ S
    have lims := limits S.card hpos htop
    calc
      _ ≤ ∑ _z ∈ Finset.range n, lim (S.card-1) := by
        apply Finset.sum_le_sum
        intro z _
        unfold cost
        split
        · have e := (spec z).2.2
          rw [show T.card = S.card - 1 from Finset.card_erase_of_mem hi] at e
          exact e
        · exact lims.1
      _ = n * lim (S.card-1) := by simp
      _ ≤ cap S.card * lim (S.card-1) := Nat.mul_le_mul_right _ ci
      _ ≤ _ := lims.2

end TFace
