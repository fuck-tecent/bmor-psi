import Mathlib
open Finset Polynomial
open scoped Classical

private lemma no_scale {P Q : Polynomial ℤ} (hl : P.coeff 2 ≠ Q.coeff 2)
    (hc : P.coeff 0 = Q.coeff 0) (hz : P.coeff 0 ≠ 0) (a : ℤ) : P ≠ C a * Q := by
  intro h
  have he := congrArg (fun f : Polynomial ℤ => f.coeff 0) h
  change P.coeff 0 = (C a * Q).coeff 0 at he
  rw [coeff_C_mul, ← hc] at he
  have ha : a = 1 := mul_right_cancel₀ hz (he.symm.trans (one_mul _).symm)
  rw [ha,C_1,one_mul] at h
  exact hl (by rw [h])

private lemma unit_poly {A : Polynomial ℤ} (ha : ¬IsUnit A) : A^2-1 ≠ 0 := by
  intro he
  have h := sub_eq_zero.mp he
  rw [sq] at h
  exact ha (.of_mul_eq_one A h)

private lemma prime_many {H : Finset ℤ} {P : Polynomial ℤ} (hd : P.natDegree = 2)
    (hp : ∀ t ∈ H, 5 < P.eval t ∧ (P.eval t).toNat.Prime) (hh : 8 < H.card) :
    Irreducible P := by
  refine ⟨not_isUnit_of_natDegree_pos _ (by omega),?_⟩
  intro A B he
  by_contra! hn
  have hz : P ≠ 0 := by intro h; simp [h] at hd
  have hz' : A*B ≠ 0 := he ▸ hz
  have h1 := left_ne_zero_of_mul hz'
  have h2 := right_ne_zero_of_mul hz'
  have hd' : A.natDegree + B.natDegree = 2 := by rw [← natDegree_mul h1 h2,← he,hd]
  let F := (A^2-1)*(B^2-1)
  have hf : F ≠ 0 := mul_ne_zero (unit_poly hn.1) (unit_poly hn.2)
  have hu : H.card ≤ F.natDegree := by
    apply card_le_degree_of_subset_roots
    intro t ht
    apply (mem_roots hf).mpr
    obtain ⟨hx,hp'⟩ := hp t ht
    have hpr : Prime (P.eval t) := Int.prime_iff_natAbs_prime.mpr
      (by rw [show (P.eval t).natAbs = (P.eval t).toNat by omega];exact hp')
    have hab : P.eval t = A.eval t * B.eval t := by rw [he,eval_mul]
    change F.eval t = 0
    rcases hpr.irreducible.2 hab with ha|hb
    · simp [F,Int.isUnit_sq ha]
    · simp [F,Int.isUnit_sq hb]
  have hdF : F.natDegree ≤ 2*A.natDegree+2*B.natDegree := by
    unfold F
    apply natDegree_mul_le.trans
    apply Nat.add_le_add <;> apply (natDegree_sub_le _ _).trans <;> simp [natDegree_pow,mul_comm]
  omega

private lemma prim_mod {P : Polynomial ℤ} (hP : P.IsPrimitive) {p : ℕ} (hp : p.Prime) :
    P.map (Int.castRingHom (ZMod p)) ≠ 0 := by
  intro h
  have hd : C (p:ℤ) ∣ P := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro n
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have he := congrArg (fun f : Polynomial (ZMod p) => f.coeff n) h
    simpa [coeff_map] using he
  have hpr : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  exact hpr.not_isUnit (hP _ hd)

private lemma mod_large {P Q : Polynomial ℤ} (hd : P.natDegree = 2) (he : Q.natDegree = 2)
    (hP : P.IsPrimitive) (hQ : Q.IsPrimitive) {p : ℕ} (hp : p.Prime) (hl : 5 < p) :
    ∃ r : ℤ, ¬ (p : ℤ) ∣ r * P.eval r * Q.eval r := by
  let hpFact : Fact p.Prime := ⟨hp⟩
  let φ := Int.castRingHom (ZMod p)
  let F := X * P.map φ * Q.map φ
  have hn : F ≠ 0 := mul_ne_zero (mul_ne_zero X_ne_zero (prim_mod hP hp)) (prim_mod hQ hp)
  have hdeg : F.natDegree < Fintype.card (ZMod p) := by
    rw [ZMod.card]
    have hx : (P.map φ).natDegree ≤ 2 := natDegree_map_le.trans_eq hd
    have hy : (Q.map φ).natDegree ≤ 2 := natDegree_map_le.trans_eq he
    refine lt_of_le_of_lt (natDegree_mul_le.trans (Nat.add_le_add
      (natDegree_mul_le.trans (Nat.add_le_add (natDegree_X.le) hx)) hy)) hl
  by_contra! h
  apply hn
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero F (f:=id) Function.injective_id _ hdeg
  intro x
  let r : ℤ := x.val
  have hr : φ r = x := by simp [φ,r]
  change F.eval x = 0
  rw [← hr]
  simp only [F,eval_mul,eval_X,eval_map_apply,← map_mul]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (h r)

private lemma small_avoid {p : ℕ} (hp : p.Prime) (hl : p ≤ 5) {x : ℤ}
    (hx : 5 < x) (hpr : x.toNat.Prime) : ¬(p:ℤ) ∣ x := by
  intro h
  have hd : p ∣ x.toNat := by
    rw [← Int.natCast_dvd_natCast,Int.toNat_of_nonneg (by omega : 0 ≤ x)]
    exact h
  rcases (Nat.dvd_prime hpr).mp hd with e|e
  · exact hp.ne_one e
  · omega

theorem Conjectures.Goldbach.FixedEvenPrimitiveQuadraticPairPrimeHitFilter : (by
  classical
  exact ∀ (S : Finset ℤ) (P Q : Polynomial ℤ),
    P.natDegree = 2 → Q.natDegree = 2 → P.coeff 2 ≠ Q.coeff 2 →
    P.coeff 0 = Q.coeff 0 → P.coeff 0 ≠ 0 →
    let H := S.filter (fun t =>
      5 < t ∧ t.toNat.Prime ∧ 5 < P.eval t ∧ (P.eval t).toNat.Prime ∧
      5 < Q.eval t ∧ (Q.eval t).toNat.Prime)
    (∀ a : ℤ, P ≠ Polynomial.C a * Q ∧ Q ≠ Polynomial.C a * P) ∧
    (¬ (P.IsPrimitive ∧ Q.IsPrimitive ∧ Irreducible P ∧ Irreducible Q) →
        H.card ≤ 8) ∧
    (P.IsPrimitive → Q.IsPrimitive → H.Nonempty →
      ∀ p : ℕ, p.Prime → ∃ r : ℤ, ¬ (p : ℤ) ∣ r * P.eval r * Q.eval r)) := by
  intro S P Q hd he hl hc hz H
  refine ⟨fun a => ⟨no_scale hl hc hz a,no_scale (Ne.symm hl) hc.symm (hc ▸ hz) a⟩,?_,?_⟩
  · intro h
    by_contra! hh
    have h1 : Irreducible P := prime_many hd (fun t ht =>
      ⟨(mem_filter.mp ht).2.2.2.1,(mem_filter.mp ht).2.2.2.2.1⟩) hh
    have h2 : Irreducible Q := prime_many he (fun t ht => (mem_filter.mp ht).2.2.2.2.2) hh
    exact h ⟨h1.isPrimitive (by omega),h2.isPrimitive (by omega),h1,h2⟩
  · intro hP hQ hH p hp
    by_cases h : 5 < p
    · exact mod_large hd he hP hQ hp h
    obtain ⟨t,ht⟩ := hH
    obtain ⟨_,h1,h2,h3,h4,h5,h6⟩ := mem_filter.mp ht
    have hpr : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    refine ⟨t,fun ht => ?_⟩
    rcases hpr.dvd_or_dvd ht with h12|h3'
    · exact (hpr.dvd_or_dvd h12).elim (small_avoid hp (le_of_not_gt h) h1 h2)
        (small_avoid hp (le_of_not_gt h) h3 h4)
    · exact small_avoid hp (le_of_not_gt h) h5 h6 h3'
