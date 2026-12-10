import Conjectures.Goldbach.F2tUnconditionalKpointChowlaNorm.Part27a1FrobSplitAndMobiusFq

namespace F2tQ4b1

open Polynomial Finset
open Char2Chowla.Part27a1
open scoped Classical

abbrev F2 := ZMod 2
abbrev F2Poly := Polynomial F2

section SigmaAutomorphism

noncomputable def sigmaHom : F2Poly →+* F2Poly :=
  Polynomial.eval₂RingHom Polynomial.C (Polynomial.X + 1)

theorem sigmaHom_X : sigmaHom Polynomial.X = Polynomial.X + 1 := by
  simp [sigmaHom]

theorem sigmaHom_C (a : F2) : sigmaHom (Polynomial.C a) = Polynomial.C a := by
  simp [sigmaHom]

theorem sigmaHom_comp_self : sigmaHom.comp sigmaHom = RingHom.id F2Poly := by
  apply Polynomial.ringHom_ext
  · intro a; simp [sigmaHom]
  · simp only [RingHom.comp_apply, RingHom.id_apply, sigmaHom_X, map_add, map_one]
    have h2 : (1 : F2Poly) + 1 = 0 := add_self_polyK (K := F2) 1
    calc (Polynomial.X + 1) + 1 = Polynomial.X + (1 + 1) := by ring
      _ = Polynomial.X := by rw [h2, add_zero]

@[simp] theorem sigmaHom_invol (P : F2Poly) : sigmaHom (sigmaHom P) = P := by
  have h := RingHom.congr_fun sigmaHom_comp_self P
  simpa only [RingHom.comp_apply, RingHom.id_apply] using h

noncomputable def sigmaEquiv : F2Poly ≃+* F2Poly where
  toFun := sigmaHom
  invFun := sigmaHom
  left_inv := sigmaHom_invol
  right_inv := sigmaHom_invol
  map_mul' := sigmaHom.map_mul
  map_add' := sigmaHom.map_add

@[simp] theorem sigmaEquiv_apply (P : F2Poly) : sigmaEquiv P = sigmaHom P := rfl

@[simp] theorem sigmaEquiv_symm : sigmaEquiv.symm = sigmaEquiv := rfl

@[simp] theorem sigmaEquiv_invol (P : F2Poly) : sigmaEquiv (sigmaEquiv P) = P :=
  sigmaHom_invol P

@[simp] theorem sigmaEquiv_X : sigmaEquiv Polynomial.X = Polynomial.X + 1 := sigmaHom_X

@[simp] theorem sigmaEquiv_C (a : F2) : sigmaEquiv (Polynomial.C a) = Polynomial.C a := sigmaHom_C a

theorem sigmaEquiv_natDegree_le (P : F2Poly) : (sigmaEquiv P).natDegree ≤ P.natDegree := by
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun k hk => ?_)
  have hkle : k ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [map_mul, map_pow, sigmaEquiv_C, sigmaEquiv_X]
  have hdeg1 : (Polynomial.X + (1 : F2Poly)).natDegree = 1 := Polynomial.natDegree_X_add_C 1
  have hdegp : ((Polynomial.X + (1 : F2Poly)) ^ k).natDegree = k := by
    rw [Polynomial.natDegree_pow, hdeg1, mul_one]
  calc (Polynomial.C (P.coeff k) * (Polynomial.X + 1) ^ k).natDegree
      ≤ (Polynomial.C (P.coeff k)).natDegree + ((Polynomial.X + 1) ^ k).natDegree := Polynomial.natDegree_mul_le
    _ = 0 + k := by rw [Polynomial.natDegree_C, hdegp]
    _ ≤ P.natDegree := by omega

theorem sigmaEquiv_natDegree (P : F2Poly) : (sigmaEquiv P).natDegree = P.natDegree := by
  apply le_antisymm (sigmaEquiv_natDegree_le P)
  have h := sigmaEquiv_natDegree_le (sigmaEquiv P)
  rwa [sigmaEquiv_invol] at h

theorem f2_eq_zero_or_one (a : F2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem sigmaEquiv_monic_iff (P : F2Poly) : (sigmaEquiv P).Monic ↔ P.Monic := by
  have hF2 : ∀ Q : F2Poly, Q.Monic ↔ Q ≠ 0 := fun Q => by
    constructor
    · exact Polynomial.Monic.ne_zero
    · intro hne
      have hlc : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
      rw [Polynomial.Monic]
      rcases f2_eq_zero_or_one Q.leadingCoeff with h0 | h1
      · exact absurd h0 hlc
      · exact h1
  rw [hF2, hF2]
  exact sigmaEquiv.map_ne_zero_iff

theorem sigmaEquiv_squarefree_iff (P : F2Poly) : Squarefree (sigmaEquiv P) ↔ Squarefree P := by
  constructor
  · intro h d hd
    have hd' : sigmaEquiv d * sigmaEquiv d ∣ sigmaEquiv P := by
      rw [← map_mul]; exact map_dvd sigmaEquiv.toRingHom hd
    have hu := h (sigmaEquiv d) hd'
    have hu' := hu.map sigmaEquiv.toRingHom
    simpa [sigmaEquiv_invol] using hu'
  · intro h d hd
    have hd' : sigmaEquiv d * sigmaEquiv d ∣ P := by
      have h1 := map_dvd sigmaEquiv.toRingHom hd
      simpa [map_mul, sigmaEquiv_invol] using h1
    have hu := h (sigmaEquiv d) hd'
    have hu' := hu.map sigmaEquiv.toRingHom
    simpa [sigmaEquiv_invol] using hu'

theorem sigmaEquiv_irreducible_iff (P : F2Poly) : Irreducible (sigmaEquiv P) ↔ Irreducible P := by
  have h1 : ∀ Q : F2Poly, Irreducible Q → Irreducible (sigmaEquiv Q) := fun Q hQ => by
    refine ⟨fun hu => hQ.1 (by simpa [sigmaEquiv_invol] using hu.map sigmaEquiv.toRingHom),
      fun a b hab => ?_⟩
    have hab' : Q = sigmaEquiv a * sigmaEquiv b := by
      have := congrArg sigmaEquiv hab
      simpa [map_mul, sigmaEquiv_invol] using this
    rcases hQ.2 hab' with ha | hb
    · exact Or.inl (by simpa [sigmaEquiv_invol] using ha.map sigmaEquiv.toRingHom)
    · exact Or.inr (by simpa [sigmaEquiv_invol] using hb.map sigmaEquiv.toRingHom)
  exact ⟨fun h => by simpa [sigmaEquiv_invol] using h1 (sigmaEquiv P) h, h1 P⟩

theorem multiset_rel_card_eq {α β : Type*} {r : α → β → Prop} {s : Multiset α} {t : Multiset β}
    (h : Multiset.Rel r s t) : s.card = t.card := by
  induction h with
  | zero => rfl
  | cons _ _ ih => simp [ih]

theorem normalizedFactors_card_eq_of_inst (nm1 nm2 : NormalizationMonoid F2Poly) (P : F2Poly) :
    (@UniqueFactorizationMonoid.normalizedFactors F2Poly _ nm1 _ P).card =
      (@UniqueFactorizationMonoid.normalizedFactors F2Poly _ nm2 _ P).card := by
  by_cases h0 : P = 0
  · subst h0
    simp [@UniqueFactorizationMonoid.normalizedFactors_zero F2Poly _ nm1 _,
      @UniqueFactorizationMonoid.normalizedFactors_zero F2Poly _ nm2 _]
  · have hrel := UniqueFactorizationMonoid.factors_unique
      (fun q hq => @UniqueFactorizationMonoid.irreducible_of_normalized_factor F2Poly _ nm1 _ P q hq)
      (fun q hq => @UniqueFactorizationMonoid.irreducible_of_normalized_factor F2Poly _ nm2 _ P q hq)
      ((@UniqueFactorizationMonoid.prod_normalizedFactors F2Poly _ nm1 _ P h0).trans
        (@UniqueFactorizationMonoid.prod_normalizedFactors F2Poly _ nm2 _ P h0).symm)
    exact multiset_rel_card_eq hrel

theorem sigmaEquiv_normalizedFactors_card (nm : NormalizationMonoid F2Poly) (P : F2Poly) :
    (@UniqueFactorizationMonoid.normalizedFactors F2Poly _ nm _ (sigmaEquiv P)).card =
      (@UniqueFactorizationMonoid.normalizedFactors F2Poly _ nm _ P).card := by
  by_cases h0 : P = 0
  · subst h0
    simp [@UniqueFactorizationMonoid.normalizedFactors_zero F2Poly _ nm _]
  · have h0' : sigmaEquiv P ≠ 0 := sigmaEquiv.map_ne_zero_iff.mpr h0
    set s := @UniqueFactorizationMonoid.normalizedFactors F2Poly _ nm _ P
    have hirr : ∀ q ∈ s.map sigmaEquiv, Irreducible q := by
      intro q hq
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hq
      exact (sigmaEquiv_irreducible_iff r).mpr
        (@UniqueFactorizationMonoid.irreducible_of_normalized_factor F2Poly _ nm _ P r hr)
    have hprod : Associated (s.map sigmaEquiv).prod (sigmaEquiv P) := by
      have ha := @UniqueFactorizationMonoid.prod_normalizedFactors F2Poly _ nm _ P h0
      have hmap : (s.map sigmaEquiv).prod = sigmaEquiv s.prod := by
        change (s.map sigmaEquiv.toRingHom).prod = sigmaEquiv.toRingHom s.prod
        exact (map_multiset_prod sigmaEquiv.toRingHom s).symm
      rw [hmap]
      exact ha.map sigmaEquiv.toRingHom
    have hrel := UniqueFactorizationMonoid.factors_unique
      (fun q hq => @UniqueFactorizationMonoid.irreducible_of_normalized_factor F2Poly _ nm _ (sigmaEquiv P) q hq)
      hirr
      ((@UniqueFactorizationMonoid.prod_normalizedFactors F2Poly _ nm _ (sigmaEquiv P) h0').trans hprod.symm)
    rw [multiset_rel_card_eq hrel, Multiset.card_map]

theorem muK_sigmaEquiv (P : F2Poly) : muK (sigmaEquiv P) = muK P := by
  unfold muK
  rw [sigmaEquiv_squarefree_iff]
  split_ifs
  · congr 1
    exact sigmaEquiv_normalizedFactors_card _ P
  · rfl

theorem sigmaEquiv_frob (A B : F2Poly) :
    sigmaEquiv (A ^ 2 + Polynomial.X * B ^ 2) =
      (sigmaEquiv (A + B)) ^ 2 + Polynomial.X * (sigmaEquiv B) ^ 2 := by
  rw [map_add, map_mul, map_pow, map_pow, sigmaEquiv_X, map_add, CharTwo.add_sq]
  ring

end SigmaAutomorphism

section EvenOddBijections

noncomputable def monicPolyF2 (d : ℕ) (c : Fin d → F2) : F2Poly :=
  Polynomial.X ^ d + ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)

noncomputable def degLTPolyF2 (d : ℕ) (c : Fin d → F2) : F2Poly :=
  ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)

theorem monicPolyF2_eq_degreeLTEquivMonic (d : ℕ) (c : Fin d → F2) :
    monicPolyF2 d c = ((degreeLTEquivMonicDegK F2 d) ((degreeLTEquivFun F2 d).symm c)).1 := by
  unfold monicPolyF2 degreeLTEquivMonicDegK degreeLTEquivFun
  simp only [Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]

theorem sum_monicPolyF2_eq_sum_monicDeg (d : ℕ) (f : F2Poly → ℤ) :
    letI : Fintype (MonicDegK F2 d) := fintypeMonicDegK F2 d
    (∑ c : Fin d → F2, f (monicPolyF2 d c)) = ∑ F : MonicDegK F2 d, f F.1 := by
  let _ : Fintype (MonicDegK F2 d) := fintypeMonicDegK F2 d
  let e : (Fin d → F2) ≃ MonicDegK F2 d :=
    (degreeLTEquivFun F2 d).symm.trans (degreeLTEquivMonicDegK F2 d)
  rw [← Equiv.sum_comp e (fun F => f F.1)]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  exact congrArg f (monicPolyF2_eq_degreeLTEquivMonic d c)

theorem sum_monicDeg_even_eq_sq (m : ℕ) (f : F2Poly → ℤ) :
    letI : Fintype (MonicDegK F2 (2 * m)) := fintypeMonicDegK F2 (2 * m)
    letI : Fintype (Polynomial.degreeLT F2 m) := fintypeDegreeLTK F2 m
    (∑ F : MonicDegK F2 (2 * m), f F.1) =
      ∑ x : Polynomial.degreeLT F2 m, ∑ y : Polynomial.degreeLT F2 m,
        f ((Polynomial.X ^ m + x.1) ^ 2 + Polynomial.X * y.1 ^ 2) := by
  let _ : Fintype (MonicDegK F2 (2 * m)) := fintypeMonicDegK F2 (2 * m)
  let _ : Fintype (MonicDegK F2 m) := fintypeMonicDegK F2 m
  let _ : Fintype (Polynomial.degreeLT F2 m) := fintypeDegreeLTK F2 m
  let e1 := frobSplitEquivEvenK (K := F2) m
  let e2 := (degreeLTEquivMonicDegK F2 m).prodCongr (Equiv.refl (Polynomial.degreeLT F2 m))
  let e := e2.trans e1.symm
  rw [← Equiv.sum_comp e (fun F => f F.1), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  have hx : (degreeLTEquivMonicDegK F2 m x).1 = Polynomial.X ^ m + x.1 := by
    simp [degreeLTEquivMonicDegK, add_comm]
  simp [e, e1, e2, frobSplitEquivEvenK, hx]

noncomputable def degreeLTSplitTop (m : ℕ) :
    Polynomial.degreeLT F2 (m + 1) ≃ F2 × Polynomial.degreeLT F2 m where
  toFun p :=
    (p.1.coeff m, ⟨p.1 - Polynomial.C (p.1.coeff m) * Polynomial.X ^ m, by
      rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
      intro j hj
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow]
      by_cases hjm : j = m
      · subst hjm; simp
      · have hgt : m + 1 ≤ j := by omega
        have h0 : p.1.coeff j = 0 := by
          have hp := Polynomial.degree_lt_iff_coeff_zero p.1 (m + 1) |>.mp (Polynomial.mem_degreeLT.mp p.2)
          exact hp j hgt
        simp [h0, hjm]⟩)
  invFun q :=
    ⟨Polynomial.C q.1 * Polynomial.X ^ m + q.2.1, by
      rw [Polynomial.mem_degreeLT]
      refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · by_cases hq : q.1 = 0
        · rw [hq, map_zero, zero_mul, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
        · rw [Polynomial.degree_C_mul_X_pow m hq]
          exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self m)
      · exact (Polynomial.mem_degreeLT.mp q.2.2).trans (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self m))⟩
  left_inv p := Subtype.ext (by ring)
  right_inv q := by
    have hqm : q.2.1.coeff m = 0 :=
      (Polynomial.degree_lt_iff_coeff_zero q.2.1 m).mp (Polynomial.mem_degreeLT.mp q.2.2) m le_rfl
    apply Prod.ext
    · simp [hqm]
    · apply Subtype.ext
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, ite_true, hqm, add_zero]
      ring

theorem sum_monicDeg_odd_eq_two_sq (m : ℕ) (f : F2Poly → ℤ) :
    letI : Fintype (MonicDegK F2 (2 * m + 1)) := fintypeMonicDegK F2 (2 * m + 1)
    letI : Fintype (Polynomial.degreeLT F2 m) := fintypeDegreeLTK F2 m
    (∑ F : MonicDegK F2 (2 * m + 1), f F.1) =
      (∑ x : Polynomial.degreeLT F2 m, ∑ y : Polynomial.degreeLT F2 m,
        f (x.1 ^ 2 + Polynomial.X * (Polynomial.X ^ m + y.1) ^ 2)) +
      (∑ x : Polynomial.degreeLT F2 m, ∑ y : Polynomial.degreeLT F2 m,
        f ((Polynomial.X ^ m + x.1) ^ 2 + Polynomial.X * (Polynomial.X ^ m + y.1) ^ 2)) := by
  let _ : Fintype (MonicDegK F2 (2 * m + 1)) := fintypeMonicDegK F2 (2 * m + 1)
  let _ : Fintype (MonicDegK F2 m) := fintypeMonicDegK F2 m
  let _ : Fintype (Polynomial.degreeLT F2 (m + 1)) := fintypeDegreeLTK F2 (m + 1)
  let _ : Fintype (Polynomial.degreeLT F2 m) := fintypeDegreeLTK F2 m
  let e1 := frobSplitEquivOddK (K := F2) m
  let e2 := (degreeLTSplitTop m).symm.prodCongr (degreeLTEquivMonicDegK F2 m)
  let e := e2.trans e1.symm
  rw [← Equiv.sum_comp e (fun F => f F.1), Fintype.sum_prod_type]
  have hprod : ∀ g : F2 × Polynomial.degreeLT F2 m → ℤ,
      (∑ p : F2 × Polynomial.degreeLT F2 m, g p) =
        (∑ x : Polynomial.degreeLT F2 m, g (0, x)) +
        (∑ x : Polynomial.degreeLT F2 m, g (1, x)) := fun g => by
    rw [Fintype.sum_prod_type]
    have h2 : (Finset.univ : Finset F2) = {0, 1} := by decide
    rw [h2, Finset.sum_pair (by decide : (0 : F2) ≠ 1)]
  rw [hprod]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
    have hy : (degreeLTEquivMonicDegK F2 m y).1 = Polynomial.X ^ m + y.1 := by
      simp [degreeLTEquivMonicDegK, add_comm]
    change f (((degreeLTSplitTop m).symm (0, x)).1 ^ 2 + Polynomial.X * (degreeLTEquivMonicDegK F2 m y).1 ^ 2) = _
    rw [hy]; simp [degreeLTSplitTop]
  · refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
    have hy : (degreeLTEquivMonicDegK F2 m y).1 = Polynomial.X ^ m + y.1 := by
      simp [degreeLTEquivMonicDegK, add_comm]
    change f (((degreeLTSplitTop m).symm (1, x)).1 ^ 2 + Polynomial.X * (degreeLTEquivMonicDegK F2 m y).1 ^ 2) = _
    rw [hy]; simp [degreeLTSplitTop]

end EvenOddBijections

section FourTermAndGowersCS

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem sum_sq_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f
  simpa [Finset.sum_const, nsmul_eq_mul] using h

theorem four_term_decomp (Φ : G → G → ℝ) (B1 B2 B3 : G → Prop) :
    let N : ℝ := Fintype.card G
    let T1 : ℝ := (1 / N ^ 2) * ∑ y : G, if ¬ B1 y then ∑ x : G, Φ x y else 0
    let T2 : ℝ := (1 / N ^ 2) * ∑ y : G, if B1 y then ∑ x : G, if ¬ B2 x then Φ x y else 0 else 0
    let T3 : ℝ := (1 / N ^ 2) * ∑ x : G, ∑ y : G, if B2 x ∧ B1 y ∧ ¬ B3 (x + y) then Φ x y else 0
    let T4 : ℝ := (1 / N ^ 2) * ∑ x : G, ∑ y : G, if B2 x ∧ B1 y ∧ B3 (x + y) then Φ x y else 0
    |(1 / N ^ 2) * ∑ x : G, ∑ y : G, Φ x y| ≤ |T1| + |T2| + |T3| + |T4| := by
  intro N T1 T2 T3 T4
  have hsum : (∑ x : G, ∑ y : G, Φ x y) =
      (∑ y : G, if ¬ B1 y then ∑ x : G, Φ x y else 0) +
      (∑ y : G, if B1 y then ∑ x : G, if ¬ B2 x then Φ x y else 0 else 0) +
      (∑ x : G, ∑ y : G, if B2 x ∧ B1 y ∧ ¬ B3 (x + y) then Φ x y else 0) +
      (∑ x : G, ∑ y : G, if B2 x ∧ B1 y ∧ B3 (x + y) then Φ x y else 0) := by
    have h1 : (∑ y : G, if ¬ B1 y then ∑ x : G, Φ x y else 0) =
        ∑ x : G, ∑ y : G, if ¬ B1 y then Φ x y else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      by_cases h : B1 y <;> simp [h]
    have h2 : (∑ y : G, if B1 y then ∑ x : G, if ¬ B2 x then Φ x y else 0 else 0) =
        ∑ x : G, ∑ y : G, if B1 y ∧ ¬ B2 x then Φ x y else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      by_cases hy : B1 y
      · simp only [hy, ite_true, true_and]
      · simp [hy]
    rw [h1, h2]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
    by_cases hB1 : B1 y <;> by_cases hB2 : B2 x <;> by_cases hB3 : B3 (x + y) <;>
      simp [hB1, hB2, hB3]
  have heq : (1 / N ^ 2) * ∑ x : G, ∑ y : G, Φ x y = T1 + T2 + T3 + T4 := by
    dsimp only [T1, T2, T3, T4]
    rw [hsum]; ring
  rw [heq]
  have h1 := abs_add_le (T1 + T2 + T3) T4
  have h2 := abs_add_le (T1 + T2) T3
  have h3 := abs_add_le T1 T2
  linarith

theorem term2_cs_bound (Φ : G → G → ℝ) (B1 B2 : G → Prop) :
    let N : ℝ := Fintype.card G
    let T2 : ℝ := (1 / N ^ 2) * ∑ y : G, if B1 y then ∑ x : G, if ¬ B2 x then Φ x y else 0 else 0
    let d1 : ℝ := ((Finset.univ.filter B1).card : ℝ) / N
    T2 ^ 2 ≤ d1 * ((1 / N ^ 2) * ∑ x : G, ∑ x' : G,
      if ¬ B2 x ∧ ¬ B2 x' then (1 / N) * ∑ y : G, Φ x y * Φ x' y else 0) := by
  intro N T2 d1
  have hNpos : 0 < N := by dsimp only [N]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card G)
  set S : G → ℝ := fun y => ∑ x : G, if ¬ B2 x then Φ x y else 0
  have hT2 : T2 = (1 / N ^ 2) * ∑ y ∈ Finset.univ.filter B1, S y := by
    dsimp only [T2, S]; rw [Finset.sum_filter]
  have hcs := sum_sq_le_card_mul_sum_sq (Finset.univ.filter B1) S
  have hle_all : (∑ y ∈ Finset.univ.filter B1, (S y) ^ 2) ≤ ∑ y : G, (S y) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hsq_exp : (∑ y : G, (S y) ^ 2) =
      ∑ x : G, ∑ x' : G, if ¬ B2 x ∧ ¬ B2 x' then ∑ y : G, Φ x y * Φ x' y else 0 := by
    have h1 : ∀ y : G, (S y) ^ 2 =
        ∑ x : G, ∑ x' : G, if ¬ B2 x ∧ ¬ B2 x' then Φ x y * Φ x' y else 0 := fun y => by
      dsimp only [S]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x' _ => ?_)
      by_cases hx : B2 x <;> by_cases hx' : B2 x' <;> simp [hx, hx']
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x' _ => ?_)
    by_cases h : ¬ B2 x ∧ ¬ B2 x' <;> simp [h]
  have hnorm : ((1 / N ^ 2) * ∑ x : G, ∑ x' : G,
      if ¬ B2 x ∧ ¬ B2 x' then (1 / N) * ∑ y : G, Φ x y * Φ x' y else 0) =
      (1 / N ^ 3) * ∑ y : G, (S y) ^ 2 := by
    rw [hsq_exp]
    have hmul : (∑ x : G, ∑ x' : G, if ¬ B2 x ∧ ¬ B2 x' then (1 / N) * ∑ y : G, Φ x y * Φ x' y else 0) =
        (1 / N) * ∑ x : G, ∑ x' : G, if ¬ B2 x ∧ ¬ B2 x' then ∑ y : G, Φ x y * Φ x' y else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x' _ => ?_)
      split_ifs <;> ring
    rw [hmul]; ring
  rw [hT2, hnorm, mul_pow]
  have hcard_nn : (0 : ℝ) ≤ ((Finset.univ.filter B1).card : ℝ) := by positivity
  calc ((1 / N ^ 2) ^ 2 * (∑ y ∈ Finset.univ.filter B1, S y) ^ 2)
      ≤ (1 / N ^ 2) ^ 2 * (((Finset.univ.filter B1).card : ℝ) * ∑ y ∈ Finset.univ.filter B1, (S y) ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ ≤ (1 / N ^ 2) ^ 2 * (((Finset.univ.filter B1).card : ℝ) * ∑ y : G, (S y) ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle_all hcard_nn) (by positivity)
    _ = d1 * ((1 / N ^ 3) * ∑ y : G, (S y) ^ 2) := by
        dsimp only [d1]; field_simp [hNpos.ne']

theorem term3_gowers_cs_bound (hchar2 : ∀ g : G, g + g = 0)
    (Φ : G → G → ℝ) (B1 B2 B3 : G → Prop) :
    let N : ℝ := Fintype.card G
    let T3 : ℝ := (1 / N ^ 2) * ∑ x : G, ∑ y : G, if B2 x ∧ B1 y ∧ ¬ B3 (x + y) then Φ x y else 0
    let d1 : ℝ := ((Finset.univ.filter B1).card : ℝ) / N
    let d2 : ℝ := ((Finset.univ.filter B2).card : ℝ) / N
    T3 ^ 4 ≤ d2 ^ 2 * d1 ^ 2 * ((1 / N ^ 3) *
      ∑ h : G, ∑ z : G, ∑ z' : G,
        if ¬ B3 z ∧ ¬ B3 (z + h) ∧ ¬ B3 z' ∧ ¬ B3 (z' + h) then
          (1 / N) * ∑ y : G, Φ (z + y) y * Φ (z + y) (y + h) * Φ (z' + y) y * Φ (z' + y) (y + h)
        else 0) := by
  intro N T3 d1 d2
  have hNpos : 0 < N := by dsimp only [N]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card G)
  let c : G → ℝ := fun z => if ¬ B3 z then 1 else 0
  let b : G → ℝ := fun y => if B1 y then 1 else 0
  let A : G → ℝ := fun x => ∑ y : G, b y * c (x + y) * Φ x y
  have hT3 : T3 = (1 / N ^ 2) * ∑ x ∈ Finset.univ.filter B2, A x := by
    dsimp only [T3, A, b, c]
    rw [Finset.sum_filter]
    congr 1
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases hx : B2 x
    · simp only [hx, ite_true, true_and]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      by_cases hy : B1 y <;> by_cases hz : B3 (x + y) <;> simp [hy, hz]
    · simp [hx]
  have hcs1 := sum_sq_le_card_mul_sum_sq (Finset.univ.filter B2) A
  have hA_all : (∑ x ∈ Finset.univ.filter B2, (A x) ^ 2) ≤ ∑ x : G, (A x) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hT3_sq : T3 ^ 2 ≤ d2 * ((1 / N ^ 3) * ∑ x : G, (A x) ^ 2) := by
    rw [hT3, mul_pow]
    have hcard_nn : (0 : ℝ) ≤ ((Finset.univ.filter B2).card : ℝ) := by positivity
    calc (1 / N ^ 2) ^ 2 * (∑ x ∈ Finset.univ.filter B2, A x) ^ 2
        ≤ (1 / N ^ 2) ^ 2 * (((Finset.univ.filter B2).card : ℝ) * ∑ x ∈ Finset.univ.filter B2, (A x) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs1 (by positivity)
      _ ≤ (1 / N ^ 2) ^ 2 * (((Finset.univ.filter B2).card : ℝ) * ∑ x : G, (A x) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA_all hcard_nn) (by positivity)
      _ = d2 * ((1 / N ^ 3) * ∑ x : G, (A x) ^ 2) := by
          dsimp only [d2]; field_simp [hNpos.ne']
  -- Reindex sum_x A(x)^2 by (h, y, z) with y' = y + h, x = z + y
  let M : G × G → ℝ := fun hy =>
    ∑ z : G, c z * c (z + hy.1) * Φ (z + hy.2) hy.2 * Φ (z + hy.2) (hy.2 + hy.1)
  have hA2_eq : (∑ x : G, (A x) ^ 2) =
      ∑ hy ∈ Finset.univ.filter (fun p : G × G => B1 p.2 ∧ B1 (p.2 + p.1)), M hy := by
    have hexp : (∑ x : G, (A x) ^ 2) =
        ∑ x : G, ∑ y : G, ∑ y' : G,
          b y * b y' * (c (x + y) * c (x + y') * Φ x y * Φ x y') := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      dsimp only [A]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y' _ => by ring)
    rw [hexp]
    -- Reindex y' = y + h
    have hre1 : ∀ x y : G,
        (∑ y' : G, b y * b y' * (c (x + y) * c (x + y') * Φ x y * Φ x y')) =
        ∑ h : G, b y * b (y + h) * (c (x + y) * c (x + (y + h)) * Φ x y * Φ x (y + h)) := fun x y => by
      exact (Equiv.sum_comp (Equiv.addLeft y) _).symm
    simp_rw [hre1]
    rw [Finset.sum_comm]
    have hswap : (∑ y : G, ∑ x : G, ∑ h : G,
        b y * b (y + h) * (c (x + y) * c (x + (y + h)) * Φ x y * Φ x (y + h))) =
        ∑ h : G, ∑ y : G, b y * b (y + h) *
          ∑ x : G, c (x + y) * c (x + (y + h)) * Φ x y * Φ x (y + h) := by
      trans (∑ y : G, ∑ h : G, ∑ x : G,
          b y * b (y + h) * (c (x + y) * c (x + (y + h)) * Φ x y * Φ x (y + h)))
      · refine Finset.sum_congr rfl (fun y _ => Finset.sum_comm)
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun h _ => Finset.sum_congr rfl (fun y _ => ?_))
        rw [Finset.mul_sum]
    rw [hswap]
    -- Reindex x = z + y (so x + y = z since y + y = 0, and x + (y + h) = z + h)
    have hre2 : ∀ h y : G,
        (∑ x : G, c (x + y) * c (x + (y + h)) * Φ x y * Φ x (y + h)) = M (h, y) := fun h y => by
      rw [← Equiv.sum_comp (Equiv.addRight y) (fun x => c (x + y) * c (x + (y + h)) * Φ x y * Φ x (y + h))]
      dsimp only [M]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      have hzy : (z + y) + y = z := by rw [add_assoc, hchar2 y, add_zero]
      have hzyh : (z + y) + (y + h) = z + h := by
        calc (z + y) + (y + h) = z + (y + y) + h := by abel
          _ = z + h := by rw [hchar2 y, add_zero]
      simp only [Equiv.coe_addRight, hzy, hzyh]
    simp_rw [hre2]
    rw [show (∑ h : G, ∑ y : G, b y * b (y + h) * M (h, y)) =
        ∑ hy : G × G, b hy.2 * b (hy.2 + hy.1) * M hy from
          (Fintype.sum_prod_type (fun hy : G × G => b hy.2 * b (hy.2 + hy.1) * M hy)).symm,
      Finset.sum_filter]
    refine Finset.sum_congr rfl (fun hy _ => ?_)
    dsimp only [b]
    by_cases h1 : B1 hy.2 <;> by_cases h2 : B1 (hy.2 + hy.1) <;> simp [h1, h2]
  -- Card of filtered pair set equals (card B1)^2
  have hcard_pairs : ((Finset.univ.filter (fun p : G × G => B1 p.2 ∧ B1 (p.2 + p.1))).card : ℝ) =
      ((Finset.univ.filter B1).card : ℝ) ^ 2 := by
    let e : G × G ≃ G × G :=
      { toFun := fun p => (p.2, p.2 + p.1)
        invFun := fun q => (q.1 + q.2, q.1)
        left_inv := fun p => by
          apply Prod.ext
          · dsimp only; calc p.2 + (p.2 + p.1) = (p.2 + p.2) + p.1 := by abel
              _ = p.1 := by rw [hchar2 p.2, zero_add]
          · rfl
        right_inv := fun q => by
          apply Prod.ext
          · rfl
          · dsimp only; calc q.1 + (q.1 + q.2) = (q.1 + q.1) + q.2 := by abel
              _ = q.2 := by rw [hchar2 q.1, zero_add] }
    have hbij : (Finset.univ.filter (fun p : G × G => B1 p.2 ∧ B1 (p.2 + p.1))).card =
        ((Finset.univ.filter B1) ×ˢ (Finset.univ.filter B1)).card := by
      refine Finset.card_bij (fun p _ => e p) ?_ ?_ ?_
      · intro p hp
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hp).2
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
      · intro p₁ _ p₂ _ heq; exact e.injective heq
      · intro q hq
        obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq
        refine ⟨e.symm q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply q⟩
        have h1 := (Finset.mem_filter.mp hq1).2
        have h2 := (Finset.mem_filter.mp hq2).2
        have hleft : (e.symm q).2 = q.1 := rfl
        have hright : (e.symm q).2 + (e.symm q).1 = q.2 := by
          dsimp only [e]; calc q.1 + (q.1 + q.2) = (q.1 + q.1) + q.2 := by abel
            _ = q.2 := by rw [hchar2 q.1, zero_add]
        exact ⟨hleft ▸ h1, hright ▸ h2⟩
    rw [hbij, Finset.card_product, Nat.cast_mul, sq]
  -- Second Cauchy-Schwarz on M over filtered (h, y)
  have hcs2 := sum_sq_le_card_mul_sum_sq (Finset.univ.filter (fun p : G × G => B1 p.2 ∧ B1 (p.2 + p.1))) M
  have hM_all : (∑ hy ∈ Finset.univ.filter (fun p : G × G => B1 p.2 ∧ B1 (p.2 + p.1)), (M hy) ^ 2) ≤
      ∑ hy : G × G, (M hy) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hM2_exp : (∑ hy : G × G, (M hy) ^ 2) =
      ∑ h : G, ∑ z : G, ∑ z' : G,
        if ¬ B3 z ∧ ¬ B3 (z + h) ∧ ¬ B3 z' ∧ ¬ B3 (z' + h) then
          ∑ y : G, Φ (z + y) y * Φ (z + y) (y + h) * Φ (z' + y) y * Φ (z' + y) (y + h)
        else 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    have hinner : ∀ y : G, (M (h, y)) ^ 2 =
        ∑ z : G, ∑ z' : G,
          if ¬ B3 z ∧ ¬ B3 (z + h) ∧ ¬ B3 z' ∧ ¬ B3 (z' + h) then
            Φ (z + y) y * Φ (z + y) (y + h) * Φ (z' + y) y * Φ (z' + y) (y + h)
          else 0 := fun y => by
      dsimp only [M, c]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun z' _ => ?_)
      by_cases h1 : B3 z <;> by_cases h2 : B3 (z + h) <;> by_cases h3 : B3 z' <;> by_cases h4 : B3 (z' + h)
      all_goals simp [h1, h2, h3, h4]
      ring
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun z' _ => ?_)
    by_cases hc : ¬ B3 z ∧ ¬ B3 (z + h) ∧ ¬ B3 z' ∧ ¬ B3 (z' + h) <;> simp [hc]
  have hT3_4 : T3 ^ 4 = (T3 ^ 2) ^ 2 := by ring
  rw [hT3_4]
  have hd2_nn : 0 ≤ d2 := by dsimp only [d2]; positivity
  have hsumA_nn : 0 ≤ (1 / N ^ 3) * ∑ x : G, (A x) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hstep1 : (T3 ^ 2) ^ 2 ≤ (d2 * ((1 / N ^ 3) * ∑ x : G, (A x) ^ 2)) ^ 2 :=
    pow_le_pow_left₀ (sq_nonneg T3) hT3_sq 2
  have hnorm4 : ((1 / N ^ 3) * ∑ h : G, ∑ z : G, ∑ z' : G,
        if ¬ B3 z ∧ ¬ B3 (z + h) ∧ ¬ B3 z' ∧ ¬ B3 (z' + h) then
          (1 / N) * ∑ y : G, Φ (z + y) y * Φ (z + y) (y + h) * Φ (z' + y) y * Φ (z' + y) (y + h)
        else 0) = (1 / N ^ 4) * ∑ hy : G × G, (M hy) ^ 2 := by
    rw [hM2_exp]
    have hmul : (∑ h : G, ∑ z : G, ∑ z' : G,
        if ¬ B3 z ∧ ¬ B3 (z + h) ∧ ¬ B3 z' ∧ ¬ B3 (z' + h) then
          (1 / N) * ∑ y : G, Φ (z + y) y * Φ (z + y) (y + h) * Φ (z' + y) y * Φ (z' + y) (y + h)
        else 0) = (1 / N) * ∑ h : G, ∑ z : G, ∑ z' : G,
        if ¬ B3 z ∧ ¬ B3 (z + h) ∧ ¬ B3 z' ∧ ¬ B3 (z' + h) then
          ∑ y : G, Φ (z + y) y * Φ (z + y) (y + h) * Φ (z' + y) y * Φ (z' + y) (y + h)
        else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun h _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun z' _ => ?_)
      by_cases hc : ¬ B3 z ∧ ¬ B3 (z + h) ∧ ¬ B3 z' ∧ ¬ B3 (z' + h)
      · rw [ite_eq_left hc, ite_eq_left hc]
      · rw [ite_eq_right hc, ite_eq_right hc, mul_zero]
    rw [hmul, ← mul_assoc]
    congr 1; ring
  rw [hnorm4]
  calc (T3 ^ 2) ^ 2
      ≤ d2 ^ 2 * ((1 / N ^ 3) ^ 2 * (∑ x : G, (A x) ^ 2) ^ 2) := by
        simpa [mul_pow] using hstep1
    _ = d2 ^ 2 * ((1 / N ^ 3) ^ 2 *
          (∑ hy ∈ Finset.univ.filter (fun p : G × G => B1 p.2 ∧ B1 (p.2 + p.1)), M hy) ^ 2) := by
        rw [hA2_eq]
    _ ≤ d2 ^ 2 * ((1 / N ^ 3) ^ 2 *
          (((Finset.univ.filter B1).card : ℝ) ^ 2 *
            ∑ hy ∈ Finset.univ.filter (fun p : G × G => B1 p.2 ∧ B1 (p.2 + p.1)), (M hy) ^ 2)) := by
        rw [← hcard_pairs]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs2 (by positivity)) (by positivity)
    _ ≤ d2 ^ 2 * ((1 / N ^ 3) ^ 2 *
          (((Finset.univ.filter B1).card : ℝ) ^ 2 * ∑ hy : G × G, (M hy) ^ 2)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hM_all (by positivity)) (by positivity)) (by positivity)
    _ = d2 ^ 2 * d1 ^ 2 * ((1 / N ^ 4) * ∑ hy : G × G, (M hy) ^ 2) := by
        dsimp only [d1]; field_simp [hNpos.ne']

theorem term4_abs_bound (Φ : G → G → ℝ) (hΦ : ∀ x y, |Φ x y| ≤ 1) (B1 B2 B3 : G → Prop) :
    let N : ℝ := Fintype.card G
    let T4 : ℝ := (1 / N ^ 2) * ∑ x : G, ∑ y : G, if B2 x ∧ B1 y ∧ B3 (x + y) then Φ x y else 0
    |T4| ≤ ((Finset.univ.filter (fun p : G × G => B2 p.1 ∧ B1 p.2 ∧ B3 (p.1 + p.2))).card : ℝ) / N ^ 2 := by
  intro N T4
  have hNpos : 0 < N := by dsimp only [N]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card G)
  dsimp only [T4]
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / N ^ 2)]
  calc (1 / N ^ 2) * |∑ x : G, ∑ y : G, if B2 x ∧ B1 y ∧ B3 (x + y) then Φ x y else 0|
      ≤ (1 / N ^ 2) * ∑ x : G, ∑ y : G, |if B2 x ∧ B1 y ∧ B3 (x + y) then Φ x y else 0| := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum (fun x _ => Finset.abs_sum_le_sum_abs _ _))
    _ ≤ (1 / N ^ 2) * ∑ x : G, ∑ y : G, if B2 x ∧ B1 y ∧ B3 (x + y) then (1 : ℝ) else 0 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ => ?_))) (by positivity)
        split_ifs
        · exact hΦ x y
        · simp
    _ = ((Finset.univ.filter (fun p : G × G => B2 p.1 ∧ B1 p.2 ∧ B3 (p.1 + p.2))).card : ℝ) / N ^ 2 := by
        rw [show (∑ x : G, ∑ y : G, if B2 x ∧ B1 y ∧ B3 (x + y) then (1 : ℝ) else 0) =
            ∑ p : G × G, if B2 p.1 ∧ B1 p.2 ∧ B3 (p.1 + p.2) then (1 : ℝ) else 0 from
              (Fintype.sum_prod_type (fun p : G × G => if B2 p.1 ∧ B1 p.2 ∧ B3 (p.1 + p.2) then (1 : ℝ) else 0)).symm,
          Finset.sum_boole, one_div_mul_eq_div]

end FourTermAndGowersCS

end F2tQ4b1
