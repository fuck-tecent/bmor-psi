import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.Objects

/-!
Helpers for the family ARITHMETIC, part 3: the largest divisor coprime to `k`, and character
orthogonality grouped by primitive conductor (`detectSum_eq`).
-/

namespace GouB2

/-! ### The largest divisor of `N` coprime to `k` -/

theorem coprimePart_pos (N k : ℕ) : 0 < coprimePart N k := by
  unfold coprimePart
  exact Finset.prod_pos fun p hp =>
    pow_pos (Nat.pos_of_mem_primeFactors (Finset.mem_filter.mp hp).1) _

theorem coprimePart_mul_compl (N k : ℕ) (hN : N ≠ 0) :
    coprimePart N k *
      ∏ p ∈ N.primeFactors.filter (fun p => p ∣ k), p ^ (N.factorization p) = N := by
  have h := Nat.prod_factorization_pow_eq_self hN
  rw [Nat.prod_factorization_eq_prod_primeFactors] at h
  unfold coprimePart
  rw [mul_comm, Finset.prod_filter_mul_prod_filter_not]
  exact h

theorem coprimePart_dvd (N k : ℕ) (hN : N ≠ 0) : coprimePart N k ∣ N :=
  Dvd.intro _ (coprimePart_mul_compl N k hN)

theorem coprimePart_coprime (N k : ℕ) : Nat.Coprime (coprimePart N k) k := by
  unfold coprimePart
  refine Nat.Coprime.prod_left fun p hp => ?_
  have hp' := Finset.mem_filter.mp hp
  exact Nat.Coprime.pow_left _
    ((Nat.Prime.coprime_iff_not_dvd (Nat.prime_of_mem_primeFactors hp'.1)).mpr hp'.2)

theorem dvd_coprimePart {N k q : ℕ} (hN : N ≠ 0) (hq : q ∣ N) (hqk : Nat.Coprime q k) :
    q ∣ coprimePart N k := by
  have hq' : q ∣ coprimePart N k *
      ∏ p ∈ N.primeFactors.filter (fun p => p ∣ k), p ^ (N.factorization p) := by
    rw [coprimePart_mul_compl N k hN]
    exact hq
  refine Nat.Coprime.dvd_of_dvd_mul_right ?_ hq'
  refine Nat.Coprime.prod_right fun p hp => ?_
  have hp' := Finset.mem_filter.mp hp
  exact Nat.Coprime.pow_right _ (Nat.Coprime.coprime_dvd_right hp'.2 hqk)

/-! ### Characters -/

theorem charSum_eq_zero_of_not_coprime {q m n : ℕ} (h : ¬ Nat.Coprime q (m * n)) :
    charSum q m n = 0 := by
  unfold charSum
  split_ifs with hq
  · rfl
  · have h' : ¬ Nat.Coprime q m ∨ ¬ Nat.Coprime q n := by
      by_contra hcon
      rw [not_or, not_not, not_not] at hcon
      exact h (Nat.Coprime.mul_right hcon.1 hcon.2)
    refine Finset.sum_eq_zero fun χ _ => ?_
    rcases h' with h1 | h1
    · have h0 : χ (m : ZMod q) = 0 := by
        apply MulChar.map_nonunit
        rw [ZMod.isUnit_iff_coprime]
        exact fun hc => h1 hc.symm
      rw [h0]
      ring
    · have h0 : (star χ) (n : ZMod q) = 0 := by
        apply MulChar.map_nonunit
        rw [ZMod.isUnit_iff_coprime]
        exact fun hc => h1 hc.symm
      rw [h0]
      ring

theorem changeLevel_apply_of_isUnit {d M : ℕ} (hd : d ∣ M) (χ : DirichletCharacter ℂ d)
    {x : ZMod M} (hx : IsUnit x) :
    DirichletCharacter.changeLevel hd χ x = χ (ZMod.castHom hd (ZMod d) x) := by
  obtain ⟨u, rfl⟩ := hx
  rw [DirichletCharacter.changeLevel_eq_cast_of_dvd χ hd u, ZMod.castHom_apply]

/-- Summing over the primitive characters of all conductors `d ∣ M` is the same as summing over
all characters modulo `M`, as long as the arguments are coprime to `M`. -/
theorem sum_charSum_divisors (M m n : ℕ) [NeZero M] (hm : Nat.Coprime m M)
    (hn : Nat.Coprime n M) :
    ∑ q ∈ M.divisors, charSum q m n =
      ∑ ψ : DirichletCharacter ℂ M,
        ψ (-1 : ZMod M) * ψ (m : ZMod M) * (star ψ) (n : ZMod M) := by
  classical
  have hmaps : ∀ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ M)),
      ψ.conductor ∈ M.divisors :=
    fun ψ _ => Nat.mem_divisors.mpr ⟨ψ.conductor_dvd_level, NeZero.ne M⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_dvd : d ∣ M := Nat.dvd_of_mem_divisors hd
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have : NeZero d := ⟨hd_pos.ne'⟩
  have hcs : charSum d m n =
      ∑ χ ∈ prim d, χ (-1 : ZMod d) * χ (m : ZMod d) * (star χ) (n : ZMod d) := by
    unfold charSum
    rw [dif_neg hd_pos.ne']
  rw [hcs]
  refine Finset.sum_bij
    (fun (χ : DirichletCharacter ℂ d) _ => DirichletCharacter.changeLevel hd_dvd χ) ?_ ?_ ?_ ?_
  · intro χ hχ
    have hprim : χ.IsPrimitive := by
      unfold prim at hχ
      exact (Finset.mem_filter.mp hχ).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [DirichletCharacter.conductor_changeLevel]
    exact hprim
  · intro χ₁ _ χ₂ _ heq
    exact DirichletCharacter.changeLevel_injective hd_dvd heq
  · intro ψ hψ
    have hcd : ψ.conductor = d := (Finset.mem_filter.mp hψ).2
    have hcd_dvd : ψ.conductor ∣ d := by rw [hcd]
    have : NeZero ψ.conductor := ⟨ψ.conductor_ne_zero⟩
    refine ⟨DirichletCharacter.changeLevel hcd_dvd ψ.primitiveCharacter, ?_, ?_⟩
    · unfold prim
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_changeLevel]
      exact ((DirichletCharacter.isPrimitive_def _).mp ψ.primitiveCharacter_isPrimitive).trans hcd
    · rw [← DirichletCharacter.changeLevel_trans,
        DirichletCharacter.changeLevel_primitiveCharacter]
  · intro χ _
    have e1 : (ZMod.castHom hd_dvd (ZMod d)) (-1) = -1 := by
      rw [map_neg, map_one]
    have e2 : ∀ k : ℕ, (ZMod.castHom hd_dvd (ZMod d)) (k : ZMod M) = (k : ZMod d) :=
      fun k => map_natCast _ k
    rw [MulChar.star_apply, MulChar.star_apply,
      changeLevel_apply_of_isUnit hd_dvd χ isUnit_one.neg,
      changeLevel_apply_of_isUnit hd_dvd χ ((ZMod.isUnit_iff_coprime m M).mpr hm),
      changeLevel_apply_of_isUnit hd_dvd χ ((ZMod.isUnit_iff_coprime n M).mpr hn),
      e1, e2, e2]

/-- Orthogonality of all characters modulo `M`. -/
theorem sum_char_detect (M m n : ℕ) [NeZero M] (hn : Nat.Coprime n M) :
    ∑ ψ : DirichletCharacter ℂ M,
        ψ (-1 : ZMod M) * ψ (m : ZMod M) * (star ψ) (n : ZMod M) =
      if M ∣ m + n then ((Nat.totient M : ℕ) : ℂ) else 0 := by
  have hu : IsUnit (n : ZMod M) := (ZMod.isUnit_iff_coprime n M).mpr hn
  have h := DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu (-(m : ZMod M))
  have hterm : ∀ ψ : DirichletCharacter ℂ M,
      ψ (-1 : ZMod M) * ψ (m : ZMod M) * (star ψ) (n : ZMod M) =
        ψ ((n : ZMod M)⁻¹) * ψ (-(m : ZMod M)) := by
    intro ψ
    have h1 : ψ (-(m : ZMod M)) = ψ (-1 : ZMod M) * ψ (m : ZMod M) := by
      rw [← map_mul, neg_one_mul]
    have hnorm : ‖ψ (n : ZMod M)‖ = 1 := by
      obtain ⟨u, hu'⟩ := hu
      rw [← hu']
      exact ψ.unit_norm_eq_one u
    have hinv : ψ ((n : ZMod M)⁻¹) * ψ (n : ZMod M) = 1 := by
      rw [← map_mul, ZMod.inv_mul_of_unit _ hu, map_one]
    have hinv' : ψ ((n : ZMod M)⁻¹) = (ψ (n : ZMod M))⁻¹ := eq_inv_of_mul_eq_one_left hinv
    have h2 : (star ψ) (n : ZMod M) = ψ ((n : ZMod M)⁻¹) := by
      rw [MulChar.star_apply, hinv', Complex.inv_eq_conj hnorm]
      rfl
    rw [h1, h2]
    ring
  have hiff : ((n : ZMod M) = -(m : ZMod M)) ↔ M ∣ m + n := by
    rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, ZMod.natCast_eq_zero_iff, add_comm]
  rw [Finset.sum_congr rfl (fun ψ _ => hterm ψ), h]
  exact if_congr hiff rfl rfl

theorem detectSum_eq_aux (N m n : ℕ) (hN : 0 < N) :
    detectSum N m n =
      if coprimePart N (m * n) ∣ m + n then
        ((Nat.totient (coprimePart N (m * n)) : ℕ) : ℂ) else 0 := by
  have hMpos : 0 < coprimePart N (m * n) := coprimePart_pos N (m * n)
  have : NeZero (coprimePart N (m * n)) := ⟨hMpos.ne'⟩
  have hMdvd : coprimePart N (m * n) ∣ N := coprimePart_dvd N (m * n) hN.ne'
  have hMc : Nat.Coprime (coprimePart N (m * n)) (m * n) := coprimePart_coprime N (m * n)
  have hm : Nat.Coprime m (coprimePart N (m * n)) :=
    (Nat.Coprime.coprime_dvd_right (dvd_mul_right m n) hMc).symm
  have hn : Nat.Coprime n (coprimePart N (m * n)) :=
    (Nat.Coprime.coprime_dvd_right (dvd_mul_left n m) hMc).symm
  have hsub : (coprimePart N (m * n)).divisors ⊆ N.divisors :=
    Nat.divisors_subset_of_dvd hN.ne' hMdvd
  have hsum : ∑ q ∈ (coprimePart N (m * n)).divisors, charSum q m n =
      ∑ q ∈ N.divisors, charSum q m n := by
    refine Finset.sum_subset hsub fun q hqN hqM => ?_
    apply charSum_eq_zero_of_not_coprime
    intro hc
    apply hqM
    exact Nat.mem_divisors.mpr
      ⟨dvd_coprimePart hN.ne' (Nat.dvd_of_mem_divisors hqN) hc, hMpos.ne'⟩
  unfold detectSum
  rw [← hsum, sum_charSum_divisors (coprimePart N (m * n)) m n hm hn,
    sum_char_detect (coprimePart N (m * n)) m n hn]

end GouB2
