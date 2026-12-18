import Mathlib
import Conjectures.Cuts.Refute5be6ac18a249c484d791ea11

/-!
# Refutation of L-ben-green-rado-units (Fox-Kleitman modular Rado boundedness)

Shows that a uniform k-only bound on modular Rado colourings of (ZMod p)ˣ
implies Rado's boundedness conjecture over ℕ via a product colouring over
all nonempty subsets of Fin k lifted along the p-adic leading unit for a
prime p exceeding ∑ |a i|. Combined with the verified refutation of Rado's
boundedness conjecture (`Conjectures.Cuts.Refute5be6ac18a249c484d791ea11`),
this refutes `L-ben-green-rado-units`.
-/

namespace RadoUnitsRefute

private noncomputable def unitPart (p : ℕ) [Fact p.Prime] (n : ℕ) : (ZMod p)ˣ :=
  if hn : 0 < n then
    have hndvd : ¬ p ∣ n / p ^ (n.factorization p) :=
      Nat.not_dvd_ordCompl Fact.out hn.ne'
    have hne : ((n / p ^ (n.factorization p) : ℕ) : ZMod p) ≠ 0 := by
      intro h0
      exact hndvd ((ZMod.natCast_eq_zero_iff _ _).mp h0)
    (isUnit_iff_ne_zero.mpr hne).unit
  else
    1

private lemma unitPart_val_of_pos (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) :
    ((unitPart p n : (ZMod p)ˣ) : ZMod p) = ((n / p ^ (n.factorization p) : ℕ) : ZMod p) := by
  simp [unitPart, hn]

private lemma reduction
    (f : ℕ → ℕ)
    (hf : ∀ k p : ℕ, 0 < k → p.Prime → ∀ a : Fin k → ℤ,
      (∀ I : Finset (Fin k), (p : ℤ) ∣ ∑ i ∈ I, a i → I = ∅) →
      ∃ χ : (ZMod p)ˣ → Fin (f k), ∀ x : Fin k → (ZMod p)ˣ,
        (∀ i j, χ (x i) = χ (x j)) → ∑ i, (a i : ZMod p) * (x i : ZMod p) ≠ 0) :
    ∃ B : ℕ → ℕ, ∀ k : ℕ, ∀ a : Fin k → ℤ,
      (∀ I : Finset (Fin k), I.Nonempty → ∑ i ∈ I, a i ≠ 0) →
      sInf {r : ℕ | ∃ g : ℕ → Fin r, ∀ x : Fin k → ℕ,
        (∀ i, 0 < x i) → (∀ i j, g (x i) = g (x j)) → ∑ i, a i * (x i : ℤ) ≠ 0} ≤ B k := by
  classical
  let B : ℕ → ℕ := fun k =>
    ∏ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter Finset.Nonempty, f S.card
  refine ⟨B, fun k a ha => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hempty :
        {r : ℕ | ∃ g : ℕ → Fin r, ∀ x : Fin 0 → ℕ,
          (∀ i, 0 < x i) → (∀ i j, g (x i) = g (x j)) → ∑ i, a i * (x i : ℤ) ≠ 0} = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      intro g hg
      exact hg Fin.elim0 (fun i => i.elim0) (fun i => i.elim0) (by simp)
    rw [hempty, Nat.sInf_empty]
    exact Nat.zero_le _
  · let M : ℕ := ∑ i : Fin k, (a i).natAbs
    obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (M + 1)
    have : Fact p.Prime := ⟨hp⟩
    let Sub := {S : Finset (Fin k) // S.Nonempty}
    let equivS (S : Sub) : Fin S.1.card ≃ S.1 :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe S.1)).symm
    have hχ_exists : ∀ S : Sub,
        ∃ χ : (ZMod p)ˣ → Fin (f S.1.card), ∀ x : Fin S.1.card → (ZMod p)ˣ,
          (∀ i j, χ (x i) = χ (x j)) →
          ∑ j : Fin S.1.card, (a (equivS S j).1 : ZMod p) * (x j : ZMod p) ≠ 0 := by
      intro S
      apply hf S.1.card p S.2.card_pos hp (fun j => a (equivS S j).1)
      intro I hdvd
      by_contra hIne
      have hIne' : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr hIne
      let J : Finset (Fin k) := I.image (fun j => (equivS S j).1)
      have hinj : Function.Injective (fun j : Fin S.1.card => (equivS S j).1) :=
        Subtype.val_injective.comp (equivS S).injective
      have hsum_eq : ∑ i ∈ J, a i = ∑ j ∈ I, a (equivS S j).1 :=
        Finset.sum_image (fun x _ y _ h => hinj h)
      have hJne : J.Nonempty := hIne'.image _
      have hne0 : ∑ i ∈ J, a i ≠ 0 := ha J hJne
      have hdvd' : (p : ℤ) ∣ ∑ i ∈ J, a i := hsum_eq.symm ▸ hdvd
      have hdvd_nat : p ∣ (∑ i ∈ J, a i).natAbs := Int.natCast_dvd.mp hdvd'
      have hpos_nat : 0 < (∑ i ∈ J, a i).natAbs := Int.natAbs_pos.mpr hne0
      have hle_abs : p ≤ (∑ i ∈ J, a i).natAbs := Nat.le_of_dvd hpos_nat hdvd_nat
      have habs_sum : (∑ i ∈ J, a i).natAbs ≤ ∑ i ∈ J, (a i).natAbs := by
        induction J using Finset.induction_on with
        | empty => simp
        | insert x s hxs ih =>
          rw [Finset.sum_insert hxs, Finset.sum_insert hxs]
          exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)
      have habs_le : (∑ i ∈ J, a i).natAbs ≤ M := by
        calc (∑ i ∈ J, a i).natAbs
            ≤ ∑ i ∈ J, (a i).natAbs := habs_sum
          _ ≤ ∑ i : Fin k, (a i).natAbs :=
              Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
          _ = M := rfl
      omega
    choose χ hχ using hχ_exists
    let Col := (S : Sub) → Fin (f S.1.card)
    have hcard : Fintype.card Col = B k := by
      rw [Fintype.card_pi]
      change (∏ S : Sub, Fintype.card (Fin (f S.1.card))) = B k
      simp only [Fintype.card_fin]
      exact (Finset.prod_subtype ((Finset.univ : Finset (Finset (Fin k))).filter Finset.Nonempty)
        (fun S => by simp) (fun S => f S.card)).symm
    let eCol : Col ≃ Fin (B k) := Fintype.equivFinOfCardEq hcard
    let g : ℕ → Fin (B k) := fun n => eCol (fun S => χ S (unitPart p n))
    apply Nat.sInf_le
    refine ⟨g, fun x hx hmono hsum => ?_⟩
    have huniv : (Finset.univ : Finset (Fin k)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)
    let v : ℕ := Finset.univ.inf' huniv (fun i => (x i).factorization p)
    obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_inf' huniv (fun i => (x i).factorization p)
    let S0 : Finset (Fin k) := Finset.univ.filter (fun i => (x i).factorization p = v)
    have hS0 : S0.Nonempty := ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0.symm⟩⟩
    let S : Sub := ⟨S0, hS0⟩
    let y : Fin k → ℕ := fun i => x i / p ^ v
    have hxy : ∀ i : Fin k, p ^ v * y i = x i := by
      intro i
      have hv_le : v ≤ (x i).factorization p := Finset.inf'_le _ (Finset.mem_univ i)
      have hdvd : p ^ v ∣ x i :=
        (Nat.pow_dvd_pow p hv_le).trans (Nat.ordProj_dvd (x i) p)
      exact Nat.mul_div_cancel' hdvd
    have hsum_y_int : ∑ i : Fin k, a i * (y i : ℤ) = 0 := by
      have hmul : (p ^ v : ℤ) * ∑ i : Fin k, a i * (y i : ℤ) = 0 := by
        rw [Finset.mul_sum]
        calc ∑ i : Fin k, (p ^ v : ℤ) * (a i * (y i : ℤ))
            = ∑ i : Fin k, a i * ((p ^ v * y i : ℕ) : ℤ) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              push_cast
              ring
          _ = ∑ i : Fin k, a i * (x i : ℤ) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [hxy i]
          _ = 0 := hsum
      have hpv_ne : (p ^ v : ℤ) ≠ 0 := pow_ne_zero v (Nat.cast_ne_zero.mpr hp.ne_zero)
      exact (mul_eq_zero.mp hmul).resolve_left hpv_ne
    have hsum_y_mod : ∑ i : Fin k, (a i : ZMod p) * (y i : ZMod p) = 0 := by
      have h := congrArg (Int.cast : ℤ → ZMod p) hsum_y_int
      simpa using h
    have hy_zero : ∀ i : Fin k, i ∉ S0 → (y i : ZMod p) = 0 := by
      intro i hi
      have hv_le : v ≤ (x i).factorization p := Finset.inf'_le _ (Finset.mem_univ i)
      have hne : (x i).factorization p ≠ v := by
        intro heq
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
      have hv_lt : v + 1 ≤ (x i).factorization p := by omega
      have hdvd1 : p ^ (v + 1) ∣ x i :=
        (Nat.pow_dvd_pow p hv_lt).trans (Nat.ordProj_dvd (x i) p)
      rw [← hxy i, pow_succ] at hdvd1
      have hpv_pos : 0 < p ^ v := pow_pos hp.pos v
      have hp_dvd_y : p ∣ y i := (Nat.mul_dvd_mul_iff_left hpv_pos).mp hdvd1
      exact (ZMod.natCast_eq_zero_iff _ _).mpr hp_dvd_y
    have hy_unit : ∀ i ∈ S0, (y i : ZMod p) = ((unitPart p (x i) : (ZMod p)ˣ) : ZMod p) := by
      intro i hi
      have heq : (x i).factorization p = v := (Finset.mem_filter.mp hi).2
      rw [unitPart_val_of_pos p (hx i), heq]
    have hsum_S0 : ∑ i ∈ S0, (a i : ZMod p) * ((unitPart p (x i) : (ZMod p)ˣ) : ZMod p) = 0 := by
      calc ∑ i ∈ S0, (a i : ZMod p) * ((unitPart p (x i) : (ZMod p)ˣ) : ZMod p)
          = ∑ i ∈ S0, (a i : ZMod p) * (y i : ZMod p) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [hy_unit i hi]
        _ = ∑ i : Fin k, (a i : ZMod p) * (y i : ZMod p) := by
            apply Finset.sum_subset (Finset.subset_univ S0)
            intro i _ hi
            rw [hy_zero i hi, mul_zero]
        _ = 0 := hsum_y_mod
    have hsum_fin :
        ∑ j : Fin S.1.card, (a (equivS S j).1 : ZMod p) * ((unitPart p (x (equivS S j).1) : (ZMod p)ˣ) : ZMod p) = 0 := by
      have h1 : ∑ j : Fin S.1.card,
          (a (equivS S j).1 : ZMod p) * ((unitPart p (x (equivS S j).1) : (ZMod p)ˣ) : ZMod p) =
          ∑ i : S.1, (a i.1 : ZMod p) * ((unitPart p (x i.1) : (ZMod p)ˣ) : ZMod p) :=
        Fintype.sum_equiv (equivS S) _ _ (fun _ => rfl)
      rw [h1, Finset.sum_coe_sort S0 (fun i => (a i : ZMod p) * ((unitPart p (x i) : (ZMod p)ˣ) : ZMod p))]
      exact hsum_S0
    have hmono_S : ∀ j₁ j₂ : Fin S.1.card,
        χ S (unitPart p (x (equivS S j₁).1)) = χ S (unitPart p (x (equivS S j₂).1)) := by
      intro j₁ j₂
      have hg_eq : g (x (equivS S j₁).1) = g (x (equivS S j₂).1) :=
        hmono (equivS S j₁).1 (equivS S j₂).1
      have hfun_eq : (fun T : Sub => χ T (unitPart p (x (equivS S j₁).1))) =
          (fun T : Sub => χ T (unitPart p (x (equivS S j₂).1))) :=
        eCol.injective hg_eq
      exact congrFun hfun_eq S
    exact hχ S (fun j => unitPart p (x (equivS S j).1)) hmono_S hsum_fin

end RadoUnitsRefute

theorem Conjectures.Cuts.Refute9e10a2e7fe612ff76c784f28 : ¬ (by
  classical
  exact
    ∃ f : ℕ → ℕ, ∀ k p : ℕ, 0 < k → p.Prime → ∀ a : Fin k → ℤ, (∀ I : Finset (Fin k), (p : ℤ) ∣ ∑ i ∈ I, a i → I = ∅) → ∃ χ : (ZMod p)ˣ → Fin (f k), ∀ x : Fin k → (ZMod p)ˣ, (∀ i j, χ (x i) = χ (x j)) → ∑ i, (a i : ZMod p) * (x i : ZMod p) ≠ 0) := by
  classical
  rintro ⟨f, hf⟩
  exact Conjectures.Cuts.Refute5be6ac18a249c484d791ea11 (RadoUnitsRefute.reduction f hf)
