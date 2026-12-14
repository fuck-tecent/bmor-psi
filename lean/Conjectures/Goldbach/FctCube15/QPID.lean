import Conjectures.Goldbach.FctCube15.QMaximal
import Conjectures.Goldbach.FctCube15.QNorm

open NumberField NumberField.InfinitePlace Module Ideal
open scoped nonZeroDivisors Real

namespace FctCube15.Quintic

theorem principal_of_prime_norm_member {I : Ideal (𝓞 K)} (hI : I.IsPrime) {x : 𝓞 K}
    (hx : x ∈ I) (hn : (Algebra.norm ℤ x).natAbs.Prime) : Submodule.IsPrincipal I := by
  have hnorm : (Ideal.absNorm (Ideal.span {x})).Prime := by
    rw [Ideal.absNorm_span_singleton]; exact hn
  have hp := Ideal.isPrime_of_irreducible_absNorm hnorm.prime.irreducible
  have hne : Ideal.span {x} ≠ ⊥ := by
    intro h
    rw [h,Ideal.absNorm_bot] at hnorm
    exact hnorm.ne_zero rfl
  exact ⟨⟨x,((hp.isMaximal hne).eq_of_le hI.ne_top (I.span_singleton_le_iff_mem.mpr hx)).symm⟩⟩

private theorem principal_prime_degree {I : Ideal (𝓞 K)} (hI : I.IsPrime) (hI0 : I≠⊥)
    (p : ℕ) (hp : p.Prime) (hn : I.absNorm=p) (hp' : p ≤ 15) :
    Submodule.IsPrincipal I := by
  have he : Nat.card ((𝓞 K) ⧸ I) = p := by
    rw [← hn,Ideal.absNorm_of_ne_bot hI0,Submodule.cardQuot_apply]
  let : Finite ((𝓞 K) ⧸ I) := Nat.finite_of_card_ne_zero (he ▸ hp.ne_zero)
  let := Fintype.ofFinite ((𝓞 K) ⧸ I)
  rw [Nat.card_eq_fintype_card] at he
  let e := (ZMod.ringEquivOfPrime ((𝓞 K) ⧸ I) hp he).symm
  let f := e.toRingHom.comp (Ideal.Quotient.mk I)
  have h := congrArg f A_relation
  simp only [map_pow,map_ofNat] at h
  have hmem (x : 𝓞 K) (hx : f x = 0) : x ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply e.injective
    rw [map_zero]
    exact hx
  have hps : p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p=13 := by
    exact (show ∀ q:Fin 16, q.val.Prime → q.val=2 ∨ q.val=3 ∨ q.val=5 ∨ q.val=7 ∨ q.val=11 ∨ q.val=13 by decide) ⟨p,by omega⟩ hp
  rcases hps with rfl|rfl|rfl|rfl|rfl|rfl
  · apply principal_of_prime_norm_member hI (x:=A) (hmem _ ?_) (by rw [norm_two]; decide)
    exact (show ∀ z : ZMod 2, z^5=2 → z=0 by decide) (f A) h
  · apply principal_of_prime_norm_member hI (x:=A^2-1) (hmem _ ?_) (by rw [norm_three]; decide)
    rw [map_sub,map_pow,map_one]
    exact (show ∀ z : ZMod 3, z^5=2 → z^2-1=0 by decide) (f A) h
  · apply principal_of_prime_norm_member hI (x:=A^2+1) (hmem _ ?_) (by rw [norm_five]; decide)
    rw [map_add,map_pow,map_one]
    exact (show ∀ z : ZMod 5, z^5=2 → z^2+1=0 by decide) (f A) h
  · apply principal_of_prime_norm_member hI (x:=A^3-1) (hmem _ ?_) (by rw [norm_seven]; decide)
    rw [map_sub,map_pow,map_one]
    exact (show ∀ z : ZMod 7, z^5=2 → z^3-1=0 by decide) (f A) h
  · exact ((show ∀ z : ZMod 11, z^5≠2 by decide) (f A) h).elim
  · apply principal_of_prime_norm_member hI (x:=A^4-A^2+1) (hmem _ ?_) (by rw [norm_thirteen]; decide)
    rw [map_add,map_sub,map_pow,map_pow,map_one]
    exact (show ∀ z : ZMod 13, z^5=2 → z^4-z^2+1=0 by decide) (f A) h

private theorem norm_nine {I : Ideal (𝓞 K)} (hI : I.IsPrime) (hI0 : I≠⊥)
    (hn : I.absNorm=9) (h3 : (3:𝓞 K) ∈ I) : Submodule.IsPrincipal I := by
  have he : Nat.card ((𝓞 K) ⧸ I) = 9 := by
    rw [← hn,Ideal.absNorm_of_ne_bot hI0,Submodule.cardQuot_apply]
  let : Finite ((𝓞 K) ⧸ I) := Nat.finite_of_card_ne_zero (by omega)
  let := Fintype.ofFinite ((𝓞 K) ⧸ I)
  rw [Nat.card_eq_fintype_card] at he
  have : I.IsMaximal := hI.isMaximal hI0
  let := Ideal.Quotient.field I
  let f := Ideal.Quotient.mk I
  have hz : (3:((𝓞 K) ⧸ I))=0 := by
    simpa only [map_ofNat] using (show f 3=0 from Ideal.Quotient.eq_zero_iff_mem.mpr h3)
  have h := congrArg f A_relation
  simp only [map_pow,map_ofNat] at h
  have h9 := FiniteField.pow_card (f A)
  rw [he] at h9
  apply principal_of_prime_norm_member hI (x:=A^2-1) _ (by rw [norm_three]; decide)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change f (A^2-1)=0
  rw [map_sub,map_pow,map_one]
  linear_combination ((f A)^5+2)*h - f A*h9 + hz

theorem small_prime_principal {I : Ideal (𝓞 K)} (hI : I.IsPrime) (hI0 : I≠⊥)
    (hn : I.absNorm≤15) : Submodule.IsPrincipal I := by
  have : I.IsMaximal := hI.isMaximal hI0
  obtain ⟨p,n,hnp,hpI,hp,hpn⟩ := Ideal.exists_prime_and_absNorm_eq_pow I
  by_cases h2 : p=2
  · subst p
    apply principal_of_prime_norm_member hI (x:=A) _ (by rw [norm_two]; decide)
    apply hI.mem_of_pow_mem (n:=5)
    rw [A_relation]
    simpa using hpI
  by_cases h1 : n=1
  · rw [h1,pow_one] at hpn
    exact principal_prime_degree hI hI0 p hp hpn (by omega)
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hn2 : n=2 := by
    by_contra h
    have hh := (Nat.pow_le_pow_left hp3 3).trans (Nat.pow_le_pow_right hp.pos (show 3≤n by omega))
    omega
  subst n
  have hp3' : p=3 := by
    by_contra h
    have hh := Nat.pow_le_pow_left (show 4 ≤ p by omega) 2
    omega
  subst p
  exact norm_nine hI hI0 hpn (by simpa using hpI)

theorem real_places : nrRealPlaces K=1 := by
  classical
  have hlo : 0 < nrRealPlaces K := nrRealPlaces_pos_of_odd_finrank (by rw [degree]; decide)
  have hhi : nrRealPlaces K ≤ 1 := by
    apply Fintype.card_le_one_iff_subsingleton.mpr
    constructor
    intro v w
    have he : embedding_of_isReal v.prop = embedding_of_isReal w.prop := by
      apply AdjoinRoot.ringHom_ext (RingHom.ext_rat _ _)
      change embedding_of_isReal v.prop a = embedding_of_isReal w.prop a
      apply (show Odd (5:ℕ) by decide).pow_injective
      dsimp only
      rw [← map_pow,← map_pow,a_relation,map_ofNat,map_ofNat]
    apply Subtype.ext
    apply embedding_injective K
    apply DFunLike.ext
    intro x
    rw [← embedding_of_isReal_apply v.prop,← embedding_of_isReal_apply w.prop,he]
  omega

theorem complex_places : nrComplexPlaces K=2 := by
  have hc := (card_add_two_mul_card_eq_rank K).trans degree
  rw [real_places] at hc
  omega

theorem minkowski_bound :
    (4/π)^2 * ((Nat.factorial 5:ℝ) / (5:ℝ)^5 * Real.sqrt |((50000:ℤ):ℝ)|) < 16 := by
  have hs : Real.sqrt 50000 < 224 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  norm_num [Nat.factorial]
  rw [div_pow, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith only [hs, Real.pi_gt_three]

theorem quintic_pid : IsPrincipalIdealRing (𝓞 K) := by
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime
  intro I hI hN
  apply small_prime_principal hI (nonZeroDivisors.ne_zero I.prop)
  rw [degree,complex_places,discr_K] at hN
  have h : (Ideal.absNorm (I:Ideal (𝓞 K)) : ℝ) < 16 := hN.trans_lt minkowski_bound
  have h' : Ideal.absNorm (I:Ideal (𝓞 K)) < 16 := by exact_mod_cast h
  omega

end FctCube15.Quintic
