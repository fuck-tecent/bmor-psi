import Conjectures.Goldbach.Anon16Fermat5p19.Cluster029
import Mathlib.RingTheory.Adjoin.PowerBasis
import Conjectures.Goldbach.Anon16Fermat5p19.Cluster030
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Conjectures.Goldbach.Anon16Fermat5p19.Cluster021
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.Tactic

section
namespace Fermat519.RealNine
open NumberField Polynomial Module
variable {K : Type*} [Field K] [NumberField K] {t : 𝓞 K}

theorem move_root (hd : finrank ℚ K = 9) (ht : g t = 0)
    {s : 𝓞 K} (hs : g s = 0) : ∃ σ : K ≃ₐ[ℚ] K, σ (t:K) = (s:K) := by
  let b := PowerBasis.ofAdjoinEqTop (IsIntegral.of_finite ℚ (t:K)) (adjoin_t hd ht)
  have hb : b.gen = (t:K) := PowerBasis.ofAdjoinEqTop_gen _ _
  have hm : (aeval (s:K)) (minpoly ℚ b.gen) = 0 := by
    rw [hb,minpoly_g ht]
    simp only [g,map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,aeval_X]
    have h := congrArg (algebraMap (𝓞 K) K) hs
    simp only [g,map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,map_zero] at h
    exact h
  let u := b.lift (s:K) hm
  let e := Algebra.IsAlgebraic.algEquivEquivAlgHom ℚ K
  refine ⟨e.symm u, ?_⟩
  change e (e.symm u) (t:K) = (s:K)
  rw [e.apply_symm_apply,←hb]
  exact b.lift_gen _ _

private theorem norm_inv (hd : finrank ℚ K = 9) (ht : g t = 0)
    {s : 𝓞 K} (hs : g s = 0) {a b : 𝓞 K}
    (h : ∀ σ : K ≃ₐ[ℚ] K, σ (t:K) = (s:K) → σ (a:K) = (b:K)) :
    Algebra.norm ℤ b = Algebra.norm ℤ a := by
  obtain ⟨σ,hσ⟩ := move_root hd ht hs
  apply Int.cast_injective (α:=ℚ)
  rw [Algebra.coe_norm_int,Algebra.coe_norm_int,←h σ hσ,Algebra.norm_eq_of_algEquiv]

private theorem norm_prod {f : 𝓞 K → 𝓞 K} (n : ℕ)
    (h : ∀ (s : 𝓞 K), g s = 0 → Algebra.norm ℤ (f (s^2-2)) = Algebra.norm ℤ (f s))
    (ht : g t = 0) :
    Algebra.norm ℤ (orb f n t) = (Algebra.norm ℤ (f t))^n := by
  induction n generalizing t with
  | zero => rw [orb,map_one,pow_zero]
  | succ n ih => rw [orb,map_mul,ih (g_double ht),h t ht,pow_succ']

private theorem norm_orbit (hd : finrank ℚ K = 9) (ht : g t = 0)
    {f : 𝓞 K → 𝓞 K} (n : ℕ) (hor : orb f 9 t = (n : 𝓞 K))
    (h : ∀ (s : 𝓞 K) (σ : K ≃ₐ[ℚ] K),
      σ (s:K) = ((s^2-2 : 𝓞 K):K) → σ ((f s):K) = ((f (s^2-2)):K)) :
    Algebra.norm ℤ (f t) = (n:ℤ) := by
  have hm : ∀ (s : 𝓞 K), g s = 0 → Algebra.norm ℤ (f (s^2-2)) = Algebra.norm ℤ (f s) :=
    fun s hs => norm_inv hd hs (g_double hs) (h s)
  apply (Odd.strictMono_pow (R:=ℤ) (by decide : Odd (9:ℕ))).injective
  change (Algebra.norm ℤ (f t)) ^ 9 = (n:ℤ)^9
  rw [← norm_prod 9 hm ht,hor,Algebra.norm_natCast,RingOfIntegers.rank,hd]

theorem norm19 (hd : finrank ℚ K = 9) (ht : g t = 0) :
    Algebra.norm ℤ (2 - t) = 19 := by
  have ho : orb (fun t => 2 - t) 9 t = (↑(19:ℕ) : 𝓞 K) := by
    simpa only [Nat.cast_ofNat] using orb_19_9 ht
  have hn := norm_orbit hd ht 19 ho (by
    intro s σ hs
    simp only [RingOfIntegers.coe_eq_algebraMap] at hs ⊢
    simp only [map_sub,map_mul,map_pow,map_one,map_ofNat] at hs ⊢
    rw [hs])
  simpa only [Nat.cast_ofNat] using hn

theorem norm37 (hd : finrank ℚ K = 9) (ht : g t = 0) :
    Algebra.norm ℤ (2*t - 1) = 37 := by
  have ho : orb (fun t => 2*t - 1) 9 t = (↑(37:ℕ) : 𝓞 K) := by
    simpa only [Nat.cast_ofNat] using orb_37_9 ht
  have hn := norm_orbit hd ht 37 ho (by
    intro s σ hs
    simp only [RingOfIntegers.coe_eq_algebraMap] at hs ⊢
    simp only [map_sub,map_mul,map_pow,map_one,map_ofNat] at hs ⊢
    rw [hs])
  simpa only [Nat.cast_ofNat] using hn

theorem norm113 (hd : finrank ℚ K = 9) (ht : g t = 0) :
    Algebra.norm ℤ (t^2 - t - 3) = 113 := by
  have ho : orb (fun t => t^2 - t - 3) 9 t = (↑(113:ℕ) : 𝓞 K) := by
    simpa only [Nat.cast_ofNat] using orb_113_9 ht
  have hn := norm_orbit hd ht 113 ho (by
    intro s σ hs
    simp only [RingOfIntegers.coe_eq_algebraMap] at hs ⊢
    simp only [map_sub,map_mul,map_pow,map_one,map_ofNat] at hs ⊢
    rw [hs])
  simpa only [Nat.cast_ofNat] using hn
end Fermat519.RealNine
end

section
namespace Fermat519.RealNine
open NumberField Polynomial Module
open scoped NumberField nonZeroDivisors
private theorem exclude {q p r : ℕ} (h : IsPrimePow q)
    (hp : p.Prime ∧ p ∣ q) (hr : r.Prime ∧ r ∣ q) (hne : p ≠ r) : False :=
   hne ((isPrimePow_iff_unique_prime_dvd.mp h).unique hp hr)

private theorem list_small {q : ℕ} (hp : IsPrimePow q) (h2 : 2 ≤ q) (hb : q ≤ 122)
    (hr : 19 ∣ q-1 ∨ 19 ∣ q+1) : q = 37 ∨ q = 113 := by
  have hc : q = 18 ∨ q = 20 ∨ q = 37 ∨ q = 39 ∨ q = 56 ∨ q = 58 ∨ q = 75 ∨ q = 77 ∨ q = 94 ∨ q = 96 ∨ q = 113 ∨ q = 115 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact False.elim (exclude (p:=2) (r:=3) hp (by decide) (by decide) (by decide))
  · exact False.elim (exclude (p:=2) (r:=5) hp (by decide) (by decide) (by decide))
  · decide
  · exact False.elim (exclude (p:=3) (r:=13) hp (by decide) (by decide) (by decide))
  · exact False.elim (exclude (p:=2) (r:=7) hp (by decide) (by decide) (by decide))
  · exact False.elim (exclude (p:=2) (r:=29) hp (by decide) (by decide) (by decide))
  · exact False.elim (exclude (p:=3) (r:=5) hp (by decide) (by decide) (by decide))
  · exact False.elim (exclude (p:=7) (r:=11) hp (by decide) (by decide) (by decide))
  · exact False.elim (exclude (p:=2) (r:=47) hp (by decide) (by decide) (by decide))
  · exact False.elim (exclude (p:=2) (r:=3) hp (by decide) (by decide) (by decide))
  · decide
  · exact False.elim (exclude (p:=5) (r:=23) hp (by decide) (by decide) (by decide))

theorem tiny {L : Type*} [Field L] [Fintype L] (x : L) (hx : g x = 0)
    (hb : Fintype.card L ≤ 122) : (19:L) = 0 ∨ (37:L) = 0 ∨ (113:L) = 0 := by
  rcases card_cong x hx with h|h
  · exact .inl h
  have hc := Nat.cast_card_eq_zero L
  rcases list_small (FiniteField.isPrimePow_card L) Fintype.one_lt_card hb h with he|he
  · right; left; rw [he] at hc; simpa using hc
  · right; right; rw [he] at hc; simpa using hc

variable {K : Type*} [Field K] [NumberField K] {t : 𝓞 K}

private theorem principal_orbit {P : Ideal (𝓞 K)} (hP : P.IsPrime)
    {u : 𝓞 K → 𝓞 K} (hu : ∀ s : 𝓞 K, g s = 0 → Prime (u s))
    (n : ℕ) (ht : g t = 0) (hy : orb u n t ∈ P) : Submodule.IsPrincipal P := by
  induction n generalizing t with
  | zero =>
    rw [orb] at hy
    exact False.elim (hP.one_notMem hy)
  | succ n ih =>
    rw [orb] at hy
    rcases hP.mem_or_mem hy with h|h
    · have hp := hu t ht
      have hs := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
      have hm := hs.isMaximal (fun e => hp.ne_zero (Ideal.span_singleton_eq_bot.mp e))
      rw [←hm.eq_of_le hP.ne_top ((Ideal.span_singleton_le_iff_mem _).mpr h)]
      exact ⟨u t,rfl⟩
    · exact ih (g_double ht) h

theorem small_principal (hd : finrank ℚ K = 9) (ht : g t = 0)
    {I : (Ideal (𝓞 K))⁰} (h : (I:Ideal (𝓞 K)).IsPrime)
    (hb : Ideal.absNorm (I:Ideal (𝓞 K)) ≤ 122) : Submodule.IsPrincipal (I:Ideal (𝓞 K)) := by
  let P : Ideal (𝓞 K) := I
  let hM := h.isMaximal (nonZeroDivisors.coe_ne_zero I)
  let _ := Ideal.Quotient.field P
  let _ : Infinite (𝓞 K) := Infinite.of_injective (Nat.cast : ℕ → 𝓞 K) Nat.cast_injective
  have hcard := Ideal.absNorm_eq_natCard P
  let _ : Finite ((𝓞 K) ⧸ P) :=
    Nat.finite_of_card_ne_zero (by rw [← hcard]; exact Ideal.absNorm_ne_zero_of_nonZeroDivisors I)
  let _ := Fintype.ofFinite ((𝓞 K) ⧸ P)
  rw [Nat.card_eq_fintype_card] at hcard
  change Ideal.absNorm P ≤ 122 at hb
  rw [hcard] at hb
  have htp : g (Ideal.Quotient.mk P t) = 0 := by
    simpa only [g,map_add,map_mul,map_pow,map_sub,map_ofNat,map_one,map_zero] using
      congrArg (Ideal.Quotient.mk P) ht
  rcases tiny _ htp hb with hp|hp|hp
  · apply principal_orbit (u:=fun t => 2-t) h _ 9 ht
    · rw [orb_19_9 ht]
      change (19:𝓞 K) ∈ P
      rw [←Ideal.Quotient.eq_zero_iff_mem,map_ofNat]
      exact hp
    · intro s hs
      apply Ideal.prime_of_irreducible_absNorm_span
      rw [Ideal.absNorm_span_singleton,norm19 hd hs]
      exact (by decide : Nat.Prime 19).prime.irreducible
  · apply principal_orbit (u:=fun t => 2*t-1) h _ 9 ht
    · rw [orb_37_9 ht]
      change (37:𝓞 K) ∈ P
      rw [←Ideal.Quotient.eq_zero_iff_mem,map_ofNat]
      exact hp
    · intro s hs
      apply Ideal.prime_of_irreducible_absNorm_span
      rw [Ideal.absNorm_span_singleton,norm37 hd hs]
      exact (by decide : Nat.Prime 37).prime.irreducible
  · apply principal_orbit (u:=fun t => t^2-t-3) h _ 9 ht
    · rw [orb_113_9 ht]
      change (113:𝓞 K) ∈ P
      rw [←Ideal.Quotient.eq_zero_iff_mem,map_ofNat]
      exact hp
    · intro s hs
      apply Ideal.prime_of_irreducible_absNorm_span
      rw [Ideal.absNorm_span_singleton,norm113 hd hs]
      exact (by decide : Nat.Prime 113).prime.irreducible
end Fermat519.RealNine
end

section
namespace Fermat519.RealNine
open NumberField Polynomial Module
open scoped NumberField Real nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K] {t : 𝓞 K}

private theorem g_deriv (t : 𝓞 K) :
    aeval t (derivative (g (X : ℤ[X]))) =
      9*t^8+8*t^7-56*t^6-42*t^5+105*t^4+60*t^3-60*t^2-20*t+5 := by
  norm_num [g,derivative_pow,derivative_mul,derivative_ofNat,map_ofNat]
  ring

theorem different (hd : finrank ℚ K = 9) (ht : g t = 0) :
    (2-t)^8 ∈ differentIdeal ℤ (𝓞 K) := by
  have h := aeval_derivative_mem_differentIdeal ℤ ℚ K t (adjoin_t hd ht)
  have ha : aeval t (g (X : ℤ[X])) = 0 := by
    simpa only [g,map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,aeval_X] using ht
  have h₁ : aeval t (derivative (g (X : ℤ[X]))) ∈ differentIdeal ℤ (𝓞 K) := by
    obtain ⟨q,hq⟩ := minpoly.isIntegrallyClosed_dvd t.isIntegral ha
    rw [hq, derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero]
    exact Ideal.mul_mem_right _ _ h
  rw [g_deriv] at h₁
  have h₂ : (2-t)^8 = (884*t^8-442*t^7-6290*t^6+3060*t^5+13362*t^4-5797*t^3-8339*t^2+2516*t+682) *
      (9*t^8+8*t^7-56*t^6-42*t^5+105*t^4+60*t^3-60*t^2-20*t+5) := by
    unfold g at ht
    linear_combination (-7956*t^7+4862*t^6+41140*t^5-22780*t^4-55352*t^3+24157*t^2+15806*t-3154)*ht
  rw [h₂]
  exact Ideal.mul_mem_left _ _ h₁

theorem discr_bound (hd : finrank ℚ K = 9) (ht : g t = 0) :
    (NumberField.discr K).natAbs ≤ 19^8 := by
  have h := Ideal.absNorm_dvd_absNorm_of_le
    ((Ideal.span_singleton_le_iff_mem _).mpr (different hd ht))
  rw [Ideal.absNorm_span_singleton,map_pow,Int.natAbs_pow,norm19 hd ht] at h
  rw [NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow ℚ ℤ K (𝓞 K),
    NumberField.discr_rat, Int.natAbs_one, one_pow, mul_one]
  exact Nat.le_of_dvd (by decide) h

theorem pid (hd : finrank ℚ K = 9) (hR : NumberField.InfinitePlace.nrComplexPlaces K = 0)
    (ht : g t = 0) : IsPrincipalIdealRing (𝓞 K) := by
  have hd₁ := discr_bound hd ht
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime
  intro I hI hm
  apply small_principal hd ht hI
  by_contra! he
  have hd' : |(NumberField.discr K:ℝ)| ≤ 19^8 := by
    have hc : |NumberField.discr K| ≤ 19^8 := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hd₁
    exact_mod_cast hc
  have hs : √|(NumberField.discr K:ℝ)| ≤ 130321 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,hd'.trans (by norm_num)⟩
  have hx : 123 ≤ (Ideal.absNorm (I:Ideal (𝓞 K)):ℝ) := by
    exact_mod_cast (show 123 ≤ Ideal.absNorm (I:Ideal (𝓞 K)) from he)
  rw [hd,hR] at hm
  norm_num [Nat.factorial] at hm
  linarith

end Fermat519.RealNine
end
