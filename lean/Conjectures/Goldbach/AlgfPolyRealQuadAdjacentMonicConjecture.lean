import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.RingTheory.Ideal.IdempotentFG
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Squarefree.Basic

open Polynomial
namespace Conjectures.Goldbach.AdjacentMonicAux


-- The underlying additive group has rank two over the integers.
private lemma noeth (d : ℤ) : IsNoetherianRing (Zsqrtd d) := by
  let j : Zsqrtd d →+ ℤ × ℤ :=
    { toFun := fun z => (z.re, z.im)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hinj : Function.Injective j.toIntLinearMap := by
    intro x y h
    change (x.re, x.im) = (y.re, y.im) at h
    exact Zsqrtd.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  exact isNoetherianRing_iff.mpr (isNoetherian_of_tower ℤ
    (isNoetherian_of_injective j.toIntLinearMap hinj))

private lemma not_unit_cast (d : ℤ) (n : ℕ) (hn : 2 ≤ n) :
    ¬ IsUnit (n : Zsqrtd d) := by
  rw [← Zsqrtd.norm_eq_one_iff, Zsqrtd.norm_natCast, Int.natAbs_mul, Int.natAbs_natCast]
  intro h
  nlinarith

variable {R : Type} [CommRing R] [IsDomain R]

-- Pick a prime ideal together with a nonzero class in its cotangent space.
private lemma pick [IsNoetherianRing R] {x : R} (hx : x ≠ 0) (hu : ¬ IsUnit x) :
    ∃ P : Ideal R, P.IsPrime ∧ x ∈ P ∧ ∃ c : R, c ∈ P ∧ c ∉ P ^ 2 := by
  obtain ⟨P, hp, hle⟩ := Ideal.exists_le_maximal (Ideal.span {x})
    (mt Ideal.span_singleton_eq_top.mp hu)
  have hxp : x ∈ P := hle (Ideal.subset_span (Set.mem_singleton x))
  have hn : P ≠ ⊥ := by
    intro he
    rw [he] at hxp
    exact hx hxp
  refine ⟨P, hp.isPrime, hxp, IsConcreteLE.exists_of_lt ?_⟩
  apply lt_of_le_of_ne (Ideal.pow_le_self (by decide : (2 : ℕ) ≠ 0))
  intro he
  rw [pow_two] at he
  exact ((P.isIdempotentElem_iff_eq_bot_or_top (IsNoetherian.noetherian P)).mp he).elim
    hn hp.ne_top

private lemma eis {P : Ideal R} {n : ℕ} {f : R[X]} {a u v : R}
    (hp : P.IsPrime) (hn : 0 < n) (hf : f.IsMonicOfDegree n)
    (ha : a ∈ P) (ha2 : a ∉ P ^ 2) (hu : u ∈ P ^ 2) (hv : v ∈ P ^ 2)
    (U V : R[X]) (h : f = X ^ n + C a + C u * U + C v * V) : Irreducible f := by
  have he (i : ℕ) (hi : i < n) :
      f.coeff i - (C a).coeff i ∈ P ^ 2 := by
    rw [h, coeff_add, coeff_add, coeff_add, coeff_X_pow, ite_eq_right hi.ne,
      zero_add, coeff_C_mul, coeff_C_mul, add_assoc, add_sub_cancel_left]
    exact (P ^ 2).add_mem ((P ^ 2).mul_mem_right _ hu) ((P ^ 2).mul_mem_right _ hv)
  apply irreducible_of_eisenstein_criterion hp _ _ _ _ hf.monic.isPrimitive
  · rw [hf.monic.leadingCoeff]
    exact hp.one_notMem
  · intro i hi
    rw [coe_lt_degree, hf.natDegree_eq] at hi
    have h0 : (C a).coeff i ∈ P := by
      rw [coeff_C]
      split
      · exact ha
      · exact P.zero_mem
    simpa only [sub_add_cancel] using P.add_mem
      (Ideal.pow_le_self (by decide : (2 : ℕ) ≠ 0) (he i hi)) h0
  · rw [← natDegree_pos_iff_degree_pos, hf.natDegree_eq]
    exact hn
  · intro h0
    have t := (P ^ 2).sub_mem h0 (he 0 hn)
    apply ha2
    simpa using t

-- The shift t makes the desired second coefficient agree modulo P².
-- Correct its exact value by a multiple of (n+1)², then interpolate modulo P² and Q².
private lemma split_monic (f : R[X]) {n : ℕ} (hn : 3 ≤ n) (hf : f.IsMonicOfDegree n)
    {P Q : Ideal R} (hp : P.IsPrime) (hq : Q.IsPrime)
    (hxp : (n : R) + 1 ∈ P) (hxq : (n : R) + 2 ∈ Q)
    {a b : R} (ha : a ∈ P) (ha2 : a ∉ P ^ 2) (hb : b ∈ Q) (hb2 : b ∉ Q ^ 2) :
    ∃ g h : R[X], g.Monic ∧ h.Monic ∧ g.natDegree = n ∧ h.natDegree = n - 1 ∧
      Irreducible g ∧ Irreducible h ∧ f = g + h := by
  let s := f.coeff (n - 1) - 1
  let t := -((n : R) + 2) * s
  let r := ((n : R) + 1) ^ 2 * s
  let u := ((n : R) + 2) ^ 2 * (1 - 2 * ((n : R) + 1))
  let v := ((n : R) + 1) ^ 2 * (3 + 2 * ((n : R) + 1))
  have h1 : u + v = 1 := by unfold u v; ring
  have hr : r ∈ P ^ 2 := by
    unfold r
    rw [pow_two, pow_two]
    exact (P * P).mul_mem_right _ (Ideal.mul_mem_mul hxp hxp)
  have hu : u ∈ Q ^ 2 := by
    unfold u
    rw [pow_two, pow_two]
    exact (Q * Q).mul_mem_right _ (Ideal.mul_mem_mul hxq hxq)
  have hv : v ∈ P ^ 2 := by
    unfold v
    rw [pow_two, pow_two]
    exact (P * P).mul_mem_right _ (Ideal.mul_mem_mul hxp hxp)
  let F : R[X] := (X + C t) ^ n + C a + C r * X ^ (n - 1)
  let H : R[X] := X ^ (n - 1) + C b
  have hpow : ((X + C t) ^ n).IsMonicOfDegree n :=
    ⟨by rw [natDegree_pow, natDegree_X_add_C, mul_one], (monic_X_add_C t).pow n⟩
  have hF : F.IsMonicOfDegree n := by
    apply (hpow.add_right (q := C a) (by rw [natDegree_C]; omega)).add_right
    exact (natDegree_C_mul_le ..).trans_lt (by rw [natDegree_X_pow]; omega)
  have hH : H.IsMonicOfDegree (n - 1) :=
    (isMonicOfDegree_X_pow R (n - 1)).add_right (by rw [natDegree_C]; omega)
  have he : (f - F).coeff (n - 1) = 1 := by
    have ht := (monic_X_add_C t).nextCoeff_pow n
    rw [nextCoeff_of_natDegree_pos (by rw [hpow.natDegree_eq]; omega), hpow.natDegree_eq,
        nextCoeff_X_add_C, nsmul_eq_mul] at ht
    unfold F
    rw [coeff_sub, coeff_add, coeff_add, ht, coeff_C, ite_eq_right (by omega : n - 1 ≠ 0),
      coeff_C_mul, coeff_X_pow, ite_eq_left rfl]
    unfold r t s
    ring
  have hZ : (f - F).IsMonicOfDegree (n - 1) := by
    have hlt := IsMonicOfDegree.natDegree_sub_lt (by omega) hf hF
    have hdeg : (f - F).natDegree = n - 1 :=
      natDegree_eq_of_le_of_coeff_ne_zero (by omega) (by rw [he]; exact one_ne_zero)
    exact ⟨hdeg, by rwa [Monic, leadingCoeff, hdeg]⟩
  let D := (f - F) - H
  let h := H + C u * D
  let g := f - h
  have hD : D.natDegree < n - 1 := IsMonicOfDegree.natDegree_sub_lt (by omega) hZ hH
  have hh : h.IsMonicOfDegree (n - 1) :=
    hH.add_right ((natDegree_C_mul_le ..).trans_lt hD)
  have hg : g.IsMonicOfDegree n :=
    hf.sub (by rw [hh.natDegree_eq]; omega)
  refine ⟨g, h, hg.monic, hh.monic, hg.natDegree_eq, hh.natDegree_eq, ?_, ?_, ?_⟩
  · have hgv : g = F + C v * D := by
      rw [show v = 1 - u by rw [← h1]; ring, map_sub, map_one]
      unfold g h D
      ring
    apply (MulEquiv.irreducible_iff (taylorEquiv (-t))).mp
    have hg' : (taylorEquiv (-t) g).IsMonicOfDegree n := by
      change (taylor (-t) g).IsMonicOfDegree n
      refine ⟨(natDegree_taylor _ _).trans hg.natDegree_eq, ?_⟩
      rw [Monic, leadingCoeff_taylor]
      exact hg.monic
    apply eis hp (by omega) hg' ha ha2 hr hv
      (taylorEquiv (-t) (X ^ (n - 1))) (taylorEquiv (-t) D)
    rw [hgv]
    unfold F
    have htc (c : R) : taylorEquiv (-t) (C c) = C c := taylor_C _ _
    have htx : taylorEquiv (-t) (X + C t) = X := by
      rw [map_add, htc, show taylorEquiv (-t) X = X + C (-t) from taylor_X _,
        map_neg, neg_add_cancel_right]
    rw [map_add, map_add, map_add, map_pow, htx, htc, map_mul (taylorEquiv (-t)),
      htc, map_mul (taylorEquiv (-t)) (C v) D, htc]
  · exact eis hq (by omega) hh hb hb2 hu (Q ^ 2).zero_mem D 0 (by
      simp only [map_zero, zero_mul, add_zero]; rfl)
  · exact (sub_add_cancel f h).symm

end Conjectures.Goldbach.AdjacentMonicAux

open Conjectures.Goldbach.AdjacentMonicAux

theorem Conjectures.Goldbach.AlgfPolyRealQuadAdjacentMonicConjecture : (by
  classical
  exact ∀ (d : ℤ), 1 < d → Squarefree d.natAbs →
    ∀ f : Polynomial (Zsqrtd d), f.Monic → 3 ≤ f.natDegree →
      ∃ g h : Polynomial (Zsqrtd d),
        g.Monic ∧ h.Monic ∧
        g.natDegree = f.natDegree ∧ h.natDegree = f.natDegree - 1 ∧
        Irreducible g ∧ Irreducible h ∧ f = g + h) := by
  classical
  intro d hd hsq f hm hn
  obtain ⟨e, rfl⟩ : ∃ e : ℕ, d = ↑e := ⟨d.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
  rw [Int.natAbs_natCast] at hsq
  let : Zsqrtd.Nonsquare e := by
    constructor
    intro j hj
    have hju : IsUnit j := hsq j (by rw [hj])
    rw [Nat.isUnit_iff] at hju
    rw [hju, one_mul] at hj
    omega
  let := noeth (e : ℤ)
  obtain ⟨P, hp, hxp, a, ha, ha2⟩ := pick
    (Nat.cast_ne_zero.mpr (by omega : f.natDegree + 1 ≠ 0))
    (not_unit_cast (e : ℤ) (f.natDegree + 1) (by omega))
  obtain ⟨Q, hq, hxq, b, hb, hb2⟩ := pick
    (Nat.cast_ne_zero.mpr (by omega : f.natDegree + 2 ≠ 0))
    (not_unit_cast (e : ℤ) (f.natDegree + 2) (by omega))
  rw [Nat.cast_add, Nat.cast_one] at hxp
  rw [Nat.cast_add, Nat.cast_ofNat] at hxq
  exact split_monic f hn ⟨rfl, hm⟩ hp hq hxp hxq ha ha2 hb hb2
