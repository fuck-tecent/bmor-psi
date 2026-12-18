import Mathlib
import Conjectures.BenGreen.PyjamaPower.Defs
import Conjectures.BenGreen.PyjamaPower.FiniteCirclesCore
import Conjectures.BenGreen.PyjamaPower.FiniteCirclesPrime

/-!
# Section 4 of Korsky (2026): Hensel Lifting, Binary CRT, and `lem_local`

Builds on `FiniteCirclesCore.lean` and `FiniteCirclesPrime.lean` to prove
`PyjamaUpper.lem_local`.
-/

namespace PyjamaUpper

open scoped BigOperators
open Polynomial

/-! ## Part 5: Reduction Homomorphisms and Hensel Lifting `p → p ^ a` -/

/-- Ring reduction `RealRingMod ℓ m →+* RealRingMod ℓ d` whenever `d ∣ m`. -/
private noncomputable def redRealMod (ℓ m d : ℕ) (hd : d ∣ m) : RealRingMod ℓ m →+* RealRingMod ℓ d :=
  AdjoinRoot.lift
    ((AdjoinRoot.of ((minPolyXi ℓ).map (Int.castRingHom (ZMod d)))).comp (ZMod.castHom hd (ZMod d)))
    (AdjoinRoot.root ((minPolyXi ℓ).map (Int.castRingHom (ZMod d))))
    (by
      rw [← Polynomial.eval₂_map, Polynomial.map_map]
      have hcomp : (ZMod.castHom hd (ZMod d)).comp (Int.castRingHom (ZMod m)) =
          Int.castRingHom (ZMod d) := RingHom.ext fun _ => by simp
      rw [hcomp]
      exact AdjoinRoot.eval₂_root _)

private lemma redRealMod_mk (ℓ m d : ℕ) (hd : d ∣ m) (g : (ZMod m)[X]) :
    redRealMod ℓ m d hd (AdjoinRoot.mk _ g) =
      AdjoinRoot.mk _ (g.map (ZMod.castHom hd (ZMod d))) := by
  dsimp [redRealMod]
  rw [AdjoinRoot.lift_mk, ← Polynomial.eval₂_map]
  have hid : AdjoinRoot.lift (AdjoinRoot.of ((minPolyXi ℓ).map (Int.castRingHom (ZMod d))))
      (AdjoinRoot.root ((minPolyXi ℓ).map (Int.castRingHom (ZMod d))))
      (AdjoinRoot.eval₂_root _) = RingHom.id (RealRingMod ℓ d) :=
    AdjoinRoot.ringHom_ext (by simp) (by simp)
  have h1 := AdjoinRoot.lift_mk (f := (minPolyXi ℓ).map (Int.castRingHom (ZMod d)))
    (h := AdjoinRoot.eval₂_root _) (g := g.map (ZMod.castHom hd (ZMod d)))
  rw [hid, RingHom.id_apply] at h1
  exact h1.symm

private lemma redRealMod_surjective (ℓ m d : ℕ) (hd : d ∣ m) [NeZero d] :
    Function.Surjective (redRealMod ℓ m d hd) := by
  intro y
  induction y using AdjoinRoot.induction_on with | ih g =>
  let liftG : (ZMod m)[X] :=
    ∑ n ∈ Finset.range (g.natDegree + 1), Polynomial.monomial n ((g.coeff n).val : ZMod m)
  refine ⟨AdjoinRoot.mk _ liftG, ?_⟩
  rw [redRealMod_mk]
  congr 1
  ext n
  rw [Polynomial.coeff_map]
  have hsum : liftG.coeff n =
      ∑ k ∈ Finset.range (g.natDegree + 1), (Polynomial.monomial k ((g.coeff k).val : ZMod m)).coeff n :=
    map_sum (Polynomial.lcoeff (ZMod m) n) _ _
  rw [hsum]
  have hmon : ∀ k : ℕ, (Polynomial.monomial k ((g.coeff k).val : ZMod m)).coeff n =
      if k = n then ((g.coeff k).val : ZMod m) else 0 := fun k => by
    rw [Polynomial.coeff_monomial, Finsupp.single_apply]
  simp_rw [hmon]
  rw [Finset.sum_ite_eq']
  split_ifs with hn
  · rw [map_natCast, ZMod.natCast_zmod_val]
  · rw [map_zero]
    have hgt : g.natDegree < n := by rw [Finset.mem_range] at hn; omega
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt hgt).symm

private lemma redRealMod_comp (ℓ m d₁ d₂ : ℕ) (h12 : d₁ ∣ d₂) (h2m : d₂ ∣ m) :
    (redRealMod ℓ d₂ d₁ h12).comp (redRealMod ℓ m d₂ h2m) =
      redRealMod ℓ m d₁ (dvd_trans h12 h2m) := by
  apply AdjoinRoot.ringHom_ext
  · ext c
    simp only [RingHom.comp_apply, redRealMod, AdjoinRoot.lift_of]
    have hcomp : ZMod.castHom h12 (ZMod d₁) (ZMod.castHom h2m (ZMod d₂) c) =
        ZMod.castHom (dvd_trans h12 h2m) (ZMod d₁) c :=
      congr_fun (congr_arg DFunLike.coe (ZMod.castHom_comp h12 h2m)) c
    rw [hcomp]
  · simp [redRealMod]

private lemma redRealMod_ker (ℓ m d : ℕ) (hℓ3 : 3 ≤ ℓ) (hd1 : 1 < d) (hd : d ∣ m) [NeZero m]
    (x : RealRingMod ℓ m) :
    redRealMod ℓ m d hd x = 0 ↔ ∃ y : RealRingMod ℓ m, x = (d : RealRingMod ℓ m) * y := by
  have hm_ne : m ≠ 0 := NeZero.ne m
  have hd_le_m : d ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm_ne) hd
  have : Fact (1 < m) := ⟨by omega⟩
  have : Fact (1 < d) := ⟨hd1⟩
  have : NeZero d := ⟨by omega⟩
  constructor
  · intro hx0
    have hmon_m : ((minPolyXi ℓ).map (Int.castRingHom (ZMod m))).Monic := (minPolyXi_monic hℓ3).map _
    have hmon_d : ((minPolyXi ℓ).map (Int.castRingHom (ZMod d))).Monic := (minPolyXi_monic hℓ3).map _
    let pb_m := AdjoinRoot.powerBasis' hmon_m
    let pb_d := AdjoinRoot.powerBasis' hmon_d
    have hdim_m : pb_m.dim = (ℓ - 1) / 2 := by
      change ((minPolyXi ℓ).map (Int.castRingHom (ZMod m))).natDegree = (ℓ - 1) / 2
      rw [(minPolyXi_monic hℓ3).natDegree_map, minPolyXi_natDegree hℓ3]
    have hdim_d : pb_d.dim = (ℓ - 1) / 2 := by
      change ((minPolyXi ℓ).map (Int.castRingHom (ZMod d))).natDegree = (ℓ - 1) / 2
      rw [(minPolyXi_monic hℓ3).natDegree_map, minPolyXi_natDegree hℓ3]
    let c : Fin pb_m.dim → ZMod m := fun i => pb_m.basis.repr x i
    have hx_eq : x = ∑ i : Fin pb_m.dim, AdjoinRoot.of _ (c i) * (AdjoinRoot.root _) ^ i.val := by
      conv_lhs => rw [← pb_m.basis.sum_repr x]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pb_m.basis_eq_pow i, Algebra.smul_def]
      rfl
    have hred_sum : ∑ i : Fin pb_d.dim,
        ZMod.castHom hd (ZMod d) (c ⟨i.val, by omega⟩) • pb_d.basis i = 0 := by
      have h0 := hx0
      rw [hx_eq, map_sum] at h0
      rw [← h0]
      refine Finset.sum_bij (fun i _ => (⟨i.val, by omega⟩ : Fin pb_m.dim))
        (fun _ _ => Finset.mem_univ _)
        (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congr_arg Fin.val h))
        (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        fun i _ => ?_
      rw [pb_d.basis_eq_pow i, Algebra.smul_def, map_mul, map_pow]
      change AdjoinRoot.of _ (ZMod.castHom hd (ZMod d) (c ⟨i.val, by omega⟩)) * (AdjoinRoot.root _) ^ i.val =
        redRealMod ℓ m d hd (AdjoinRoot.of _ _) * (redRealMod ℓ m d hd (AdjoinRoot.root _)) ^ i.val
      simp [redRealMod]
    have hc_dvd : ∀ i : Fin pb_m.dim, ZMod.castHom hd (ZMod d) (c i) = 0 := by
      intro i
      have hli := Fintype.linearIndependent_iff.mp pb_d.basis.linearIndependent
        (fun j : Fin pb_d.dim => ZMod.castHom hd (ZMod d) (c ⟨j.val, by omega⟩)) hred_sum
      exact hli ⟨i.val, by omega⟩
    have hc_mul : ∀ i : Fin pb_m.dim, ∃ b : ZMod m, c i = (d : ZMod m) * b := fun i => by
      have h0 : ((c i).val : ZMod d) = 0 := by
        have := hc_dvd i
        rwa [← ZMod.natCast_zmod_val (c i), map_natCast] at this
      have hdvd : d ∣ (c i).val := (ZMod.natCast_eq_zero_iff (c i).val d).mp h0
      refine ⟨(((c i).val / d : ℕ) : ZMod m), ?_⟩
      rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd, ZMod.natCast_zmod_val]
    choose b hb using hc_mul
    refine ⟨∑ i : Fin pb_m.dim, AdjoinRoot.of _ (b i) * (AdjoinRoot.root _) ^ i.val, ?_⟩
    rw [Finset.mul_sum, hx_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hb i, map_mul, map_natCast, mul_assoc]
  · rintro ⟨y, rfl⟩
    rw [map_mul, map_natCast]
    have hd0 : (d : RealRingMod ℓ d) = 0 := by
      have : (d : ZMod d) = 0 := ZMod.natCast_self d
      rw [← map_natCast (AdjoinRoot.of _), this, map_zero]
    rw [hd0, zero_mul]

/-- Ring reduction `CycloGaussMod ℓ m →+* CycloGaussMod ℓ d` whenever `d ∣ m`. -/
private noncomputable def redCycloMod (ℓ m d : ℕ) (hd : d ∣ m) : CycloGaussMod ℓ m →+* CycloGaussMod ℓ d where
  toFun a := ⟨redRealMod ℓ m d hd a.re, redRealMod ℓ m d hd a.im⟩
  map_one' := by apply CycloGaussMod.ext <;> simp
  map_mul' a b := by apply CycloGaussMod.ext <;> simp
  map_zero' := by apply CycloGaussMod.ext <;> simp
  map_add' a b := by apply CycloGaussMod.ext <;> simp

private lemma redCycloMod_conj (ℓ m d : ℕ) (hd : d ∣ m) (a : CycloGaussMod ℓ m) :
    redCycloMod ℓ m d hd (CycloGaussMod.conjMod ℓ m a) =
      CycloGaussMod.conjMod ℓ d (redCycloMod ℓ m d hd a) := by
  apply CycloGaussMod.ext <;> simp [redCycloMod, CycloGaussMod.conjMod]

private lemma redCycloMod_gaussToRMod (ℓ m d : ℕ) (hd : d ∣ m) (z : GaussianInt) :
    redCycloMod ℓ m d hd (CycloGaussMod.gaussToRMod ℓ m z) = CycloGaussMod.gaussToRMod ℓ d z := by
  apply CycloGaussMod.ext <;> simp [redCycloMod, CycloGaussMod.gaussToRMod]

private lemma redCycloMod_surjective (ℓ m d : ℕ) (hd : d ∣ m) [NeZero d] :
    Function.Surjective (redCycloMod ℓ m d hd) := by
  intro y
  obtain ⟨r, hr⟩ := redRealMod_surjective ℓ m d hd y.re
  obtain ⟨i, hi⟩ := redRealMod_surjective ℓ m d hd y.im
  exact ⟨⟨r, i⟩, by apply CycloGaussMod.ext <;> simp [redCycloMod, hr, hi]⟩

private lemma redCycloMod_comp (ℓ m d₁ d₂ : ℕ) (h12 : d₁ ∣ d₂) (h2m : d₂ ∣ m) :
    (redCycloMod ℓ d₂ d₁ h12).comp (redCycloMod ℓ m d₂ h2m) =
      redCycloMod ℓ m d₁ (dvd_trans h12 h2m) := by
  apply RingHom.ext; intro a; apply CycloGaussMod.ext
  · exact congr_arg (fun f : RealRingMod ℓ m →+* RealRingMod ℓ d₁ => f a.re)
      (redRealMod_comp ℓ m d₁ d₂ h12 h2m)
  · exact congr_arg (fun f : RealRingMod ℓ m →+* RealRingMod ℓ d₁ => f a.im)
      (redRealMod_comp ℓ m d₁ d₂ h12 h2m)

private lemma redCycloMod_ker (ℓ m d : ℕ) (hℓ3 : 3 ≤ ℓ) (hd1 : 1 < d) (hd : d ∣ m) [NeZero m]
    (x : CycloGaussMod ℓ m) :
    redCycloMod ℓ m d hd x = 0 ↔ ∃ y : CycloGaussMod ℓ m, x = (d : CycloGaussMod ℓ m) * y := by
  constructor
  · intro hx
    have hre : redRealMod ℓ m d hd x.re = 0 := congr_arg CycloGaussMod.re hx
    have him : redRealMod ℓ m d hd x.im = 0 := congr_arg CycloGaussMod.im hx
    obtain ⟨yr, hyr⟩ := (redRealMod_ker ℓ m d hℓ3 hd1 hd x.re).mp hre
    obtain ⟨yi, hyi⟩ := (redRealMod_ker ℓ m d hℓ3 hd1 hd x.im).mp him
    exact ⟨⟨yr, yi⟩, by apply CycloGaussMod.ext <;> simp [hyr, hyi]⟩
  · rintro ⟨y, rfl⟩
    rw [map_mul, map_natCast]
    have hd0 : (d : CycloGaussMod ℓ d) = 0 := by
      apply CycloGaussMod.ext
      · change (d : RealRingMod ℓ d) = 0
        rw [← map_natCast (AdjoinRoot.of _), ZMod.natCast_self, map_zero]
      · simp
    rw [hd0, zero_mul]

/-- An element of `CycloGaussMod ℓ (p^a)` whose mod-`p` reduction is a unit is itself a unit. -/
private lemma redCycloMod_isUnit_of_prime_pow (ℓ p a : ℕ) (hℓ3 : 3 ≤ ℓ) [Fact p.Prime] (ha : 1 ≤ a)
    (x : CycloGaussMod ℓ (p ^ a))
    (hu : IsUnit (redCycloMod ℓ (p ^ a) p (dvd_pow_self p (by omega)) x)) :
    IsUnit x := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  rcases hu with ⟨u, hu⟩
  obtain ⟨y, hy⟩ := redCycloMod_surjective ℓ (p ^ a) p (dvd_pow_self p (by omega)) (u⁻¹ : (CycloGaussMod ℓ p)ˣ)
  have hxy1 : redCycloMod ℓ (p ^ a) p (dvd_pow_self p (by omega)) (1 - x * y) = 0 := by
    rw [map_sub, map_one, map_mul, ← hu, hy, Units.mul_inv, sub_self]
  obtain ⟨w, hw⟩ := (redCycloMod_ker ℓ (p ^ a) p hℓ3 hp.one_lt (dvd_pow_self p (by omega)) _).mp hxy1
  have hnil : ((p : CycloGaussMod ℓ (p ^ a)) * w) ^ a = 0 := by
    rw [mul_pow, ← Nat.cast_pow]
    have hpa0 : ((p ^ a : ℕ) : CycloGaussMod ℓ (p ^ a)) = 0 := by
      apply CycloGaussMod.ext
      · change ((p ^ a : ℕ) : RealRingMod ℓ (p ^ a)) = 0
        rw [← map_natCast (AdjoinRoot.of _), ZMod.natCast_self, map_zero]
      · exact CycloGaussMod.natCast_im (p ^ a)
    rw [hpa0, zero_mul]
  have hgeom : (1 - (p : CycloGaussMod ℓ (p ^ a)) * w) *
      (∑ k ∈ Finset.range a, ((p : CycloGaussMod ℓ (p ^ a)) * w) ^ k) = 1 := by
    have h := geom_sum_mul ((p : CycloGaussMod ℓ (p ^ a)) * w) a
    rw [hnil, zero_sub] at h
    linear_combination -h
  have hxy_eq : x * y = 1 - (p : CycloGaussMod ℓ (p ^ a)) * w := by linear_combination -hw
  rw [← hxy_eq] at hgeom
  exact isUnit_iff_exists_inv.mpr ⟨y * ∑ k ∈ Finset.range a, ((p : CycloGaussMod ℓ (p ^ a)) * w) ^ k,
    by rw [← mul_assoc]; exact hgeom⟩

private lemma unitsMap_unitRatioHom (ℓ m d : ℕ) (hd : d ∣ m) (u : (CycloGaussMod ℓ m)ˣ) :
    Units.map (redCycloMod ℓ m d hd).toMonoidHom (CycloGaussMod.unitRatioHom ℓ m u) =
      CycloGaussMod.unitRatioHom ℓ d (Units.map (redCycloMod ℓ m d hd).toMonoidHom u) := by
  have hconj_u : Units.map (CycloGaussMod.conjMod ℓ d).toMonoidHom
      (Units.map (redCycloMod ℓ m d hd).toMonoidHom u) =
      Units.map (redCycloMod ℓ m d hd).toMonoidHom
        (Units.map (CycloGaussMod.conjMod ℓ m).toMonoidHom u) := by
    apply Units.ext; exact (redCycloMod_conj ℓ m d hd u).symm
  apply Units.ext
  change redCycloMod ℓ m d hd ((u : CycloGaussMod ℓ m) *
      ((Units.map (CycloGaussMod.conjMod ℓ m).toMonoidHom u)⁻¹ : (CycloGaussMod ℓ m)ˣ)) =
    redCycloMod ℓ m d hd u *
      ((Units.map (CycloGaussMod.conjMod ℓ d).toMonoidHom
        (Units.map (redCycloMod ℓ m d hd).toMonoidHom u))⁻¹ : (CycloGaussMod ℓ d)ˣ)
  rw [map_mul, hconj_u, ← map_inv]; rfl

/-- Reduction homomorphism on finite circle groups `circleGroup ℓ m →* circleGroup ℓ d`. -/
private noncomputable def redCircleMod (ℓ m d : ℕ) (hd : d ∣ m) :
    CycloGaussMod.circleGroup ℓ m →* CycloGaussMod.circleGroup ℓ d where
  toFun g := ⟨Units.map (redCycloMod ℓ m d hd).toMonoidHom g.1, by
    rcases g.2 with ⟨u, hu⟩
    refine ⟨Units.map (redCycloMod ℓ m d hd).toMonoidHom u, ?_⟩
    rw [← unitsMap_unitRatioHom ℓ m d hd u, hu]⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' g₁ g₂ := Subtype.ext (map_mul _ _ _)

private lemma redCircleMod_surjective_prime_pow (ℓ p a : ℕ) (hℓ3 : 3 ≤ ℓ) [Fact p.Prime] (ha : 1 ≤ a) :
    Function.Surjective (redCircleMod ℓ (p ^ a) p (dvd_pow_self p (by omega))) := by
  intro v
  rcases v.2 with ⟨u, hu⟩
  obtain ⟨x, hx⟩ := redCycloMod_surjective ℓ (p ^ a) p (dvd_pow_self p (by omega)) (u : CycloGaussMod ℓ p)
  have hux : IsUnit x := redCycloMod_isUnit_of_prime_pow ℓ p a hℓ3 ha x (by rw [hx]; exact u.isUnit)
  let g : CycloGaussMod.circleGroup ℓ (p ^ a) :=
    ⟨CycloGaussMod.unitRatioHom ℓ (p ^ a) hux.unit, ⟨hux.unit, rfl⟩⟩
  refine ⟨g, Subtype.ext ?_⟩
  have hu_eq : Units.map (redCycloMod ℓ (p ^ a) p (dvd_pow_self p (by omega))).toMonoidHom hux.unit = u :=
    Units.ext (by simpa using hx)
  change Units.map (redCycloMod ℓ (p ^ a) p (dvd_pow_self p (by omega))).toMonoidHom
      (CycloGaussMod.unitRatioHom ℓ (p ^ a) hux.unit) = v.1
  rw [unitsMap_unitRatioHom, hu_eq, hu]

/-- Lifting `lem_local_prime` from `p` to any prime power `p ^ a` (`1 ≤ a`) via Hensel lifting. -/
private lemma lem_local_prime_pow (ℓ p a : ℕ) (hℓ : ℓ.Prime) (hℓ12 : ℓ % 12 = 11)
    [Fact p.Prime] (hp0 : 60 ^ 4 ≤ p) (hpℓ : 2 * ℓ + 1 ≤ p) (ha : 1 ≤ a)
    (Λ : CycloGaussMod ℓ (p ^ a) →+ ZMod (p ^ a)) (hΛ_surj : Function.Surjective Λ)
    (hsplit : (p % ℓ = 1 ∨ p % ℓ = ℓ - 1) →
      ∀ z : GaussianInt, (p : ℕ) ∣ (Λ (CycloGaussMod.gaussToRMod ℓ (p ^ a) z)).val) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (X : Ω → ZMod (p ^ a)),
      ∀ y : ZMod (p ^ a),
        (1 - 30 * (p : ℝ) ^ (-(1 / 4 : ℝ))) *
            (((Finset.univ.filter fun pq : Ω × Ω => X pq.1 - X pq.2 = y).card : ℝ) /
              ((Fintype.card Ω : ℝ) ^ 2)) ≤
          ((Nat.card {g : CycloGaussMod.circleGroup ℓ (p ^ a) //
              Λ (g.1 : CycloGaussMod ℓ (p ^ a)) = y} : ℝ) /
            (Nat.card (CycloGaussMod.circleGroup ℓ (p ^ a)) : ℝ)) := by
  classical
  have hp : p.Prime := Fact.out
  have hℓ3 : 3 ≤ ℓ := by omega
  have : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  have h2p : (2 : ZMod p) ≠ 0 := by
    intro h0
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 2 p).mp h0)
    omega
  have hp1 : p ∣ p ^ a := dvd_pow_self p (by omega)
  let castP : ZMod (p ^ a) →+* ZMod p := ZMod.castHom hp1 (ZMod p)
  let redP : CycloGaussMod ℓ (p ^ a) →+* CycloGaussMod ℓ p := redCycloMod ℓ (p ^ a) p hp1
  let redCP : CycloGaussMod.circleGroup ℓ (p ^ a) →* CycloGaussMod.circleGroup ℓ p :=
    redCircleMod ℓ (p ^ a) p hp1
  have hredP_surj : Function.Surjective redP := redCycloMod_surjective ℓ (p ^ a) p hp1
  have hredCP_surj : Function.Surjective redCP := redCircleMod_surjective_prime_pow ℓ p a hℓ3 ha
  -- Descend `Λ` to surjective `Λ_p : CycloGaussMod ℓ p →+ ZMod p`
  have hker_vanish : ∀ x : CycloGaussMod ℓ (p ^ a), redP x = 0 → castP (Λ x) = 0 := by
    intro x hx
    obtain ⟨w, rfl⟩ := (redCycloMod_ker ℓ (p ^ a) p hℓ3 hp.one_lt hp1 x).mp hx
    have hmul : (p : CycloGaussMod ℓ (p ^ a)) * w = p • w := by rw [nsmul_eq_mul]
    rw [hmul, map_nsmul, map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  let liftP : CycloGaussMod ℓ p → CycloGaussMod ℓ (p ^ a) := fun x => (hredP_surj x).choose
  have hliftP : ∀ x, redP (liftP x) = x := fun x => (hredP_surj x).choose_spec
  have hΛp_wd : ∀ x₁ x₂ : CycloGaussMod ℓ (p ^ a), redP x₁ = redP x₂ → castP (Λ x₁) = castP (Λ x₂) := by
    intro x₁ x₂ h
    have hsub : castP (Λ (x₁ - x₂)) = 0 := hker_vanish (x₁ - x₂) (by rw [map_sub, h, sub_self])
    rw [map_sub, map_sub, sub_eq_zero] at hsub
    exact hsub
  let Λ_p : CycloGaussMod ℓ p →+ ZMod p :=
    { toFun := fun x => castP (Λ (liftP x))
      map_zero' := by
        have h0 := hΛp_wd (liftP 0) 0 (by rw [hliftP, map_zero])
        simpa using h0
      map_add' := fun x y => by
        have h1 := hΛp_wd (liftP (x + y)) (liftP x + liftP y) (by rw [map_add, hliftP, hliftP, hliftP])
        simpa [map_add] using h1 }
  have hΛp_comp : ∀ x : CycloGaussMod ℓ (p ^ a), Λ_p (redP x) = castP (Λ x) := fun x =>
    hΛp_wd (liftP (redP x)) x (hliftP (redP x))
  have hΛp_surj : Function.Surjective Λ_p := by
    intro z
    obtain ⟨x, hx⟩ := hΛ_surj (z.val : ZMod (p ^ a))
    refine ⟨redP x, ?_⟩
    rw [hΛp_comp, hx, map_natCast, ZMod.natCast_zmod_val]
  have hsplit_p : (p % ℓ = 1 ∨ p % ℓ = ℓ - 1) →
      ∀ z : GaussianInt, p ∣ (Λ_p (CycloGaussMod.gaussToRMod ℓ p z)).val := by
    intro hsp z
    have hdvd := hsplit hsp z
    have heq : Λ_p (CycloGaussMod.gaussToRMod ℓ p z) = castP (Λ (CycloGaussMod.gaussToRMod ℓ (p ^ a) z)) := by
      rw [← redCycloMod_gaussToRMod ℓ (p ^ a) p hp1 z, hΛp_comp]
    have h0 : castP (Λ (CycloGaussMod.gaussToRMod ℓ (p ^ a) z)) = 0 := by
      rw [← ZMod.natCast_zmod_val (Λ (CycloGaussMod.gaussToRMod ℓ (p ^ a) z)), map_natCast]
      exact (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
    rw [heq, h0, ZMod.val_zero]
    exact dvd_zero p
  obtain ⟨Ω_p, hΩpF, hΩpne, X_p, hXp⟩ := lem_local_prime ℓ p hℓ hℓ12 hp0 hpℓ Λ_p hΛp_surj hsplit_p
  -- Finite instances on `circleGroup ℓ (p ^ a)` and `circleGroup ℓ p`
  have := CycloGaussMod.finite_cycloGaussMod ℓ (p ^ a) hℓ3
  have := CycloGaussMod.finite_cycloGaussMod ℓ p hℓ3
  let _ : Fintype (CycloGaussMod.circleGroup ℓ (p ^ a)) := Fintype.ofFinite _
  let _ : Fintype (CycloGaussMod.circleGroup ℓ p) := Fintype.ofFinite _
  -- Congruence subgroups `K j = ker (redCircleMod (p^a) (p^j))`
  let K : ∀ j : ℕ, j ≤ a → Subgroup (CycloGaussMod.circleGroup ℓ (p ^ a)) :=
    fun j hj => (redCircleMod ℓ (p ^ a) (p ^ j) (Nat.pow_dvd_pow p hj)).ker
  let K1 := K 1 ha
  let _ : Fintype K1 := Fintype.ofFinite _
  -- Exact uniform fiber count over any regular `g₀ ∈ circleGroup ℓ (p ^ a)`
  have hfiber_exact : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hja : j ≤ a)
      (g₀ : CycloGaussMod.circleGroup ℓ (p ^ a))
      (H : RealRingMod ℓ (p ^ a))
      (hreg : castP (Λ (⟨0, H⟩ * (g₀.1 : CycloGaussMod ℓ (p ^ a)))) ≠ 0)
      (y : ZMod (p ^ a)) (hy : castP (Λ (g₀.1 : CycloGaussMod ℓ (p ^ a))) = castP y),
      p ^ (j - 1) * (Finset.univ.filter fun u : K1 =>
        ZMod.castHom (Nat.pow_dvd_pow p hja) (ZMod (p ^ j)) (Λ ((u.1 * g₀).1 : CycloGaussMod ℓ (p ^ a))) =
          ZMod.castHom (Nat.pow_dvd_pow p hja) (ZMod (p ^ j)) y).card =
        Fintype.card K1 := by
    intro j
    induction j with
    | zero => intro hj1; omega
    | succ j ih =>
      intro hj1 hja g₀ H hreg y hy
      by_cases hj0 : j = 0
      · subst hj0
        simp only [Nat.sub_self, pow_zero, one_mul]
        have hall : (Finset.univ.filter fun u : K1 =>
            ZMod.castHom (Nat.pow_dvd_pow p hja) (ZMod (p ^ 1))
              (Λ ((u.1 * g₀).1 : CycloGaussMod ℓ (p ^ a))) =
            ZMod.castHom (Nat.pow_dvd_pow p hja) (ZMod (p ^ 1)) y) = Finset.univ := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          have hu1 : redP ((u.1 : CycloGaussMod.circleGroup ℓ (p ^ a)).1 : CycloGaussMod ℓ (p ^ a)) = 1 := by
            have huK : redCircleMod ℓ (p ^ a) (p ^ 1) (Nat.pow_dvd_pow p ha) u.1 = 1 := u.2
            have h1 := congr_arg (fun g : CycloGaussMod.circleGroup ℓ (p ^ 1) =>
              (g.1 : CycloGaussMod ℓ (p ^ 1))) huK
            have hred1 : redCycloMod ℓ (p ^ a) (p ^ 1) (Nat.pow_dvd_pow p ha)
                (u.1.1 : CycloGaussMod ℓ (p ^ a)) = 1 := h1
            have := congr_arg (redCycloMod ℓ (p ^ 1) p (by rw [pow_one])) hred1
            have hcomp := redCycloMod_comp ℓ (p ^ a) p (p ^ 1) (by rw [pow_one]) (Nat.pow_dvd_pow p ha)
            have h2 := congr_arg (fun f : CycloGaussMod ℓ (p ^ a) →+* CycloGaussMod ℓ p =>
              f (u.1.1 : CycloGaussMod ℓ (p ^ a))) hcomp
            dsimp [RingHom.comp_apply] at h2
            rw [← h2, this, map_one]
          have hred_ug : redP ((u.1 * g₀).1 : CycloGaussMod ℓ (p ^ a)) = redP (g₀.1 : CycloGaussMod ℓ (p ^ a)) := by
            change redP ((u.1.1 : CycloGaussMod ℓ (p ^ a)) * (g₀.1 : CycloGaussMod ℓ (p ^ a))) = _
            rw [map_mul, hu1, one_mul]
          have hcastP : castP (Λ ((u.1 * g₀).1 : CycloGaussMod ℓ (p ^ a))) = castP y := by
            rw [hΛp_wd _ _ hred_ug, hy]
          -- `p ^ 1 = p`, so `ZMod.castHom` to `ZMod (p ^ 1)` agrees with `castP`
          have hp1eq : p ∣ p ^ 1 := by rw [pow_one]
          have heq : ∀ z : ZMod (p ^ a),
              ZMod.castHom hp1eq (ZMod p)
                (ZMod.castHom (Nat.pow_dvd_pow p hja) (ZMod (p ^ 1)) z) = castP z := fun z =>
            congr_fun (congr_arg DFunLike.coe (ZMod.castHom_comp hp1eq (Nat.pow_dvd_pow p hja))) z
          have hinj : Function.Injective (ZMod.castHom hp1eq (ZMod p) : ZMod (p ^ 1) →+* ZMod p) := by
            rw [injective_iff_map_eq_zero]
            intro z hz
            have hval : (z.val : ZMod p) = 0 := by rwa [← ZMod.natCast_zmod_val z, map_natCast] at hz
            have hdvd : p ∣ z.val := (ZMod.natCast_eq_zero_iff z.val p).mp hval
            have hlt : z.val < p := calc z.val < p ^ 1 := ZMod.val_lt z
              _ = p := pow_one p
            have hz0 : z.val = 0 := by
              rcases hdvd with ⟨q, hq⟩
              rcases Nat.eq_zero_or_pos q with rfl | hqpos
              · omega
              · nlinarith
            exact ZMod.val_injective (p ^ 1) (by rw [hz0, ZMod.val_zero])
          exact hinj (by rw [heq, heq, hcastP])
        rw [hall, Finset.card_univ]
      · -- Inductive step `j → j + 1` with `1 ≤ j` and `j + 1 ≤ a`
        have hj_ge1 : 1 ≤ j := by omega
        have hja_prev : j ≤ a := by omega
        have hIH := ih hj_ge1 hja_prev g₀ H hreg y hy
        have : NeZero (p ^ j) := ⟨pow_ne_zero j hp.ne_zero⟩
        have : NeZero (p ^ (j + 1)) := ⟨pow_ne_zero (j + 1) hp.ne_zero⟩
        have hpj1 : 1 < p ^ j := one_lt_pow₀ hp.one_lt (by omega)
        have hpj1_lt : 1 < p ^ (j + 1) := one_lt_pow₀ hp.one_lt (by omega)
        let Kj := K j hja_prev
        let _ : Fintype Kj := Fintype.ofFinite _
        have hKj_sub_K1 : ∀ w : Kj, w.1 ∈ K1 := fun w => by
          change redCircleMod ℓ (p ^ a) (p ^ 1) (Nat.pow_dvd_pow p ha) w.1 = 1
          have hw := congr_arg (fun g : CycloGaussMod.circleGroup ℓ (p ^ j) =>
            (g.1 : CycloGaussMod ℓ (p ^ j))) w.2
          have hw' : redCycloMod ℓ (p ^ a) (p ^ j) (Nat.pow_dvd_pow p hja_prev)
              (w.1.1 : CycloGaussMod ℓ (p ^ a)) = 1 := hw
          apply Subtype.ext; apply Units.ext
          change redCycloMod ℓ (p ^ a) (p ^ 1) (Nat.pow_dvd_pow p ha) (w.1.1 : CycloGaussMod ℓ (p ^ a)) = 1
          have hcomp := redCycloMod_comp ℓ (p ^ a) (p ^ 1) (p ^ j)
            (Nat.pow_dvd_pow p hj_ge1) (Nat.pow_dvd_pow p hja_prev)
          have h2 := congr_arg (fun f => f (w.1.1 : CycloGaussMod ℓ (p ^ a))) hcomp
          dsimp [RingHom.comp_apply] at h2
          rw [← h2, hw', map_one]
        -- Helper `divPj z = ((z.val / p^j : ℕ) : ZMod p)` for multiples of `p^j` in `ZMod (p^a)`
        let divPj : ZMod (p ^ a) → ZMod p := fun z => ((z.val / p ^ j : ℕ) : ZMod p)
        have hp_dvd_quot : p ∣ p ^ a / p ^ j := by
          have hdvd_a : p ^ (j + 1) ∣ p ^ a := Nat.pow_dvd_pow p hja
          rcases hdvd_a with ⟨r, hr⟩
          have hq : p ^ a / p ^ j = p * r := by
            rw [hr, pow_succ, mul_assoc, Nat.mul_div_cancel_left _ (pow_pos hp.pos j)]
          exact ⟨r, hq⟩
        have hpa_mul : ∀ t : ℕ, p ^ j * (p ^ a / p ^ j * t) = p ^ a * t := fun t => by
          rw [← mul_assoc, Nat.mul_div_cancel' (Nat.pow_dvd_pow p hja_prev)]
        have hdivPj_add : ∀ z₁ z₂ : ZMod (p ^ a), p ^ j ∣ z₁.val → p ^ j ∣ z₂.val →
            divPj (z₁ + z₂) = divPj z₁ + divPj z₂ := by
          intro z₁ z₂ h1 h2
          rcases h1 with ⟨q₁, hq₁⟩
          rcases h2 with ⟨q₂, hq₂⟩
          have hval : (z₁ + z₂).val = (z₁.val + z₂.val) % p ^ a := ZMod.val_add z₁ z₂
          have hmod := Nat.div_add_mod (z₁.val + z₂.val) (p ^ a)
          rw [← hval] at hmod
          have hdiv_eq : p ^ j * (p ^ a / p ^ j * ((z₁.val + z₂.val) / p ^ a)) + (z₁ + z₂).val =
              p ^ j * (q₁ + q₂) := by
            calc _ = p ^ a * ((z₁.val + z₂.val) / p ^ a) + (z₁ + z₂).val := by rw [hpa_mul]
              _ = z₁.val + z₂.val := hmod
              _ = p ^ j * (q₁ + q₂) := by rw [hq₁, hq₂]; ring
          have hdvd_sum : p ^ j ∣ (z₁ + z₂).val := by
            have hle : p ^ j * (p ^ a / p ^ j * ((z₁.val + z₂.val) / p ^ a)) ≤ p ^ j * (q₁ + q₂) := by omega
            have hsub : (z₁ + z₂).val = p ^ j * (q₁ + q₂) - p ^ j * (p ^ a / p ^ j * ((z₁.val + z₂.val) / p ^ a)) := by omega
            rw [hsub, ← Nat.mul_sub_left_distrib]
            exact dvd_mul_right _ _
          have hq_sum : (z₁ + z₂).val / p ^ j + p ^ a / p ^ j * ((z₁.val + z₂.val) / p ^ a) = q₁ + q₂ := by
            apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos j)
            rw [mul_add, Nat.mul_div_cancel' hdvd_sum]
            omega
          have hcast := congr_arg (fun n : ℕ => (n : ZMod p)) hq_sum
          push_cast at hcast
          have h0 : ((p ^ a / p ^ j : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hp_dvd_quot
          rw [h0, zero_mul, add_zero] at hcast
          have hq1 : z₁.val / p ^ j = q₁ := by rw [hq₁, Nat.mul_div_cancel_left _ (pow_pos hp.pos j)]
          have hq2 : z₂.val / p ^ j = q₂ := by rw [hq₂, Nat.mul_div_cancel_left _ (pow_pos hp.pos j)]
          simp only [divPj, hq1, hq2, hcast]
        have hdivPj_nsmul : ∀ c : ZMod (p ^ a),
            p ^ j ∣ ((p ^ j : ℕ) • c).val ∧ divPj ((p ^ j : ℕ) • c) = castP c := by
          intro c
          have hval : ((p ^ j : ℕ) • c).val = (p ^ j * c.val) % p ^ a := by
            rw [nsmul_eq_mul, ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
          have hmod := Nat.div_add_mod (p ^ j * c.val) (p ^ a)
          rw [← hval] at hmod
          have hm1 : p ^ j * (p ^ a / p ^ j * ((p ^ j * c.val) / p ^ a)) + ((p ^ j : ℕ) • c).val =
              p ^ j * c.val := by
            rw [hpa_mul]; exact hmod
          have hdvd_c : p ^ j ∣ ((p ^ j : ℕ) • c).val := by
            have hsub : ((p ^ j : ℕ) • c).val =
                p ^ j * c.val - p ^ j * (p ^ a / p ^ j * ((p ^ j * c.val) / p ^ a)) := by omega
            rw [hsub, ← Nat.mul_sub_left_distrib]
            exact dvd_mul_right _ _
          have hq_c : ((p ^ j : ℕ) • c).val / p ^ j + p ^ a / p ^ j * ((p ^ j * c.val) / p ^ a) = c.val := by
            apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos j)
            rw [mul_add, Nat.mul_div_cancel' hdvd_c]
            omega
          refine ⟨hdvd_c, ?_⟩
          have hcast := congr_arg (fun n : ℕ => (n : ZMod p)) hq_c
          push_cast at hcast
          have h0 : ((p ^ a / p ^ j : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hp_dvd_quot
          rw [h0, zero_mul, add_zero] at hcast
          dsimp only [divPj]
          rw [hcast, ← ZMod.natCast_zmod_val c, map_natCast, ZMod.natCast_zmod_val]
        have hcast_eq_iff : ∀ (z₁ z₂ : ZMod (p ^ a)),
            ZMod.castHom (Nat.pow_dvd_pow p hja_prev) (ZMod (p ^ j)) z₁ =
              ZMod.castHom (Nat.pow_dvd_pow p hja_prev) (ZMod (p ^ j)) z₂ →
            (ZMod.castHom (Nat.pow_dvd_pow p hja) (ZMod (p ^ (j + 1))) z₁ =
              ZMod.castHom (Nat.pow_dvd_pow p hja) (ZMod (p ^ (j + 1))) z₂ ↔
              divPj (z₁ - z₂) = 0) := by
          intro z₁ z₂ hj_eq
          have hsub0 : ZMod.castHom (Nat.pow_dvd_pow p hja_prev) (ZMod (p ^ j)) (z₁ - z₂) = 0 := by
            rw [map_sub, hj_eq, sub_self]
          have hdvd_j : p ^ j ∣ (z₁ - z₂).val := by
            rw [← ZMod.natCast_zmod_val (z₁ - z₂), map_natCast] at hsub0
            exact (ZMod.natCast_eq_zero_iff _ _).mp hsub0
          have hiff1 : ZMod.castHom (Nat.pow_dvd_pow p hja) (ZMod (p ^ (j + 1))) z₁ =
              ZMod.castHom (Nat.pow_dvd_pow p hja) (ZMod (p ^ (j + 1))) z₂ ↔
              p ^ (j + 1) ∣ (z₁ - z₂).val := by
            rw [← sub_eq_zero, ← map_sub]
            have hw : ZMod.castHom (Nat.pow_dvd_pow p hja) (ZMod (p ^ (j + 1))) (z₁ - z₂) =
                ((z₁ - z₂).val : ZMod (p ^ (j + 1))) := by
              rw [← map_natCast (ZMod.castHom (Nat.pow_dvd_pow p hja) (ZMod (p ^ (j + 1)))),
                ZMod.natCast_zmod_val]
            rw [hw, ZMod.natCast_eq_zero_iff]
          rw [hiff1]
          dsimp only [divPj]
          rw [ZMod.natCast_eq_zero_iff]
          rcases hdvd_j with ⟨q, hq⟩
          rw [hq, Nat.mul_div_cancel_left _ (pow_pos hp.pos j), pow_succ]
          exact mul_dvd_mul_iff_left (pow_ne_zero j hp.ne_zero)
        -- For every `u ∈ K1`, define the surjective group hom `φ_u : Kj → ZMod p`
        have hKj_decomp : ∀ w : Kj, ∃ δ : CycloGaussMod ℓ (p ^ a),
            (w.1.1 : CycloGaussMod ℓ (p ^ a)) - 1 = ((p ^ j : ℕ) : CycloGaussMod ℓ (p ^ a)) * δ := by
          intro w
          have h0 : redCycloMod ℓ (p ^ a) (p ^ j) (Nat.pow_dvd_pow p hja_prev)
              ((w.1.1 : CycloGaussMod ℓ (p ^ a)) - 1) = 0 := by
            rw [map_sub, map_one]
            have hw := congr_arg (fun g : CycloGaussMod.circleGroup ℓ (p ^ j) =>
              (g.1 : CycloGaussMod ℓ (p ^ j))) w.2
            exact sub_eq_zero.mpr hw
          exact (redCycloMod_ker ℓ (p ^ a) (p ^ j) hℓ3 hpj1 (Nat.pow_dvd_pow p hja_prev) _).mp h0
        have hfiber_Kj : ∀ (u : K1) (c : ZMod p),
            p * (Finset.univ.filter fun w : Kj =>
              divPj (Λ (((w.1 * (u.1 * g₀)).1 : CycloGaussMod ℓ (p ^ a)) -
                ((u.1 * g₀).1 : CycloGaussMod ℓ (p ^ a)))) = c).card =
            Fintype.card Kj := by
          intro u c
          let g : CycloGaussMod.circleGroup ℓ (p ^ a) := u.1 * g₀
          let φ : Kj → ZMod p := fun w =>
            divPj (Λ (((w.1 * g).1 : CycloGaussMod ℓ (p ^ a)) - (g.1 : CycloGaussMod ℓ (p ^ a))))
          have hφ_dvd : ∀ w : Kj, p ^ j ∣
              (Λ (((w.1 * g).1 : CycloGaussMod ℓ (p ^ a)) - (g.1 : CycloGaussMod ℓ (p ^ a)))).val := by
            intro w
            obtain ⟨δ, hδ⟩ := hKj_decomp w
            have h1 : ((w.1 * g).1 : CycloGaussMod ℓ (p ^ a)) - (g.1 : CycloGaussMod ℓ (p ^ a)) =
                (p ^ j : ℕ) • (δ * (g.1 : CycloGaussMod ℓ (p ^ a))) := by
              change (w.1.1 : CycloGaussMod ℓ (p ^ a)) * (g.1 : CycloGaussMod ℓ (p ^ a)) - _ = _
              rw [← sub_one_mul, hδ, mul_assoc, nsmul_eq_mul]
            rw [h1, map_nsmul]
            exact (hdivPj_nsmul _).1
          have hφ_mul : ∀ w₁ w₂ : Kj, φ (w₁ * w₂) = φ w₁ + φ w₂ := by
            intro w₁ w₂
            obtain ⟨δ₁, hδ₁⟩ := hKj_decomp w₁
            obtain ⟨δ₂, hδ₂⟩ := hKj_decomp w₂
            have hdiff : (((w₁ * w₂).1 * g).1 : CycloGaussMod ℓ (p ^ a)) - (g.1 : CycloGaussMod ℓ (p ^ a)) =
                (((w₁.1 * g).1 : CycloGaussMod ℓ (p ^ a)) - (g.1 : CycloGaussMod ℓ (p ^ a))) +
                (((w₂.1 * g).1 : CycloGaussMod ℓ (p ^ a)) - (g.1 : CycloGaussMod ℓ (p ^ a))) +
                ((p ^ j : ℕ) • ((p ^ j : ℕ) • (δ₁ * δ₂ * (g.1 : CycloGaussMod ℓ (p ^ a))))) := by
              change (w₁.1.1 : CycloGaussMod ℓ (p ^ a)) * (w₂.1.1 : CycloGaussMod ℓ (p ^ a)) *
                  (g.1 : CycloGaussMod ℓ (p ^ a)) - (g.1 : CycloGaussMod ℓ (p ^ a)) = _
              have hw1 : (w₁.1.1 : CycloGaussMod ℓ (p ^ a)) = 1 + ((p ^ j : ℕ) : CycloGaussMod ℓ (p ^ a)) * δ₁ := by
                linear_combination hδ₁
              have hw2 : (w₂.1.1 : CycloGaussMod ℓ (p ^ a)) = 1 + ((p ^ j : ℕ) : CycloGaussMod ℓ (p ^ a)) * δ₂ := by
                linear_combination hδ₂
              simp only [nsmul_eq_mul]
              change _ = ((w₁.1.1 : CycloGaussMod ℓ (p ^ a)) * (g.1 : CycloGaussMod ℓ (p ^ a)) -
                  (g.1 : CycloGaussMod ℓ (p ^ a))) +
                ((w₂.1.1 : CycloGaussMod ℓ (p ^ a)) * (g.1 : CycloGaussMod ℓ (p ^ a)) -
                  (g.1 : CycloGaussMod ℓ (p ^ a))) + _
              rw [hw1, hw2]; ring
            dsimp only [φ]
            rw [hdiff, map_add, map_add]
            have hrem0 : divPj (Λ ((p ^ j : ℕ) • ((p ^ j : ℕ) • (δ₁ * δ₂ * (g.1 : CycloGaussMod ℓ (p ^ a)))))) = 0 := by
              rw [map_nsmul, (hdivPj_nsmul _).2, map_nsmul, map_nsmul, nsmul_eq_mul]
              have hpj0 : ((p ^ j : ℕ) : ZMod p) = 0 :=
                (ZMod.natCast_eq_zero_iff _ p).mpr (dvd_pow_self p (by omega))
              rw [hpj0, zero_mul]
            have hrem_dvd : p ^ j ∣
                (Λ ((p ^ j : ℕ) • ((p ^ j : ℕ) • (δ₁ * δ₂ * (g.1 : CycloGaussMod ℓ (p ^ a)))))).val := by
              rw [map_nsmul]; exact (hdivPj_nsmul _).1
            have hsum_dvd : p ^ j ∣
                (Λ (((w₁.1 * g).1 : CycloGaussMod ℓ (p ^ a)) - (g.1 : CycloGaussMod ℓ (p ^ a))) +
                 Λ (((w₂.1 * g).1 : CycloGaussMod ℓ (p ^ a)) - (g.1 : CycloGaussMod ℓ (p ^ a)))).val := by
              have hval := ZMod.val_add
                (Λ (((w₁.1 * g).1 : CycloGaussMod ℓ (p ^ a)) - (g.1 : CycloGaussMod ℓ (p ^ a))))
                (Λ (((w₂.1 * g).1 : CycloGaussMod ℓ (p ^ a)) - (g.1 : CycloGaussMod ℓ (p ^ a))))
              rw [hval]
              exact Nat.dvd_mod_iff (Nat.pow_dvd_pow p hja_prev) |>.mpr
                (dvd_add (hφ_dvd w₁) (hφ_dvd w₂))
            rw [hdivPj_add _ _ hsum_dvd hrem_dvd, hrem0, add_zero,
              hdivPj_add _ _ (hφ_dvd w₁) (hφ_dvd w₂)]
          -- Construct witness `w₀ ∈ Kj` with `φ w₀ = 2 * castP (Λ (⟨0, H⟩ * g₀)) ≠ 0`
          let b : CycloGaussMod ℓ (p ^ a) := 1 + ((p ^ j : ℕ) : CycloGaussMod ℓ (p ^ a)) * ⟨0, H⟩
          have hb_redj : redCycloMod ℓ (p ^ a) (p ^ j) (Nat.pow_dvd_pow p hja_prev) b = 1 := by
            have h0 : redCycloMod ℓ (p ^ a) (p ^ j) (Nat.pow_dvd_pow p hja_prev) (b - 1) = 0 :=
              (redCycloMod_ker ℓ (p ^ a) (p ^ j) hℓ3 hpj1 (Nat.pow_dvd_pow p hja_prev) (b - 1)).mpr
                ⟨⟨0, H⟩, by dsimp [b]; ring⟩
            rw [map_sub, map_one, sub_eq_zero] at h0; exact h0
          have hb_redp : redP b = 1 := by
            have hcomp := redCycloMod_comp ℓ (p ^ a) p (p ^ j)
              (dvd_pow_self p (by omega)) (Nat.pow_dvd_pow p hja_prev)
            have h1 := congr_arg (fun f => f b) hcomp
            dsimp [RingHom.comp_apply] at h1
            rw [← h1, hb_redj, map_one]
          have hb_unit : IsUnit b := redCycloMod_isUnit_of_prime_pow ℓ p a hℓ3 ha b (by rw [hb_redp]; exact isUnit_one)
          let w₀_circ : CycloGaussMod.circleGroup ℓ (p ^ a) :=
            ⟨CycloGaussMod.unitRatioHom ℓ (p ^ a) hb_unit.unit, ⟨hb_unit.unit, rfl⟩⟩
          have hw₀_mem : w₀_circ ∈ Kj := by
            apply Subtype.ext
            change Units.map (redCycloMod ℓ (p ^ a) (p ^ j) (Nat.pow_dvd_pow p hja_prev)).toMonoidHom
              (CycloGaussMod.unitRatioHom ℓ (p ^ a) hb_unit.unit) = 1
            have h1 : Units.map (redCycloMod ℓ (p ^ a) (p ^ j) (Nat.pow_dvd_pow p hja_prev)).toMonoidHom
                hb_unit.unit = 1 := Units.ext (by simpa using hb_redj)
            rw [unitsMap_unitRatioHom, h1, map_one]
          let w₀ : Kj := ⟨w₀_circ, hw₀_mem⟩
          have hφ_w₀_ne : φ w₀ ≠ 0 := by
            obtain ⟨δ₀, hδ₀⟩ := hKj_decomp w₀
            have hmul_cb : (w₀.1.1 : CycloGaussMod ℓ (p ^ a)) * CycloGaussMod.conjMod ℓ (p ^ a) b = b := by
              have h : CycloGaussMod.unitRatioHom ℓ (p ^ a) hb_unit.unit *
                  Units.map (CycloGaussMod.conjMod ℓ (p ^ a)).toMonoidHom hb_unit.unit = hb_unit.unit := by
                simp [CycloGaussMod.unitRatioHom, mul_assoc]
              simpa [w₀, w₀_circ] using congr_arg Units.val h
            have hcb : CycloGaussMod.conjMod ℓ (p ^ a) b =
                1 - ((p ^ j : ℕ) : CycloGaussMod ℓ (p ^ a)) * ⟨0, H⟩ := by
              rw [show b = 1 + ((p ^ j : ℕ) : CycloGaussMod ℓ (p ^ a)) * ⟨0, H⟩ from rfl,
                map_add, map_one, map_mul, map_natCast]
              have hci : CycloGaussMod.conjMod ℓ (p ^ a) ⟨0, H⟩ = -(⟨0, H⟩ : CycloGaussMod ℓ (p ^ a)) := by
                apply CycloGaussMod.ext <;> simp [CycloGaussMod.conjMod]
              rw [hci]; ring
            have hw0_approx : (w₀.1.1 : CycloGaussMod ℓ (p ^ a)) - 1 =
                ((p ^ j : ℕ) : CycloGaussMod ℓ (p ^ a)) * (2 * ⟨0, H⟩ + ((p ^ j : ℕ) : CycloGaussMod ℓ (p ^ a)) * (δ₀ * ⟨0, H⟩)) := by
              have hsub : ((w₀.1.1 : CycloGaussMod ℓ (p ^ a)) - 1) * CycloGaussMod.conjMod ℓ (p ^ a) b =
                  b - CycloGaussMod.conjMod ℓ (p ^ a) b := by
                rw [sub_one_mul, hmul_cb]
              rw [hcb] at hsub
              have hsub2 : ((w₀.1.1 : CycloGaussMod ℓ (p ^ a)) - 1) -
                  ((w₀.1.1 : CycloGaussMod ℓ (p ^ a)) - 1) * (((p ^ j : ℕ) : CycloGaussMod ℓ (p ^ a)) * ⟨0, H⟩) =
                  2 * (((p ^ j : ℕ) : CycloGaussMod ℓ (p ^ a)) * ⟨0, H⟩) := by
                dsimp only [b] at hsub; linear_combination hsub
              rw [hδ₀] at hsub2
              linear_combination hδ₀ + hsub2
            -- `g = u * g₀` with `u ≡ 1 (mod p)` so `g - g₀ = p * r_u`
            have hu_p : ∃ r_u : CycloGaussMod ℓ (p ^ a),
                (g.1 : CycloGaussMod ℓ (p ^ a)) - (g₀.1 : CycloGaussMod ℓ (p ^ a)) =
                  (p : CycloGaussMod ℓ (p ^ a)) * r_u := by
              have hred_diff : redP ((g.1 : CycloGaussMod ℓ (p ^ a)) - (g₀.1 : CycloGaussMod ℓ (p ^ a))) = 0 := by
                have hu1 : redP (u.1.1 : CycloGaussMod ℓ (p ^ a)) = 1 := by
                  have huK : redCycloMod ℓ (p ^ a) (p ^ 1) (Nat.pow_dvd_pow p ha)
                      (u.1.1 : CycloGaussMod ℓ (p ^ a)) = 1 :=
                    congr_arg (fun z : CycloGaussMod.circleGroup ℓ (p ^ 1) =>
                      (z.1 : CycloGaussMod ℓ (p ^ 1))) u.2
                  have hcomp := redCycloMod_comp ℓ (p ^ a) p (p ^ 1) (by rw [pow_one]) (Nat.pow_dvd_pow p ha)
                  have h2 := congr_arg (fun f => f (u.1.1 : CycloGaussMod ℓ (p ^ a))) hcomp
                  dsimp [RingHom.comp_apply] at h2
                  rw [← h2, huK, map_one]
                change redP ((u.1.1 : CycloGaussMod ℓ (p ^ a)) * (g₀.1 : CycloGaussMod ℓ (p ^ a)) -
                  (g₀.1 : CycloGaussMod ℓ (p ^ a))) = 0
                rw [map_sub, map_mul, hu1, one_mul, sub_self]
              exact (redCycloMod_ker ℓ (p ^ a) p hℓ3 hp.one_lt hp1 _).mp hred_diff
            obtain ⟨r_u, hr_u⟩ := hu_p
            have hmain : ((w₀.1 * g).1 : CycloGaussMod ℓ (p ^ a)) - (g.1 : CycloGaussMod ℓ (p ^ a)) =
                (p ^ j : ℕ) • (2 • (⟨0, H⟩ * (g₀.1 : CycloGaussMod ℓ (p ^ a))) +
                  p • (2 * ⟨0, H⟩ * r_u) +
                  (p ^ j : ℕ) • (δ₀ * ⟨0, H⟩ * (g.1 : CycloGaussMod ℓ (p ^ a)))) := by
              change (w₀.1.1 : CycloGaussMod ℓ (p ^ a)) * (g.1 : CycloGaussMod ℓ (p ^ a)) - _ = _
              rw [← sub_one_mul, hw0_approx]
              have hg_eq : (g.1 : CycloGaussMod ℓ (p ^ a)) =
                  (g₀.1 : CycloGaussMod ℓ (p ^ a)) + (p : CycloGaussMod ℓ (p ^ a)) * r_u := by
                linear_combination hr_u
              simp only [nsmul_eq_mul, Nat.cast_ofNat]
              have hterm1 : 2 * ⟨0, H⟩ * (g.1 : CycloGaussMod ℓ (p ^ a)) =
                  2 * (⟨0, H⟩ * (g₀.1 : CycloGaussMod ℓ (p ^ a))) +
                  (p : CycloGaussMod ℓ (p ^ a)) * (2 * ⟨0, H⟩ * r_u) := by
                rw [hg_eq]; ring
              calc ((p ^ j : ℕ) : CycloGaussMod ℓ (p ^ a)) *
                    (2 * ⟨0, H⟩ + ((p ^ j : ℕ) : CycloGaussMod ℓ (p ^ a)) * (δ₀ * ⟨0, H⟩)) *
                    (g.1 : CycloGaussMod ℓ (p ^ a))
                  = ((p ^ j : ℕ) : CycloGaussMod ℓ (p ^ a)) *
                    (2 * ⟨0, H⟩ * (g.1 : CycloGaussMod ℓ (p ^ a)) +
                    ((p ^ j : ℕ) : CycloGaussMod ℓ (p ^ a)) * (δ₀ * ⟨0, H⟩ * (g.1 : CycloGaussMod ℓ (p ^ a)))) := by ring
                _ = ((p ^ j : ℕ) : CycloGaussMod ℓ (p ^ a)) *
                    (2 * (⟨0, H⟩ * (g₀.1 : CycloGaussMod ℓ (p ^ a))) +
                    (p : CycloGaussMod ℓ (p ^ a)) * (2 * ⟨0, H⟩ * r_u) +
                    ((p ^ j : ℕ) : CycloGaussMod ℓ (p ^ a)) * (δ₀ * ⟨0, H⟩ * (g.1 : CycloGaussMod ℓ (p ^ a)))) := by
                    rw [hterm1]
            have hφ_val : φ w₀ = 2 * castP (Λ (⟨0, H⟩ * (g₀.1 : CycloGaussMod ℓ (p ^ a)))) := by
              dsimp only [φ]
              rw [hmain, map_nsmul, (hdivPj_nsmul _).2, map_add, map_add, map_add, map_add,
                map_nsmul, map_nsmul, map_nsmul, map_nsmul, map_nsmul, map_nsmul]
              simp only [nsmul_eq_mul, Nat.cast_ofNat]
              have hp0' : (p : ZMod p) = 0 := ZMod.natCast_self p
              have hpj0' : ((p ^ j : ℕ) : ZMod p) = 0 :=
                (ZMod.natCast_eq_zero_iff _ p).mpr (dvd_pow_self p (by omega))
              rw [hp0', hpj0', zero_mul, zero_mul, add_zero, add_zero]
            rw [hφ_val]
            exact mul_ne_zero h2p hreg
          -- `φ` is a surjective group hom `Kj → ZMod p`, so every fiber has size `|Kj| / p`
          have hφ_pow : ∀ (n : ℕ), φ (w₀ ^ n) = (n : ZMod p) * φ w₀ := fun n => by
            induction n with
            | zero =>
              have h1 : φ 1 = 0 := by
                have := hφ_mul 1 1; rw [mul_one] at this; linear_combination -this
              rw [pow_zero, h1, Nat.cast_zero, zero_mul]
            | succ k ih =>
              rw [pow_succ, hφ_mul, ih, Nat.cast_succ, add_mul, one_mul]
          have hφ_surj : Function.Surjective φ := fun z => by
            let t : ZMod p := z * (φ w₀)⁻¹
            refine ⟨w₀ ^ t.val, ?_⟩
            rw [hφ_pow, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hφ_w₀_ne, mul_one]
          have hfib_eq : ∀ z : ZMod p,
              (Finset.univ.filter fun w : Kj => φ w = z).card =
                (Finset.univ.filter fun w : Kj => φ w = 0).card := fun z => by
            obtain ⟨wz, hwz⟩ := hφ_surj z
            refine Finset.card_bij (fun w _ => wz⁻¹ * w) ?_ ?_ ?_
            · intro w hw
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
              have hinv : φ wz⁻¹ = -φ wz := by
                have h0 : φ (wz⁻¹ * wz) = 0 := by
                  have h1 : φ 1 = 0 := by
                    have := hφ_mul 1 1; rw [mul_one] at this; linear_combination -this
                  rw [inv_mul_cancel, h1]
                rw [hφ_mul] at h0; exact eq_neg_of_add_eq_zero_left h0
              rw [hφ_mul, hinv, hwz, hw, neg_add_cancel]
            · intro w₁ _ w₂ _ h; exact mul_left_cancel h
            · intro w hw
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
              refine ⟨wz * w, ?_, by simp⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rw [hφ_mul, hwz, hw, add_zero]
          have hpart : ∑ z : ZMod p, (Finset.univ.filter fun w : Kj => φ w = z).card = Fintype.card Kj := by
            simp_rw [Finset.card_filter]; rw [Finset.sum_comm]; simp
          simp_rw [hfib_eq] at hpart
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul] at hpart
          rw [hfib_eq c]; exact hpart
        -- Double count on `Kj × K1` to deduce `p * N_{j+1} = N_j`
        let N_j := (Finset.univ.filter fun u : K1 =>
          ZMod.castHom (Nat.pow_dvd_pow p hja_prev) (ZMod (p ^ j))
            (Λ ((u.1 * g₀).1 : CycloGaussMod ℓ (p ^ a))) =
          ZMod.castHom (Nat.pow_dvd_pow p hja_prev) (ZMod (p ^ j)) y).card
        let N_j1 := (Finset.univ.filter fun u : K1 =>
          ZMod.castHom (Nat.pow_dvd_pow p hja) (ZMod (p ^ (j + 1)))
            (Λ ((u.1 * g₀).1 : CycloGaussMod ℓ (p ^ a))) =
          ZMod.castHom (Nat.pow_dvd_pow p hja) (ZMod (p ^ (j + 1))) y).card
        let Good := Finset.univ.filter fun wu : Kj × K1 =>
          ZMod.castHom (Nat.pow_dvd_pow p hja) (ZMod (p ^ (j + 1)))
            (Λ (((wu.1.1 * wu.2.1) * g₀).1 : CycloGaussMod ℓ (p ^ a))) =
          ZMod.castHom (Nat.pow_dvd_pow p hja) (ZMod (p ^ (j + 1))) y
        have hLHS : Good.card = Fintype.card Kj * N_j1 := by
          have hsum : Good.card = ∑ w : Kj, (Finset.univ.filter fun u : K1 =>
              ZMod.castHom (Nat.pow_dvd_pow p hja) (ZMod (p ^ (j + 1)))
                (Λ (((w.1 * u.1) * g₀).1 : CycloGaussMod ℓ (p ^ a))) =
              ZMod.castHom (Nat.pow_dvd_pow p hja) (ZMod (p ^ (j + 1))) y).card := by
            simp only [Good, Finset.card_filter, Fintype.sum_prod_type]
          rw [hsum]
          have hconst : ∀ w : Kj, (Finset.univ.filter fun u : K1 =>
              ZMod.castHom (Nat.pow_dvd_pow p hja) (ZMod (p ^ (j + 1)))
                (Λ (((w.1 * u.1) * g₀).1 : CycloGaussMod ℓ (p ^ a))) =
              ZMod.castHom (Nat.pow_dvd_pow p hja) (ZMod (p ^ (j + 1))) y).card = N_j1 := fun w => by
            let wK1 : K1 := ⟨w.1, hKj_sub_K1 w⟩
            refine Finset.card_bij (fun u _ => wK1 * u) ?_ ?_ ?_
            · intro u hu
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
              exact hu
            · intro u₁ _ u₂ _ h; exact mul_left_cancel h
            · intro u hu
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
              refine ⟨wK1⁻¹ * u, ?_, by simp⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have heq : (w.1 * (wK1⁻¹ * u).1) = u.1 := by
                change wK1.1 * (wK1.1⁻¹ * u.1) = u.1; simp
              rw [heq]; exact hu
          simp_rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul]
        have hRHS : p * Good.card = Fintype.card Kj * N_j := by
          have hsum : Good.card = ∑ u : K1, (Finset.univ.filter fun w : Kj =>
              ZMod.castHom (Nat.pow_dvd_pow p hja) (ZMod (p ^ (j + 1)))
                (Λ (((w.1 * u.1) * g₀).1 : CycloGaussMod ℓ (p ^ a))) =
              ZMod.castHom (Nat.pow_dvd_pow p hja) (ZMod (p ^ (j + 1))) y).card := by
            simp only [Good, Finset.card_filter, Fintype.sum_prod_type_right]
          rw [hsum, Finset.mul_sum]
          have hterm : ∀ u : K1,
              p * (Finset.univ.filter fun w : Kj =>
                ZMod.castHom (Nat.pow_dvd_pow p hja) (ZMod (p ^ (j + 1)))
                  (Λ (((w.1 * u.1) * g₀).1 : CycloGaussMod ℓ (p ^ a))) =
                ZMod.castHom (Nat.pow_dvd_pow p hja) (ZMod (p ^ (j + 1))) y).card =
              if ZMod.castHom (Nat.pow_dvd_pow p hja_prev) (ZMod (p ^ j))
                  (Λ ((u.1 * g₀).1 : CycloGaussMod ℓ (p ^ a))) =
                ZMod.castHom (Nat.pow_dvd_pow p hja_prev) (ZMod (p ^ j)) y
              then Fintype.card Kj else 0 := by
            intro u
            -- For `w ∈ Kj`, `Λ ((w * u) * g₀) ≡ Λ (u * g₀) (mod p^j)`
            have hmodj : ∀ w : Kj,
                ZMod.castHom (Nat.pow_dvd_pow p hja_prev) (ZMod (p ^ j))
                  (Λ (((w.1 * u.1) * g₀).1 : CycloGaussMod ℓ (p ^ a))) =
                ZMod.castHom (Nat.pow_dvd_pow p hja_prev) (ZMod (p ^ j))
                  (Λ ((u.1 * g₀).1 : CycloGaussMod ℓ (p ^ a))) := fun w => by
              obtain ⟨δ, hδ⟩ := hKj_decomp w
              have hdiff : (((w.1 * u.1) * g₀).1 : CycloGaussMod ℓ (p ^ a)) -
                  ((u.1 * g₀).1 : CycloGaussMod ℓ (p ^ a)) =
                  (p ^ j : ℕ) • (δ * ((u.1 * g₀).1 : CycloGaussMod ℓ (p ^ a))) := by
                rw [mul_assoc]
                change (w.1.1 : CycloGaussMod ℓ (p ^ a)) * ((u.1 * g₀).1 : CycloGaussMod ℓ (p ^ a)) - _ = _
                rw [← sub_one_mul, hδ, mul_assoc, nsmul_eq_mul]
              rw [← sub_eq_zero, ← map_sub, ← map_sub, hdiff, map_nsmul, map_nsmul, nsmul_eq_mul,
                ZMod.natCast_self, zero_mul]
            split_ifs with hu_j
            · have hset_eq : (Finset.univ.filter fun w : Kj =>
                  ZMod.castHom (Nat.pow_dvd_pow p hja) (ZMod (p ^ (j + 1)))
                    (Λ (((w.1 * u.1) * g₀).1 : CycloGaussMod ℓ (p ^ a))) =
                  ZMod.castHom (Nat.pow_dvd_pow p hja) (ZMod (p ^ (j + 1))) y) =
                Finset.univ.filter fun w : Kj =>
                  divPj (Λ (((w.1 * (u.1 * g₀)).1 : CycloGaussMod ℓ (p ^ a)) -
                    ((u.1 * g₀).1 : CycloGaussMod ℓ (p ^ a)))) =
                  divPj (y - Λ ((u.1 * g₀).1 : CycloGaussMod ℓ (p ^ a))) := by
                ext w
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                have hmod_w : ZMod.castHom (Nat.pow_dvd_pow p hja_prev) (ZMod (p ^ j))
                    (Λ (((w.1 * u.1) * g₀).1 : CycloGaussMod ℓ (p ^ a))) =
                    ZMod.castHom (Nat.pow_dvd_pow p hja_prev) (ZMod (p ^ j)) y := by
                  rw [hmodj w, hu_j]
                rw [hcast_eq_iff _ _ hmod_w]
                have hdvd1 : p ^ j ∣ (Λ (((w.1 * (u.1 * g₀)).1 : CycloGaussMod ℓ (p ^ a)) -
                    ((u.1 * g₀).1 : CycloGaussMod ℓ (p ^ a)))).val := by
                  obtain ⟨δ, hδ⟩ := hKj_decomp w
                  have h1 : ((w.1 * (u.1 * g₀)).1 : CycloGaussMod ℓ (p ^ a)) -
                      ((u.1 * g₀).1 : CycloGaussMod ℓ (p ^ a)) =
                      (p ^ j : ℕ) • (δ * ((u.1 * g₀).1 : CycloGaussMod ℓ (p ^ a))) := by
                    change (w.1.1 : CycloGaussMod ℓ (p ^ a)) * ((u.1 * g₀).1 : CycloGaussMod ℓ (p ^ a)) - _ = _
                    rw [← sub_one_mul, hδ, mul_assoc, nsmul_eq_mul]
                  rw [h1, map_nsmul]; exact (hdivPj_nsmul _).1
                have hdvd2 : p ^ j ∣ (Λ (((w.1 * u.1) * g₀).1 : CycloGaussMod ℓ (p ^ a)) - y).val := by
                  have h0 : ZMod.castHom (Nat.pow_dvd_pow p hja_prev) (ZMod (p ^ j))
                      (Λ (((w.1 * u.1) * g₀).1 : CycloGaussMod ℓ (p ^ a)) - y) = 0 := by
                    rw [map_sub, hmod_w, sub_self]
                  rw [← ZMod.natCast_zmod_val (Λ (((w.1 * u.1) * g₀).1 : CycloGaussMod ℓ (p ^ a)) - y),
                    map_natCast] at h0
                  exact (ZMod.natCast_eq_zero_iff _ _).mp h0
                have hdvd3 : p ^ j ∣ (y - Λ ((u.1 * g₀).1 : CycloGaussMod ℓ (p ^ a))).val := by
                  have h0 : ZMod.castHom (Nat.pow_dvd_pow p hja_prev) (ZMod (p ^ j))
                      (y - Λ ((u.1 * g₀).1 : CycloGaussMod ℓ (p ^ a))) = 0 := by
                    rw [map_sub, hu_j, sub_self]
                  rw [← ZMod.natCast_zmod_val (y - Λ ((u.1 * g₀).1 : CycloGaussMod ℓ (p ^ a))),
                    map_natCast] at h0
                  exact (ZMod.natCast_eq_zero_iff _ _).mp h0
                have hsum_z : Λ (((w.1 * (u.1 * g₀)).1 : CycloGaussMod ℓ (p ^ a)) -
                    ((u.1 * g₀).1 : CycloGaussMod ℓ (p ^ a))) =
                    (Λ (((w.1 * u.1) * g₀).1 : CycloGaussMod ℓ (p ^ a)) - y) +
                    (y - Λ ((u.1 * g₀).1 : CycloGaussMod ℓ (p ^ a))) := by
                  rw [mul_assoc, map_sub]; abel
                rw [hsum_z, hdivPj_add _ _ hdvd2 hdvd3]
                constructor
                · intro h0; rw [h0, zero_add]
                · intro h; linear_combination h
              rw [hset_eq]
              exact hfiber_Kj u _
            · have hempty : (Finset.univ.filter fun w : Kj =>
                  ZMod.castHom (Nat.pow_dvd_pow p hja) (ZMod (p ^ (j + 1)))
                    (Λ (((w.1 * u.1) * g₀).1 : CycloGaussMod ℓ (p ^ a))) =
                  ZMod.castHom (Nat.pow_dvd_pow p hja) (ZMod (p ^ (j + 1))) y) = ∅ := by
                rw [Finset.filter_eq_empty_iff]
                intro w _ hEq
                apply hu_j
                rw [← hmodj w]
                have hcomp : ∀ z : ZMod (p ^ a),
                    ZMod.castHom (Nat.pow_dvd_pow p (Nat.le_succ j)) (ZMod (p ^ j))
                      (ZMod.castHom (Nat.pow_dvd_pow p hja) (ZMod (p ^ (j + 1))) z) =
                    ZMod.castHom (Nat.pow_dvd_pow p hja_prev) (ZMod (p ^ j)) z := fun z =>
                  congr_fun (congr_arg DFunLike.coe
                    (ZMod.castHom_comp (Nat.pow_dvd_pow p (Nat.le_succ j)) (Nat.pow_dvd_pow p hja))) z
                rw [← hcomp, ← hcomp, hEq]
              rw [hempty, Finset.card_empty, mul_zero]
          rw [Finset.sum_congr rfl fun u _ => hterm u]
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
            smul_eq_mul, mul_comm]
        have hKj_pos : 0 < Fintype.card Kj := Fintype.card_pos_iff.mpr ⟨1⟩
        have hpNj1 : p * N_j1 = N_j := by
          have h1 : Fintype.card Kj * (p * N_j1) = Fintype.card Kj * N_j := by
            calc Fintype.card Kj * (p * N_j1) = p * (Fintype.card Kj * N_j1) := by ring
              _ = p * Good.card := by rw [hLHS]
              _ = Fintype.card Kj * N_j := hRHS
          exact Nat.eq_of_mul_eq_mul_left hKj_pos h1
        have hsub_eq : j + 1 - 1 = (j - 1) + 1 := by omega
        change p ^ (j + 1 - 1) * N_j1 = Fintype.card K1
        rw [hsub_eq, pow_succ, mul_assoc, hpNj1]
        exact hIH
  -- Combine exact fiber count at `j = a` with `lem_local_prime` witness `(Ω_p, X_p)`
  let Ω := Ω_p × Fin (p ^ (a - 1))
  have hΩne : Nonempty Ω := ⟨⟨Classical.arbitrary Ω_p, ⟨0, pow_pos hp.pos (a - 1)⟩⟩⟩
  let X : Ω → ZMod (p ^ a) := fun ωk => (((X_p ωk.1).val + p * ωk.2.val : ℕ) : ZMod (p ^ a))
  refine ⟨Ω, inferInstance, hΩne, X, fun y => ?_⟩
  -- Step A: Fiber cardinality of `X - X' = y` equals `p^(a-1) * |{X_p - X_p' = castP y}|`
  have hX_card : (Finset.univ.filter fun pq : Ω × Ω => X pq.1 - X pq.2 = y).card =
      p ^ (a - 1) * (Finset.univ.filter fun pq : Ω_p × Ω_p => X_p pq.1 - X_p pq.2 = castP y).card := by
    let M : ℕ := p ^ (a - 1)
    have hM_pos : 0 < M := pow_pos hp.pos (a - 1)
    have hpM : p * M = p ^ a := by dsimp [M]; rw [← pow_succ', show a - 1 + 1 = a by omega]
    have hX_castP : ∀ ωk : Ω, castP (X ωk) = X_p ωk.1 := fun ωk => by
      dsimp only [X]
      rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
        ZMod.natCast_zmod_val]
    have huniq : ∀ (ω₁ ω₂ : Ω_p) (k₁ : Fin M),
        X_p ω₁ - X_p ω₂ = castP y →
        ∃! k₂ : Fin M, X (ω₁, k₁) - X (ω₂, k₂) = y := by
      intro ω₁ ω₂ k₁ hmodp
      let d₀ : ZMod (p ^ a) := ((X_p ω₁).val : ZMod (p ^ a)) - ((X_p ω₂).val : ZMod (p ^ a)) +
        ((p * k₁.val : ℕ) : ZMod (p ^ a)) - y
      have hd₀_p : castP d₀ = 0 := by
        dsimp only [d₀]
        rw [map_sub, map_add, map_sub, map_natCast, map_natCast, map_natCast, Nat.cast_mul,
          ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
          hmodp, sub_self]
      have hdvd_d₀ : p ∣ d₀.val := by
        rw [← ZMod.natCast_zmod_val d₀, map_natCast] at hd₀_p
        exact (ZMod.natCast_eq_zero_iff _ p).mp hd₀_p
      have hlt_q : d₀.val / p < M := by
        have hlt : d₀.val < p * M := by rw [hpM]; exact ZMod.val_lt d₀
        exact Nat.div_lt_of_lt_mul hlt
      let k₂ : Fin M := ⟨d₀.val / p, hlt_q⟩
      have hk₂_eq : ((p * k₂.val : ℕ) : ZMod (p ^ a)) = d₀ := by
        change ((p * (d₀.val / p) : ℕ) : ZMod (p ^ a)) = d₀
        rw [Nat.mul_div_cancel' hdvd_d₀, ZMod.natCast_zmod_val]
      refine ⟨k₂, ?_, ?_⟩
      · dsimp only [X]
        push_cast
        have : (((X_p ω₁).val : ZMod (p ^ a)) + (p : ZMod (p ^ a)) * (k₁.val : ZMod (p ^ a))) -
            (((X_p ω₂).val : ZMod (p ^ a)) + (p : ZMod (p ^ a)) * (k₂.val : ZMod (p ^ a))) =
            d₀ + y - ((p * k₂.val : ℕ) : ZMod (p ^ a)) := by
          dsimp only [d₀]; push_cast; ring
        rw [this, hk₂_eq]; ring
      · intro k' hk'
        have hk'_eq : ((p * k'.val : ℕ) : ZMod (p ^ a)) = d₀ := by
          dsimp only [X] at hk'
          dsimp only [d₀]
          push_cast at hk' ⊢
          linear_combination -hk'
        have hval_eq : ((p * k'.val : ℕ) : ZMod (p ^ a)).val = ((p * k₂.val : ℕ) : ZMod (p ^ a)).val := by
          rw [hk'_eq, hk₂_eq]
        have hlt1 : p * k'.val < p ^ a := by rw [← hpM]; exact Nat.mul_lt_mul_of_pos_left k'.isLt hp.pos
        have hlt2 : p * k₂.val < p ^ a := by rw [← hpM]; exact Nat.mul_lt_mul_of_pos_left k₂.isLt hp.pos
        rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval_eq
        exact Fin.ext (Nat.eq_of_mul_eq_mul_left hp.pos hval_eq)
    -- Bijection between `{(ω₁, k₁), (ω₂, k₂) | X - X' = y}` and `{(ω₁, ω₂) | X_p - X_p' = castP y} × Fin M`
    have hbij : (Finset.univ.filter fun pq : Ω × Ω => X pq.1 - X pq.2 = y).card =
        ((Finset.univ.filter fun pq : Ω_p × Ω_p => X_p pq.1 - X_p pq.2 = castP y) ×ˢ
          (Finset.univ : Finset (Fin M))).card := by
      refine Finset.card_bij (fun pq _ => ((pq.1.1, pq.2.1), pq.1.2)) ?_ ?_ ?_
      · intro pq hpq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hpq ⊢
        refine ⟨?_, trivial⟩
        have := congr_arg castP hpq
        rwa [map_sub, hX_castP, hX_castP] at this
      · intro x hx w hw heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hw
        have hω1 : x.1.1 = w.1.1 := congr_arg (fun t => t.1.1) heq
        have hω2 : x.2.1 = w.2.1 := congr_arg (fun t => t.1.2) heq
        have hk1 : x.1.2 = w.1.2 := congr_arg (fun t => t.2) heq
        have hmodp : X_p x.1.1 - X_p x.2.1 = castP y := by
          have := congr_arg castP hx; rwa [map_sub, hX_castP, hX_castP] at this
        obtain ⟨k₂, _, hk₂_uniq⟩ := huniq x.1.1 x.2.1 x.1.2 hmodp
        have hx2 : x.2.2 = k₂ := hk₂_uniq x.2.2 hx
        have hw2 : w.2.2 = k₂ := hk₂_uniq w.2.2 (by dsimp only; rw [hω1, hω2, hk1]; exact hw)
        exact Prod.ext (Prod.ext hω1 hk1) (Prod.ext hω2 (hx2.trans hw2.symm))
      · rintro ⟨⟨ω₁, ω₂⟩, k₁⟩ hmem
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        obtain ⟨k₂, hk₂, _⟩ := huniq ω₁ ω₂ k₁ hmem.1
        exact ⟨((ω₁, k₁), (ω₂, k₂)), by simp [hk₂], rfl⟩
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
  -- Step B: Lower bound on `{g ∈ circleGroup ℓ (p^a) | Λ g = y}` via `hfiber_exact` at `j = a`
  have hcard_total : Nat.card (CycloGaussMod.circleGroup ℓ (p ^ a)) =
      Fintype.card K1 * Nat.card (CycloGaussMod.circleGroup ℓ p) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    let liftC : CycloGaussMod.circleGroup ℓ p → CycloGaussMod.circleGroup ℓ (p ^ a) :=
      fun v => (hredCP_surj v).choose
    have hliftC : ∀ v, redCP (liftC v) = v := fun v => (hredCP_surj v).choose_spec
    have hbij : Function.Bijective (fun uv : K1 × CycloGaussMod.circleGroup ℓ p =>
        uv.1.1 * liftC uv.2) := by
      constructor
      · intro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h
        have hv : v₁ = v₂ := by
          have := congr_arg redCP h
          have hu1 : redCP u₁.1 = 1 := by
            have huK : redCycloMod ℓ (p ^ a) (p ^ 1) (Nat.pow_dvd_pow p ha)
                (u₁.1.1 : CycloGaussMod ℓ (p ^ a)) = 1 :=
              congr_arg (fun z : CycloGaussMod.circleGroup ℓ (p ^ 1) => (z.1 : CycloGaussMod ℓ (p ^ 1))) u₁.2
            have hcomp := redCycloMod_comp ℓ (p ^ a) p (p ^ 1) (by rw [pow_one]) (Nat.pow_dvd_pow p ha)
            have h2 := congr_arg (fun f => f (u₁.1.1 : CycloGaussMod ℓ (p ^ a))) hcomp
            dsimp [RingHom.comp_apply] at h2
            apply Subtype.ext; apply Units.ext; change redP _ = 1; rw [← h2, huK, map_one]
          have hu2 : redCP u₂.1 = 1 := by
            have huK : redCycloMod ℓ (p ^ a) (p ^ 1) (Nat.pow_dvd_pow p ha)
                (u₂.1.1 : CycloGaussMod ℓ (p ^ a)) = 1 :=
              congr_arg (fun z : CycloGaussMod.circleGroup ℓ (p ^ 1) => (z.1 : CycloGaussMod ℓ (p ^ 1))) u₂.2
            have hcomp := redCycloMod_comp ℓ (p ^ a) p (p ^ 1) (by rw [pow_one]) (Nat.pow_dvd_pow p ha)
            have h2 := congr_arg (fun f => f (u₂.1.1 : CycloGaussMod ℓ (p ^ a))) hcomp
            dsimp [RingHom.comp_apply] at h2
            apply Subtype.ext; apply Units.ext; change redP _ = 1; rw [← h2, huK, map_one]
          simpa [map_mul, hu1, hu2, hliftC] using this
        subst hv
        exact Prod.ext (Subtype.ext (mul_right_cancel h)) rfl
      · intro g
        let v := redCP g
        let u := g * (liftC v)⁻¹
        have hu_mem : u ∈ K1 := by
          have hp1eq : p ^ 1 = p := pow_one p
          have hredp_u : redP (u.1 : CycloGaussMod ℓ (p ^ a)) = 1 := by
            have : redCP u = 1 := by simp [u, v, map_mul, map_inv, hliftC]
            exact congr_arg (fun z : CycloGaussMod.circleGroup ℓ p => (z.1 : CycloGaussMod ℓ p)) this
          apply Subtype.ext; apply Units.ext
          change redCycloMod ℓ (p ^ a) (p ^ 1) (Nat.pow_dvd_pow p ha) (u.1 : CycloGaussMod ℓ (p ^ a)) = 1
          have hcomp := redCycloMod_comp ℓ (p ^ a) (p ^ 1) p (by rw [pow_one]) hp1
          have h2 := congr_arg (fun f => f (u.1 : CycloGaussMod ℓ (p ^ a))) hcomp
          dsimp [RingHom.comp_apply] at h2
          rw [← h2, hredp_u, map_one]
        exact ⟨⟨⟨u, hu_mem⟩, v⟩, by simp [u]⟩
    exact (Fintype.card_of_bijective hbij).symm.trans (Fintype.card_prod _ _)
  -- Count lifts of regular `v ∈ circleGroup ℓ p` with `Λ_p v = castP y`
  let RegP := Finset.univ.filter fun v : CycloGaussMod.circleGroup ℓ p =>
    (∃ h : RealRingMod ℓ p, Λ_p (⟨0, h⟩ * (v.1 : CycloGaussMod ℓ p)) ≠ 0) ∧
    Λ_p (v.1 : CycloGaussMod ℓ p) = castP y
  let liftC : CycloGaussMod.circleGroup ℓ p → CycloGaussMod.circleGroup ℓ (p ^ a) :=
    fun v => (hredCP_surj v).choose
  have hliftC : ∀ v, redCP (liftC v) = v := fun v => (hredCP_surj v).choose_spec
  have hcount_lifts : Fintype.card K1 * RegP.card ≤
      p ^ (a - 1) * Nat.card {g : CycloGaussMod.circleGroup ℓ (p ^ a) //
        Λ (g.1 : CycloGaussMod ℓ (p ^ a)) = y} := by
    rw [Nat.card_eq_fintype_card,
      Fintype.card_subtype (fun g : CycloGaussMod.circleGroup ℓ (p ^ a) =>
        Λ (g.1 : CycloGaussMod ℓ (p ^ a)) = y)]
    have hdisj_sum : ∑ v ∈ RegP, (Finset.univ.filter fun u : K1 =>
        Λ ((u.1 * liftC v).1 : CycloGaussMod ℓ (p ^ a)) = y).card ≤
      (Finset.univ.filter fun g : CycloGaussMod.circleGroup ℓ (p ^ a) =>
        Λ (g.1 : CycloGaussMod ℓ (p ^ a)) = y).card := by
      have hcard_sigma : (RegP.sigma fun v => Finset.univ.filter fun u : K1 =>
          Λ ((u.1 * liftC v).1 : CycloGaussMod ℓ (p ^ a)) = y).card =
          ∑ v ∈ RegP, (Finset.univ.filter fun u : K1 =>
            Λ ((u.1 * liftC v).1 : CycloGaussMod ℓ (p ^ a)) = y).card := Finset.card_sigma _ _
      rw [← hcard_sigma]
      refine Finset.card_le_card_of_injOn (fun vu => vu.2.1 * liftC vu.1) ?_ ?_
      · intro ⟨v, u⟩ hvu
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hvu ⊢
        exact hvu.2
      · intro ⟨v₁, u₁⟩ _ ⟨v₂, u₂⟩ _ h
        have hu1 : redCP u₁.1 = 1 := by
          have huK : redCycloMod ℓ (p ^ a) (p ^ 1) (Nat.pow_dvd_pow p ha)
              (u₁.1.1 : CycloGaussMod ℓ (p ^ a)) = 1 :=
            congr_arg (fun z : CycloGaussMod.circleGroup ℓ (p ^ 1) => (z.1 : CycloGaussMod ℓ (p ^ 1))) u₁.2
          have hcomp := redCycloMod_comp ℓ (p ^ a) p (p ^ 1) (by rw [pow_one]) (Nat.pow_dvd_pow p ha)
          have h2 := congr_arg (fun f => f (u₁.1.1 : CycloGaussMod ℓ (p ^ a))) hcomp
          dsimp [RingHom.comp_apply] at h2
          apply Subtype.ext; apply Units.ext; change redP _ = 1; rw [← h2, huK, map_one]
        have hu2 : redCP u₂.1 = 1 := by
          have huK : redCycloMod ℓ (p ^ a) (p ^ 1) (Nat.pow_dvd_pow p ha)
              (u₂.1.1 : CycloGaussMod ℓ (p ^ a)) = 1 :=
            congr_arg (fun z : CycloGaussMod.circleGroup ℓ (p ^ 1) => (z.1 : CycloGaussMod ℓ (p ^ 1))) u₂.2
          have hcomp := redCycloMod_comp ℓ (p ^ a) p (p ^ 1) (by rw [pow_one]) (Nat.pow_dvd_pow p ha)
          have h2 := congr_arg (fun f => f (u₂.1.1 : CycloGaussMod ℓ (p ^ a))) hcomp
          dsimp [RingHom.comp_apply] at h2
          apply Subtype.ext; apply Units.ext; change redP _ = 1; rw [← h2, huK, map_one]
        have hv : v₁ = v₂ := by
          have := congr_arg redCP h; simpa [map_mul, hu1, hu2, hliftC] using this
        subst hv
        exact Sigma.ext rfl (heq_of_eq (Subtype.ext (mul_right_cancel h)))
    have hmul_sum : p ^ (a - 1) * ∑ v ∈ RegP, (Finset.univ.filter fun u : K1 =>
        Λ ((u.1 * liftC v).1 : CycloGaussMod ℓ (p ^ a)) = y).card =
        Fintype.card K1 * RegP.card := by
      rw [Finset.mul_sum]
      have hterm : ∀ v ∈ RegP, p ^ (a - 1) * (Finset.univ.filter fun u : K1 =>
          Λ ((u.1 * liftC v).1 : CycloGaussMod ℓ (p ^ a)) = y).card = Fintype.card K1 := by
        intro v hv
        simp only [RegP, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        obtain ⟨h_p, hh_p⟩ := hv.1
        obtain ⟨H, hH⟩ := redRealMod_surjective ℓ (p ^ a) p hp1 h_p
        have hreg : castP (Λ (⟨0, H⟩ * ((liftC v).1 : CycloGaussMod ℓ (p ^ a)))) ≠ 0 := by
          rw [← hΛp_comp, map_mul]
          have h0H : redP ⟨0, H⟩ = ⟨0, h_p⟩ := by apply CycloGaussMod.ext <;> simp [redP, redCycloMod, hH]
          have hlv : redP ((liftC v).1 : CycloGaussMod ℓ (p ^ a)) = (v.1 : CycloGaussMod ℓ p) :=
            congr_arg (fun z : CycloGaussMod.circleGroup ℓ p => (z.1 : CycloGaussMod ℓ p)) (hliftC v)
          rw [h0H, hlv]; exact hh_p
        have hyv : castP (Λ ((liftC v).1 : CycloGaussMod ℓ (p ^ a))) = castP y := by
          rw [← hΛp_comp]
          have hlv : redP ((liftC v).1 : CycloGaussMod ℓ (p ^ a)) = (v.1 : CycloGaussMod ℓ p) :=
            congr_arg (fun z : CycloGaussMod.circleGroup ℓ p => (z.1 : CycloGaussMod ℓ p)) (hliftC v)
          rw [hlv]; exact hv.2
        have hex := hfiber_exact a ha le_rfl (liftC v) H hreg y hyv
        have hcast_id : ZMod.castHom (Nat.pow_dvd_pow p le_rfl) (ZMod (p ^ a)) = RingHom.id _ :=
          RingHom.ext fun z => by
            rw [← ZMod.natCast_zmod_val z, map_natCast, ZMod.natCast_zmod_val]; rfl
        simpa [hcast_id] using hex
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [← hmul_sum]
    exact Nat.mul_le_mul_left _ hdisj_sum
  -- Combine Steps A, B, and `hXp (castP y)`
  have hK1_pos : (0 : ℝ) < Fintype.card K1 := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨1⟩)
  have hpa_pos : (0 : ℝ) < (p ^ (a - 1) : ℕ) := Nat.cast_pos.mpr (pow_pos hp.pos (a - 1))
  have hΩp_pos : (0 : ℝ) < Fintype.card Ω_p := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr hΩpne)
  have hCp_pos : (0 : ℝ) < Nat.card (CycloGaussMod.circleGroup ℓ p) := by
    rw [Nat.card_eq_fintype_card]; exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨1⟩)
  have hRegP_eq : (RegP.card : ℝ) = (Nat.card {g : CycloGaussMod.circleGroup ℓ p //
      (∃ h : RealRingMod ℓ p, Λ_p (⟨0, h⟩ * (g.1 : CycloGaussMod ℓ p)) ≠ 0) ∧
      Λ_p (g.1 : CycloGaussMod ℓ p) = castP y} : ℝ) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hstep1 : (1 - 30 * (p : ℝ) ^ (-(1 / 4 : ℝ))) *
      (((Finset.univ.filter fun pq : Ω × Ω => X pq.1 - X pq.2 = y).card : ℝ) /
        ((Fintype.card Ω : ℝ) ^ 2)) =
      ((1 - 30 * (p : ℝ) ^ (-(1 / 4 : ℝ))) *
        (((Finset.univ.filter fun pq : Ω_p × Ω_p => X_p pq.1 - X_p pq.2 = castP y).card : ℝ) /
          ((Fintype.card Ω_p : ℝ) ^ 2))) / ((p ^ (a - 1) : ℕ) : ℝ) := by
    rw [hX_card]
    have hcardΩ : (Fintype.card Ω : ℝ) = (Fintype.card Ω_p : ℝ) * ((p ^ (a - 1) : ℕ) : ℝ) := by
      simp [Ω, Fintype.card_prod, Fintype.card_fin]
    rw [hcardΩ]; push_cast; field_simp [hpa_pos.ne', hΩp_pos.ne']
  have hstep2 : (RegP.card : ℝ) / (Nat.card (CycloGaussMod.circleGroup ℓ p) : ℝ) /
      ((p ^ (a - 1) : ℕ) : ℝ) ≤
      (Nat.card {g : CycloGaussMod.circleGroup ℓ (p ^ a) //
          Λ (g.1 : CycloGaussMod ℓ (p ^ a)) = y} : ℝ) /
        (Nat.card (CycloGaussMod.circleGroup ℓ (p ^ a)) : ℝ) := by
    rw [hcard_total, Nat.cast_mul]
    rw [div_div, div_le_div_iff₀ (mul_pos hCp_pos hpa_pos) (mul_pos hK1_pos hCp_pos)]
    have hcast : (Fintype.card K1 : ℝ) * (RegP.card : ℝ) ≤
        ((p ^ (a - 1) : ℕ) : ℝ) * (Nat.card {g : CycloGaussMod.circleGroup ℓ (p ^ a) //
          Λ (g.1 : CycloGaussMod ℓ (p ^ a)) = y} : ℝ) := by exact_mod_cast hcount_lifts
    nlinarith only [hcast, hCp_pos]
  rw [hstep1]
  exact le_trans (div_le_div_of_nonneg_right (by rw [hRegP_eq]; exact hXp (castP y)) hpa_pos.le) hstep2

/-! ## Part 6: Binary CRT Reduction and Main Theorem `lem_local` -/

/-- Base case `m = 1` of `lem_local`. -/
private lemma lem_local_one (ℓ : ℕ) (Λ : CycloGaussMod ℓ 1 →+ ZMod 1) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (X : Ω → ZMod 1),
      ∀ y : ZMod 1,
        (∏ p ∈ (1 : ℕ).primeFactors, (1 - 30 * (p : ℝ) ^ (-(1 / 4 : ℝ)))) *
            (((Finset.univ.filter fun pq : Ω × Ω => X pq.1 - X pq.2 = y).card : ℝ) /
              ((Fintype.card Ω : ℝ) ^ 2)) ≤
          ((Nat.card {g : CycloGaussMod.circleGroup ℓ 1 //
              Λ (g.1 : CycloGaussMod ℓ 1) = y} : ℝ) /
            (Nat.card (CycloGaussMod.circleGroup ℓ 1) : ℝ)) := by
  refine ⟨PUnit, inferInstance, ⟨PUnit.unit⟩, fun _ => 0, fun y => ?_⟩
  have hsubR : Subsingleton (RealRingMod ℓ 1) := ⟨fun x y => by
    induction x using AdjoinRoot.induction_on with | ih p =>
    induction y using AdjoinRoot.induction_on with | ih q =>
    have : p = q := by ext i; exact Subsingleton.elim _ _
    rw [this]⟩
  have hsubC : Subsingleton (CycloGaussMod ℓ 1) :=
    ⟨fun x y => by apply CycloGaussMod.ext <;> exact Subsingleton.elim _ _⟩
  have hsubG : Subsingleton (CycloGaussMod.circleGroup ℓ 1) :=
    ⟨fun a b => Subtype.ext (Units.ext (Subsingleton.elim _ _))⟩
  have huniqG : Unique (CycloGaussMod.circleGroup ℓ 1) := uniqueOfSubsingleton 1
  have huniqFib : Unique {g : CycloGaussMod.circleGroup ℓ 1 // Λ (g.1 : CycloGaussMod ℓ 1) = y} :=
    uniqueOfSubsingleton ⟨1, Subsingleton.elim _ _⟩
  have hy0 : y = 0 := Subsingleton.elim _ _
  subst hy0
  simp [Nat.primeFactors_one]

/-- Binary CRT for `RealRingMod ℓ (m₁ * m₂)` when `Nat.Coprime m₁ m₂`. -/
private noncomputable def realRingModCRT (ℓ m₁ m₂ : ℕ) (hℓ3 : 3 ≤ ℓ)
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (hcop : Nat.Coprime m₁ m₂) :
    RealRingMod ℓ (m₁ * m₂) ≃+* RealRingMod ℓ m₁ × RealRingMod ℓ m₂ := by
  have : NeZero m₁ := ⟨by omega⟩
  have : NeZero m₂ := ⟨by omega⟩
  have : NeZero (m₁ * m₂) := ⟨by positivity⟩
  let f : RealRingMod ℓ (m₁ * m₂) →+* RealRingMod ℓ m₁ × RealRingMod ℓ m₂ :=
    RingHom.prod (redRealMod ℓ (m₁ * m₂) m₁ (dvd_mul_right m₁ m₂))
      (redRealMod ℓ (m₁ * m₂) m₂ (dvd_mul_left m₂ m₁))
  have hf_surj : Function.Surjective f := by
    rintro ⟨y₁, y₂⟩
    induction y₁ using AdjoinRoot.induction_on with | ih g₁ =>
    induction y₂ using AdjoinRoot.induction_on with | ih g₂ =>
    let eZ := ZMod.chineseRemainder hcop
    let N : ℕ := max g₁.natDegree g₂.natDegree + 1
    let g : (ZMod (m₁ * m₂))[X] :=
      ∑ n ∈ Finset.range N, Polynomial.monomial n (eZ.symm (g₁.coeff n, g₂.coeff n))
    refine ⟨AdjoinRoot.mk _ g, Prod.ext ?_ ?_⟩
    · change redRealMod ℓ (m₁ * m₂) m₁ (dvd_mul_right m₁ m₂) (AdjoinRoot.mk _ g) = _
      rw [redRealMod_mk]
      congr 1; ext n
      rw [Polynomial.coeff_map]
      have hsum : g.coeff n =
          ∑ k ∈ Finset.range N, (Polynomial.monomial k (eZ.symm (g₁.coeff k, g₂.coeff k))).coeff n :=
        map_sum (Polynomial.lcoeff (ZMod (m₁ * m₂)) n) _ _
      rw [hsum]
      have hmon : ∀ k : ℕ, (Polynomial.monomial k (eZ.symm (g₁.coeff k, g₂.coeff k))).coeff n =
          if k = n then eZ.symm (g₁.coeff k, g₂.coeff k) else 0 := fun _ => by
        rw [Polynomial.coeff_monomial, Finsupp.single_apply]
      simp_rw [hmon]; rw [Finset.sum_ite_eq']
      split_ifs with hn
      · have hfst : ∀ x : ZMod (m₁ * m₂),
            ZMod.castHom (dvd_mul_right m₁ m₂) (ZMod m₁) x = (eZ x).1 := fun x => by
          rw [← ZMod.natCast_zmod_val x, map_natCast, map_natCast]; rfl
        rw [hfst]
        exact congr_arg Prod.fst (eZ.apply_symm_apply (g₁.coeff n, g₂.coeff n))
      · rw [map_zero]
        have hgt : g₁.natDegree < n := by rw [Finset.mem_range] at hn; omega
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt hgt).symm
    · change redRealMod ℓ (m₁ * m₂) m₂ (dvd_mul_left m₂ m₁) (AdjoinRoot.mk _ g) = _
      rw [redRealMod_mk]
      congr 1; ext n
      rw [Polynomial.coeff_map]
      have hsum : g.coeff n =
          ∑ k ∈ Finset.range N, (Polynomial.monomial k (eZ.symm (g₁.coeff k, g₂.coeff k))).coeff n :=
        map_sum (Polynomial.lcoeff (ZMod (m₁ * m₂)) n) _ _
      rw [hsum]
      have hmon : ∀ k : ℕ, (Polynomial.monomial k (eZ.symm (g₁.coeff k, g₂.coeff k))).coeff n =
          if k = n then eZ.symm (g₁.coeff k, g₂.coeff k) else 0 := fun _ => by
        rw [Polynomial.coeff_monomial, Finsupp.single_apply]
      simp_rw [hmon]; rw [Finset.sum_ite_eq']
      split_ifs with hn
      · have hsnd : ∀ x : ZMod (m₁ * m₂),
            ZMod.castHom (dvd_mul_left m₂ m₁) (ZMod m₂) x = (eZ x).2 := fun x => by
          rw [← ZMod.natCast_zmod_val x, map_natCast, map_natCast]; rfl
        rw [hsnd]
        exact congr_arg Prod.snd (eZ.apply_symm_apply (g₁.coeff n, g₂.coeff n))
      · rw [map_zero]
        have hgt : g₂.natDegree < n := by rw [Finset.mem_range] at hn; omega
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt hgt).symm
  have hcard : Nat.card (RealRingMod ℓ (m₁ * m₂)) =
      Nat.card (RealRingMod ℓ m₁ × RealRingMod ℓ m₂) := by
    have hRcard : ∀ n : ℕ, 1 ≤ n → Nat.card (RealRingMod ℓ n) = n ^ ((ℓ - 1) / 2) := fun n hn => by
      have : NeZero n := ⟨by omega⟩
      have hC := CycloGaussMod.natCard_cycloGaussMod ℓ n hℓ3
      have heq : CycloGaussMod ℓ n ≃ RealRingMod ℓ n × RealRingMod ℓ n :=
        { toFun := fun x => (x.re, x.im), invFun := fun p => ⟨p.1, p.2⟩,
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      rw [Nat.card_congr heq, Nat.card_prod, ← sq, two_mul, pow_add, ← sq] at hC
      exact Nat.pow_left_injective (by norm_num : 2 ≠ 0) hC
    rw [Nat.card_prod, hRcard (m₁ * m₂) (Nat.mul_pos hm₁ hm₂), hRcard m₁ hm₁, hRcard m₂ hm₂, mul_pow]
  have := CycloGaussMod.finite_realRingMod ℓ (m₁ * m₂) hℓ3
  have := CycloGaussMod.finite_realRingMod ℓ m₁ hℓ3
  have := CycloGaussMod.finite_realRingMod ℓ m₂ hℓ3
  let _ : Fintype (RealRingMod ℓ (m₁ * m₂)) := Fintype.ofFinite _
  let _ : Fintype (RealRingMod ℓ m₁ × RealRingMod ℓ m₂) := Fintype.ofFinite _
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_surjective_and_card f).mpr
      ⟨hf_surj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]; exact hcard⟩
  exact RingEquiv.ofBijective f hf_bij

/-- Binary CRT induction step: combine coprime moduli `m₁` and `m₂`. -/
private lemma lem_local_mul (ℓ m₁ m₂ : ℕ) (hℓ3 : 3 ≤ ℓ)
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (hcop : Nat.Coprime m₁ m₂)
    (hpos_fac : ∀ p : ℕ, p.Prime → p ∣ m₁ * m₂ → 60 ^ 4 ≤ p)
    (Λ : CycloGaussMod ℓ (m₁ * m₂) →+ ZMod (m₁ * m₂)) (hΛ_surj : Function.Surjective Λ)
    (hsplit : ∀ p : ℕ, p.Prime → p ∣ m₁ * m₂ → (p % ℓ = 1 ∨ p % ℓ = ℓ - 1) →
      ∀ z : GaussianInt, p ∣ (Λ (CycloGaussMod.gaussToRMod ℓ (m₁ * m₂) z)).val)
    (ih₁ : ∀ (Λ₁ : CycloGaussMod ℓ m₁ →+ ZMod m₁), Function.Surjective Λ₁ →
      (∀ p : ℕ, p.Prime → p ∣ m₁ → (p % ℓ = 1 ∨ p % ℓ = ℓ - 1) →
        ∀ z : GaussianInt, p ∣ (Λ₁ (CycloGaussMod.gaussToRMod ℓ m₁ z)).val) →
      ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (X : Ω → ZMod m₁),
        ∀ y : ZMod m₁,
          (∏ p ∈ m₁.primeFactors, (1 - 30 * (p : ℝ) ^ (-(1 / 4 : ℝ)))) *
              (((Finset.univ.filter fun pq : Ω × Ω => X pq.1 - X pq.2 = y).card : ℝ) /
                ((Fintype.card Ω : ℝ) ^ 2)) ≤
            ((Nat.card {g : CycloGaussMod.circleGroup ℓ m₁ //
                Λ₁ (g.1 : CycloGaussMod ℓ m₁) = y} : ℝ) /
              (Nat.card (CycloGaussMod.circleGroup ℓ m₁) : ℝ)))
    (ih₂ : ∀ (Λ₂ : CycloGaussMod ℓ m₂ →+ ZMod m₂), Function.Surjective Λ₂ →
      (∀ p : ℕ, p.Prime → p ∣ m₂ → (p % ℓ = 1 ∨ p % ℓ = ℓ - 1) →
        ∀ z : GaussianInt, p ∣ (Λ₂ (CycloGaussMod.gaussToRMod ℓ m₂ z)).val) →
      ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (X : Ω → ZMod m₂),
        ∀ y : ZMod m₂,
          (∏ p ∈ m₂.primeFactors, (1 - 30 * (p : ℝ) ^ (-(1 / 4 : ℝ)))) *
              (((Finset.univ.filter fun pq : Ω × Ω => X pq.1 - X pq.2 = y).card : ℝ) /
                ((Fintype.card Ω : ℝ) ^ 2)) ≤
            ((Nat.card {g : CycloGaussMod.circleGroup ℓ m₂ //
                Λ₂ (g.1 : CycloGaussMod ℓ m₂) = y} : ℝ) /
              (Nat.card (CycloGaussMod.circleGroup ℓ m₂) : ℝ))) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (X : Ω → ZMod (m₁ * m₂)),
      ∀ y : ZMod (m₁ * m₂),
        (∏ p ∈ (m₁ * m₂).primeFactors, (1 - 30 * (p : ℝ) ^ (-(1 / 4 : ℝ)))) *
            (((Finset.univ.filter fun pq : Ω × Ω => X pq.1 - X pq.2 = y).card : ℝ) /
              ((Fintype.card Ω : ℝ) ^ 2)) ≤
          ((Nat.card {g : CycloGaussMod.circleGroup ℓ (m₁ * m₂) //
              Λ (g.1 : CycloGaussMod ℓ (m₁ * m₂)) = y} : ℝ) /
            (Nat.card (CycloGaussMod.circleGroup ℓ (m₁ * m₂)) : ℝ)) := by
  classical
  have : NeZero m₁ := ⟨by omega⟩
  have : NeZero m₂ := ⟨by omega⟩
  have : NeZero (m₁ * m₂) := ⟨by positivity⟩
  let eZ := ZMod.chineseRemainder hcop
  let eR := realRingModCRT ℓ m₁ m₂ hℓ3 hm₁ hm₂ hcop
  let eC : CycloGaussMod ℓ (m₁ * m₂) ≃+* CycloGaussMod ℓ m₁ × CycloGaussMod ℓ m₂ :=
    { toFun := fun a => (⟨(eR a.re).1, (eR a.im).1⟩, ⟨(eR a.re).2, (eR a.im).2⟩)
      invFun := fun p => ⟨eR.symm (p.1.re, p.2.re), eR.symm (p.1.im, p.2.im)⟩
      left_inv := fun a => by apply CycloGaussMod.ext <;> simp
      right_inv := fun p => Prod.ext (by apply CycloGaussMod.ext <;> simp) (by apply CycloGaussMod.ext <;> simp)
      map_mul' := fun a b => Prod.ext (by apply CycloGaussMod.ext <;> simp) (by apply CycloGaussMod.ext <;> simp)
      map_add' := fun a b => Prod.ext (by apply CycloGaussMod.ext <;> simp) (by apply CycloGaussMod.ext <;> simp) }
  have heC_eq : ∀ a : CycloGaussMod ℓ (m₁ * m₂),
      eC a = (redCycloMod ℓ (m₁ * m₂) m₁ (dvd_mul_right m₁ m₂) a,
              redCycloMod ℓ (m₁ * m₂) m₂ (dvd_mul_left m₂ m₁) a) := fun _ => rfl
  -- Circle group CRT `eG : circleGroup ℓ (m₁ * m₂) ≃* circleGroup ℓ m₁ × circleGroup ℓ m₂`
  let eU : (CycloGaussMod ℓ (m₁ * m₂))ˣ ≃* (CycloGaussMod ℓ m₁)ˣ × (CycloGaussMod ℓ m₂)ˣ :=
    (Units.mapEquiv eC.toMulEquiv).trans MulEquiv.prodUnits
  have heU_ratio : ∀ u : (CycloGaussMod ℓ (m₁ * m₂))ˣ,
      eU (CycloGaussMod.unitRatioHom ℓ (m₁ * m₂) u) =
        (CycloGaussMod.unitRatioHom ℓ m₁ (eU u).1, CycloGaussMod.unitRatioHom ℓ m₂ (eU u).2) := by
    intro u
    have hconj1 : ∀ a, (eC (CycloGaussMod.conjMod ℓ (m₁ * m₂) a)).1 =
        CycloGaussMod.conjMod ℓ m₁ (eC a).1 := fun a => redCycloMod_conj ℓ (m₁ * m₂) m₁ _ a
    have hconj2 : ∀ a, (eC (CycloGaussMod.conjMod ℓ (m₁ * m₂) a)).2 =
        CycloGaussMod.conjMod ℓ m₂ (eC a).2 := fun a => redCycloMod_conj ℓ (m₁ * m₂) m₂ _ a
    apply Prod.ext
    · apply Units.ext
      change (eC ((u : CycloGaussMod ℓ (m₁ * m₂)) *
        ((Units.map (CycloGaussMod.conjMod ℓ (m₁ * m₂)).toMonoidHom u)⁻¹ : (CycloGaussMod ℓ (m₁ * m₂))ˣ))).1 = _
      rw [map_mul]
      have hinv1 : (eU (Units.map (CycloGaussMod.conjMod ℓ (m₁ * m₂)).toMonoidHom u)⁻¹).1 =
          (Units.map (CycloGaussMod.conjMod ℓ m₁).toMonoidHom (eU u).1)⁻¹ := by
        rw [map_inv, Prod.fst_inv]
        congr 1; apply Units.ext; exact hconj1 u
      exact congr_arg ((eC u).1 * ·) (congr_arg Units.val hinv1)
    · apply Units.ext
      change (eC ((u : CycloGaussMod ℓ (m₁ * m₂)) *
        ((Units.map (CycloGaussMod.conjMod ℓ (m₁ * m₂)).toMonoidHom u)⁻¹ : (CycloGaussMod ℓ (m₁ * m₂))ˣ))).2 = _
      rw [map_mul]
      have hinv2 : (eU (Units.map (CycloGaussMod.conjMod ℓ (m₁ * m₂)).toMonoidHom u)⁻¹).2 =
          (Units.map (CycloGaussMod.conjMod ℓ m₂).toMonoidHom (eU u).2)⁻¹ := by
        rw [map_inv, Prod.snd_inv]
        congr 1; apply Units.ext; exact hconj2 u
      exact congr_arg ((eC u).2 * ·) (congr_arg Units.val hinv2)
  have heU_mem : ∀ g : (CycloGaussMod ℓ (m₁ * m₂))ˣ,
      g ∈ CycloGaussMod.circleGroup ℓ (m₁ * m₂) ↔
        (eU g).1 ∈ CycloGaussMod.circleGroup ℓ m₁ ∧ (eU g).2 ∈ CycloGaussMod.circleGroup ℓ m₂ := by
    intro g
    constructor
    · rintro ⟨u, rfl⟩
      rw [heU_ratio]; exact ⟨⟨(eU u).1, rfl⟩, ⟨(eU u).2, rfl⟩⟩
    · rintro ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩
      refine ⟨eU.symm (u₁, u₂), eU.injective ?_⟩
      rw [heU_ratio, eU.apply_symm_apply]
      exact Prod.ext hu₁ hu₂
  let eG : CycloGaussMod.circleGroup ℓ (m₁ * m₂) ≃*
      CycloGaussMod.circleGroup ℓ m₁ × CycloGaussMod.circleGroup ℓ m₂ :=
    { toFun := fun g => (⟨(eU g.1).1, ((heU_mem g.1).mp g.2).1⟩,
                         ⟨(eU g.1).2, ((heU_mem g.1).mp g.2).2⟩)
      invFun := fun p => ⟨eU.symm (p.1.1, p.2.1), (heU_mem _).mpr (by
        rw [eU.apply_symm_apply]; exact ⟨p.1.2, p.2.2⟩)⟩
      left_inv := fun g => Subtype.ext (eU.symm_apply_apply g.1)
      right_inv := fun p => Prod.ext
        (Subtype.ext (congr_arg Prod.fst (eU.apply_symm_apply (p.1.1, p.2.1))))
        (Subtype.ext (congr_arg Prod.snd (eU.apply_symm_apply (p.1.1, p.2.1))))
      map_mul' := fun g₁ g₂ => Prod.ext
        (Subtype.ext (congr_arg Prod.fst (eU.map_mul g₁.1 g₂.1)))
        (Subtype.ext (congr_arg Prod.snd (eU.map_mul g₁.1 g₂.1))) }
  -- Split `Λ` into `(Λ₁, Λ₂)`
  let Λ₁ : CycloGaussMod ℓ m₁ →+ ZMod m₁ :=
    { toFun := fun x₁ => (eZ (Λ (eC.symm (x₁, 0)))).1
      map_zero' := by
        show (eZ (Λ (eC.symm (0 : CycloGaussMod ℓ m₁ × CycloGaussMod ℓ m₂)))).1 = 0
        rw [map_zero, map_zero, map_zero]; rfl
      map_add' := fun a b => by
        have : ((a + b, (0 : CycloGaussMod ℓ m₂)) : CycloGaussMod ℓ m₁ × CycloGaussMod ℓ m₂) =
            (a, 0) + (b, 0) := Prod.ext rfl (add_zero 0).symm
        rw [this, map_add, map_add, map_add]; rfl }
  let Λ₂ : CycloGaussMod ℓ m₂ →+ ZMod m₂ :=
    { toFun := fun x₂ => (eZ (Λ (eC.symm (0, x₂)))).2
      map_zero' := by
        show (eZ (Λ (eC.symm (0 : CycloGaussMod ℓ m₁ × CycloGaussMod ℓ m₂)))).2 = 0
        rw [map_zero, map_zero, map_zero]; rfl
      map_add' := fun a b => by
        have : (((0 : CycloGaussMod ℓ m₁), a + b) : CycloGaussMod ℓ m₁ × CycloGaussMod ℓ m₂) =
            (0, a) + (0, b) := Prod.ext (add_zero 0).symm rfl
        rw [this, map_add, map_add, map_add]; rfl }
  have hcross1 : ∀ x₁ : CycloGaussMod ℓ m₁, (eZ (Λ (eC.symm (x₁, 0)))).2 = 0 := by
    intro x₁
    have hm1_zero : m₁ • x₁ = 0 := by
      rw [nsmul_eq_mul]
      have h0 : (m₁ : CycloGaussMod ℓ m₁) = 0 := by
        apply CycloGaussMod.ext
        · change (m₁ : RealRingMod ℓ m₁) = 0
          rw [← map_natCast (AdjoinRoot.of _), ZMod.natCast_self, map_zero]
        · simp
      rw [h0, zero_mul]
    have hkill : (eZ (Λ (eC.symm (x₁, 0)))).2 * (m₁ : ZMod m₂) = 0 := by
      have h2 : m₁ • ((x₁, (0 : CycloGaussMod ℓ m₂)) : CycloGaussMod ℓ m₁ × CycloGaussMod ℓ m₂) = 0 := by
        apply Prod.ext <;> simp [hm1_zero]
      have h3 := congr_arg (fun p => (eZ (Λ (eC.symm p))).2) h2
      have h4 : (eZ (Λ (eC.symm (m₁ • (x₁, (0 : CycloGaussMod ℓ m₂)))))).2 =
          m₁ • (eZ (Λ (eC.symm (x₁, 0)))).2 := by
        rw [map_nsmul, map_nsmul, map_nsmul]; rfl
      rw [h4, map_zero, map_zero, map_zero] at h3
      rw [nsmul_eq_mul, mul_comm] at h3
      exact h3
    have hu : IsUnit (m₁ : ZMod m₂) := (ZMod.isUnit_iff_coprime m₁ m₂).mpr hcop
    exact hu.mul_left_eq_zero.mp hkill
  have hcross2 : ∀ x₂ : CycloGaussMod ℓ m₂, (eZ (Λ (eC.symm (0, x₂)))).1 = 0 := by
    intro x₂
    have hm2_zero : m₂ • x₂ = 0 := by
      rw [nsmul_eq_mul]
      have h0 : (m₂ : CycloGaussMod ℓ m₂) = 0 := by
        apply CycloGaussMod.ext
        · change (m₂ : RealRingMod ℓ m₂) = 0
          rw [← map_natCast (AdjoinRoot.of _), ZMod.natCast_self, map_zero]
        · simp
      rw [h0, zero_mul]
    have hkill : (eZ (Λ (eC.symm (0, x₂)))).1 * (m₂ : ZMod m₁) = 0 := by
      have h2 : m₂ • (((0 : CycloGaussMod ℓ m₁), x₂) : CycloGaussMod ℓ m₁ × CycloGaussMod ℓ m₂) = 0 := by
        apply Prod.ext <;> simp [hm2_zero]
      have h3 := congr_arg (fun p => (eZ (Λ (eC.symm p))).1) h2
      have h4 : (eZ (Λ (eC.symm (m₂ • ((0 : CycloGaussMod ℓ m₁), x₂))))).1 =
          m₂ • (eZ (Λ (eC.symm (0, x₂)))).1 := by
        rw [map_nsmul, map_nsmul, map_nsmul]; rfl
      rw [h4, map_zero, map_zero, map_zero] at h3
      rw [nsmul_eq_mul, mul_comm] at h3
      exact h3
    have hu : IsUnit (m₂ : ZMod m₁) := (ZMod.isUnit_iff_coprime m₂ m₁).mpr hcop.symm
    exact hu.mul_left_eq_zero.mp hkill
  have hΛ_split : ∀ a : CycloGaussMod ℓ (m₁ * m₂), eZ (Λ a) = (Λ₁ (eC a).1, Λ₂ (eC a).2) := by
    intro a
    have hdecomp : a = eC.symm ((eC a).1, 0) + eC.symm (0, (eC a).2) := by
      apply eC.injective
      rw [map_add, eC.apply_symm_apply, eC.apply_symm_apply]
      apply Prod.ext <;> simp
    conv_lhs => rw [hdecomp]
    rw [map_add, map_add]
    exact Prod.ext (by change Λ₁ (eC a).1 + _ = _; rw [hcross2, add_zero])
      (by change _ + Λ₂ (eC a).2 = _; rw [hcross1, zero_add])
  have hΛ₁_surj : Function.Surjective Λ₁ := fun y₁ => by
    obtain ⟨a, ha⟩ := hΛ_surj (eZ.symm (y₁, 0))
    refine ⟨(eC a).1, ?_⟩
    have := congr_arg Prod.fst (hΛ_split a)
    rw [ha, eZ.apply_symm_apply] at this
    exact this.symm
  have hΛ₂_surj : Function.Surjective Λ₂ := fun y₂ => by
    obtain ⟨a, ha⟩ := hΛ_surj (eZ.symm (0, y₂))
    refine ⟨(eC a).2, ?_⟩
    have := congr_arg Prod.snd (hΛ_split a)
    rw [ha, eZ.apply_symm_apply] at this
    exact this.symm
  have hsplit₁ : ∀ p : ℕ, p.Prime → p ∣ m₁ → (p % ℓ = 1 ∨ p % ℓ = ℓ - 1) →
      ∀ z : GaussianInt, p ∣ (Λ₁ (CycloGaussMod.gaussToRMod ℓ m₁ z)).val := by
    intro p hp hp1 hsp z
    have hdvd := hsplit p hp (dvd_mul_of_dvd_left hp1 m₂) hsp z
    have h1 := congr_arg Prod.fst (hΛ_split (CycloGaussMod.gaussToRMod ℓ (m₁ * m₂) z))
    have hg1 : (eC (CycloGaussMod.gaussToRMod ℓ (m₁ * m₂) z)).1 = CycloGaussMod.gaussToRMod ℓ m₁ z :=
      redCycloMod_gaussToRMod ℓ (m₁ * m₂) m₁ (dvd_mul_right m₁ m₂) z
    rw [hg1] at h1
    dsimp only at h1
    rw [← h1]
    have hcast : (eZ (Λ (CycloGaussMod.gaussToRMod ℓ (m₁ * m₂) z))).1 =
        ZMod.castHom (dvd_mul_right m₁ m₂) (ZMod m₁) (Λ (CycloGaussMod.gaussToRMod ℓ (m₁ * m₂) z)) := by
      rw [← ZMod.natCast_zmod_val (Λ (CycloGaussMod.gaussToRMod ℓ (m₁ * m₂) z)), map_natCast, map_natCast]; rfl
    rw [hcast, ← ZMod.natCast_zmod_val (Λ (CycloGaussMod.gaussToRMod ℓ (m₁ * m₂) z)), map_natCast,
      ZMod.val_natCast]
    exact (Nat.dvd_mod_iff hp1).mpr hdvd
  have hsplit₂ : ∀ p : ℕ, p.Prime → p ∣ m₂ → (p % ℓ = 1 ∨ p % ℓ = ℓ - 1) →
      ∀ z : GaussianInt, p ∣ (Λ₂ (CycloGaussMod.gaussToRMod ℓ m₂ z)).val := by
    intro p hp hp2 hsp z
    have hdvd := hsplit p hp (dvd_mul_of_dvd_right hp2 m₁) hsp z
    have h2 := congr_arg Prod.snd (hΛ_split (CycloGaussMod.gaussToRMod ℓ (m₁ * m₂) z))
    have hg2 : (eC (CycloGaussMod.gaussToRMod ℓ (m₁ * m₂) z)).2 = CycloGaussMod.gaussToRMod ℓ m₂ z :=
      redCycloMod_gaussToRMod ℓ (m₁ * m₂) m₂ (dvd_mul_left m₂ m₁) z
    rw [hg2] at h2
    dsimp only at h2
    rw [← h2]
    have hcast : (eZ (Λ (CycloGaussMod.gaussToRMod ℓ (m₁ * m₂) z))).2 =
        ZMod.castHom (dvd_mul_left m₂ m₁) (ZMod m₂) (Λ (CycloGaussMod.gaussToRMod ℓ (m₁ * m₂) z)) := by
      rw [← ZMod.natCast_zmod_val (Λ (CycloGaussMod.gaussToRMod ℓ (m₁ * m₂) z)), map_natCast, map_natCast]; rfl
    rw [hcast, ← ZMod.natCast_zmod_val (Λ (CycloGaussMod.gaussToRMod ℓ (m₁ * m₂) z)), map_natCast,
      ZMod.val_natCast]
    exact (Nat.dvd_mod_iff hp2).mpr hdvd
  obtain ⟨Ω₁, hΩ₁F, hΩ₁ne, X₁, hX₁⟩ := ih₁ Λ₁ hΛ₁_surj hsplit₁
  obtain ⟨Ω₂, hΩ₂F, hΩ₂ne, X₂, hX₂⟩ := ih₂ Λ₂ hΛ₂_surj hsplit₂
  refine ⟨Ω₁ × Ω₂, inferInstance, ⟨⟨Classical.arbitrary Ω₁, Classical.arbitrary Ω₂⟩⟩,
    fun ω => eZ.symm (X₁ ω.1, X₂ ω.2), fun y => ?_⟩
  -- Factor all three sides across `m₁` and `m₂`
  have hpf_union : (m₁ * m₂).primeFactors = m₁.primeFactors ∪ m₂.primeFactors :=
    Nat.primeFactors_mul (by omega) (by omega)
  have hpf_disj : Disjoint m₁.primeFactors m₂.primeFactors := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := Nat.dvd_of_mem_primeFactors hp1
    have h2 := Nat.dvd_of_mem_primeFactors hp2
    have hp := Nat.prime_of_mem_primeFactors hp1
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h1 h2)
  have hprod_fac : (∏ p ∈ (m₁ * m₂).primeFactors, (1 - 30 * (p : ℝ) ^ (-(1 / 4 : ℝ)))) =
      (∏ p ∈ m₁.primeFactors, (1 - 30 * (p : ℝ) ^ (-(1 / 4 : ℝ)))) *
      (∏ p ∈ m₂.primeFactors, (1 - 30 * (p : ℝ) ^ (-(1 / 4 : ℝ)))) := by
    rw [hpf_union, Finset.prod_union hpf_disj]
  have hfac_nn : ∀ (k : ℕ), k ∣ m₁ * m₂ →
      0 ≤ ∏ p ∈ k.primeFactors, (1 - 30 * (p : ℝ) ^ (-(1 / 4 : ℝ))) := fun k hk => by
    refine Finset.prod_nonneg fun p hp => ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpk := Nat.dvd_of_mem_primeFactors hp
    have hp60 : (60 : ℝ) ^ 4 ≤ (p : ℝ) := by
      exact_mod_cast hpos_fac p hpp (dvd_trans hpk hk)
    have hrpow : (p : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (60 : ℝ)⁻¹ := by
      have h1 : (p : ℝ) ^ (-(1 / 4 : ℝ)) ≤ ((60 : ℝ) ^ (4 : ℕ)) ^ (-(1 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hp60 (by norm_num)
      have h2 : ((60 : ℝ) ^ (4 : ℕ)) ^ (-(1 / 4 : ℝ)) = (60 : ℝ)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num [Real.rpow_neg_one]
      linarith
    linarith
  have hX_prod : (Finset.univ.filter fun pq : (Ω₁ × Ω₂) × (Ω₁ × Ω₂) =>
        eZ.symm (X₁ pq.1.1, X₂ pq.1.2) - eZ.symm (X₁ pq.2.1, X₂ pq.2.2) = y).card =
      (Finset.univ.filter fun pq : Ω₁ × Ω₁ => X₁ pq.1 - X₁ pq.2 = (eZ y).1).card *
      (Finset.univ.filter fun pq : Ω₂ × Ω₂ => X₂ pq.1 - X₂ pq.2 = (eZ y).2).card := by
    rw [← Finset.card_product]
    refine Finset.card_bij (fun pq _ => ((pq.1.1, pq.2.1), (pq.1.2, pq.2.2))) ?_ ?_ ?_
    · intro pq hpq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hpq ⊢
      have heq := congr_arg eZ hpq
      rw [map_sub, eZ.apply_symm_apply, eZ.apply_symm_apply] at heq
      exact ⟨congr_arg Prod.fst heq, congr_arg Prod.snd heq⟩
    · intro a _ b _ h
      exact Prod.ext
        (Prod.ext (congr_arg (fun t => t.1.1) h) (congr_arg (fun t => t.2.1) h))
        (Prod.ext (congr_arg (fun t => t.1.2) h) (congr_arg (fun t => t.2.2) h))
    · intro ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ hmem
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      refine ⟨((a₁, a₂), (b₁, b₂)), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      apply eZ.injective
      rw [map_sub, eZ.apply_symm_apply, eZ.apply_symm_apply]
      exact Prod.ext hmem.1 hmem.2
  have hG_den : Nat.card (CycloGaussMod.circleGroup ℓ (m₁ * m₂)) =
      Nat.card (CycloGaussMod.circleGroup ℓ m₁) * Nat.card (CycloGaussMod.circleGroup ℓ m₂) := by
    rw [Nat.card_congr eG.toEquiv, Nat.card_prod]
  have hG_num : Nat.card {g : CycloGaussMod.circleGroup ℓ (m₁ * m₂) //
        Λ (g.1 : CycloGaussMod ℓ (m₁ * m₂)) = y} =
      Nat.card {g : CycloGaussMod.circleGroup ℓ m₁ // Λ₁ (g.1 : CycloGaussMod ℓ m₁) = (eZ y).1} *
      Nat.card {g : CycloGaussMod.circleGroup ℓ m₂ // Λ₂ (g.1 : CycloGaussMod ℓ m₂) = (eZ y).2} := by
    rw [← Nat.card_prod]
    refine Nat.card_congr
      { toFun := fun ⟨g, hg⟩ =>
          (⟨(eG g).1, by
            have := congr_arg Prod.fst (hΛ_split (g.1 : CycloGaussMod ℓ (m₁ * m₂)))
            rw [hg] at this; exact this.symm⟩,
           ⟨(eG g).2, by
            have := congr_arg Prod.snd (hΛ_split (g.1 : CycloGaussMod ℓ (m₁ * m₂)))
            rw [hg] at this; exact this.symm⟩)
        invFun := fun ⟨⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩⟩ =>
          ⟨eG.symm (g₁, g₂), by
            apply eZ.injective
            rw [hΛ_split]
            have h1 : (eC ((eG.symm (g₁, g₂)).1 : CycloGaussMod ℓ (m₁ * m₂))).1 =
                (g₁.1 : CycloGaussMod ℓ m₁) := by
              have := congr_arg (fun p => (p.1.1 : CycloGaussMod ℓ m₁)) (eG.apply_symm_apply (g₁, g₂))
              exact this
            have h2 : (eC ((eG.symm (g₁, g₂)).1 : CycloGaussMod ℓ (m₁ * m₂))).2 =
                (g₂.1 : CycloGaussMod ℓ m₂) := by
              have := congr_arg (fun p => (p.2.1 : CycloGaussMod ℓ m₂)) (eG.apply_symm_apply (g₁, g₂))
              exact this
            rw [h1, h2]
            exact Prod.ext hg₁ hg₂⟩
        left_inv := fun ⟨g, _⟩ => Subtype.ext (eG.symm_apply_apply g)
        right_inv := fun ⟨⟨g₁, _⟩, ⟨g₂, _⟩⟩ => Prod.ext
          (Subtype.ext (congr_arg Prod.fst (eG.apply_symm_apply (g₁, g₂))))
          (Subtype.ext (congr_arg Prod.snd (eG.apply_symm_apply (g₁, g₂)))) }
  rw [hprod_fac, hX_prod, hG_den, hG_num, Fintype.card_prod]
  push_cast
  have h1 := hX₁ (eZ y).1
  have h2 := hX₂ (eZ y).2
  have hmul := mul_le_mul h1 h2
    (mul_nonneg (hfac_nn m₂ (dvd_mul_left m₂ m₁)) (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  calc _ = ((∏ p ∈ m₁.primeFactors, (1 - 30 * (p : ℝ) ^ (-(1 / 4 : ℝ)))) *
            (((Finset.univ.filter fun pq : Ω₁ × Ω₁ => X₁ pq.1 - X₁ pq.2 = (eZ y).1).card : ℝ) /
              ((Fintype.card Ω₁ : ℝ) ^ 2))) *
          ((∏ p ∈ m₂.primeFactors, (1 - 30 * (p : ℝ) ^ (-(1 / 4 : ℝ)))) *
            (((Finset.univ.filter fun pq : Ω₂ × Ω₂ => X₂ pq.1 - X₂ pq.2 = (eZ y).2).card : ℝ) /
              ((Fintype.card Ω₂ : ℝ) ^ 2))) := by ring
    _ ≤ ((Nat.card {g : CycloGaussMod.circleGroup ℓ m₁ //
            Λ₁ (g.1 : CycloGaussMod ℓ m₁) = (eZ y).1} : ℝ) /
          (Nat.card (CycloGaussMod.circleGroup ℓ m₁) : ℝ)) *
        ((Nat.card {g : CycloGaussMod.circleGroup ℓ m₂ //
            Λ₂ (g.1 : CycloGaussMod ℓ m₂) = (eZ y).2} : ℝ) /
          (Nat.card (CycloGaussMod.circleGroup ℓ m₂) : ℝ)) := hmul
    _ = _ := by ring

/-- Main local theorem (Lemma `lem:local`, Section 4 of Korsky 2026). -/
theorem lem_local :
    ∃ (C_loc : ℝ) (p₀ : ℕ), 0 < C_loc ∧ 10 ≤ p₀ ∧
      ∀ (ℓ m : ℕ), ℓ.Prime → ℓ % 12 = 11 → 1 ≤ m →
        (∀ p : ℕ, p.Prime → p ∣ m → max p₀ (2 * ℓ + 1) ≤ p) →
        ∀ (Λ : CycloGaussMod ℓ m →+ ZMod m),
          Function.Surjective Λ →
          (∀ p : ℕ, p.Prime → p ∣ m → (p % ℓ = 1 ∨ p % ℓ = ℓ - 1) →
            ∀ z : GaussianInt, (p : ℕ) ∣ (Λ (CycloGaussMod.gaussToRMod ℓ m z)).val) →
          ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (X : Ω → ZMod m),
            ∀ y : ZMod m,
              (∏ p ∈ m.primeFactors, (1 - C_loc * (p : ℝ) ^ (-(1 / 4 : ℝ)))) *
                  (((Finset.univ.filter fun pq : Ω × Ω => X pq.1 - X pq.2 = y).card : ℝ) /
                    ((Fintype.card Ω : ℝ) ^ 2)) ≤
                ((Nat.card {g : CycloGaussMod.circleGroup ℓ m //
                    Λ (g.1 : CycloGaussMod ℓ m) = y} : ℝ) /
                  (Nat.card (CycloGaussMod.circleGroup ℓ m) : ℝ)) := by
  refine ⟨30, 60 ^ 4, by norm_num, by norm_num, ?_⟩
  intro ℓ m hℓ hℓ12 hm hprimes Λ hΛ_surj hsplit
  have hℓ3 : 3 ≤ ℓ := by omega
  -- Strong induction on `n = m.primeFactors.card`
  suffices h : ∀ (n m : ℕ), m.primeFactors.card ≤ n → 1 ≤ m →
      (∀ p : ℕ, p.Prime → p ∣ m → max (60 ^ 4) (2 * ℓ + 1) ≤ p) →
      ∀ (Λ : CycloGaussMod ℓ m →+ ZMod m),
        Function.Surjective Λ →
        (∀ p : ℕ, p.Prime → p ∣ m → (p % ℓ = 1 ∨ p % ℓ = ℓ - 1) →
          ∀ z : GaussianInt, p ∣ (Λ (CycloGaussMod.gaussToRMod ℓ m z)).val) →
        ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (X : Ω → ZMod m),
          ∀ y : ZMod m,
            (∏ p ∈ m.primeFactors, (1 - 30 * (p : ℝ) ^ (-(1 / 4 : ℝ)))) *
                (((Finset.univ.filter fun pq : Ω × Ω => X pq.1 - X pq.2 = y).card : ℝ) /
                  ((Fintype.card Ω : ℝ) ^ 2)) ≤
              ((Nat.card {g : CycloGaussMod.circleGroup ℓ m //
                  Λ (g.1 : CycloGaussMod ℓ m) = y} : ℝ) /
                (Nat.card (CycloGaussMod.circleGroup ℓ m) : ℝ)) by
    exact h m.primeFactors.card m le_rfl hm hprimes Λ hΛ_surj hsplit
  intro n
  induction n with
  | zero =>
    intro m hcard hm _ Λ _ _
    have hm1 : m = 1 := by
      by_contra hne
      obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hne
      have hmem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpm, by omega⟩
      have := Finset.card_pos.mpr ⟨p, hmem⟩
      omega
    subst hm1
    exact lem_local_one ℓ Λ
  | succ k ih =>
    intro m hcard hm hprimes Λ hΛ_surj hsplit
    by_cases hm1 : m = 1
    · subst hm1; exact lem_local_one ℓ Λ
    · obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
      have : Fact p.Prime := ⟨hp⟩
      let a : ℕ := m.factorization p
      have ha_pos : 1 ≤ a := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
        (by rw [Nat.support_factorization]; exact Nat.mem_primeFactors.mpr ⟨hp, hpm, by omega⟩))
      obtain ⟨m₂, hm_eq⟩ := Nat.ordProj_dvd m p
      have hm₁_pos : 1 ≤ p ^ a := one_le_pow₀ hp.one_le
      have hm₂_pos : 1 ≤ m₂ := by
        rcases Nat.eq_zero_or_pos m₂ with h0 | hpos
        · rw [h0, mul_zero] at hm_eq; omega
        · exact hpos
      have hcop : Nat.Coprime (p ^ a) m₂ := by
        refine Nat.Coprime.pow_left a (hp.coprime_iff_not_dvd.mpr fun hpm₂ => ?_)
        have hpa1 : p ^ (a + 1) ∣ m := by
          rw [hm_eq, pow_succ]
          exact mul_dvd_mul_left (p ^ a) hpm₂
        have hle : a + 1 ≤ m.factorization p := (hp.pow_dvd_iff_le_factorization (by omega)).mp hpa1
        omega
      have hm₂_card : m₂.primeFactors.card ≤ k := by
        have hp_mem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpm, by omega⟩
        have hsub : m₂.primeFactors ⊆ m.primeFactors.erase p := by
          intro q hq
          have hqp := Nat.prime_of_mem_primeFactors hq
          have hqd := Nat.dvd_of_mem_primeFactors hq
          refine Finset.mem_erase.mpr ⟨fun hEq => ?_,
            Nat.mem_primeFactors.mpr ⟨hqp, dvd_trans hqd ⟨p ^ a, by rw [hm_eq, mul_comm]⟩, by omega⟩⟩
          subst hEq
          exact hqp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_pow_self q (by omega)) hqd)
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hp_mem] at hle
        omega
      have hp_ge := hprimes p hp hpm
      have hp0 : 60 ^ 4 ≤ p := le_trans (le_max_left _ _) hp_ge
      have hpℓ : 2 * ℓ + 1 ≤ p := le_trans (le_max_right _ _) hp_ge
      have hprimes' : ∀ q : ℕ, q.Prime → q ∣ p ^ a * m₂ → max (60 ^ 4) (2 * ℓ + 1) ≤ q := by
        rwa [← hm_eq]
      revert Λ hΛ_surj hsplit
      rw [hm_eq]
      intro Λ hΛ_surj hsplit
      refine lem_local_mul ℓ (p ^ a) m₂ hℓ3 hm₁_pos hm₂_pos hcop
        (fun q hq hqm => le_trans (le_max_left _ _) (hprimes' q hq hqm))
        Λ hΛ_surj hsplit ?_ ?_
      · intro Λ₁ hΛ₁_surj hsplit₁
        have hpf1 : (p ^ a).primeFactors = {p} := Nat.primeFactors_pow p (Nat.ne_of_gt ha_pos) ▸ hp.primeFactors
        have hres := lem_local_prime_pow ℓ p a hℓ hℓ12 hp0 hpℓ ha_pos Λ₁ hΛ₁_surj
          (fun hsp z => hsplit₁ p hp (dvd_pow_self p (Nat.ne_of_gt ha_pos)) hsp z)
        rcases hres with ⟨Ω, hΩF, hΩne, X, hX⟩
        refine ⟨Ω, hΩF, hΩne, X, fun y => ?_⟩
        rw [hpf1, Finset.prod_singleton]
        exact hX y
      · intro Λ₂ hΛ₂_surj hsplit₂
        exact ih m₂ hm₂_card hm₂_pos
          (fun q hq hq2 => hprimes' q hq (dvd_mul_of_dvd_right hq2 (p ^ a)))
          Λ₂ hΛ₂_surj hsplit₂

end PyjamaUpper
