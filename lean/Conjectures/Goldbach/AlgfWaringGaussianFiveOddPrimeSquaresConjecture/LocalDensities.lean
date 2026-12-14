import Conjectures.Goldbach.AlgfWaringGaussianFiveOddPrimeSquaresConjecture.Residues
import Conjectures.Goldbach.AlgfWaringGaussianFiveOddPrimeSquaresConjecture.FiniteFourier
import Conjectures.Goldbach.AlgfWaringGaussianFiveOddPrimeSquaresConjecture.Foundations

section

/-!
# Positivity and reality of the unprimitive complete sum

Grouping all rational characters with denominator dividing a fixed nonzero
Gaussian integer makes orthogonality apply without a Möbius inversion.
-/

namespace GaussianFive
open Finset
open scoped Classical
noncomputable section

def localSolutions (z q : GaussianInt) [NeZero q] : Finset (Fin 5 → (Residue q)ˣ) :=
  Finset.univ.filter fun u => (∑ j, (u j : Residue q)^2) = proj q z

theorem localSolutions_nonempty {z : GaussianInt} (hz : Admissible z)
    (q : GaussianInt) [NeZero q] : (localSolutions z q).Nonempty := by
  obtain ⟨r, hr, he⟩ := localRep hz q (NeZero.ne q)
  let u : Fin 5 → (Residue q)ˣ := fun j => (isUnit_proj_iff.mpr (hr j)).unit
  refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  have h := (proj_eq_iff.mpr he).symm
  rw [map_sum] at h
  simpa only [map_pow, u, IsUnit.unit_spec] using h

private theorem sum_to_product {R : Type*} [CommRing R] (ψ : AddChar R ℂ)
    (a : R) (f : Fin 5 → R) :
    (∏ j, ψ (a * f j)) = ψ (a * ∑ j, f j) := by
  simp [Fin.prod_univ_succ, Fin.sum_univ_succ, mul_add, AddChar.map_add_eq_mul]

theorem singularTerm_multiple (z q : GaussianInt) [NeZero q] (a : Residue q) :
    singularTerm z q a * (unitCount q : ℂ)^5 =
      ∑ u : Fin 5 → (Residue q)ˣ,
        resPhase q (a * ((∑ j, (u j : Residue q)^2) - proj q z)) := by
  unfold singularTerm gaussMean
  rw [div_pow, mul_right_comm, div_mul_cancel₀ _ (pow_ne_zero _ (unitCount_ne_zero q))]
  unfold unitGauss
  rw [Fintype.sum_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro u _
  rw [sum_to_product (resPhase q) a (fun j => (u j : Residue q)^2),
    ← AddChar.map_add_eq_mul, ← mul_add, map_neg, sub_eq_add_neg]

theorem allCoeff_multiple (z q : GaussianInt) [NeZero q] :
    allCoeff z q * (unitCount q : ℂ)^5 =
      ((localSolutions z q).card : ℂ) * (q.norm.natAbs : ℂ) := by
  rw [allCoeff, Finset.sum_mul]
  simp_rw [singularTerm_multiple]
  rw [Finset.sum_comm]
  have aux (a : Residue q) :
      (∑ x : Residue q, resPhase q (x*a)) =
        if a = 0 then (q.norm.natAbs : ℂ) else 0 := by
    simp_rw [fun x : Residue q => mul_comm x a]
    exact sum_resPhase_mul q a
  simp_rw [aux]
  simp [sub_eq_zero, localSolutions, ← Finset.sum_filter]

theorem allCoeff_eq (z q : GaussianInt) [NeZero q] :
    allCoeff z q = ((localSolutions z q).card : ℂ) * q.norm.natAbs / (unitCount q : ℂ)^5 :=
  (eq_div_iff (pow_ne_zero _ (unitCount_ne_zero q))).mpr (allCoeff_multiple z q)

theorem allCoeff_pos {z : GaussianInt} (hz : Admissible z)
    (q : GaussianInt) [NeZero q] : 0 < (allCoeff z q).re := by
  have h₁ : 0 < (localSolutions z q).card := Finset.card_pos.mpr (localSolutions_nonempty hz q)
  have h₂ : 0 < q.norm.natAbs := by rw [← card_residue]; exact Fintype.card_pos
  have h₃ := unitCount_pos q
  rw [allCoeff_eq, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
    ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_pow, ← Complex.ofReal_div,
    Complex.ofReal_re]
  positivity

theorem allCoeff_real (z q : GaussianInt) [NeZero q] : (allCoeff z q).im = 0 := by
  rw [allCoeff_eq, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
    ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_pow, ← Complex.ofReal_div,
    Complex.ofReal_im]

theorem allCoeff_one (z : GaussianInt) : allCoeff z 1 = 1 := by
  have hs : ∀ x : Residue 1, x = 0 := by
    intro x
    obtain ⟨y,rfl⟩ := proj_surjective 1 x
    exact proj_zero_iff.mpr (one_dvd _)
  let : Subsingleton (Residue 1) := ⟨fun a b => (hs a).trans (hs b).symm⟩
  letI : Unique (Residue 1) := { default := 0, uniq := hs }
  rw [allCoeff, Fintype.sum_unique]
  exact (congrArg (singularTerm z 1) (hs _)).trans (singularTerm_zero z 1)

theorem primCoeff_prime_eq (z : GaussianInt) {p : GaussianInt} [NeZero p] (hp : Prime p) :
    primCoeff z p + 1 = allCoeff z p := by
  simpa only [primCoeff, allCoeff, singularTerm_zero] using sum_units_prime hp (singularTerm z p)

end
end GaussianFive

end

section

/-!
# Inflation of additive characters and reduction of unit averages
-/

namespace GaussianFive
open Finset
open scoped Classical
noncomputable section

/-- A surjection of finite groups preserves averages. -/
private theorem average_surjective {G H : Type*} [Group G] [Group H]
    [Fintype G] [Fintype H] (ρ : G →* H) (hρ : Function.Surjective ρ) (w : H → ℂ) :
    (∑ x : G, w (ρ x)) / Fintype.card G = (∑ y : H, w y) / Fintype.card H := by
  rw [div_eq_div_iff (by exact_mod_cast Fintype.card_ne_zero)
    (by exact_mod_cast Fintype.card_ne_zero)]
  have row (y : H) : (∑ x : G, w (y * ρ x)) = ∑ x : G, w (ρ x) := by
    obtain ⟨a,rfl⟩ := hρ y
    simp_rw [← map_mul]
    exact Equiv.sum_comp (Equiv.mulLeft a) (fun x => w (ρ x))
  have col (x : G) : (∑ y : H, w (y * ρ x)) = ∑ y : H, w y :=
    Equiv.sum_comp (Equiv.mulRight (ρ x)) w
  calc
    _ = ∑ y : H, ∑ x : G, w (y * ρ x) := by simp only [row, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_comm]
    _ = _ := by rw [Finset.sum_comm]; simp only [col, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_comm]

def reduce {q d : GaussianInt} (h : d ∣ q) : Residue q →+* Residue d :=
  Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr h)

@[simp] theorem reduce_proj {q d : GaussianInt} (h : d ∣ q) (x : GaussianInt) :
    reduce h (proj q x) = proj d x := Ideal.Quotient.factor_mk _ _

def unitReduce {q d : GaussianInt} (h : d ∣ q) : (Residue q)ˣ →* (Residue d)ˣ :=
  Units.map (reduce h).toMonoidHom

@[simp] theorem unitReduce_val {q d : GaussianInt} (h : d ∣ q) (u : (Residue q)ˣ) :
    (unitReduce h u : Residue d) = reduce h u := rfl

theorem unitReduce_surjective {q d : GaussianInt} (h : d ∣ q)
    (hc : ∀ x : GaussianInt, IsCoprime x d → IsCoprime x q) :
    Function.Surjective (unitReduce h) := by
  intro u
  have hh := isUnit_proj_iff.mpr (hc _ (coprime_liftRep d u))
  refine ⟨hh.unit, Units.ext ?_⟩
  rw [unitReduce_val, IsUnit.unit_spec, reduce_proj, proj_liftRep]

def inflate {q d t : GaussianInt} (_h : q = d*t) (a : Residue d) : Residue q :=
  proj q (liftRep d a * t)

theorem inflate_proj {q d t : GaussianInt} (h : q = d*t) (r : GaussianInt) :
    inflate h (proj d r) = proj q (r*t) := by
  rw [inflate, proj_eq_iff, ← sub_mul]
  exact h.symm ▸ mul_dvd_mul (proj_eq_iff.mp (proj_liftRep d (proj d r))) (dvd_refl _)

theorem inflate_injective {q d t : GaussianInt} [NeZero q] (h : q = d*t) :
    Function.Injective (inflate h) := by
  intro x y hxy
  have ht : t ≠ 0 := right_ne_zero_of_mul (h ▸ NeZero.ne q)
  rw [inflate, inflate, proj_eq_iff, ← sub_mul, h, mul_dvd_mul_iff_right ht,
    ← proj_eq_iff, proj_liftRep, proj_liftRep] at hxy
  exact hxy

theorem resPhase_inflate {q d t : GaussianInt} [NeZero q] [NeZero d] (h : q = d*t)
    (a : Residue d) (x : Residue q) :
    resPhase q (inflate h a * x) = resPhase d (a * reduce (show d ∣ q from ⟨t,h⟩) x) := by
  obtain ⟨b,rfl⟩ := proj_surjective q x
  obtain ⟨c,rfl⟩ := proj_surjective d a
  rw [inflate_proj, reduce_proj, resPhase_mul_proj, resPhase_mul_proj]
  have ht : t ≠ 0 := right_ne_zero_of_mul (h ▸ NeZero.ne q)
  rw [GaussianInt.toComplex_mul, h, GaussianInt.toComplex_mul,
    mul_div_mul_right _ _ (gaussian_cast_ne_zero ht)]

theorem gaussMean_inflate {q d t : GaussianInt} [NeZero q] [NeZero d] (h : q = d*t)
    (hc : ∀ x : GaussianInt, IsCoprime x d → IsCoprime x q) (a : Residue d) :
    gaussMean q (inflate h a) = gaussMean d a := by
  have hdiv : d ∣ q := ⟨t,h⟩
  have he := average_surjective (unitReduce hdiv) (unitReduce_surjective hdiv hc)
    (fun u => resPhase d (a * u.val^2))
  simp only [gaussMean, unitGauss, resPhase_inflate, map_pow]
  simpa only [unitReduce_val, card_units] using he

theorem singularTerm_inflate (z : GaussianInt) {q d t : GaussianInt}
    [NeZero q] [NeZero d] (h : q = d*t)
    (hc : ∀ x : GaussianInt, IsCoprime x d → IsCoprime x q) (a : Residue d) :
    singularTerm z q (inflate h a) = singularTerm z d a := by
  rw [singularTerm, singularTerm, gaussMean_inflate h hc, resPhase_inflate, reduce_proj]

theorem primCoeff_prime_step (z : GaussianInt) {p : GaussianInt} [NeZero p] (hp : Prime p)
    (k : ℕ) :
    primCoeff z (p^(k+2)) + allCoeff z (p^(k+1)) = allCoeff z (p^(k+2)) := by
  have eq : p^(k+2) = p^(k+1)*p := pow_succ _ _
  have hc (x : GaussianInt) (hx : IsCoprime x (p^(k+1))) : IsCoprime x (p^(k+2)) :=
    ((IsCoprime.pow_right_iff (Nat.succ_pos k)).mp hx).pow_right
  have hnu (x : GaussianInt) : ¬IsUnit (proj (p^(k+2)) x) ↔ p ∣ x := by
    rw [isUnit_proj_iff, IsCoprime.pow_right_iff (Nat.succ_pos (k+1)),
      isCoprime_comm, hp.irreducible.coprime_iff_not_dvd, not_not]
  rw [primCoeff, sum_units_eq_sum_ite, ← Finset.sum_filter, allCoeff, allCoeff,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ IsUnit (singularTerm z (p^(k+2)))]
  congr 1
  apply Finset.sum_bij (fun a _ => inflate eq a)
  · intro a _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hnu _).mpr (dvd_mul_left p _)⟩
  · exact fun _ _ _ _ h => inflate_injective eq h
  · intro x hx
    have hn := (Finset.mem_filter.mp hx).2
    obtain ⟨r, rfl⟩ := proj_surjective (p^(k+2)) x
    obtain ⟨s, rfl⟩ := (hnu r).mp hn
    exact ⟨proj (p^(k+1)) s, Finset.mem_univ _, by rw [inflate_proj, mul_comm s p]⟩
  · intro a _
    exact (singularTerm_inflate z eq hc a).symm

end
end GaussianFive

end

section

/-!
# Chinese remaindering and multiplicativity of the primitive coefficients
-/

namespace GaussianFive
open Finset
open scoped Classical
noncomputable section

section

variable {q d : GaussianInt}

def pairUnits (q d : GaussianInt) (u : (Residue (q*d))ˣ) :
    (Residue q)ˣ × (Residue d)ˣ :=
  (unitReduce (dvd_mul_right q d) u, unitReduce (dvd_mul_left d q) u)

theorem pairUnits_injective (hc : IsCoprime q d) : Function.Injective (pairUnits q d) := by
  intro u v h
  apply Units.ext
  have hq := congrArg (fun t : (Residue q)ˣ × (Residue d)ˣ => t.1.val) h
  have hd := congrArg (fun t : (Residue q)ˣ × (Residue d)ˣ => t.2.val) h
  simp only [pairUnits, unitReduce_val] at hq hd
  obtain ⟨x,hx⟩ := proj_surjective (q*d) u.val
  obtain ⟨y,hy⟩ := proj_surjective (q*d) v.val
  rw [← hx, ← hy, reduce_proj, reduce_proj, proj_eq_iff] at hq hd
  rw [← hx, ← hy, proj_eq_iff]
  exact hc.mul_dvd hq hd

theorem pairUnits_surjective (hc : IsCoprime q d) : Function.Surjective (pairUnits q d) := by
  rintro ⟨u,v⟩
  obtain ⟨k,l,hkl⟩ := hc
  let t := liftRep q u * l * d + liftRep d v * k * q
  have hq : proj q t = u := by
    rw [← proj_liftRep q u, proj_eq_iff]
    refine ⟨k * (liftRep d v - liftRep q u), ?_⟩
    dsimp only [t]
    linear_combination liftRep q u * hkl
  have hd : proj d t = v := by
    rw [← proj_liftRep d v, proj_eq_iff]
    refine ⟨l * (liftRep q u - liftRep d v), ?_⟩
    dsimp only [t]
    linear_combination liftRep d v * hkl
  have h₁ : IsCoprime t q := isUnit_proj_iff.mp (by rw [hq]; exact u.isUnit)
  have h₂ : IsCoprime t d := isUnit_proj_iff.mp (by rw [hd]; exact v.isUnit)
  have h₃ := isUnit_proj_iff.mpr (h₁.mul_right h₂)
  refine ⟨h₃.unit, Prod.ext (Units.ext ?_) (Units.ext ?_)⟩
  · simp only [pairUnits, unitReduce_val, IsUnit.unit_spec, reduce_proj, hq]
  · simp only [pairUnits, unitReduce_val, IsUnit.unit_spec, reduce_proj, hd]

def crtUnits (hc : IsCoprime q d) :
    (Residue (q*d))ˣ ≃ (Residue q)ˣ × (Residue d)ˣ :=
  Equiv.ofBijective (pairUnits q d) ⟨pairUnits_injective hc, pairUnits_surjective hc⟩

theorem unitCount_mul (hc : IsCoprime q d) :
    unitCount (q*d) = unitCount q * unitCount d := by
  unfold unitCount
  rw [Nat.card_congr (crtUnits hc), Nat.card_prod]

variable [NeZero q] [NeZero d]

theorem resPhase_crt {k l : GaussianInt} (hk : k*q + l*d = 1)
    (x : Residue (q*d)) :
    resPhase (q*d) x =
      resPhase q (proj q l * reduce (dvd_mul_right q d) x) *
      resPhase d (proj d k * reduce (dvd_mul_left d q) x) := by
  obtain ⟨a,rfl⟩ := proj_surjective (q*d) x
  rw [resPhase_proj, reduce_proj, reduce_proj, resPhase_mul_proj, resPhase_mul_proj,
    ← phase_add_left]
  congr 1
  rw [GaussianInt.toComplex_mul]
  have h := congrArg GaussianInt.toComplex hk
  rw [GaussianInt.toComplex_add, GaussianInt.toComplex_mul, GaussianInt.toComplex_mul,
    GaussianInt.toComplex_one] at h
  have hq := gaussian_cast_ne_zero (NeZero.ne q)
  have hd := gaussian_cast_ne_zero (NeZero.ne d)
  field_simp
  linear_combination -h

private theorem crt_sum_mul (hc : IsCoprime q d) (f : (Residue q)ˣ → ℂ)
    (g : (Residue d)ˣ → ℂ) :
    (∑ u : (Residue (q*d))ˣ,
      f (unitReduce (dvd_mul_right q d) u) * g (unitReduce (dvd_mul_left d q) u)) =
    (∑ u, f u) * (∑ v, g v) := by
  have h := Equiv.sum_comp (crtUnits hc) (fun w => f w.1 * g w.2)
  rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum] at h
  exact h

theorem unitGauss_crt {k l : GaussianInt} (hk : k*q + l*d = 1)
    (a : Residue (q*d)) :
    unitGauss (q*d) a =
    unitGauss q (proj q l * reduce (dvd_mul_right q d) a) *
    unitGauss d (proj d k * reduce (dvd_mul_left d q) a) := by
  have hc : IsCoprime q d := ⟨k,l,hk⟩
  unfold unitGauss
  rw [← crt_sum_mul hc]
  apply Finset.sum_congr rfl
  intro x _
  rw [resPhase_crt hk]
  simp only [map_mul, map_pow, unitReduce_val, mul_assoc]

theorem gaussMean_crt {k l : GaussianInt} (hk : k*q + l*d = 1)
    (a : Residue (q*d)) :
    gaussMean (q*d) a =
    gaussMean q (proj q l * reduce (dvd_mul_right q d) a) *
    gaussMean d (proj d k * reduce (dvd_mul_left d q) a) := by
  have hc : IsCoprime q d := ⟨k,l,hk⟩
  unfold gaussMean
  rw [unitGauss_crt hk, unitCount_mul hc, Nat.cast_mul, div_mul_div_comm]

theorem singularTerm_crt (z : GaussianInt) {k l : GaussianInt} (hk : k*q + l*d = 1)
    (a : Residue (q*d)) :
    singularTerm z (q*d) a =
    singularTerm z q (proj q l * reduce (dvd_mul_right q d) a) *
    singularTerm z d (proj d k * reduce (dvd_mul_left d q) a) := by
  unfold singularTerm
  rw [gaussMean_crt hk, resPhase_crt hk, mul_pow, mul_mul_mul_comm]
  simp only [map_mul, reduce_proj, mul_assoc]

theorem primCoeff_mul (z : GaussianInt) (hc : IsCoprime q d) :
    primCoeff z (q*d) = primCoeff z q * primCoeff z d := by
  obtain ⟨k,l,hk⟩ := hc
  have hlq : IsCoprime l q := ⟨d,k,by linear_combination hk⟩
  have hkd : IsCoprime k d := ⟨q,l,by linear_combination hk⟩
  let u := (isUnit_proj_iff.mpr hlq).unit
  let v := (isUnit_proj_iff.mpr hkd).unit
  have hc : IsCoprime q d := ⟨k,l,hk⟩
  unfold primCoeff
  rw [← Equiv.sum_comp (Equiv.mulLeft u) (fun x : (Residue q)ˣ => singularTerm z q x),
    ← Equiv.sum_comp (Equiv.mulLeft v) (fun y : (Residue d)ˣ => singularTerm z d y),
    ← crt_sum_mul hc]
  apply Finset.sum_congr rfl
  intro a _
  rw [singularTerm_crt z hk]
  simp only [Equiv.coe_mulLeft, Units.val_mul, unitReduce_val, u, v, IsUnit.unit_spec]

end

end
end GaussianFive

end

section

/-!
# Complete Gaussian quadratic sums

The squared norm of the *unrestricted* quadratic sum is obtained by a
translation and orthogonality, over any quotient where 2 is a unit.
-/

namespace GaussianFive
open Finset
open scoped Classical ComplexConjugate
noncomputable section

theorem conj_resPhase (q : GaussianInt) [NeZero q] (x : Residue q) :
    conj (resPhase q x) = resPhase q (-x) := by
  have hne : resPhase q x ≠ 0 := norm_ne_zero_iff.mp (by rw [resPhase_norm]; norm_num)
  apply mul_left_cancel₀ hne
  rw [Complex.mul_conj', ← AddChar.map_add_eq_mul, add_neg_cancel, resPhase_norm]
  simp

theorem fullGauss_mul_conj (q : GaussianInt) [NeZero q] (a : Residue q)
    (h : IsUnit (2*a)) :
    let S := ∑ x : Residue q, resPhase q (a*x^2)
    S * conj S = q.norm.natAbs := by
  dsimp only
  rw [map_sum, Finset.mul_sum]
  simp_rw [Finset.sum_mul, conj_resPhase, ← AddChar.map_add_eq_mul]
  have shift (y : Residue q) :
      (∑ x : Residue q, resPhase q (a*x^2 + -(a*y^2))) =
        ∑ b : Residue q, resPhase q (a*b^2) * resPhase q (2*a*b*y) := by
    rw [← Equiv.sum_comp (Equiv.addRight y) (fun x => resPhase q (a*x^2 + -(a*y^2)))]
    apply Finset.sum_congr rfl
    intro b _
    rw [← AddChar.map_add_eq_mul]
    congr 1
    change a*(b+y)^2 + -(a*y^2) = _
    ring
  simp_rw [shift]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_resPhase_mul]
  have hzero (b : Residue q) : 2*a*b = 0 ↔ b = 0 :=
    ⟨fun hb => h.mul_left_cancel (hb.trans (mul_zero _).symm), by rintro rfl; simp⟩
  simp [hzero, mul_ite]

theorem fullGauss_norm (q : GaussianInt) [NeZero q] (a : Residue q)
    (h : IsUnit (2*a)) :
    ‖∑ x : Residue q, resPhase q (a*x^2)‖ = Real.sqrt q.norm.natAbs := by
  have hh := fullGauss_mul_conj q a h
  dsimp only at hh
  rw [Complex.mul_conj'] at hh
  have he := congrArg Complex.re hh
  simp only [← Complex.ofReal_pow, Complex.ofReal_re, Complex.natCast_re] at he
  rw [← he, Real.sqrt_sq (norm_nonneg _)]

theorem unitGauss_prime_le {p : GaussianInt} [NeZero p] (hp : Prime p)
    (h₂ : ¬p ∣ 2) (a : (Residue p)ˣ) :
    ‖unitGauss p a‖ ≤ Real.sqrt p.norm.natAbs + 1 := by
  have h : IsUnit (2 : Residue p) := by
    rw [← map_ofNat (proj p) 2, isUnit_proj_iff, isCoprime_comm]
    exact hp.irreducible.coprime_iff_not_dvd.mpr h₂
  have eq : unitGauss p a + 1 = ∑ x : Residue p, resPhase p (a.val*x^2) := by
    have hs := sum_units_prime hp (fun x => resPhase p (a.val*x^2))
    have h₀ : (0 : Residue p)^2 = 0 := by ring
    rw [h₀, mul_zero, AddChar.map_zero_eq_one] at hs
    exact hs
  rw [← fullGauss_norm p a.val (h.mul a.isUnit), ← eq]
  calc
    _ = ‖(unitGauss p a + 1) - 1‖ := by rw [add_sub_cancel_right]
    _ ≤ _ := by simpa using norm_sub_le (unitGauss p a + 1) (1:ℂ)

private theorem prime_bound_arithmetic {s u : ℝ} (hs : 2 ≤ s) (hu : u + 1 = s) :
    u * ((Real.sqrt s + 1) / u)^5 ≤ 512 / Real.sqrt s ^ 3 := by
  have hu₀ : 0 < u := by linarith
  have hs₀ : 0 < s := by linarith
  have ht := Real.sq_sqrt hs₀.le
  have h₁ : 1 ≤ Real.sqrt s := by nlinarith [Real.sqrt_nonneg s]
  have h₃ : Real.sqrt s ^ 2 ≤ 2 * u := by linarith
  have h₂ : Real.sqrt s + 1 ≤ 2 * Real.sqrt s := by linarith
  rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ u * (2 * Real.sqrt s)^5 * Real.sqrt s ^ 3 := by gcongr
    _ = 32 * u * (Real.sqrt s ^ 2)^4 := by ring
    _ ≤ 32 * u * (2 * u)^4 := by gcongr
    _ = _ := by ring

theorem primCoeff_prime_bound (z : GaussianInt) {p : GaussianInt} [NeZero p] (hp : Prime p)
    (h₂ : ¬p ∣ 2) :
    ‖primCoeff z p‖ ≤ 512 / Real.sqrt p.norm.natAbs ^ 3 := by
  have he : (unitCount p : ℝ) + 1 = p.norm.natAbs := by exact_mod_cast unitCount_prime hp
  have hs : (2 : ℝ) ≤ p.norm.natAbs := by
    have h : 1 ≤ (unitCount p : ℝ) := by exact_mod_cast unitCount_pos p
    linarith
  refine le_trans (norm_sum_le _ _) ?_
  apply le_trans _ (prime_bound_arithmetic hs he)
  rw [← card_units p, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro a _
  rw [singularTerm, norm_mul, resPhase_norm, mul_one, norm_pow, gaussMean,
    norm_div, Complex.norm_natCast, Finset.card_univ, card_units]
  gcongr
  exact unitGauss_prime_le hp h₂ a

end
end GaussianFive

end

section

/-!
# Vanishing of unit sums at sufficiently high prime powers
-/

namespace GaussianFive

open Finset
open scoped Classical
noncomputable section

/-- Translation by a square-zero element permutes the unit group as a set. -/
private theorem shift_units {R : Type*} [CommRing R] [Fintype Rˣ]
    (f : R → ℂ) {b : R} (hb : b^2 = 0) :
    (∑ x : Rˣ, f (x : R)) = ∑ x : Rˣ, f ((x : R) + b) := by
  have hnil : IsNilpotent b := ⟨2,hb⟩
  have hu (x : Rˣ) : IsUnit ((x : R) + b) :=
    hnil.isUnit_add_left_of_commute x.isUnit (Commute.all _ _)
  let g : Rˣ → Rˣ := fun x => (hu x).unit
  have hg : Function.Injective g := by
    intro x y h
    have hh := congrArg (fun u : Rˣ => u.val) h
    simp only [g, IsUnit.unit_spec] at hh
    exact Units.ext (add_right_cancel hh)
  let e := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg)
  rw [← Equiv.sum_comp e (fun x : Rˣ => f (x : R))]
  apply Finset.sum_congr rfl
  intro x _
  exact congrArg f (hu x).unit_spec

theorem unitGauss_vanish {q : GaussianInt} [NeZero q] (a : (Residue q)ˣ)
    {t : Residue q} (ht : t^2 = 0) (hne : 2 * t ≠ 0) : unitGauss q a = 0 := by
  have shift (y : Residue q) : unitGauss q a =
      ∑ x : (Residue q)ˣ, resPhase q (a.val*x.val^2) *
          resPhase q ((a.val * x.val * (2*t)) * y) := by
    have he : (t*y)^2 = 0 := by rw [mul_pow, ht, zero_mul]
    rw [unitGauss, shift_units (fun x : Residue q => resPhase q (a.val*x^2)) he]
    apply Finset.sum_congr rfl
    intro x _
    rw [← AddChar.map_add_eq_mul]
    congr 1
    linear_combination a.val * y^2 * ht
  have nonzero (x : (Residue q)ˣ) : a.val * x.val * (2*t) ≠ 0 := by
    intro he
    exact hne ((a.isUnit.mul x.isUnit).mul_left_cancel (he.trans (mul_zero _).symm))
  have hall : (∑ _y : Residue q, unitGauss q a) = 0 := by
    calc
      _ = ∑ y : Residue q, ∑ x : (Residue q)ˣ, resPhase q (a.val*x.val^2) *
          resPhase q ((a.val * x.val * (2*t)) * y) :=
        Finset.sum_congr rfl fun y _ => shift y
      _ = 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro x _
        rw [← Finset.mul_sum, sum_resPhase_mul, ite_eq_right (nonzero x), mul_zero]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hall
  exact (mul_eq_zero.mp hall).resolve_left (by exact_mod_cast Fintype.card_ne_zero)

theorem primCoeff_vanish {q : GaussianInt} [NeZero q] (z : GaussianInt)
    {t : GaussianInt} (ht : q ∣ t^2) (hne : ¬ q ∣ 2 * t) : primCoeff z q = 0 := by
  have h₁ : (proj q t)^2 = 0 := by rw [← map_pow, proj_zero_iff]; exact ht
  have h₂ : 2 * proj q t ≠ 0 := by
    rw [← map_ofNat (proj q) 2, ← map_mul, ne_eq, proj_zero_iff]
    exact hne
  apply Finset.sum_eq_zero
  intro a _
  simp [singularTerm, gaussMean, unitGauss_vanish a h₁ h₂]

theorem primCoeff_vanish_prime_power (z : GaussianInt) {p : GaussianInt} [NeZero p]
    {k b : ℕ} (h₁ : 2*b ≤ k) (h₂ : ¬p^b ∣ 2) :
    primCoeff z (p^k) = 0 := by
  apply primCoeff_vanish z (t := p^(k-b))
  · rw [← pow_mul]
    exact pow_dvd_pow p (by omega)
  · intro hd
    apply h₂
    have h : p^k = p^(k-b) * p^b := by rw [← pow_add]; congr 1; omega
    rw [h, mul_comm 2] at hd
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ (NeZero.ne p))).mp hd

theorem primCoeff_vanish_odd (z : GaussianInt) {p : GaussianInt} [NeZero p]
    (h₂ : ¬p ∣ 2) {k : ℕ} (hk : 2 ≤ k) :
    primCoeff z (p^k) = 0 :=
  primCoeff_vanish_prime_power z (b := 1) hk (by simpa using h₂)

theorem prime_cube_not_dvd_two {p : GaussianInt} (hp : Prime p) : ¬p^3 ∣ 2 := by
  intro hd
  obtain ⟨c,hc⟩ := hd
  have hpn : 2 ≤ p.norm.natAbs := by
    have hn := unitCount_prime hp
    let := NeZero.mk hp.ne_zero
    have hpos := unitCount_pos p
    omega
  have hnorm := congrArg (fun z : GaussianInt => z.norm.natAbs) hc
  have h2 : (2 : GaussianInt).norm.natAbs = 4 := by decide
  have hpow : (p^3).norm = p.norm ^ 3 := by simp [pow_succ, Zsqrtd.norm_mul]
  rw [h2, Zsqrtd.norm_mul, hpow, Int.natAbs_mul, Int.natAbs_pow] at hnorm
  have hc0 : 1 ≤ c.norm.natAbs := Nat.one_le_iff_ne_zero.mpr (by
    intro h
    rw [h, mul_zero] at hnorm
    omega)
  have hlarge : 2^3 * 1 ≤ p.norm.natAbs ^ 3 * c.norm.natAbs := by gcongr
  omega

theorem primCoeff_vanish_six (z : GaussianInt) {p : GaussianInt} [NeZero p]
    (hp : Prime p) {k : ℕ} (hk : 6 ≤ k) :
    primCoeff z (p^k) = 0 :=
  primCoeff_vanish_prime_power z (b := 3) hk (prime_cube_not_dvd_two hp)

end
end GaussianFive

end

section

/-!
# Local factors on associate classes

Each factor involves at most the first five powers of its prime. Outside
the prime above 2 only the degree-one term survives.
-/

namespace GaussianFive
open Finset
open scoped Classical
noncomputable section

theorem primCoeff_unit (z : GaussianInt) {u : GaussianInt} [NeZero u]
    (hu : IsUnit u) : primCoeff z u = 1 := by
  have hs : ∀ x : Residue u, x = 0 := by
    intro x
    obtain ⟨y,rfl⟩ := proj_surjective u x
    exact proj_zero_iff.mpr hu.dvd
  let : Subsingleton (Residue u) := ⟨fun a b => (hs a).trans (hs b).symm⟩
  rw [primCoeff, Fintype.sum_unique]
  exact (congrArg (singularTerm z u) (hs _)).trans (singularTerm_zero z u)

theorem primCoeff_associated (z : GaussianInt) {a b : GaussianInt}
    [NeZero a] [NeZero b] (h : Associated a b) : primCoeff z a = primCoeff z b := by
  obtain ⟨u,rfl⟩ := h
  have hc : IsCoprime a u.val := ⟨0, u.inv, by simp⟩
  let : NeZero u.val := NeZero.mk u.ne_zero
  rw [primCoeff_mul z hc, primCoeff_unit z u.isUnit, mul_one]

@[simp] theorem assocCoeff_mk (z q : GaussianInt) [NeZero q] :
    assocCoeff z (Associates.mk q) = primCoeff z q := by
  let : NeZero (Associates.mk q) := ⟨Associates.mk_ne_zero.mpr (NeZero.ne q)⟩
  rw [assocCoeff_eq]
  exact primCoeff_associated z (denRep_mk q)

@[simp] theorem assocCoeff_one (z : GaussianInt) : assocCoeff z 1 = 1 := by
  rw [← Associates.mk_one, assocCoeff_mk, primCoeff_one]

theorem assocCoeff_mul (z : GaussianInt) {d e : Associates GaussianInt}
    (hc : IsRelPrime d e) : assocCoeff z (d*e) = assocCoeff z d * assocCoeff z e := by
  obtain ⟨a,rfl⟩ := Associates.mk_surjective d
  obtain ⟨b,rfl⟩ := Associates.mk_surjective e
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  let := NeZero.mk ha
  let := NeZero.mk hb
  have h : IsCoprime a b := (Associates.mk_isRelPrime_iff.mp hc).isCoprime
  rw [Associates.mk_mul_mk, assocCoeff_mk, assocCoeff_mk, assocCoeff_mk, primCoeff_mul z h]

theorem primCoeff_sum (z : GaussianInt) {p : GaussianInt} [NeZero p] (hp : Prime p)
    (n : ℕ) :
    (∑ k ∈ Finset.range (n+1), primCoeff z (p^k)) = allCoeff z (p^n) := by
  induction n with
  | zero => simp [primCoeff_one, allCoeff_one]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, add_comm]
    cases n with
    | zero => simpa [allCoeff_one] using primCoeff_prime_eq z hp
    | succ k => exact primCoeff_prime_step z hp k

theorem assocCoeff_high_zero (z : GaussianInt) {p : Associates GaussianInt} (hp : Prime p)
    {n : ℕ} (hn : 6 ≤ n) : assocCoeff z (p^n) = 0 := by
  obtain ⟨q,rfl⟩ := Associates.mk_surjective p
  have hq := Associates.prime_mk.mp hp
  let := NeZero.mk hq.ne_zero
  rw [← Associates.mk_pow, assocCoeff_mk]
  exact primCoeff_vanish_six z hq hn

def localFactor (z : GaussianInt) (p : Associates GaussianInt) : ℂ :=
  ∑ k ∈ Finset.range 6, assocCoeff z (p^k)

def absFactor (z : GaussianInt) (p : Associates GaussianInt) : ℝ :=
  ∑ k ∈ Finset.range 6, ‖assocCoeff z (p^k)‖

theorem localFactor_eq (z : GaussianInt) {p : Associates GaussianInt} (hp : Prime p) :
    localFactor z p = let := NeZero.mk hp.ne_zero
                      allCoeff z (denRep p ^ 5) := by
  let := NeZero.mk hp.ne_zero
  rw [← primCoeff_sum z (denRep_prime hp)]
  apply Finset.sum_congr rfl
  intro k _
  rw [← assocCoeff_mk, Associates.mk_pow, mk_denRep]

theorem localFactor_pos {z : GaussianInt} (hz : Admissible z)
    {p : Associates GaussianInt} (hp : Prime p) :
    0 < (localFactor z p).re := by
  let := NeZero.mk hp.ne_zero
  rw [localFactor_eq z hp]
  exact allCoeff_pos hz _

theorem localFactor_real (z : GaussianInt) {p : Associates GaussianInt} (hp : Prime p) :
    (localFactor z p).im = 0 := by
  let := NeZero.mk hp.ne_zero
  rw [localFactor_eq z hp]
  exact allCoeff_real z _

theorem assocCoeff_high_odd (z : GaussianInt) {p : Associates GaussianInt} (hp : Prime p)
    (h₂ : ¬denRep p ∣ 2) {n : ℕ} (hn : 2 ≤ n) : assocCoeff z (p^n) = 0 := by
  let := NeZero.mk hp.ne_zero
  have h := primCoeff_vanish_odd z h₂ hn
  rw [← assocCoeff_mk, Associates.mk_pow, mk_denRep] at h
  exact h

theorem localFactor_odd (z : GaussianInt) {p : Associates GaussianInt} (hp : Prime p)
    (h₂ : ¬denRep p ∣ 2) : localFactor z p = 1 + assocCoeff z p := by
  unfold localFactor
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one,
    assocCoeff_one, zero_add, assocCoeff_high_odd z hp h₂ (show 2 ≤ 2 by decide),
    assocCoeff_high_odd z hp h₂ (show 2 ≤ 3 by decide),
    assocCoeff_high_odd z hp h₂ (show 2 ≤ 4 by decide),
    assocCoeff_high_odd z hp h₂ (show 2 ≤ 5 by decide), add_zero]

theorem absFactor_odd (z : GaussianInt) {p : Associates GaussianInt} (hp : Prime p)
    (h₂ : ¬denRep p ∣ 2) : absFactor z p = 1 + ‖assocCoeff z p‖ := by
  unfold absFactor
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one,
    assocCoeff_one, zero_add, assocCoeff_high_odd z hp h₂ (show 2 ≤ 2 by decide),
    assocCoeff_high_odd z hp h₂ (show 2 ≤ 3 by decide),
    assocCoeff_high_odd z hp h₂ (show 2 ≤ 4 by decide),
    assocCoeff_high_odd z hp h₂ (show 2 ≤ 5 by decide), add_zero, norm_one, norm_zero]

theorem absFactor_nonneg (z : GaussianInt) (p : Associates GaussianInt) :
    0 ≤ absFactor z p := Finset.sum_nonneg (fun _ _ => norm_nonneg _)

theorem assocCoeff_prime_bound (z : GaussianInt) {p : Associates GaussianInt} (hp : Prime p)
    (h₂ : ¬denRep p ∣ 2) :
    ‖assocCoeff z p‖ ≤ 512 / Real.sqrt (denRep p).norm.natAbs ^ 3 := by
  let := NeZero.mk hp.ne_zero
  rw [assocCoeff_eq]
  exact primCoeff_prime_bound z (denRep_prime hp) h₂

end
end GaussianFive

end

section

/-!
# Finite Euler products

A finite set of prime classes is expanded into all products of their powers
from zero to five.  This includes every nonzero coefficient supported there.
-/

namespace GaussianFive
open Finset
open scoped Classical
noncomputable section

abbrev Den := Associates GaussianInt

def Supported (s : Finset Den) (d : Den) : Prop :=
  d ≠ 0 ∧ ∀ p : Den, Prime p → p ∣ d → p ∈ s

private theorem Supported.not_dvd {s : Finset Den} {d p : Den} (h : Supported s d)
    (hp : Prime p) (hn : p ∉ s) : ¬p ∣ d := fun hpd => hn (h.2 p hp hpd)

private theorem Supported.insert_mul {s : Finset Den} {d p : Den}
    (h : Supported s d) (hp : Prime p) (n : ℕ) : Supported (insert p s) (p^n * d) := by
  refine ⟨mul_ne_zero (pow_ne_zero _ hp.ne_zero) h.1, ?_⟩
  intro r hr hrd
  rcases hr.dvd_or_dvd hrd with hrp | h'
  · exact Finset.mem_insert.mpr (Or.inl ((prime_dvd_prime_iff_eq hr hp).mp
      (hr.dvd_of_dvd_pow hrp)))
  · exact Finset.mem_insert_of_mem (h.2 r hr h')

private theorem cancel_order {p d e : Den} (hp : Prime p) (hn : ¬p ∣ d)
    {m n : ℕ} (h : p^m*d = p^n*e) : n ≤ m := by
  by_contra! hnm
  have hd : p^(m+1) ∣ p^m*d := by
    rw [h]
    exact dvd_mul_of_dvd_left (pow_dvd_pow p hnm) e
  rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)] at hd
  exact hn hd

private theorem euler_map_inj {s t : Finset Den}
    (ht : ∀ d ∈ t, Supported s d) {p : Den} (hp : Prime p) (hn : p ∉ s) :
    Set.InjOn (fun u : ℕ × Den => p^u.1*u.2) (↑(Finset.range 6 ×ˢ t) : Set (ℕ × Den)) := by
  rintro ⟨m,d⟩ hmd ⟨n,e⟩ hne h
  change p^m*d = p^n*e at h
  have hd := ht d (Finset.mem_product.mp hmd).2
  have he := ht e (Finset.mem_product.mp hne).2
  have hmn := le_antisymm (cancel_order hp (he.not_dvd hp hn) h.symm)
    (cancel_order hp (hd.not_dvd hp hn) h)
  subst n
  rw [mul_left_cancel₀ (pow_ne_zero _ hp.ne_zero) h]

private theorem supported_split {z : GaussianInt} {s : Finset Den} {p : Den}
    (hp : Prime p) {d : Den} (hd : Supported (insert p s) d)
    (hne : assocCoeff z d ≠ 0) :
    ∃ n : ℕ, ∃ e : Den, n < 6 ∧ Supported s e ∧ assocCoeff z e ≠ 0 ∧ d = p^n*e := by
  obtain ⟨n,e,hnd,he⟩ := WfDvdMonoid.max_power_factor' hd.1 hp.not_isUnit
  have hc : IsRelPrime (p^n) e :=
    (hp.irreducible.isRelPrime_iff_not_dvd.mpr hnd).pow_left
  rw [he, assocCoeff_mul z hc] at hne
  have hn : n < 6 := by
    by_contra! h
    exact (left_ne_zero_of_mul hne) (assocCoeff_high_zero z hp h)
  refine ⟨n,e,hn,⟨?_,?_⟩,right_ne_zero_of_mul hne,he⟩
  · exact right_ne_zero_of_mul (he ▸ hd.1)
  · intro r hr hrd
    have hm := hd.2 r hr (he.symm ▸ dvd_mul_of_dvd_right hrd (p^n))
    exact (Finset.mem_insert.mp hm).resolve_left (fun h => hnd (h ▸ hrd))

theorem finite_euler (z : GaussianInt) (s : Finset Den) (hs : ∀ p ∈ s, Prime p) :
    ∃ t : Finset Den, (∀ d ∈ t, Supported s d) ∧
      (∀ d, Supported s d → assocCoeff z d ≠ 0 → d ∈ t) ∧
      (∑ d ∈ t, assocCoeff z d) = ∏ p ∈ s, localFactor z p ∧
      (∑ d ∈ t, ‖assocCoeff z d‖) = ∏ p ∈ s, absFactor z p := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨{1}, ?_, ?_, by simp, by simp⟩
    · intro d hd
      rw [Finset.mem_singleton.mp hd]
      exact ⟨one_ne_zero, fun p hp h => (hp.not_isUnit (isUnit_iff_dvd_one.mpr h)).elim⟩
    · intro d hd _
      rw [Finset.mem_singleton, ← Associates.isUnit_iff_eq_one]
      by_contra hn
      obtain ⟨p,hp,hpd⟩ := WfDvdMonoid.exists_irreducible_factor hn hd.1
      exact Finset.notMem_empty _ (hd.2 p hp.prime hpd)
  | @insert p s hn ih =>
    have hp := hs p (Finset.mem_insert_self p s)
    obtain ⟨t,ht,ht',hS,hA⟩ := ih (fun q hq => hs q (Finset.mem_insert_of_mem hq))
    let f := fun u : ℕ × Den => p^u.1 * u.2
    have hinj := euler_map_inj ht hp hn
    have hc (d : Den) (hd : d ∈ t) (n : ℕ) : IsRelPrime (p^n) d :=
      (hp.irreducible.isRelPrime_iff_not_dvd.mpr ((ht d hd).not_dvd hp hn)).pow_left
    refine ⟨(Finset.range 6 ×ˢ t).image f, ?_, ?_, ?_, ?_⟩
    · intro d hd
      obtain ⟨⟨n,e⟩,he,rfl⟩ := Finset.mem_image.mp hd
      exact (ht e (Finset.mem_product.mp he).2).insert_mul hp n
    · intro d hd hne
      obtain ⟨n,e,hlt,he,he',rfl⟩ := supported_split hp hd hne
      exact Finset.mem_image.mpr ⟨(n,e),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr hlt, ht' e he he'⟩,rfl⟩
    · rw [Finset.sum_image hinj, Finset.prod_insert hn, ← hS, localFactor,
        Finset.sum_mul_sum, Finset.sum_product]
      refine Finset.sum_congr rfl (fun n _ => Finset.sum_congr rfl ?_)
      intro d hd
      exact assocCoeff_mul z (hc d hd n)
    · rw [Finset.sum_image hinj, Finset.prod_insert hn, ← hA, absFactor,
        Finset.sum_mul_sum, Finset.sum_product]
      refine Finset.sum_congr rfl (fun n _ => Finset.sum_congr rfl ?_)
      intro d hd
      exact (congrArg norm (assocCoeff_mul z (hc d hd n))).trans (norm_mul _ _)

end
end GaussianFive

end

section

/-!
# A summable majorant for the prime coefficients

Use the norm on the integer lattice of rank two, with the sup norm on
coordinates.  The only exceptional prime class divides 2.
-/

namespace GaussianFive
open Finset
open scoped Classical
noncomputable section

def denCoords (d : Den) : Fin 2 → ℤ := ![(denRep d).re, (denRep d).im]

theorem denCoords_injective : Function.Injective denCoords := by
  intro a b h
  exact denRep_injective (Zsqrtd.ext (congrFun h 0) (congrFun h 1))

theorem denCoords_zero : denCoords 0 = 0 := by
  ext i
  fin_cases i <;> simp [denCoords]

theorem denCoords_le (d : Den) :
    ‖denCoords d‖ ≤ Real.sqrt (denRep d).norm.natAbs := by
  rw [EisensteinSeries.norm_eq_max_natAbs, GaussianInt.natAbs_norm_eq]
  simp only [denCoords, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_add,
    Nat.cast_mul, Nat.cast_max, max_le_iff]
  constructor <;> apply Real.le_sqrt (by positivity) (by positivity) |>.mpr <;>
    nlinarith [sq_nonneg ((denRep d).re.natAbs : ℝ), sq_nonneg ((denRep d).im.natAbs : ℝ)]

def primeMajorant (d : Den) : ℝ := 512 * ‖denCoords d‖ ^ (-(3:ℝ))

theorem primeMajorant_nonneg (d : Den) : 0 ≤ primeMajorant d := by
  unfold primeMajorant
  positivity

theorem summable_primeMajorant : Summable primeMajorant :=
  ((EisensteinSeries.summable_one_div_norm_rpow (k := 3) (by norm_num)).comp_injective
    denCoords_injective).mul_left 512

theorem assocCoeff_prime_le (z : GaussianInt) {p : Den} (hp : Prime p)
    (h₂ : ¬denRep p ∣ 2) : ‖assocCoeff z p‖ ≤ primeMajorant p := by
  have hn : 0 < ‖denCoords p‖ := norm_pos_iff.mpr (fun h =>
    hp.ne_zero (denCoords_injective (h.trans denCoords_zero.symm)))
  refine (assocCoeff_prime_bound z hp h₂).trans ?_
  rw [primeMajorant, Real.rpow_neg (norm_nonneg _),
    show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (pow_le_pow_left₀ hn.le (denCoords_le p) 3)

/-- Enlarge any finite set of denominators to a finite set of prime classes
    supporting all its nonzero elements. -/
theorem finite_support (t : Finset Den) :
    ∃ s : Finset Den, (∀ p ∈ s, Prime p) ∧ ∀ d ∈ t, d ≠ 0 → Supported s d := by
  induction t using Finset.induction_on with
  | empty => exact ⟨∅, by simp⟩
  | @insert d t _ ih =>
    obtain ⟨s,hs,ht⟩ := ih
    by_cases hd : d = 0
    · refine ⟨s,hs,?_⟩
      intro a ha hne
      exact ht a ((Finset.mem_insert.mp ha).resolve_left (fun h => hne (h.trans hd))) hne
    letI : Fintype Denˣ := Fintype.ofSubsingleton 1
    letI := UniqueFactorizationMonoid.fintypeSubtypeDvd d hd
    let r := (Finset.univ.image (fun a : {a : Den // a ∣ d} => a.val)).filter Prime
    refine ⟨s ∪ r, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_union.mp hp with h | h
      · exact hs p h
      · exact (Finset.mem_filter.mp h).2
    · intro a ha hne
      refine ⟨hne, ?_⟩
      intro p hp hpd
      rcases Finset.mem_insert.mp ha with rfl | h
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨⟨p,hpd⟩,Finset.mem_univ _,rfl⟩,hp⟩)
      · exact Finset.mem_union_left _ ((ht a h hne).2 p hp hpd)

/-- Beyond a fixed set of prime classes, the sum of all tail errors is at most 1/2. -/
theorem small_prime_tail :
    ∃ s : Finset Den, (∀ p ∈ s, Prime p) ∧
      ∀ t : Finset Den, (∀ p ∈ t, Prime p) → Disjoint t s →
        (∀ p ∈ t, ¬denRep p ∣ 2) ∧ (∑ p ∈ t, primeMajorant p) ≤ 1/2 := by
  obtain ⟨u,hu⟩ := summable_iff_vanishing_norm.mp summable_primeMajorant (1/2) (by norm_num)
  obtain ⟨s,hs,hs'⟩ := finite_support (insert (Associates.mk (2 : GaussianInt)) u)
  refine ⟨s,hs,?_⟩
  intro t ht hd
  have hm {d : Den} (h : d ∈ insert (Associates.mk (2 : GaussianInt)) u)
      (h₀ : d ≠ 0) {p : Den} (hp : p ∈ t) : ¬p ∣ d :=
    fun hpd => Finset.disjoint_left.mp hd hp ((hs' d h h₀).2 p (ht p hp) hpd)
  constructor
  · intro p hp hdiv
    have h := Associates.mk_dvd_mk.mpr hdiv
    rw [mk_denRep] at h
    exact hm (Finset.mem_insert_self _ _) (Associates.mk_ne_zero.mpr two_ne_zero) hp h
  · have ht' : Disjoint t u := by
      refine Finset.disjoint_left.mpr ?_
      intro p hp hu
      exact hm (Finset.mem_insert_of_mem hu) (ht p hp).ne_zero hp (dvd_refl _)
    exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (hu t ht').le)

end
end GaussianFive

end

section

/-! # Reality of the primitive coefficients by pairing opposite numerators. -/

namespace GaussianFive
open Finset
open scoped Classical ComplexConjugate
noncomputable section

theorem conj_unitGauss (q : GaussianInt) [NeZero q] (a : Residue q) :
    conj (unitGauss q a) = unitGauss q (-a) := by
  rw [unitGauss, unitGauss, map_sum]
  simp only [conj_resPhase, neg_mul]

theorem conj_gaussMean (q : GaussianInt) [NeZero q] (a : Residue q) :
    conj (gaussMean q a) = gaussMean q (-a) := by
  rw [gaussMean, gaussMean, map_div₀, conj_unitGauss, map_natCast]

theorem conj_singularTerm (z q : GaussianInt) [NeZero q] (a : Residue q) :
    conj (singularTerm z q a) = singularTerm z q (-a) := by
  rw [singularTerm, singularTerm, map_mul, map_pow, conj_gaussMean, conj_resPhase, neg_mul]

theorem conj_primCoeff (z q : GaussianInt) [NeZero q] :
    conj (primCoeff z q) = primCoeff z q := by
  rw [primCoeff, map_sum]
  simp_rw [conj_singularTerm]
  exact Equiv.sum_comp (Equiv.neg (Residue q)ˣ) (fun a => singularTerm z q a.val)

theorem primCoeff_real (z q : GaussianInt) [NeZero q] : (primCoeff z q).im = 0 := by
  have h := congrArg Complex.im (conj_primCoeff z q)
  rw [Complex.conj_im] at h
  linarith

theorem assocCoeff_real (z : GaussianInt) (d : Associates GaussianInt) :
    (assocCoeff z d).im = 0 := by
  by_cases h : d = 0
  · simp [h]
  let := NeZero.mk h
  rw [assocCoeff_eq, primCoeff_real]

theorem assocCoeff_sum_real (z : GaussianInt) (s : Finset (Associates GaussianInt)) :
    (∑ d ∈ s, assocCoeff z d).im = 0 := by
  simp [Complex.im_sum, assocCoeff_real]

end
end GaussianFive

end

section

/-!
# Absolute convergence and strict positivity of the Gaussian singular series

Large-prime factors are all perturbations of 1 and the sum of their errors
is at most 1/2.  Instead of indexing an infinite Euler product, we enlarge
any finite family of denominators to a complete finite product.
-/

namespace GaussianFive
open Finset Filter
open scoped Classical Topology
noncomputable section

private theorem majorant_sum_nonneg (t : Finset Den) :
    0 ≤ ∑ p ∈ t, primeMajorant p :=
  Finset.sum_nonneg fun p _ => primeMajorant_nonneg p

private theorem abs_prod_nonneg (z : GaussianInt) (t : Finset Den) :
    0 ≤ ∏ p ∈ t, absFactor z p :=
  Finset.prod_nonneg fun p _ => absFactor_nonneg z p

private theorem tail_prod_aux (z : GaussianInt) (t : Finset Den)
    (ht : ∀ p ∈ t, Prime p) (ho : ∀ p ∈ t, ¬denRep p ∣ 2)
    (h : (∑ p ∈ t, primeMajorant p) ≤ 1/2) :
    1 - (∑ p ∈ t, primeMajorant p) ≤ (∏ p ∈ t, localFactor z p).re ∧
    (1 - (∑ p ∈ t, primeMajorant p)) * (∏ p ∈ t, absFactor z p) ≤ 1 := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert p t hp ih =>
    have hpr := ht p (Finset.mem_insert_self _ _)
    have hodd := ho p (Finset.mem_insert_self _ _)
    have hn := primeMajorant_nonneg p
    have hs := majorant_sum_nonneg t
    rw [Finset.sum_insert hp] at h
    obtain ⟨h₁,h₂⟩ := ih (fun a ha => ht a (Finset.mem_insert_of_mem ha))
      (fun a ha => ho a (Finset.mem_insert_of_mem ha)) (by linarith)
    have he := assocCoeff_prime_le z hpr hodd
    have hu : 1 - primeMajorant p ≤ (localFactor z p).re := by
      rw [localFactor_odd z hpr hodd, Complex.add_re, Complex.one_re]
      have hl := Complex.abs_re_le_norm (assocCoeff z p)
      linarith [neg_le_abs (assocCoeff z p).re]
    rw [Finset.sum_insert hp, Finset.prod_insert hp, Finset.prod_insert hp,
      Complex.mul_re, localFactor_real z hpr, zero_mul, sub_zero]
    constructor
    · calc
        _ ≤ (1 - primeMajorant p) * (1 - ∑ a ∈ t, primeMajorant a) := by nlinarith
        _ ≤ _ := mul_le_mul hu h₁ (by linarith) (by linarith)
    · rw [← mul_assoc]
      apply le_trans _ h₂
      apply mul_le_mul_of_nonneg_right _ (abs_prod_nonneg z t)
      rw [absFactor_odd z hpr hodd]
      calc
        _ ≤ (1 - (primeMajorant p + ∑ a ∈ t, primeMajorant a)) * (1 + primeMajorant p) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ ≤ _ := by nlinarith

theorem tail_prod_bounds (z : GaussianInt) (t : Finset Den)
    (ht : ∀ p ∈ t, Prime p) (ho : ∀ p ∈ t, ¬denRep p ∣ 2)
    (h : (∑ p ∈ t, primeMajorant p) ≤ 1/2) :
    1/2 ≤ (∏ p ∈ t, localFactor z p).re ∧ (∏ p ∈ t, absFactor z p) ≤ 2 := by
  obtain ⟨h₁,h₂⟩ := tail_prod_aux z t ht ho h
  exact ⟨by linarith, by nlinarith [abs_prod_nonneg z t]⟩

private theorem factor_prod_eq (z : GaussianInt) (s : Finset Den)
    (hs : ∀ p ∈ s, Prime p) :
    (∏ p ∈ s, localFactor z p) = ((∏ p ∈ s, (localFactor z p).re : ℝ) : ℂ) := by
  rw [Complex.ofReal_prod]
  apply Finset.prod_congr rfl
  intro p hp
  apply Complex.ext
  · rw [Complex.ofReal_re]
  · rw [Complex.ofReal_im, localFactor_real z (hs p hp)]

/-- Arbitrarily large complete products with a uniform absolute bound
    and, for admissible targets, a uniform strictly positive lower bound. -/
theorem finite_completion (z : GaussianInt) :
    ∃ C c : ℝ, (Admissible z → 0 < c) ∧ ∀ t : Finset Den, ∃ v : Finset Den,
      t ⊆ v ∧ (∑ d ∈ v, ‖assocCoeff z d‖) ≤ C ∧
        (Admissible z → c ≤ (∑ d ∈ v, assocCoeff z d).re) := by
  obtain ⟨s,hs,hsmall⟩ := small_prime_tail
  have hpos (hz : Admissible z) : 0 < ∏ p ∈ s, (localFactor z p).re :=
    Finset.prod_pos fun p hp => localFactor_pos hz (hs p hp)
  refine ⟨(∏ p ∈ s, absFactor z p) * 2, (∏ p ∈ s, (localFactor z p).re) * (1/2),
    fun hz => mul_pos (hpos hz) (by norm_num), ?_⟩
  intro t
  obtain ⟨r,hr,hcover⟩ := finite_support t
  let a := r \ s
  have ha (p : Den) (hp : p ∈ a) : Prime p := hr p (Finset.mem_sdiff.mp hp).1
  have hdis : Disjoint a s := Finset.disjoint_left.mpr (fun _ h => (Finset.mem_sdiff.mp h).2)
  obtain ⟨ho,hsum⟩ := hsmall a ha hdis
  obtain ⟨hL,hU⟩ := tail_prod_bounds z a ha ho hsum
  have hpr (p : Den) (hp : p ∈ s ∪ a) : Prime p := by
    exact (Finset.mem_union.mp hp).elim (hs p) (ha p)
  obtain ⟨u,_,hu,hS,hA⟩ := finite_euler z _ hpr
  have he (d : Den) (hd : d ∈ t ∪ u) (hdu : d ∉ u) : assocCoeff z d = 0 := by
    by_cases h₀ : d = 0
    · simp [h₀]
    by_contra hne
    apply hdu
    apply hu d _ hne
    have hsup := hcover d ((Finset.mem_union.mp hd).resolve_right hdu) h₀
    refine ⟨h₀,?_⟩
    intro p hp hpd
    by_cases hps : p ∈ s
    · exact Finset.mem_union_left _ hps
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hsup.2 p hp hpd,hps⟩)
  have hsub : u ⊆ t ∪ u := Finset.subset_union_right
  refine ⟨t ∪ u, Finset.subset_union_left, ?_, ?_⟩
  · rw [← Finset.sum_subset hsub (fun d hd hn => by rw [he d hd hn, norm_zero]),
      hA, Finset.prod_union hdis.symm]
    exact mul_le_mul_of_nonneg_left hU (abs_prod_nonneg z s)
  · intro hz
    rw [← Finset.sum_subset hsub he, hS, Finset.prod_union hdis.symm,
      factor_prod_eq z s hs, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_le_mul_of_nonneg_left hL (hpos hz).le

theorem summable_norm_assocCoeff (z : GaussianInt) :
    Summable fun d : Den => ‖assocCoeff z d‖ := by
  obtain ⟨C,_,_,hc⟩ := finite_completion z
  refine summable_of_sum_le (c := C) (fun d => norm_nonneg _) ?_
  intro t
  obtain ⟨v,hv,hb,_⟩ := hc t
  exact (Finset.sum_le_sum_of_subset_of_nonneg hv (fun _ _ _ => norm_nonneg _)).trans hb

theorem summable_assocCoeff (z : GaussianInt) : Summable (assocCoeff z) :=
  (summable_norm_assocCoeff z).of_norm

theorem tsum_assocCoeff_pos {z : GaussianInt} (hz : Admissible z) :
    0 < (∑' d : Den, assocCoeff z d).re := by
  obtain ⟨_,c,hc,hv⟩ := finite_completion z
  apply lt_of_lt_of_le (hc hz)
  by_contra! h
  have ht : Tendsto (fun s : Finset Den => (∑ d ∈ s, assocCoeff z d).re) atTop
      (𝓝 (∑' d : Den, assocCoeff z d).re) :=
    (Complex.continuous_re.tendsto _).comp (summable_assocCoeff z).hasSum
  obtain ⟨t,h₁⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds h))
  obtain ⟨v,hsub,_,hb⟩ := hv t
  exact (not_lt.mpr (hb hz)) (h₁ v hsub)

theorem tsum_assocCoeff_real (z : GaussianInt) :
    (∑' d : Den, assocCoeff z d).im = 0 := by
  have ht : Tendsto (fun s : Finset Den => (∑ d ∈ s, assocCoeff z d).im) atTop
      (𝓝 (∑' d : Den, assocCoeff z d).im) :=
    (Complex.continuous_im.tendsto _).comp (summable_assocCoeff z).hasSum
  apply tendsto_nhds_unique ht
  simp only [assocCoeff_sum_real]
  exact tendsto_const_nhds

end
end GaussianFive

end

section

/-! # Passage from the absolutely convergent singular series to the Farey cutoff. -/

namespace GaussianFive

open Finset Filter Real
open scoped Classical Topology
noncomputable section

theorem denomSet_exhaustion :
    Tendsto (fun Q : ℝ => insert (0:Den) (denomSet Q)) atTop atTop := by
  refine tendsto_atTop.2 fun s => ?_
  filter_upwards [eventually_ge_atTop (∑ d ∈ s, ‖(denRep d:ℂ)‖)] with Q hQ
  intro d hd
  by_cases h : d = 0
  · simp [h]
  exact mem_insert_of_mem (mem_denomSet.mpr
    ⟨h, (single_le_sum (f := fun e => ‖(denRep e:ℂ)‖) (fun _ _ => norm_nonneg _) hd).trans hQ⟩)

theorem singular_tendsto (z : GaussianInt) :
    Tendsto (fun Q : ℝ => ∑ d ∈ denomSet Q, assocCoeff z d) atTop
      (𝓝 (∑' d : Den, assocCoeff z d)) := by
  have ht : Tendsto (fun s : Finset Den => ∑ d ∈ s, assocCoeff z d) atTop
      (𝓝 (∑' d : Den, assocCoeff z d)) := (summable_assocCoeff z).hasSum
  have h0 (Q : ℝ) : (0:Den) ∉ denomSet Q := by simp [mem_denomSet]
  simpa only [Function.comp_def, Finset.sum_insert (h0 _), assocCoeff_zero, zero_add] using
    ht.comp denomSet_exhaustion

theorem singular_lower {z : GaussianInt} (hz : Admissible z) (A : ℕ) (hA : 1 ≤ A) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
      c ≤ (∑ d ∈ denomSet (Real.log X ^ A), assocCoeff z d).re := by
  obtain ⟨c,hc,hlt⟩ := exists_between (tsum_assocCoeff_pos hz)
  refine ⟨c,hc,?_⟩
  have ht : Tendsto (fun Q : ℝ => (∑ d ∈ denomSet Q, assocCoeff z d).re) atTop
      (𝓝 (∑' d : Den, assocCoeff z d).re) :=
    (Complex.continuous_re.tendsto _).comp (singular_tendsto z)
  obtain ⟨Q,hQ⟩ := Filter.eventually_atTop.mp (ht.eventually (lt_mem_nhds hlt))
  filter_upwards [log_large 1, log_large Q] with X hL hX
  exact (hQ (Real.log X^A) (hX.trans (by simpa only [pow_one] using pow_le_pow_right₀ hL hA))).le

end
end GaussianFive

end
