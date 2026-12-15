import Conjectures.Goldbach.Anon16Fermat7p11.Part5Presentation

noncomputable section
namespace F711.Descent
open Polynomial

abbrev SC (E : Type) [Field E] := Additive (Eˣ ⧸ (powMonoidHom (α := Eˣ) 2).range)

section
variable {E : Type} [Field E]
open Classical in
def sc (a : E) : SC E :=
  if h : a = 0 then 0 else Additive.ofMul (QuotientGroup.mk (Units.mk0 a h))

theorem sc_mul {a b : E} (ha : a ≠ 0) (hb : b ≠ 0) :
    sc (a*b) = sc a + sc b := by
  rw [sc, dite_eq_right (mul_ne_zero ha hb), sc, dite_eq_right ha, sc, dite_eq_right hb,
    Units.mk0_mul, QuotientGroup.mk_mul, ofMul_mul]

theorem sc_sq (a : E) : sc (a^2) = 0 := by
  by_cases ha : a = 0
  · simp [ha, sc]
  rw [sc,dite_eq_right (pow_ne_zero _ ha),ofMul_eq_zero,QuotientGroup.eq_one_iff]
  refine ⟨Units.mk0 a ha, Units.ext ?_⟩
  rfl

theorem sc_even (x : SC E) : (2:ℕ) • x = 0 := by
  obtain ⟨u,hu⟩ := QuotientGroup.mk_surjective x.toMul
  rw [← ofMul_toMul x, ← hu, ← ofMul_pow, ← QuotientGroup.mk_pow,
    ofMul_eq_zero, QuotientGroup.eq_one_iff]
  exact ⟨u,rfl⟩
end

variable {p : K[X]} [Fact (Irreducible p)]

/-- Remove the branch factor before reducing in the root field. -/
def strip (p d : K[X]) := d / p ^ multiplicity p d

theorem strip_spec {d : K[X]} (hd : d ≠ 0) :
    d = p ^ multiplicity p d * strip p d ∧ ¬ p ∣ strip p d := by
  have hp : Irreducible p := Fact.out
  obtain ⟨q,hq,hn⟩ :=
    (FiniteMultiplicity.of_not_isUnit hp.not_isUnit hd).exists_eq_pow_mul_and_not_dvd
  have he : strip p d = q := by
    unfold strip
    conv => lhs; lhs; rw [hq]
    exact mul_div_cancel_left₀ _ (pow_ne_zero _ hp.ne_zero)
  rw [he]
  exact ⟨hq,hn⟩

theorem strip_mul {d e : K[X]} (hd : d ≠ 0) (he : e ≠ 0) :
    strip p (d*e) = strip p d * strip p e := by
  have hp : Irreducible p := Fact.out
  apply mul_left_cancel₀ (pow_ne_zero (multiplicity p (d*e)) hp.ne_zero)
  rw [← (strip_spec (p := p) (mul_ne_zero hd he)).1,
    multiplicity_mul hp.prime (FiniteMultiplicity.of_not_isUnit hp.not_isUnit (mul_ne_zero hd he)),
    pow_add, mul_mul_mul_comm, ← (strip_spec (p := p) hd).1, ← (strip_spec (p := p) he).1]

omit [Fact (Irreducible p)] in
theorem strip_id {d : K[X]} (hd : ¬p ∣ d) : strip p d = d := by
  rw [strip, multiplicity_eq_zero_of_not_dvd hd, pow_zero, EuclideanDomain.div_one]

theorem strip_self (p : K[X]) [Fact (Irreducible p)] : strip p p = 1 := by
  have hp : Irreducible p := Fact.out
  rw [strip, hp.multiplicity_self, pow_one, EuclideanDomain.div_self hp.ne_zero]

/-- The leading coefficient and degree account for the normalization at infinity. -/
def adjust (p d : K[X]) : K[X] :=
  d * C (d.leadingCoeff * (-p.leadingCoeff)^d.natDegree)

omit [Fact (Irreducible p)] in
theorem adjust_mul {d e : K[X]} (hd : d ≠ 0) (he : e ≠ 0) :
    adjust p (d*e) = adjust p d * adjust p e := by
  unfold adjust
  rw [natDegree_mul hd he,leadingCoeff_mul,pow_add]
  simp only [map_mul]
  ring

def value (p : K[X]) [Fact (Irreducible p)] (d : K[X]) : SC (AdjoinRoot p) :=
  sc (AdjoinRoot.mk p (adjust p (strip p d)))

theorem residue_ne {d : K[X]} (hd : d ≠ 0) :
    AdjoinRoot.mk p (adjust p (strip p d)) ≠ 0 := by
  have hp : Irreducible p := Fact.out
  have ht := (strip_spec (p := p) hd).2
  have hn : strip p d ≠ 0 := fun h => ht (h ▸ dvd_zero _)
  have hu := isUnit_C.mpr (isUnit_iff_ne_zero.mpr
    (mul_ne_zero (leadingCoeff_ne_zero.mpr hn)
      (pow_ne_zero (strip p d).natDegree (neg_ne_zero.mpr (leadingCoeff_ne_zero.mpr hp.ne_zero)))))
  exact mt AdjoinRoot.mk_eq_zero.mp (mt hu.dvd_mul_right.mp ht)

theorem value_mul {d e : K[X]} (hd : d ≠ 0) (he : e ≠ 0) :
    value p (d*e) = value p d + value p e := by
  have h (u : K[X]) (hu : u ≠ 0) : strip p u ≠ 0 :=
    fun eq => (strip_spec (p := p) hu).2 (eq ▸ dvd_zero _)
  unfold value
  rw [strip_mul hd he, adjust_mul (h d hd) (h e he), map_mul,
    sc_mul (residue_ne hd) (residue_ne he)]

theorem value_C (p : K[X]) [Fact (Irreducible p)] {u : K} (hu : u ≠ 0) :
    value p (C u) = 0 := by
  have hp : Irreducible p := Fact.out
  have h : ¬p ∣ C u :=
    fun hd => hp.not_isUnit (isUnit_of_dvd_unit hd (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hu)))
  rw [value,strip_id h,adjust,leadingCoeff_C,natDegree_C,pow_zero,mul_one,
    ← sq,map_pow,sc_sq]

theorem value_branch (p : K[X]) [Fact (Irreducible p)] : value p p = 0 := by
  rw [value,strip_self,adjust,leadingCoeff_one,natDegree_one,pow_zero,
    mul_one,map_one,mul_one,map_one]
  simpa only [one_pow] using sc_sq (1 : AdjoinRoot p)

theorem value_assoc {d e : K[X]} (hd : d ≠ 0) (he : Associated d e) :
    value p d = value p e := by
  obtain ⟨u,rfl⟩ := he
  obtain ⟨a,ha,eq⟩ := Polynomial.isUnit_iff.mp u.isUnit
  rw [value_mul hd u.ne_zero, ← eq, value_C p (isUnit_iff_ne_zero.mp ha)]
  exact (add_zero (value p d)).symm

end F711.Descent
end
