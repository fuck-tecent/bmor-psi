import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.PrimePowerGauss

/- Fourier inversion, the decomposition by primitive denominator, and the Chinese
remainder argument generalize the proof in NinePrimeCubes.Local to arbitrary
numbers of summands and exponents. -/
namespace KawadaGauss
open Finset
open scoped ArithmeticFunction
noncomputable section
variable (degree arity : ℕ)

/-- The complete power exponential sum over the reduced residue system. -/
def unitGauss (q a : ℕ) : ℂ :=
  ∑ r ∈ (range q).filter (fun r => Nat.Coprime r q),
    phase ((a : ℝ) / (q : ℝ) * (r : ℝ) ^ degree)

/-- Normalized contribution of a single frequency. -/
def normalizedFrequency (q n a : ℕ) : ℂ :=
  (unitGauss degree q a / (q.totient : ℂ)) ^ arity * phase (-(a : ℝ) * (n : ℝ) / (q : ℝ))

/-- Contribution of the primitive frequencies of a given denominator. -/
def singularTerm (q n : ℕ) : ℂ :=
  ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q), normalizedFrequency degree arity q n a

@[simp] theorem singularTerm_one (n : ℕ) : singularTerm degree arity 1 n = 1 := by
  simp [singularTerm, normalizedFrequency, unitGauss, phase]

private theorem stdAddChar_nat_pow {q : ℕ} [NeZero q] (a r : ℕ) :
    ZMod.stdAddChar ((a : ZMod q) * (r : ZMod q) ^ degree) = phase ((a : ℝ) / q * (r : ℝ) ^ degree) := by
  rw [show (a : ZMod q) * (r : ZMod q) ^ degree =
    (((a : ℤ) * (r : ℤ) ^ degree : ℤ) : ZMod q) by simp, stdAddChar_eq_phase]
  push_cast
  congr 1
  ring

theorem unitGauss_eq_char {q : ℕ} [NeZero q] (a : ℕ) :
    unitGauss degree q a = unitGaussChar degree (a : ZMod q) := by
  classical
  symm
  unfold unitGauss unitGaussChar
  refine sum_bij (fun u _ => (u : ZMod q).val) ?_ ?_ ?_ ?_
  · intro u _
    exact mem_filter.mpr ⟨mem_range.mpr (u : ZMod q).val_lt, ZMod.val_coe_unit_coprime u⟩
  · intro u _ v _ h
    exact Units.ext (ZMod.val_injective q h)
  · intro r hr
    obtain ⟨hr, hcop⟩ := mem_filter.mp hr
    refine ⟨ZMod.unitOfCoprime r hcop, mem_univ _, ?_⟩
    exact ZMod.val_natCast_of_lt (mem_range.mp hr)
  · intro u _
    simpa only [ZMod.natCast_zmod_val] using stdAddChar_nat_pow degree (q := q) a (u : ZMod q).val

/-- Ordered representations of a residue by powers of units. -/
def unitPowerCount {q : ℕ} [NeZero q] (n : ZMod q) : ℕ :=
  (univ.filter (fun x : Fin arity → (ZMod q)ˣ => ∑ i, (x i : ZMod q) ^ degree = n)).card

theorem unitPowerCount_pos {q : ℕ} [NeZero q] {n : ZMod q}
    (h : ∃ x : Fin arity → ZMod q, (∀ i, IsUnit (x i)) ∧ (∑ i, x i ^ degree) = n) :
    0 < unitPowerCount degree arity n := by
  obtain ⟨x, hx, hsum⟩ := h
  apply card_pos.mpr
  exact ⟨fun i => (hx i).unit, mem_filter.mpr ⟨mem_univ _, by simpa using hsum⟩⟩

/-- Complete Fourier inversion for the unit power count. -/
theorem unitPowerCount_fourier {q : ℕ} [NeZero q] (n : ZMod q) :
    ∑ a : ZMod q, unitGaussChar degree a ^ arity * ZMod.stdAddChar (-(a * n)) =
      (q : ℂ) * unitPowerCount degree arity n := by
  classical
  have hprod (a : ZMod q) (t : Finset (Fin arity)) (x : Fin arity → (ZMod q)ˣ) :
      ∏ i ∈ t, ZMod.stdAddChar (a * (x i : ZMod q) ^ degree) =
        ZMod.stdAddChar (a * ∑ i ∈ t, (x i : ZMod q) ^ degree) := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert i t hi ih => rw [prod_insert hi, sum_insert hi, mul_add, AddChar.map_add_eq_mul, ih]
  simp_rw [unitGaussChar, Fintype.sum_pow, sum_mul, hprod,
    ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← mul_sub]
  rw [sum_comm]
  simp_rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q), ZMod.card, sub_eq_zero]
  rw [unitPowerCount, ← nsmul_eq_mul', ← sum_const, sum_filter]
  simp [apply_ite]

private theorem normalizedFrequency_scale {g d : ℕ} (hg : 0 < g) (hd : 0 < d) (n a : ℕ) :
    normalizedFrequency degree arity (g * d) n (g * a) = normalizedFrequency degree arity d n a := by
  classical
  let _ : NeZero d := ⟨hd.ne'⟩
  let _ : NeZero (g * d) := ⟨(Nat.mul_pos hg hd).ne'⟩
  let hdiv : d ∣ g * d := dvd_mul_left d g
  let f := ZMod.unitsMap hdiv
  have hsur := ZMod.unitsMap_surjective hdiv
  let F (u : (ZMod d)ˣ) := ((univ : Finset (ZMod (g * d))ˣ).filter fun x => f x = u)
  let K := (F 1).card
  have hcard (u : (ZMod d)ˣ) : (F u).card = K := by
    have h := MonoidHom.card_fiber_eq_of_mem_range f (hsur u) ⟨1, map_one f⟩
    simpa [Nat.card_eq_fintype_card, F, K] using h
  have htot : (g * d).totient = d.totient * K := by
    have h := card_eq_sum_card_fiberwise (s := univ) (t := univ)
      (f := f) (fun x _ => mem_univ (f x))
    change (univ : Finset (ZMod (g * d))ˣ).card = ∑ u, (F u).card at h
    simpa only [hcard, card_univ, ZMod.card_units_eq_totient, sum_const, smul_eq_mul] using h
  have hK : (K : ℂ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr fun h =>
      (Nat.totient_pos.mpr (Nat.mul_pos hg hd)).ne' (by simp [htot, h])
  have hgR : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg.ne'
  have hchar (x : (ZMod (g * d))ˣ) :
      ZMod.stdAddChar (((g * a : ℕ) : ZMod (g * d)) * (x : ZMod (g * d)) ^ degree) =
        ZMod.stdAddChar ((a : ZMod d) * ((f x) : ZMod d) ^ degree) := by
    let r := (x : ZMod (g * d)).val
    have hr : (r : ZMod (g * d)) = x := ZMod.natCast_zmod_val _
    have hr' : (r : ZMod d) = (f x : ZMod d) := by
      exact (map_natCast (ZMod.castHom hdiv (ZMod d)) r).symm.trans
        (congrArg (ZMod.castHom hdiv (ZMod d)) hr)
    rw [← hr, ← hr', stdAddChar_nat_pow, stdAddChar_nat_pow]
    push_cast
    rw [mul_div_mul_left _ _ hgR]
  have hgauss : unitGauss degree (g * d) (g * a) = (K : ℂ) * unitGauss degree d a := by
    rw [unitGauss_eq_char, unitGauss_eq_char]
    unfold unitGaussChar
    simp_rw [hchar]
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := f) (fun x _ => mem_univ (f x))]
    change (∑ u, ∑ x ∈ F u, ZMod.stdAddChar ((a : ZMod d) * ((f x) : ZMod d) ^ degree)) = _
    rw [mul_sum]
    refine sum_congr rfl fun u _ => ?_
    calc
      _ = ∑ _x ∈ F u, ZMod.stdAddChar ((a : ZMod d) * (u : ZMod d) ^ degree) := by
        apply sum_congr rfl
        intro x hx
        rw [(mem_filter.mp hx).2]
      _ = _ := by rw [sum_const, nsmul_eq_mul, hcard]
  rw [normalizedFrequency, normalizedFrequency, hgauss, htot, Nat.cast_mul, mul_comm (d.totient : ℂ),
    mul_div_mul_left _ _ hK]
  congr 2
  push_cast
  rw [show -(g * (a : ℝ)) * n = g * (-(a : ℝ) * n) by ring, mul_div_mul_left _ _ hgR]

private theorem sum_frequency_gcd {g d : ℕ} (hg : 0 < g) (hd : 0 < d) (n : ℕ) :
    ∑ a ∈ (range (g * d)).filter (fun a => (g * d).gcd a = g), normalizedFrequency degree arity (g * d) n a =
      singularTerm degree arity d n := by
  symm
  unfold singularTerm
  refine sum_bij (fun a _ => g * a) ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨hlt, hcop⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨mem_range.mpr ((Nat.mul_lt_mul_left hg).mpr (mem_range.mp hlt)), ?_⟩
    rw [Nat.gcd_mul_left, hcop.symm.gcd_eq_one, mul_one]
  · intro a _ b _ he
    exact Nat.eq_of_mul_eq_mul_left hg he
  · intro b hb
    obtain ⟨hbl, hgcd⟩ := mem_filter.mp hb
    have hbdiv : g ∣ b := hgcd ▸ Nat.gcd_dvd_right (g * d) b
    obtain ⟨a, rfl⟩ := hbdiv
    rw [Nat.gcd_mul_left, Nat.mul_eq_left hg.ne'] at hgcd
    exact ⟨a, mem_filter.mpr ⟨mem_range.mpr ((Nat.mul_lt_mul_left hg).mp (mem_range.mp hbl)),
      Nat.Coprime.symm hgcd⟩, rfl⟩
  · intro a _
    exact (normalizedFrequency_scale degree arity hg hd n a).symm

/-- The normalized Fourier count is the divisor sum of the primitive terms. -/
theorem sum_divisors_singularTerm {q : ℕ} [NeZero q] (n : ℕ) :
    ∑ d ∈ q.divisors, singularTerm degree arity d n = (q : ℂ) * unitPowerCount degree arity (n : ZMod q) / (q.totient : ℂ) ^ arity := by
  classical
  have htot : ∑ a ∈ range q, normalizedFrequency degree arity q n a =
      (q : ℂ) * unitPowerCount degree arity (n : ZMod q) / (q.totient : ℂ) ^ arity := by
    rw [← unitPowerCount_fourier, sum_div]
    symm
    refine sum_bij (fun a _ => a.val) (fun a _ => mem_range.mpr a.val_lt)
      (fun _ _ _ _ h => ZMod.val_injective q h) ?_ ?_
    · intro a ha
      exact ⟨(a : ZMod q), mem_univ _, ZMod.val_natCast_of_lt (mem_range.mp ha)⟩
    · intro a _
      rw [normalizedFrequency, unitGauss_eq_char, ZMod.natCast_zmod_val, div_pow]
      rw [show -(a * (n : ZMod q)) = ((-((a.val : ℤ) * (n : ℤ)) : ℤ) : ZMod q) by simp,
        stdAddChar_eq_phase]
      push_cast
      ring_nf
  rw [← htot, ← Nat.sum_div_divisors q (fun d => singularTerm degree arity d n)]
  have hf : ∀ a ∈ range q, q.gcd a ∈ q.divisors := fun a _ =>
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, NeZero.ne q⟩
  rw [← sum_fiberwise_of_maps_to hf (normalizedFrequency degree arity q n)]
  apply sum_congr rfl
  intro g hg
  obtain ⟨d, hqd⟩ := Nat.dvd_of_mem_divisors hg
  have hg' := Nat.pos_of_mem_divisors hg
  subst q
  rw [Nat.mul_div_cancel_left _ hg']
  exact (sum_frequency_gcd degree arity hg' (Nat.pos_of_mul_pos_left (NeZero.pos (g * d))) n).symm

theorem unitPowerCount_mul {u v : ℕ} [NeZero u] [NeZero v] (h : u.Coprime v) (n : ℕ) :
    unitPowerCount degree arity (n : ZMod (u * v)) =
      unitPowerCount degree arity (n : ZMod u) * unitPowerCount degree arity (n : ZMod v) := by
  classical
  let crt := ZMod.chineseRemainder h
  let e := (Units.mapEquiv crt.toMulEquiv).trans MulEquiv.prodUnits
  let Sol (R : Type) [CommSemiring R] := {x : Fin arity → Rˣ // ∑ i, (x i : R) ^ degree = n}
  have mapSol {R T : Type} [CommSemiring R] [CommSemiring T]
      (f : R →+* T) (x : Sol R) : ∑ i, f (x.val i : R) ^ degree = n := by
    simpa only [map_sum, map_pow, map_natCast] using congrArg f x.property
  have he (x : (ZMod (u * v))ˣ) :
      ((↑(e x).1 : ZMod u), (↑(e x).2 : ZMod v)) = crt (↑x : ZMod (u * v)) := rfl
  have he' (x : (ZMod u)ˣ × (ZMod v)ˣ) :
      crt (↑(e.symm x) : ZMod (u * v)) = (↑x.1, ↑x.2) := by
    rw [← he, MulEquiv.apply_symm_apply]
  let solEquiv : Sol (ZMod (u * v)) ≃ Sol (ZMod u) × Sol (ZMod v) := {
    toFun := fun x =>
      (⟨fun i => (e (x.val i)).1, mapSol ((RingHom.fst _ _).comp crt.toRingHom) x⟩,
       ⟨fun i => (e (x.val i)).2, mapSol ((RingHom.snd _ _).comp crt.toRingHom) x⟩)
    invFun := fun (x, y) => ⟨fun i => e.symm (x.val i, y.val i), by
      apply crt.injective
      simp only [map_sum, map_pow, he', map_natCast]
      apply Prod.ext
      · simpa [Prod.fst_sum] using x.property
      · simpa [Prod.snd_sum] using y.property⟩
    left_inv := fun x => by
      apply Subtype.ext
      funext i
      exact e.symm_apply_apply (x.val i)
    right_inv := fun (x, y) => by
      apply Prod.ext <;> apply Subtype.ext <;> funext i
      · exact congrArg Prod.fst (e.apply_symm_apply (x.val i, y.val i))
      · exact congrArg Prod.snd (e.apply_symm_apply (x.val i, y.val i)) }
  simpa only [Sol, Fintype.card_prod, Fintype.card_subtype, unitPowerCount] using
    Fintype.card_congr solEquiv

def singularCoefficient (n : ℕ) : ArithmeticFunction ℂ :=
  ⟨fun q => singularTerm degree arity q n, by simp [singularTerm]⟩

theorem isMultiplicative_singularCoefficient (n : ℕ) :
    (singularCoefficient degree arity n).IsMultiplicative := by
  let A := singularCoefficient degree arity n
  let F := (ArithmeticFunction.zeta : ArithmeticFunction ℂ) * A
  have hF {q : ℕ} [NeZero q] :
      F q = (q : ℂ) * unitPowerCount degree arity (n : ZMod q) / (q.totient : ℂ) ^ arity := by
    rw [show F q = ∑ d ∈ q.divisors, A d from ArithmeticFunction.coe_zeta_mul_apply]
    exact sum_divisors_singularTerm degree arity n
  have hFmul : F.IsMultiplicative := by
    constructor
    · rw [show F 1 = ∑ d ∈ (1 : ℕ).divisors, A d from ArithmeticFunction.coe_zeta_mul_apply]
      simp [A, singularCoefficient]
    · intro u v huv
      obtain rfl | hu := Nat.eq_zero_or_pos u
      · simp
      obtain rfl | hv := Nat.eq_zero_or_pos v
      · simp
      let _ : NeZero u := ⟨hu.ne'⟩
      let _ : NeZero v := ⟨hv.ne'⟩
      rw [hF, hF, hF, unitPowerCount_mul degree arity huv, Nat.totient_mul huv, Nat.cast_mul,
        Nat.cast_mul, Nat.cast_mul, mul_pow]
      ring
  have hA : A = (ArithmeticFunction.moebius : ArithmeticFunction ℂ) * F := by
    simp only [F, ← mul_assoc, ArithmeticFunction.coe_moebius_mul_coe_zeta, one_mul]
  change A.IsMultiplicative
  rw [hA]
  exact ArithmeticFunction.isMultiplicative_moebius.intCast.mul hFmul

end
end KawadaGauss
