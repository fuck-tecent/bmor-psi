import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book008Density

-- ValuedFieldTheory.Valuation.Henselian.Factorization.Basic
section
noncomputable section

open scoped Polynomial

namespace AlgebraicNumberTheory
namespace Valuations

theorem henselFactorization_map_mul_add_mul
    {R k : Type*} [CommSemiring R] [CommSemiring k] (φ : R →+* k)
    (a b g h : R[X]) :
    (a * g + b * h).map φ = a.map φ * g.map φ + b.map φ * h.map φ := by
  simp [Polynomial.map_add, Polynomial.map_mul]

theorem henselFactorization_map_sub_mul
    {R k : Type*} [CommRing R] [CommRing k] (φ : R →+* k)
    (f g h : R[X]) :
    (f - g * h).map φ = f.map φ - g.map φ * h.map φ := by
  simp [Polynomial.map_sub, Polynomial.map_mul]

theorem henselFactorization_map_mul_sub_self
    {R k : Type*} [CommRing R] [CommRing k] (φ : R →+* k)
    (P F : R[X]) :
    (P * F - F).map φ = P.map φ * F.map φ - F.map φ := by
  simp [Polynomial.map_sub, Polynomial.map_mul]

theorem henselFactorization_map_mul_sub
    {R k : Type*} [CommRing R] [CommRing k] (φ : R →+* k)
    (g q A : R[X]) :
    (g * q - A).map φ = g.map φ * q.map φ - A.map φ := by
  simp [Polynomial.map_sub, Polynomial.map_mul]

theorem henselFactorization_map_mul_add_mul_sub
    {R k : Type*} [CommRing R] [CommRing k] (φ : R →+* k)
    (g h q p fn : R[X]) :
    (g * q + h * p - fn).map φ =
      g.map φ * q.map φ + h.map φ * p.map φ - fn.map φ := by
  simp [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul]

theorem henselFactorization_generator_mem_maximalIdeal_of_eq
    {R : Type*} [CommRing R] [IsLocalRing R] {π : R}
    (hπ : IsLocalRing.maximalIdeal R = Ideal.span ({π} : Set R)) :
    π ∈ IsLocalRing.maximalIdeal R := by
  rw [hπ]
  exact Ideal.mem_span_singleton_self π

theorem henselFactorization_maximalIdeal_le_span_of_eq
    {R : Type*} [CommRing R] [IsLocalRing R] {π : R}
    (hπ : IsLocalRing.maximalIdeal R = Ideal.span ({π} : Set R)) :
    IsLocalRing.maximalIdeal R ≤ Ideal.span ({π} : Set R) := by
  simp [hπ]

theorem henselFactorization_principal_maximal_mem_le_of_eq
    {R : Type*} [CommRing R] [IsLocalRing R] {π : R}
    (hπ : IsLocalRing.maximalIdeal R = Ideal.span ({π} : Set R)) :
    π ∈ IsLocalRing.maximalIdeal R ∧
      IsLocalRing.maximalIdeal R ≤ Ideal.span ({π} : Set R) := by
  exact ⟨henselFactorization_generator_mem_maximalIdeal_of_eq hπ,
    henselFactorization_maximalIdeal_le_span_of_eq hπ⟩

theorem henselFactorization_exists_polynomial_lift_degree_eq
    {R k : Type*} [CommRing R] [CommRing k] (φ : R →+* k)
    (hφ : Function.Surjective φ) (fbar : k[X]) :
    ∃ f : R[X], f.map φ = fbar ∧ f.degree = fbar.degree := by
  have hlifts : fbar ∈ Polynomial.lifts φ := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact hφ (fbar.coeff n)
  rcases Polynomial.exists_degree_eq_of_mem_lifts hlifts with
    ⟨f, hmap, hdegree⟩
  exact ⟨f, hmap, hdegree⟩

theorem henselFactorization_exists_polynomial_lift_natDegree_eq
    {R k : Type*} [CommRing R] [CommRing k] (φ : R →+* k)
    (hφ : Function.Surjective φ) (fbar : k[X]) :
    ∃ f : R[X], f.map φ = fbar ∧ f.natDegree = fbar.natDegree := by
  rcases henselFactorization_exists_polynomial_lift_degree_eq φ hφ fbar with
    ⟨f, hmap, hdegree⟩
  exact ⟨f, hmap, Polynomial.natDegree_eq_of_degree_eq hdegree⟩

theorem henselFactorization_lift_leadingCoeff_isUnit_of_natDegree_eq
    {R : Type*} [CommRing R] [IsLocalRing R]
    {g0 : R[X]} {gbar : (IsLocalRing.ResidueField R)[X]}
    (hg0 : g0.map (IsLocalRing.residue R) = gbar)
    (hdegree : g0.natDegree = gbar.natDegree)
    (hlead : gbar.leadingCoeff ≠ 0) :
    IsUnit g0.leadingCoeff := by
  have hcoeff :=
    congrArg (fun P : (IsLocalRing.ResidueField R)[X] =>
      P.coeff gbar.natDegree) hg0
  have hres_lead :
      IsLocalRing.residue R g0.leadingCoeff = gbar.leadingCoeff := by
    change (g0.map (IsLocalRing.residue R)).coeff gbar.natDegree =
      gbar.coeff gbar.natDegree at hcoeff
    rw [Polynomial.coeff_map] at hcoeff
    change IsLocalRing.residue R (g0.coeff g0.natDegree) =
      gbar.coeff gbar.natDegree
    rw [hdegree]
    exact hcoeff
  have hres_ne : IsLocalRing.residue R g0.leadingCoeff ≠ 0 := by
    rw [hres_lead]
    exact hlead
  exact (IsLocalRing.residue_ne_zero_iff_isUnit g0.leadingCoeff).1 hres_ne

theorem henselFactorization_monic_normalization_of_unit_leadingCoeff
    {R : Type*} [CommRing R] {g : R[X]} (hunit : IsUnit g.leadingCoeff) :
    ∃ u : Rˣ,
      (u : R) = g.leadingCoeff ∧
        (Polynomial.C ((u⁻¹ : Rˣ) : R) * g).Monic ∧
          (Polynomial.C ((u⁻¹ : Rˣ) : R) * g).degree = g.degree ∧
            (Polynomial.C ((u⁻¹ : Rˣ) : R) * g).natDegree = g.natDegree := by
  rcases hunit with ⟨u, hu⟩
  have hinvUnit : IsUnit (((u⁻¹ : Rˣ) : R)) := ⟨u⁻¹, rfl⟩
  refine ⟨u, hu, ?_, ?_, ?_⟩
  · exact Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one
      (p := g) (b := ((u⁻¹ : Rˣ) : R)) (Units.inv_mul_of_eq (u := u) hu)
  · exact Polynomial.degree_C_mul_of_isUnit hinvUnit g
  · exact Polynomial.natDegree_C_mul_of_isUnit hinvUnit g

theorem henselFactorization_exists_bezout_lifts
    {R k : Type*} [CommRing R] [CommRing k] (φ : R →+* k)
    (hφ : Function.Surjective φ)
    {gbar hbar : k[X]} (hcop : IsCoprime gbar hbar)
    {g0 h0 : R[X]} (hg0 : g0.map φ = gbar) (hh0 : h0.map φ = hbar) :
    ∃ a b : R[X], (a * g0 + b * h0).map φ = 1 := by
  rcases hcop with ⟨abar, bbar, hbezout⟩
  rcases henselFactorization_exists_polynomial_lift_degree_eq φ hφ abar with
    ⟨a, ha, _⟩
  rcases henselFactorization_exists_polynomial_lift_degree_eq φ hφ bbar with
    ⟨b, hb, _⟩
  refine ⟨a, b, ?_⟩
  calc
    (a * g0 + b * h0).map φ =
        a.map φ * g0.map φ + b.map φ * h0.map φ := by
      exact henselFactorization_map_mul_add_mul φ a b g0 h0
    _ = abar * gbar + bbar * hbar := by
      rw [ha, hb, hg0, hh0]
    _ = 1 := hbezout

theorem henselFactorization_map_eq_zero_iff_coeff_mem_ker
    {R k : Type*} [CommRing R] [CommRing k] (φ : R →+* k) (P : R[X]) :
    P.map φ = 0 ↔ ∀ n : ℕ, P.coeff n ∈ RingHom.ker φ := by
  constructor
  · intro h n
    rw [RingHom.mem_ker]
    have hcoeff := congrArg (fun Q : k[X] => Q.coeff n) h
    simpa [Polynomial.coeff_map] using hcoeff
  · intro h
    ext n
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    exact RingHom.mem_ker.mp (h n)

theorem henselFactorization_map_eq_iff_sub_coeff_mem_ker
    {R k : Type*} [CommRing R] [CommRing k] (φ : R →+* k) (P Q : R[X]) :
    P.map φ = Q.map φ ↔ ∀ n : ℕ, (P - Q).coeff n ∈ RingHom.ker φ := by
  rw [← sub_eq_zero, ← Polynomial.map_sub]
  exact henselFactorization_map_eq_zero_iff_coeff_mem_ker φ (P - Q)

theorem henselFactorization_mem_ker_quotient_mk_iff
    {R : Type*} [CommRing R] (I : Ideal R) (x : R) :
    x ∈ RingHom.ker (Ideal.Quotient.mk I) ↔ x ∈ I := by
  rw [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]

theorem henselFactorization_map_quotient_eq_zero_iff_coeff_mem
    {R : Type*} [CommRing R] (I : Ideal R) (P : R[X]) :
    P.map (Ideal.Quotient.mk I) = 0 ↔ ∀ n : ℕ, P.coeff n ∈ I := by
  rw [henselFactorization_map_eq_zero_iff_coeff_mem_ker]
  constructor
  · intro h n
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact RingHom.mem_ker.mp (h n)
  · intro h n
    rw [RingHom.mem_ker]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h n)

theorem henselFactorization_quotient_map_coeff_eq_zero_iff_coeff_mem
    {R : Type*} [CommRing R] (I : Ideal R) (P : R[X]) (n : ℕ) :
    (P.map (Ideal.Quotient.mk I)).coeff n = 0 ↔ P.coeff n ∈ I := by
  rw [Polynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem]

theorem henselFactorization_map_quotient_eq_iff_sub_coeff_mem
    {R : Type*} [CommRing R] (I : Ideal R) (P Q : R[X]) :
    P.map (Ideal.Quotient.mk I) = Q.map (Ideal.Quotient.mk I) ↔
      ∀ n : ℕ, (P - Q).coeff n ∈ I := by
  rw [henselFactorization_map_eq_iff_sub_coeff_mem_ker]
  constructor
  · intro h n
    exact (henselFactorization_mem_ker_quotient_mk_iff I _).1 (h n)
  · intro h n
    exact (henselFactorization_mem_ker_quotient_mk_iff I _).2 (h n)

theorem henselFactorization_coeff_mem_ker_sub_mul_of_lifts
    {R k : Type*} [CommRing R] [CommRing k] (φ : R →+* k)
    {f g0 h0 : R[X]} {gbar hbar : k[X]}
    (hfbar : f.map φ = gbar * hbar)
    (hg0 : g0.map φ = gbar) (hh0 : h0.map φ = hbar) :
    ∀ n : ℕ, (f - g0 * h0).coeff n ∈ RingHom.ker φ := by
  have hmap : (f - g0 * h0).map φ = 0 := by
    calc
      (f - g0 * h0).map φ = f.map φ - g0.map φ * h0.map φ := by
        exact henselFactorization_map_sub_mul φ f g0 h0
      _ = gbar * hbar - gbar * hbar := by
        rw [hfbar, hg0, hh0]
      _ = 0 := by simp
  exact (henselFactorization_map_eq_zero_iff_coeff_mem_ker φ _).1 hmap

theorem henselFactorization_coeff_mem_maximalIdeal_sub_mul_of_residue_lifts
    {R : Type*} [CommRing R] [IsLocalRing R]
    {f g0 h0 : R[X]} {gbar hbar : (IsLocalRing.ResidueField R)[X]}
    (hfbar : f.map (IsLocalRing.residue R) = gbar * hbar)
    (hg0 : g0.map (IsLocalRing.residue R) = gbar)
    (hh0 : h0.map (IsLocalRing.residue R) = hbar) :
    ∀ n : ℕ, (f - g0 * h0).coeff n ∈ IsLocalRing.maximalIdeal R := by
  intro n
  have hker :
      (f - g0 * h0).coeff n ∈ RingHom.ker (IsLocalRing.residue R) :=
    henselFactorization_coeff_mem_ker_sub_mul_of_lifts
      (IsLocalRing.residue R) hfbar hg0 hh0 n
  rwa [IsLocalRing.ker_residue] at hker

theorem henselFactorization_coeff_mem_ker_sub_one_of_map_eq_one
    {R k : Type*} [CommRing R] [CommRing k] (φ : R →+* k)
    {P : R[X]} (hP : P.map φ = 1) :
    ∀ n : ℕ, (P - 1).coeff n ∈ RingHom.ker φ := by
  have hmap : (P - 1).map φ = 0 := by
    calc
      (P - 1).map φ = P.map φ - 1 := by
        simp [Polynomial.map_sub]
      _ = 0 := by
        rw [hP]
        simp
  exact (henselFactorization_map_eq_zero_iff_coeff_mem_ker φ _).1 hmap

theorem henselFactorization_coeff_mem_maximalIdeal_sub_one_of_bezout_lift
    {R : Type*} [CommRing R] [IsLocalRing R]
    {a b g0 h0 : R[X]}
    (hbez : (a * g0 + b * h0).map (IsLocalRing.residue R) = 1) :
    ∀ n : ℕ, (a * g0 + b * h0 - 1).coeff n ∈
      IsLocalRing.maximalIdeal R := by
  intro n
  have hker :
      (a * g0 + b * h0 - 1).coeff n ∈
        RingHom.ker (IsLocalRing.residue R) :=
    henselFactorization_coeff_mem_ker_sub_one_of_map_eq_one
      (IsLocalRing.residue R) hbez n
  rwa [IsLocalRing.ker_residue] at hker

theorem henselFactorization_division_by_monic_degree_lt
    {R : Type*} [CommRing R] [Nontrivial R] (F g : R[X]) (hg : g.Monic) :
    ∃ q p : R[X], F = g * q + p ∧ p.degree < g.degree := by
  refine ⟨F /ₘ g, F %ₘ g, ?_, ?_⟩
  · calc
      F = F %ₘ g + g * (F /ₘ g) := by
        exact (Polynomial.modByMonic_add_div F g).symm
      _ = g * (F /ₘ g) + F %ₘ g := by
        ring
  · exact Polynomial.degree_modByMonic_lt F hg

theorem henselFactorization_division_by_unit_leading_degree_lt
    {R : Type*} [CommRing R] [Nontrivial R] (F g : R[X])
    (hunit : IsUnit g.leadingCoeff) :
    ∃ q p : R[X], F = g * q + p ∧ p.degree < g.degree := by
  rcases henselFactorization_monic_normalization_of_unit_leadingCoeff
    (g := g) hunit with
    ⟨u, _hu, hmonic, hdegree, _hnatDegree⟩
  rcases henselFactorization_division_by_monic_degree_lt F
    (Polynomial.C ((u⁻¹ : Rˣ) : R) * g) hmonic with
    ⟨q, p, hdiv, hpdeg⟩
  refine ⟨Polynomial.C ((u⁻¹ : Rˣ) : R) * q, p, ?_, ?_⟩
  · calc
      F = (Polynomial.C ((u⁻¹ : Rˣ) : R) * g) * q + p := hdiv
      _ = g * (Polynomial.C ((u⁻¹ : Rˣ) : R) * q) + p := by
        ring
  · rwa [hdegree] at hpdeg

theorem henselFactorization_division_by_lifted_factor_degree_lt
    {R : Type*} [CommRing R] [IsLocalRing R]
    {g0 : R[X]} {gbar : (IsLocalRing.ResidueField R)[X]}
    (hg0 : g0.map (IsLocalRing.residue R) = gbar)
    (hdegree : g0.natDegree = gbar.natDegree)
    (hlead : gbar.leadingCoeff ≠ 0) (F : R[X]) :
    ∃ q p : R[X], F = g0 * q + p ∧ p.degree < g0.degree := by
  exact henselFactorization_division_by_unit_leading_degree_lt F g0
    (henselFactorization_lift_leadingCoeff_isUnit_of_natDegree_eq hg0 hdegree hlead)

theorem henselFactorization_correction_identity_after_division
    {R : Type*} [CommSemiring R] {a b g0 h0 fn q p : R[X]}
    (hdiv : b * fn = g0 * q + p) :
    g0 * (a * fn + h0 * q) + h0 * p = (a * g0 + b * h0) * fn := by
  calc
    g0 * (a * fn + h0 * q) + h0 * p =
        a * g0 * fn + h0 * (g0 * q + p) := by
      ring
    _ = a * g0 * fn + h0 * (b * fn) := by
      rw [← hdiv]
    _ = (a * g0 + b * h0) * fn := by
      ring

theorem henselFactorization_correction_congruence_after_division
    {R k : Type*} [CommRing R] [CommRing k] (φ : R →+* k)
    {a b g0 h0 fn q p : R[X]}
    (hbez : (a * g0 + b * h0).map φ = 1)
    (hdiv : b * fn = g0 * q + p) :
    ∀ n : ℕ,
      (g0 * (a * fn + h0 * q) + h0 * p - fn).coeff n ∈ RingHom.ker φ := by
  have halg :=
    henselFactorization_correction_identity_after_division
      (a := a) (h0 := h0) hdiv
  have hmap :
      (g0 * (a * fn + h0 * q) + h0 * p - fn).map φ = 0 := by
    calc
      (g0 * (a * fn + h0 * q) + h0 * p - fn).map φ =
          (((a * g0 + b * h0) * fn - fn).map φ) := by
        rw [halg]
      _ = (a * g0 + b * h0).map φ * fn.map φ - fn.map φ := by
        exact henselFactorization_map_mul_sub_self φ (a * g0 + b * h0) fn
      _ = 0 := by
        rw [hbez]
        simp
  exact (henselFactorization_map_eq_zero_iff_coeff_mem_ker φ _).1 hmap

theorem henselFactorization_correction_congruence_span_singleton_after_division
    {R : Type*} [CommRing R] {π : R}
    {a b g0 h0 fn q p e : R[X]}
    (hbez : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hdiv : b * fn = g0 * q + p) :
    ∀ n : ℕ,
      (g0 * (a * fn + h0 * q) + h0 * p - fn).coeff n ∈
        Ideal.span ({π} : Set R) := by
  have halg :=
    henselFactorization_correction_identity_after_division
      (a := a) (h0 := h0) hdiv
  have hfactor :
      g0 * (a * fn + h0 * q) + h0 * p - fn =
        Polynomial.C π * (e * fn) := by
    calc
      g0 * (a * fn + h0 * q) + h0 * p - fn =
          (a * g0 + b * h0 - 1) * fn := by
        rw [halg]
        ring
      _ = Polynomial.C π * (e * fn) := by
        rw [hbez]
        ring
  intro n
  rw [hfactor, Polynomial.coeff_C_mul, Ideal.mem_span_singleton]
  exact dvd_mul_right π ((e * fn).coeff n)

theorem henselFactorization_correction_mem_maximalIdeal_after_division
    {R : Type*} [CommRing R] [IsLocalRing R]
    {a b g0 h0 fn q p : R[X]}
    (hbez : (a * g0 + b * h0).map (IsLocalRing.residue R) = 1)
    (hdiv : b * fn = g0 * q + p) :
    ∀ n : ℕ,
      (g0 * (a * fn + h0 * q) + h0 * p - fn).coeff n ∈
        IsLocalRing.maximalIdeal R := by
  intro n
  have hker :
      (g0 * (a * fn + h0 * q) + h0 * p - fn).coeff n ∈
        RingHom.ker (IsLocalRing.residue R) :=
    henselFactorization_correction_congruence_after_division
      (IsLocalRing.residue R) hbez hdiv n
  rwa [IsLocalRing.ker_residue] at hker

end Valuations
end AlgebraicNumberTheory

end
end


-- ValuedFieldTheory.Valuation.Henselian.Factorization.Truncation
section
noncomputable section

open scoped Polynomial
open scoped BigOperators

namespace AlgebraicNumberTheory
namespace Valuations

def henselFactorization_lowPart {R : Type*} [Semiring R] (N : ℕ) (P : R[X]) : R[X] :=
  Finset.sum (Finset.range (N + 1)) fun i => Polynomial.monomial i (P.coeff i)

theorem henselFactorization_lowPart_coeff_of_le
    {R : Type*} [Semiring R] {N n : ℕ} (P : R[X]) (hn : n ≤ N) :
    (henselFactorization_lowPart N P).coeff n = P.coeff n := by
  classical
  unfold henselFactorization_lowPart
  rw [Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single n]
  · simp
  · intro b _hb hbn
    simp [Polynomial.coeff_monomial, hbn]
  · intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))

theorem henselFactorization_lowPart_coeff_eq_zero_of_lt
    {R : Type*} [Semiring R] {N n : ℕ} (P : R[X]) (hn : N < n) :
    (henselFactorization_lowPart N P).coeff n = 0 := by
  classical
  unfold henselFactorization_lowPart
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero ?_
  intro b hb
  have hbn : b ≠ n := by
    intro hbn
    have hn_le : n ≤ N := Nat.lt_succ_iff.mp (by simpa [hbn] using hb)
    exact (Nat.not_lt_of_ge hn_le) hn
  simp [Polynomial.coeff_monomial, hbn]

theorem henselFactorization_lowPart_natDegree_le
    {R : Type*} [Semiring R] (N : ℕ) (P : R[X]) :
    (henselFactorization_lowPart N P).natDegree ≤ N := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  exact henselFactorization_lowPart_coeff_eq_zero_of_lt (P := P) hn

theorem henselFactorization_lowPart_map_eq_of_high_coeff_mem_ker
    {R k : Type*} [CommRing R] [CommRing k] (φ : R →+* k)
    (N : ℕ) (P : R[X])
    (hhigh : ∀ n : ℕ, N < n → P.coeff n ∈ RingHom.ker φ) :
    (henselFactorization_lowPart N P).map φ = P.map φ := by
  ext n
  by_cases hn : n ≤ N
  · rw [Polynomial.coeff_map, Polynomial.coeff_map,
      henselFactorization_lowPart_coeff_of_le (P := P) hn]
  · have hlt : N < n := Nat.lt_of_not_ge hn
    have hker := hhigh n hlt
    rw [Polynomial.coeff_map, Polynomial.coeff_map,
      henselFactorization_lowPart_coeff_eq_zero_of_lt (P := P) hlt]
    rw [RingHom.mem_ker] at hker
    simpa using hker.symm

theorem henselFactorization_lowPart_residue_map_eq_of_high_coeff_mem_maximalIdeal
    {R : Type*} [CommRing R] [IsLocalRing R] (N : ℕ) (P : R[X])
    (hhigh : ∀ n : ℕ, N < n → P.coeff n ∈ IsLocalRing.maximalIdeal R) :
    (henselFactorization_lowPart N P).map (IsLocalRing.residue R) =
      P.map (IsLocalRing.residue R) := by
  apply henselFactorization_lowPart_map_eq_of_high_coeff_mem_ker
  intro n hn
  have h := hhigh n hn
  rwa [IsLocalRing.ker_residue]

theorem henselFactorization_correction_after_lowPart_ker
    {R k : Type*} [CommRing R] [CommRing k] (φ : R →+* k)
    {g0 h0 fn p Q : R[X]} (N : ℕ)
    (hcorr :
      ∀ n : ℕ, (g0 * Q + h0 * p - fn).coeff n ∈ RingHom.ker φ)
    (hhigh : ∀ n : ℕ, N < n → Q.coeff n ∈ RingHom.ker φ) :
    (henselFactorization_lowPart N Q).natDegree ≤ N ∧
      ∀ n : ℕ,
        (g0 * henselFactorization_lowPart N Q + h0 * p - fn).coeff n ∈
          RingHom.ker φ := by
  refine ⟨henselFactorization_lowPart_natDegree_le N Q, ?_⟩
  have hmapQ :=
    henselFactorization_lowPart_map_eq_of_high_coeff_mem_ker φ N Q hhigh
  have hmapOld :
      (g0 * Q + h0 * p - fn).map φ = 0 := by
    exact (henselFactorization_map_eq_zero_iff_coeff_mem_ker
      φ (g0 * Q + h0 * p - fn)).2 hcorr
  have hmapNew :
      (g0 * henselFactorization_lowPart N Q + h0 * p - fn).map φ = 0 := by
    calc
      (g0 * henselFactorization_lowPart N Q + h0 * p - fn).map φ =
          g0.map φ * (henselFactorization_lowPart N Q).map φ +
            h0.map φ * p.map φ - fn.map φ := by
        exact henselFactorization_map_mul_add_mul_sub φ g0 h0
          (henselFactorization_lowPart N Q) p fn
      _ = g0.map φ * Q.map φ + h0.map φ * p.map φ - fn.map φ := by
        rw [hmapQ]
      _ = (g0 * Q + h0 * p - fn).map φ := by
        exact (henselFactorization_map_mul_add_mul_sub φ g0 h0 Q p fn).symm
      _ = 0 := hmapOld
  intro n
  exact (henselFactorization_map_eq_zero_iff_coeff_mem_ker
    φ (g0 * henselFactorization_lowPart N Q + h0 * p - fn)).1 hmapNew n

theorem henselFactorization_correction_after_lowPart_ideal
    {R : Type*} [CommRing R] {I : Ideal R}
    {g0 h0 fn p Q : R[X]} (N : ℕ)
    (hcorr :
      ∀ n : ℕ, (g0 * Q + h0 * p - fn).coeff n ∈ I)
    (hhigh : ∀ n : ℕ, N < n → Q.coeff n ∈ I) :
    (henselFactorization_lowPart N Q).natDegree ≤ N ∧
      ∀ n : ℕ,
        (g0 * henselFactorization_lowPart N Q + h0 * p - fn).coeff n ∈ I := by
  let φ : R →+* R ⧸ I := Ideal.Quotient.mk I
  have hcorrKer :
      ∀ n : ℕ, (g0 * Q + h0 * p - fn).coeff n ∈ RingHom.ker φ := by
    intro n
    exact (henselFactorization_mem_ker_quotient_mk_iff I _).2 (hcorr n)
  have hhighKer :
      ∀ n : ℕ, N < n → Q.coeff n ∈ RingHom.ker φ := by
    intro n hn
    exact (henselFactorization_mem_ker_quotient_mk_iff I _).2 (hhigh n hn)
  rcases henselFactorization_correction_after_lowPart_ker
      φ (N := N) (g0 := g0) (h0 := h0) (fn := fn)
      (p := p) (Q := Q) hcorrKer hhighKer with
    ⟨hdeg, hker⟩
  refine ⟨hdeg, ?_⟩
  intro n
  exact (henselFactorization_mem_ker_quotient_mk_iff I _).1 (hker n)

theorem henselFactorization_correction_after_lowPart_span_singleton
    {R : Type*} [CommRing R] {π : R}
    {g0 h0 fn p Q : R[X]} (N : ℕ)
    (hcorr :
      ∀ n : ℕ, (g0 * Q + h0 * p - fn).coeff n ∈
        Ideal.span ({π} : Set R))
    (hhigh : ∀ n : ℕ, N < n → Q.coeff n ∈
      Ideal.span ({π} : Set R)) :
    (henselFactorization_lowPart N Q).natDegree ≤ N ∧
      ∀ n : ℕ,
        (g0 * henselFactorization_lowPart N Q + h0 * p - fn).coeff n ∈
          Ideal.span ({π} : Set R) := by
  exact henselFactorization_correction_after_lowPart_ideal
    (I := Ideal.span ({π} : Set R)) N hcorr hhigh

theorem henselFactorization_natDegree_right_le_tsub_of_mul_natDegree_le
    {k : Type*} [Field k] {g Q : k[X]} {m d : ℕ}
    (hgdeg : g.natDegree = m) (hg : g ≠ 0)
    (hprod : (g * Q).natDegree ≤ d) :
    Q.natDegree ≤ d - m := by
  by_cases hQ : Q = 0
  · simp [hQ]
  · have hsum : m + Q.natDegree ≤ d := by
      simpa [hgdeg, Polynomial.natDegree_mul hg hQ] using hprod
    exact Nat.le_sub_of_add_le (by simpa [Nat.add_comm] using hsum)

theorem henselFactorization_natDegree_right_le_tsub_of_unit_leading_mul_natDegree_le
    {R : Type*} [CommRing R] {g Q : R[X]} {m d : ℕ}
    (hgunit : IsUnit g.leadingCoeff) (hgdeg : g.natDegree = m)
    (hprod : (g * Q).natDegree ≤ d) :
    Q.natDegree ≤ d - m := by
  by_cases hQ : Q = 0
  · simp [hQ]
  rcases henselFactorization_monic_normalization_of_unit_leadingCoeff
      (g := g) hgunit with
    ⟨u, _hu, hmonic, _hdegree, hnatDegree⟩
  let G : R[X] := Polynomial.C (((u⁻¹ : Rˣ) : R)) * g
  have hGmonic : G.Monic := by
    simpa [G] using hmonic
  have hGnat : G.natDegree = m := by
    simpa [G, hgdeg] using hnatDegree
  have hinvUnit : IsUnit (((u⁻¹ : Rˣ) : R)) := ⟨u⁻¹, rfl⟩
  have hGprod : (G * Q).natDegree ≤ d := by
    have hrewrite :
        G * Q = Polynomial.C (((u⁻¹ : Rˣ) : R)) * (g * Q) := by
      dsimp [G]
      ring
    rw [hrewrite, Polynomial.natDegree_C_mul_of_isUnit hinvUnit]
    exact hprod
  have hsum : m + Q.natDegree ≤ d := by
    have hmul := hGmonic.natDegree_mul' hQ
    rw [hGnat] at hmul
    simpa [hmul] using hGprod
  exact Nat.le_sub_of_add_le (by simpa [Nat.add_comm] using hsum)

theorem henselFactorization_map_unit_leadingCoeff_natDegree_eq
    {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S]
    (φ : R →+* S) {g : R[X]} {m : ℕ}
    (hgunit : IsUnit g.leadingCoeff) (hgdeg : g.natDegree = m) :
    IsUnit (g.map φ).leadingCoeff ∧ (g.map φ).natDegree = m := by
  have hlead :
      (g.map φ).leadingCoeff = φ g.leadingCoeff :=
    Polynomial.leadingCoeff_map_eq_of_isUnit_leadingCoeff φ hgunit
  have hnat :
      (g.map φ).natDegree = g.natDegree :=
    Polynomial.natDegree_map_eq_of_isUnit_leadingCoeff φ hgunit
  exact ⟨by
    rw [hlead]
    exact IsUnit.map φ hgunit, by
    rw [hnat, hgdeg]⟩

theorem henselFactorization_quotient_unit_leadingCoeff_natDegree_eq
    {R : Type*} [CommRing R] {I : Ideal R} [Nontrivial (R ⧸ I)]
    {g : R[X]} {m : ℕ}
    (hgunit : IsUnit g.leadingCoeff) (hgdeg : g.natDegree = m) :
    IsUnit (g.map (Ideal.Quotient.mk I)).leadingCoeff ∧
      (g.map (Ideal.Quotient.mk I)).natDegree = m :=
  henselFactorization_map_unit_leadingCoeff_natDegree_eq
    (Ideal.Quotient.mk I) hgunit hgdeg

theorem henselFactorization_span_singleton_quotient_nontrivial_of_mem_maximalIdeal
    {R : Type*} [CommRing R] [IsLocalRing R] {π : R}
    (hπ : π ∈ IsLocalRing.maximalIdeal R) :
    Nontrivial (R ⧸ Ideal.span ({π} : Set R)) := by
  rw [Ideal.Quotient.nontrivial_iff]
  intro htop
  have hle : Ideal.span ({π} : Set R) ≤ IsLocalRing.maximalIdeal R := by
    rw [Ideal.span_le]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    simpa [hx] using hπ
  have htop_le :
      (⊤ : Ideal R) ≤ IsLocalRing.maximalIdeal R := by
    simpa [htop] using hle
  have hmaxTop : IsLocalRing.maximalIdeal R = ⊤ :=
    le_antisymm le_top htop_le
  exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top hmaxTop

theorem henselFactorization_span_singleton_quotient_unit_leadingCoeff_natDegree_eq
    {R : Type*} [CommRing R] [IsLocalRing R] {π : R}
    {g : R[X]} {m : ℕ}
    (hπ : π ∈ IsLocalRing.maximalIdeal R)
    (hgunit : IsUnit g.leadingCoeff) (hgdeg : g.natDegree = m) :
    IsUnit
        ((g.map (Ideal.Quotient.mk (Ideal.span ({π} : Set R)))).leadingCoeff) ∧
      (g.map (Ideal.Quotient.mk (Ideal.span ({π} : Set R)))).natDegree = m := by
  let : Nontrivial (R ⧸ Ideal.span ({π} : Set R)) :=
    henselFactorization_span_singleton_quotient_nontrivial_of_mem_maximalIdeal hπ
  exact henselFactorization_quotient_unit_leadingCoeff_natDegree_eq
    (I := Ideal.span ({π} : Set R)) hgunit hgdeg

theorem henselFactorization_residue_sub_mul_natDegree_le
    {R : Type*} [CommRing R] [IsLocalRing R]
    {fn h0 P : R[X]} {a b d : ℕ}
    (hfn : (fn.map (IsLocalRing.residue R)).natDegree ≤ d)
    (hh0 : (h0.map (IsLocalRing.residue R)).natDegree ≤ a)
    (hP : (P.map (IsLocalRing.residue R)).natDegree ≤ b)
    (hab : a + b ≤ d) :
    ((fn - h0 * P).map (IsLocalRing.residue R)).natDegree ≤ d := by
  have hmul :
      (h0.map (IsLocalRing.residue R) *
        P.map (IsLocalRing.residue R)).natDegree ≤ d :=
    (Polynomial.natDegree_mul_le_of_le hh0 hP).trans hab
  have hmap :
      (fn - h0 * P).map (IsLocalRing.residue R) =
        fn.map (IsLocalRing.residue R) -
          h0.map (IsLocalRing.residue R) * P.map (IsLocalRing.residue R) := by
    exact henselFactorization_map_sub_mul (IsLocalRing.residue R) fn h0 P
  rw [hmap]
  simpa using
    (Polynomial.natDegree_sub_le_of_le
      (p := fn.map (IsLocalRing.residue R))
      (q := h0.map (IsLocalRing.residue R) *
        P.map (IsLocalRing.residue R)) hfn hmul)

theorem henselFactorization_map_sub_mul_natDegree_le_of_degree_bounds
    {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {fn h0 P : R[X]} {a b d : ℕ}
    (hfn : fn.natDegree ≤ d)
    (hh0 : h0.natDegree ≤ a)
    (hP : P.natDegree ≤ b)
    (hab : a + b ≤ d) :
    ((fn - h0 * P).map φ).natDegree ≤ d := by
  have hfnmap : (fn.map φ).natDegree ≤ d :=
    Polynomial.natDegree_map_le.trans hfn
  have hh0map : (h0.map φ).natDegree ≤ a :=
    Polynomial.natDegree_map_le.trans hh0
  have hPmap : (P.map φ).natDegree ≤ b :=
    Polynomial.natDegree_map_le.trans hP
  have hmul :
      (h0.map φ * P.map φ).natDegree ≤ d :=
    (Polynomial.natDegree_mul_le_of_le hh0map hPmap).trans hab
  have hmap :
      (fn - h0 * P).map φ =
        fn.map φ - h0.map φ * P.map φ := by
    exact henselFactorization_map_sub_mul φ fn h0 P
  rw [hmap]
  simpa using
    (Polynomial.natDegree_sub_le_of_le
      (p := fn.map φ) (q := h0.map φ * P.map φ) hfnmap hmul)

theorem henselFactorization_span_singleton_quotient_sub_mul_natDegree_le_of_degree_bounds
    {R : Type*} [CommRing R] {π : R}
    {fn h0 P : R[X]} {a b d : ℕ}
    (hfn : fn.natDegree ≤ d)
    (hh0 : h0.natDegree ≤ a)
    (hP : P.natDegree ≤ b)
    (hab : a + b ≤ d) :
    ((fn - h0 * P).map
      (Ideal.Quotient.mk (Ideal.span ({π} : Set R)))).natDegree ≤ d :=
  henselFactorization_map_sub_mul_natDegree_le_of_degree_bounds
    (Ideal.Quotient.mk (Ideal.span ({π} : Set R))) hfn hh0 hP hab

theorem henselFactorization_product_congruence_of_correction
    {R : Type*} [CommRing R] [IsLocalRing R]
    {g0 h0 fn p Q : R[X]}
    (hcorr :
      ∀ n : ℕ, (g0 * Q + h0 * p - fn).coeff n ∈ IsLocalRing.maximalIdeal R) :
    ∀ n : ℕ, (g0 * Q - (fn - h0 * p)).coeff n ∈
      IsLocalRing.maximalIdeal R := by
  intro n
  have heq : g0 * Q - (fn - h0 * p) = g0 * Q + h0 * p - fn := by
    ring
  rw [heq]
  exact hcorr n

theorem henselFactorization_high_coeff_mem_maximalIdeal_of_product_congruence_degree
    {R : Type*} [CommRing R] [IsLocalRing R]
    {g0 Q A : R[X]} {m d : ℕ}
    (hgdeg : (g0.map (IsLocalRing.residue R)).natDegree = m)
    (hg : g0.map (IsLocalRing.residue R) ≠ 0)
    (hcong : ∀ n : ℕ, (g0 * Q - A).coeff n ∈ IsLocalRing.maximalIdeal R)
    (hAdeg : (A.map (IsLocalRing.residue R)).natDegree ≤ d) :
    ∀ n : ℕ, d - m < n → Q.coeff n ∈ IsLocalRing.maximalIdeal R := by
  have hmap :
      (g0 * Q - A).map (IsLocalRing.residue R) = 0 := by
    apply (henselFactorization_map_eq_zero_iff_coeff_mem_ker
      (IsLocalRing.residue R) (g0 * Q - A)).2
    intro n
    have h := hcong n
    rwa [IsLocalRing.ker_residue]
  have hsub :
      g0.map (IsLocalRing.residue R) * Q.map (IsLocalRing.residue R) -
        A.map (IsLocalRing.residue R) = 0 := by
    simpa [henselFactorization_map_mul_sub] using hmap
  have hprod_eq :
      g0.map (IsLocalRing.residue R) * Q.map (IsLocalRing.residue R) =
        A.map (IsLocalRing.residue R) :=
    sub_eq_zero.mp hsub
  have hprod_degree :
      (g0.map (IsLocalRing.residue R) * Q.map (IsLocalRing.residue R)).natDegree ≤ d := by
    rw [hprod_eq]
    exact hAdeg
  have hQdeg :
      (Q.map (IsLocalRing.residue R)).natDegree ≤ d - m :=
    henselFactorization_natDegree_right_le_tsub_of_mul_natDegree_le
      (g := g0.map (IsLocalRing.residue R))
      (Q := Q.map (IsLocalRing.residue R)) hgdeg hg hprod_degree
  intro n hn
  have hcoeff :
      (Q.map (IsLocalRing.residue R)).coeff n = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQdeg hn)
  rw [Polynomial.coeff_map] at hcoeff
  have hker : Q.coeff n ∈ RingHom.ker (IsLocalRing.residue R) := by
    rw [RingHom.mem_ker]
    exact hcoeff
  rwa [IsLocalRing.ker_residue] at hker

theorem henselFactorization_high_coeff_mem_span_singleton_of_product_congruence_degree
    {R : Type*} [CommRing R] {π : R}
    {g0 Q A : R[X]} {m d : ℕ}
    (hgunit :
      IsUnit
        ((g0.map (Ideal.Quotient.mk (Ideal.span ({π} : Set R)))).leadingCoeff))
    (hgdeg :
      (g0.map (Ideal.Quotient.mk (Ideal.span ({π} : Set R)))).natDegree = m)
    (hcong : ∀ n : ℕ, (g0 * Q - A).coeff n ∈
      Ideal.span ({π} : Set R))
    (hAdeg :
      (A.map (Ideal.Quotient.mk (Ideal.span ({π} : Set R)))).natDegree ≤ d) :
    ∀ n : ℕ, d - m < n → Q.coeff n ∈ Ideal.span ({π} : Set R) := by
  let φ : R →+* R ⧸ Ideal.span ({π} : Set R) :=
    Ideal.Quotient.mk (Ideal.span ({π} : Set R))
  have hmap :
      (g0 * Q - A).map φ = 0 := by
    simpa [φ] using
      (henselFactorization_map_quotient_eq_zero_iff_coeff_mem
        (Ideal.span ({π} : Set R)) (g0 * Q - A)).2 hcong
  have hsub :
      g0.map φ * Q.map φ - A.map φ = 0 := by
    simpa [henselFactorization_map_mul_sub] using hmap
  have hprod_eq : g0.map φ * Q.map φ = A.map φ :=
    sub_eq_zero.mp hsub
  have hprod_degree : (g0.map φ * Q.map φ).natDegree ≤ d := by
    rw [hprod_eq]
    exact hAdeg
  have hQdeg :
      (Q.map φ).natDegree ≤ d - m :=
    henselFactorization_natDegree_right_le_tsub_of_unit_leading_mul_natDegree_le
      (g := g0.map φ) (Q := Q.map φ) (m := m) (d := d)
      (by simpa [φ] using hgunit) (by simpa [φ] using hgdeg) hprod_degree
  intro n hn
  have hcoeff : (Q.map φ).coeff n = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQdeg hn)
  exact
    (henselFactorization_quotient_map_coeff_eq_zero_iff_coeff_mem
      (Ideal.span ({π} : Set R)) Q n).1 (by simpa [φ] using hcoeff)

theorem henselFactorization_high_coeff_mem_maximalIdeal_of_correction_degree
    {R : Type*} [CommRing R] [IsLocalRing R]
    {g0 h0 fn p Q : R[X]} {m d : ℕ}
    (hgdeg : (g0.map (IsLocalRing.residue R)).natDegree = m)
    (hg : g0.map (IsLocalRing.residue R) ≠ 0)
    (hcorr :
      ∀ n : ℕ, (g0 * Q + h0 * p - fn).coeff n ∈
        IsLocalRing.maximalIdeal R)
    (hAdeg : ((fn - h0 * p).map (IsLocalRing.residue R)).natDegree ≤ d) :
    ∀ n : ℕ, d - m < n → Q.coeff n ∈ IsLocalRing.maximalIdeal R := by
  exact henselFactorization_high_coeff_mem_maximalIdeal_of_product_congruence_degree
    (g0 := g0) (Q := Q) (A := fn - h0 * p)
    (m := m) (d := d) hgdeg hg
    (henselFactorization_product_congruence_of_correction hcorr) hAdeg

theorem henselFactorization_high_coeff_mem_span_singleton_of_correction_degree
    {R : Type*} [CommRing R] {π : R}
    {g0 h0 fn p Q : R[X]} {m d : ℕ}
    (hgunit :
      IsUnit
        ((g0.map (Ideal.Quotient.mk (Ideal.span ({π} : Set R)))).leadingCoeff))
    (hgdeg :
      (g0.map (Ideal.Quotient.mk (Ideal.span ({π} : Set R)))).natDegree = m)
    (hcorr :
      ∀ n : ℕ, (g0 * Q + h0 * p - fn).coeff n ∈
        Ideal.span ({π} : Set R))
    (hAdeg :
      ((fn - h0 * p).map
        (Ideal.Quotient.mk (Ideal.span ({π} : Set R)))).natDegree ≤ d) :
    ∀ n : ℕ, d - m < n → Q.coeff n ∈ Ideal.span ({π} : Set R) := by
  have hcong :
      ∀ n : ℕ, (g0 * Q - (fn - h0 * p)).coeff n ∈
        Ideal.span ({π} : Set R) := by
    intro n
    have heq : g0 * Q - (fn - h0 * p) = g0 * Q + h0 * p - fn := by
      ring
    rw [heq]
    exact hcorr n
  exact henselFactorization_high_coeff_mem_span_singleton_of_product_congruence_degree
    (π := π) (g0 := g0) (Q := Q) (A := fn - h0 * p)
    (m := m) (d := d) hgunit hgdeg hcong hAdeg

theorem henselFactorization_correction_after_degree_truncation_span_singleton
    {R : Type*} [CommRing R] {π : R}
    {g0 h0 fn p Q : R[X]} {m d : ℕ}
    (hgunit :
      IsUnit
        ((g0.map (Ideal.Quotient.mk (Ideal.span ({π} : Set R)))).leadingCoeff))
    (hgdeg :
      (g0.map (Ideal.Quotient.mk (Ideal.span ({π} : Set R)))).natDegree = m)
    (hcorr :
      ∀ n : ℕ, (g0 * Q + h0 * p - fn).coeff n ∈
        Ideal.span ({π} : Set R))
    (hAdeg :
      ((fn - h0 * p).map
        (Ideal.Quotient.mk (Ideal.span ({π} : Set R)))).natDegree ≤ d) :
    (henselFactorization_lowPart (d - m) Q).natDegree ≤ d - m ∧
      ∀ n : ℕ,
        (g0 * henselFactorization_lowPart (d - m) Q + h0 * p - fn).coeff n ∈
          Ideal.span ({π} : Set R) := by
  exact henselFactorization_correction_after_lowPart_span_singleton
    (π := π) (N := d - m) hcorr
    (henselFactorization_high_coeff_mem_span_singleton_of_correction_degree
      (π := π) (g0 := g0) (h0 := h0) (fn := fn) (p := p)
      (Q := Q) (m := m) (d := d) hgunit hgdeg hcorr hAdeg)

theorem henselFactorization_correction_after_division_degree_truncation_span_singleton
    {R : Type*} [CommRing R] [IsLocalRing R] {π : R}
    {a b g0 h0 fn q p e : R[X]} {m d : ℕ}
    (hπ : π ∈ IsLocalRing.maximalIdeal R)
    (hgunit : IsUnit g0.leadingCoeff)
    (hg0nat : g0.natDegree = m)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hdiv : b * fn = g0 * q + p)
    (hfn : fn.natDegree ≤ d)
    (hh0 : h0.natDegree ≤ d - m)
    (hp : p.natDegree ≤ m)
    (hmd : m ≤ d) :
    (henselFactorization_lowPart (d - m) (a * fn + h0 * q)).natDegree ≤ d - m ∧
      ∀ n : ℕ,
        (g0 * henselFactorization_lowPart (d - m) (a * fn + h0 * q) +
            h0 * p - fn).coeff n ∈ Ideal.span ({π} : Set R) := by
  rcases henselFactorization_span_singleton_quotient_unit_leadingCoeff_natDegree_eq
      (π := π) hπ hgunit hg0nat with
    ⟨hgunitQuot, hgdegQuot⟩
  have hcorr :
      ∀ n : ℕ, (g0 * (a * fn + h0 * q) + h0 * p - fn).coeff n ∈
        Ideal.span ({π} : Set R) :=
    henselFactorization_correction_congruence_span_singleton_after_division
      (π := π) hbezFactor hdiv
  have hAdeg :
      ((fn - h0 * p).map
        (Ideal.Quotient.mk (Ideal.span ({π} : Set R)))).natDegree ≤ d :=
    henselFactorization_span_singleton_quotient_sub_mul_natDegree_le_of_degree_bounds
      (π := π) (fn := fn) (h0 := h0) (P := p)
      (a := d - m) (b := m) (d := d) hfn hh0 hp (by
        rw [Nat.sub_add_cancel hmd])
  exact henselFactorization_correction_after_degree_truncation_span_singleton
    (π := π) (g0 := g0) (h0 := h0) (fn := fn) (p := p)
    (Q := a * fn + h0 * q) (m := m) (d := d)
    hgunitQuot hgdegQuot hcorr hAdeg

theorem henselFactorization_correction_after_lowPart
    {R : Type*} [CommRing R] [IsLocalRing R]
    {g0 h0 fn p Q : R[X]} (N : ℕ)
    (hcorr :
      ∀ n : ℕ, (g0 * Q + h0 * p - fn).coeff n ∈ IsLocalRing.maximalIdeal R)
    (hhigh : ∀ n : ℕ, N < n → Q.coeff n ∈ IsLocalRing.maximalIdeal R) :
    (henselFactorization_lowPart N Q).natDegree ≤ N ∧
      ∀ n : ℕ,
        (g0 * henselFactorization_lowPart N Q + h0 * p - fn).coeff n ∈
          IsLocalRing.maximalIdeal R := by
  refine ⟨henselFactorization_lowPart_natDegree_le N Q, ?_⟩
  have hmapQ :=
    henselFactorization_lowPart_residue_map_eq_of_high_coeff_mem_maximalIdeal
      N Q hhigh
  have hmapOld :
      (g0 * Q + h0 * p - fn).map (IsLocalRing.residue R) = 0 := by
    apply (henselFactorization_map_eq_zero_iff_coeff_mem_ker
      (IsLocalRing.residue R) (g0 * Q + h0 * p - fn)).2
    intro n
    have h := hcorr n
    rwa [IsLocalRing.ker_residue]
  have hmapNew :
      (g0 * henselFactorization_lowPart N Q + h0 * p - fn).map
        (IsLocalRing.residue R) = 0 := by
    calc
      (g0 * henselFactorization_lowPart N Q + h0 * p - fn).map
          (IsLocalRing.residue R) =
          g0.map (IsLocalRing.residue R) *
            (henselFactorization_lowPart N Q).map (IsLocalRing.residue R) +
              h0.map (IsLocalRing.residue R) * p.map (IsLocalRing.residue R) -
                fn.map (IsLocalRing.residue R) := by
        exact henselFactorization_map_mul_add_mul_sub (IsLocalRing.residue R) g0 h0
          (henselFactorization_lowPart N Q) p fn
      _ = g0.map (IsLocalRing.residue R) * Q.map (IsLocalRing.residue R) +
            h0.map (IsLocalRing.residue R) * p.map (IsLocalRing.residue R) -
              fn.map (IsLocalRing.residue R) := by
        rw [hmapQ]
      _ = (g0 * Q + h0 * p - fn).map (IsLocalRing.residue R) := by
        exact (henselFactorization_map_mul_add_mul_sub (IsLocalRing.residue R) g0 h0 Q p fn).symm
      _ = 0 := hmapOld
  intro n
  have hker :=
    (henselFactorization_map_eq_zero_iff_coeff_mem_ker
      (IsLocalRing.residue R)
      (g0 * henselFactorization_lowPart N Q + h0 * p - fn)).1 hmapNew n
  rwa [IsLocalRing.ker_residue] at hker

theorem henselFactorization_correction_after_degree_truncation
    {R : Type*} [CommRing R] [IsLocalRing R]
    {g0 h0 fn p Q : R[X]} {m d : ℕ}
    (hgdeg : (g0.map (IsLocalRing.residue R)).natDegree = m)
    (hg : g0.map (IsLocalRing.residue R) ≠ 0)
    (hcorr :
      ∀ n : ℕ, (g0 * Q + h0 * p - fn).coeff n ∈
        IsLocalRing.maximalIdeal R)
    (hAdeg : ((fn - h0 * p).map (IsLocalRing.residue R)).natDegree ≤ d) :
    (henselFactorization_lowPart (d - m) Q).natDegree ≤ d - m ∧
      ∀ n : ℕ,
        (g0 * henselFactorization_lowPart (d - m) Q + h0 * p - fn).coeff n ∈
          IsLocalRing.maximalIdeal R := by
  exact henselFactorization_correction_after_lowPart
    (N := d - m) hcorr
    (henselFactorization_high_coeff_mem_maximalIdeal_of_correction_degree
      (g0 := g0) (h0 := h0) (fn := fn) (p := p) (Q := Q)
      (m := m) (d := d) hgdeg hg hcorr hAdeg)

theorem henselFactorization_correction_after_division_degree_truncation
    {R : Type*} [CommRing R] [IsLocalRing R]
    {a b g0 h0 fn q p : R[X]} {m d : ℕ}
    (hgdeg : (g0.map (IsLocalRing.residue R)).natDegree = m)
    (hg : g0.map (IsLocalRing.residue R) ≠ 0)
    (hbez : (a * g0 + b * h0).map (IsLocalRing.residue R) = 1)
    (hdiv : b * fn = g0 * q + p)
    (hfn : (fn.map (IsLocalRing.residue R)).natDegree ≤ d)
    (hh0 : (h0.map (IsLocalRing.residue R)).natDegree ≤ d - m)
    (hp : (p.map (IsLocalRing.residue R)).natDegree ≤ m)
    (hmd : m ≤ d) :
    (henselFactorization_lowPart (d - m) (a * fn + h0 * q)).natDegree ≤ d - m ∧
      ∀ n : ℕ,
        (g0 * henselFactorization_lowPart (d - m) (a * fn + h0 * q) +
            h0 * p - fn).coeff n ∈ IsLocalRing.maximalIdeal R := by
  have hcorr :
      ∀ n : ℕ, (g0 * (a * fn + h0 * q) + h0 * p - fn).coeff n ∈
        IsLocalRing.maximalIdeal R :=
    henselFactorization_correction_mem_maximalIdeal_after_division hbez hdiv
  have hAdeg :
      ((fn - h0 * p).map (IsLocalRing.residue R)).natDegree ≤ d :=
    henselFactorization_residue_sub_mul_natDegree_le
      (fn := fn) (h0 := h0) (P := p)
      (a := d - m) (b := m) (d := d) hfn hh0 hp (by
        rw [Nat.sub_add_cancel hmd])
  exact henselFactorization_correction_after_degree_truncation
    (g0 := g0) (h0 := h0) (fn := fn) (p := p)
    (Q := a * fn + h0 * q) (m := m) (d := d)
    hgdeg hg hcorr hAdeg

theorem henselFactorization_correction_congruence_replace_initial_factors
    {R : Type*} [CommRing R] [IsLocalRing R]
    {g0 h0 g h fn p q : R[X]}
    (hg : ∀ n : ℕ, (g - g0).coeff n ∈ IsLocalRing.maximalIdeal R)
    (hh : ∀ n : ℕ, (h - h0).coeff n ∈ IsLocalRing.maximalIdeal R)
    (hcorr :
      ∀ n : ℕ, (g0 * q + h0 * p - fn).coeff n ∈
        IsLocalRing.maximalIdeal R) :
    ∀ n : ℕ, (g * q + h * p - fn).coeff n ∈
      IsLocalRing.maximalIdeal R := by
  have hgmap : g.map (IsLocalRing.residue R) =
      g0.map (IsLocalRing.residue R) := by
    have hzero : (g - g0).map (IsLocalRing.residue R) = 0 := by
      apply (henselFactorization_map_eq_zero_iff_coeff_mem_ker
        (IsLocalRing.residue R) (g - g0)).2
      intro n
      have hmem := hg n
      rwa [IsLocalRing.ker_residue]
    have hsub :
        g.map (IsLocalRing.residue R) - g0.map (IsLocalRing.residue R) = 0 := by
      simpa [Polynomial.map_sub] using hzero
    exact sub_eq_zero.mp hsub
  have hhmap : h.map (IsLocalRing.residue R) =
      h0.map (IsLocalRing.residue R) := by
    have hzero : (h - h0).map (IsLocalRing.residue R) = 0 := by
      apply (henselFactorization_map_eq_zero_iff_coeff_mem_ker
        (IsLocalRing.residue R) (h - h0)).2
      intro n
      have hmem := hh n
      rwa [IsLocalRing.ker_residue]
    have hsub :
        h.map (IsLocalRing.residue R) - h0.map (IsLocalRing.residue R) = 0 := by
      simpa [Polynomial.map_sub] using hzero
    exact sub_eq_zero.mp hsub
  have hcorrMap :
      (g0 * q + h0 * p - fn).map (IsLocalRing.residue R) = 0 := by
    apply (henselFactorization_map_eq_zero_iff_coeff_mem_ker
      (IsLocalRing.residue R) (g0 * q + h0 * p - fn)).2
    intro n
    have hmem := hcorr n
    rwa [IsLocalRing.ker_residue]
  have hmap :
      (g * q + h * p - fn).map (IsLocalRing.residue R) = 0 := by
    calc
      (g * q + h * p - fn).map (IsLocalRing.residue R) =
          g.map (IsLocalRing.residue R) * q.map (IsLocalRing.residue R) +
            h.map (IsLocalRing.residue R) * p.map (IsLocalRing.residue R) -
              fn.map (IsLocalRing.residue R) := by
        exact henselFactorization_map_mul_add_mul_sub (IsLocalRing.residue R) g h q p fn
      _ = g0.map (IsLocalRing.residue R) * q.map (IsLocalRing.residue R) +
            h0.map (IsLocalRing.residue R) * p.map (IsLocalRing.residue R) -
              fn.map (IsLocalRing.residue R) := by
        rw [hgmap, hhmap]
      _ = (g0 * q + h0 * p - fn).map (IsLocalRing.residue R) := by
        exact (henselFactorization_map_mul_add_mul_sub (IsLocalRing.residue R) g0 h0 q p fn).symm
      _ = 0 := hcorrMap
  intro n
  have hker :=
    (henselFactorization_map_eq_zero_iff_coeff_mem_ker
      (IsLocalRing.residue R) (g * q + h * p - fn)).1 hmap n
  rwa [IsLocalRing.ker_residue] at hker

theorem henselFactorization_correction_congruence_replace_initial_factors_span_singleton
    {R : Type*} [CommRing R] {π : R}
    {g0 h0 g h fn p q : R[X]}
    (hg : ∀ n : ℕ, (g - g0).coeff n ∈ Ideal.span ({π} : Set R))
    (hh : ∀ n : ℕ, (h - h0).coeff n ∈ Ideal.span ({π} : Set R))
    (hcorr :
      ∀ n : ℕ, (g0 * q + h0 * p - fn).coeff n ∈
        Ideal.span ({π} : Set R)) :
    ∀ n : ℕ, (g * q + h * p - fn).coeff n ∈
      Ideal.span ({π} : Set R) := by
  let φ : R →+* R ⧸ Ideal.span ({π} : Set R) :=
    Ideal.Quotient.mk (Ideal.span ({π} : Set R))
  have hgmap : g.map φ = g0.map φ := by
    simpa [φ] using
      (henselFactorization_map_quotient_eq_iff_sub_coeff_mem
        (Ideal.span ({π} : Set R)) g g0).2 hg
  have hhmap : h.map φ = h0.map φ := by
    simpa [φ] using
      (henselFactorization_map_quotient_eq_iff_sub_coeff_mem
        (Ideal.span ({π} : Set R)) h h0).2 hh
  have hcorrMap : (g0 * q + h0 * p - fn).map φ = 0 := by
    simpa [φ] using
      (henselFactorization_map_quotient_eq_zero_iff_coeff_mem
        (Ideal.span ({π} : Set R)) (g0 * q + h0 * p - fn)).2 hcorr
  have hmap : (g * q + h * p - fn).map φ = 0 := by
    calc
      (g * q + h * p - fn).map φ =
          g.map φ * q.map φ + h.map φ * p.map φ - fn.map φ := by
        exact henselFactorization_map_mul_add_mul_sub φ g h q p fn
      _ = g0.map φ * q.map φ + h0.map φ * p.map φ - fn.map φ := by
        rw [hgmap, hhmap]
      _ = (g0 * q + h0 * p - fn).map φ := by
        exact (henselFactorization_map_mul_add_mul_sub φ g0 h0 q p fn).symm
      _ = 0 := hcorrMap
  intro n
  exact
    (henselFactorization_map_quotient_eq_zero_iff_coeff_mem
      (Ideal.span ({π} : Set R)) (g * q + h * p - fn)).1
      (by simpa [φ] using hmap) n

end Valuations
end AlgebraicNumberTheory

end
end


-- ValuedFieldTheory.Valuation.Henselian.Factorization.DivisionBounds
section
noncomputable section

open scoped Polynomial

namespace AlgebraicNumberTheory
namespace Valuations

theorem henselFactorization_remainder_natDegree_le_of_degree_lt
    {R : Type*} [CommRing R] {g0 p : R[X]} {m : ℕ}
    (hg0nat : g0.natDegree = m) (hpdeg : p.degree < g0.degree) :
    p.natDegree ≤ m := by
  apply Polynomial.natDegree_le_of_degree_le
  have hlt : p.degree < (m : WithBot ℕ) := by
    calc
      p.degree < g0.degree := hpdeg
      _ ≤ (g0.natDegree : WithBot ℕ) := Polynomial.degree_le_natDegree
      _ = (m : WithBot ℕ) := by rw [hg0nat]
  exact hlt.le

theorem henselFactorization_residue_remainder_natDegree_le_of_degree_lt
    {R : Type*} [CommRing R] [IsLocalRing R]
    {g0 p : R[X]} {m : ℕ}
    (hg0nat : g0.natDegree = m) (hpdeg : p.degree < g0.degree) :
    (p.map (IsLocalRing.residue R)).natDegree ≤ m := by
  exact Polynomial.natDegree_map_le.trans
    (henselFactorization_remainder_natDegree_le_of_degree_lt hg0nat hpdeg)

end Valuations
end AlgebraicNumberTheory

end
end


-- ValuedFieldTheory.Valuation.Henselian.Factorization.ErrorPowers
section
noncomputable section

open scoped Polynomial

namespace AlgebraicNumberTheory
namespace Valuations

theorem henselFactorization_exists_factor_of_coeff_mem_span_singleton
    {R : Type*} [CommRing R] {a : R} {P : R[X]}
    (hP : ∀ i : ℕ, P.coeff i ∈ Ideal.span ({a} : Set R)) :
    ∃ Q : R[X], P = Polynomial.C a * Q := by
  have hdvd : ∀ i : ℕ, a ∣ P.coeff i := by
    intro i
    simpa [Ideal.mem_span_singleton] using hP i
  exact (Polynomial.C_dvd_iff_dvd_coeff a P).2 hdvd

theorem henselFactorization_coeff_mem_span_singleton_pow_of_factor
    {R : Type*} [CommRing R] {π : R} {n : ℕ} {P Q : R[X]}
    (hfactor : P = Polynomial.C (π ^ n) * Q) :
    ∀ i : ℕ, P.coeff i ∈ Ideal.span ({π ^ n} : Set R) := by
  intro i
  rw [hfactor, Polynomial.coeff_C_mul]
  refine Ideal.mem_span_singleton'.mpr ⟨Q.coeff i, ?_⟩
  ring

theorem henselFactorization_coeff_mem_span_pow_of_factor
    {R : Type*} [CommRing R] {π : R} {n : ℕ} {P Q : R[X]}
    (hfactor : P = Polynomial.C (π ^ n) * Q) :
    ∀ i : ℕ, P.coeff i ∈ Ideal.span ({π} : Set R) ^ n := by
  intro i
  rw [Ideal.span_singleton_pow]
  exact henselFactorization_coeff_mem_span_singleton_pow_of_factor
    (π := π) (n := n) hfactor i

theorem henselFactorization_span_singleton_le_ideal_of_mem
    {R : Type*} [CommRing R] (I : Ideal R) {π : R} (hπ : π ∈ I) :
    Ideal.span ({π} : Set R) ≤ I := by
  rw [Ideal.span_le]
  intro x hx
  have hxπ : x = π := by simpa using hx
  simpa [hxπ] using hπ

theorem henselFactorization_coeff_mem_maximalIdeal_pow_of_factor_of_mem
    {R : Type*} [CommRing R] [IsLocalRing R] {π : R} {n : ℕ} {P Q : R[X]}
    (hπ : π ∈ IsLocalRing.maximalIdeal R)
    (hfactor : P = Polynomial.C (π ^ n) * Q) :
    ∀ i : ℕ, P.coeff i ∈ IsLocalRing.maximalIdeal R ^ n := by
  intro i
  have hspan :
      P.coeff i ∈ Ideal.span ({π ^ n} : Set R) :=
    henselFactorization_coeff_mem_span_singleton_pow_of_factor
      (π := π) (n := n) hfactor i
  have hπpow : π ^ n ∈ IsLocalRing.maximalIdeal R ^ n :=
    Ideal.pow_mem_pow hπ n
  have hspan_le :
      Ideal.span ({π ^ n} : Set R) ≤ IsLocalRing.maximalIdeal R ^ n :=
    henselFactorization_span_singleton_le_ideal_of_mem
      (IsLocalRing.maximalIdeal R ^ n) hπpow
  exact hspan_le hspan

theorem henselFactorization_span_singleton_pow_mul_mem_succ
    {R : Type*} [CommRing R] {π x : R} (n : ℕ)
    (hx : x ∈ Ideal.span ({π} : Set R)) :
    π ^ n * x ∈ Ideal.span ({π ^ (n + 1)} : Set R) := by
  rcases (Ideal.mem_span_singleton'.mp hx) with ⟨c, hc⟩
  refine Ideal.mem_span_singleton'.mpr ⟨c, ?_⟩
  rw [← hc]
  rw [pow_succ]
  ring

theorem henselFactorization_pow_mul_mem_span_singleton_of_pos
    {R : Type*} [CommRing R] {π x : R} {n : ℕ} (hn : 1 ≤ n) :
    π ^ n * x ∈ Ideal.span ({π} : Set R) := by
  refine Ideal.mem_span_singleton'.mpr ⟨π ^ (n - 1) * x, ?_⟩
  have hpow : π ^ (n - 1) * π = π ^ n := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  calc
    (π ^ (n - 1) * x) * π = (π ^ (n - 1) * π) * x := by ring
    _ = π ^ n * x := by rw [hpow]

theorem henselFactorization_span_singleton_pow_mul_pow_mem_succ_of_pos
    {R : Type*} [CommRing R] {π x : R} {n : ℕ} (hn : 1 ≤ n) :
    π ^ n * (π ^ n * x) ∈ Ideal.span ({π ^ (n + 1)} : Set R) :=
  henselFactorization_span_singleton_pow_mul_mem_succ
    (π := π) (x := π ^ n * x) n
    (henselFactorization_pow_mul_mem_span_singleton_of_pos
      (π := π) (x := x) hn)

theorem henselFactorization_correction_congruence_symm_span_singleton
    {R : Type*} [CommRing R] {π : R} {A B : R[X]}
    (hcong : ∀ i : ℕ, (A - B).coeff i ∈ Ideal.span ({π} : Set R)) :
    ∀ i : ℕ, (B - A).coeff i ∈ Ideal.span ({π} : Set R) := by
  intro i
  have hneg :
      -((A - B).coeff i) ∈ Ideal.span ({π} : Set R) :=
    (Ideal.span ({π} : Set R)).neg_mem (hcong i)
  convert hneg using 1
  simp [Polynomial.coeff_sub]

theorem henselFactorization_power_update_error_coeff_mem_span_singleton
    {R : Type*} [CommRing R] {π : R} {n : ℕ} (hn : 1 ≤ n)
    {f g h fn p q : R[X]}
    (hfactor : f - g * h = Polynomial.C (π ^ n) * fn)
    (hcorr :
      ∀ i : ℕ, (g * q + h * p - fn).coeff i ∈
        Ideal.span ({π} : Set R)) :
    ∀ i : ℕ,
      (f - (g + Polynomial.C (π ^ n) * p) *
          (h + Polynomial.C (π ^ n) * q)).coeff i ∈
        Ideal.span ({π ^ (n + 1)} : Set R) := by
  intro i
  have hsymm :
      (fn - (g * q + h * p)).coeff i ∈ Ideal.span ({π} : Set R) :=
    henselFactorization_correction_congruence_symm_span_singleton
      (π := π) (A := g * q + h * p) (B := fn) hcorr i
  have hfirst :
      π ^ n * (fn - (g * q + h * p)).coeff i ∈
        Ideal.span ({π ^ (n + 1)} : Set R) :=
    henselFactorization_span_singleton_pow_mul_mem_succ (π := π) n hsymm
  have hsecond :
      π ^ n * (π ^ n * (p * q).coeff i) ∈
        Ideal.span ({π ^ (n + 1)} : Set R) :=
    henselFactorization_span_singleton_pow_mul_pow_mem_succ_of_pos
      (π := π) (x := (p * q).coeff i) hn
  have herr :
      f - (g + Polynomial.C (π ^ n) * p) *
          (h + Polynomial.C (π ^ n) * q) =
        Polynomial.C (π ^ n) * (fn - (g * q + h * p)) -
          Polynomial.C (π ^ n) * (Polynomial.C (π ^ n) * (p * q)) := by
    have hf : f = Polynomial.C (π ^ n) * fn + g * h := by
      calc
        f = (f - g * h) + g * h := by ring
        _ = Polynomial.C (π ^ n) * fn + g * h := by rw [hfactor]
    rw [hf]
    ring
  have hcoeff :
      (f - (g + Polynomial.C (π ^ n) * p) *
          (h + Polynomial.C (π ^ n) * q)).coeff i =
        π ^ n * (fn - (g * q + h * p)).coeff i -
          π ^ n * (π ^ n * (p * q).coeff i) := by
    rw [herr]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  rw [hcoeff]
  exact (Ideal.span ({π ^ (n + 1)} : Set R)).sub_mem hfirst hsecond

theorem henselFactorization_power_update_error_factor_exists
    {R : Type*} [CommRing R] {π : R} {n : ℕ} (hn : 1 ≤ n)
    {f g h fn p q : R[X]}
    (hfactor : f - g * h = Polynomial.C (π ^ n) * fn)
    (hcorr :
      ∀ i : ℕ, (g * q + h * p - fn).coeff i ∈
        Ideal.span ({π} : Set R)) :
    ∃ fnNext : R[X],
      f - (g + Polynomial.C (π ^ n) * p) *
          (h + Polynomial.C (π ^ n) * q) =
        Polynomial.C (π ^ (n + 1)) * fnNext :=
  henselFactorization_exists_factor_of_coeff_mem_span_singleton
    (a := π ^ (n + 1))
    (P := f - (g + Polynomial.C (π ^ n) * p) *
      (h + Polynomial.C (π ^ n) * q))
    (henselFactorization_power_update_error_coeff_mem_span_singleton
      (π := π) hn hfactor hcorr)

theorem henselFactorization_correction_congruence_span_singleton_of_maximalIdeal_le
    {R : Type*} [CommRing R] [IsLocalRing R] {π : R} {A B : R[X]}
    (hπ : IsLocalRing.maximalIdeal R ≤ Ideal.span ({π} : Set R))
    (hcong : ∀ i : ℕ, (A - B).coeff i ∈ IsLocalRing.maximalIdeal R) :
    ∀ i : ℕ, (A - B).coeff i ∈ Ideal.span ({π} : Set R) := by
  intro i
  exact hπ (hcong i)

theorem henselFactorization_power_update_error_factor_exists_of_maximalIdeal_correction_le
    {R : Type*} [CommRing R] [IsLocalRing R] {π : R} {n : ℕ} (hn : 1 ≤ n)
    (hπ : IsLocalRing.maximalIdeal R ≤ Ideal.span ({π} : Set R))
    {f g h fn p q : R[X]}
    (hfactor : f - g * h = Polynomial.C (π ^ n) * fn)
    (hcorr :
      ∀ i : ℕ, (g * q + h * p - fn).coeff i ∈
        IsLocalRing.maximalIdeal R) :
    ∃ fnNext : R[X],
      f - (g + Polynomial.C (π ^ n) * p) *
          (h + Polynomial.C (π ^ n) * q) =
        Polynomial.C (π ^ (n + 1)) * fnNext :=
  henselFactorization_power_update_error_factor_exists
    (π := π) hn hfactor
    (henselFactorization_correction_congruence_span_singleton_of_maximalIdeal_le
      (π := π) hπ hcorr)

end Valuations
end AlgebraicNumberTheory

end
end


-- ValuedFieldTheory.Valuation.Henselian.Factorization.DegreeBounds
section
noncomputable section

open scoped Polynomial

namespace AlgebraicNumberTheory
namespace Valuations

theorem henselFactorization_map_natDegree_le_of_natDegree_le
    {R k : Type*} [CommRing R] [CommRing k] (φ : R →+* k)
    {P : R[X]} {d : ℕ} (hP : P.natDegree ≤ d) :
    (P.map φ).natDegree ≤ d :=
  Polynomial.natDegree_map_le.trans hP

theorem henselFactorization_natDegree_eq_of_residue_eq_of_le
    {R : Type*} [CommRing R] [IsLocalRing R]
    {P : R[X]} {gbar : (IsLocalRing.ResidueField R)[X]} {m : ℕ}
    (hP : P.natDegree ≤ m)
    (hmap : P.map (IsLocalRing.residue R) = gbar)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0) :
    P.natDegree = m := by
  refine le_antisymm hP ?_
  have hcoeff_map :=
    congrArg (fun Q : (IsLocalRing.ResidueField R)[X] => Q.coeff m) hmap
  have hcoeff :
      IsLocalRing.residue R (P.coeff m) = gbar.coeff m := by
    simpa [Polynomial.coeff_map] using hcoeff_map
  have hgcoeff : gbar.coeff m ≠ 0 := by
    simpa [Polynomial.leadingCoeff, hgbar_nat] using hglead
  have hPcoeff : P.coeff m ≠ 0 := by
    intro hzero
    apply hgcoeff
    rw [← hcoeff, hzero, map_zero]
  exact Polynomial.le_natDegree_of_ne_zero hPcoeff

theorem henselFactorization_residual_right_natDegree_le
    {k : Type*} [Field k] {fbar gbar hbar : k[X]} {m d : ℕ}
    (hfbar : fbar = gbar * hbar)
    (hf : fbar.natDegree ≤ d)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0) :
    hbar.natDegree ≤ d - m := by
  by_cases hh : hbar = 0
  · simp [hh]
  · have hg : gbar ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp hglead
    have hprod : (gbar * hbar).natDegree ≤ d := by
      simpa [hfbar] using hf
    have hsum : m + hbar.natDegree ≤ d := by
      simpa [hgbar_nat, Polynomial.natDegree_mul hg hh] using hprod
    exact Nat.le_sub_of_add_le (by simpa [Nat.add_comm] using hsum)

theorem henselFactorization_error_natDegree_le
    {R : Type*} [CommRing R] {f g h : R[X]} {d m : ℕ}
    (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ m)
    (hh : h.natDegree ≤ d - m) (hmd : m ≤ d) :
    (f - g * h).natDegree ≤ d := by
  have hmul : (g * h).natDegree ≤ d := by
    have hmul' : (g * h).natDegree ≤ m + (d - m) :=
      Polynomial.natDegree_mul_le_of_le hg hh
    have hsum : m + (d - m) = d := by
      rw [Nat.add_comm, Nat.sub_add_cancel hmd]
    simpa [hsum] using hmul'
  have hsub := Polynomial.natDegree_sub_le_of_le hf hmul
  simpa using hsub

theorem henselFactorization_factor_natDegree_le_of_constant_mul_eq
    {R : Type*} [CommRing R] [NoZeroDivisors R] {a : R} (ha : a ≠ 0)
    {P Q : R[X]} {d : ℕ}
    (hP : P.natDegree ≤ d) (hfactor : P = Polynomial.C a * Q) :
    Q.natDegree ≤ d := by
  have hCQ : (Polynomial.C a * Q).natDegree ≤ d := by
    simpa [hfactor] using hP
  simpa [Polynomial.natDegree_C_mul (p := Q) (a0 := ha)] using hCQ

theorem henselFactorization_error_factor_natDegree_le
    {R : Type*} [CommRing R] [NoZeroDivisors R] {π : R} {n : ℕ}
    (hπn : π ^ n ≠ 0)
    {f g h fn : R[X]} {d m : ℕ}
    (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ m)
    (hh : h.natDegree ≤ d - m) (hmd : m ≤ d)
    (hfactor : f - g * h = Polynomial.C (π ^ n) * fn) :
    fn.natDegree ≤ d :=
  henselFactorization_factor_natDegree_le_of_constant_mul_eq
    (a := π ^ n) hπn
    (P := f - g * h) (Q := fn)
    (henselFactorization_error_natDegree_le hf hg hh hmd)
    hfactor

theorem henselFactorization_error_factor_residue_natDegree_le
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} {n : ℕ} (hπn : π ^ n ≠ 0)
    {f g h fn : R[X]} {d m : ℕ}
    (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ m)
    (hh : h.natDegree ≤ d - m) (hmd : m ≤ d)
    (hfactor : f - g * h = Polynomial.C (π ^ n) * fn) :
    (fn.map (IsLocalRing.residue R)).natDegree ≤ d :=
  henselFactorization_map_natDegree_le_of_natDegree_le
    (IsLocalRing.residue R)
    (henselFactorization_error_factor_natDegree_le
      (π := π) hπn hf hg hh hmd hfactor)

end Valuations
end AlgebraicNumberTheory

end
end


-- ValuedFieldTheory.Valuation.Henselian.Factorization.Step
section
noncomputable section

open scoped Polynomial

namespace AlgebraicNumberTheory
namespace Valuations

theorem henselFactorization_update_sub_eq_initial_error_add
    {R : Type*} [CommRing R] {π : R} {n : ℕ} {g g0 p : R[X]} :
    g + Polynomial.C (π ^ n) * p - g0 =
      (g - g0) + Polynomial.C (π ^ n) * p := by
  ring

theorem henselFactorization_update_preserves_reduction_of_mem
    {R : Type*} [CommRing R] [IsLocalRing R] {π : R} {n : ℕ} (hn : 1 ≤ n)
    (hπ : π ∈ IsLocalRing.maximalIdeal R)
    {g g0 p : R[X]}
    (hg : ∀ i : ℕ, (g - g0).coeff i ∈ IsLocalRing.maximalIdeal R) :
    ∀ i : ℕ,
      (g + Polynomial.C (π ^ n) * p - g0).coeff i ∈
        IsLocalRing.maximalIdeal R := by
  intro i
  rw [henselFactorization_update_sub_eq_initial_error_add, Polynomial.coeff_add]
  refine (IsLocalRing.maximalIdeal R).add_mem (hg i) ?_
  rw [Polynomial.coeff_C_mul]
  have hspan :
      π ^ n * p.coeff i ∈ Ideal.span ({π} : Set R) :=
    henselFactorization_pow_mul_mem_span_singleton_of_pos
      (π := π) (x := p.coeff i) hn
  exact
    (henselFactorization_span_singleton_le_ideal_of_mem
      (IsLocalRing.maximalIdeal R) hπ) hspan

theorem henselFactorization_update_preserves_span_singleton
    {R : Type*} [CommRing R] {π : R} {n : ℕ} (hn : 1 ≤ n)
    {g g0 p : R[X]}
    (hg : ∀ i : ℕ, (g - g0).coeff i ∈ Ideal.span ({π} : Set R)) :
    ∀ i : ℕ,
      (g + Polynomial.C (π ^ n) * p - g0).coeff i ∈
        Ideal.span ({π} : Set R) := by
  intro i
  rw [henselFactorization_update_sub_eq_initial_error_add, Polynomial.coeff_add]
  refine (Ideal.span ({π} : Set R)).add_mem (hg i) ?_
  rw [Polynomial.coeff_C_mul]
  exact henselFactorization_pow_mul_mem_span_singleton_of_pos
    (π := π) (x := p.coeff i) hn

theorem henselFactorization_one_step_update_from_division_data_of_mem_le
    {R : Type*} [CommRing R] [IsLocalRing R] {π : R} {n : ℕ} (hn : 1 ≤ n)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    (hπle : IsLocalRing.maximalIdeal R ≤ Ideal.span ({π} : Set R))
    {f g0 h0 g h fn a b qdiv p : R[X]} {m d : ℕ}
    (hfactor : f - g * h = Polynomial.C (π ^ n) * fn)
    (hg : ∀ i : ℕ, (g - g0).coeff i ∈ IsLocalRing.maximalIdeal R)
    (hh : ∀ i : ℕ, (h - h0).coeff i ∈ IsLocalRing.maximalIdeal R)
    (hgdeg : (g0.map (IsLocalRing.residue R)).natDegree = m)
    (hgnonzero : g0.map (IsLocalRing.residue R) ≠ 0)
    (hbez : (a * g0 + b * h0).map (IsLocalRing.residue R) = 1)
    (hdiv : b * fn = g0 * qdiv + p)
    (hfn : (fn.map (IsLocalRing.residue R)).natDegree ≤ d)
    (hh0 : (h0.map (IsLocalRing.residue R)).natDegree ≤ d - m)
    (hp : (p.map (IsLocalRing.residue R)).natDegree ≤ m)
    (hmd : m ≤ d) :
    (henselFactorization_lowPart (d - m) (a * fn + h0 * qdiv)).natDegree ≤ d - m ∧
      (∀ i : ℕ,
        (g + Polynomial.C (π ^ n) * p - g0).coeff i ∈
          IsLocalRing.maximalIdeal R) ∧
        (∀ i : ℕ,
          (h + Polynomial.C (π ^ n) *
              henselFactorization_lowPart (d - m) (a * fn + h0 * qdiv) - h0).coeff i ∈
            IsLocalRing.maximalIdeal R) ∧
          ∃ fnNext : R[X],
            f - (g + Polynomial.C (π ^ n) * p) *
                (h + Polynomial.C (π ^ n) *
                  henselFactorization_lowPart (d - m) (a * fn + h0 * qdiv)) =
              Polynomial.C (π ^ (n + 1)) * fnNext := by
  rcases henselFactorization_correction_after_division_degree_truncation
      (g0 := g0) (h0 := h0) (fn := fn)
      (a := a) (b := b) (q := qdiv) (p := p)
      (m := m) (d := d)
      hgdeg hgnonzero hbez hdiv hfn hh0 hp hmd with
    ⟨hqdeg, hcorrInitial⟩
  have hcorrCurrent :
      ∀ i : ℕ,
        (g * henselFactorization_lowPart (d - m) (a * fn + h0 * qdiv) +
            h * p - fn).coeff i ∈ IsLocalRing.maximalIdeal R :=
    henselFactorization_correction_congruence_replace_initial_factors
      (g0 := g0) (h0 := h0) (g := g) (h := h)
      (fn := fn) (p := p)
      (q := henselFactorization_lowPart (d - m) (a * fn + h0 * qdiv))
      hg hh hcorrInitial
  refine ⟨hqdeg, ?_, ?_, ?_⟩
  · exact henselFactorization_update_preserves_reduction_of_mem
      (π := π) hn hπmem hg
  · exact henselFactorization_update_preserves_reduction_of_mem
      (π := π) hn hπmem hh
  · exact
      henselFactorization_power_update_error_factor_exists_of_maximalIdeal_correction_le
        (π := π) hn hπle hfactor hcorrCurrent

theorem henselFactorization_one_step_update_from_division_data_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] {π : R} {n : ℕ} (hn : 1 ≤ n)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 g h fn a b qdiv p e : R[X]} {m d : ℕ}
    (hfactor : f - g * h = Polynomial.C (π ^ n) * fn)
    (hg : ∀ i : ℕ, (g - g0).coeff i ∈ Ideal.span ({π} : Set R))
    (hh : ∀ i : ℕ, (h - h0).coeff i ∈ Ideal.span ({π} : Set R))
    (hgunit : IsUnit g0.leadingCoeff)
    (hg0nat : g0.natDegree = m)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hdiv : b * fn = g0 * qdiv + p)
    (hfn : fn.natDegree ≤ d)
    (hh0 : h0.natDegree ≤ d - m)
    (hp : p.natDegree ≤ m)
    (hmd : m ≤ d) :
    (henselFactorization_lowPart (d - m) (a * fn + h0 * qdiv)).natDegree ≤ d - m ∧
      (∀ i : ℕ,
        (g + Polynomial.C (π ^ n) * p - g0).coeff i ∈
          Ideal.span ({π} : Set R)) ∧
        (∀ i : ℕ,
          (h + Polynomial.C (π ^ n) *
              henselFactorization_lowPart (d - m) (a * fn + h0 * qdiv) - h0).coeff i ∈
            Ideal.span ({π} : Set R)) ∧
          (∀ i : ℕ,
            (g + Polynomial.C (π ^ n) * p - g0).coeff i ∈
              IsLocalRing.maximalIdeal R) ∧
            (∀ i : ℕ,
              (h + Polynomial.C (π ^ n) *
                  henselFactorization_lowPart (d - m) (a * fn + h0 * qdiv) - h0).coeff i ∈
                IsLocalRing.maximalIdeal R) ∧
              ∃ fnNext : R[X],
                f - (g + Polynomial.C (π ^ n) * p) *
                    (h + Polynomial.C (π ^ n) *
                      henselFactorization_lowPart (d - m) (a * fn + h0 * qdiv)) =
                  Polynomial.C (π ^ (n + 1)) * fnNext := by
  rcases henselFactorization_correction_after_division_degree_truncation_span_singleton
      (π := π) hπmem hgunit hg0nat hbezFactor hdiv hfn hh0 hp hmd with
    ⟨hqdeg, hcorrInitial⟩
  have hcorrCurrent :
      ∀ i : ℕ,
        (g * henselFactorization_lowPart (d - m) (a * fn + h0 * qdiv) +
            h * p - fn).coeff i ∈ Ideal.span ({π} : Set R) :=
    henselFactorization_correction_congruence_replace_initial_factors_span_singleton
      (π := π) (g0 := g0) (h0 := h0) (g := g) (h := h)
      (fn := fn) (p := p)
      (q := henselFactorization_lowPart (d - m) (a * fn + h0 * qdiv))
      hg hh hcorrInitial
  have hgNext :
      ∀ i : ℕ,
        (g + Polynomial.C (π ^ n) * p - g0).coeff i ∈
          Ideal.span ({π} : Set R) :=
    henselFactorization_update_preserves_span_singleton (π := π) hn hg
  have hhNext :
      ∀ i : ℕ,
        (h + Polynomial.C (π ^ n) *
            henselFactorization_lowPart (d - m) (a * fn + h0 * qdiv) - h0).coeff i ∈
          Ideal.span ({π} : Set R) :=
    henselFactorization_update_preserves_span_singleton (π := π) hn hh
  have hspan_le :
      Ideal.span ({π} : Set R) ≤ IsLocalRing.maximalIdeal R :=
    henselFactorization_span_singleton_le_ideal_of_mem
      (IsLocalRing.maximalIdeal R) hπmem
  refine ⟨hqdeg, hgNext, hhNext, ?_, ?_, ?_⟩
  · intro i
    exact hspan_le (hgNext i)
  · intro i
    exact hspan_le (hhNext i)
  · exact henselFactorization_power_update_error_factor_exists
      (π := π) hn hfactor hcorrCurrent

theorem henselFactorization_one_step_update_from_division_degree_lt_of_mem_le
    {R : Type*} [CommRing R] [IsLocalRing R] {π : R} {n : ℕ} (hn : 1 ≤ n)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    (hπle : IsLocalRing.maximalIdeal R ≤ Ideal.span ({π} : Set R))
    {f g0 h0 g h fn a b qdiv p : R[X]} {m d : ℕ}
    (hfactor : f - g * h = Polynomial.C (π ^ n) * fn)
    (hg : ∀ i : ℕ, (g - g0).coeff i ∈ IsLocalRing.maximalIdeal R)
    (hh : ∀ i : ℕ, (h - h0).coeff i ∈ IsLocalRing.maximalIdeal R)
    (hgdeg : (g0.map (IsLocalRing.residue R)).natDegree = m)
    (hg0nat : g0.natDegree = m)
    (hgnonzero : g0.map (IsLocalRing.residue R) ≠ 0)
    (hbez : (a * g0 + b * h0).map (IsLocalRing.residue R) = 1)
    (hdiv : b * fn = g0 * qdiv + p)
    (hpdeg : p.degree < g0.degree)
    (hfn : (fn.map (IsLocalRing.residue R)).natDegree ≤ d)
    (hh0 : (h0.map (IsLocalRing.residue R)).natDegree ≤ d - m)
    (hmd : m ≤ d) :
    (henselFactorization_lowPart (d - m) (a * fn + h0 * qdiv)).natDegree ≤ d - m ∧
      (∀ i : ℕ,
        (g + Polynomial.C (π ^ n) * p - g0).coeff i ∈
          IsLocalRing.maximalIdeal R) ∧
        (∀ i : ℕ,
          (h + Polynomial.C (π ^ n) *
              henselFactorization_lowPart (d - m) (a * fn + h0 * qdiv) - h0).coeff i ∈
            IsLocalRing.maximalIdeal R) ∧
          ∃ fnNext : R[X],
            f - (g + Polynomial.C (π ^ n) * p) *
                (h + Polynomial.C (π ^ n) *
                  henselFactorization_lowPart (d - m) (a * fn + h0 * qdiv)) =
              Polynomial.C (π ^ (n + 1)) * fnNext := by
  exact henselFactorization_one_step_update_from_division_data_of_mem_le
    (π := π) hn hπmem hπle hfactor hg hh hgdeg hgnonzero hbez hdiv hfn hh0
    (henselFactorization_residue_remainder_natDegree_le_of_degree_lt
      (R := R) (g0 := g0) (p := p) hg0nat hpdeg)
    hmd

theorem henselFactorization_exists_one_step_update_of_mem_le
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} {n : ℕ} (hn : 1 ≤ n) (hπn : π ^ n ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    (hπle : IsLocalRing.maximalIdeal R ≤ Ideal.span ({π} : Set R))
    {f g0 h0 g h fn a b : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg : ∀ i : ℕ, (g - g0).coeff i ∈ IsLocalRing.maximalIdeal R)
    (hh : ∀ i : ℕ, (h - h0).coeff i ∈ IsLocalRing.maximalIdeal R)
    (hgdeg : g.natDegree ≤ m)
    (hhdeg : h.natDegree ≤ d - m)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0 : (h0.map (IsLocalRing.residue R)).natDegree ≤ d - m)
    (hbez : (a * g0 + b * h0).map (IsLocalRing.residue R) = 1)
    (hfactor : f - g * h = Polynomial.C (π ^ n) * fn)
    (hmd : m ≤ d) :
    ∃ p q fnNext : R[X],
      p.natDegree ≤ m ∧ q.natDegree ≤ d - m ∧
        (∀ i : ℕ,
          (g + Polynomial.C (π ^ n) * p - g0).coeff i ∈
            IsLocalRing.maximalIdeal R) ∧
          (∀ i : ℕ,
            (h + Polynomial.C (π ^ n) * q - h0).coeff i ∈
              IsLocalRing.maximalIdeal R) ∧
            f - (g + Polynomial.C (π ^ n) * p) *
                (h + Polynomial.C (π ^ n) * q) =
              Polynomial.C (π ^ (n + 1)) * fnNext := by
  have hdegree : g0.natDegree = gbar.natDegree := by
    rw [hg0nat, hgbar_nat]
  rcases henselFactorization_division_by_lifted_factor_degree_lt
      (g0 := g0) (gbar := gbar) hg0map hdegree hglead (b * fn) with
    ⟨qdiv, p, hdiv, hpdeg⟩
  have hpNat : p.natDegree ≤ m :=
    henselFactorization_remainder_natDegree_le_of_degree_lt
      (R := R) (g0 := g0) (p := p) hg0nat hpdeg
  have hgnonzero : g0.map (IsLocalRing.residue R) ≠ 0 := by
    rw [hg0map]
    exact (Polynomial.leadingCoeff_ne_zero).1 hglead
  have hg0resdeg : (g0.map (IsLocalRing.residue R)).natDegree = m := by
    rw [hg0map, hgbar_nat]
  have hfn :
      (fn.map (IsLocalRing.residue R)).natDegree ≤ d :=
    henselFactorization_error_factor_residue_natDegree_le
      (π := π) hπn hf hgdeg hhdeg hmd hfactor
  rcases henselFactorization_one_step_update_from_division_degree_lt_of_mem_le
      (π := π) hn hπmem hπle hfactor hg hh hg0resdeg hg0nat hgnonzero
      hbez hdiv hpdeg hfn hh0 hmd with
    ⟨hqdeg, hgNext, hhNext, hnext⟩
  rcases hnext with ⟨fnNext, hfactorNext⟩
  exact ⟨p, henselFactorization_lowPart (d - m) (a * fn + h0 * qdiv), fnNext,
    hpNat, hqdeg, hgNext, hhNext, hfactorNext⟩

theorem henselFactorization_exists_one_step_update_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} {n : ℕ} (hn : 1 ≤ n) (hπn : π ^ n ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 g h fn a b e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg : ∀ i : ℕ, (g - g0).coeff i ∈ Ideal.span ({π} : Set R))
    (hh : ∀ i : ℕ, (h - h0).coeff i ∈ Ideal.span ({π} : Set R))
    (hgdeg : g.natDegree ≤ m)
    (hhdeg : h.natDegree ≤ d - m)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0 : h0.natDegree ≤ d - m)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hfactor : f - g * h = Polynomial.C (π ^ n) * fn)
    (hmd : m ≤ d) :
    ∃ p q fnNext : R[X],
      p.natDegree ≤ m ∧ q.natDegree ≤ d - m ∧
        (∀ i : ℕ,
          (g + Polynomial.C (π ^ n) * p - g0).coeff i ∈
            Ideal.span ({π} : Set R)) ∧
          (∀ i : ℕ,
            (h + Polynomial.C (π ^ n) * q - h0).coeff i ∈
              Ideal.span ({π} : Set R)) ∧
            (∀ i : ℕ,
              (g + Polynomial.C (π ^ n) * p - g0).coeff i ∈
                IsLocalRing.maximalIdeal R) ∧
              (∀ i : ℕ,
                (h + Polynomial.C (π ^ n) * q - h0).coeff i ∈
                  IsLocalRing.maximalIdeal R) ∧
                f - (g + Polynomial.C (π ^ n) * p) *
                    (h + Polynomial.C (π ^ n) * q) =
                  Polynomial.C (π ^ (n + 1)) * fnNext := by
  have hdegree : g0.natDegree = gbar.natDegree := by
    rw [hg0nat, hgbar_nat]
  rcases henselFactorization_division_by_lifted_factor_degree_lt
      (g0 := g0) (gbar := gbar) hg0map hdegree hglead (b * fn) with
    ⟨qdiv, p, hdiv, hpdeg⟩
  have hpNat : p.natDegree ≤ m :=
    henselFactorization_remainder_natDegree_le_of_degree_lt
      (R := R) (g0 := g0) (p := p) hg0nat hpdeg
  have hgunit : IsUnit g0.leadingCoeff :=
    henselFactorization_lift_leadingCoeff_isUnit_of_natDegree_eq
      hg0map hdegree hglead
  have hfn : fn.natDegree ≤ d :=
    henselFactorization_error_factor_natDegree_le
      (π := π) hπn hf hgdeg hhdeg hmd hfactor
  rcases henselFactorization_one_step_update_from_division_data_of_mem_span
      (π := π) hn hπmem hfactor hg hh hgunit hg0nat
      hbezFactor hdiv hfn hh0 hpNat hmd with
    ⟨hqdeg, hgNext, hhNext, hgNextMax, hhNextMax, hnext⟩
  rcases hnext with ⟨fnNext, hfactorNext⟩
  exact ⟨p, henselFactorization_lowPart (d - m) (a * fn + h0 * qdiv), fnNext,
    hpNat, hqdeg, hgNext, hhNext, hgNextMax, hhNextMax, hfactorNext⟩

theorem henselFactorization_exists_one_step_update_with_degree_bounds_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} {n : ℕ} (hn : 1 ≤ n) (hπn : π ^ n ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 g h fn a b e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg : ∀ i : ℕ, (g - g0).coeff i ∈ Ideal.span ({π} : Set R))
    (hh : ∀ i : ℕ, (h - h0).coeff i ∈ Ideal.span ({π} : Set R))
    (hgdeg : g.natDegree ≤ m)
    (hhdeg : h.natDegree ≤ d - m)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0 : h0.natDegree ≤ d - m)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hfactor : f - g * h = Polynomial.C (π ^ n) * fn)
    (hmd : m ≤ d) :
    ∃ p q fnNext : R[X],
      p.natDegree ≤ m ∧ q.natDegree ≤ d - m ∧
        (g + Polynomial.C (π ^ n) * p).natDegree ≤ m ∧
          (h + Polynomial.C (π ^ n) * q).natDegree ≤ d - m ∧
            (∀ i : ℕ,
              (g + Polynomial.C (π ^ n) * p - g0).coeff i ∈
                Ideal.span ({π} : Set R)) ∧
              (∀ i : ℕ,
                (h + Polynomial.C (π ^ n) * q - h0).coeff i ∈
                  Ideal.span ({π} : Set R)) ∧
                (∀ i : ℕ,
                  (g + Polynomial.C (π ^ n) * p - g0).coeff i ∈
                    IsLocalRing.maximalIdeal R) ∧
                  (∀ i : ℕ,
                    (h + Polynomial.C (π ^ n) * q - h0).coeff i ∈
                      IsLocalRing.maximalIdeal R) ∧
                    f - (g + Polynomial.C (π ^ n) * p) *
                        (h + Polynomial.C (π ^ n) * q) =
                      Polynomial.C (π ^ (n + 1)) * fnNext := by
  rcases henselFactorization_exists_one_step_update_of_mem_span
      (π := π) hn hπn hπmem hf hg hh hgdeg hhdeg
      hg0map hg0nat hgbar_nat hglead hh0 hbezFactor hfactor hmd with
    ⟨p, q, fnNext, hpdeg, hqdeg, hgNext, hhNext,
      hgNextMax, hhNextMax, hfactorNext⟩
  have hgNextDeg :
      (g + Polynomial.C (π ^ n) * p).natDegree ≤ m := by
    have hterm : (Polynomial.C (π ^ n) * p).natDegree ≤ m :=
      (Polynomial.natDegree_C_mul_le (π ^ n) p).trans hpdeg
    exact Polynomial.natDegree_add_le_of_degree_le hgdeg hterm
  have hhNextDeg :
      (h + Polynomial.C (π ^ n) * q).natDegree ≤ d - m := by
    have hterm : (Polynomial.C (π ^ n) * q).natDegree ≤ d - m :=
      (Polynomial.natDegree_C_mul_le (π ^ n) q).trans hqdeg
    exact Polynomial.natDegree_add_le_of_degree_le hhdeg hterm
  exact ⟨p, q, fnNext, hpdeg, hqdeg, hgNextDeg, hhNextDeg,
    hgNext, hhNext, hgNextMax, hhNextMax, hfactorNext⟩

theorem henselFactorization_exists_one_step_update_with_degree_bounds_of_mem_le
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} {n : ℕ} (hn : 1 ≤ n) (hπn : π ^ n ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    (hπle : IsLocalRing.maximalIdeal R ≤ Ideal.span ({π} : Set R))
    {f g0 h0 g h fn a b : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg : ∀ i : ℕ, (g - g0).coeff i ∈ IsLocalRing.maximalIdeal R)
    (hh : ∀ i : ℕ, (h - h0).coeff i ∈ IsLocalRing.maximalIdeal R)
    (hgdeg : g.natDegree ≤ m)
    (hhdeg : h.natDegree ≤ d - m)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0 : (h0.map (IsLocalRing.residue R)).natDegree ≤ d - m)
    (hbez : (a * g0 + b * h0).map (IsLocalRing.residue R) = 1)
    (hfactor : f - g * h = Polynomial.C (π ^ n) * fn)
    (hmd : m ≤ d) :
    ∃ p q fnNext : R[X],
      p.natDegree ≤ m ∧ q.natDegree ≤ d - m ∧
        (g + Polynomial.C (π ^ n) * p).natDegree ≤ m ∧
          (h + Polynomial.C (π ^ n) * q).natDegree ≤ d - m ∧
            (∀ i : ℕ,
              (g + Polynomial.C (π ^ n) * p - g0).coeff i ∈
                IsLocalRing.maximalIdeal R) ∧
              (∀ i : ℕ,
                (h + Polynomial.C (π ^ n) * q - h0).coeff i ∈
                  IsLocalRing.maximalIdeal R) ∧
                f - (g + Polynomial.C (π ^ n) * p) *
                    (h + Polynomial.C (π ^ n) * q) =
                  Polynomial.C (π ^ (n + 1)) * fnNext := by
  rcases henselFactorization_exists_one_step_update_of_mem_le
      (π := π) hn hπn hπmem hπle hf hg hh hgdeg hhdeg
      hg0map hg0nat hgbar_nat hglead hh0 hbez hfactor hmd with
    ⟨p, q, fnNext, hpdeg, hqdeg, hgNext, hhNext, hfactorNext⟩
  have hgNextDeg :
      (g + Polynomial.C (π ^ n) * p).natDegree ≤ m := by
    have hterm : (Polynomial.C (π ^ n) * p).natDegree ≤ m :=
      (Polynomial.natDegree_C_mul_le (π ^ n) p).trans hpdeg
    exact Polynomial.natDegree_add_le_of_degree_le hgdeg hterm
  have hhNextDeg :
      (h + Polynomial.C (π ^ n) * q).natDegree ≤ d - m := by
    have hterm : (Polynomial.C (π ^ n) * q).natDegree ≤ d - m :=
      (Polynomial.natDegree_C_mul_le (π ^ n) q).trans hqdeg
    exact Polynomial.natDegree_add_le_of_degree_le hhdeg hterm
  exact ⟨p, q, fnNext, hpdeg, hqdeg, hgNextDeg, hhNextDeg,
    hgNext, hhNext, hfactorNext⟩

end Valuations
end AlgebraicNumberTheory

end
end


-- ValuedFieldTheory.Valuation.Henselian.Factorization.Iteration
section
noncomputable section

open scoped Polynomial

namespace AlgebraicNumberTheory
namespace Valuations

def henselFactorization_henselIterate {R : Type*} [CommRing R]
    (π : R) (F0 : R[X]) (corr : ℕ → R[X]) : ℕ → R[X]
  | 0 => F0
  | n + 1 =>
      henselFactorization_henselIterate π F0 corr n +
        Polynomial.C (π ^ (n + 1)) * corr (n + 1)

@[simp]
theorem henselFactorization_henselIterate_zero
    {R : Type*} [CommRing R] (π : R) (F0 : R[X]) (corr : ℕ → R[X]) :
    henselFactorization_henselIterate π F0 corr 0 = F0 :=
  rfl

@[simp]
theorem henselFactorization_henselIterate_succ
    {R : Type*} [CommRing R] (π : R) (F0 : R[X]) (corr : ℕ → R[X])
    (n : ℕ) :
    henselFactorization_henselIterate π F0 corr (n + 1) =
      henselFactorization_henselIterate π F0 corr n +
        Polynomial.C (π ^ (n + 1)) * corr (n + 1) :=
  rfl

theorem henselFactorization_henselIterate_reduction_of_mem
    {R : Type*} [CommRing R] [IsLocalRing R] {π : R}
    (hπ : π ∈ IsLocalRing.maximalIdeal R)
    (F0 : R[X]) (corr : ℕ → R[X]) :
    ∀ n i : ℕ,
      (henselFactorization_henselIterate π F0 corr n - F0).coeff i ∈
        IsLocalRing.maximalIdeal R := by
  intro n
  induction n with
  | zero =>
      intro i
      simp
  | succ n ih =>
      intro i
      simpa [henselFactorization_henselIterate_succ] using
        (henselFactorization_update_preserves_reduction_of_mem
          (π := π) (n := n + 1)
          (g := henselFactorization_henselIterate π F0 corr n)
          (g0 := F0) (p := corr (n + 1))
          (Nat.succ_pos n) hπ ih i)

theorem henselFactorization_henselIterate_span_singleton
    {R : Type*} [CommRing R] {π : R}
    (F0 : R[X]) (corr : ℕ → R[X]) :
    ∀ n i : ℕ,
      (henselFactorization_henselIterate π F0 corr n - F0).coeff i ∈
        Ideal.span ({π} : Set R) := by
  intro n
  induction n with
  | zero =>
      intro i
      simp
  | succ n ih =>
      intro i
      simpa [henselFactorization_henselIterate_succ] using
        (henselFactorization_update_preserves_span_singleton
          (π := π) (n := n + 1)
          (g := henselFactorization_henselIterate π F0 corr n)
          (g0 := F0) (p := corr (n + 1))
          (Nat.succ_pos n) ih i)

theorem henselFactorization_henselIterate_natDegree_le
    {R : Type*} [CommRing R] {π : R} {F0 : R[X]} {corr : ℕ → R[X]} {M : ℕ}
    (hF0 : F0.natDegree ≤ M)
    (hcorr : ∀ n : ℕ, (corr n).natDegree ≤ M) :
    ∀ n : ℕ, (henselFactorization_henselIterate π F0 corr n).natDegree ≤ M := by
  intro n
  induction n with
  | zero =>
      simpa using hF0
  | succ n ih =>
      rw [henselFactorization_henselIterate_succ]
      have hterm :
          (Polynomial.C (π ^ (n + 1)) * corr (n + 1)).natDegree ≤ M :=
        (Polynomial.natDegree_C_mul_le (π ^ (n + 1)) (corr (n + 1))).trans
          (hcorr (n + 1))
      exact Polynomial.natDegree_add_le_of_degree_le ih hterm

theorem henselFactorization_henselIterate_eq_of_corr_eq_le
    {R : Type*} [CommRing R] {π : R} {F0 : R[X]}
    {corr corr' : ℕ → R[X]} :
    ∀ n : ℕ,
      (∀ k : ℕ, k ≤ n → corr k = corr' k) →
        henselFactorization_henselIterate π F0 corr n =
          henselFactorization_henselIterate π F0 corr' n := by
  intro n hcorr
  induction n with
  | zero =>
      rfl
  | succ n ih =>
      rw [henselFactorization_henselIterate_succ,
        henselFactorization_henselIterate_succ]
      have hprev :
          henselFactorization_henselIterate π F0 corr n =
            henselFactorization_henselIterate π F0 corr' n :=
        ih (by
          intro k hk
          exact hcorr k (Nat.le_trans hk (Nat.le_succ n)))
      rw [hprev, hcorr (n + 1) le_rfl]

theorem henselFactorization_henselIterate_update_of_lt
    {R : Type*} [CommRing R] (π : R) (F0 : R[X])
    (corr : ℕ → R[X]) {n k : ℕ} (c : R[X]) (h : n < k) :
    henselFactorization_henselIterate π F0 (Function.update corr k c) n =
      henselFactorization_henselIterate π F0 corr n := by
  induction n with
  | zero =>
      rfl
  | succ n ih =>
      rw [henselFactorization_henselIterate_succ,
        henselFactorization_henselIterate_succ]
      have hnlt : n < k := lt_trans (Nat.lt_succ_self n) h
      rw [ih hnlt]
      have hne : n + 1 ≠ k := ne_of_lt h
      rw [Function.update_of_ne hne]

theorem henselFactorization_henselIterate_update_next
    {R : Type*} [CommRing R] (π : R) (F0 : R[X])
    (corr : ℕ → R[X]) (n : ℕ) (c : R[X]) :
    henselFactorization_henselIterate π F0
        (Function.update corr (n + 1) c) (n + 1) =
      henselFactorization_henselIterate π F0 corr n +
        Polynomial.C (π ^ (n + 1)) * c := by
  rw [henselFactorization_henselIterate_succ]
  rw [henselFactorization_henselIterate_update_of_lt
    (π := π) (F0 := F0) (corr := corr) (c := c) (Nat.lt_succ_self n)]
  rw [Function.update_self]

theorem henselFactorization_henselIterate_update_preserves_factor_of_le
    {R : Type*} [CommRing R] {π : R}
    {f g0 h0 : R[X]} (pCorr qCorr : ℕ → R[X])
    {n r : ℕ} (hr : r ≤ n) (p q fn : R[X])
    (hfactor :
      f - henselFactorization_henselIterate π g0 pCorr r *
          henselFactorization_henselIterate π h0 qCorr r =
        Polynomial.C (π ^ (r + 1)) * fn) :
    f - henselFactorization_henselIterate π g0
          (Function.update pCorr (n + 1) p) r *
        henselFactorization_henselIterate π h0
          (Function.update qCorr (n + 1) q) r =
      Polynomial.C (π ^ (r + 1)) * fn := by
  have hrlt : r < n + 1 := Nat.lt_succ_of_le hr
  rw [henselFactorization_henselIterate_update_of_lt
      (π := π) (F0 := g0) (corr := pCorr) (c := p) hrlt,
    henselFactorization_henselIterate_update_of_lt
      (π := π) (F0 := h0) (corr := qCorr) (c := q) hrlt]
  exact hfactor

theorem henselFactorization_henselIterate_update_next_factor
    {R : Type*} [CommRing R] {π : R}
    {f g0 h0 : R[X]} (pCorr qCorr : ℕ → R[X])
    (n : ℕ) (p q fnNext : R[X])
    (hfactorNext :
      f - (henselFactorization_henselIterate π g0 pCorr n +
            Polynomial.C (π ^ (n + 1)) * p) *
          (henselFactorization_henselIterate π h0 qCorr n +
            Polynomial.C (π ^ (n + 1)) * q) =
        Polynomial.C (π ^ (n + 2)) * fnNext) :
    f - henselFactorization_henselIterate π g0
          (Function.update pCorr (n + 1) p) (n + 1) *
        henselFactorization_henselIterate π h0
          (Function.update qCorr (n + 1) q) (n + 1) =
      Polynomial.C (π ^ (n + 2)) * fnNext := by
  rw [henselFactorization_henselIterate_update_next
      (π := π) (F0 := g0) (corr := pCorr) (c := p),
    henselFactorization_henselIterate_update_next
      (π := π) (F0 := h0) (corr := qCorr) (c := q)]
  exact hfactorNext

theorem henselFactorization_update_corr_natDegree_le
    {R : Type*} [CommRing R] {corr : ℕ → R[X]} {k M : ℕ} {c : R[X]}
    (hcorr : ∀ r : ℕ, (corr r).natDegree ≤ M)
    (hc : c.natDegree ≤ M) :
    ∀ r : ℕ, ((Function.update corr k c) r).natDegree ≤ M := by
  intro r
  by_cases h : r = k
  · subst r
    simpa [Function.update_self] using hc
  · rw [Function.update_of_ne h]
    exact hcorr r

theorem henselFactorization_henselIterate_succ_sub_eq
    {R : Type*} [CommRing R] (π : R) (F0 : R[X]) (corr : ℕ → R[X])
    (n : ℕ) :
    henselFactorization_henselIterate π F0 corr (n + 1) -
        henselFactorization_henselIterate π F0 corr n =
      Polynomial.C (π ^ (n + 1)) * corr (n + 1) := by
  rw [henselFactorization_henselIterate_succ]
  ring

theorem henselFactorization_henselIterate_succ_sub_coeff_mem_span_singleton_pow
    {R : Type*} [CommRing R] {π : R} (F0 : R[X]) (corr : ℕ → R[X])
    (n i : ℕ) :
    (henselFactorization_henselIterate π F0 corr (n + 1) -
        henselFactorization_henselIterate π F0 corr n).coeff i ∈
      Ideal.span ({π ^ (n + 1)} : Set R) := by
  rw [henselFactorization_henselIterate_succ_sub_eq, Polynomial.coeff_C_mul]
  refine Ideal.mem_span_singleton'.mpr ⟨(corr (n + 1)).coeff i, ?_⟩
  ring

theorem henselFactorization_henselIterate_succ_sub_coeff_mem_span_pow
    {R : Type*} [CommRing R] {π : R} (F0 : R[X]) (corr : ℕ → R[X])
    (n i : ℕ) :
    (henselFactorization_henselIterate π F0 corr (n + 1) -
        henselFactorization_henselIterate π F0 corr n).coeff i ∈
      Ideal.span ({π} : Set R) ^ (n + 1) := by
  rw [Ideal.span_singleton_pow]
  exact henselFactorization_henselIterate_succ_sub_coeff_mem_span_singleton_pow
    F0 corr n i

theorem henselFactorization_henselIterate_succ_sub_coeff_mem_maximalIdeal_pow_of_mem
    {R : Type*} [CommRing R] [IsLocalRing R] {π : R}
    (hπ : π ∈ IsLocalRing.maximalIdeal R)
    (F0 : R[X]) (corr : ℕ → R[X]) (n i : ℕ) :
    (henselFactorization_henselIterate π F0 corr (n + 1) -
        henselFactorization_henselIterate π F0 corr n).coeff i ∈
      IsLocalRing.maximalIdeal R ^ (n + 1) :=
  henselFactorization_coeff_mem_maximalIdeal_pow_of_factor_of_mem
    (π := π) (n := n + 1) hπ
    (henselFactorization_henselIterate_succ_sub_eq π F0 corr n) i

theorem henselFactorization_henselIterate_sub_coeff_mem_maximalIdeal_pow_of_le_of_mem
    {R : Type*} [CommRing R] [IsLocalRing R] {π : R}
    (hπ : π ∈ IsLocalRing.maximalIdeal R)
    (F0 : R[X]) (corr : ℕ → R[X]) :
    ∀ {m n : ℕ}, m ≤ n → ∀ i : ℕ,
      (henselFactorization_henselIterate π F0 corr n -
          henselFactorization_henselIterate π F0 corr m).coeff i ∈
        IsLocalRing.maximalIdeal R ^ (m + 1) := by
  intro m n hmn
  induction n generalizing m with
  | zero =>
      intro i
      have hm0 : m = 0 := Nat.eq_zero_of_le_zero hmn
      simp [hm0]
  | succ n ih =>
      intro i
      by_cases hm : m = n + 1
      · simp [hm]
      · have hmle : m ≤ n := Nat.lt_succ_iff.mp (lt_of_le_of_ne hmn hm)
        have hprev := ih hmle i
        have hincr :
            (henselFactorization_henselIterate π F0 corr (n + 1) -
                henselFactorization_henselIterate π F0 corr n).coeff i ∈
              IsLocalRing.maximalIdeal R ^ (m + 1) :=
          (Ideal.pow_le_pow_right (Nat.succ_le_succ hmle))
            (henselFactorization_henselIterate_succ_sub_coeff_mem_maximalIdeal_pow_of_mem
              (π := π) hπ F0 corr n i)
        have hsplit :
            henselFactorization_henselIterate π F0 corr (n + 1) -
                henselFactorization_henselIterate π F0 corr m =
              (henselFactorization_henselIterate π F0 corr n -
                  henselFactorization_henselIterate π F0 corr m) +
                (henselFactorization_henselIterate π F0 corr (n + 1) -
                  henselFactorization_henselIterate π F0 corr n) := by
          ring
        rw [hsplit, Polynomial.coeff_add]
        exact (IsLocalRing.maximalIdeal R ^ (m + 1)).add_mem hprev hincr

theorem henselFactorization_henselIterate_sub_coeff_mem_span_pow_of_le
    {R : Type*} [CommRing R] {π : R}
    (F0 : R[X]) (corr : ℕ → R[X]) :
    ∀ {m n : ℕ}, m ≤ n → ∀ i : ℕ,
      (henselFactorization_henselIterate π F0 corr n -
          henselFactorization_henselIterate π F0 corr m).coeff i ∈
        Ideal.span ({π} : Set R) ^ (m + 1) := by
  intro m n hmn
  induction n generalizing m with
  | zero =>
      intro i
      have hm0 : m = 0 := Nat.eq_zero_of_le_zero hmn
      simp [hm0]
  | succ n ih =>
      intro i
      by_cases hm : m = n + 1
      · simp [hm]
      · have hmle : m ≤ n := Nat.lt_succ_iff.mp (lt_of_le_of_ne hmn hm)
        have hprev := ih hmle i
        have hincr :
            (henselFactorization_henselIterate π F0 corr (n + 1) -
                henselFactorization_henselIterate π F0 corr n).coeff i ∈
              Ideal.span ({π} : Set R) ^ (m + 1) :=
          (Ideal.pow_le_pow_right (Nat.succ_le_succ hmle))
            (henselFactorization_henselIterate_succ_sub_coeff_mem_span_pow
              F0 corr n i)
        have hsplit :
            henselFactorization_henselIterate π F0 corr (n + 1) -
                henselFactorization_henselIterate π F0 corr m =
              (henselFactorization_henselIterate π F0 corr n -
                  henselFactorization_henselIterate π F0 corr m) +
                (henselFactorization_henselIterate π F0 corr (n + 1) -
                  henselFactorization_henselIterate π F0 corr n) := by
          ring
        rw [hsplit, Polynomial.coeff_add]
        exact (Ideal.span ({π} : Set R) ^ (m + 1)).add_mem hprev hincr

end Valuations
end AlgebraicNumberTheory

end
end


-- ValuedFieldTheory.Valuation.Henselian.Factorization.FiniteApproximation
section
noncomputable section

open scoped Polynomial

namespace AlgebraicNumberTheory
namespace Valuations

theorem henselFactorization_extend_finite_prefix_one_step_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d n : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0 : h0.natDegree ≤ d - m)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d)
    (pCorr qCorr : ℕ → R[X])
    (hprefix :
      ∀ r : ℕ, r ≤ n →
        ∃ fr : R[X],
          f - henselFactorization_henselIterate π g0 pCorr r *
              henselFactorization_henselIterate π h0 qCorr r =
            Polynomial.C (π ^ (r + 1)) * fr)
    {fn : R[X]}
    (hfactor :
      f - henselFactorization_henselIterate π g0 pCorr n *
          henselFactorization_henselIterate π h0 qCorr n =
        Polynomial.C (π ^ (n + 1)) * fn)
    (hgDeg : (henselFactorization_henselIterate π g0 pCorr n).natDegree ≤ m)
    (hhDeg : (henselFactorization_henselIterate π h0 qCorr n).natDegree ≤ d - m) :
    ∃ p q fnNext : R[X],
      p.natDegree ≤ m ∧ q.natDegree ≤ d - m ∧
        (∀ r : ℕ, r ≤ n →
          ∃ fr : R[X],
            f - henselFactorization_henselIterate π g0
                  (Function.update pCorr (n + 1) p) r *
                henselFactorization_henselIterate π h0
                  (Function.update qCorr (n + 1) q) r =
              Polynomial.C (π ^ (r + 1)) * fr) ∧
          f - henselFactorization_henselIterate π g0
                (Function.update pCorr (n + 1) p) (n + 1) *
              henselFactorization_henselIterate π h0
                (Function.update qCorr (n + 1) q) (n + 1) =
            Polynomial.C (π ^ (n + 2)) * fnNext ∧
            (henselFactorization_henselIterate π g0
                (Function.update pCorr (n + 1) p) (n + 1)).natDegree ≤ m ∧
              (henselFactorization_henselIterate π h0
                  (Function.update qCorr (n + 1) q) (n + 1)).natDegree ≤
                d - m ∧
                (∀ i : ℕ,
                  (henselFactorization_henselIterate π g0
                      (Function.update pCorr (n + 1) p) (n + 1) -
                    g0).coeff i ∈ IsLocalRing.maximalIdeal R) ∧
                  (∀ i : ℕ,
                    (henselFactorization_henselIterate π h0
                        (Function.update qCorr (n + 1) q) (n + 1) -
                      h0).coeff i ∈ IsLocalRing.maximalIdeal R) := by
  have hπpow : π ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hπne
  have hgSpan :
      ∀ i : ℕ,
        (henselFactorization_henselIterate π g0 pCorr n - g0).coeff i ∈
          Ideal.span ({π} : Set R) :=
    henselFactorization_henselIterate_span_singleton (π := π) g0 pCorr n
  have hhSpan :
      ∀ i : ℕ,
        (henselFactorization_henselIterate π h0 qCorr n - h0).coeff i ∈
          Ideal.span ({π} : Set R) :=
    henselFactorization_henselIterate_span_singleton (π := π) h0 qCorr n
  rcases henselFactorization_exists_one_step_update_with_degree_bounds_of_mem_span
      (π := π) (n := n + 1) (Nat.succ_pos n) hπpow hπmem
      (f := f) (g0 := g0) (h0 := h0)
      (g := henselFactorization_henselIterate π g0 pCorr n)
      (h := henselFactorization_henselIterate π h0 qCorr n)
      (fn := fn) (a := a) (b := b) (e := e)
      (gbar := gbar) (m := m) (d := d)
      hf hgSpan hhSpan hgDeg hhDeg hg0map hg0nat hgbar_nat hglead
      hh0 hbezFactor hfactor hmd with
    ⟨p, q, fnNext, hpDeg, hqDeg, hgNextDeg, hhNextDeg,
      _hgNextSpan, _hhNextSpan, hgNextRed, hhNextRed, hfactorNextRaw⟩
  have hfactorNext :
      f - (henselFactorization_henselIterate π g0 pCorr n +
            Polynomial.C (π ^ (n + 1)) * p) *
          (henselFactorization_henselIterate π h0 qCorr n +
            Polynomial.C (π ^ (n + 1)) * q) =
        Polynomial.C (π ^ (n + 2)) * fnNext := by
    simpa [Nat.add_assoc] using hfactorNextRaw
  refine ⟨p, q, fnNext, hpDeg, hqDeg, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    rcases hprefix r hr with ⟨fr, hfr⟩
    exact ⟨fr,
      henselFactorization_henselIterate_update_preserves_factor_of_le
        (π := π) (pCorr := pCorr) (qCorr := qCorr)
        (n := n) (r := r) hr p q fr hfr⟩
  · exact henselFactorization_henselIterate_update_next_factor
      (π := π) (f := f) (g0 := g0) (h0 := h0)
      pCorr qCorr n p q fnNext hfactorNext
  · rw [henselFactorization_henselIterate_update_next
      (π := π) (F0 := g0) (corr := pCorr) (n := n) (c := p)]
    exact hgNextDeg
  · rw [henselFactorization_henselIterate_update_next
      (π := π) (F0 := h0) (corr := qCorr) (n := n) (c := q)]
    exact hhNextDeg
  · intro i
    rw [henselFactorization_henselIterate_update_next
      (π := π) (F0 := g0) (corr := pCorr) (n := n) (c := p)]
    exact hgNextRed i
  · intro i
    rw [henselFactorization_henselIterate_update_next
      (π := π) (F0 := h0) (corr := qCorr) (n := n) (c := q)]
    exact hhNextRed i

end Valuations
end AlgebraicNumberTheory

end
end


-- ValuedFieldTheory.Valuation.Henselian.Factorization.AdicLimits
section
noncomputable section

open scoped Polynomial
open scoped BigOperators

namespace AlgebraicNumberTheory
namespace Valuations

def henselFactorization_adicCoeffCauchy
    {R : Type*} [CommRing R] (I : Ideal R) (x : ℕ → R) : Prop :=
  ∀ {M N : ℕ}, M ≤ N → x N - x M ∈ I ^ (M + 1)

theorem henselFactorization_coeff_adicCoeffCauchy_of_sub_coeff_mem
    {R : Type*} [CommRing R] (I : Ideal R) {Pseq : ℕ → R[X]}
    (hsub :
      ∀ {M N : ℕ}, M ≤ N → ∀ i : ℕ,
        (Pseq N - Pseq M).coeff i ∈ I ^ (M + 1))
    (i : ℕ) :
    henselFactorization_adicCoeffCauchy I (fun N : ℕ => (Pseq N).coeff i) := by
  intro M N hMN
  simpa [henselFactorization_adicCoeffCauchy, Polynomial.coeff_sub] using hsub hMN i

theorem henselFactorization_adicCoeffCauchy_isAdicCauchy
    {R : Type*} [CommRing R] (I : Ideal R) {x : ℕ → R}
    (hx : henselFactorization_adicCoeffCauchy I x) :
    AdicCompletion.IsAdicCauchy I R x := by
  intro M N hMN
  apply SModEq.sub_mem.mpr
  have hdeep : x N - x M ∈ I ^ M :=
    Ideal.pow_le_pow_right (Nat.le_succ M) (hx hMN)
  have hsign : x M - x N ∈ I ^ M := by
    simpa [neg_sub] using (I ^ M).neg_mem hdeep
  simpa [smul_eq_mul, Ideal.mul_top] using hsign

theorem henselFactorization_exists_adicCoeffLimit
    {R : Type*} [CommRing R] (I : Ideal R) [IsPrecomplete I R]
    {x : ℕ → R}
    (hx : henselFactorization_adicCoeffCauchy I x) :
    ∃ L : R, ∀ n : ℕ, x n - L ∈ I ^ n := by
  obtain ⟨L, hL⟩ :=
    IsPrecomplete.prec (show IsPrecomplete I R from inferInstance)
      (henselFactorization_adicCoeffCauchy_isAdicCauchy I hx)
  refine ⟨L, fun n => ?_⟩
  have hmem := SModEq.sub_mem.mp (hL n)
  simpa [smul_eq_mul, Ideal.mul_top] using hmem

def henselFactorization_polyOfLimitCoeffs
    {R : Type*} [Semiring R] (N : ℕ) (c : ℕ → R) : R[X] :=
  Finset.sum (Finset.range (N + 1)) fun i => Polynomial.monomial i (c i)

theorem henselFactorization_polyOfLimitCoeffs_coeff_of_le
    {R : Type*} [Semiring R] {N n : ℕ} (c : ℕ → R) (hn : n ≤ N) :
    (henselFactorization_polyOfLimitCoeffs N c).coeff n = c n := by
  classical
  unfold henselFactorization_polyOfLimitCoeffs
  rw [Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single n]
  · simp
  · intro b _hb hbn
    simp [Polynomial.coeff_monomial, hbn]
  · intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))

theorem henselFactorization_polyOfLimitCoeffs_coeff_eq_zero_of_lt
    {R : Type*} [Semiring R] {N n : ℕ} (c : ℕ → R) (hn : N < n) :
    (henselFactorization_polyOfLimitCoeffs N c).coeff n = 0 := by
  classical
  unfold henselFactorization_polyOfLimitCoeffs
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero ?_
  intro b hb
  have hbn : b ≠ n := by
    intro hbn
    have hn_le : n ≤ N := Nat.lt_succ_iff.mp (by simpa [hbn] using hb)
    exact (Nat.not_lt_of_ge hn_le) hn
  simp [Polynomial.coeff_monomial, hbn]

theorem henselFactorization_polyOfLimitCoeffs_natDegree_le
    {R : Type*} [Semiring R] (N : ℕ) (c : ℕ → R) :
    (henselFactorization_polyOfLimitCoeffs N c).natDegree ≤ N := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  exact henselFactorization_polyOfLimitCoeffs_coeff_eq_zero_of_lt (c := c) hn

theorem henselFactorization_exists_limitPolynomial_of_bounded_coeffLimits
    {R : Type*} [CommRing R] (I : Ideal R) [IsPrecomplete I R]
    {N : ℕ} {Pseq : ℕ → R[X]}
    (hdeg : ∀ n : ℕ, (Pseq n).natDegree ≤ N)
    (hcauchy :
      ∀ i : ℕ, henselFactorization_adicCoeffCauchy I
        (fun n : ℕ => (Pseq n).coeff i)) :
    ∃ P : R[X], P.natDegree ≤ N ∧
      ∀ n i : ℕ, (Pseq n - P).coeff i ∈ I ^ n := by
  classical
  let L : ℕ → R :=
    fun i =>
      Classical.choose
        (henselFactorization_exists_adicCoeffLimit (I := I) (hcauchy i))
  let P : R[X] := henselFactorization_polyOfLimitCoeffs N L
  refine ⟨P, henselFactorization_polyOfLimitCoeffs_natDegree_le N L, ?_⟩
  intro n i
  by_cases hi : i ≤ N
  · have hlim :=
      Classical.choose_spec
        (henselFactorization_exists_adicCoeffLimit (I := I) (hcauchy i)) n
    simpa [P, L, Polynomial.coeff_sub,
      henselFactorization_polyOfLimitCoeffs_coeff_of_le (c := L) hi] using hlim
  · have hlt : N < i := Nat.lt_of_not_ge hi
    have hseq : (Pseq n).coeff i = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (hdeg n) hlt)
    have hP : P.coeff i = 0 :=
      henselFactorization_polyOfLimitCoeffs_coeff_eq_zero_of_lt (c := L) hlt
    simp [Polynomial.coeff_sub, hseq, hP]

theorem henselFactorization_mul_left_coeff_mem_ideal
    {R : Type*} [CommRing R] (I : Ideal R) {A B : R[X]}
    (hA : ∀ i : ℕ, A.coeff i ∈ I) :
    ∀ i : ℕ, (A * B).coeff i ∈ I := by
  intro i
  rw [Polynomial.coeff_mul]
  exact I.sum_mem fun p _hp => I.mul_mem_right _ (hA p.1)

theorem henselFactorization_mul_right_coeff_mem_ideal
    {R : Type*} [CommRing R] (I : Ideal R) {A B : R[X]}
    (hB : ∀ i : ℕ, B.coeff i ∈ I) :
    ∀ i : ℕ, (A * B).coeff i ∈ I := by
  intro i
  rw [Polynomial.coeff_mul]
  exact I.sum_mem fun p _hp => I.mul_mem_left _ (hB p.2)

theorem henselFactorization_mul_sub_mul_coeff_mem_of_coeff_mem
    {R : Type*} [CommRing R] (I : Ideal R) {A A' B B' : R[X]}
    (hA : ∀ i : ℕ, (A - A').coeff i ∈ I)
    (hB : ∀ i : ℕ, (B - B').coeff i ∈ I) :
    ∀ i : ℕ, (A * B - A' * B').coeff i ∈ I := by
  have hdecomp : A * B - A' * B' = (A - A') * B + A' * (B - B') := by
    ring
  intro i
  rw [hdecomp, Polynomial.coeff_add]
  exact I.add_mem
    (henselFactorization_mul_left_coeff_mem_ideal (I := I) hA i)
    (henselFactorization_mul_right_coeff_mem_ideal (I := I) hB i)

theorem henselFactorization_limit_factor_coeff_mem_of_approximants
    {R : Type*} [CommRing R] (I : Ideal R)
    {f G H Gn Hn : R[X]}
    (herr : ∀ i : ℕ, (f - Gn * Hn).coeff i ∈ I)
    (hG : ∀ i : ℕ, (Gn - G).coeff i ∈ I)
    (hH : ∀ i : ℕ, (Hn - H).coeff i ∈ I) :
    ∀ i : ℕ, (f - G * H).coeff i ∈ I := by
  have hdecomp : f - G * H = (f - Gn * Hn) + (Gn * Hn - G * H) := by
    ring
  intro i
  rw [hdecomp, Polynomial.coeff_add]
  exact I.add_mem (herr i)
    (henselFactorization_mul_sub_mul_coeff_mem_of_coeff_mem
      (I := I) hG hH i)

theorem henselFactorization_polynomial_eq_zero_of_coeff_mem_all_powers
    {R : Type*} [CommRing R] (I : Ideal R) [IsHausdorff I R]
    {P : R[X]}
    (hP : ∀ n i : ℕ, P.coeff i ∈ I ^ n) :
    P = 0 := by
  ext i
  apply IsHausdorff.haus (show IsHausdorff I R from inferInstance)
  intro n
  have hmem : P.coeff i - 0 ∈ I ^ n := by
    simpa using hP n i
  simpa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] using hmem

theorem henselFactorization_limit_factor_eq_of_approximants
    {R : Type*} [CommRing R] (I : Ideal R) [IsHausdorff I R]
    {f G H : R[X]} {Gseq Hseq : ℕ → R[X]}
    (herr : ∀ n i : ℕ, (f - Gseq n * Hseq n).coeff i ∈ I ^ n)
    (hG : ∀ n i : ℕ, (Gseq n - G).coeff i ∈ I ^ n)
    (hH : ∀ n i : ℕ, (Hseq n - H).coeff i ∈ I ^ n) :
    f = G * H := by
  have hzero : f - G * H = 0 := by
    apply henselFactorization_polynomial_eq_zero_of_coeff_mem_all_powers (I := I)
    intro n i
    exact henselFactorization_limit_factor_coeff_mem_of_approximants
      (I := I ^ n) (herr n) (hG n) (hH n) i
  exact sub_eq_zero.mp hzero

theorem henselFactorization_limit_reduction_of_approx_reduction
    {R : Type*} [CommRing R] (I : Ideal R)
    {P P0 : R[X]} {Pseq : ℕ → R[X]}
    (hlim : ∀ n i : ℕ, (Pseq n - P).coeff i ∈ I ^ n)
    (hred : ∀ n i : ℕ, (Pseq n - P0).coeff i ∈ I) :
    ∀ i : ℕ, (P - P0).coeff i ∈ I := by
  intro i
  have hlim1 : (Pseq 1 - P).coeff i ∈ I := by
    simpa using hlim 1 i
  have hred1 : (Pseq 1 - P0).coeff i ∈ I := hred 1 i
  have hdecomp : P - P0 = -(Pseq 1 - P) + (Pseq 1 - P0) := by
    ring
  rw [hdecomp, Polynomial.coeff_add, Polynomial.coeff_neg]
  exact I.add_mem (I.neg_mem hlim1) hred1

theorem henselFactorization_map_eq_of_sub_coeff_mem_ker
    {R k : Type*} [CommRing R] [CommRing k] (φ : R →+* k)
    {P Q : R[X]}
    (hcoeff : ∀ i : ℕ, (P - Q).coeff i ∈ RingHom.ker φ) :
    P.map φ = Q.map φ := by
  have hzero : (P - Q).map φ = 0 :=
    (henselFactorization_map_eq_zero_iff_coeff_mem_ker φ (P - Q)).2 hcoeff
  rw [Polynomial.map_sub] at hzero
  exact sub_eq_zero.mp hzero

theorem henselFactorization_residue_map_eq_of_sub_coeff_mem_maximalIdeal
    {R : Type*} [CommRing R] [IsLocalRing R] {P Q : R[X]}
    (hcoeff : ∀ i : ℕ, (P - Q).coeff i ∈ IsLocalRing.maximalIdeal R) :
    P.map (IsLocalRing.residue R) = Q.map (IsLocalRing.residue R) := by
  apply henselFactorization_map_eq_of_sub_coeff_mem_ker
  intro i
  have hi := hcoeff i
  rwa [IsLocalRing.ker_residue]

end Valuations
end AlgebraicNumberTheory

end
end


-- ValuedFieldTheory.Valuation.Henselian.Factorization.CoefficientMinimum
section
noncomputable section

open scoped Polynomial

namespace AlgebraicNumberTheory
namespace Valuations

theorem henselFactorization_exists_mem_finset_dvd_all
    {R : Type*} [Monoid R] [PreValuationRing R] {s : Finset R}
    (hs : s.Nonempty) :
    ∃ π ∈ s, ∀ x ∈ s, π ∣ x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rcases hs with ⟨x, hx⟩
      simp at hx
  | @insert a s ha ih =>
      by_cases hs' : s.Nonempty
      · rcases ih hs' with ⟨π, hπs, hπall⟩
        rcases ValuationRing.dvd_total π a with hπa | haπ
        · refine ⟨π, Finset.mem_insert_of_mem hπs, ?_⟩
          intro x hx
          rw [Finset.mem_insert] at hx
          rcases hx with rfl | hxs
          · exact hπa
          · exact hπall x hxs
        · refine ⟨a, Finset.mem_insert_self a s, ?_⟩
          intro x hx
          rw [Finset.mem_insert] at hx
          rcases hx with rfl | hxs
          · exact dvd_refl _
          · exact dvd_trans haπ (hπall x hxs)
      · refine ⟨a, Finset.mem_insert_self a s, ?_⟩
        intro x hx
        rw [Finset.mem_insert] at hx
        rcases hx with rfl | hxs
        · exact dvd_refl _
        · exact False.elim (hs' ⟨x, hxs⟩)

def henselFactorization_twoPolynomialCoeffFinset
    {R : Type*} [Semiring R] (P Q : R[X]) : Finset R := by
  classical
  exact P.support.image (fun n => P.coeff n) ∪
    Q.support.image (fun n => Q.coeff n)

theorem henselFactorization_mem_twoPolynomialCoeffFinset_left
    {R : Type*} [Semiring R] {P Q : R[X]} {n : ℕ}
    (hn : n ∈ P.support) :
    P.coeff n ∈ henselFactorization_twoPolynomialCoeffFinset P Q := by
  classical
  unfold henselFactorization_twoPolynomialCoeffFinset
  exact Finset.mem_union.mpr
    (Or.inl (Finset.mem_image.mpr ⟨n, hn, rfl⟩))

theorem henselFactorization_mem_twoPolynomialCoeffFinset_right
    {R : Type*} [Semiring R] {P Q : R[X]} {n : ℕ}
    (hn : n ∈ Q.support) :
    Q.coeff n ∈ henselFactorization_twoPolynomialCoeffFinset P Q := by
  classical
  unfold henselFactorization_twoPolynomialCoeffFinset
  exact Finset.mem_union.mpr
    (Or.inr (Finset.mem_image.mpr ⟨n, hn, rfl⟩))

theorem henselFactorization_ne_zero_of_mem_twoPolynomialCoeffFinset
    {R : Type*} [Semiring R] {P Q : R[X]} {x : R}
    (hx : x ∈ henselFactorization_twoPolynomialCoeffFinset P Q) :
    x ≠ 0 := by
  classical
  unfold henselFactorization_twoPolynomialCoeffFinset at hx
  rw [Finset.mem_union] at hx
  rcases hx with hx | hx
  · rcases Finset.mem_image.mp hx with ⟨n, hn, rfl⟩
    simpa [Polynomial.mem_support_iff] using hn
  · rcases Finset.mem_image.mp hx with ⟨n, hn, rfl⟩
    simpa [Polynomial.mem_support_iff] using hn

theorem henselFactorization_exists_coeff_dvd_all_two_polynomials
    {R : Type*} [CommRing R] [PreValuationRing R] {P Q : R[X]}
    (hs : (henselFactorization_twoPolynomialCoeffFinset P Q).Nonempty) :
    ∃ π ∈ henselFactorization_twoPolynomialCoeffFinset P Q,
      (∀ n : ℕ, π ∣ P.coeff n) ∧
        (∀ n : ℕ, π ∣ Q.coeff n) := by
  classical
  rcases henselFactorization_exists_mem_finset_dvd_all
      (R := R) (s := henselFactorization_twoPolynomialCoeffFinset P Q) hs with
    ⟨π, hπ, hπall⟩
  refine ⟨π, hπ, ?_, ?_⟩
  · intro n
    by_cases hn : n ∈ P.support
    · exact hπall (P.coeff n)
        (henselFactorization_mem_twoPolynomialCoeffFinset_left
          (P := P) (Q := Q) hn)
    · rw [Polynomial.notMem_support_iff.mp hn]
      exact dvd_zero π
  · intro n
    by_cases hn : n ∈ Q.support
    · exact hπall (Q.coeff n)
        (henselFactorization_mem_twoPolynomialCoeffFinset_right
          (P := P) (Q := Q) hn)
    · rw [Polynomial.notMem_support_iff.mp hn]
      exact dvd_zero π

theorem henselFactorization_exists_coeff_mem_ideal_dvd_all_two_polynomials
    {R : Type*} [CommRing R] [PreValuationRing R] {I : Ideal R}
    {P Q : R[X]}
    (hP : ∀ n : ℕ, P.coeff n ∈ I)
    (hQ : ∀ n : ℕ, Q.coeff n ∈ I)
    (hs : (henselFactorization_twoPolynomialCoeffFinset P Q).Nonempty) :
    ∃ π ∈ I,
      π ∈ henselFactorization_twoPolynomialCoeffFinset P Q ∧
        (∀ n : ℕ, π ∣ P.coeff n) ∧
          (∀ n : ℕ, π ∣ Q.coeff n) := by
  classical
  rcases henselFactorization_exists_coeff_dvd_all_two_polynomials
      (R := R) (P := P) (Q := Q) hs with
    ⟨π, hπcoeff, hπP, hπQ⟩
  have hπI : π ∈ I := by
    unfold henselFactorization_twoPolynomialCoeffFinset at hπcoeff
    rw [Finset.mem_union] at hπcoeff
    rcases hπcoeff with hπleft | hπright
    · rcases Finset.mem_image.mp hπleft with ⟨n, _hn, hnπ⟩
      rw [← hnπ]
      exact hP n
    · rcases Finset.mem_image.mp hπright with ⟨n, _hn, hnπ⟩
      rw [← hnπ]
      exact hQ n
  exact ⟨π, hπI, hπcoeff, hπP, hπQ⟩

theorem henselFactorization_exists_coeff_mem_ideal_minimum_factor_two_polynomials
    {R : Type*} [CommRing R] [PreValuationRing R] {I : Ideal R}
    {P Q : R[X]}
    (hP : ∀ n : ℕ, P.coeff n ∈ I)
    (hQ : ∀ n : ℕ, Q.coeff n ∈ I)
    (hs : (henselFactorization_twoPolynomialCoeffFinset P Q).Nonempty) :
    ∃ π ∈ I,
      π ∈ henselFactorization_twoPolynomialCoeffFinset P Q ∧
        (∃ P' : R[X], P = Polynomial.C π * P') ∧
          (∃ Q' : R[X], Q = Polynomial.C π * Q') := by
  classical
  rcases henselFactorization_exists_coeff_mem_ideal_dvd_all_two_polynomials
      (R := R) (I := I) (P := P) (Q := Q) hP hQ hs with
    ⟨π, hπI, hπcoeff, hπP, hπQ⟩
  refine ⟨π, hπI, hπcoeff, ?_, ?_⟩
  · exact henselFactorization_exists_factor_of_coeff_mem_span_singleton
      (a := π) (P := P) (by
        intro n
        rw [Ideal.mem_span_singleton]
        exact hπP n)
  · exact henselFactorization_exists_factor_of_coeff_mem_span_singleton
      (a := π) (P := Q) (by
        intro n
        rw [Ideal.mem_span_singleton]
        exact hπQ n)

theorem henselFactorization_exists_pi_factor_initial_errors_of_nonempty
    {R : Type*} [CommRing R] [IsLocalRing R] [PreValuationRing R]
    {f g0 h0 a b : R[X]}
    (herr : ∀ n : ℕ, (f - g0 * h0).coeff n ∈
      IsLocalRing.maximalIdeal R)
    (hbezerr : ∀ n : ℕ, (a * g0 + b * h0 - 1).coeff n ∈
      IsLocalRing.maximalIdeal R)
    (hs :
      (henselFactorization_twoPolynomialCoeffFinset
        (f - g0 * h0) (a * g0 + b * h0 - 1)).Nonempty) :
    ∃ π ∈ IsLocalRing.maximalIdeal R,
      π ∈ henselFactorization_twoPolynomialCoeffFinset
        (f - g0 * h0) (a * g0 + b * h0 - 1) ∧
        (∃ f1 : R[X], f - g0 * h0 = Polynomial.C π * f1) ∧
          (∃ e1 : R[X],
            a * g0 + b * h0 - 1 = Polynomial.C π * e1) := by
  exact henselFactorization_exists_coeff_mem_ideal_minimum_factor_two_polynomials
    (R := R) (I := IsLocalRing.maximalIdeal R)
    (P := f - g0 * h0) (Q := a * g0 + b * h0 - 1)
    herr hbezerr hs

theorem henselFactorization_exists_pi_factor_initial_errors_of_residue_lifts_of_nonempty
    {R : Type*} [CommRing R] [IsLocalRing R] [PreValuationRing R]
    {f g0 h0 a b : R[X]}
    {gbar hbar : (IsLocalRing.ResidueField R)[X]}
    (hfbar : f.map (IsLocalRing.residue R) = gbar * hbar)
    (hg0 : g0.map (IsLocalRing.residue R) = gbar)
    (hh0 : h0.map (IsLocalRing.residue R) = hbar)
    (hbez : (a * g0 + b * h0).map (IsLocalRing.residue R) = 1)
    (hs :
      (henselFactorization_twoPolynomialCoeffFinset
        (f - g0 * h0) (a * g0 + b * h0 - 1)).Nonempty) :
    ∃ π ∈ IsLocalRing.maximalIdeal R,
      π ∈ henselFactorization_twoPolynomialCoeffFinset
        (f - g0 * h0) (a * g0 + b * h0 - 1) ∧
        (∃ f1 : R[X], f - g0 * h0 = Polynomial.C π * f1) ∧
          (∃ e1 : R[X],
            a * g0 + b * h0 - 1 = Polynomial.C π * e1) := by
  exact henselFactorization_exists_pi_factor_initial_errors_of_nonempty
    (R := R) (f := f) (g0 := g0) (h0 := h0) (a := a) (b := b)
    (henselFactorization_coeff_mem_maximalIdeal_sub_mul_of_residue_lifts
      hfbar hg0 hh0)
    (henselFactorization_coeff_mem_maximalIdeal_sub_one_of_bezout_lift hbez)
    hs

theorem henselFactorization_left_eq_zero_of_twoPolynomialCoeffFinset_empty
    {R : Type*} [Semiring R] {P Q : R[X]}
    (h : henselFactorization_twoPolynomialCoeffFinset P Q = ∅) :
    P = 0 := by
  ext n
  by_cases hn : n ∈ P.support
  · have hmem :
        P.coeff n ∈ henselFactorization_twoPolynomialCoeffFinset P Q :=
      henselFactorization_mem_twoPolynomialCoeffFinset_left
        (P := P) (Q := Q) hn
    rw [h] at hmem
    simp at hmem
  · exact Polynomial.notMem_support_iff.mp hn

theorem henselFactorization_right_eq_zero_of_twoPolynomialCoeffFinset_empty
    {R : Type*} [Semiring R] {P Q : R[X]}
    (h : henselFactorization_twoPolynomialCoeffFinset P Q = ∅) :
    Q = 0 := by
  ext n
  by_cases hn : n ∈ Q.support
  · have hmem :
        Q.coeff n ∈ henselFactorization_twoPolynomialCoeffFinset P Q :=
      henselFactorization_mem_twoPolynomialCoeffFinset_right
        (P := P) (Q := Q) hn
    rw [h] at hmem
    simp at hmem
  · exact Polynomial.notMem_support_iff.mp hn

theorem henselFactorization_twoPolynomialCoeffFinset_empty_iff
    {R : Type*} [Semiring R] {P Q : R[X]} :
    henselFactorization_twoPolynomialCoeffFinset P Q = ∅ ↔ P = 0 ∧ Q = 0 := by
  classical
  constructor
  · intro h
    exact ⟨
      henselFactorization_left_eq_zero_of_twoPolynomialCoeffFinset_empty
        (P := P) (Q := Q) h,
      henselFactorization_right_eq_zero_of_twoPolynomialCoeffFinset_empty
        (P := P) (Q := Q) h⟩
  · rintro ⟨rfl, rfl⟩
    unfold henselFactorization_twoPolynomialCoeffFinset
    simp

end Valuations
end AlgebraicNumberTheory

end
end


-- ValuedFieldTheory.LocalField.NonarchimedeanLocalField.NormQuotient
section
namespace LocalFieldTheory

noncomputable section

universe u v

def localNormSubgroup (K L : Type u) [Field K] [Field L] [Algebra K L] : Subgroup Kˣ :=
  (normUnits K L).range

def NormQuotient (K L : Type u) [Field K] [Field L] [Algebra K L] : Type u :=
  Kˣ ⧸ localNormSubgroup K L

instance normQuotientCommGroup (K L : Type u) [Field K] [Field L] [Algebra K L] :
    CommGroup (NormQuotient K L) := by
  change CommGroup (Kˣ ⧸ localNormSubgroup K L)
  infer_instance

def normQuotientConcreteEquiv
    (K L : Type u) [Field K] [Field L] [Algebra K L] :
    NormQuotient K L ≃* Kˣ ⧸ localNormSubgroup K L := by
  change (Kˣ ⧸ localNormSubgroup K L) ≃* Kˣ ⧸ localNormSubgroup K L
  exact MulEquiv.refl _

def normClass (K L : Type u) [Field K] [Field L] [Algebra K L] :
    Kˣ →* NormQuotient K L := by
  change Kˣ →* Kˣ ⧸ localNormSubgroup K L
  let N := localNormSubgroup K L
  exact QuotientGroup.mk' N

@[simp]
theorem normQuotientConcreteEquiv_normClass
    (K L : Type u) [Field K] [Field L] [Algebra K L] (x : Kˣ) :
    normQuotientConcreteEquiv K L (normClass K L x) =
      QuotientGroup.mk x := by
  rfl

def normQuotientLift {K L : Type u} {M : Type v} [Field K] [Field L] [Algebra K L]
    [Group M] (f : Kˣ →* M) (h : localNormSubgroup K L ≤ f.ker) :
    NormQuotient K L →* M := by
  change (Kˣ ⧸ localNormSubgroup K L) →* M
  let N := localNormSubgroup K L
  exact QuotientGroup.lift N f h

@[simp]
theorem normQuotientLift_normClass {K L : Type u} {M : Type v} [Field K] [Field L]
    [Algebra K L] [Group M] (f : Kˣ →* M)
    (h : localNormSubgroup K L ≤ f.ker) (x : Kˣ) :
    normQuotientLift f h (normClass K L x) = f x := by
  rfl

theorem normQuotientLift_surjective {K L : Type u} {M : Type v} [Field K] [Field L]
    [Algebra K L] [Group M] (f : Kˣ →* M)
    (h : localNormSubgroup K L ≤ f.ker) (hf : Function.Surjective f) :
    Function.Surjective (normQuotientLift f h) := by
  intro y
  obtain ⟨x, rfl⟩ := hf y
  exact ⟨normClass K L x, normQuotientLift_normClass f h x⟩

def normQuotientEquivOfSubgroupEq
    (K L : Type u) [Field K] [Field L] [Algebra K L]
    (N : Subgroup Kˣ) (h : localNormSubgroup K L = N) :
    NormQuotient K L ≃* Kˣ ⧸ N := by
  change (Kˣ ⧸ localNormSubgroup K L) ≃* (Kˣ ⧸ N)
  exact QuotientGroup.quotientMulEquivOfEq h

@[simp]
theorem normQuotientEquivOfSubgroupEq_normClass
    (K L : Type u) [Field K] [Field L] [Algebra K L]
    (N : Subgroup Kˣ) (h : localNormSubgroup K L = N) (x : Kˣ) :
    normQuotientEquivOfSubgroupEq K L N h (normClass K L x) =
      QuotientGroup.mk x := by
  change QuotientGroup.quotientMulEquivOfEq h (QuotientGroup.mk x) =
    QuotientGroup.mk x
  exact QuotientGroup.quotientMulEquivOfEq_mk h x

def normQuotientEquivOfNormSubgroupEq
    (K L M : Type u) [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M]
    (h : localNormSubgroup K L = localNormSubgroup K M) :
    NormQuotient K L ≃* NormQuotient K M := by
  change (Kˣ ⧸ localNormSubgroup K L) ≃* (Kˣ ⧸ localNormSubgroup K M)
  exact QuotientGroup.quotientMulEquivOfEq h

@[simp]
theorem normQuotientEquivOfNormSubgroupEq_normClass
    (K L M : Type u) [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M]
    (h : localNormSubgroup K L = localNormSubgroup K M) (x : Kˣ) :
    normQuotientEquivOfNormSubgroupEq K L M h (normClass K L x) =
      normClass K M x := by
  change QuotientGroup.quotientMulEquivOfEq h (QuotientGroup.mk x) =
    QuotientGroup.mk x
  exact QuotientGroup.quotientMulEquivOfEq_mk h x

def normQuotientEquivOfSurjective
    {K L : Type u} {M : Type v} [Field K] [Field L] [Algebra K L]
    [Group M] (f : Kˣ →* M) (hf : Function.Surjective f)
    (hker : f.ker = localNormSubgroup K L) : NormQuotient K L ≃* M := by
  change (Kˣ ⧸ localNormSubgroup K L) ≃* M
  exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective f hf)

@[simp]
theorem normQuotientEquivOfSurjective_normClass
    {K L : Type u} {M : Type v} [Field K] [Field L] [Algebra K L]
    [Group M] (f : Kˣ →* M) (hf : Function.Surjective f)
    (hker : f.ker = localNormSubgroup K L) (x : Kˣ) :
    normQuotientEquivOfSurjective f hf hker (normClass K L x) = f x := by
  change
    ((QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective f hf))
        (QuotientGroup.mk x) = f x
  rw [MulEquiv.trans_apply, QuotientGroup.quotientMulEquivOfEq_mk]
  rfl

protected theorem NormQuotient.inductionOn {K L : Type u} [Field K] [Field L]
    [Algebra K L] {motive : NormQuotient K L → Prop}
    (q : NormQuotient K L)
    (h : ∀ x : Kˣ, motive (normClass K L x)) : motive q := by
  change motive (show Kˣ ⧸ localNormSubgroup K L from q)
  refine QuotientGroup.induction_on q ?_
  intro x
  exact h x

theorem mk_normUnits_eq_one (K L : Type u) [Field K] [Field L] [Algebra K L] (x : Lˣ) :
    normClass K L (normUnits K L x) = 1 := by
  exact (QuotientGroup.eq_one_iff (normUnits K L x)).2 ⟨x, rfl⟩

theorem normClass_eq_one_iff (K L : Type u) [Field K] [Field L]
    [Algebra K L] (x : Kˣ) :
    normClass K L x = 1 ↔ ∃ y : Lˣ, normUnits K L y = x := by
  rw [← MonoidHom.mem_range]
  exact QuotientGroup.eq_one_iff x

theorem normClass_eq_iff_div_mem (K L : Type u) [Field K] [Field L]
    [Algebra K L] (x y : Kˣ) :
    normClass K L x = normClass K L y ↔
      x / y ∈ localNormSubgroup K L :=
  by
    let N := localNormSubgroup K L
    exact QuotientGroup.eq_iff_div_mem (N := N)

theorem normClass_ker (K L : Type u) [Field K] [Field L] [Algebra K L] :
    MonoidHom.ker (normClass K L) = localNormSubgroup K L :=
  by
    let N := localNormSubgroup K L
    exact QuotientGroup.ker_mk' (N := N)

theorem normClass_mem_ker_iff (K L : Type u) [Field K] [Field L]
    [Algebra K L] (x : Kˣ) :
    x ∈ MonoidHom.ker (normClass K L) ↔ x ∈ localNormSubgroup K L := by
  rw [normClass_ker K L]

theorem normClass_eq_one_iff_mem (K L : Type u) [Field K] [Field L]
    [Algebra K L] (x : Kˣ) :
    normClass K L x = 1 ↔ x ∈ localNormSubgroup K L := by
  rw [← normClass_mem_ker_iff K L x]
  rfl

def normQuotientMapOfLE
    (K L M : Type u) [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M]
    (h : localNormSubgroup K L ≤ localNormSubgroup K M) :
    NormQuotient K L →* NormQuotient K M :=
  normQuotientLift (normClass K M) fun x hx =>
    (normClass_eq_one_iff_mem K M x).2 (h hx)

@[simp]
theorem normQuotientMapOfLE_normClass
    (K L M : Type u) [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M]
    (h : localNormSubgroup K L ≤ localNormSubgroup K M) (x : Kˣ) :
    normQuotientMapOfLE K L M h (normClass K L x) = normClass K M x := by
  exact normQuotientLift_normClass (normClass K M) _ x

theorem normUnits_self_apply (K : Type u) [Field K] (x : Kˣ) :
    normUnits K K x = x := by
  ext
  simp [normUnits]

theorem localNormSubgroup_self (K : Type u) [Field K] :
    localNormSubgroup K K = ⊤ := by
  ext x
  constructor
  · intro _
    exact Subgroup.mem_top x
  · intro _
    exact ⟨x, normUnits_self_apply K x⟩

theorem normQuotient_self_eq_one (K : Type u) [Field K] (x : NormQuotient K K) :
    x = 1 := by
  refine NormQuotient.inductionOn (motive := fun q => q = 1) x ?_
  intro a
  exact (normClass_eq_one_iff_mem K K a).2 (by
    rw [localNormSubgroup_self K]
    exact Subgroup.mem_top a)

instance normQuotient_self_subsingleton (K : Type u) [Field K] :
    Subsingleton (NormQuotient K K) where
  allEq x y := by
    rw [normQuotient_self_eq_one K x, normQuotient_self_eq_one K y]

theorem normClass_eq_one_of_mem (K L : Type u) [Field K] [Field L]
    [Algebra K L] {x : Kˣ} (hx : x ∈ localNormSubgroup K L) :
    normClass K L x = 1 :=
  (normClass_eq_one_iff_mem K L x).2 hx

theorem normClass_normUnits_zpow_eq_one
    (K L : Type u) [Field K] [Field L] [Algebra K L] (x : Lˣ) (n : Int) :
    normClass K L ((normUnits K L x) ^ n) = 1 := by
  rw [map_zpow, mk_normUnits_eq_one, one_zpow]

theorem normClass_eq_iff_exists_norm_div (K L : Type u)
    [Field K] [Field L] [Algebra K L] (x y : Kˣ) :
    normClass K L x = normClass K L y ↔
      ∃ z : Lˣ, x / y = normUnits K L z := by
  rw [normClass_eq_iff_div_mem K L x y]
  change x / y ∈ (normUnits K L).range ↔ _
  rw [MonoidHom.mem_range]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, hz.symm⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, hz.symm⟩

theorem normClass_normUnits_mul (K L : Type u)
    [Field K] [Field L] [Algebra K L] (z : Lˣ) (x : Kˣ) :
    normClass K L (normUnits K L z * x) = normClass K L x := by
  rw [map_mul, mk_normUnits_eq_one]
  exact one_mul (normClass K L x)

theorem normClass_mul_normUnits (K L : Type u)
    [Field K] [Field L] [Algebra K L] (x : Kˣ) (z : Lˣ) :
    normClass K L (x * normUnits K L z) = normClass K L x := by
  rw [map_mul, mk_normUnits_eq_one]
  exact mul_one (normClass K L x)

theorem normClass_normUnits_zpow_mul (K L : Type u)
    [Field K] [Field L] [Algebra K L] (z : Lˣ) (n : Int) (x : Kˣ) :
    normClass K L ((normUnits K L z) ^ n * x) =
      normClass K L x := by
  rw [map_mul, normClass_normUnits_zpow_eq_one K L z n]
  exact one_mul (normClass K L x)

theorem normClass_mul_normUnits_zpow (K L : Type u)
    [Field K] [Field L] [Algebra K L] (x : Kˣ) (z : Lˣ) (n : Int) :
    normClass K L (x * (normUnits K L z) ^ n) =
      normClass K L x := by
  rw [map_mul, normClass_normUnits_zpow_eq_one K L z n]
  exact mul_one (normClass K L x)

theorem normClass_eq_of_eq_normUnits_mul (K L : Type u)
    [Field K] [Field L] [Algebra K L] {x y : Kˣ} (z : Lˣ)
    (h : x = normUnits K L z * y) :
    normClass K L x = normClass K L y := by
  rw [h, normClass_normUnits_mul]

theorem normClass_eq_iff_mul_inv_mem (K L : Type u)
    [Field K] [Field L] [Algebra K L] (x y : Kˣ) :
    normClass K L x = normClass K L y ↔
      x * y⁻¹ ∈ localNormSubgroup K L := by
  simpa [div_eq_mul_inv] using normClass_eq_iff_div_mem K L x y

theorem normClass_eq_iff_exists_norm_mul_left (K L : Type u)
    [Field K] [Field L] [Algebra K L] (x y : Kˣ) :
    normClass K L x = normClass K L y ↔
      ∃ z : Lˣ, x = normUnits K L z * y := by
  constructor
  · intro hxy
    rcases (normClass_eq_iff_exists_norm_div K L x y).1 hxy with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    rw [← hz]
    exact (div_mul_cancel x y).symm
  · rintro ⟨z, hz⟩
    exact normClass_eq_of_eq_normUnits_mul K L z hz

theorem normClass_eq_iff_exists_norm_mul_right (K L : Type u)
    [Field K] [Field L] [Algebra K L] (x y : Kˣ) :
    normClass K L x = normClass K L y ↔
      ∃ z : Lˣ, x = y * normUnits K L z := by
  constructor
  · intro hxy
    rcases (normClass_eq_iff_exists_norm_mul_left K L x y).1 hxy with ⟨z, hz⟩
    exact ⟨z, by simpa [mul_comm] using hz⟩
  · rintro ⟨z, hz⟩
    rw [hz]
    exact normClass_mul_normUnits K L y z

theorem normClass_eq_all_of_normUnits_surjective (K L : Type u)
    [Field K] [Field L] [Algebra K L]
    (h : Function.Surjective (normUnits K L)) (x y : Kˣ) :
    normClass K L x = normClass K L y := by
  apply (normClass_eq_iff_div_mem K L x y).2
  exact MonoidHom.mem_range.mpr (h (x / y))

theorem normClass_eq_of_localNormSubgroup_eq_top (K L : Type u)
    [Field K] [Field L] [Algebra K L] (h : localNormSubgroup K L = ⊤) (x y : Kˣ) :
    normClass K L x = normClass K L y :=
  (normClass_eq_iff_div_mem K L x y).2 (by
    rw [h]
    exact Subgroup.mem_top (x / y))

end
end LocalFieldTheory
end

