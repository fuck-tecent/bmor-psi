import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.DirectFrob
import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Polynomial.Basic

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.DirectGrowth.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/- Adapted from the community formalization Deligne1977HyperKloostermanKl3PrimeBound,
   based on Google DeepMind formal-papers under Apache-2.0.
   https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/NumberTheory/LanglandsTrace/DeligneBound/DeligneProof.lean
   https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/LICENSE
-/

/-! A polynomial bound for integral moments represented by one overconvergent
system with a single possible horizontal Frobenius eigenvalue. This form allows a
direct sum of schemes indexed by Galois conjugates of a character. -/

noncomputable section

namespace Dwork.Birch
open scoped BigOperators Matrix

namespace Direct

section RationalFactorization

private lemma exists_coprime_poly_mul_eq {F : PowerSeries ℚ} {P₀ Q₀ : Polynomial ℚ}
    (hQ₀ : Q₀.coeff 0 = 1) (hEq : (Q₀ : PowerSeries ℚ) * F = (P₀ : PowerSeries ℚ)) :
    ∃ P Q : Polynomial ℚ, Q.coeff 0 = 1 ∧ IsCoprime P Q ∧
      (Q : PowerSeries ℚ) * F = (P : PowerSeries ℚ) := by
  let g : Polynomial ℚ := EuclideanDomain.gcd P₀ Q₀
  obtain ⟨P₁, hP₁⟩ := EuclideanDomain.gcd_dvd_left P₀ Q₀
  obtain ⟨Q₁, hQ₁⟩ := EuclideanDomain.gcd_dvd_right P₀ Q₀
  have hprod0 : g.coeff 0 * Q₁.coeff 0 = 1 := by
    rw [← Polynomial.mul_coeff_zero, ← hQ₁, hQ₀]
  have hg0 : g.coeff 0 ≠ 0 := left_ne_zero_of_mul_eq_one hprod0
  have hQ₁0 : Q₁.coeff 0 ≠ 0 := right_ne_zero_of_mul_eq_one hprod0
  have hg_ne : g ≠ 0 := fun h0 => hg0 (by rw [h0, Polynomial.coeff_zero])
  have hg_ps_ne : (g : PowerSeries ℚ) ≠ 0 := fun h0 => hg_ne (Polynomial.coe_eq_zero_iff.mp h0)
  have hEq₁ : (Q₁ : PowerSeries ℚ) * F = (P₁ : PowerSeries ℚ) := by
    apply mul_left_cancel₀ hg_ps_ne
    rw [← mul_assoc, ← Polynomial.coe_mul, ← hQ₁, ← Polynomial.coe_mul, ← hP₁]
    exact hEq
  have hcop₁ : IsCoprime P₁ Q₁ := by
    refine ⟨EuclideanDomain.gcdA P₀ Q₀, EuclideanDomain.gcdB P₀ Q₀, ?_⟩
    apply mul_left_cancel₀ hg_ne
    calc g * (EuclideanDomain.gcdA P₀ Q₀ * P₁ + EuclideanDomain.gcdB P₀ Q₀ * Q₁)
        = (g * P₁) * EuclideanDomain.gcdA P₀ Q₀ + (g * Q₁) * EuclideanDomain.gcdB P₀ Q₀ := by
          ring
      _ = P₀ * EuclideanDomain.gcdA P₀ Q₀ + Q₀ * EuclideanDomain.gcdB P₀ Q₀ := by
          rw [← hP₁, ← hQ₁]
      _ = g := (EuclideanDomain.gcd_eq_gcd_ab P₀ Q₀).symm
      _ = g * 1 := (mul_one g).symm
  let c : ℚ := (Q₁.coeff 0)⁻¹
  have hc : c ≠ 0 := inv_ne_zero hQ₁0
  refine ⟨Polynomial.C c * P₁, Polynomial.C c * Q₁, ?_, ?_, ?_⟩
  · rw [Polynomial.coeff_C_mul, inv_mul_cancel₀ hQ₁0]
  · obtain ⟨A, B, hAB⟩ := hcop₁
    refine ⟨Polynomial.C c⁻¹ * A, Polynomial.C c⁻¹ * B, ?_⟩
    calc Polynomial.C c⁻¹ * A * (Polynomial.C c * P₁) +
          Polynomial.C c⁻¹ * B * (Polynomial.C c * Q₁)
        = Polynomial.C (c⁻¹ * c) * (A * P₁ + B * Q₁) := by rw [map_mul]; ring
      _ = 1 := by rw [inv_mul_cancel₀ hc, map_one, hAB, mul_one]
  · rw [Polynomial.coe_mul, mul_assoc, hEq₁, ← Polynomial.coe_mul]

private lemma eq_pow_one_sub_of_all_roots_eq {p : ℕ} [Fact p.Prime] {Q : Polynomial ℚ}
    (hQ0 : Q.coeff 0 = 1) {Λ : ℚ} (hΛ : Λ ≠ 0)
    (hroots : ∀ z : ℂ_[p], (Q.map (Rat.castHom ℂ_[p])).eval z = 0 → z = (Λ : ℂ_[p])⁻¹) :
    Q = (1 - Polynomial.C Λ * Polynomial.X) ^ Q.natDegree := by
  let φ : ℚ →+* ℂ_[p] := Rat.castHom ℂ_[p]
  let Qp : Polynomial ℂ_[p] := Q.map φ
  have hQp0 : Qp.coeff 0 = 1 := by
    simp only [Qp, Polynomial.coeff_map, hQ0, map_one]
  have hQp_ne : Qp ≠ 0 := fun h0 => by
    have := hQp0; rw [h0, Polynomial.coeff_zero] at this; exact zero_ne_one this
  have hdeg : Qp.natDegree = Q.natDegree := Polynomial.natDegree_map_eq_of_injective φ.injective Q
  have hsplit : Qp.Splits := IsAlgClosed.splits Qp
  have hprod := hsplit.eq_prod_roots
  have hcard : Qp.roots.card = Q.natDegree := by
    rw [← hsplit.natDegree_eq_card_roots, hdeg]
  have hmem : ∀ a ∈ Qp.roots, a = (Λ : ℂ_[p])⁻¹ := fun a ha =>
    hroots a ((Polynomial.mem_roots hQp_ne).mp ha)
  have hroots_eq : (Qp.roots.map fun a => Polynomial.X - Polynomial.C a).prod =
      (Polynomial.X - Polynomial.C (Λ : ℂ_[p])⁻¹) ^ Q.natDegree := by
    have hmap : Qp.roots.map (fun a => Polynomial.X - Polynomial.C a) =
        Multiset.replicate Q.natDegree (Polynomial.X - Polynomial.C (Λ : ℂ_[p])⁻¹) := by
      refine Multiset.eq_replicate.mpr ⟨by simp [hcard], fun b hb => ?_⟩
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb
      rw [hmem a ha]
    rw [hmap, Multiset.prod_replicate]
  rw [hroots_eq] at hprod
  have hΛp : (Λ : ℂ_[p]) ≠ 0 := by exact_mod_cast hΛ
  have heval0 : Qp.eval 0 = 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, hQp0]
  have hlead_mul : Qp.leadingCoeff * (-(Λ : ℂ_[p])⁻¹) ^ Q.natDegree = 1 := by
    have h0 := congr_arg (Polynomial.eval 0) hprod
    rw [heval0, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, zero_sub] at h0
    exact h0.symm
  have hlead : Qp.leadingCoeff = (-(Λ : ℂ_[p])) ^ Q.natDegree := by
    have hinv : (-(Λ : ℂ_[p])⁻¹) ^ Q.natDegree * (-(Λ : ℂ_[p])) ^ Q.natDegree = 1 := by
      rw [← mul_pow, neg_mul_neg, inv_mul_cancel₀ hΛp, one_pow]
    calc Qp.leadingCoeff
        = Qp.leadingCoeff * (( -(Λ : ℂ_[p])⁻¹) ^ Q.natDegree * (-(Λ : ℂ_[p])) ^ Q.natDegree) := by
          rw [hinv, mul_one]
      _ = (Qp.leadingCoeff * (-(Λ : ℂ_[p])⁻¹) ^ Q.natDegree) * (-(Λ : ℂ_[p])) ^ Q.natDegree := by
          ring
      _ = (-(Λ : ℂ_[p])) ^ Q.natDegree := by rw [hlead_mul, one_mul]
  have hQp_eq : Qp = ((1 - Polynomial.C Λ * Polynomial.X) ^ Q.natDegree).map φ := by
    rw [hprod, hlead, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, map_pow, ← mul_pow]
    congr 1
    have h1 : Polynomial.C (-(Λ : ℂ_[p])) * (Polynomial.X - Polynomial.C (Λ : ℂ_[p])⁻¹) =
        1 - Polynomial.C (φ Λ) * Polynomial.X := by
      rw [mul_sub, ← map_mul, neg_mul, mul_inv_cancel₀ hΛp, map_neg, map_neg, map_one,
        sub_neg_eq_add]
      change -(Polynomial.C (Λ : ℂ_[p])) * Polynomial.X + 1 =
        1 - Polynomial.C (Λ : ℂ_[p]) * Polynomial.X
      ring
    exact h1
  exact Polynomial.map_injective φ φ.injective hQp_eq

end RationalFactorization

theorem growth {p N : ℕ} [Fact p.Prime] (w : ℕ)
    {r_q : PosReal} (hr_q : 1 < r_q.1)
    (M_tot : Matrix (Fin N) (Fin N) (TateDisk p r_q))
    (G_tot : Matrix (Fin N) (Fin N) (TateDisk p (r_q.pow p)))
    (hode_tot : Compatible hr_q p (Fact.out : p.Prime).two_le M_tot G_tot)
    (hpure : PureAt hr_q p (Fact.out : p.Prime).two_le ((p:ℂ_[p]) ^ w) M_tot G_tot)
    (A D : ℕ → ℤ) (F_q : PowerSeries ℚ)
    (htrace : ∀ r : ℕ, ∀ hr : 1 ≤ r, ∀ ζ : ℂ_[p],
      ∀ hζ : IsPrimitiveRoot ζ (p ^ r - 1),
        (A r : ℂ_[p]) = ∑ t : Fin (p ^ r - 1),
          Matrix.trace (frobMatIter hr_q p M_tot r (ζ ^ t.1)
            (norm_pow_le_one_of_isPrimitiveRoot
              (one_le_pow_sub_one (Fact.out : p.Prime).two_le hr) hζ t.1)))
    (h0 : PowerSeries.constantCoeff F_q = 1)
    (hder : PowerSeries.X * PowerSeries.derivative F_q =
      PowerSeries.mk (fun r => if r = 0 then 0 else (A r : ℚ)) * F_q)
    (heq : ∀ n, PowerSeries.coeff n F_q = (D n : ℚ))
    (habs : ∃ C : ℝ, 1 ≤ C ∧ ∀ n, |(D n : ℝ)| ≤ C ^ n)
    (hle : ∀ r : ℕ, 1 ≤ r → (A r : ℝ) / r ≤ (D r : ℝ))
    (hpos : ∀ r : ℕ, 0 ≤ A r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ, ∀ r : ℕ, 1 ≤ r →
      (A r : ℝ) ≤ C * ((r + 1 : ℝ) ^ (e + 1)) * ((p : ℝ) ^ (w + 1)) ^ r := by
  have hq := (Fact.out : p.Prime).two_le
  have hq_pos := (Fact.out : p.Prime).pos
  let φ : ℚ →+* ℂ_[p] := Rat.castHom ℂ_[p]
  let F_p : PowerSeries ℂ_[p] := PowerSeries.map φ F_q
  let Ψ := diskFrobCLM (p := p) p hq hr_q M_tot

  have hF0 : PowerSeries.constantCoeff F_p = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, map_one]
  have hFode : PowerSeries.X * PowerSeries.derivative F_p =
      PowerSeries.mk (fun r => if r = 0 then 0 else
        (A r : ℂ_[p])) * F_p := by
    have hq_ode := congr_arg (PowerSeries.map φ) hder
    have hderiv_map : PowerSeries.map φ (PowerSeries.derivative F_q) =
        PowerSeries.derivative F_p := by
      ext n
      simp [F_p, PowerSeries.coeff_map, PowerSeries.coeff_derivative]
    rw [map_mul, map_mul, PowerSeries.map_X, hderiv_map] at hq_ode
    convert hq_ode using 2
    ext r
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_map]
    split_ifs <;> simp [φ]
  have hdet : F_p * fredholmDet ((p : ℂ_[p]) • Ψ) = fredholmDet Ψ := by
    refine momentSeries_mul_fredholmDet_eq hq hr_q M_tot hF0 hFode fun r hr => ?_
    obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_padicComplex (p := p) (one_le_pow_sub_one hq hr)
    refine ⟨ζ, hζ, ?_⟩
    exact htrace r hr ζ hζ
  obtain ⟨C₀, hC₀, harch⟩ := habs
  have hΨ_nuc : IsNuclear Ψ := isNuclear_diskFrobCLM p hq hr_q M_tot
  have hprod_bd : PowerSeries.mk (fun n => (D n : ℂ_[p])) *
        PowerSeries.mk (fredholmCoeff ((p : ℂ_[p]) • Ψ)) =
      PowerSeries.mk (fredholmCoeff Ψ) := by
    have hFp_mk : PowerSeries.mk (fun n => (D n : ℂ_[p])) = F_p := by
      ext n
      simp only [PowerSeries.coeff_mk, F_p, PowerSeries.coeff_map,
        heq, φ, map_intCast]
    have hdet1 : PowerSeries.mk (fredholmCoeff ((p : ℂ_[p]) • Ψ)) =
        fredholmDet ((p : ℂ_[p]) • Ψ) := by
      ext n; simp [coeff_fredholmDet]
    have hdet2 : PowerSeries.mk (fredholmCoeff Ψ) = fredholmDet Ψ := by
      ext n; simp [coeff_fredholmDet]
    rw [hFp_mk, hdet1, hdet2, hdet]
  have hh0 : fredholmCoeff ((p : ℂ_[p]) • Ψ) 0 = 1 :=
    fredholmCoeff_zero _
  obtain ⟨P₀, Q₀, hQ₀, hQF₀⟩ := borel_dwork_rational D C₀ hC₀ harch
    (fredholmCoeff Ψ) (fredholmCoeff ((p : ℂ_[p]) • Ψ))
    hΨ_nuc.isPadicEntire_fredholmCoeff (hΨ_nuc.smul _).isPadicEntire_fredholmCoeff hh0 hprod_bd
  have hFq_mk : PowerSeries.mk (fun n => (D n : ℚ)) = F_q := by
    ext n; simp [heq]
  rw [hFq_mk] at hQF₀
  obtain ⟨P, Q, hQ0, hcop, hQF⟩ := exists_coprime_poly_mul_eq hQ₀ hQF₀
  let Λ : ℚ := ((p ^ (w + 1) : ℕ) : ℚ)
  have hΛ_pos : (0 : ℚ) < Λ := Nat.cast_pos.mpr (Nat.pow_pos hq_pos)
  have hQF_p : (Q.map φ).toPowerSeries * F_p = (P.map φ).toPowerSeries := by
    have hmap := congr_arg (PowerSeries.map φ) hQF
    rw [map_mul] at hmap
    have hpoly : ∀ R : Polynomial ℚ, PowerSeries.map φ (R : PowerSeries ℚ) =
        (R.map φ).toPowerSeries := fun R => by
      ext n
      simp [PowerSeries.coeff_map, Polynomial.coeff_coe]
    rw [hpoly Q, hpoly P] at hmap
    exact hmap
  have hroots : ∀ z₀ : ℂ_[p], (Q.map φ).eval z₀ = 0 → z₀ = (Λ : ℂ_[p])⁻¹ := by
    intro z₀ hQz₀
    have hz₀ : z₀ ≠ 0 := by
      intro h0; subst h0
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, hQ0, map_one] at hQz₀
      exact one_ne_zero hQz₀
    have hPz₀ : (P.map φ).eval z₀ ≠ 0 := by
      intro hP0
      obtain ⟨A, B, hAB⟩ := hcop
      have h1 := congr_arg (fun R => (R.map φ).eval z₀) hAB
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_one, hP0, hQz₀, mul_zero, add_zero] at h1
      exact zero_ne_one h1
    obtain ⟨v, hv_ne, hv_ode, _, hv_eig⟩ :=
      exists_tateDisk_horizontal_frob_eigenvector p hq hr_q M_tot G_tot hode_tot hdet hQF_p
        hz₀ hQz₀ hPz₀
    have heig := hpure v hv_ne hv_ode _ hv_eig
    have hq_ne : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
    have hqz : (p : ℂ_[p]) * z₀ = ((p : ℂ_[p]) ^ (w))⁻¹ := by
      rw [← inv_inv ((p : ℂ_[p]) * z₀), heig]
    have hΛ_cast : (Λ : ℂ_[p]) = (p : ℂ_[p]) ^ (w + 1) := by
      simp [Λ]
    rw [hΛ_cast, pow_succ', mul_inv]
    apply mul_left_cancel₀ hq_ne
    rw [hqz, ← mul_assoc, mul_inv_cancel₀ hq_ne, one_mul]
  have hQ_eq : Q = (1 - Polynomial.C Λ * Polynomial.X) ^ Q.natDegree :=
    eq_pow_one_sub_of_all_roots_eq hQ0 hΛ_pos.ne' hroots
  rw [hQ_eq] at hQF

  obtain ⟨C, hC, hbound⟩ :=
    coeff_bound_of_pow_one_sub_mul_eq_poly F_q P Λ hΛ_pos Q.natDegree hQF
  refine ⟨C, hC, Q.natDegree, fun r hr => ?_⟩
  have hr_qos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hdiv := hle r hr
  have hcoeff := hbound r
  rw [heq] at hcoeff
  have hΛ_real : (Λ : ℝ) = ((p : ℝ) ^ (w + 1)) := by
    simp [Λ]
  rw [hΛ_real] at hcoeff
  have hle_abs : (D r : ℝ) ≤
      C * ((r + 1 : ℝ) ^ Q.natDegree) * ((p : ℝ) ^ (w + 1)) ^ r :=
    (le_abs_self _).trans (by simpa only [Rat.cast_intCast] using hcoeff)
  have hmom_nonneg : (0 : ℝ) ≤ (A r : ℝ) := by
    exact_mod_cast hpos r
  calc (A r : ℝ)
      ≤ (r : ℝ) * (D r : ℝ) := by
          rw [mul_comm]; exact (div_le_iff₀ hr_qos).mp hdiv
    _ ≤ (r + 1 : ℝ) * (C * ((r + 1 : ℝ) ^ Q.natDegree) * ((p : ℝ) ^ (w + 1)) ^ r) :=
        mul_le_mul (by linarith) hle_abs
          (le_trans (div_nonneg hmom_nonneg hr_qos.le) hdiv)
          (by positivity)
    _ = C * ((r + 1 : ℝ) ^ (Q.natDegree + 1)) * ((p : ℝ) ^ (w + 1)) ^ r := by
        rw [pow_succ]; ring

end Direct
end Dwork.Birch
