import Conjectures.Goldbach.AntoMatSltwoEisensteinPrimeDetUniversalConjecture.Field
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMMajor

-- Apache-2.0. Adapted to discriminant -3 from ji-jia,
-- AgfImagQnegTwentythreeMitsuiTernaryTheorem, b636d4789.
-- Based on gfhdhytghd, goldbach-proofs, AntCycloOddPrimePidMitsuiTernary,
-- revision 6e2fb3b128feca4ab03224dd2d7a03832891534b.
-- Based on sudaoer, goldbach-proofs, Maynard2020IncompleteNormFormsAsymptotic4k,
-- revision f4ef75465d2f098184841c6659f81293635ed421.

open NumberField CMGold
open scoped Classical
noncomputable section
namespace SLEis

private lemma unitMean_product {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    [Fintype Rˣ] [Fintype Sˣ] [Fintype Tˣ] (e : R ≃+* S × T)
    (f : R → ℂ) (g : S → ℂ) (h : T → ℂ) (he : ∀ x, f x = g (e x).1 * h (e x).2) :
    unitMean f = unitMean g * unitMean h := by
  let u : Rˣ ≃ Sˣ × Tˣ := ((Units.mapEquiv e.toMulEquiv).trans MulEquiv.prodUnits).toEquiv
  have hs : (∑ x : Rˣ, f x) = (∑ x : Sˣ, g x) * (∑ y : Tˣ, h y) := by
    calc
      _ = ∑ z : Sˣ × Tˣ, g z.1 * h z.2 :=
        Fintype.sum_equiv u _ _ (fun x => he (x : R))
      _ = _ := by rw [Fintype.sum_prod_type, Finset.sum_mul]; simp only [Finset.mul_sum]
  rw [unitMean_eq, unitMean_eq, unitMean_eq, hs, Fintype.card_congr u, Fintype.card_prod,
    Nat.cast_mul, div_mul_div_comm]

private def crtRing {a b : ℕ} (h : a.Coprime b) :
    QMod (↑(a*b) : 𝓞 K) ≃+* QMod (a : 𝓞 K) × QMod (b : 𝓞 K) :=
  (Ideal.quotEquivOfEq (show spanI (↑(a*b) : 𝓞 K) =
      spanI (a : 𝓞 K) * spanI (b : 𝓞 K) by
    rw [Nat.cast_mul, spanI, spanI, spanI, Ideal.span_singleton_mul_span_singleton])).trans
      (Ideal.quotientMulEquivQuotientProd _ _ ((Ideal.isCoprime_span_singleton_iff _ _).mpr
        (by simpa using h.isCoprime.map (Int.castRingHom (𝓞 K)))))

private lemma crtRing_apply {a b : ℕ} (h : a.Coprime b) (x : 𝓞 K) :
    crtRing h (qModMk (↑(a*b) : 𝓞 K) x) = (qModMk (a : 𝓞 K) x, qModMk (b : 𝓞 K) x) := by
  simp only [crtRing, RingEquiv.trans_apply, qModMk, Ideal.quotEquivOfEq_mk]
  rfl

lemma ram_mul_tors {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a.Coprime b)
    (r s : Fr K) (hr : r ∈ tors K a) (hs : s ∈ tors K b) : ram (r+s) = ram r * ram s := by
  have hd := (mem_tors_iff_dvd ha).mp hr
  have hd' := (mem_tors_iff_dvd hb).mp hs
  have hc := Nat.Coprime.of_dvd hd hd' h
  have he := (AddCommute.all r s).addOrderOf_add_eq_mul_addOrderOf_of_coprime hc
  have hp := Nat.pos_of_dvd_of_pos hd ha
  have hp' := Nat.pos_of_dvd_of_pos hd' hb
  let _ := fintypeQMod (show ((addOrderOf r : ℕ) : 𝓞 K) ≠ 0 by exact_mod_cast hp.ne')
  let _ := fintypeQMod (show ((addOrderOf s : ℕ) : 𝓞 K) ≠ 0 by exact_mod_cast hp'.ne')
  let _ := fintypeQMod (show (↑(addOrderOf r * addOrderOf s) : 𝓞 K) ≠ 0 by
    exact_mod_cast (mul_pos hp hp').ne')
  unfold ram
  rw [he]
  apply unitMean_product (crtRing hc)
  intro u
  obtain ⟨x,rfl⟩ := qModMk_surjective _ u
  rw [crtRing_apply, liftWave_mk (addOrderOf_nsmul_eq_zero r),
    liftWave_mk (addOrderOf_nsmul_eq_zero s), liftWave_mk (he ▸ addOrderOf_nsmul_eq_zero (r+s)),
    wave_add_left]

private lemma unitMean_translate {R : Type} [CommRing R] [Fintype Rˣ] (f : R → ℂ)
    {v : R} (hv : IsNilpotent v) :
    unitMean f = unitMean (fun x => f (x+v)) := by
  let t : Rˣ → Rˣ := fun x =>
    (hv.isUnit_add_left_of_commute x.isUnit (Commute.all _ _)).unit
  have ht : ∀ x, (t x : R) = (x : R) + v := fun _ => rfl
  have hi : Function.Injective t := by
    intro x y h
    apply Units.ext
    have he := congrArg Units.val h
    rw [ht, ht] at he
    exact add_right_cancel he
  let e := Equiv.ofBijective t ⟨hi, Finite.surjective_of_injective hi⟩
  rw [unitMean_eq, unitMean_eq]
  congr 1
  exact (Fintype.sum_equiv e (fun x : Rˣ => f ((x:R)+v)) (fun x : Rˣ => f (x:R))
    (fun _ => rfl)).symm

lemma ram_sqfree {r : Fr K} (hr : 0 < addOrderOf r) (hne : ram r ≠ 0) :
    Squarefree (addOrderOf r) := by
  intro p hd
  obtain ⟨k,hk⟩ := hd
  let m := p*k
  have he : addOrderOf r = p*m := by rw [hk, mul_assoc]
  have hm : 0 < m := Nat.pos_of_dvd_of_pos (show m ∣ addOrderOf r by
    rw [he]; exact dvd_mul_left _ _) hr
  let _ := fintypeQMod (show ((addOrderOf r : ℕ) : 𝓞 K) ≠ 0 by exact_mod_cast hr.ne')
  have hz : m • r = 0 := by
    ext x
    let v := qModMk (addOrderOf r : 𝓞 K) ((m : 𝓞 K)*x)
    have hv : IsNilpotent v := by
      refine ⟨2, ?_⟩
      unfold v
      rw [← map_pow, qModMk_eq_zero_iff, mul_pow]
      have hdm : addOrderOf r ∣ m^2 := ⟨k, by rw [he]; unfold m; ring⟩
      have hcast : (↑(addOrderOf r) : 𝓞 K) ∣ (m : 𝓞 K)^2 := by
        obtain ⟨z,hz⟩ := hdm
        refine ⟨(z : 𝓞 K), ?_⟩
        simpa only [Nat.cast_pow, Nat.cast_mul] using congrArg (Nat.cast (R := 𝓞 K)) hz
      exact dvd_mul_of_dvd_left hcast _
    have heq : ram r = ram r * wave r ((m : 𝓞 K)*x) := by
      unfold ram
      refine (unitMean_translate _ hv).trans ?_
      rw [unitMean_eq, unitMean_eq, div_mul_eq_mul_div, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun u _ => ?_
      obtain ⟨y,hy⟩ := qModMk_surjective (addOrderOf r : 𝓞 K) u
      rw [← hy]
      unfold v
      rw [← map_add, liftWave_mk (addOrderOf_nsmul_eq_zero r),
        liftWave_mk (addOrderOf_nsmul_eq_zero r), wave_add]
    have hwu : wave r ((m : 𝓞 K)*x) = 1 :=
      mul_left_cancel₀ hne (heq.symm.trans (mul_one _).symm)
    have hrx := (wave_eq_one_iff _ _).mp hwu
    rw [← nsmul_eq_mul, map_nsmul] at hrx
    exact hrx
  have hdiv := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz
  rw [he] at hdiv
  exact isUnit_of_dvd_one (Nat.dvd_of_mul_dvd_mul_right hm (by simpa using hdiv))

end SLEis
