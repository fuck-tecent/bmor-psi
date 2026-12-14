import Conjectures.Goldbach.AntoMatSltwoEisensteinPrimeDetUniversalConjecture.Units
import Conjectures.Goldbach.AntoMatSltwoEisensteinPrimeDetUniversalConjecture.RamCRT
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMOrthogonality

-- Apache-2.0. Adapted from ji-jia, AgfImagQnegTwentythreeMitsuiTernaryTheorem
-- (N23SingularLocal and N23Singular), b636d4789.
-- Based on gfhdhytghd, goldbach-proofs, AntCycloOddPrimePidMitsuiTernary,
-- revision 6e2fb3b128feca4ab03224dd2d7a03832891534b.
-- Based on sudaoer, goldbach-proofs, Maynard2020IncompleteNormFormsAsymptotic4k,
-- revision f4ef75465d2f098184841c6659f81293635ed421.

open NumberField CMGold Finset
open scoped Classical
noncomputable section
namespace SLEis
namespace Local

abbrev Res (p : ℕ) := QMod (p : 𝓞 K)

lemma wave_sep {p : ℕ} (hp : 0 < p) {x : 𝓞 K} (hx : ¬(p : 𝓞 K) ∣ x) :
    ∃ u ∈ tors K p, wave u x ≠ 1 := by
  let : NeZero p := ⟨hp.ne'⟩
  obtain ⟨i, hi⟩ : ∃ i, ¬ (p:ℤ) ∣ coord x i := by
    by_contra! h
    apply hx
    rw [← sum_coord_basis x]
    refine dvd_sum fun i _ => ?_
    obtain ⟨a,ha⟩ := h i
    rw [ha, zsmul_eq_mul, Int.cast_mul, Int.cast_natCast, mul_assoc]
    exact dvd_mul_right _ _
  let u : Fr K := ZMod.toAddCircle.comp ((Int.castAddHom (ZMod p)).comp
    ((RingOfIntegers.basis K).coord i).toAddMonoidHom)
  have hu (y : 𝓞 K) : u y = ZMod.toAddCircle (coord y i : ZMod p) := rfl
  refine ⟨u, (mem_tors hp).mpr ?_, ?_⟩
  · ext y
    rw [AddMonoidHom.nsmul_apply, hu, ← map_nsmul, nsmul_eq_mul]
    simp
  · rw [Ne, wave_eq_one_iff, hu, ZMod.toAddCircle_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hi

lemma ortho {p : ℕ} (hp : 0 < p) (u v : Res p) :
    (∑ r ∈ tors K p, liftWave r p u * star (liftWave r p v)) =
      if u = v then (p : ℂ)^2 else 0 := by
  simp only [liftWave, ← wave_sub]
  by_cases h : u = v
  · subst v; simp only [sub_self, wave_zero, sum_const, card_tors K hp, CMGold.deg_eq, rankTwo]; simp
  have hne : ¬(p : 𝓞 K) ∣ Quotient.out u - Quotient.out v := by
    intro hd
    apply h
    exact (Quotient.out_eq u).symm.trans ((qModMk_eq_iff.mpr hd).trans (Quotient.out_eq v))
  obtain ⟨w, hw, hn⟩ := wave_sep hp hne
  rw [ite_eq_right h]
  have he := sum_tors_add hw (fun t => wave t (Quotient.out u - Quotient.out v))
  simp only [wave_add_left, ← Finset.sum_mul] at he
  apply (mul_eq_zero.mp (show (∑ t ∈ tors K p, wave t (Quotient.out u - Quotient.out v)) *
      (wave w (Quotient.out u - Quotient.out v) - 1) = 0 by
      rw [mul_sub, he, mul_one, sub_self])).resolve_right
  exact sub_ne_zero.mpr hn

lemma primeOrder {p : ℕ} (hp : p.Prime) (r : Fr K) (hr : r ∈ tors K p)
    (hne : r ≠ 0) : addOrderOf r = p := by
  refine (hp.eq_one_or_self_of_dvd _ ((mem_tors_iff_dvd hp.pos).mp hr)).resolve_left ?_
  intro h
  have hs := addOrderOf_nsmul_eq_zero r
  rw [h, one_nsmul] at hs
  exact hne hs

lemma ram_at_p {p : ℕ} [Fintype (Res p)ˣ] (hp : p.Prime) (r : Fr K)
    (hr : r ∈ tors K p) : ram r =
    (∑ v : (Res p)ˣ, liftWave r p v) / (Fintype.card (Res p)ˣ : ℂ) := by
  by_cases h : r = 0
  · subst r; simp [liftWave, wave_zero_left, ram_zero, Fintype.card_ne_zero]
  exact ram_eq r (primeOrder hp r hr h)

lemma ram_plancherel {p : ℕ} [Fintype (Res p)ˣ] (hp : p.Prime) :
    (∑ r ∈ tors K p, ‖ram r‖^2) = (p:ℝ)^2 / (Fintype.card (Res p)ˣ:ℝ) := by
  let S : Fr K → ℂ := fun r => ∑ v : (Res p)ˣ, liftWave r p v
  have he : (∑ r ∈ tors K p, ‖S r‖^2) =
      (Fintype.card (Res p)ˣ:ℝ) * (p:ℝ)^2 := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_natCast, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, S,
      map_sum, Finset.sum_mul_sum]
    rw [sum_comm]
    trans ∑ _ : (Res p)ˣ, (p : ℂ)^2
    · refine sum_congr rfl fun u _ => ?_
      rw [sum_comm, sum_eq_single_of_mem u (mem_univ _)]
      · exact (ortho hp.pos u.val u.val).trans (ite_eq_left rfl)
      · intro v _ hv
        exact (ortho hp.pos u.val v.val).trans (ite_eq_right (fun h => hv (Units.ext h.symm)))
    rw [sum_const,card_univ,nsmul_eq_mul]
  have hU : (0 : ℝ) < Fintype.card (Res p)ˣ := by positivity
  calc
    _ = ∑ r ∈ tors K p, ‖S r‖^2 / (Fintype.card (Res p)ˣ:ℝ)^2 := by
      refine sum_congr rfl fun r hr => ?_
      rw [ram_at_p hp r hr, norm_div, Complex.norm_natCast, div_pow]
    _ = _ := by rw [← sum_div,he]; field_simp

lemma tors_coprime {M : Type*} [AddCommMonoid M] {a b : ℕ} (ha : 0<a) (hb : 0<b) (h : a.Coprime b)
    (F : Fr K → M) :
    (∑ r ∈ tors K (a*b), F r) = ∑ r ∈ tors K a, ∑ s ∈ tors K b, F (r+s) := by
  let S := tors K a ×ˢ tors K b
  let f : Fr K × Fr K → Fr K := fun x => x.1 + x.2
  have hsub : S.image f ⊆ tors K (a*b) := by
    intro r hr
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hr
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    apply add_mem_tors
    · exact (mem_tors_iff_dvd (mul_pos ha hb)).mpr
        (((mem_tors_iff_dvd ha).mp hx).trans (dvd_mul_right _ _))
    · exact (mem_tors_iff_dvd (mul_pos ha hb)).mpr
        (((mem_tors_iff_dvd hb).mp hy).trans (dvd_mul_left _ _))
  have hinj : Set.InjOn f S := by
    rintro ⟨x,y⟩ hxy ⟨x',y'⟩ hxy' he
    change x+y=x'+y' at he
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    obtain ⟨hx',hy'⟩ := mem_product.mp hxy'
    have heq : x-x' = y'-y := by rw [sub_eq_sub_iff_add_eq_add]; exact he.trans (add_comm _ _)
    have h1 := (mem_tors_iff_dvd ha).mp (sub_mem_tors hx hx')
    have h2 := (mem_tors_iff_dvd hb).mp (sub_mem_tors hy' hy)
    rw [← heq] at h2
    have ho : addOrderOf (x-x') ∣ 1 := by
      simpa [h.gcd_eq_one] using Nat.dvd_gcd h1 h2
    have he0 : x-x' = 0 := by
      simpa only [one_nsmul] using addOrderOf_dvd_iff_nsmul_eq_zero.mp ho
    exact Prod.ext (sub_eq_zero.mp he0) (sub_eq_zero.mp (heq.symm.trans he0)).symm
  have hi : S.image f = tors K (a*b) := by
    apply eq_of_subset_of_card_le hsub
    unfold S
    rw [card_image_of_injOn hinj,card_product,card_tors K ha,card_tors K hb,
      card_tors K (mul_pos ha hb),mul_pow]
  rw [← hi,sum_image hinj]
  exact sum_product _ _ _


end Local
end SLEis
end
