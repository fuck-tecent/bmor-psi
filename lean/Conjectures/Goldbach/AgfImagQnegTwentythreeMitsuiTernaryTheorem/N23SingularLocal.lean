import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.N23SingularUnits
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.Field23
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMMajor
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMOrthogonality

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on gfhdhytghd, goldbach-proofs, AntCycloOddPrimePidMitsuiTernary,
-- revision 6e2fb3b128feca4ab03224dd2d7a03832891534b.
-- Based on sudaoer, goldbach-proofs, Maynard2020IncompleteNormFormsAsymptotic4k,
-- revision f4ef75465d2f098184841c6659f81293635ed421.

open NumberField CMGold Finset
open scoped Classical
noncomputable section
namespace D23
namespace Singular

abbrev Res (p : ℕ) := QMod (p : 𝓞 K)

private lemma wave_sep {p : ℕ} (hp : 0 < p) {x : 𝓞 K} (hx : ¬(p : 𝓞 K) ∣ x) :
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

private lemma ortho {p : ℕ} (hp : 0 < p) (u v : Res p) :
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

private lemma sumLiftZero {p : ℕ} [Fintype (Res p)] (r : Fr K) (hr : p • r = 0)
    (hne : r ≠ 0) : (∑ v : Res p, liftWave r p v) = 0 := by
  obtain ⟨x,hx⟩ : ∃ x, wave r x ≠ 1 := by
    by_contra! h
    exact hne (AddMonoidHom.ext fun x => (wave_eq_one_iff r x).mp (h x))
  have e : (∑ v : Res p, liftWave r p v) * wave r x = ∑ v : Res p, liftWave r p v := by
    rw [sum_mul]
    refine Fintype.sum_equiv (Equiv.addRight (qModMk (p:𝓞 K) x)) _ _ fun v => ?_
    obtain ⟨y, rfl⟩ := qModMk_surjective _ v
    change liftWave r p (qModMk (p:𝓞 K) y) * wave r x =
      liftWave r p (qModMk (p:𝓞 K) y + qModMk (p:𝓞 K) x)
    rw [← map_add, liftWave_mk hr, liftWave_mk hr, wave_add]
  exact (mul_eq_zero.mp (show (∑ v : Res p, liftWave r p v) * (wave r x - 1) = 0 by
    rw [mul_sub, e, mul_one, sub_self])).resolve_right (sub_ne_zero.mpr hx)

private lemma primeOrder {p : ℕ} (hp : p.Prime) (r : Fr K) (hr : r ∈ tors K p)
    (hne : r ≠ 0) : addOrderOf r = p := by
  refine (hp.eq_one_or_self_of_dvd _ ((mem_tors_iff_dvd hp.pos).mp hr)).resolve_left ?_
  intro h
  have hs := addOrderOf_nsmul_eq_zero r
  rw [h, one_nsmul] at hs
  exact hne hs

private lemma lift_psi {p : ℕ} (r : Fr K) (hr : p • r = 0)
    (v : Res p) : (∑ i ∈ range p, liftWave (i • r) p v) =
        Complex.ofReal (if liftWave r p v = 1 then (p:ℝ) else 0) := by
  by_cases h : liftWave r p v = 1
  · rw [ite_eq_left h]; unfold liftWave at h ⊢; simp only [wave_nsmul_left,h,one_pow]; simp
  rw [ite_eq_right h, Complex.ofReal_zero]
  unfold liftWave at h ⊢
  simp only [wave_nsmul_left]
  apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr h)
  rw [geom_sum_mul, ← wave_nsmul_left, hr, wave_zero_left, sub_self]

private lemma sum_unit_shift {p : ℕ} [Fintype (Res p)ˣ] (hp : p.Prime) (i : ℕ)
    (hi : i < p - 1) (r : Fr K) (hr : p • r = 0) :
    (∑ v : (Res p)ˣ, liftWave ((i+1) • r) p v) =
      ∑ v : (Res p)ˣ, liftWave r p v := by
  have hg : (i+1).Coprime p :=
    (hp.coprime_iff_not_dvd.mpr (fun h => (Nat.not_le.mpr (by omega : i+1<p))
      (Nat.le_of_dvd (by omega) h))).symm
  have hu : IsUnit (qModMk (p:𝓞 K) ((i+1:ℕ):𝓞 K)) := isUnit_qModMk_iff.mpr hg.cast
  refine Fintype.sum_equiv (Equiv.mulLeft hu.unit) _ _ fun v => ?_
  change liftWave ((i+1) • r) p v.val = liftWave r p (hu.unit.val * v.val)
  obtain ⟨y,hy⟩ := qModMk_surjective (p:𝓞 K) v.val
  have hrs : p • ((i+1) • r) = 0 := by rw [smul_comm, hr, smul_zero]
  rw [hu.unit_spec, ← hy, ← map_mul, liftWave_mk hr, liftWave_mk hrs, ← nsmul_eq_mul,
      wave_nsmul, wave_nsmul_left]

private lemma ram_at_p {p : ℕ} [Fintype (Res p)ˣ] (hp : p.Prime) (r : Fr K)
    (hr : r ∈ tors K p) : ram r =
    (∑ v : (Res p)ˣ, liftWave r p v) / (Fintype.card (Res p)ˣ : ℂ) := by
  by_cases h : r = 0
  · subst r; simp [liftWave, wave_zero_left, ram_zero, Fintype.card_ne_zero]
  exact ram_eq r (primeOrder hp r hr h)

private lemma sum_over_units {p : ℕ} [Fintype (Res p)ˣ] (hp : p.Prime) (r : Fr K)
    (hr : r ∈ tors K p) :
    (∑ v : (Res p)ˣ, Complex.ofReal (if liftWave r p v = 1 then (p:ℝ) else 0)) =
    ((p:ℂ) - 1) * ∑ v : (Res p)ˣ, liftWave r p v + (Fintype.card (Res p)ˣ:ℂ) := by
  have hr0 := (mem_tors hp.pos).mp hr
  simp only [← lift_psi r hr0]
  rw [sum_comm]
  conv_lhs => arg 1; arg 1; rw [← Nat.sub_add_cancel hp.pos]
  rw [sum_range_succ']
  rw [sum_congr rfl (g := fun _ => ∑ v : (Res p)ˣ, liftWave r p v)
    (fun i hi => sum_unit_shift hp i (mem_range.mp hi) r hr0)]
  simp only [zero_nsmul,liftWave, wave_zero_left, sum_const, card_range, nsmul_eq_mul, card_univ,
    Nat.cast_sub hp.pos, Nat.cast_one, mul_one]

private lemma psi_total {p : ℕ} [Fintype (Res p)] (hp : p.Prime) (r : Fr K)
    (hr : r ∈ tors K p) (hne : r ≠ 0) :
    (∑ v : Res p, if liftWave r p v = 1 then (p:ℝ) else 0) = (p:ℝ)^2 := by
  have hr0 := (mem_tors hp.pos).mp hr
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp only [← lift_psi r hr0]
  rw [sum_comm, sum_eq_single_of_mem 0 (mem_range.mpr hp.pos)]
  · rw [zero_nsmul]
    simp only [liftWave, wave_zero_left, sum_const, card_univ, nsmul_eq_mul, mul_one,
        Complex.ofReal_pow, Complex.ofReal_natCast]
    rw [card_qMod (by exact_mod_cast hp.ne_zero), nrm_natCast, CMGold.deg_eq, rankTwo,
        Nat.cast_pow]
  · intro i hi hi0
    refine sumLiftZero _ ?_ ?_
    · rw [smul_comm, hr0, smul_zero]
    · intro h
      have hdiv := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h
      rw [primeOrder hp r hr hne] at hdiv
      exact (Nat.not_le.mpr (mem_range.mp hi)) (Nat.le_of_dvd (Nat.pos_of_ne_zero hi0) hdiv)

private lemma ram_sup_bound {p : ℕ} [Fintype (Res p)] [Fintype (Res p)ˣ]
    (hp : p.Prime) (r : Fr K) (hr : r ∈ tors K p) (hne : r ≠ 0)
    (hu : ((p:ℝ)-1)^2 ≤ Fintype.card (Res p)ˣ) :
    ‖ram r‖ ≤ 1 / ((p:ℝ)-1) := by
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hP : (1:ℝ) < p := by linarith
  have ht : (0:ℝ)<Fintype.card (Res p)ˣ := by positivity
  let F : Res p → ℝ := fun v => if liftWave r p v = 1 then (p:ℝ) else 0
  let _ : Nontrivial (Res p) := Fintype.one_lt_card_iff_nontrivial.mp (by
    change 1 < Fintype.card (QMod (p:𝓞 K))
    rw [card_qMod (by exact_mod_cast hp.ne_zero), nrm_natCast, CMGold.deg_eq, rankTwo]
    exact one_lt_pow₀ hp.one_lt (by decide))
  have fnn (v : Res p) : 0 ≤ F v := by unfold F; split <;> positivity
  have f0 : F 0 = p := by
    unfold F
    have h : liftWave r p 0 = 1 := by
      simpa only [map_zero, wave_zero] using liftWave_mk ((mem_tors hp.pos).mp hr) 0
    exact ite_eq_left h
  have hsum : ∑ v : (Res p)ˣ, F v ≤ (p:ℝ)^2 - p := by
    have hsi : (univ.image (Units.val : (Res p)ˣ → Res p)) ⊆ univ.erase 0 := by
      intro v hv
      obtain ⟨u,_,rfl⟩ := mem_image.mp hv
      exact mem_erase.mpr ⟨u.ne_zero,mem_univ _⟩
    have hle := sum_le_sum_of_subset_of_nonneg (f:=F) hsi (fun i _ _ => fnn i)
    rw [sum_image (Units.val_injective.injOn)] at hle
    have hx := sum_erase_add univ F (mem_univ 0)
    rw [f0, show (∑ v : Res p, F v) = _ from psi_total hp r hr hne] at hx
    exact hle.trans (eq_sub_of_add_eq hx).le
  let U : ℝ := Fintype.card (Res p)ˣ
  let S : ℂ := ∑ v : (Res p)ˣ, liftWave r p v
  have hreal : (↑(∑ v : (Res p)ˣ, F v - U) : ℂ) = ((p:ℂ)-1) * S := by
    rw [Complex.ofReal_sub, Complex.ofReal_sum]
    dsimp only [F,U,S]
    rw [sum_over_units hp r hr, Complex.ofReal_natCast, add_sub_cancel_right]
  have hbound : |(∑ v : (Res p)ˣ, F v) - U| ≤ U := by
    have hlow : 0 ≤ ∑ v : (Res p)ˣ, F v := sum_nonneg (fun _ _ => fnn _)
    apply abs_le.mpr
    unfold U
    constructor
    · linarith only [hlow]
    · nlinarith only [hu,h2,hsum, mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr hP.le)]
  have hnorm := congrArg norm hreal
  rw [Complex.norm_real, Real.norm_eq_abs,norm_mul, ← Complex.ofReal_natCast,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg
      (sub_nonneg.mpr hP.le)] at hnorm
  rw [ram_at_p hp r hr,norm_div,Complex.norm_natCast]
  apply (div_le_div_iff₀ ht (sub_pos.mpr hP)).mpr
  rw [one_mul,mul_comm]
  exact hnorm.ge.trans hbound

private lemma ram_plancherel {p : ℕ} [Fintype (Res p)ˣ] (hp : p.Prime) :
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

lemma mass_bound {p : ℕ} (hp : p.Prime) :
    (∑ r ∈ tors K p, ‖ram r‖^3) ≤
      if p=5 then (97:ℝ)/96 else 1+(2*(p:ℝ)-1)/((p:ℝ)-1)^3 := by
  have hp0 : (p:𝓞 K) ≠ 0 := by exact_mod_cast hp.ne_zero
  let _ : Fintype (Res p) := fintypeQMod hp0
  have hU : Fintype.card (Res p)ˣ = qTotient (p:𝓞 K) := card_qMod_units_eq_qTotient hp0
  have hUm : ((p:ℝ)-1)^2 ≤ Fintype.card (Res p)ˣ := by
    rw [hU,← Nat.cast_one (R:=ℝ), ← Nat.cast_sub hp.pos]
    exact_mod_cast units_prime_lower hp
  let U : ℝ := Fintype.card (Res p)ˣ
  have hu : 0 < U := by unfold U; positivity
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hp2 := sub_pos.mpr hp1
  have h0 := zero_mem_tors K hp.pos
  have tail : (∑ r ∈ (tors K p).erase 0, ‖ram r‖^2) = (p:ℝ)^2/U - 1 := by
    have hh := sum_erase_add _ (fun r : Fr K => ‖ram r‖^2) h0
    rw [ram_zero,norm_one,one_pow,ram_plancherel hp] at hh
    exact eq_sub_of_add_eq hh
  calc
    _ ≤ (1 / ((p:ℝ)-1)) * ((p:ℝ)^2/U - 1) + 1 := by
      rw [← sum_erase_add _ (fun r : Fr K => ‖ram r‖^3) h0,ram_zero,norm_one,one_pow,
        ← tail, mul_sum]
      refine add_le_add_left (sum_le_sum fun r hr => ?_) 1
      obtain ⟨hr0,hrp⟩ := mem_erase.mp hr
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right (ram_sup_bound hp r hrp hr0 hUm) (sq_nonneg _)
    _ ≤ _ := by
      rw [show U = qTotient (p:𝓞 K) by unfold U; rw [hU]]
      split
      · rename_i h; subst p; norm_num [units_five]
      · rw [hU] at hUm
        have h := div_le_div_of_nonneg_left (sq_nonneg (p:ℝ)) (pow_pos hp2 2) hUm
        refine (add_le_add_left (mul_le_mul_of_nonneg_left (sub_le_sub h (le_refl 1))
          (one_div_nonneg.mpr hp2.le)) 1).trans_eq ?_
        field_simp
        ring
end Singular
end D23
