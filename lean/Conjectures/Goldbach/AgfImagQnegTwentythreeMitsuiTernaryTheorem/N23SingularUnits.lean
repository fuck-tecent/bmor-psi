import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.Field23
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMMajor

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on gfhdhytghd, goldbach-proofs, AntCycloOddPrimePidMitsuiTernary,
-- revision 6e2fb3b128feca4ab03224dd2d7a03832891534b.
-- Based on sudaoer, goldbach-proofs, Maynard2020IncompleteNormFormsAsymptotic4k,
-- revision f4ef75465d2f098184841c6659f81293635ed421.

open NumberField CMGold Finset
noncomputable section
namespace D23

private abbrev A (p : ℕ) := QuadraticAlgebra (ZMod p)
    (Int.castRingHom (ZMod p) (-6)) (Int.castRingHom (ZMod p) 1)

private def reduce (p : ℕ) : 𝓞 K →+* A p :=
  (QuadraticAlgebra.mapRingHom (Int.castRingHom (ZMod p)) (-6) 1).comp
    intEquiv.symm.toRingHom

private def descend (p : ℕ) : QMod (p : 𝓞 K) →+* A p :=
  Ideal.Quotient.lift (spanI (p : 𝓞 K)) (reduce p) (by
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [map_mul, map_natCast]
    have h : (p : A p) = 0 := by
      rw [← map_natCast (algebraMap (ZMod p) (A p)), ZMod.natCast_self, map_zero]
    rw [h, zero_mul])

private def redEquiv (p : ℕ) [NeZero p] : QMod (p : 𝓞 K) ≃+* A p := by
  have hp : (p : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  letI := fintypeQMod hp
  letI : Fintype (A p) := Fintype.ofEquiv _ (QuadraticAlgebra.equivProd _ _).symm
  refine RingEquiv.ofBijective (descend p) ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_,?_⟩)
  · intro z
    obtain ⟨x, hx⟩ := QuadraticAlgebra.mapRingHom_surjective (Int.castRingHom (ZMod p))
      (-6) 1 ZMod.intCast_surjective z
    refine ⟨qModMk (p:𝓞 K) (intEquiv x), ?_⟩
    change reduce p (intEquiv x) = z
    rw [reduce, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.symm_apply_apply, hx]
  · rw [card_qMod hp, nrm_natCast, deg_eq, rankTwo,
      Fintype.card_congr (QuadraticAlgebra.equivProd _ _), Fintype.card_prod, ZMod.card, sq]

private def good (p : ℕ) (z : ZMod p × ZMod p) : Prop :=
  z.1 * z.1 + z.1 * z.2 + 6 * z.2 * z.2 ≠ 0

private instance (p : ℕ) (z : ZMod p × ZMod p) : Decidable (good p z) :=
  inferInstanceAs (Decidable (_ ≠ (0 : ZMod p)))

private lemma count_units (p : ℕ) [Fact p.Prime] :
    qTotient (p : 𝓞 K) = (univ.filter (good p)).card := by
  have hp : (p : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  let _ := fintypeQMod hp
  let _ : Fintype (QMod (p:𝓞 K))ˣ := Fintype.ofFinite _
  let e := (redEquiv p).toEquiv.trans (QuadraticAlgebra.equivProd _ _)
  have he (x : QMod (p : 𝓞 K)) : good p (e x) ↔ IsUnit x := by
    rw [← isUnit_map_iff (redEquiv p) x, QuadraticAlgebra.isUnit_iff_norm_isUnit, isUnit_iff_ne_zero]
    simp [e, good, QuadraticAlgebra.norm_def, QuadraticAlgebra.equivProd]
  rw [← card_qMod_units_eq_qTotient hp, ← card_univ]
  refine card_bij (fun u _ => e u.val) (fun u _ => mem_filter.mpr ⟨mem_univ _, (he _).mpr u.isUnit⟩)
    (fun _ _ _ _ h => Units.ext (e.injective h)) ?_
  intro z hz
  obtain ⟨x, rfl⟩ := e.surjective z
  obtain ⟨u, hu⟩ := (he _).mp (mem_filter.mp hz).2
  exact ⟨u, mem_univ _, congrArg e hu⟩

lemma units_five : qTotient (5:𝓞 K) = 24 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  convert (count_units 5).trans (show (univ.filter (good 5)).card = 24 by decide) using 1

private lemma units_two : qTotient ((2 : ℕ):𝓞 K) = 1 :=
  (count_units 2).trans (show (univ.filter (good 2)).card = 1 by decide)

lemma two_phase (z : R) (ho : Odd z.re) (he : Even z.im)
    (r : Fr K) (hr : r ∈ tors K 2) : ram r ^ 3 * wave r (-intEquiv z) = 1 := by
  by_cases hr0 : r = 0
  · rw [hr0, ram_zero, wave_zero_left, one_pow, one_mul]
  have hd := (mem_tors_iff_dvd (by decide : 0 < 2)).mp hr
  have hord : addOrderOf r = 2 :=
    ((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left (fun h => hr0 (by simpa [h] using addOrderOf_nsmul_eq_zero r))
  have hr2 := (mem_tors (by decide : 0 < 2)).mp hr
  have hw : wave r 1 ^ 2 = 1 := by rw [← wave_nsmul_left, hr2, wave_zero_left]
  have hram : ram r = wave r 1 := by
    have h2 : ((2:ℕ):𝓞 K) ≠ 0 := by norm_num
    let _ := fintypeQMod h2
    let _ : Fintype (QMod ((2:ℕ):𝓞 K))ˣ := Fintype.ofFinite _
    have hc := (card_qMod_units_eq_qTotient h2).trans units_two
    have hsub := Fintype.card_le_one_iff_subsingleton.mp hc.le
    rw [ram_eq r hord, hc]
    have hq : (univ : Finset (QMod ((2:ℕ):𝓞 K))ˣ) = {1} := by
      ext u
      simp [Subsingleton.elim u 1]
    rw [hq, sum_singleton, Units.val_one, Nat.cast_one, div_one,
      ← map_one (qModMk ((2:ℕ):𝓞 K)), liftWave_mk hr2]
  obtain ⟨u, hu⟩ := ho
  obtain ⟨v, hv⟩ := he
  have hdecomp : z = (2:ℕ) • (⟨u,v⟩:R) + 1 := by
    rw [two_smul]
    ext <;> simp [hu,hv,two_mul] <;> rfl
  rw [hram, pow_succ, hw, one_mul, ← wave_add, hdecomp, map_add, map_nsmul, map_one,
    show (1:𝓞 K) + -((2:ℕ) • intEquiv (⟨u,v⟩:R) + 1) = (2:ℕ) • (-intEquiv (⟨u,v⟩:R)) by abel,
    wave_nsmul, ← wave_nsmul_left, hr2, wave_zero_left]

private lemma row_count {p : ℕ} [Fact p.Prime] (b : ZMod p) :
    (((univ.filter (fun z => ¬ good p z)).filter (fun z => z.2 = b)).card +
      (if b = 0 then 1 else 0)) ≤ 2 := by
  let T := (univ.filter (fun z => ¬ good p z)).filter (fun z => z.2 = b)
  have he (z : ZMod p × ZMod p) (hz : z ∈ T) :
      z.1 * z.1 + z.1 * b + 6 * b * b = 0 := by
    obtain ⟨hz',rfl⟩ := mem_filter.mp hz
    exact not_not.mp (mem_filter.mp hz').2
  by_cases h : b = 0
  · rw [ite_eq_left h]
    suffices T.card ≤ 1 from Nat.add_le_add_right this 1
    have hs : T ⊆ {(0,b)} := by
      intro z hz
      have h0 : z.1 = 0 := by simpa [h] using he z hz
      exact mem_singleton.mpr (Prod.ext h0 (mem_filter.mp hz).2)
    exact (card_le_card hs).trans (card_singleton _).le
  rw [ite_eq_right h, add_zero]
  change T.card ≤ 2
  obtain hT | ⟨a,ha⟩ := T.eq_empty_or_nonempty
  · simp [hT]
  have hs : T ⊆ {(a.1,b),(-a.1-b,b)} := by
    intro z hz
    have hz' := (mem_filter.mp hz).2
    have hm : (z.1 - a.1) * (z.1 + a.1 + b) = 0 := by
      linear_combination he z hz - he a ha
    rcases mul_eq_zero.mp hm with h0|h0
    · exact mem_insert.mpr (Or.inl (Prod.ext (sub_eq_zero.mp h0) hz'))
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (Prod.ext (by linear_combination h0) hz')))
  exact (card_le_card hs).trans (card_le_two)

lemma units_prime_lower {p : ℕ} (hp : p.Prime) :
    (p - 1)^2 ≤ qTotient (p : 𝓞 K) := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [count_units p]
  let T := univ.filter (fun z => ¬ good p z)
  have htotal : T.card + 1 ≤ p * 2 := by
    have hi : (∑ b : ZMod p, if b = 0 then (1:ℕ) else 0) = 1 := by simp
    have hmap : Set.MapsTo (fun z : ZMod p × ZMod p => z.2)
        (T : Set (ZMod p × ZMod p)) (↑(univ : Finset (ZMod p))) := by
      intro z _
      exact mem_univ _
    rw [card_eq_sum_card_fiberwise hmap,
      ← hi, ← sum_add_distrib]
    refine (sum_le_sum (fun b _ => row_count b)).trans ?_
    simp [ZMod.card]
  have he : (univ.filter (good p)).card + T.card = p * p := by
    rw [show (univ.filter (good p)).card + T.card =
        (univ : Finset (ZMod p × ZMod p)).card from card_filter_add_card_filter_not (good p)]
    simp [ZMod.card]
  have hp' := hp.one_lt
  have hf : (p - 1)^2 + p * 2 = p * p + 1 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    rw [hk, Nat.succ_sub_one, Nat.succ_eq_add_one]
    ring
  omega

end D23
end
