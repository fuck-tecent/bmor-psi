import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.Split
import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.Analytic

/- Adapted from @zhengjieji, Part010 (108bb05fa).
   Goldbach community proofs, Apache License 2.0.
   https://www.apache.org/licenses/LICENSE-2.0
   Conductor 20 uses the general prime ideal theorem for the upper bound. -/

open Seven (RayWindow rayPrimes ray_select rayPrimes_coprime Exceptional)
-- ConeRays
section
/- Ray estimates specialized to the twentieth cyclotomic field. -/
open NumberField CMGold Filter
open scoped Classical
noncomputable section
namespace Twenty

local instance : IsPrincipalIdealRing O := twenty_pid
local instance : IsCyclotomicExtension {20} ℚ K := CyclotomicField.isCyclotomicExtension 20 ℚ

variable {d e a : O} {Y X : ℕ} {ε : ℝ}

lemma coneEventMean_nonneg (d : O) (E : Subgroup Oˣ) [Fintype (Oˣ ⧸ E)]
    (C : Set (QMod d)) (x : O) : 0 ≤ coneEventMean d E C x := by
  rw [coneEventMean, Fintype.expect_eq_sum_div_card]
  exact div_nonneg (Finset.sum_nonneg (fun _ _ => by split <;> norm_num)) (by positivity)

/-- The same lower bound holds for every choice of the generator of
    each prime ideal, including each of the fundamental cone labels. -/
def ConeRayLower (d a : O) (ε : ℝ) (Y X : ℕ) : Prop :=
  ∀ [Fintype (QMod d)ˣ] (E : Subgroup Oˣ) [Fintype (Oˣ ⧸ E)] (C : Set (QMod d)),
    (∀ r ∈ C, IsUnit r) →
    (∀ v ∈ E, ∀ r, r * qModMk d v ∈ C ↔ r ∈ C) →
    (∀ z : O, IsCoprime z d → a ∣ z - 1 → ∀ r, qModMk d z * r ∈ C ↔ r ∈ C) →
    ∀ y : Ideal O → O, (∀ I ∈ rayPrimes K Y X, Ideal.span {y I} = I) →
    (1 - 2*ε) * ((X:ℝ) - Y) * rayVolume C ≤
      (qTotient d:ℝ) * Real.log (X:ℝ) *
        ∑ I ∈ rayPrimes K Y X, coneEventMean d E C (y I)

private lemma ray_main_numeric {A W : ℂ} {q v Z : ℝ} (hq : 0 < q) (hv : 0 ≤ v)
    (hm : (1 - ε) * Z ≤ A.re)
    (he : ‖(q : ℂ) * W - (v : ℂ) * A‖ ≤ q * (v * (ε * Z / q))) :
    (1 - 2 * ε) * Z * v ≤ q * W.re := by
  have hl := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans he)
  rw [Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    mul_left_comm q v, mul_div_cancel₀ _ hq.ne'] at hl
  linarith only [hl, mul_le_mul_of_nonneg_left hm hv]

private lemma lower_from_coefficients [Fintype (QMod d)ˣ]
    (hd : d ≠ 0) (he : 0 < ε) (hxy : Y ≤ X)
    (hmain : (1 - ε) * ((X:ℝ) - Y) ≤
      (∑ I ∈ rayPrimes K Y X, (vm I:ℂ) * qCharEval (1 : QChar d) (gen I)).re)
    (E : Subgroup Oˣ) [Fintype (Oˣ ⧸ E)] (C : Set (QMod d))
    (hc : ∀ r ∈ C, IsUnit r)
    (hE : ∀ v ∈ E, ∀ r, r * qModMk d v ∈ C ↔ r ∈ C)
    (hchi : ∀ χ : QChar d, χ ≠ 1 → rayUnitTrivial χ → rayConeCoeff C χ ≠ 0 →
      (qTotient d:ℝ) * ‖∑ I ∈ rayPrimes K Y X, (vm I : ℂ) * qCharEval χ (gen I)‖ ≤
        ε * ((X:ℝ) - Y))
    (y : Ideal O → O) (hy : ∀ I ∈ rayPrimes K Y X, Ideal.span {y I} = I) :
    (1 - 2*ε) * ((X:ℝ) - Y) * rayVolume C ≤
      (qTotient d:ℝ) * Real.log (X:ℝ) *
        ∑ I ∈ rayPrimes K Y X, coneEventMean d E C (y I) := by
  let _ := fintypeQChar hd
  let _ : Fintype (coneUnitImage d) := Fintype.ofFinite _
  let T := rayPrimes K Y X
  let f := fun I => coneEventMean d E C (y I)
  have hq : (0:ℝ) < qTotient d := by exact_mod_cast qTotient_pos hd
  have hz : 0 ≤ (X:ℝ) - Y := sub_nonneg.mpr (by exact_mod_cast hxy)
  have hsum := cone_ray_sum_error hd E C hc hE T (fun I => (vm I:ℂ)) gen y
    (fun I hi => (spanI_gen I).trans (hy I hi).symm)
    (show 0 ≤ ε * ((X:ℝ) - Y) / qTotient d by positivity)
    (fun χ hχ hu hv => (le_div_iff₀ hq).mpr (by rw [mul_comm]; exact hchi χ hχ hu hv))
  have hm := ray_main_numeric hq (Nat.cast_nonneg (α := ℝ) (rayVolume C)) hmain
    (W := ∑ I ∈ T, (vm I : ℂ) * (f I:ℂ)) (by simpa only [Complex.ofReal_natCast] using hsum)
  refine hm.trans ?_
  rw [Complex.re_sum,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hq.le
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun I hi => ?_
  rw [Complex.re_ofReal_mul,Complex.ofReal_re]
  obtain ⟨hi',hn⟩ := mem_idealBall.mp (Finset.mem_filter.mp hi).1
  exact mul_le_mul_of_nonneg_right ((vm_le_log_absNorm I).trans (Real.log_le_log
    (by exact_mod_cast absNorm_pos hi') (by exact_mod_cast hn))) (coneEventMean_nonneg _ _ _ _)

theorem RayWindow.select_events (h : RayWindow d e ε Y X)
    (hd : d ≠ 0) (he : 0 < ε) (hxy : Y ≤ X)
    {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → O)
    (hc : (s:Set ι).Pairwise (fun i j => IsCoprime (f i) (f j)))
    (hf : d = e * ∏ i ∈ s, f i) :
    ∃ t : Finset ι, t ⊆ s ∧ s.card ≤ t.card + 1 ∧
      ConeRayLower d (e * ∏ i ∈ t, f i) ε Y X := by
  obtain ⟨B,hsub,hχ⟩ := h.other
  obtain ⟨t,ht,hn,hs⟩ := ray_select s f hc hd hf hsub
  refine ⟨t,ht,hn,?_⟩
  intro _ E _ C hC hE ha y hy
  refine lower_from_coefficients hd he hxy h.principal E C hC hE ?_ y hy
  intro χ h1 hu hv
  apply hχ χ h1 hu
  intro hb
  by_contra hne
  obtain ⟨z,hz,hdv,hm⟩ := hs χ hb hne
  have hz' := isUnit_qModMk_iff.mpr hz
  exact hv (rayConeCoeff_vanish C χ hz'.unit hm (ha z hz hdv))

private lemma rays_change_level (hd : d ≠ 0) (hdy : nrm d ≤ Y)
    (ha : a ∣ d) (χ : QChar a) :
    (∑ I ∈ rayPrimes K Y X, (vm I : ℂ) * qCharEval (qChangeLevel ha χ) (gen I)) =
      ∑ I ∈ rayPrimes K Y X, (vm I : ℂ) * qCharEval χ (gen I) := by
  refine Finset.sum_congr rfl fun I hi => ?_
  rw [qChangeLevel_eval_of_isCoprime ha χ (rayPrimes_coprime hd hdy hi)]

private lemma totient_le_of_dvd (hd : d ≠ 0) (ha : a ∣ d) : qTotient a ≤ qTotient d := by
  have ha0 : a ≠ 0 := by intro hz; rw [hz,zero_dvd_iff] at ha; exact hd ha
  let _ := fintypeQMod hd
  let _ := fintypeQMod ha0
  let _ : Fintype (QMod d)ˣ := Fintype.ofFinite _
  let _ : Fintype (QMod a)ˣ := Fintype.ofFinite _
  rw [← card_qMod_units_eq_qTotient ha0,← card_qMod_units_eq_qTotient hd]
  exact Fintype.card_le_of_surjective _ (qModUnitsMap_surjective hd ha)

/-- The prime interval is coprime to the full level. Thus we may lower
    the level after isolating a possible exceptional character, retaining
    exactly the same precision for every event on the smaller quotient. -/
theorem RayWindow.select_level (h : RayWindow d e ε Y X)
    (hd : d ≠ 0) (hdy : nrm d ≤ Y) (he : 0 < ε) (hxy : Y ≤ X)
    {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → O)
    (hc : (s:Set ι).Pairwise (fun i j => IsCoprime (f i) (f j)))
    (hf : d = e * ∏ i ∈ s, f i) :
    ∃ t : Finset ι, t ⊆ s ∧ s.card ≤ t.card + 1 ∧
      ∀ a : O, a = e * (∏ i ∈ t, f i) → a ≠ 0 ∧ ConeRayLower a a ε Y X := by
  obtain ⟨B,hsub,hχ⟩ := h.other
  obtain ⟨t,ht,hn,hs⟩ := ray_select s f hc hd hf hsub
  refine ⟨t,ht,hn,?_⟩
  intro a ha
  have had : a ∣ d := by
    rw [ha,hf]
    exact mul_dvd_mul_left _ (Finset.prod_dvd_prod_of_subset _ _ f ht)
  have ha0 : a ≠ 0 := by intro hz; rw [hz,zero_dvd_iff] at had; exact hd had
  refine ⟨ha0,?_⟩
  intro _ E _ C hC hE _ y hy
  have hm := h.principal
  rw [← qChangeLevel_one had, rays_change_level hd hdy had] at hm
  refine lower_from_coefficients ha0 he hxy hm E C hC hE ?_ y hy
  intro χ h1 hu _
  have hη : qChangeLevel had χ ≠ 1 :=
    fun h => h1 (qChangeLevel_injective hd had (h.trans (qChangeLevel_one had).symm))
  have hunit : ∀ u : Oˣ, qCharEval (qChangeLevel had χ) (u : O) = 1 := by
    intro u
    rw [qChangeLevel_eval_of_isCoprime had χ (qIsCoprime_unit d u)]
    exact hu u
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (totient_le_of_dvd hd had))
    (norm_nonneg _)).trans ?_
  rw [← rays_change_level hd hdy had]
  refine hχ _ hη hunit ?_
  intro hb
  by_contra hne
  obtain ⟨z,hz,hdv,hz'⟩ := hs _ hb hne
  have hv : a ∣ z - 1 := ha.symm ▸ hdv
  apply hz'
  rw [qChangeLevel_eval_of_isCoprime had χ hz,qCharEval,qModMk_eq_iff.mpr hv,map_one,map_one]

theorem ConeRayLower.apply_level (h : ConeRayLower d d ε Y X)
    [Fintype (QMod d)ˣ] (E : Subgroup Oˣ) [Fintype (Oˣ ⧸ E)] (C : Set (QMod d))
    (hc : ∀ r ∈ C, IsUnit r) (hE : ∀ v ∈ E, ∀ r, r * qModMk d v ∈ C ↔ r ∈ C)
    (y : Ideal O → O) (hy : ∀ I ∈ rayPrimes K Y X, Ideal.span {y I} = I) :
    (1 - 2*ε) * ((X:ℝ) - Y) * rayVolume C ≤
      (qTotient d:ℝ) * Real.log (X:ℝ) *
        ∑ I ∈ rayPrimes K Y X, coneEventMean d E C (y I) := by
  exact h E C hc hE (fun z _ hz r => by rw [qModMk_eq_iff.mpr hz,map_one,one_mul]) y hy

private lemma small_modulus_le (hY : 3 ≤ Y) (hlog : 1 ≤ Real.log (Y:ℝ))
    (hn : (nrm d:ℝ) ≤ Real.exp ((Real.log (Y:ℝ)) ^ (1/120:ℝ))) : nrm d ≤ Y := by
  have hy : (0:ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  have hh : (Real.log (Y:ℝ)) ^ (1/120:ℝ) ≤ Real.log (Y:ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hlog (by norm_num : (1/120:ℝ) ≤ 1)
  have ht := hn.trans ((Real.exp_le_exp.mpr hh).trans_eq (Real.exp_log hy))
  exact_mod_cast ht

/-- The fixed part e is retained. This statement is uniform in the
    finite family of pairwise coprime new factors and in the event. -/
theorem cone_levels_eventually (he : 0 < ε) (he0 : e ≠ 0) :
    ∀ᶠ Y : ℕ in atTop, ∀ X : ℕ, 2 * Y ≤ X → X ≤ 3 * Y →
      ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → O),
      (s:Set ι).Pairwise (fun i j => IsCoprime (f i) (f j)) →
      ∀ d : O, d ≠ 0 → d = e * (∏ i ∈ s, f i) →
      (nrm d:ℝ) ≤ Real.exp ((Real.log (Y:ℝ)) ^ (1/120:ℝ)) →
      ∃ t : Finset ι, t ⊆ s ∧ s.card ≤ t.card + 1 ∧
        ∀ a : O, a = e * (∏ i ∈ t, f i) → a ≠ 0 ∧ ConeRayLower a a ε Y X := by
  let _ : IsCMField K := IsCyclotomicExtension.Rat.isCMField K (S := {20}) ⟨20,by simp,by decide⟩
  obtain ⟨δ,C,k,hδ,hδ',hC,_,hg⟩ := grid_bound K
  obtain ⟨A,hA,hl⟩ := lattice_bound_of_grid hδ hδ' hC hg
  have hu := Twenty.rayWindow_eventually (by positivity : 0 < δ/2)
    (by linarith only [hδ']) hA hl he he0
  have hv := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop 1)
  filter_upwards [hu,hv,eventually_ge_atTop 3] with Y h hlog hY
  intro X hx hx' ι _ s f hc d hd hf hn
  exact RayWindow.select_level (h X hx hx' d hd hn) hd (small_modulus_le hY hlog hn)
    he (by omega) s f hc hf

section Diagonal

variable {W : Ideal O} {S : Finset ℕ}

def coneLevel (W : Ideal O) (S : Finset ℕ) : O := gen W * (↑(∏ p ∈ S, p) : O)

theorem coneLevel_norm (W : Ideal O) (S : Finset ℕ) :
    nrm (coneLevel W S) = W.absNorm * (∏ p ∈ S, p)^8 := by
  have hf : Module.finrank ℚ K = 8 := by rw [IsCyclotomicExtension.Rat.finrank 20 K]; decide
  rw [coneLevel,nrm_mul,← absNorm_spanI,spanI_gen,nrm_natCast,deg_eq,hf]

private lemma coneLevel_dvd {p : S} (ψ : O →+* ZMod p.val) (W : Ideal O) :
    ψ (coneLevel W S) = 0 := by
  rw [coneLevel,map_mul,map_natCast]
  have hz : (↑(∏ q ∈ S, q) : ZMod p.val) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (Finset.dvd_prod_of_mem (fun q => q) p.property)
  rw [hz,mul_zero]

theorem coneLevel_CRT (hW : W ≠ ⊥)
    (hp : ∀ p ∈ S, Nat.Prime p ∧ 20 < p ∧ p ≡ 1 [MOD 20] ∧ ¬p ∣ W.absNorm) :
    ∃ (φ : ∀ p : S, O →+* ZMod p.val)
      (A : QMod (coneLevel W S) ≃+* (O ⧸ W) × HalfRing S × HalfRing S),
      ∀ x : O, A (qModMk (coneLevel W S) x) =
        (Ideal.Quotient.mk W x, splitTuple φ x, splitTuple φ (starO x)) := by
  obtain ⟨d,φ,A,hd,hA⟩ := exists_coneCRT twenty_pid W hW S hp
  have hnorm : nrm (coneLevel W S) = nrm d := by
    rw [coneLevel_norm,coneCRT_norm (fun p h => (hp p h).1) A]
  have hdv : d ∣ coneLevel W S := by
    apply qModMk_eq_zero_iff.mp
    apply A.injective
    rw [hA,map_zero]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change Ideal.Quotient.mk W (coneLevel W S) = 0
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      rw [coneLevel]
      exact W.mul_mem_right _ (by
        have hg : gen W ∈ spanI (gen W) := Ideal.subset_span (Set.mem_singleton _)
        rwa [spanI_gen] at hg)
    · funext i
      exact coneLevel_dvd (p := i.1) (splitHalf (φ i.1) i.2) _
    · funext i
      exact coneLevel_dvd (p := i.1) ((splitHalf (φ i.1) i.2).comp starO.toRingHom) _
  obtain ⟨z,hz⟩ := hdv
  have hunit : IsUnit z := by
    have hdz : nrm z = 1 := by
      rw [hz,nrm_mul] at hnorm
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (nrm_eq_zero.not.mpr hd))
        (hnorm.trans (mul_one _).symm)
    rw [← absNorm_spanI,Ideal.absNorm_eq_one_iff,spanI,Ideal.span_singleton_eq_top] at hdz
    exact hdz
  have hspan : spanI (coneLevel W S) = spanI d :=
    Ideal.span_singleton_eq_span_singleton.mpr (Associated.symm ⟨hunit.unit,hz.symm⟩)
  refine ⟨φ,(Ideal.quotEquivOfEq hspan).trans A,fun x => ?_⟩
  rw [RingEquiv.trans_apply,qModMk,Ideal.quotEquivOfEq_mk]
  exact hA x

/-- All growth factors are rational primes, with all eight places
    included. The same subset and the same maps work for every event. -/
theorem cone_split_eventually (he : 0 < ε) (hW : W ≠ ⊥) :
    ∀ᶠ Y : ℕ in atTop, ∀ X : ℕ, 2 * Y ≤ X → X ≤ 3 * Y →
      ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p ∧ 20 < p ∧ p ≡ 1 [MOD 20] ∧ ¬p ∣ W.absNorm) →
      (↑(W.absNorm * (∏ p ∈ S, p)^8) : ℝ) ≤ Real.exp ((Real.log (Y:ℝ)) ^ (1/120:ℝ)) →
      ∃ T : Finset ℕ, T ⊆ S ∧ S.card ≤ T.card + 1 ∧
        coneLevel W T ≠ 0 ∧ ConeRayLower (coneLevel W T) (coneLevel W T) ε Y X ∧
        ∃ (φ : ∀ p : T, O →+* ZMod p.val)
          (A : QMod (coneLevel W T) ≃+* (O ⧸ W) × HalfRing T × HalfRing T),
          ∀ x : O, A (qModMk (coneLevel W T) x) =
            (Ideal.Quotient.mk W x, splitTuple φ x, splitTuple φ (starO x)) := by
  have hg := gen_ne_zero (show W ≠ 0 from hW)
  filter_upwards [cone_levels_eventually he hg] with Y h
  intro X hx hx' S hp hn
  have hc : (S:Set ℕ).Pairwise (fun i j => IsCoprime (i:O) (j:O)) := by
    intro i hi j hj hij
    exact ((hp i hi).1.coprime_iff_not_dvd.mpr
      (fun h => hij ((Nat.prime_dvd_prime_iff_eq (hp i hi).1 (hp j hj).1).mp h))).cast
  have hd : coneLevel W S ≠ 0 := by
    apply nrm_eq_zero.not.mp
    rw [coneLevel_norm]
    exact mul_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hW)
      (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr (fun p h => (hp p h).1.ne_zero)))
  have hf (T : Finset ℕ) : coneLevel W T = gen W * ∏ i ∈ T, (i:O) := by
    rw [coneLevel,Nat.cast_prod]
  obtain ⟨T,ht,hc',ht'⟩ := h X hx hx' S (fun i => (i:O)) hc (coneLevel W S)
    hd (hf S) (by rw [coneLevel_norm]; exact hn)
  obtain ⟨ha,hb⟩ := ht' _ (hf T)
  exact ⟨T,ht,hc',ha,hb,coneLevel_CRT hW (fun p h => hp p (ht h))⟩

theorem ConeRayLower.diagonal (h : ConeRayLower d d ε Y X)
    (hd : d ≠ 0) (hW : W ≠ ⊥) [Fintype (Oˣ ⧸ coneE W)]
    (hp : ∀ p ∈ S, Nat.Prime p)
    (φ : ∀ p : S, O →+* ZMod p.val)
    (A : QMod d ≃+* (O ⧸ W) × HalfRing S × HalfRing S)
    (hA : ∀ x : O, A (qModMk d x) =
        (Ideal.Quotient.mk W x, splitTuple φ x, splitTuple φ (starO x)))
    (b : (O ⧸ W)ˣ) (u v : (HalfRing S)ˣ)
    (y : Ideal O → O) (hy : ∀ I ∈ rayPrimes K Y X, Ideal.span {y I} = I) :
    (1 - 2*ε) * ((X:ℝ) - Y) ≤
      (Nat.card (O ⧸ W)ˣ:ℝ) * ((∏ p ∈ S, (p-1):ℕ):ℝ)^4 * Real.log (X:ℝ) *
        ∑ I ∈ rayPrimes K Y X, coneEventMean d (coneE W) (coneRays A b u v) (y I) := by
  let _ : Finite (O ⧸ W) := (Ideal.absNorm_ne_zero_iff W).mp
    (Ideal.absNorm_eq_zero_iff.not.mpr hW)
  let _ : Fintype (O ⧸ W)ˣ := Fintype.ofFinite _
  let _ := fintypeQMod hd
  let _ : Fintype (QMod d)ˣ := Fintype.ofFinite _
  let _ : ∀ p : S, NeZero p.val := fun p => ⟨(hp _ p.property).ne_zero⟩
  let _ : Fintype (HalfRing S)ˣ := Fintype.ofFinite _
  have hs := h.apply_level (coneE W) (coneRays A b u v) (coneRays_unit A b u v)
    (coneRays_stable A (splitTuple φ) hA b u v) y hy
  rw [coneRays_volume,coneCRT_card A hd,Nat.cast_mul,Nat.cast_pow] at hs
  rw [Nat.card_eq_fintype_card,← Nat.cast_pow,← halfRing_units_card S hp,
    Nat.card_eq_fintype_card]
  apply le_of_mul_le_mul_right _
    (by exact_mod_cast Fintype.card_pos : (0:ℝ) < Fintype.card (HalfRing S)ˣ)
  exact hs.trans_eq (by ring)

end Diagonal

section Upper

private lemma cone_total_eventually :
    ∀ᶠ X : ℕ in atTop, ∑ I ∈ idealBall K X, vm I ≤ 2 * (X:ℝ) := by
  have hmean := (MaynardIdealAnalytic.prime_ideal_theorem K).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hmean.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num)),
    eventually_gt_atTop 0] with X h hX
  simp only [Function.comp_apply, Nat.floor_natCast] at h
  exact ((div_lt_iff₀ (Nat.cast_pos.mpr hX : (0:ℝ)<X)).mp h).le

def ConeRayUpper (d : O) (Y X : ℕ) : Prop :=
  ∀ [Fintype (QMod d)ˣ] (E : Subgroup Oˣ) [Fintype (Oˣ ⧸ E)] (C : Set (QMod d)),
    (∀ r ∈ C, IsUnit r) →
    (∀ v ∈ E, ∀ r, r * qModMk d v ∈ C ↔ r ∈ C) →
    ∀ y : Ideal O → O, (∀ I ∈ rayPrimes K Y X, Ideal.span {y I} = I) →
    (qTotient d:ℝ) * Real.log (Y:ℝ) *
        (∑ I ∈ rayPrimes K Y X, coneEventMean d E C (y I)) ≤
      5 * X * (rayVolume C:ℝ)

private theorem RayWindow.upper (h : RayWindow d 1 1 Y X) (hd : d ≠ 0)
    (hY : 2 ≤ Y) (ht : ∑ I ∈ idealBall K X, vm I ≤ 2 * (X:ℝ)) :
    ConeRayUpper d Y X := by
  intro _ E _ C hC he y hy
  let _ := fintypeQChar hd
  let _ : Fintype (coneUnitImage d) := Fintype.ofFinite _
  let T := rayPrimes K Y X
  let f := fun I => coneEventMean d E C (y I)
  let vol := (rayVolume C:ℝ)
  let q := (qTotient d:ℝ)
  have hv : 0 ≤ vol := Nat.cast_nonneg _
  have hq : 0 < q := by dsimp [q]; exact_mod_cast qTotient_pos hd
  let F := fun χ : QChar d => ∑ I ∈ T, (vm I : ℂ) * qCharEval χ (gen I)
  let term := fun χ : QChar d => if rayUnitTrivial χ then rayConeCoeff C χ * F χ else 0
  have hsum : (qTotient d : ℂ) * (∑ I ∈ T, (vm I:ℂ) * (f I:ℂ)) = ∑ χ, term χ := by
    rw [Finset.mul_sum]
    have hs (I) (hi : I ∈ T) :
        (qTotient d:ℂ) * ((vm I:ℂ) * (f I:ℂ)) =
        ∑ χ : QChar d, if rayUnitTrivial χ then
          rayConeCoeff C χ * ((vm I:ℂ) * qCharEval χ (gen I)) else 0 := by
      have hg := (spanI_gen I).trans (hy I hi).symm
      dsimp [f]
      rw [mul_left_comm, coneEventMean, cone_ray_expansion hd E C hC he hg, Finset.mul_sum]
      refine Finset.sum_congr rfl fun χ _ => ?_
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun χ _ => ?_
    unfold term F
    by_cases hu : rayUnitTrivial χ
    · simp only [ite_eq_left hu, Finset.mul_sum]
    · simp only [ite_eq_right hu, Finset.sum_const_zero]
  obtain ⟨B,hsub,hχ⟩ := h.other
  obtain ⟨β,hβ⟩ : ∃ β : QChar d, ∀ χ, Exceptional B χ → χ = β := by
    by_cases hh : ∃ χ : QChar d, Exceptional B χ
    · obtain ⟨β,hb⟩ := hh
      exact ⟨β, fun _ ha => hsub ha hb⟩
    exact ⟨1, fun χ ha => (hh ⟨χ,ha⟩).elim⟩
  have hbound (χ : QChar d) : ‖F χ‖ ≤ 2 * (X:ℝ) := by
    refine (norm_sum_le _ _).trans (le_trans ?_ ht)
    refine le_trans (b := ∑ I ∈ T, vm I) (Finset.sum_le_sum fun I _ => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun I _ _ => vm_nonneg I))
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (vm_nonneg I)]
    exact mul_le_of_le_one_right (vm_nonneg I) (norm_qCharEval_le_one hd _ _)
  have heach (χ : QChar d) : ‖term χ‖ ≤ vol * ((X:ℝ) / q +
      (if χ = 1 then 2 * (X:ℝ) else 0) + (if χ = β then 2 * (X:ℝ) else 0)) := by
    have hq' : 0 ≤ (X:ℝ)/q := by positivity
    unfold term
    by_cases hu : rayUnitTrivial χ
    case neg => rw [ite_eq_right hu,norm_zero]; split_ifs <;> positivity
    rw [ite_eq_left hu,norm_mul]
    apply mul_le_mul (rayConeCoeff_bound hd C χ) _ (norm_nonneg _) hv
    by_cases h1 : χ = 1
    · rw [ite_eq_left h1]
      split <;> exact (hbound χ).trans (by linarith only [hq',Nat.cast_nonneg (α:=ℝ) X])
    rw [ite_eq_right h1, add_zero]
    by_cases h2 : χ = β
    · rw [ite_eq_left h2]; exact (hbound χ).trans (le_add_of_nonneg_left hq')
    rw [ite_eq_right h2,add_zero,le_div_iff₀ hq,mul_comm]
    have hh := hχ χ h1 hu (fun hh => (h2 (hβ χ hh)).elim)
    exact hh.trans (by linarith only [Nat.cast_nonneg (α:=ℝ) Y])
  have hm : ‖∑ χ, term χ‖ ≤ 5 * X * vol := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun χ _ => heach χ)).trans_eq ?_)
    rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,card_qChar_eq_qTotient hd]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    change vol * (q * (X / q) + 2 * X + 2 * X) = _
    rw [mul_div_cancel₀ _ hq.ne']; ring
  refine le_trans ?_ ((Complex.re_le_norm _).trans hm)
  rw [← hsum,← Complex.ofReal_natCast,Complex.re_ofReal_mul,Complex.re_sum,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hq.le
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun I hi => ?_
  rw [Complex.re_ofReal_mul,Complex.ofReal_re,vm_prime (Finset.mem_filter.mp hi).2.1]
  exact mul_le_mul_of_nonneg_right (Real.log_le_log
    (by exact_mod_cast (show 0 < Y by omega)) (by exact_mod_cast (Finset.mem_filter.mp hi).2.2.le))
    (coneEventMean_nonneg _ _ _ _)

theorem cone_upper_eventually :
    ∀ᶠ Y : ℕ in atTop, ∀ X : ℕ, 2 * Y ≤ X → X ≤ 3 * Y → ∀ d : O, d ≠ 0 →
      (nrm d:ℝ) ≤ Real.exp ((Real.log (Y:ℝ)) ^ (1/120:ℝ)) → ConeRayUpper d Y X := by
  let _ : IsCMField K := IsCyclotomicExtension.Rat.isCMField K (S := {20}) ⟨20,by simp,by decide⟩
  obtain ⟨δ,C,k,hδ,hδ',hC,_,hg⟩ := grid_bound K
  obtain ⟨A,hA,hl⟩ := lattice_bound_of_grid hδ hδ' hC hg
  have hu := Twenty.rayWindow_eventually (by positivity : 0 < δ/2)
    (by linarith only [hδ']) hA hl zero_lt_one (one_ne_zero : (1:O) ≠ 0)
  obtain ⟨N,hN⟩ := eventually_atTop.mp cone_total_eventually
  filter_upwards [hu,eventually_ge_atTop N,eventually_ge_atTop 2] with Y h hny hy
  intro X hx hx' d hd hn
  exact RayWindow.upper (h X hx hx' d hd hn) hd hy (hN X (by omega))

end Upper
end Twenty
end
end

