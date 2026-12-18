import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part012
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part006
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part007

-- RayBalanced
section
open Filter NumberField CMGold
open scoped Classical BigOperators
namespace Seven
noncomputable section

local instance : IsPrincipalIdealRing O := seven_pid

def rayMultiplicity (c C : ℝ) : ℕ :=
  (cube K ⌈(geoConst K)^2 * C / c⌉₊).card

variable {ι : Type*} {c C T : ℝ}

theorem ray_generator_count (hc : 0 < c) (hT : 0 < T)
    (s : Finset ι) (x : ι → O) (hinj : Set.InjOn x (↑s : Set ι))
    (hbal : ∀ i ∈ s, ConeBalanced c C T (x i)) (I : Ideal O) :
    (s.filter fun i => spanI (x i) = I).card ≤ rayMultiplicity c C := by
  let f := s.filter fun i => spanI (x i) = I
  by_cases hh : f.Nonempty
  · obtain ⟨i,hi⟩ := hh
    obtain ⟨hi',hI⟩ := Finset.mem_filter.mp hi
    let S := cube K ⌈(geoConst K)^2 * C / c⌉₊
    have hsub : f.image x ⊆ S.image (fun u => x i * u) := by
      intro y hy
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hj',hJ⟩ := Finset.mem_filter.mp hj
      have hdiv : x i ∣ x j := Ideal.mem_span_singleton.mp
        (show x j ∈ spanI (x i) from (hJ.trans hI.symm) ▸
          (show x j ∈ spanI (x j) from Ideal.subset_span (Set.mem_singleton _)))
      obtain ⟨u,hu⟩ := hdiv
      refine Finset.mem_image.mpr ⟨u, mem_cube.mpr ?_, hu.symm⟩
      apply le_trans _ (Nat.le_ceil _)
      have hb := ht_mul_inverse (y := u) (mul_pos hc hT).le (fun w => ((hbal i hi').2 w).1)
      rw [← hu] at hb
      apply (le_div_iff₀ hc).mpr
      apply le_of_mul_le_mul_right _ hT
      refine le_trans (le_of_eq (by ring : ht u * c * T = c * T * ht u)) (hb.trans ?_)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hbal j hj').1 (sq_nonneg _)
    have hh' := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))] at hh'
    exact hh'
  · rw [show (s.filter fun i => spanI (x i) = I) = ∅ from Finset.not_nonempty_iff_eq_empty.mp hh]
    simp

variable {d : O} {E : Subgroup Oˣ} [Fintype (Oˣ ⧸ E)] {D : Set (QMod d)}

lemma ray_one_generator
    (he : ∀ e ∈ E, ∀ a, a * qModMk d e ∈ D ↔ a ∈ D)
    {y : O} (hy : qModMk d y ∈ D) :
    1 ≤ (Fintype.card (Oˣ ⧸ E) : ℝ) * coneEventMean d E D (gen (spanI y)) := by
  let z := gen (spanI y)
  obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp (spanI_gen (spanI y))
  let v := QuotientGroup.mk' E u
  have hv : QuotientGroup.mk' E u = QuotientGroup.mk' E v.out := (Quotient.out_eq v).symm
  obtain ⟨e,he',hve⟩ := (QuotientGroup.mk'_eq_mk' E).mp hv
  have hmem : qModMk d (z * (v.out : O)) ∈ D := by
    rw [← hve, Units.val_mul, ← mul_assoc, show z * (u : O) = y from hu, map_mul, he e he']
    exact hy
  rw [coneEventMean, Fintype.expect_eq_sum_div_card, mul_div_cancel₀ _ (by positivity)]
  apply le_trans _ (Finset.single_le_sum (f := fun w : Oˣ ⧸ E =>
    if qModMk d (z * (w.out : O)) ∈ D then (1:ℝ) else 0)
    (fun _ _ => by split <;> norm_num) (Finset.mem_univ v))
  rw [ite_eq_left hmem]

theorem ray_balanced_count {Y X : ℕ} [Fintype (QMod d)ˣ]
    (hupper : ConeRayUpper d Y X) (hc : 0 < c) (hT : 0 < T)
    (s : Finset ι) (x : ι → O) (hinj : Set.InjOn x (↑s : Set ι))
    (hbal : ∀ i ∈ s, ConeBalanced c C T (x i))
    (hx : ∀ i ∈ s, Prime (x i) ∧ Y < nrm (x i) ∧ nrm (x i) ≤ X)
    (hu : ∀ a ∈ D, IsUnit a)
    (he : ∀ e ∈ E, ∀ a, a * qModMk d e ∈ D ↔ a ∈ D)
    (hs : ∀ i ∈ s, qModMk d (x i) ∈ D) :
    (qTotient d : ℝ) * Real.log Y * s.card ≤
      rayMultiplicity c C * Fintype.card (Oˣ ⧸ E) * (5 * X * (rayVolume D : ℝ)) := by
  let I i := spanI (x i)
  let f J := coneEventMean d E D (gen J)
  have hi : s.image I ⊆ rayPrimes K Y X := by
    intro J hJ
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hJ
    obtain ⟨hp,hlo,hhi⟩ := hx i hi
    have hn : Ideal.absNorm (I i) = nrm (x i) := absNorm_spanI _
    have hpr : Prime (I i) := Ideal.prime_span_singleton_iff.mpr hp
    rw [← hn] at hlo hhi
    exact Finset.mem_filter.mpr ⟨mem_idealBall.mpr ⟨hpr.ne_zero,hhi⟩,hpr,hlo⟩
  let M := (rayMultiplicity c C : ℝ) * Fintype.card (Oˣ ⧸ E)
  have hc' : (s.card : ℝ) ≤ M * ∑ J ∈ rayPrimes K Y X, f J := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => coneEventMean_nonneg _ _ _ _))
      (show 0 ≤ M by unfold M; positivity))
    rw [Finset.card_eq_sum_card_image I s, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun J hJ => ?_
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hJ
    have h₁ := Nat.cast_le (α := ℝ) |>.mpr (ray_generator_count hc hT s x hinj hbal (I i))
    apply h₁.trans
    unfold M
    rw [mul_assoc]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (ray_one_generator he (hs i hi))
  refine (mul_le_mul_of_nonneg_left hc' (mul_nonneg (Nat.cast_nonneg _)
    (Real.log_natCast_nonneg _))).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hupper E D hu he gen (fun J _ => spanI_gen J))
    (show 0 ≤ M by unfold M; positivity)


def rayCountingFactor (c C : ℝ) (E : Subgroup Oˣ) :=
  (rayMultiplicity c C : ℝ) * Nat.card (Oˣ ⧸ E)

theorem ray_dyadic_count {Y : ℕ} [Fintype (QMod d)ˣ]
    (hupper : ∀ Z : ℕ, Y ≤ Z → ConeRayUpper d Z (2 * Z)) (hY : 0 < Y)
    (hc : 0 < c) (hT : 0 < T) (hu : ∀ a ∈ D, IsUnit a)
    (he : ∀ e ∈ E, ∀ a, a * qModMk d e ∈ D ↔ a ∈ D)
    (k : ℕ) (s : Finset ι) (x : ι → O) (hinj : Set.InjOn x (↑s : Set ι))
    (hbal : ∀ i ∈ s, ConeBalanced c C T (x i))
    (hx : ∀ i ∈ s, Prime (x i) ∧ Y < nrm (x i) ∧ nrm (x i) ≤ 2^k * Y)
    (hs : ∀ i ∈ s, qModMk d (x i) ∈ D) :
    (qTotient d : ℝ) * Real.log Y * s.card ≤
      rayCountingFactor c C E * (10 * 2^k * Y * (rayVolume D : ℝ)) := by
  have hm : 0 ≤ rayCountingFactor c C E := by unfold rayCountingFactor; positivity
  induction k generalizing s with
  | zero =>
      have h : s = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        have h₁ := (hx i hi).2
        simp only [pow_zero,one_mul] at h₁
        omega
      rw [h, Finset.card_empty, Nat.cast_zero, mul_zero]
      positivity
  | succ k ih =>
      let Z := 2^k * Y
      have hl : Y ≤ Z := Nat.le_mul_of_pos_left _ (by positivity)
      let p (i : ι) := nrm (x i) ≤ Z
      let l := s.filter p
      let r := s.filter (fun i => ¬ p i)
      have sl : l ⊆ s := Finset.filter_subset _ _
      have sr : r ⊆ s := Finset.filter_subset _ _
      have h₁ := ih l (hinj.mono sl) (fun i hi => hbal i (sl hi)) (fun i hi =>
        ⟨(hx i (sl hi)).1,(hx i (sl hi)).2.1,(Finset.mem_filter.mp hi).2⟩)
        (fun i hi => hs i (sl hi))
      have h₂' := ray_balanced_count (hupper Z hl) hc hT r x (hinj.mono sr)
        (fun i hi => hbal i (sr hi))
        (fun i hi => ⟨(hx i (sr hi)).1,lt_of_not_ge (Finset.mem_filter.mp hi).2,
          (hx i (sr hi)).2.2.trans_eq (by rw [pow_succ', mul_assoc])⟩)
        hu he (fun i hi => hs i (sr hi))
      have h₂ := le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity : (0:ℝ) < (Y:ℝ))
          (Nat.cast_le.mpr hl)) (Nat.cast_nonneg (qTotient d))) (Nat.cast_nonneg r.card)) h₂'
      have hc' : s.card = l.card + r.card := (Finset.card_filter_add_card_filter_not p).symm
      rw [hc', Nat.cast_add, mul_add]
      apply (add_le_add h₁ h₂).trans_eq
      simp only [Z, rayCountingFactor, Nat.card_eq_fintype_card, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_ofNat, pow_succ]
      ring

/-- A common modulus fits even at the lower end of the balanced region. -/
theorem shellSplit_small (m : ℕ) {z : O} (hz : z ≠ 0) :
    ∀ᶠ T : ℕ in atTop, ∀ D ⊆ shellSplit m z T,
      (nrm (coneLevel (frozenLevel m) D) : ℝ) ≤
        Real.exp ((Real.log (T:ℝ)) ^ (1/120:ℝ)) := by
  have hp := absNorm_pos (frozenLevel_ne m)
  have hx := splitScale_atTop.eventually (eventually_ge_atTop (27:ℝ))
  have hw := splitScale_atTop.eventually (eventually_ge_atTop (Real.log (frozenLevel m).absNorm))
  obtain ⟨a,b,_,_,hh⟩ := shellSplit_bounds m hz
  filter_upwards [hx, hw, hh, eventually_ge_atTop 7] with T h₁ h₂ h₃ hT
  intro D hD
  let S := shellSplit m z T
  have hs : (nrm (coneLevel (frozenLevel m) D) : ℝ) ≤ splitCost m S := by
    rw [coneLevel_norm]
    exact Nat.cast_le.mpr (splitCost_mono h₃.1 hD)
  have hb := (h₃.2.2 S (Finset.Subset.refl _) (Nat.le_succ _)).1.2
  have hBp : 0 < splitB S := splitB_pos (fun p h => (h₃.1 p h).1)
  have ht7 : (7:ℝ) ≤ T := by exact_mod_cast hT
  have ht : 1 < T := by omega
  have hlog := Real.log_pos (show (1:ℝ) < T by exact_mod_cast ht)
  have hbound : splitScale (shellY T) ≤ 12 * splitScale T := by
    rw [splitScale,splitScale]
    have hlog' : Real.log (shellY T : ℝ) ≤ 12 * Real.log T := by
      simp only [shellY,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,Real.log_pow]
      rw [Real.log_mul (by norm_num) (by positivity)]
      linarith only [Real.log_le_log (by norm_num : (0:ℝ) < 7) ht7]
    apply (Real.rpow_le_rpow (Real.log_natCast_nonneg _) hlog' (by norm_num : (0:ℝ) ≤ 1/240)).trans
    rw [Real.mul_rpow (by norm_num) hlog.le]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num))
      (by positivity)
  refine hs.trans ?_
  have he : (∏ p ∈ S,p)^6 = splitB S ^ 2 := by rw [splitB, ← pow_mul]
  rw [splitCost,he,Nat.cast_mul,Nat.cast_pow,← splitScale_sq ht]
  apply (Real.log_le_iff_le_exp (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat]
  nlinarith only [hb,hbound,h₁,h₂,sq_nonneg (splitScale T - 13)]


theorem ray_balanced_interval (hc : 0 < c) (hC : 0 < C) :
    ∃ k : ℕ, ∀ᶠ T : ℕ in atTop, ∃ Y : ℕ, T ≤ Y ∧ (Y:ℝ) ≤ c^6 * shellX T ∧
      Real.log (shellX T : ℝ) ≤ 12 * Real.log Y ∧
      ∀ x : O, ConeBalanced c C (8 * T) x → Y < nrm x ∧ nrm x ≤ 2^k * Y := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (4 * C^6 / c^6) (by norm_num : (1:ℝ) < 2)
  refine ⟨k, ?_⟩
  filter_upwards [eventually_ge_atTop 8,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (4/c^6))]
    with T hT ht
  have ht₁ : (8:ℝ) ≤ T := by exact_mod_cast hT
  have ht₂ : 0 < T := by omega
  have ht₃ : (1:ℝ) ≤ T := by linarith
  let X : ℝ := shellX T
  let Y := ⌊c^6 * X / 2⌋₊
  have hX : X = (8 * (T:ℝ))^6 := by simp [X, shellX]
  have hY : (Y:ℝ) ≤ c^6 * X / 2 := Nat.floor_le (by unfold X; positivity)
  have h₁ : T ≤ c^6 * X / 4 := by
    have h₀ : 4 ≤ (T:ℝ) * c^6 := (div_le_iff₀ (by positivity)).mp ht
    have hp : (T:ℝ)^2 ≤ (8 * (T:ℝ))^6 := by
      exact (pow_le_pow_right₀ ht₃ (by decide : 2 ≤ 6)).trans
        (pow_le_pow_left₀ (by positivity) (by linarith) _)
    rw [hX]
    nlinarith only [mul_le_mul_of_nonneg_right h₀ (by positivity : (0:ℝ) ≤ T),
      mul_le_mul_of_nonneg_left hp (by positivity : (0:ℝ) ≤ c^6)]
  have h₂ : c^6 * X / 4 ≤ Y := by
    have h₃ := Nat.lt_floor_add_one (c^6 * X / 2)
    change c^6 * X / 2 < (Y : ℝ) + 1 at h₃
    linarith
  have htY : (T:ℝ) ≤ Y := h₁.trans h₂
  refine ⟨Y, Nat.cast_le.mp htY, hY.trans (by change c^6 * X / 2 ≤ c^6 * X; linarith), ?_, ?_⟩
  · change Real.log X ≤ _
    rw [hX, Real.log_pow, Real.log_mul (by norm_num) (by positivity), Nat.cast_ofNat]
    linarith only [Real.log_le_log (by norm_num) ht₁, Real.log_le_log (by positivity) htY]
  · intro x hx
    have hl := nrm_lower_of_le_emb (by positivity : 0 ≤ c * (8 * (T:ℝ))) (fun v => (hx.2 v).1)
    have hu := nrm_upper_of_emb_le (by positivity : 0 ≤ C * (8 * (T:ℝ))) (fun v => (hx.2 v).2)
    rw [deg_eq, cone_degree, mul_pow, ← hX] at hl hu
    refine ⟨Nat.cast_lt (α:=ℝ) |>.mp (by linarith), Nat.cast_le (α:=ℝ) |>.mp ?_⟩
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hk' := (div_lt_iff₀ (by positivity)).mp hk
    unfold X at *
    nlinarith only [hu, mul_le_mul_of_nonneg_left h₂ (by positivity : (0:ℝ) ≤ 2^k),
      mul_le_mul_of_nonneg_right hk'.le (Nat.cast_nonneg (α:=ℝ) (shellX T))]

set_option maxHeartbeats 600000 in
theorem ray_balanced_uniform {m : ℕ} {z : O} (hz : z ≠ 0) (hc : 0 < c) (hC : 0 < C)
    (E : Subgroup Oˣ) [Fintype (Oˣ ⧸ E)] :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ T : ℕ in atTop,
      ∀ (d : O), d ≠ 0 → (nrm d:ℝ) ≤ (splitCost m (shellSplit m z T) : ℝ) →
      ∀ [Fintype (QMod d)ˣ] (D : Set (QMod d)), (∀ a ∈ D, IsUnit a) →
      (∀ e ∈ E, ∀ a, a * qModMk d e ∈ D ↔ a ∈ D) →
      ∀ (s : Finset ι) (x : ι → O), Set.InjOn x (↑s : Set ι) →
      (∀ i ∈ s, ConeBalanced c C (8 * T) (x i)) →
      (∀ i ∈ s, Prime (x i)) → (∀ i ∈ s, qModMk d (x i) ∈ D) →
      (qTotient d : ℝ) * Real.log (shellX T : ℝ) * s.card ≤
        A * shellX T * (rayVolume D : ℝ) := by
  obtain ⟨k,hk⟩ := ray_balanced_interval hc hC
  have hm : 0 ≤ rayCountingFactor c C E := by unfold rayCountingFactor; positivity
  let A := 120 * 2^k * rayCountingFactor c C E * c^6
  have hA : 0 ≤ A := by unfold A; positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp cone_upper_eventually
  refine ⟨A+1, by positivity, ?_⟩
  filter_upwards [hk, shellSplit_small m hz, eventually_ge_atTop N, eventually_gt_atTop 0]
    with T hkT hsmall hT hT₀
  obtain ⟨Y,hty,hy,hlog,hbal⟩ := hkT
  have hy₀ := hT₀.trans_le hty
  intro d hd hdn _ D hD he s x hi hx hp hs
  have h : ∀ Z : ℕ, Y ≤ Z → ConeRayUpper d Z (2 * Z) := by
    intro Z hZ
    apply hN Z (hT.trans (hty.trans hZ)) _ le_rfl (by omega) d hd
    have hu := hsmall (shellSplit m z T) (Finset.Subset.refl _)
    rw [coneLevel_norm] at hu
    refine (hdn.trans hu).trans (Real.exp_le_exp.mpr ?_)
    exact Real.rpow_le_rpow (Real.log_natCast_nonneg _)
      (Real.log_le_log (by positivity) (Nat.cast_le.mpr (hty.trans hZ))) (by norm_num)
  have hu := ray_dyadic_count h hy₀ hc (by positivity : 0 < 8 * (T:ℝ)) hD he k s x hi hx
    (fun i hi => ⟨hp i hi,hbal _ (hx i hi)⟩) hs
  calc
    _ ≤ (qTotient d:ℝ) * (12 * Real.log Y) * s.card := by gcongr
    _ = 12 * ((qTotient d:ℝ) * Real.log Y * s.card) := by ring
    _ ≤ 12 * (rayCountingFactor c C E * (10 * 2^k * Y * (rayVolume D : ℝ))) := by gcongr
    _ ≤ 12 * (rayCountingFactor c C E * (10 * 2^k * (c^6 * shellX T) * (rayVolume D : ℝ))) := by
      gcongr
    _ = A * shellX T * (rayVolume D : ℝ) := by unfold A; ring
    _ ≤ _ := by gcongr; linarith

end
end Seven
end

-- FiberGrid
section
open Filter NumberField CMGold
open scoped Classical BigOperators
namespace Seven
noncomputable section

local instance : IsPrincipalIdealRing O := seven_pid

def unitRayGroup (m : ℕ) : Subgroup Oˣ := coneE (frozenLevel m) ⊓ (unitScaleHom m).range

theorem unitRayGroup_index {m : ℕ} (hm : 0 < m) : (unitRayGroup m).FiniteIndex := by
  let _ := coneE_finiteIndex _ (frozenLevel_ne m)
  let _ := unitScaleHom_finiteIndex hm
  unfold unitRayGroup
  infer_instance

section Projection

variable {D I : Finset ℕ} (hI : I ⊆ D)

def halfProject (hI : I ⊆ D) (i : I) : HalfRing D →+* ZMod i.val :=
  Pi.evalRingHom _ ((⟨i.val, hI i.property⟩ : D), (0:Fin 3))

def selectedPrime (φ : ∀ p : D, O →+* ZMod p.val) (hI : I ⊆ D) (i : I) : O →+* ZMod i.val :=
  φ ⟨i.val,hI i.property⟩

lemma halfProject_apply (φ : ∀ p : D, O →+* ZMod p.val) (i : I) (x : O) :
    halfProject hI i (splitTuple φ x) = selectedPrime φ hI i x := rfl

theorem halfProject_surjective :
    Function.Surjective (coordinateGroupMap (MonoidHom.id (HalfRing D)ˣ) (halfProject hI)) := by
  intro y
  let f : HalfRing D := fun p =>
    if h : p.1.val ∈ I then (y ⟨p.1.val,h⟩ : ZMod p.1.val) else 1
  have hu : IsUnit f := by
    apply Pi.isUnit_iff.mpr
    intro p
    unfold f
    split
    · exact Units.isUnit _
    · exact isUnit_one
  refine ⟨hu.unit, ?_⟩
  funext i
  apply Units.ext
  change ((if h : i.val ∈ I then ↑(y ⟨i.val,h⟩) else 1) : ZMod i.val) = ↑(y i)
  rw [dite_eq_left i.property]

theorem halfProject_stable (φ : ∀ p : D, O →+* ZMod p.val)
    (m : ℕ) (e : Oˣ) (he : e ∈ unitRayGroup m) :
    ∃ g : (coordinateGroupMap (unitScaleHom m) (selectedPrime φ hI)).range,
      ∀ i, halfProject hI i (splitTuple φ e) =
        (coordinateProjection (unitScaleHom m) (selectedPrime φ hI) i g : ZMod i.val) := by
  obtain ⟨v,hv⟩ := he.2
  rw [← hv]
  exact ⟨(coordinateGroupMap (unitScaleHom m) (selectedPrime φ hI)).rangeRestrict v,
    fun _ => rfl⟩

end Projection

namespace ConeSelection

variable {m T h : ℕ} {z : O} {ε δ c C : ℝ} {S I : Finset ℕ}
    (q : ConeSelection m z ε δ c C T h S)

abbrev modulus := coneLevel (frozenLevel m) q.D

def primary : (HalfRing q.D)ˣ := (splitTuple_unit q.φ (fun p => q.D_prime p p.property)
  (z := z) (fun p => (q.hS p (q.hD p.property)).2.2.2.2)).1.unit

def conjugate : (HalfRing q.D)ˣ := (splitTuple_unit q.φ (fun p => q.D_prime p p.property)
  (z := z) (fun p => (q.hS p (q.hD p.property)).2.2.2.2)).2.unit

def raySet (i : Fin 6) := coneRays q.A (q.hw i).unit q.primary q.conjugate

def hits (i : Fin 6) := q.cell.filter fun x => q.P i x ≠ 0

lemma hits_balanced (i : Fin 6) (x : O) (hx : x ∈ q.hits i) :
    ConeBalanced c C (8 * T) (x + shiftedPosition z q.b₀ i) := by
  refine q.hbal x (Finset.mem_filter.mp hx).1 _ ?_
  rw [add_sub_cancel_left]
  exact q.hpositions i

lemma hits_prime (i : Fin 6) (x : O) (hx : x ∈ q.hits i) :
    Prime (x + shiftedPosition z q.b₀ i) := q.P_prime _ _ (Finset.mem_filter.mp hx).2

theorem hits_on_ray (i : Fin 6) (x : O) (hx : x ∈ q.hits i)
    (hn : nrm q.modulus < nrm (x + shiftedPosition z q.b₀ i)) :
    qModMk q.modulus (x + shiftedPosition z q.b₀ i) ∈ q.raySet i := by
  let b := shiftedPosition z q.b₀ i
  have hd : IsCoprime (x + b) q.modulus := by
    apply (q.hits_prime i x hx).coprime_iff_not_dvd.mpr
    intro hdiv
    have hpos : 0 < nrm q.modulus := Nat.pos_of_ne_zero (nrm_eq_zero.not.mpr q.hd)
    exact (not_le.mpr hn) (Nat.le_of_dvd hpos (by
      obtain ⟨u,hu⟩ := hdiv
      rw [hu,nrm_mul]
      exact dvd_mul_right _ _))
  have hU := (isUnit_qModMk_iff.mpr hd).map q.A.toRingHom
  change IsUnit (q.A _) at hU
  rw [q.hA, Prod.isUnit_iff, Prod.isUnit_iff] at hU
  let t := q.primary⁻¹ * hU.2.1.unit
  have hx' := (Finset.mem_filter.mp hx).2
  rw [P, ite_eq_left (Finset.mem_filter.mp hx).1, latticeWeight_ne_zero] at hx'
  obtain ⟨hh,he⟩ := (coneLattice_mem _ _ _ _).mp hx'.1
  apply (coneRays_mem_iff _ _ _ _ _).mpr
  refine ⟨t,?_⟩
  rw [q.hA]
  apply Prod.ext
  · exact (map_add _ _ _).trans ((congrArg (· + _) hh).trans (zero_add _))
  apply Prod.ext
  · change splitTuple q.φ (x + b) =
      (q.primary : HalfRing q.D) * ((↑q.primary⁻¹ : HalfRing q.D) * (splitTuple q.φ (x + b)))
    rw [← mul_assoc,q.primary.mul_inv,one_mul]
  · change splitTuple q.φ (starO (x+b)) =
      (q.conjugate : HalfRing q.D) * ((↑q.primary⁻¹ : HalfRing q.D) * splitTuple q.φ (x + b))
    apply q.primary.isUnit.mul_left_cancel
    rw [mul_left_comm (q.primary : HalfRing q.D), ← mul_assoc (q.primary : HalfRing q.D),
      q.primary.mul_inv, one_mul]
    change splitTuple q.φ z * splitTuple q.φ (starO (x+b)) =
      splitTuple q.φ (starO z) * splitTuple q.φ (x+b)
    rw [map_add, map_add, map_add]
    unfold b
    linear_combination -he - q.hcross i

variable {n : ℕ} (hl : principalGrid n ≤ spanI q.modulus) (hI : I ⊆ q.D)
    [∀ i : I, Fact i.val.Prime]

def probe (hl : principalGrid n ≤ spanI q.modulus) (hI : I ⊆ q.D) :
    Γ n →+ (∀ i : I, ZMod i.val) where
  toFun x i := halfProject hI i (rayParameter q.A q.primary (Ideal.Quotient.factor hl x))
  map_zero' := by funext i; simp [rayParameter]
  map_add' x y := by funext i; simp [rayParameter,mul_add]

lemma probe_mk (x : O) :
    q.probe hl hI (gridMap n x) = unitResidues (selectedPrime q.φ hI) z x := by
  funext i
  change halfProject hI i (rayParameter q.A q.primary (qModMk q.modulus x)) =
    selectedPrime q.φ hI i x / selectedPrime q.φ hI i z
  rw [rayParameter, q.hA, map_mul]
  let u := Units.map (halfProject hI i).toMonoidHom q.primary
  change (↑u⁻¹ : ZMod i.val) * selectedPrime q.φ hI i x =
    selectedPrime q.φ hI i x / (u : ZMod i.val)
  rw [eq_div_iff u.ne_zero, mul_comm (↑u⁻¹ : ZMod i.val), mul_assoc, u.inv_mul, mul_one]

lemma selectedPrime_ne (i : I) : selectedPrime q.φ hI i z ≠ 0 :=
  (q.primary.isUnit.map (halfProject hI i)).ne_zero

def probeShift (hI : I ⊆ q.D) (i : Fin 6) :=
  unitResidues (selectedPrime q.φ hI) z (shiftedPosition z q.b₀ i)

lemma probe_add (i : Fin 6) (x : O) :
    q.probe hl hI (gridMap n x) + q.probeShift hI i =
      fun j => halfProject hI j (rayParameter q.A q.primary
        (qModMk q.modulus (x + shiftedPosition z q.b₀ i))) := by
  rw [probeShift, ← q.probe_mk hl hI, ← map_add, ← map_add]
  rfl

lemma probe_unit (i : Fin 6) (x : O)
    (hx : qModMk q.modulus (x + shiftedPosition z q.b₀ i) ∈ q.raySet i) :
    q.probe hl hI (gridMap n x) + q.probeShift hI i ∈ fiberUnits (fun j : I => ZMod j.val) := by
  rw [q.probe_add, fiber_units_mem]
  obtain ⟨r,hr⟩ := hx
  intro j
  rw [← hr, rayParameter_value]
  exact (r.isUnit.map _).ne_zero

lemma F_zero_outside (i : Fin 6) (y : Γ n)
    (hy : y ∉ (q.hits i).image (gridMap n)) : q.F n i y = 0 := by
  unfold F liftWeights
  refine Finset.sum_eq_zero fun x hx => ?_
  split
  · next he =>
    by_contra! hn
    exact hy (Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,hn⟩,he⟩)
  · rfl

lemma F_at_hit (hi : Set.InjOn (gridMap n) (↑q.cell : Set O))
    (i : Fin 6) (x : O) (hx : x ∈ q.hits i) : q.F n i (gridMap n x) = 1 := by
  obtain ⟨hx',hn⟩ := Finset.mem_filter.mp hx
  rw [F,lift_at _ _ _ (q.P_support i) x (fun t ht he => hi ht hx' he)]
  exact (q.P_indicator i x).resolve_left hn

lemma probe_support (i : Fin 6)
    (hs : ∀ x ∈ q.hits i, qModMk q.modulus (x + shiftedPosition z q.b₀ i) ∈ q.raySet i)
    (y : Γ n)
    (hy : q.probe hl hI y + q.probeShift hI i ∉ fiberUnits (fun j : I => ZMod j.val)) :
    (q.F n i y : ℂ) = 0 := by
  apply Complex.ofReal_eq_zero.mpr
  apply q.F_zero_outside
  intro h
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
  exact hy (q.probe_unit hl hI i x (hs x hx))

lemma probe_mass [Fintype (Γ n)] (hi : Set.InjOn (gridMap n) (↑q.cell : Set O))
    (i : Fin 6)
    (hs : ∀ x ∈ q.hits i, qModMk q.modulus (x + shiftedPosition z q.b₀ i) ∈ q.raySet i)
    (R : (∀ j : I, ZMod j.val) → ℝ) :
    (∑ y ∈ fiberUnits (fun j : I => ZMod j.val),
      fiberMass (q.probe hl hI) (q.probeShift hI i) (fun a => (q.F n i a : ℂ)) y * R y) =
      ∑ x ∈ q.hits i, R (fun j => halfProject hI j (rayParameter q.A q.primary
        (qModMk q.modulus (x + shiftedPosition z q.b₀ i)))) := by
  simp only [fiberMass, Finset.sum_mul]
  rw [Finset.sum_comm]
  let t := (q.hits i).image (gridMap n)
  have hsub : t ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub (by
    intro y _ hy
    simp [fiberPart, q.F_zero_outside i y hy])]
  unfold t
  have hj : Set.InjOn (gridMap n) (↑(q.hits i) : Set O) := hi.mono (Finset.filter_subset _ _)
  rw [Finset.sum_image hj]
  refine Finset.sum_congr rfl fun x hx => ?_
  simp only [fiberPart,q.F_at_hit hi i x hx,Complex.ofReal_one,apply_ite (‖·‖ : ℂ → ℝ),
    norm_one,norm_zero,ite_pow,one_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq]
  rw [ite_eq_left (q.probe_unit hl hI i x (hs x hx)),q.probe_add]

theorem hits_on_ray_eventually {m : ℕ} {z : O} {ε δ c C : ℝ} (hc : 0 < c) :
    ∀ᶠ T : ℕ in atTop, ∀ h : ℕ, ∀ S, ∀ q : ConeSelection m z ε δ c C T h S,
      ∀ i x, x ∈ q.hits i →
        qModMk q.modulus (x + shiftedPosition z q.b₀ i) ∈ q.raySet i := by
  filter_upwards [shellBudget_small (show 0 < (8*c)^6 / 2 by positivity),
    eventually_ge_atTop 1] with T hT ht
  intro h S q i x hx
  apply q.hits_on_ray i x hx
  have hs : (nrm q.modulus : ℝ) ≤ (8*c)^6 / 2 * T := by
    rw [modulus,coneLevel_norm]
    exact (Nat.cast_le.mpr (splitCost_mono q.hS q.hD)).trans (q.hbudget.trans hT)
  have hbal := q.hits_balanced i x hx
  have hl := nrm_lower_of_le_emb (by positivity : 0 ≤ c * (8 * (T:ℝ))) (fun v => (hbal.2 v).1)
  rw [deg_eq, cone_degree, show c * (8 * (T:ℝ)) = (8*c) * T by ring, mul_pow] at hl
  apply Nat.cast_lt (α:=ℝ) |>.mp
  have ht' : (1:ℝ) ≤ T := by exact_mod_cast ht
  have hp := pow_le_pow_right₀ ht' (by decide : 1 ≤ 6)
  rw [pow_one] at hp
  exact hs.trans_lt (lt_of_lt_of_le (by
    nlinarith only [mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (8*c)^6),
      show 0 < (8*c)^6 * T by positivity]) hl)

end ConeSelection
end
end Seven
end

-- FiberMassBound
section
open Filter NumberField CMGold
open scoped Classical BigOperators
namespace Seven
noncomputable section

namespace ConeSelection

variable {m T h : ℕ} {z : O} {ε δ c C : ℝ} {S I : Finset ℕ}
    (q : ConeSelection m z ε δ c C T h S)

def stableBound (n : ℕ) [Fintype (Γ n)] (W : ℝ) : Prop :=
  (∀ i x, x ∈ q.hits i → qModMk q.modulus (x + shiftedPosition z q.b₀ i) ∈ q.raySet i) ∧
  ∀ [Fintype (QMod q.modulus)ˣ] [Fintype (HalfRing q.D)ˣ] (i : Fin 6)
    (D : Set (QMod q.modulus)), (∀ a ∈ D, IsUnit a) →
    (∀ e ∈ unitRayGroup m, ∀ a, a * qModMk q.modulus e ∈ D ↔ a ∈ D) →
    (((q.hits i).filter (fun x => qModMk q.modulus (x + shiftedPosition z q.b₀ i) ∈ D)).card : ℝ)
      ≤ (W * totalMass (q.F n) / Fintype.card (HalfRing q.D)ˣ) * rayVolume D

lemma ray_cost [Fintype (QMod q.modulus)ˣ] [Fintype (HalfRing q.D)ˣ] :
    (qTotient q.modulus : ℝ) * Real.log (shellX T : ℝ) =
      coneCost (frozenLevel m) q.D (shellX T) * Fintype.card (HalfRing q.D)ˣ := by
  let _ : Finite (O ⧸ frozenLevel m) :=
    (Ideal.absNorm_ne_zero_iff _).mp (absNorm_pos (frozenLevel_ne m)).ne'
  let _ : Fintype (O ⧸ frozenLevel m)ˣ := Fintype.ofFinite _
  rw [coneCRT_card q.A q.hd, coneCost, Nat.card_eq_fintype_card,
    ← Nat.cast_pow, ← halfRing_units_card q.D q.D_prime, Nat.card_eq_fintype_card,
    Nat.cast_mul, Nat.cast_pow]
  ring

theorem shell_le_mass (he : 0 < ε) (he' : ε ≤ 1/1000)
    (hd : 0 < δ) (hh : 4*δ*T ≤ h) (n : ℕ) [Fintype (Γ n)] :
    (shellX T : ℝ) ≤ (2/δ)^6 * q.price * totalMass (q.F n) := by
  have hl : 6 * (1 - 2 * ε) * (h:ℝ)^6 ≤ (1 + ε) * q.price * totalMass (q.F n) := by
    rw [F_mass, price, ← mul_assoc]
    exact q.hmass
  have hh₀ : (h:ℝ)^6 ≤ q.price * totalMass (q.F n) := by
    apply le_of_mul_le_mul_left _ (show 0 < 1 + ε by positivity)
    rw [← mul_assoc (1+ε) q.price]
    refine le_trans ?_ hl
    exact mul_le_mul_of_nonneg_right (by linarith only [he']) (by positivity)
  have hm : 8*(T:ℝ) ≤ 2/δ*h := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hd]
    linarith only [hh]
  rw [shellX, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
  exact (pow_le_pow_left₀ (by positivity) hm 6).trans
    (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hh₀ (by positivity))

theorem stableBound_eventually {m : ℕ} {z : O} {ε δ c C : ℝ}
    (hm : 0 < m) (hz : z ≠ 0) (he : 0 < ε) (he' : ε ≤ 1/1000) (hd : 0 < δ)
    (hc : 0 < c) (hC : 0 < C) :
    ∃ W : ℝ, 0 < W ∧ ∀ᶠ T : ℕ in atTop,
      ∀ (q : ConeSelection m z ε δ c C T (gridSide δ T) (shellSplit m z T))
        (n : ℕ) [Fintype (Γ n)], q.stableBound n W := by
  let _ := unitRayGroup_index hm
  let _ : Fintype (Oˣ ⧸ unitRayGroup m) := Fintype.ofFinite _
  obtain ⟨A,hA,h⟩ := ray_balanced_uniform (ι:=O) (m:=m) hz hc hC (unitRayGroup m)
  have hzeta := dedekindZeta_residue_pos K
  let W := A * (2/δ)^6 * dedekindZeta_residue K
  refine ⟨W, by unfold W; positivity, ?_⟩
  filter_upwards [h, hits_on_ray_eventually (m:=m) (z:=z) (ε:=ε) (δ:=δ) (C:=C) hc,
    gridSide_bounds hd, eventually_gt_atTop 0] with T hu hr hh ht
  intro q n _
  refine ⟨hr _ _ q, ?_⟩
  intro _ _ i D hD heD
  let b := shiftedPosition z q.b₀ i
  let s := (q.hits i).filter fun x => qModMk q.modulus (x+b) ∈ D
  have hs : s ⊆ q.hits i := Finset.filter_subset _ _
  have hn : (nrm q.modulus:ℝ) ≤ (splitCost m (shellSplit m z T):ℝ) := by
    rw [modulus,coneLevel_norm]
    exact Nat.cast_le.mpr (splitCost_mono q.hS q.hD)
  have hb := hu _ q.hd hn D hD heD s (fun x => x+b)
    (fun _ _ _ _ h => add_right_cancel h)
    (fun x hx => q.hits_balanced i x (hs hx))
    (fun x hx => q.hits_prime i x (hs hx))
    (fun _ hx => (Finset.mem_filter.mp hx).2)
  have hshell := q.shell_le_mass he he' hd hh.2.1 n
  rw [q.ray_cost] at hb
  let price := coneCost (frozenLevel m) q.D (shellX T)
  have hp : 0 < price := pos_of_mul_pos_right (q.price_pos ht) hzeta.le
  apply le_of_mul_le_mul_left _ (show 0 < price * (Fintype.card (HalfRing q.D)ˣ : ℝ) by positivity)
  refine hb.trans ?_
  calc
    _ ≤ A * ((2/δ)^6 * q.price * totalMass (q.F n)) * (rayVolume D : ℝ) := by gcongr
    _ = _ := by
      have hcard : (Fintype.card (HalfRing q.D)ˣ : ℝ) ≠ 0 := by positivity
      unfold W price ConeSelection.price
      field_simp

variable {n : ℕ} [Fintype (Γ n)] (hl : principalGrid n ≤ spanI q.modulus)
    (hI : I ⊆ q.D) [∀ i : I, Fact i.val.Prime]

set_option maxHeartbeats 700000 in
theorem probe_return
    (hi : Set.InjOn (gridMap n) (↑q.cell : Set O)) (i : Fin 6)
    {W : ℝ} (hW : 0 ≤ W) (hst : q.stableBound n W)
    {G : Type*} [CommGroup G] [Fintype G]
    (π : ∀ j : I, G →* (ZMod j.val)ˣ)
    (hstable : ∀ e ∈ unitRayGroup m, ∃ g : G, ∀ j : I,
      halfProject hI j (splitTuple q.φ e) = (π j g : ZMod j.val))
    (d : ∀ j : I, ZMod j.val) (hd : ∀ j, d j ≠ 0)
    {B : ℝ} (hB : 0 < B) (hcard : ∀ j, B ≤ (Nat.card (π j).range : ℝ)) :
    (∑ y ∈ fiberUnits (fun j : I => ZMod j.val),
      fiberMass (q.probe hl hI) (q.probeShift hI i) (fun a => (q.F n i a : ℂ)) y *
        fiberReturn (fiberUnitLabel π d) (fiberUnits (fun j : I => ZMod j.val)) y) ≤
      W * totalMass (q.F n) * (Real.exp (-residueH (fun j : I => ZMod j.val) / 2) + 2 / B) := by
  let _ := fintypeQMod q.hd
  let _ : Fintype (QMod q.modulus)ˣ := Fintype.ofFinite _
  let _ : ∀ p : q.D, NeZero p.val := fun p => ⟨(q.D_prime _ p.property).ne_zero⟩
  let _ : Fintype (HalfRing q.D)ˣ := Fintype.ofFinite _
  have hS : 0 ≤ totalMass (q.F n) :=
    le_trans (Finset.sum_nonneg fun _ _ => sq_nonneg _) (binary_mass _ (q.F_indicator hi) i)
  rw [q.probe_mass hl hI hi i (hst.1 i)]
  refine (ray_return_bound π d q.A (q.hw i).unit q.primary q.conjugate
    (splitTuple q.φ) q.hA (E := unitRayGroup m) inf_le_left (halfProject hI)
    (halfProject_surjective hI) hstable hd hB hcard (q.hits i)
    (fun x => qModMk q.modulus (x + shiftedPosition z q.b₀ i)) (hst.1 i)
    (V := W * totalMass (q.F n) / Fintype.card (HalfRing q.D)ˣ) (by positivity)
    (hst.2 i)).trans_eq ?_
  rw [div_mul_cancel₀ _ (by positivity)]

end ConeSelection
end
end Seven
end

-- FiberAux
section
open Filter NumberField CMGold
open scoped Classical BigOperators
namespace Seven
noncomputable section

theorem unitScale_infinite {m : ℕ} (hm : 0 < m) :
    ¬IsOfFinOrder (unitScale m (1,0)) := by
  intro hf
  obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp hf
  let g : Multiplicative (ℤ × ℤ) := Multiplicative.ofAdd (1,0)
  change unitScaleHom m g ^ n = 1 at he
  rw [← map_pow, ← unitScale_zero m] at he
  have hh : (g ^ n).toAdd = (0:ℤ × ℤ) := unitScale_injective hm he
  have h := congrArg Prod.fst hh
  simp [g] at h
  omega

/-- The order cutoff works with every reduction, including one selected
at a later stage by the covering argument. -/
theorem reduction_gt_order {F : Type*} [Field F] [NumberField F]
    {N p : ℕ} (hp : p.Prime) (φ : 𝓞 F →+* ZMod p)
    {u : (𝓞 F)ˣ} (hu : ¬IsOfFinOrder u) (hcut : unitOrderCutoff u N < p) :
    N < orderOf (Units.map φ.toMonoidHom u) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let n := orderOf (Units.map φ.toMonoidHom u)
  have hn : 0 < n := (isOfFinOrder_of_finite (Units.map φ.toMonoidHom u)).orderOf_pos
  by_contra! hnN
  have hnm : n ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hn,hnN⟩
  let x := ((u ^ n : (𝓞 F)ˣ) : 𝓞 F) - 1
  have hx : x ≠ 0 := by
    intro h
    exact hu (isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,Units.ext (sub_eq_zero.mp h)⟩)
  have hv : Units.map φ.toMonoidHom (u ^ n) = 1 := by
    rw [map_pow]
    exact pow_orderOf_eq_one (Units.map φ.toMonoidHom u)
  have hzero : φ x = 0 := by
    unfold x
    rw [map_sub, map_one, sub_eq_zero]
    exact congrArg Units.val hv
  have hle : Ideal.span {x} ≤ RingHom.ker φ :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hzero)
  have hd := hle (Ideal.absNorm_mem (Ideal.span {x}))
  rw [RingHom.mem_ker,map_natCast,ZMod.natCast_eq_zero_iff] at hd
  have hpos : 0 < Ideal.absNorm (Ideal.span {x}) :=
    Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
      (Ideal.span_singleton_eq_bot.not.mpr hx))
  have hmax : Ideal.absNorm (Ideal.span {x}) ≤ unitOrderCutoff u N :=
    Finset.single_le_sum (f := fun i : ℕ => Ideal.absNorm (Ideal.span {((u ^ i : (𝓞 F)ˣ) : 𝓞 F) - 1}))
      (fun _ _ => Nat.zero_le _) hnm
  exact not_le.mpr hcut ((Nat.le_of_dvd hpos hd).trans hmax)

structure FiberAux (m N : ℕ) (z : O) (B : ℝ) (D : Finset ℕ) : Prop where
  prime : ∀ p ∈ D, p.Prime
  progress : ∀ p ∈ D, p ≡ 1 [MOD 7]
  level : ∀ p ∈ D, shellSplitBase m z < p
  cutoff : ∀ p ∈ D, unitOrderCutoff (unitScale m (1,0)) N < p
  weight : B ≤ ∑ p ∈ D, 1 / ((p:ℝ) - 1)

theorem two_fiber_aux (m N : ℕ) (z : O) (B : ℝ) :
    ∃ D₁ D₂ : Finset ℕ, FiberAux m N z B D₁ ∧ FiberAux m N z B D₂ ∧ Disjoint D₁ D₂ := by
  have h (L : ℕ) : ∃ D, FiberAux m N z B D ∧ ∀ p ∈ D, L < p := by
    let A := shellSplitBase m z
    let M := unitOrderCutoff (unitScale m (1,0)) N
    obtain ⟨D,hD,hB⟩ := exists_prime_ap_reciprocal (by decide : Nat.Coprime 1 7) (A + M + L) B
    refine ⟨D, ⟨fun p hp => (hD p hp).1, fun p hp => (hD p hp).2.1, ?_, ?_, hB.le⟩, ?_⟩
    · exact fun p hp => lt_of_le_of_lt ((Nat.le_add_right A M).trans (Nat.le_add_right _ L))
        (hD p hp).2.2
    · exact fun p hp => lt_of_le_of_lt ((Nat.le_add_left M A).trans (Nat.le_add_right _ L))
        (hD p hp).2.2
    · exact fun p hp => lt_of_le_of_lt (Nat.le_add_left L _) (hD p hp).2.2
  obtain ⟨D₁,h₁,_⟩ := h 0
  obtain ⟨D₂,h₂,hd⟩ := h (D₁.sup id)
  refine ⟨D₁,D₂,h₁,h₂,Finset.disjoint_left.mpr fun p hp hp' => ?_⟩
  exact (not_le.mpr (hd p hp')) (Finset.le_sup (f := id) hp)

theorem one_of_two_aux {m N : ℕ} {z : O} {B : ℝ} {D₁ D₂ : Finset ℕ}
    (h₁ : FiberAux m N z B D₁) (h₂ : FiberAux m N z B D₂) (hd : Disjoint D₁ D₂) :
    ∀ᶠ T : ℕ in atTop, ∀ D ⊆ shellSplit m z T, (shellSplit m z T).card ≤ D.card + 1 →
      D₁ ⊆ D ∨ D₂ ⊆ D := by
  have h {I} (hi : FiberAux m N z B I) :
      ∀ᶠ T : ℕ in atTop, I ⊆ shellSplit m z T := by
    filter_upwards [(splitScale_atTop.comp shellY_tendsto).eventually
      (eventually_ge_atTop (↑(I.sup id) : ℝ))] with T hT
    intro p hp
    have hh : (↑(I.sup id) : ℝ) ≤ splitScale (shellY T) := hT
    exact Finset.mem_filter.mpr ⟨(mem_splitRange ((Nat.cast_nonneg _).trans hh)).mpr
      ⟨hi.prime p hp, hi.progress p hp, (Nat.cast_le.mpr
        (show p ≤ I.sup id from Finset.le_sup (f := id) hp)).trans hh⟩, hi.level p hp⟩
  filter_upwards [h h₁,h h₂] with T h₁' h₂'
  intro D hD hc
  by_contra! hn
  obtain ⟨p,hp,hp'⟩ := Finset.not_subset.mp hn.1
  obtain ⟨q,hq,hq'⟩ := Finset.not_subset.mp hn.2
  have hle : (shellSplit m z T \ D).card ≤ 1 := by
    rw [Finset.card_sdiff_of_subset hD]; omega
  have he := Finset.card_le_one.mp hle p (Finset.mem_sdiff.mpr ⟨h₁' hp,hp'⟩)
    q (Finset.mem_sdiff.mpr ⟨h₂' hq,hq'⟩)
  exact Finset.disjoint_left.mp hd hp (he ▸ hq)

end
end Seven
end

-- FiberPhysical
section
open Filter NumberField CMGold
open scoped Classical BigOperators
namespace Seven
noncomputable section

namespace ConeSelection

variable {m T h : ℕ} {z : O} {ε δ c C : ℝ} {S I : Finset ℕ}
    (q : ConeSelection m z ε δ c C T h S)
    {n : ℕ} [Fintype (Γ n)] (hl : principalGrid n ≤ spanI q.modulus)
    (hI : I ⊆ q.D) [∀ i : I, Fact i.val.Prime]

def unitProbeEvent (q : ConeSelection m z ε δ c C T h S) (hI : I ⊆ q.D)
    (n : ℕ) [Fintype (Γ n)] (d : O) (M : ℕ) (τ : ℝ) :=
  fiberTableEvent (unitSquare m T) (unitQ (gridMap n) m (z*d))
    (unitQ (unitResidues (selectedPrime q.φ hI) z) m (z*d)) M (τ * (unitSquare m T).card)

include hl in
set_option maxHeartbeats 1000000 in
theorem grid_small (hm : 0 < m)
    (hi : Set.InjOn (gridMap n) (↑q.cell : Set O))
    {W : ℝ} (hW : 0 ≤ W) (hst : q.stableBound n W)
    {a ε₀ K₀ v ρ B : ℝ} {M N : ℕ} (p : FiberParameters a W ε₀ K₀ v ρ B M)
    (hN : B ≤ (N:ℝ)) (haux : FiberAux m N z B I)
    (hsmall : (M : ℝ) * (ρ + fiberBoxError (∀ i : I, (ZMod i.val)ˣ)
        (unitRadius m T + 1) (unitRadius m T + 1)) ≤ 1 / 2)
    (r : Fin 6 → O) (i j k : Fin 6) (hd : IsUnit (r j - r i)) {t : ℝ} (ht : 0 ≤ t)
    (htail : fiberWeight (fun y => (q.F n k y : ℂ))
      (q.unitProbeEvent hI n (r j - r i) M (4*v*t)) ≤
        W * totalMass (q.F n) / (v * Real.sqrt v)) :
    fiberWeight (fun y => (q.F n k y : ℂ))
      (fiberEvent (edgeLabels (gridMap n) z r (unitPoolEquiv hm T) i j) (a*t)) ≤
        ε₀ * totalMass (q.F n) := by
  let φ := selectedPrime q.φ hI
  let σ := coordinateGroupMap (unitScaleHom m) φ
  let π := coordinateProjection (unitScaleHom m) φ
  let F (i : I) := ZMod i.val
  let d := r j - r i
  let d' (l : I) : F l := φ l d
  let L := unitRadius m T + 1
  let u := unitIndicesEquiv (unitRadius m T)
  let x := unitQ (gridMap n) m (z*d)
  let y := unitQ (unitResidues φ z) m (z*d)
  let l (w : Fin L × Fin L) := x (u w)
  let P (y : Γ n) := (q.F n k y : ℂ)
  let R := q.probe hl hI
  let _ : Fintype σ.range := Fintype.ofFinite _
  have hcard : (Fintype.card σ.range : ℝ) ≤ Fintype.card (∀ i, (F i)ˣ) := by
    exact_mod_cast Fintype.card_le_of_injective (fun x : σ.range => x.val) Subtype.val_injective
  have hS : 0 ≤ totalMass (q.F n) :=
    le_trans (Finset.sum_nonneg fun _ _ => sq_nonneg _) (binary_mass _ (q.F_indicator hi) k)
  have horder (i : I) : N < orderOf (Units.map (φ i).toMonoidHom (unitScale m (1,0))) :=
    reduction_gt_order (haux.prime _ i.property) (φ i) (unitScale_infinite hm)
      (haux.cutoff _ i.property)
  have hB (i : I) : B ≤ (Nat.card (π i).range : ℝ) :=
    hN.trans (coordinateProjection_card (unitScaleHom m) φ
      (Multiplicative.ofAdd (1,0)) horder i)
  have hweight : B ≤ residueH F := haux.weight.trans_eq (prime_coordinate_height I).symm
  have hbox : (M:ℝ) * (ρ + fiberBoxError σ.range L L) ≤ 1/2 := by
    refine le_trans ?_ hsmall
    unfold fiberBoxError
    gcongr
  have hcompare := fiber_box_from_lattice R (fiberUnitLabel π d') σ.rangeRestrict
    σ.rangeRestrict_surjective 1 L L l (by
      intro w
      rw [one_mul]
      change q.probe hl hI (gridMap n _) = _
      rw [q.probe_mk]
      exact unitResidues_unit φ (q.selectedPrime_ne hI) d m _)
  have hbad : ∀ ξ, fiberExceptional R l M (a*t) ξ →
      ξ ∈ q.unitProbeEvent hI n d M (4*v*t) := by
    intro ξ hξ
    obtain ⟨row,hr,hh⟩ := fiber_exceptional_table (s:=unitSquare m T) u R x y
      (fun _ _ => q.probe_mk hl hI _) p.order hξ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,row,hr,(p.row_threshold _ ht).trans hh⟩
  have hret := q.probe_return hl hI hi k hW hst π
    (halfProject_stable hI q.φ m) d' (fun l => (hd.map (φ l)).ne_zero) p.auxiliary hB
  refine p.small hW hS hweight htail ?_
  refine (fiber_transfer_amplify R (q.probeShift hI k) P (fiberUnits F)
    (q.probe_support hl hI k (hst.1 k)) (fiberUnitLabel π d') l p.pos.le p.size
    (fiber_box_error_nonneg σ.range L L) hcompare M p.order hbox (fiberEvent l (a*t))
    _ (fun _ hξ => (Finset.mem_filter.mp hξ).2) hbad).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hret (Nat.cast_nonneg _))

end ConeSelection
end
end Seven
end

-- ScaleGrid
section
open NumberField CMGold Filter
open scoped BigOperators Classical
namespace Seven
noncomputable section

def scaleT (t : ℝ) := ⌊Real.exp (t^100)⌋₊

theorem scaleT_atTop : Tendsto scaleT atTop atTop :=
  tendsto_nat_floor_atTop.comp
    (Real.tendsto_exp_atTop.comp (tendsto_pow_atTop (by decide : 100 ≠ 0)))

theorem scaleT_log :
    ∀ᶠ t : ℝ in atTop, 0 < scaleT t ∧
      t ^ 100 / 2 ≤ Real.log (scaleT t : ℝ) ∧ Real.log (scaleT t : ℝ) ≤ t ^ 100 := by
  filter_upwards [scaleT_atTop.eventually (eventually_gt_atTop 0),
    (tendsto_pow_atTop (by decide : 100 ≠ 0)).eventually
      (eventually_ge_atTop (2 * Real.log 2))] with t ht hl
  have hpos : (0 : ℝ) < scaleT t := by exact_mod_cast ht
  have hge : (1 : ℝ) ≤ scaleT t := by exact_mod_cast ht
  have hsmall : (scaleT t : ℝ) ≤ Real.exp (t ^ 100) := Nat.floor_le (Real.exp_pos _).le
  have hbig : Real.exp (t ^ 100) ≤ 2 * (scaleT t : ℝ) :=
    (Nat.lt_floor_add_one _).le.trans (by change (scaleT t : ℝ) + 1 ≤ _; linarith)
  have hlog := Real.log_le_log (Real.exp_pos _) hbig
  rw [Real.log_exp, Real.log_mul (by norm_num) hpos.ne'] at hlog
  exact ⟨ht, by linarith, (Real.log_le_iff_le_exp hpos).mpr hsmall⟩

theorem scaleT_shell_logs :
    ∀ᶠ t : ℝ in atTop,
      3 * t ^ 100 ≤ Real.log (shellX (scaleT t) : ℝ) ∧
      Real.log (shellX (scaleT t) : ℝ) ≤ 12 * t ^ 100 ∧
      Real.sqrt (Real.log t) ≤ Real.sqrt (Real.log (Real.log (shellY (scaleT t) : ℝ))) ∧
      Real.sqrt (Real.log (Real.log (shellY (scaleT t) : ℝ))) ≤ 20 * Real.sqrt (Real.log t) := by
  filter_upwards [scaleT_log, eventually_ge_atTop (12 : ℝ),
    (tendsto_pow_atTop (by decide : 100 ≠ 0)).eventually
      (eventually_ge_atTop (Real.log 8))] with t ht h₁ h₂
  have ht0 : 0 < t := by linarith
  have hp : (scaleT t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.1.ne'
  have hx : Real.log (shellX (scaleT t) : ℝ) =
      6 * (Real.log 8 + Real.log (scaleT t : ℝ)) := by
    simp only [shellX, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, Real.log_pow,
      Real.log_mul (by norm_num : (8:ℝ) ≠ 0) hp]
  have hy : Real.log (shellY (scaleT t) : ℝ) =
      6 * (Real.log 7 + Real.log (scaleT t : ℝ)) := by
    simp only [shellY, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, Real.log_pow,
      Real.log_mul (by norm_num : (7:ℝ) ≠ 0) hp]
  obtain ⟨_, h₃, h₄⟩ := ht
  have h₅ : 0 ≤ Real.log 7 := Real.log_nonneg (by norm_num)
  have h₆ : Real.log 7 ≤ Real.log 8 := Real.log_le_log (by norm_num) (by norm_num)
  have h₇ : t ≤ t ^ 100 := by
    simpa using pow_le_pow_right₀ (by linarith : 1 ≤ t) (by decide : 1 ≤ 100)
  have h₈ : t ≤ Real.log (shellY (scaleT t) : ℝ) := by linarith
  have h₉ : Real.log (shellY (scaleT t) : ℝ) ≤ t ^ 101 := by
    rw [show 101 = 100 + 1 by decide, pow_succ]
    have h₁₀ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ t ^ 100)
    linarith
  refine ⟨by linarith, by linarith, Real.sqrt_le_sqrt (Real.log_le_log ht0 h₈), ?_⟩
  have hl := Real.log_le_log (ht0.trans_le h₈) h₉
  rw [Real.log_pow, Nat.cast_ofNat] at hl
  have hlog : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt hlog]
  linarith

theorem scaleT_card {m : ℕ} (hm : 0 < m) :
    ∀ᶠ t : ℝ in atTop,
      t^100 / (2 * unitIndexCost m) ≤ Real.sqrt (unitSquare m (scaleT t)).card ∧
      Real.sqrt (unitSquare m (scaleT t)).card ≤ 2 * t^100 / unitIndexCost m ∧
      ((unitSquare₂ m (scaleT t)).card : ℝ) ≤ 16 * (t^100 / unitIndexCost m)^2 ∧
      ∀ u ∈ unitSquare₂ m (scaleT t), cubicHeight (unitScale m u) ≤ Real.exp (t^100) := by
  filter_upwards [scaleT_log, (tendsto_pow_atTop (by decide : 100 ≠ 0)).eventually
    (eventually_ge_atTop (unitIndexCost m))] with t ht hlarge
  obtain ⟨_, hl, hu⟩ := ht
  have hc := unitIndexCost_pos hm
  have ha := Real.log_natCast_nonneg (scaleT t)
  obtain ⟨h₁, h₂⟩ := unitSquare_size hm (scaleT t)
  have hle : Real.log (scaleT t : ℝ) / unitIndexCost m + 1 ≤ 2 * t^100 / unitIndexCost m := by
    rw [← div_self hc.ne', ← add_div, div_le_div_iff_of_pos_right hc]
    linarith
  refine ⟨?_, ?_, ?_, fun u hi => (unitSquare₂_height hm hi).trans ?_⟩
  · have hh := Real.sqrt_le_sqrt h₁
    rw [Real.sqrt_sq (by positivity)] at hh
    rw [show t^100 / (2 * unitIndexCost m) = t^100 / 2 / unitIndexCost m by ring]
    exact (div_le_div_of_nonneg_right hl hc.le).trans hh
  · have hh := Real.sqrt_le_sqrt h₂
    rw [Real.sqrt_sq (by positivity)] at hh
    exact hh.trans hle
  · have he : ((unitSquare₂ m (scaleT t)).card : ℝ) ≤ 4 * (unitSquare m (scaleT t)).card :=
      by exact_mod_cast unitSquare₂_card _ _
    exact (he.trans (mul_le_mul_of_nonneg_left
      (h₂.trans (pow_le_pow_left₀ (by positivity) hle 2)) (by norm_num))).trans_eq (by ring)
  · apply Real.exp_le_exp.mpr
    linarith
def frozenDensityFactor (m : ℕ) : ℝ :=
  ((frozenLevel m).absNorm : ℝ) /
    (dedekindZeta_residue K * Nat.card (O ⧸ frozenLevel m)ˣ)

lemma frozenDensityFactor_pos (m : ℕ) : 0 < frozenDensityFactor m := by
  let _ : Finite (O ⧸ frozenLevel m) :=
    (Ideal.absNorm_ne_zero_iff _).mp (absNorm_pos (frozenLevel_ne m)).ne'
  exact div_pos (Nat.cast_pos.mpr (absNorm_pos (frozenLevel_ne m)))
    (mul_pos (dedekindZeta_residue_pos K) (Nat.cast_pos.mpr Nat.card_pos))

theorem ConeSelection.density_eq {m T h : ℕ} {z : O} {ε δ c C : ℝ} {S : Finset ℕ}
    (q : ConeSelection m z ε δ c C T h S) :
    q.density = frozenDensityFactor m / (splitEta q.D * Real.log (shellX T : ℝ)) := by
  have hb : (splitB q.D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (splitB_pos q.D_prime).ne'
  rw [ConeSelection.density, ConeSelection.price, coneCost_split _ q.D_prime, frozenDensityFactor]
  rw [show dedekindZeta_residue K *
      ((Nat.card (O ⧸ frozenLevel m)ˣ : ℝ) * (splitB q.D * splitEta q.D) *
        Real.log (shellX T : ℝ)) =
      (dedekindZeta_residue K * Nat.card (O ⧸ frozenLevel m)ˣ *
        (splitEta q.D * Real.log (shellX T : ℝ))) * splitB q.D by ring,
    mul_div_mul_right _ _ hb]
  ring

private lemma density_numeric {L W X A E c C H : ℝ}
    (hL : 0 < L) (hW : 0 ≤ W) (hA : 0 < A) (hE : 0 < E)
    (hc : 0 < c) (hC : 0 < C)
    (hx : 3 * L ≤ X) (hx' : X ≤ 12 * L)
    (hh : W ≤ H) (hh' : H ≤ 20 * W)
    (hlo : c ≤ E * H) (hhi : E * H ≤ C) :
    A / (12 * C) * W ≤ A / (E * X) * L ∧
      A / (E * X) * L ≤ (20 * A / (3 * c)) * W := by
  have hX : 0 < X := by linarith
  have h₁ : E * W ≤ C := (mul_le_mul_of_nonneg_left hh hE.le).trans hhi
  have h₂ : c ≤ E * (20 * W) := hlo.trans (mul_le_mul_of_nonneg_left hh' hE.le)
  constructor
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ = A * (E * W * X) := by ring
      _ ≤ A * (C * (12 * L)) := mul_le_mul_of_nonneg_left
        (mul_le_mul h₁ hx' hX.le hC.le) hA.le
      _ = _ := by ring
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ = A * (c * (3 * L)) := by ring
      _ ≤ A * (E * (20 * W) * X) := mul_le_mul_of_nonneg_left
        (mul_le_mul h₂ hx (by positivity) (by positivity)) hA.le
      _ = _ := by ring

theorem scaleT_density (m : ℕ) {z : O} (hz : z ≠ 0) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ t : ℝ in atTop,
      ∀ {h : ℕ} {ε δ c C : ℝ}
        (q : ConeSelection m z ε δ c C (scaleT t) h (shellSplit m z (scaleT t))),
      a * Real.sqrt (Real.log t) ≤ q.density * t^100 ∧
      q.density * t^100 ≤ b * Real.sqrt (Real.log t) := by
  obtain ⟨a, b, ha, hb, hs⟩ := shellSplit_bounds m hz
  have hf := frozenDensityFactor_pos m
  refine ⟨frozenDensityFactor m / (12 * b), 20 * frozenDensityFactor m / (3 * a),
    by positivity, by positivity, ?_⟩
  filter_upwards [scaleT_atTop.eventually hs, scaleT_shell_logs, eventually_gt_atTop 0]
    with t ht hlog hpos h ε δ c C q
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hlog
  obtain ⟨_, h₅, h₆⟩ := ht.2.2 q.D q.hD q.hcard
  rw [q.density_eq]
  exact density_numeric (by positivity) (Real.sqrt_nonneg _) hf (splitEta_pos q.D_prime)
    ha hb h₁ h₂ h₃ h₄ h₅ h₆

theorem scaleT_unit_grid {m : ℕ} (hm : 0 < m) {z : O} (hz : z ≠ 0) {ε : ℝ}
    (he : 0 < ε) (he' : ε ≤ 1 / 1000) :
    ∃ δ c C : ℝ, 0 < δ ∧ 0 < c ∧ 0 < C ∧ ∀ᶠ t : ℝ in atTop,
      ∃ q : ConeSelection m z ε δ c C (scaleT t) (gridSide δ (scaleT t))
        (shellSplit m z (scaleT t)), Nonempty (UnitGridChoice q) := by
  obtain ⟨δ, c, C, hd, hc, hC, h⟩ := unit_grid_selection hm hz he he'
  exact ⟨δ, c, C, hd, hc, hC, scaleT_atTop.eventually h⟩


end
end Seven
end

-- FiberUniform
section
open Filter NumberField CMGold
open scoped Classical BigOperators
namespace Seven
noncomputable section
namespace ConeSelection

variable {m T h : ℕ} {z : O} {ε δ c C : ℝ} {S I : Finset ℕ}
    (q : ConeSelection m z ε δ c C T h S)
    {n : ℕ} [Fintype (Γ n)]

def tableEvent (n : ℕ) [Fintype (Γ n)] (d : O) (m T : ℕ)
    {α : Type} (s : Finset α) (u : α → ℤ × ℤ → ℂ) (τ : ℝ) : Finset (AddChar (Γ n) ℂ) :=
  Finset.univ.filter fun ξ => ∃ r ∈ s, τ * (unitSquare m T).card ≤
    ‖∑ w ∈ unitSquare m T, u r w * ξ (unitQ (gridMap n) m d w)‖

def direction (i j : Fin 6) := positions realPeriod j - positions realPeriod i

/-- All events for a fixed modulus are tested against the actual six functions
on the grid. The constant and lower cutoff are independent of row count and size. -/
def tableBound (n : ℕ) [Fintype (Γ n)] (W K₀ ℓ t : ℝ) (R : ℕ) (A : ℝ) : Prop :=
  ∀ v : ℝ, K₀ ≤ v → v ≤ ℓ^2 * Real.sqrt ℓ →
  ∀ i j : Fin 6, i ≠ j → ∀ k : Fin 6, ∀ {α : Type} (s : Finset α) (u : α → ℤ × ℤ → ℂ),
    s.card ≤ R → (∀ r ∈ s, ∀ w ∈ unitSquare m T, ‖u r w‖ ≤ A) →
    (∀ r ∈ s, ∑ w ∈ unitSquare m T, ‖u r w‖^2 ≤ 3 * (unitSquare m T).card / 2) →
    fiberWeight (fun y => (q.F n k y : ℂ)) (tableEvent n (z*direction i j) m T s u (4*v*t)) ≤
      W * totalMass (q.F n) / (v * Real.sqrt v)

theorem table_singleton (hm : 0 < m) (i j : Fin 6) (τ : ℝ) :
    tableEvent n (z*direction i j) m T ({()} : Finset Unit) (fun _ _ => 1) τ =
      fiberEvent (edgeLabels (gridMap n) z (positions realPeriod) (unitPoolEquiv hm T) i j) τ := by
  let e := unitIndicesEquiv (unitRadius m T)
  have hp : 0 < ((unitSquare m T).card:ℝ) := by rw [unitSquare_card]; positivity
  ext ξ
  simp only [tableEvent,fiberEvent,Finset.mem_filter,Finset.mem_singleton,
    Finset.mem_univ,true_and,exists_const,one_mul,unit_edge_labels, fiberMultiplier,
    Fintype.expect_eq_sum_div_card]
  change _ ↔ τ ≤ ‖(∑ w, ξ (unitQ (gridMap n) m (z * direction i j) (e w))) /
    (Fintype.card (Fin (unitRadius m T + 1) × Fin (unitRadius m T + 1)) : ℂ)‖
  rw [show (∑ w, ξ (unitQ (gridMap n) m (z * direction i j) (e w))) =
      ∑ w ∈ unitSquare m T, ξ (unitQ (gridMap n) m (z * direction i j) w) from
      fiber_sum_reindex (s := unitSquare m T) e (fun w => ξ (unitQ (gridMap n) m (z*direction i j) w))]
  rw [(Fintype.card_congr e).trans (Fintype.card_coe (unitSquare m T)), norm_div,Complex.norm_natCast,
    le_div_iff₀ hp]

variable {W W' K₀ ℓ t A : ℝ} {R : ℕ}

theorem stableBound.mono {q : ConeSelection m z ε δ c C T h S}
    (h : q.stableBound n W) (hS : 0 ≤ totalMass (q.F n)) (hw : W ≤ W') :
    q.stableBound n W' := by
  refine ⟨h.1, ?_⟩
  intro _ _ i D hD he
  exact (h.2 i D hD he).trans (by gcongr)

theorem tableBound.edge {q : ConeSelection m z ε δ c C T h S}
    (h : q.tableBound n W K₀ ℓ t R A) (hm : 0 < m) (hR : 1 ≤ R) (hA : 1 ≤ A)
    {v : ℝ} (hv : K₀ ≤ v) (hv' : v ≤ ℓ^2 * Real.sqrt ℓ)
    (i j : Fin 6) (hij : i ≠ j) (k : Fin 6) :
    fiberWeight (fun y => (q.F n k y : ℂ))
      (fiberEvent (edgeLabels (gridMap n) z (positions realPeriod) (unitPoolEquiv hm T) i j)
        (4*v*t)) ≤ W * totalMass (q.F n) / (v * Real.sqrt v) := by
  rw [← table_singleton hm]
  refine h v hv hv' i j hij k _ _ (by simpa using hR)
    (fun _ _ _ _ => by simpa using hA) (fun _ _ => ?_)
  simp
  linarith only [Nat.cast_nonneg (α:=ℝ) (unitSquare m T).card]

abbrev auxRowCount (I : Finset ℕ) [∀ i : I, Fact i.val.Prime] :=
  Fintype.card (FiberRow (∀ i : I, ZMod i.val))

set_option maxHeartbeats 700000 in
theorem tableBound.small {q : ConeSelection m z ε δ c C T h S}
    (h : q.tableBound n W K₀ ℓ t R A) (hm : 0 < m)
    (hl : principalGrid n ≤ spanI q.modulus) (hi : Set.InjOn (gridMap n) (↑q.cell : Set O))
    (hW : 0 ≤ W) (hst : q.stableBound n W')
    (hW' : W' ≤ W) (ht : 0 ≤ t)
    {a ε₀ v ρ B : ℝ} {M N : ℕ} (p : FiberParameters a W ε₀ K₀ v ρ B M)
    (hv : v ≤ ℓ^2 * Real.sqrt ℓ) (hN : B ≤ (N:ℝ))
    [∀ i : I, Fact i.val.Prime] (hI : I ⊆ q.D) (haux : FiberAux m N z B I)
    (hR : auxRowCount I ≤ R) (hA : Real.sqrt M ≤ A)
    (hsmall : (M : ℝ) * (ρ + fiberBoxError (∀ i : I, (ZMod i.val)ˣ)
        (unitRadius m T + 1) (unitRadius m T + 1)) ≤ 1 / 2)
    (i j : Fin 6) (hij : i ≠ j) (k : Fin 6) :
    fiberWeight (fun y => (q.F n k y : ℂ))
      (fiberEvent (edgeLabels (gridMap n) z (positions realPeriod) (unitPoolEquiv hm T) i j)
        (a*t)) ≤ ε₀ * totalMass (q.F n) := by
  have hS : 0 ≤ totalMass (q.F n) :=
    le_trans (Finset.sum_nonneg fun _ _ => sq_nonneg _) (binary_mass _ (q.F_indicator hi) k)
  refine q.grid_small hl hI hm hi hW (hst.mono hS hW') p hN haux hsmall (positions realPeriod)
    i j k (positions_units realPeriod period_equation i j hij) ht ?_
  let y := unitQ (unitResidues (selectedPrime q.φ hI) z) m (z*direction i j)
  exact h v p.large hv i j hij k (fiberRows (unitSquare m T) y M)
    (fiberRowCoeff M y) ((fiber_rows_card _ _ _).trans hR)
    (fun _ hr w _ => (fiber_row_bound p.order hr w).trans hA)
    (fun _ hr => fiber_row_energy hr)

end ConeSelection
end
end Seven
end

-- TableSignal
section
open scoped Classical BigOperators
open CMGold NumberField Finset

namespace Seven
noncomputable section
variable {α : Type} {n : ℕ}

def waveSum (s : Finset (ℤ × ℤ)) (m : ℕ) (z : O)
    (u : ℤ × ℤ → ℂ) (ξ : AddChar (GridGroup n) ℂ) : ℂ :=
  ∑ j ∈ s, u j * ξ (unitQ (gridMap n) m z j)

def tableSignal (s : Finset (ℤ × ℤ)) (m : ℕ) (z : O)
    (S : Finset α) (u : α → ℤ × ℤ → ℂ) (τ : ℝ) (ξ : AddChar (GridGroup n) ℂ) : ℝ :=
  upperValue S (fun d => ‖waveSum s m z (u d) ξ‖ / τ)

variable {s : Finset (ℤ × ℤ)} {m : ℕ} {z : O} {S : Finset α}
    {u : α → ℤ × ℤ → ℂ} {τ : ℝ}

lemma signal_some (ht : 0 < τ) {ξ : AddChar (GridGroup n) ℂ} {b : ℝ} (hb : 0 < b)
    (he : b ≤ tableSignal s m z S u τ ξ) :
    ∃ d ∈ S, b * τ ≤ ‖waveSum s m z (u d) ξ‖ := by
  unfold tableSignal at he
  obtain ⟨d,hd,hd'⟩ := upper_some (hb.trans_le he)
  exact ⟨d,hd,(le_div_iff₀ ht).mp (he.trans_eq hd')⟩

lemma signal_event [Fintype (GridGroup n)] {T : ℕ} {a : ℝ} (ha : 0 < a)
    {ξ : AddChar (GridGroup n) ℂ}
    (h : ξ ∈ ConeSelection.tableEvent n z m T S u (2*a)) :
    2 ≤ tableSignal (unitSquare m T) m z S u (a * (unitSquare m T).card) ξ := by
  obtain ⟨d,hd,hc⟩ := (mem_filter.mp h).2
  have ht : 0 < a * (unitSquare m T).card := by rw [unitSquare_card]; positivity
  unfold tableSignal
  apply le_trans _ (upper_ge _ hd)
  rw [le_div_iff₀ ht,← mul_assoc]
  exact hc

lemma signal_support {ξ : AddChar (GridGroup n) ℂ} (ht : 0 < τ)
    (h : 1 ≤ tableSignal s m z S u τ ξ) :
    ¬ ∀ d ∈ S, ‖waveSum s m z (u d) ξ‖ < τ := by
  intro hh
  obtain ⟨d,hd,he⟩ := signal_some ht zero_lt_one h
  rw [one_mul] at he
  exact he.not_gt (hh _ hd)

lemma signal_chance [Fintype (GridGroup n)] (ht : 0 < τ) {b : ℝ}
    (h : ∀ d ∈ S, chance (fun ξ : AddChar (GridGroup n) ℂ =>
      τ/4 ≤ ‖waveSum s m z (u d) ξ‖) ≤ b) :
    chance (fun ξ : AddChar (GridGroup n) ℂ => 1/4 ≤ tableSignal s m z S u τ ξ) ≤ S.card * b := by
  refine chance_cover _ S (fun d ξ => τ/4 ≤ ‖waveSum s m z (u d) ξ‖) ?_ h
  intro ξ hx
  obtain ⟨d,hd,he⟩ := signal_some ht (by norm_num : (0:ℝ)<1/4) hx
  exact ⟨d,hd,(by linarith : τ/4 ≤ 1/4*τ).trans he⟩

variable [NeZero n] [Fintype (GridGroup n)]

lemma wave_step (u : ℤ × ℤ → ℂ) (i : Idx K) (ξ : AddChar (GridGroup n) ℂ) :
    ‖waveSum s m z u ξ - waveSum s m z u (ξ+gridStep n i)‖ ≤
      (∑ j ∈ s, ‖u j‖ * (2*Real.pi*ht (unitFrequency m z j))) / n := by
  rw [waveSum,waveSum,← sum_sub_distrib,sum_div]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun j _ => ?_
  rw [AddChar.add_apply,← mul_sub,← mul_one_sub,norm_mul,norm_mul,AddChar.norm_apply,one_mul,
    norm_sub_rev,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (grid_step_small i _) (norm_nonneg _)

lemma signal_step (ht : 0 < τ) {L : ℝ} (hl : 0 ≤ L)
    (hs : ∀ d ∈ S, (∑ j ∈ s, ‖u d j‖ * (2*Real.pi*CMGold.ht (unitFrequency m z j))) ≤ L*τ)
    (i : Idx K) (ξ : AddChar (GridGroup n) ℂ) :
    |tableSignal s m z S u τ ξ - tableSignal s m z S u τ (ξ+gridStep n i)| ≤ L/n := by
  refine upper_lip (div_nonneg hl (Nat.cast_nonneg _)) fun d hd => ?_
  rw [← sub_div,abs_div,abs_of_pos ht,div_le_iff₀ ht]
  apply (abs_norm_sub_norm_le _ _).trans
  apply (wave_step (u d) i ξ).trans
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (hs d hd) (Nat.cast_nonneg _)


omit [NeZero n] in
set_option maxRecDepth 4096 in
theorem signal_tail {a : ℚ} (ha : |logBeta / logAlpha - (a : ℝ)| < 1 / (a.den : ℝ)^2)
    {t C A : ℝ} (h : MomentScale t C A) (ht : scaleLength a.den = t^100)
    (hm : 0 < m) (hz : z ≠ 0) (hC : 1 ≤ C)
    (hx : ∀ i ∈ s, cubicHeight (unitScale m i) ≤ Real.exp (C*t^100))
    (hq : Set.InjOn (gridMap n) (sparseDifferences s (unitFrequency m z)))
    {k : ℕ} (hk : 0 < k) (hkt : (k:ℝ) ≤ t^20)
    (hp : Set.InjOn (gridMap n) (shortWindow s (unitFrequency m z) (2*k+2)))
    (hA : 1 ≤ A) (hu : ∀ d ∈ S, ∀ i ∈ s, ‖u d i‖ ≤ A)
    (hτ : 0 < τ) {V : ℝ} (hV : ∀ d ∈ S, ∑ i ∈ s, ‖u d i‖^2 ≤ V)
    (hsize : 1536 * k * ((t^100)^2 + V) ≤ (τ/4)^2) :
    chance (fun ξ : AddChar (GridGroup n) ℂ => 1/4 ≤ tableSignal s m z S u τ ξ) ≤
      S.card * (1/4:ℝ)^k := by
  refine signal_chance hτ fun d hd => ?_
  exact unit_small_tail (gridMap n) ha h ht hm hz s hC hx hq hk hkt hp (u d) hA (hu d hd)
    (by positivity) (le_trans (by gcongr; exact hV d hd) hsize)


variable {P : Type*} [Fintype P] (F : P → Type*) [∀ p, AddCommGroup (F p)]
    [∀ p, Fintype (F p)] [∀ p, Nontrivial (F p)]
    (π : ∀ p, GridGroup n →+ F p)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
omit [NeZero n] in
theorem signal_sector (J : P → Ideal O) (hcop : ∀ p r, p ≠ r → IsCoprime (J p) (J r))
    (hsize : ∀ p, 2 ≤ (J p).absNorm) (hπ : ∀ p y, π p (gridMap n y) = 0 → y ∈ J p)
    {a : ℚ} (ha : |logBeta / logAlpha - (a : ℝ)| < 1 / (a.den : ℝ)^2)
    {t C A ℓ δ r c v W R V : ℝ} (ht : MomentScale t C A)
    (hL : scaleLength a.den = t^100)
    (hm : 0 < m) (hz : z ≠ 0)
    {T U : Finset (ℤ × ℤ)} (hs : s ⊆ T)
    (hU : ∀ b ∈ U, ∀ i ∈ s, i + b ∈ T)
    (hC : 1 ≤ C) (hx : ∀ j ∈ T, cubicHeight (unitScale m j) ≤ Real.exp (C*t^100))
    (hW : 0 ≤ W) (hb : ∀ σ : K →+* ℂ, ∀ i ∈ s, ‖σ (unitFrequency m z i)‖ ≤ W)
    {k M j l H N : ℕ} (hj : 100*k ≤ M) (hmt : ((2*M:ℕ):ℝ) ≤ t^20)
    (hq : Set.InjOn (gridMap n) (sparseDifferences T (unitFrequency m z)))
    (hp : Set.InjOn (gridMap n) (shortWindow T (unitFrequency m z) (2*(2*M)+2)))
    (g : ∀ h ≤ H, SectorScale (t^100) ℓ (sieveB F) δ (Real.sqrt U.card) c v τ k s.card h j M l)
    (hN : (4 * (M:ℝ) * W)^6 ≤ 2^N) (hB : 0 < sieveB F)
    (hR : 0 ≤ R) (hw : ∀ p, sieveW F p ≤ R)
    (hd : (N * R + R * sieveB F) / sieveB F ≤ δ)
    (hr : 0 < r) (hδ : δ = r^2) (hd' : δ ≤ 1/2)
    (hrh : 2 * H * r ≤ 1) (hn : H < l)
    (hk : 3 * ((s.card:ℝ)^(2*(100*k)) + (s.card:ℝ)^(2*M) + 1) * r^j ≤ δ)
    (hc : 8 * (48 * ((2*(100*k):ℕ):ℝ) * ((t^100)^2 + T.card)) ≤ c)
    (hv : 8 * (48 * ((2*M:ℕ):ℝ) * ((t^100)^2 + V)) ≤ v)
    (hA : 1 ≤ A) (hu : ∀ d ∈ S, ∀ i ∈ s, ‖u d i‖ ≤ A)
    (hV : ∀ d ∈ S, ∑ i ∈ s, ‖u d i‖^2 ≤ V)
    (hS : S.card ≤ ℓ) (ha' : A^200 ≤ ℓ) (β : AddChar (GridGroup n) ℂ) :
    SectorEstimate F π (fun x => 1 ≤ tableSignal s m z S u τ x) β H k (ℓ^(10*k))⁻¹ := by
  intro h hh f hf b h1 h2
  have hh' : 2 * h * r ≤ 1 := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh) (by norm_num : (0:ℝ) ≤ 2)) hr.le).trans hrh
  rw [inv_pow, ← pow_mul, show 10*k*2 = 20*k by omega]
  refine mask_unit_sector F π (gridMap n) β J hcop hsize hπ ha ht hL hm hz hs hU hC hx
    hW hb hj hmt hq hp (g h hh) hN hB hR hw hd hr hδ hd' hh' (hh.trans_lt hn)
    hk hc hv S u hA hu hV hS ha' ?_ h1 h2
  intro w hzero
  by_contra he
  exact signal_support (g h hh).positive (hf w he) hzero

end
end Seven
end

-- ChargeTable
section
open scoped Classical BigOperators
namespace Seven
noncomputable section

section
variable {γ α Γ β : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ] [Fintype β]

set_option maxHeartbeats 800000 in
theorem mask_table_wide
    {a : β → ℂ} (ha : ∑ v, ‖a v‖ ^ 2 = 1)
    {χ : β → AddChar Γ ℂ} {κ : AddChar Γ ℂ}
    {s : Finset α} {x : α → Γ} {K m k n h : ℕ}
    {L ℓ B δ r ρ c v τ τ₀ A : ℝ} {D : Finset Γ}
    (g : SectorScale L ℓ B δ ρ c v τ₀ K s.card h k m n)
    (hc : MaskCoordinates (maskCoord a χ) (maskModulation (Fin h) χ κ) D δ)
    (hr : 0 < r) (hδ : δ = r^2) (hd : δ ≤ 1/2)
    (hrh : 2 * h * r ≤ 1) (hn : h < n) (hk : 3 * D.card * r^k ≤ δ)
    (hlo : insert 0 (maskOff s x (100*K)) ⊆ D)
    (hhi : (maskWords s m).image (maskDiff x) ⊆ D)
    (hC : maskCount s x (100*K) 0 ≤ c^(100*K))
    (hoff : ∀ d ≠ 0, ρ * maskCount s x (100*K) d ≤ c^(100*K))
    (T : Finset γ) (u : γ → α → ℂ) (hA : 1 ≤ A) (hu : ∀ d ∈ T, ∀ i ∈ s, ‖u d i‖ ≤ A)
    (hT : T.card * A^(2*(100*K)) ≤ L^(100*K)) (hj : 100*K ≤ m)
    (hτ : Real.sqrt L * τ₀ ≤ τ)
    (hM : ∀ d ∈ T, (𝔼 ψ : AddChar Γ ℂ, ‖∑ i ∈ s, u d i * ψ (x i)‖ ^ (2*(2*m))) ≤ (v^m)^2)
    {f : Sector β h}
    (hf : ∀ w, (∀ d ∈ T, ‖∑ i ∈ s, u d i * maskFrequency χ κ w (x i)‖ < τ) → f w = 0)
    {b : ℕ} (hb : 0 < b) (hbK : b ≤ K) :
    B^b * sectorEnergy a b f ≤ (ℓ^(20*K))⁻¹ * ‖f‖^2 := by
  have hL : 1 ≤ L := by linarith [g.large]
  have hL' : 0 < L := zero_lt_one.trans_le hL
  have ht := g.positive
  have ht' : 0 < τ := lt_of_lt_of_le (by positivity) hτ
  have he := mask_table_occupancy ha hc hr hδ hd hrh hn hk hlo hhi g.gain hC hoff
    (pow_nonneg g.high_base _) T u hA hu hM ht' hf hb
  have hℓ := zero_lt_one.trans_le g.one
  have hl := g.one
  have hw : (ℓ^(30*K))⁻¹ ≤ (ℓ^(20*K))⁻¹ :=
    by
      simpa only [one_div] using one_div_le_one_div_of_le (by positivity : 0 < ℓ^(20*K))
        (pow_le_pow_right₀ hl (by omega : 20*K ≤ 30*K))
  refine le_trans (g.save hbK (sq_nonneg _) (he.trans ?_))
    (mul_le_mul_of_nonneg_right hw (sq_nonneg _))
  rw [← mul_assoc,add_mul,mul_assoc,mul_assoc ((h:ℝ)^b)]
  have hs {d : ℕ} (hd : 100*K ≤ d) {x : ℝ} (hx : 0 ≤ x) :
      x / τ^(2*d) * (T.card * A^(2*(100*K))) ≤ x / τ₀^(2*d) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hx
    refine le_trans (mul_le_mul_of_nonneg_right
      (hT.trans (pow_le_pow_right₀ hL hd)) (by positivity)) ?_
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hτ (2*d))
    rw [mul_pow, pow_mul (Real.sqrt L), Real.sq_sqrt hL'.le]
  have hδ₀ := g.angle
  have hρ := g.gain
  have hc₀ := zero_le_one.trans g.low_base
  have hv₀ := g.high_base
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact add_le_add
    (mul_le_mul_of_nonneg_left (hs le_rfl (by unfold maskLowBudget; positivity)) (by positivity))
    (mul_le_mul_of_nonneg_left (hs hj (by positivity)) (by positivity))
end


section
variable {γ P Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem mask_unit_wide [Fintype P] (F : P → Type*) [∀ p, AddCommGroup (F p)]
    [∀ p, Fintype (F p)] [∀ p, Nontrivial (F p)]
    (π : ∀ p, Γ →+ F p) (q : O →+ Γ) (κ : AddChar Γ ℂ)
    (J : P → Ideal O) (hcop : ∀ p r, p ≠ r → IsCoprime (J p) (J r))
    (hsize : ∀ p, 2 ≤ (J p).absNorm)
    (hπ : ∀ p y, π p (q y) = 0 → y ∈ J p)
    {α : ℚ} (hα : |logBeta / logAlpha - (α : ℝ)| < 1 / (α.den : ℝ)^2)
    {t C A ℓ δ r c v τ τ₀ W R V : ℝ} (ht : MomentScale t C A)
    (hL : scaleLength α.den = t^100)
    {M : ℕ} (hM : 0 < M) {z : O} (hz : z ≠ 0)
    {s T U : Finset (ℤ × ℤ)} (hs : s ⊆ T)
    (hU : ∀ a ∈ U, ∀ i ∈ s, i + a ∈ T)
    (hC : 1 ≤ C) (hx : ∀ u ∈ T, cubicHeight (unitScale M u) ≤ Real.exp (C*t^100))
    (hW : 0 ≤ W) (hb : ∀ σ : K →+* ℂ, ∀ i ∈ s, ‖σ (unitFrequency M z i)‖ ≤ W)
    {H m k n h N : ℕ} (hj : 100*H ≤ m) (hmt : ((2*m:ℕ):ℝ) ≤ t^20)
    (hq : Set.InjOn q (sparseDifferences T (unitFrequency M z)))
    (hp : Set.InjOn q (shortWindow T (unitFrequency M z) (2*(2*m)+2)))
    (g : SectorScale (t^100) ℓ (sieveB F) δ (Real.sqrt U.card) c v τ₀ H s.card h k m n)
    (hN : (4 * (m:ℝ) * W)^6 ≤ 2^N) (hB : 0 < sieveB F)
    (hR : 0 ≤ R) (hw : ∀ p, sieveW F p ≤ R)
    (hd : (N * R + R * sieveB F) / sieveB F ≤ δ)
    (hr : 0 < r) (hδ : δ = r^2) (hd' : δ ≤ 1/2)
    (hrh : 2 * h * r ≤ 1) (hn : h < n)
    (hk : 3 * ((s.card:ℝ)^(2*(100*H)) + (s.card:ℝ)^(2*m) + 1) * r^k ≤ δ)
    (hc : 8 * (48 * ((2*(100*H):ℕ):ℝ) * ((t^100)^2 + T.card)) ≤ c)
    (hv : 8 * (48 * ((2*m:ℕ):ℝ) * ((t^100)^2 + V)) ≤ v)
    (S : Finset γ) (u : γ → (ℤ × ℤ) → ℂ)
    (hA : 1 ≤ A) (hu : ∀ d ∈ S, ∀ i ∈ s, ‖u d i‖ ≤ A)
    (hV : ∀ d ∈ S, ∑ i ∈ s, ‖u d i‖^2 ≤ V)
    (hS : S.card * A^(2*(100*H)) ≤ (t^100)^(100*H))
    (hτ : Real.sqrt (t^100) * τ₀ ≤ τ)
    {f : Sector (SieveLabel F) h}
    (hf : ∀ w, (∀ d ∈ S, ‖∑ i ∈ s, u d i *
      maskFrequency (sieveLift F π) κ w (unitQ q M z i)‖ < τ) → f w = 0)
    {b : ℕ} (hb' : 0 < b) (hbH : b ≤ H) :
    sieveB F ^ b * sectorEnergy (sieveAmplitude F) b f ≤ (ℓ^(20*H))⁻¹ * ‖f‖^2 := by
  have hH := g.order
  have hm : 0 < m := by omega
  have hsieve := sieve_arith_coordinates F (Fin h) π q J hcop hsize hπ hW hb
    (j := 100*H) (m := m) (N := N) (by rwa [max_eq_right hj]) hB hR hw hd κ
  have hshort := hp.mono (short_window_mono (Finset.Subset.refl T)
    (show 2*(2*(100*H))+2 ≤ 2*(2*m)+2 by omega))
  obtain ⟨hzero,hoff⟩ := mask_unit_coefficients q hα ht hL hM hz hs hU hC hx hq
    (show 0 < 100*H by omega) ((Nat.cast_le.mpr (Nat.mul_le_mul_left 2 hj)).trans hmt)
    hshort hA
  have hc' := pow_le_pow_left₀ (by positivity) hc (100*H)
  have hcard : ((maskDifferences s (q ∘ unitFrequency M z) (100*H) m).card:ℝ) ≤
      (s.card:ℝ)^(2*(100*H)) + (s.card:ℝ)^(2*m) + 1 := by
    exact_mod_cast maskDifferences_card s (q ∘ unitFrequency M z) (100*H) m
  refine mask_table_wide (sieve_amplitude_norm F hB) g hsieve hr hδ hd' hrh hn
    (le_trans (by gcongr) hk) (maskDifferences_low _ _ _ _) (maskDifferences_high _ _ _ _)
    (hzero.trans hc') (fun d hd => (hoff d hd).trans hc') S u hA hu
    hS hj hτ ?_ hf hb' hbH
  intro d hds
  have high := unit_complex_moment q hα ht hL hM hz s hC (fun i hi => hx i (hs hi))
    (hq.mono (sparseDifferences_mono hs _)) (show 0 < 2*m by omega) hmt
    (hp.mono (short_window_mono hs le_rfl)) (u d) hA (hu d hds)
  refine high.trans ?_
  rw [← pow_mul v, mul_comm m 2]
  exact pow_le_pow_left₀ (by positivity) (le_trans (by gcongr; exact hV d hds) hv) _
end

variable {α : Type} {n : ℕ} [NeZero n] [Fintype (GridGroup n)]
    {s : Finset (ℤ × ℤ)} {m : ℕ} {z : O} {S : Finset α}
    {u : α → ℤ × ℤ → ℂ} {τ : ℝ}

variable {P : Type*} [Fintype P] (F : P → Type*) [∀ p, AddCommGroup (F p)]
    [∀ p, Fintype (F p)] [∀ p, Nontrivial (F p)]
    (π : ∀ p, GridGroup n →+ F p)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
omit [NeZero n] in
theorem signal_wide (J : P → Ideal O) (hcop : ∀ p r, p ≠ r → IsCoprime (J p) (J r))
    (hsize : ∀ p, 2 ≤ (J p).absNorm) (hπ : ∀ p y, π p (gridMap n y) = 0 → y ∈ J p)
    {a : ℚ} (ha : |logBeta / logAlpha - (a : ℝ)| < 1 / (a.den : ℝ)^2)
    {t C A ℓ δ r c v τ₀ W R V : ℝ} (ht : MomentScale t C A)
    (hL : scaleLength a.den = t^100)
    (hm : 0 < m) (hz : z ≠ 0)
    {T U : Finset (ℤ × ℤ)} (hs : s ⊆ T)
    (hU : ∀ b ∈ U, ∀ i ∈ s, i + b ∈ T)
    (hC : 1 ≤ C) (hx : ∀ j ∈ T, cubicHeight (unitScale m j) ≤ Real.exp (C*t^100))
    (hW : 0 ≤ W) (hb : ∀ σ : K →+* ℂ, ∀ i ∈ s, ‖σ (unitFrequency m z i)‖ ≤ W)
    {k M j l H N : ℕ} (hj : 100*k ≤ M) (hmt : ((2*M:ℕ):ℝ) ≤ t^20)
    (hq : Set.InjOn (gridMap n) (sparseDifferences T (unitFrequency m z)))
    (hp : Set.InjOn (gridMap n) (shortWindow T (unitFrequency m z) (2*(2*M)+2)))
    (g : ∀ h ≤ H, SectorScale (t^100) ℓ (sieveB F) δ (Real.sqrt U.card) c v τ₀ k s.card h j M l)
    (hN : (4 * (M:ℝ) * W)^6 ≤ 2^N) (hB : 0 < sieveB F)
    (hR : 0 ≤ R) (hw : ∀ p, sieveW F p ≤ R)
    (hd : (N * R + R * sieveB F) / sieveB F ≤ δ)
    (hr : 0 < r) (hδ : δ = r^2) (hd' : δ ≤ 1/2)
    (hrh : 2 * H * r ≤ 1) (hn : H < l)
    (hk : 3 * ((s.card:ℝ)^(2*(100*k)) + (s.card:ℝ)^(2*M) + 1) * r^j ≤ δ)
    (hc : 8 * (48 * ((2*(100*k):ℕ):ℝ) * ((t^100)^2 + T.card)) ≤ c)
    (hv : 8 * (48 * ((2*M:ℕ):ℝ) * ((t^100)^2 + V)) ≤ v)
    (hA : 1 ≤ A) (hu : ∀ d ∈ S, ∀ i ∈ s, ‖u d i‖ ≤ A)
    (hV : ∀ d ∈ S, ∑ i ∈ s, ‖u d i‖^2 ≤ V)
    (hS : S.card * A^(2*(100*k)) ≤ (t^100)^(100*k))
    (hτ : Real.sqrt (t^100) * τ₀ ≤ τ) (β : AddChar (GridGroup n) ℂ) :
    SectorEstimate F π (fun x => 1 ≤ tableSignal s m z S u τ x) β H k (ℓ^(10*k))⁻¹ := by
  intro h hh f hf b h1 h2
  have hh' : 2 * h * r ≤ 1 := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh) (by norm_num : (0:ℝ) ≤ 2)) hr.le).trans hrh
  rw [inv_pow, ← pow_mul, show 10*k*2 = 20*k by omega]
  refine mask_unit_wide F π (gridMap n) β J hcop hsize hπ ha ht hL hm hz hs hU hC hx
    hW hb hj hmt hq hp (g h hh) hN hB hR hw hd hr hδ hd' hh' (hh.trans_lt hn)
    hk hc hv S u hA hu hV hS hτ ?_ h1 h2
  intro w hzero
  by_contra he
  have h₀ := (g h hh).positive
  have h₁ : 0 < t^100 := by linarith only [(g h hh).large]
  exact signal_support (lt_of_lt_of_le (by positivity) hτ) (hf w he) hzero

end
end Seven
end

-- HighMoment
section
open scoped BigOperators Classical
open Real Finset Filter
namespace Seven
noncomputable section

/-- Parameters used only for the high moment bounding the measure of the mask. -/
structure HighMoment (L w v k : ℝ) : Prop where
  base : 64 ≤ w
  scale : 1 ≤ L
  threshold : 1 ≤ v
  lower : 0 < k
  moment : k ≤ w*v
  room : w^30*v ≤ L

namespace HighMoment
variable {L w v k : ℝ} (h : HighMoment L w v k)
include h

lemma wone : 1 ≤ w := by linarith only [h.base]
lemma wpos : 0 < w := zero_lt_one.trans_le h.wone
lemma lpos : 0 < L := zero_lt_one.trans_le h.scale
lemma vpos : 0 < v := zero_lt_one.trans_le h.threshold
lemma bound : k ≤ L :=
  h.moment.trans ((mul_le_mul_of_nonneg_right (le_self_pow₀ h.wone (by decide : 30 ≠ 0))
    h.vpos.le).trans h.room)

lemma small : 4*k*(w^2*sqrt (k*L)) ≤ L*v/w := by
  have hk := h.lower
  have hw := h.wpos
  have hl := h.lpos
  have hv := h.vpos
  rw [le_div_iff₀ hw]
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ = 16 * w^6*k^3*L := by rw [mul_pow,mul_pow,mul_pow (w^2),sq_sqrt (by positivity)]; ring
    _ ≤ w * w^6*(w*v)^3*L := by gcongr; linarith only [h.base]; exact h.moment
    _ = w^10*v * (L*v^2) := by ring
    _ ≤ L * (L*v^2) := by
      refine mul_le_mul_of_nonneg_right (le_trans ?_ h.room) (by positivity)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.wone (by decide)) hv.le
    _ = _ := by ring

lemma big {N : ℝ} (hn : 0 ≤ N) (hN : N ≤ w*L) :
    32*N*k^2*(w^2*sqrt (k*L))^3 ≤ (L*v/w)^3 := by
  have hk := h.lower
  have hw := h.wpos
  have hl := h.lpos
  have hv := h.vpos
  rw [div_pow,le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ = 32^2 * N^2 * k^7 * L^3 * w^18 := by
      rw [mul_pow,mul_pow,mul_pow (w^2),mul_pow ((w^2)^3),← pow_mul (sqrt _),mul_comm 3 2,pow_mul,
        sq_sqrt (by positivity)]
      ring
    _ ≤ w^2 * (w*L)^2 * (w*v)^7 * L^3 * w^18 := by
      gcongr
      · linarith only [h.base]
      · exact h.moment
    _ = w^29*v * (v^6*L^5) := by ring
    _ ≤ L * (v^6*L^5) := by
      refine mul_le_mul_of_nonneg_right (le_trans ?_ h.room) (by positivity)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.wone (by decide)) hv.le
    _ = _ := by ring

lemma error {N Q V : ℝ} (hN : N ≤ w*L)
    (hq : 0 ≤ Q) (hQ : w^7 * (1+Q) ≤ v) (hV : V ≤ w*L^2) :
    16*(L*v/w)^2 + 32*k*(V + N*(Q*(w^2*sqrt (k*L)))) ≤ 17*(L*v/w)^2 := by
  have hk := h.lower
  have hw := h.wpos
  have hl := h.lpos
  have hv := h.vpos
  have hs : sqrt (k*L) ≤ L := Real.sqrt_le_iff.mpr ⟨hl.le,
    (mul_le_mul_of_nonneg_right h.bound hl.le).trans_eq (sq L).symm⟩
  have h₁ : V + N*(Q*(w^2*sqrt (k*L))) ≤ w^3*L^2*(1+Q) := by
    refine (add_le_add hV (mul_le_mul hN (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hs (sq_nonneg w)) hq) (by positivity)
      (by positivity))).trans ?_
    rw [mul_add,mul_one]
    refine add_le_add (mul_le_mul_of_nonneg_right (le_self_pow₀ h.wone (by decide : 3 ≠ 0))
      (sq_nonneg _)) (le_of_eq (by ring))
  suffices 32*k*(V + N*(Q*(w^2*sqrt (k*L)))) ≤ (L*v/w)^2 by linarith
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 32*k)).trans ?_
  rw [div_pow,le_div_iff₀ (by positivity)]
  calc
    _ ≤ w*(w*v)*(w^3*L^2*(1+Q))*w^2 := by
      gcongr
      · linarith only [h.base]
      · exact h.moment
    _ = w^7*(1+Q)*(L^2*v) := by ring
    _ ≤ v*(L^2*v) := mul_le_mul_of_nonneg_right hQ (by positivity)
    _ = _ := by ring

end HighMoment
def highWidth (t : ℝ) := (log t)^10

def highOrder (t v : ℝ) := ⌊highWidth t * v⌋₊

structure HighScale (t C A : ℝ) : Prop where
  small : MomentScale t C A
  large : 64 ≤ highWidth t
  room : highWidth t ^ 8 ≤ t
  layer : 144 * unitLayerC^2 * C * A^4 ≤ highWidth t ^ 2
  count : 3*C+1 ≤ highWidth t
  gap : 401 * log t < highWidth t

lemma highScale_top : Tendsto highWidth atTop atTop :=
  (tendsto_pow_atTop (by decide : 10 ≠ 0)).comp tendsto_log_atTop

set_option maxRecDepth 4096 in
theorem highScale_eventually (C A : ℝ) : ∀ᶠ t : ℝ in atTop, HighScale t C A := by
  filter_upwards [moment_scale_eventually C A,highScale_top.eventually (eventually_ge_atTop 64),
    highScale_top.eventually (eventually_ge_atTop (3*C+1)),
    highScale_top.eventually (eventually_ge_atTop (144 * unitLayerC^2 * C * A^4)),
    tendsto_log_atTop.eventually (eventually_ge_atTop 402),
    (tendsto_exp_div_pow_atTop 80).comp tendsto_log_atTop |>.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop (0:ℝ)] with t hs hw hc hl ht hr ht'
  have hpos : 0 < log t := by linarith
  refine ⟨hs,hw,?_,hl.trans (le_self_pow₀ (by linarith) (by decide : 2 ≠ 0)),hc,?_⟩
  · change 1 ≤ exp (log t) / (log t)^80 at hr
    rw [exp_log ht', one_le_div (by positivity)] at hr
    rwa [highWidth,← pow_mul]
  · exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (by linarith : 401 < log t) hpos)
      (by rw [← sq]; exact pow_le_pow_right₀ (by linarith : 1 ≤ log t) (by decide : 2 ≤ 10))

namespace HighScale
variable {t C A v : ℝ} (h : HighScale t C A)
include h

lemma one : 1 ≤ highWidth t := by linarith [h.large]
lemma pos : 0 < t := zero_lt_one.trans_le h.small.one
lemma width_le : highWidth t ≤ t :=
  (le_self_pow₀ h.one (by decide : 8 ≠ 0)).trans h.room

lemma moments (hv : t^5 ≤ v) (hl : v*(highWidth t)^40 ≤ t^100) :
    HighMoment (t^100) (highWidth t) v (highOrder t v) := by
  have hv' := (one_le_pow₀ h.small.one (n:=5)).trans hv
  have hw := h.one
  have hm := one_le_mul_of_one_le_of_one_le hw hv'
  refine ⟨h.large,one_le_pow₀ h.small.one,hv',Nat.cast_pos.mpr (Nat.floor_pos.mpr hm),
    Nat.floor_le (by linarith),?_⟩
  rw [mul_comm]
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw (by decide : 30 ≤ 40))
    (by linarith)) hl

lemma ratio {Q : ℝ} (hQ : Q ≤ t^3) (hv : t^5 ≤ v) :
    highWidth t ^ 7 * (1+Q) ≤ v := by
  have ht := h.small.one
  calc
    _ ≤ highWidth t ^ 7 * (highWidth t * t^3) := by
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (zero_le_one.trans h.one) _)
      have hp := one_le_pow₀ ht (n:=3)
      nlinarith only [hQ,hp,h.large]
    _ = highWidth t ^ 8 * t^3 := by ring
    _ ≤ t*t^3 := mul_le_mul_of_nonneg_right h.room (by positivity)
    _ = t^4 := by ring
    _ ≤ v := (pow_le_pow_right₀ ht (by decide : 4 ≤ 5)).trans hv

set_option maxRecDepth 4096 in
lemma separate {k : ℝ} (hk : k ≤ t^100) :
    2*k*exp (-highWidth t) < 1 / (t^100)^3 := by
  have ht := h.pos
  rw [exp_neg,← div_eq_mul_inv, div_lt_div_iff₀ (exp_pos _) (by positivity),one_mul]
  calc
    _ ≤ t * t^100 * (t^100)^3 := by
      have hlarge := h.small.large
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hk (by norm_num : (0:ℝ) ≤ 2)).trans
        (mul_le_mul_of_nonneg_right (by linarith : 2 ≤ t) (by positivity))) (by positivity)
    _ = t^401 := by ring
    _ < exp (highWidth t) := by
      rw [← exp_log (pow_pos ht 401),log_pow,exp_lt_exp]
      exact_mod_cast h.gap

end HighScale

end
end Seven
end

