import Mathlib
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.TailBounds
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.ResidueGrid

namespace BilateralAnchor

variable {F : Type*} [Field F]

def affinePair (P Q : F) (x : F × F) : F × F :=
  (x.1 + P*x.2, x.1 + Q*x.2)

theorem affinePair_bijective (P Q : F) (hPQ : P ≠ Q) :
    Function.Bijective (affinePair P Q) := by
  have h : Q-P ≠ 0 := sub_ne_zero.mpr hPQ.symm
  constructor
  · rintro ⟨r,s⟩ ⟨r',s'⟩ he
    obtain ⟨hu,hv⟩ := Prod.mk.inj he
    change r + P*s = r' + P*s' at hu
    change r + Q*s = r' + Q*s' at hv
    have hs : s = s' := by
      apply mul_left_cancel₀ h
      linear_combination hv - hu
    subst s'
    exact Prod.ext (add_right_cancel hu) rfl
  · rintro ⟨u,v⟩
    let s := (v-u)/(Q-P)
    have hs : s * (Q-P) = v-u := div_mul_cancel₀ _ h
    refine ⟨(u-P*s,s), ?_⟩
    change (u-P*s+P*s, u-P*s+Q*s) = (u,v)
    rw [sub_add_cancel]
    exact Prod.ext rfl (by dsimp; linear_combination hs)

private theorem affineSlope_ne_one (P Q R : F) (hPR : P ≠ R) (hQR : Q ≠ R) :
    1 - (Q-P)/(R-P) ≠ 0 := by
  intro he
  have h : Q-P = R-P :=
    (div_eq_one_iff_eq (sub_ne_zero.mpr hPR.symm)).mp (sub_eq_zero.mp he).symm
  exact hQR (sub_left_inj.mp h)

/-- The forbidden value of the second coordinate given the first coordinate,
when the affine form with coefficient R is constrained to equal z. -/
noncomputable def affineForbidden (P Q R z : F) (hPR : P ≠ R) (hQR : Q ≠ R) : F ≃ F where
  toFun u := u + ((Q-P)/(R-P))*(z-u)
  invFun v := (v - ((Q-P)/(R-P))*z) / (1 - (Q-P)/(R-P))
  left_inv u := by
    apply (div_eq_iff (affineSlope_ne_one P Q R hPR hQR)).mpr
    ring
  right_inv v := by
    let a := (Q-P)/(R-P)
    have ha : 1-a ≠ 0 := affineSlope_ne_one P Q R hPR hQR
    change (v-a*z)/(1-a) + a*(z-(v-a*z)/(1-a)) = v
    field_simp
    ring

theorem affineForbidden_apply (P Q R z : F) (hPR : P ≠ R) (hQR : Q ≠ R) (u : F) :
    affineForbidden P Q R z hPR hQR u = u + ((Q-P)/(R-P))*(z-u) := rfl

theorem affineForbidden_fixed (P Q R z : F) (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (u : F) : affineForbidden P Q R z hPR hQR u = u ↔ u = z := by
  have h : (Q-P)/(R-P) ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr hPQ.symm) (sub_ne_zero.mpr hPR.symm)
  rw [affineForbidden_apply, add_eq_left, mul_eq_zero, or_iff_right h, sub_eq_zero, eq_comm]

theorem affineForbidden_iff (P Q R z : F) (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (r s : F) :
    s ≠ 0 ∧ r+R*s ≠ z ↔
      r+Q*s ≠ r+P*s ∧ r+Q*s ≠ affineForbidden P Q R z hPR hQR (r+P*s) := by
  have hq : Q-P ≠ 0 := sub_ne_zero.mpr hPQ.symm
  have hr : R-P ≠ 0 := sub_ne_zero.mpr hPR.symm
  have hd : r+Q*s = r+P*s ↔ s = 0 := by
    rw [add_right_inj, ← sub_eq_zero, ← sub_mul, mul_eq_zero, or_iff_right hq]
  have he : r+Q*s - affineForbidden P Q R z hPR hQR (r+P*s) =
      (Q-P)/(R-P) * (r+R*s-z) := by
    rw [affineForbidden_apply]
    field_simp
    ring
  have hm : r+Q*s = affineForbidden P Q R z hPR hQR (r+P*s) ↔ r+R*s = z := by
    rw [← sub_eq_zero, he, mul_eq_zero, or_iff_right (div_ne_zero hq hr), sub_eq_zero]
  exact and_congr (not_congr hd.symm) (not_congr hm.symm)

theorem affine_six_distinct (p : ℕ) [Fact p.Prime] (hp : 3 < p) :
    (-6 : ZMod p) ≠ 0 ∧ (-6 : ZMod p) ≠ 6 ∧ (0 : ZMod p) ≠ 6 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat, Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat, Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp
  have h6 : (6 : ZMod p) ≠ 0 := by convert mul_ne_zero h2 h3 using 1; norm_num
  refine ⟨neg_ne_zero.mpr h6, ?_, h6.symm⟩
  intro he
  exact mul_ne_zero h2 h6 (by rw [two_mul, ← neg_eq_iff_add_eq_zero]; exact he)

end BilateralAnchor

open Finset

namespace BilateralAnchor

variable {F : Type*}

/-- Delete one point in each coordinate and the graphs of two bijections. -/
abbrev edgeAllowed (r s : F) (L M : F ≃ F) (u : {x : F // x ≠ r}) (v : {x : F // x ≠ s}) :
    Prop := v.val ≠ L u.val ∧ v.val ≠ M u.val

variable [Fintype F] [DecidableEq F]

theorem edge_card (r : F) (p : ℕ) (hF : Fintype.card F = p) :
    Fintype.card {x : F // x ≠ r} = p - 1 := by
  rw [Fintype.card_subtype_compl (fun x : F => x = r), Fintype.card_subtype_eq, hF]

private theorem edge_rows_count (r s : F) (L M : F ≃ F) (p : ℕ) (hp : 10000 < p)
    (hF : Fintype.card F = p) (u : {x : F // x ≠ r}) :
    tailRows (edgeAllowed r s L M) u =
      (p : ℝ) - (({s, L u.val, M u.val} : Finset F).card : ℝ) := by
  let A := univ.filter (edgeAllowed r s L M u)
  have hA : A.image Subtype.val = univ \ {s, L u.val, M u.val} := by
    ext y
    simp only [A, mem_image, mem_filter, mem_univ, true_and, mem_sdiff, mem_insert,
      mem_singleton, not_or, edgeAllowed]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v.property, hv⟩
    · rintro ⟨hs, hv⟩
      exact ⟨⟨y, hs⟩, hv, rfl⟩
  have hsz : ({s, L u.val, M u.val} : Finset F).card ≤ p :=
    card_le_three.trans (by omega)
  change (A.card : ℝ) = _
  rw [← card_image_of_injective A Subtype.val_injective, hA,
    card_sdiff_of_subset (subset_univ _), card_univ, hF, Nat.cast_sub hsz]

/-- Each row misses at most three points of the ambient space. Only a
collision with the deleted point or between the two graphs can be exceptional. -/
theorem edge_rows (r s : F) (L M : F ≃ F) (p : ℕ) (hp : 10000 < p)
    (hF : Fintype.card F = p) (hi : ∀ x y, L x = M x → L y = M y → x = y) :
    (∀ u, (p : ℝ) - 3 ≤ tailRows (edgeAllowed r s L M) u ∧
      tailRows (edgeAllowed r s L M) u ≤ (p : ℝ) - 1) ∧
    (univ.filter fun u => tailRows (edgeAllowed r s L M) u ≠ (p : ℝ) - 3).card ≤ 3 := by
  constructor
  · intro u
    rw [edge_rows_count r s L M p hp hF u]
    have h₁ : 1 ≤ ({s, L u.val, M u.val} : Finset F).card :=
      card_pos.mpr ⟨s, by simp⟩
    constructor
    · exact sub_le_sub_left (by exact_mod_cast (card_le_three :
        ({s, L u.val, M u.val} : Finset F).card ≤ 3)) _
    · exact sub_le_sub_left (by exact_mod_cast h₁) _
  · let A := univ.filter fun u : {x : F // x ≠ r} => L u.val = s
    let B := univ.filter fun u : {x : F // x ≠ r} => M u.val = s
    let C := univ.filter fun u : {x : F // x ≠ r} => L u.val = M u.val
    have ha : A.card ≤ 1 := card_le_one_iff.mpr fun hx hy =>
      Subtype.ext (L.injective ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm))
    have hb : B.card ≤ 1 := card_le_one_iff.mpr fun hx hy =>
      Subtype.ext (M.injective ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm))
    have hc : C.card ≤ 1 := card_le_one_iff.mpr fun hx hy =>
      Subtype.ext (hi _ _ (mem_filter.mp hx).2 (mem_filter.mp hy).2)
    refine (card_le_card (t := A ∪ B ∪ C) ?_).trans ?_
    · intro u hu
      by_contra h
      simp only [A, B, C, mem_union, mem_filter, mem_univ, true_and, not_or] at h
      apply (mem_filter.mp hu).2
      rw [edge_rows_count r s L M p hp hF u]
      simp [Ne.symm h.1.1, Ne.symm h.1.2, h.2]
    · have hab := card_union_le A B
      have habc := card_union_le (A ∪ B) C
      omega

theorem edge_cols (r s : F) (L M : F ≃ F) (p : ℕ) (hp : 10000 < p)
    (hF : Fintype.card F = p) (hi : ∀ x y, L x = M x → L y = M y → x = y) :
    (∀ v, (p : ℝ) - 3 ≤ tailCols (edgeAllowed r s L M) v ∧
      tailCols (edgeAllowed r s L M) v ≤ (p : ℝ) - 1) ∧
    (univ.filter fun v => tailCols (edgeAllowed r s L M) v ≠ (p : ℝ) - 3).card ≤ 3 := by
  have hi' : ∀ x y, L.symm x = M.symm x → L.symm y = M.symm y → x = y := by
    intro x y hx hy
    apply L.symm.injective
    apply hi
    · rw [L.apply_symm_apply, hx, M.apply_symm_apply]
    · rw [L.apply_symm_apply, hy, M.apply_symm_apply]
  have hswap : tailCols (edgeAllowed r s L M) = tailRows (edgeAllowed s r L.symm M.symm) := by
    funext v
    unfold tailCols tailRows
    congr 2
    apply filter_congr
    intro u _
    simp only [edgeAllowed, ne_eq, Equiv.eq_symm_apply, eq_comm]
  rw [hswap]
  exact edge_rows s r L.symm M.symm p hp hF hi'

end BilateralAnchor

open Finset

namespace BilateralAnchor

abbrev tailPrimeEdge {p : ℕ} [Fact p.Prime] (P Q R x y z : ZMod p)
    (hPR : P ≠ R) (hQR : Q ≠ R) :=
  edgeAllowed x y (Equiv.refl _) (affineForbidden P Q R z hPR hQR)

theorem tailPrimeEdge_iff {p : ℕ} [Fact p.Prime] (P Q R x y z : ZMod p)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R) (r s : ZMod p)
    (hx : r + P*s ≠ x) (hy : r + Q*s ≠ y) :
    tailPrimeEdge P Q R x y z hPR hQR ⟨r + P*s, hx⟩ ⟨r + Q*s, hy⟩ ↔
      s ≠ 0 ∧ r + R*s ≠ z :=
  (affineForbidden_iff P Q R z hPQ hPR hQR r s).symm

/-- For one large prime, the normalized uniform law of the admissible
pairs has small marginal errors and contracts on centered functions. -/
theorem tail_prime (p : ℕ) [Fact p.Prime] (hp : 10000 < p) (P Q R x y z : ZMod p)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R) :
    ∃ K : finiteKernel {u : ZMod p // u ≠ x} {v : ZMod p // v ≠ y},
      K.Contracts (2/1000) ∧
      (∀ S : Finset {u : ZMod p // u ≠ x},
        |(∑ u ∈ S, K.a u) - (S.card : ℝ) / (p - 1)| ≤ 12 / (p : ℝ)^2) ∧
      (∀ T : Finset {v : ZMod p // v ≠ y},
        |(∑ v ∈ T, K.b v) - (T.card : ℝ) / (p - 1)| ≤ 12 / (p : ℝ)^2) ∧
      ∀ u v, K.a u * K.T u v =
        if tailPrimeEdge P Q R x y z hPR hQR u v then
          1 / (∑ w, tailRows (tailPrimeEdge P Q R x y z hPR hQR) w)
        else 0 := by
  let E := tailPrimeEdge P Q R x y z hPR hQR
  let M := affineForbidden P Q R z hPR hQR
  have hi : ∀ u v, (Equiv.refl _) u = M u → (Equiv.refl _) v = M v → u = v := by
    intro u v hu hv
    have hfix := affineForbidden_fixed P Q R z hPQ hPR hQR
    exact ((hfix u).mp hu.symm).trans ((hfix v).mp hv.symm).symm
  have hx := edge_card x p (ZMod.card p)
  have hy := edge_card y p (ZMod.card p)
  obtain ⟨hn, hn'⟩ := edge_rows x y (Equiv.refl _) M p hp (ZMod.card p) hi
  obtain ⟨hm, hm'⟩ := edge_cols x y (Equiv.refl _) M p hp (ZMod.card p) hi
  refine ⟨tailKernel E p hp hx hn hm, tailKernel_contracts E p hp hx hn hm, ?_, ?_, ?_⟩
  · intro S
    change |(∑ u ∈ S, tailRows E u / (∑ w, tailRows E w)) - _| ≤ _
    rw [← sum_div]
    exact local_tail_tv p hp hx (tailRows E) hn hn' S
  · intro T
    change |(∑ v ∈ T, tailCols E v / (∑ w, tailRows E w)) - _| ≤ _
    rw [← sum_div, ← tailCols_total E]
    exact local_tail_tv p hp hy (tailCols E) hm hm' T
  · intro u v
    change (tailRows E u / (∑ w, tailRows E w)) *
      (if E u v then 1 / tailRows E u else 0) =
      if E u v then 1 / (∑ w, tailRows E w) else 0
    split
    · have hr := tailRows_pos E p hp hn u
      have ht := tailRows_total_pos E p hp hx hn
      field_simp
    · exact mul_zero _

end BilateralAnchor

open MeasureTheory Filter
open scoped symmDiff ENNReal

namespace BilateralAnchor

variable {α Ω : Type} [MeasurableSpace α] [MeasurableSpace Ω]

/-- An event constant on S-classes is the inverse image of a finite label event
whenever equal labels imply S. -/
theorem labelClose_of_finite {U : Type*} [Fintype U]
    (ρ : Measure Ω) (ν : Measure α) (x : Ω → α) (S : α → α → Prop)
    (p : α → U) (hp : ∀ s t, p s = p t → S s t)
    (h : ∀ F : Finset U, |ρ.real {w | p (x w) ∈ F} - ν.real {s | p s ∈ F}| ≤ 2/1000) :
    ∀ A : Set α, MeasurableSet A → (∀ s t, S s t → (s ∈ A ↔ t ∈ A)) →
      |ρ.real (x ⁻¹' A) - ν.real A| ≤ 2/1000 := by
  classical
  intro A _ hA
  let F := Finset.univ.filter fun u => u ∈ p '' A
  have he (s : α) : p s ∈ F ↔ s ∈ A := by
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, ht, hts⟩
      exact (hA t s (hp _ _ hts)).mp ht
    · exact fun hs => ⟨s, hs, rfl⟩
  have hx : {w | p (x w) ∈ F} = x ⁻¹' A := Set.ext fun w => he (x w)
  have hpA : {s | p s ∈ F} = A := Set.ext he
  simpa only [hx, hpA] using h F

private theorem close_diff (ν : Measure α) [IsFiniteMeasure ν] (A B : Set α) :
    |ν.real A - ν.real B| ≤ ν.real (A ∆ B) := by
  have hs (U V : Set α) : ν.real U ≤ ν.real V + ν.real (U ∆ V) := by
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    intro s h
    by_cases hv : s ∈ V
    · exact Or.inl hv
    · exact Or.inr (Or.inl ⟨h, hv⟩)
  have h := hs B A
  rw [symmDiff_comm] at h
  rw [abs_le]
  constructor <;> linarith [hs A B]

variable [TopologicalSpace α] [CompactSpace α] [T2Space α] [BorelSpace α]
  [SecondCountableTopology α]

/-- Approximation in the average of the two laws controls both marginal
errors and preserves the discrepancy constant in the limit. -/
theorem labelClose_of_closed (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (ν : Measure α) [IsProbabilityMeasure ν]
    (S : ℕ → α → α → Prop) (he : ∀ k, Equivalence (S k))
    (hm : ∀ i j, i ≤ j → ∀ s t, S j s t → S i s t)
    (hc : ∀ k, IsClosed {p : α × α | S k p.1 p.2})
    (hs : ∀ s t, (∀ k, S k s t) → s = t) (x : Ω → α) (hx : Measurable x)
    (h : ∀ k, ∀ A : Set α, MeasurableSet A → (∀ s t, S k s t → (s ∈ A ↔ t ∈ A)) →
      |ρ.real (x ⁻¹' A) - ν.real A| ≤ 2/1000) :
    labelClose ρ x ν := by
  let m := (2 : ℝ≥0∞)⁻¹ • (ρ.map x + ν)
  let _ : IsProbabilityMeasure (ρ.map x) :=
    ⟨by rw [Measure.map_apply hx MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let _ : IsProbabilityMeasure m := by
    constructor
    unfold m
    rw [smul_apply, add_apply, measure_univ, measure_univ, smul_eq_mul,
      one_add_one_eq_two, ENNReal.inv_mul_cancel (by norm_num) (by finiteness)]
  have hmass {E : Set α} (hE : MeasurableSet E) :
      m.real E = (ρ.real (x ⁻¹' E) + ν.real E) / 2 := by
    unfold m
    rw [measureReal_def, smul_apply, add_apply, smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      Measure.map_apply hx hE, ENNReal.toReal_inv, ENNReal.toReal_ofNat, div_eq_inv_mul]
    rfl
  have happ := labelApprox_of_closed m Eq S he hm hc hs id measurable_id
  intro A ha
  by_contra! hbad
  let ε := (|ρ.real (x ⁻¹' A) - ν.real A| - 2/1000) / 2
  have hε : 0 < ε := div_pos (sub_pos.mpr hbad) (by norm_num)
  obtain ⟨k, B, hb, hB, hsmall⟩ :=
    (happ A ha (fun _ _ hst => by rw [hst]) ε hε).exists
  change m.real (A ∆ B) < ε at hsmall
  rw [hmass (ha.symmDiff hb)] at hsmall
  have h₁ := close_diff ρ (x ⁻¹' A) (x ⁻¹' B)
  rw [← Set.preimage_symmDiff] at h₁
  have h₂ := close_diff ν A B
  have h₃ := h k B hb hB
  have htotal : |ρ.real (x ⁻¹' A) - ν.real A| ≤
      ρ.real (x ⁻¹' (A ∆ B)) + ν.real (A ∆ B) + 2/1000 := by
    rw [abs_le] at h₁ h₂ h₃ ⊢
    constructor <;> linarith
  unfold ε at hsmall
  linarith

end BilateralAnchor

open MeasureTheory Filter
namespace BilateralAnchor

variable {α : Type} [TopologicalSpace α] [MeasurableSpace α]

/-- Coupling at a prescribed triple of coarse classes. The last condition
transfers null events of the original law to the conditional law. -/
def residueCoupling (R : α → α → Prop) (η : Measure (α × α × α))
    (ν₁ ν₂ ν₃ : Measure α) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ρ : Measure Ω) (_ : IsProbabilityMeasure ρ)
    (x y z : Ω → α),
    labelClose ρ x ν₁ ∧ labelClose ρ y ν₂ ∧ labelClose ρ z ν₃ ∧
    labelMix ρ R x y ∧ labelMix ρ R y z ∧ labelMix ρ R x z ∧
    ∀ P : α × α × α → Prop, (∀ᵐ r ∂η, P r) → ∀ᵐ w ∂ρ, P (x w, y w, z w)

def residueSampling (D : ResidueData α) (η : Bool → Measure (α × α × α)) : Prop :=
  ∀ k b,
    let u := D.coarse k b
    let v := D.coarse k (!b)
    let ν := D.law b
    let ξ := D.law (!b)
    let P := fun i j l => residueCoupling (D.same k) (η b) (layerCond ν u i)
      (layerCond ξ v j) (layerCond ν u l)
    (∀ i, layerReach D.K ξ ν v u (P i)) ∧
    (∀ j, layerReach D.K ν ν u u (fun i l => P i j l)) ∧
    (∀ l, layerReach D.K ν ξ u v (fun i j => P i j l))

omit [TopologicalSpace α] in
theorem layerReach.mono {V : Type} {K : ℝ} {ν ξ : Measure α} {u v : α → V}
    {P Q : V → V → Prop} (h : layerReach K ν ξ u v P) (hp : ∀ i j, P i j → Q i j) :
    layerReach K ν ξ u v Q := by
  obtain ⟨Ω,m,ρ,hρ,p,q,hp',hq,he⟩ := h
  exact ⟨Ω,m,ρ,hρ,p,q,hp',hq,he.mono fun w hw => hp _ _ hw⟩

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G]
  {μ : Measure G} {D : ResidueData α} {η : Bool → Measure (α × α × α)}

omit [TopologicalSpace α] in
theorem residueCoupling.avoid {R : α → α → Prop} {ν₁ ν₂ ν₃ : Measure α}
    {σ : Measure (α × α × α)} {A B C : α → Set G}
    (h : residueCoupling R σ ν₁ ν₂ ν₃)
    (he : ∀ᵐ r ∂σ, relationAvoid μ (A r.1) (B r.2.1) (C r.2.2)) :
    residueLaw μ R A B C ν₁ ν₂ ν₃ := by
  obtain ⟨Ω,m,ρ,hρ,x,y,z,hx,hy,hz,hxy,hyz,hxz,hs⟩ := h
  exact ⟨Ω,m,ρ,hρ,x,y,z,hx,hy,hz,hxy,hyz,hxz,hs _ he⟩

theorem residueSampling.avoid (h : residueSampling D η)
    {A : Bool → ℝ → α → Set G} {t v : ℝ}
    (he : ∀ b, ∀ᵐ r ∂η b, relationAvoid μ (A b (t-6*v) r.1)
      (A (!b) t r.2.1) (A b (t+6*v) r.2.2)) :
    pairAvoid μ D A t v := by
  intro k b
  obtain ⟨hx,hy,hz⟩ := h k b
  exact ⟨fun i => (hx i).mono (fun _ _ hc => hc.avoid (he b)),
    fun j => (hy j).mono (fun _ _ hc => hc.avoid (he b)),
    fun l => (hz l).mono (fun _ _ hc => hc.avoid (he b))⟩

end BilateralAnchor
