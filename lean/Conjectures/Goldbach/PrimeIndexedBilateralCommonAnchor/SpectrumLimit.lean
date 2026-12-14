import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumWindow
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.FixedWindow
import Mathlib

open Finset Filter Topology
namespace BilateralAnchor

/-- A sequence of windows sharing a common small-count condition in both
orientations, with the prime threshold fixed before the window grows. -/
def specSeq (d : ℕ → specFrame) : Prop :=
  Tendsto (fun k => (d k).N) atTop atTop ∧
  (∀ k, Even (d k).N ∧ (d k).t ∈ startBand (d k).N) ∧
  Tendsto (fun k => ((d k).M : ℝ) / H (d k).N) atTop (𝓝 1000) ∧
  (∀ q : ℕ, 0 < q → ∀ᶠ k in atTop, q ∣ (d k).M) ∧
  (∀ η : ℝ, 0 < η → ∀ᶠ P : ℕ in atTop, ∀ᶠ k : ℕ in atTop, ∀ j : Bool,
    0 ≤ (d k).count P j ∧ (d k).count P j ≤ η)

theorem spec_sequence (h : deficitSequence) (S : ℕ → ℕ → Finset ℕ)
    (hs : ∀ k : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop, Even N →
      S k N ⊆ startBand N ∧ δ * N ≤ ((S k N).card : ℝ)) :
    ∃ (d : ℕ → specFrame) (σ : ℕ → ℕ), specSeq d ∧ StrictMono σ ∧
      ∀ k, (d k).t ∈ S (σ k) (d k).N := by
  obtain ⟨b, t, m, hb, ht, hr, hq, hw⟩ := fixed_window_sequence h S hs
  obtain ⟨K, hK⟩ := eventually_atTop.1 (spec_ready hb (fun k => (ht k).2.2) hr)
  let σ (k : ℕ) := K + k
  have hσ : StrictMono σ := fun _ _ hlt => Nat.add_lt_add_left hlt K
  let d (k : ℕ) : specFrame := ⟨b (σ k), m (σ k), t (σ k), hK (σ k) (Nat.le_add_right _ _)⟩
  refine ⟨d, σ, ?_, hσ, fun k => (ht (σ k)).2.1⟩
  refine ⟨hb.comp hσ.tendsto_atTop, fun k => ⟨(ht (σ k)).1, (ht (σ k)).2.2⟩,
    hr.comp hσ.tendsto_atTop, fun q hpos => hσ.tendsto_atTop.eventually (hq q hpos), ?_⟩
  intro η he
  filter_upwards [eventually_ge_atTop 3, hw η he] with P hp hcount
  filter_upwards [hσ.tendsto_atTop.eventually hcount] with k hk
  exact (d k).count_bounds P hp η he hk

theorem specSeq.subseq {d : ℕ → specFrame} {σ : ℕ → ℕ}
    (h : specSeq d) (hσ : StrictMono σ) : specSeq (d ∘ σ) := by
  obtain ⟨hb, ht, hr, hq, hw⟩ := h
  refine ⟨hb.comp hσ.tendsto_atTop, fun k => ht (σ k), hr.comp hσ.tendsto_atTop,
    fun q hp => hσ.tendsto_atTop.eventually (hq q hp), ?_⟩
  intro η he
  filter_upwards [hw η he] with P hp
  exact hσ.tendsto_atTop.eventually hp

theorem specSeq.grow {d : ℕ → specFrame} (h : specSeq d) :
    Tendsto (fun k => (d k).M) atTop atTop := by
  refine tendsto_atTop_mono ?_ (height_tendsto.comp h.1)
  intro k
  change H (d k).N ≤ (d k).M
  have hM := (d k).ready.2.1
  omega

end BilateralAnchor

namespace BilateralAnchor

/-- A unit frequency, rational harmonics, and the two ranked lists. -/
abbrev specGenerator := Unit ⊕ ((ℕ × ℕ) ⊕ (Bool × ℕ))

abbrev specCode := FreeAbelianGroup specGenerator

theorem specCode_countable : Countable specCode := by infer_instance

def specOne : specCode := FreeAbelianGroup.of (.inl ())

def specRat (a q : ℕ) : specCode := FreeAbelianGroup.of (.inr (.inl (a, q)))

def specLabel (j : Bool) (i : ℕ) : specCode := FreeAbelianGroup.of (.inr (.inr (j, i)))

namespace specFrame

/-- Evaluate a finite integral combination of labels in the current cyclic group. -/
noncomputable def eval (d : specFrame) : specCode →+ ZMod d.M :=
  FreeAbelianGroup.lift (fun g : specGenerator => match g with
    | .inl _ => 1
    | .inr (.inl (a, q)) => ((a * (d.M / q) : ℕ) : ZMod d.M)
    | .inr (.inr (j, i)) => specAt (d.order j) i)

@[simp] theorem eval_specOne (d : specFrame) : d.eval specOne = 1 := by
  simp [eval, specOne]

@[simp] theorem eval_specRat (d : specFrame) (a q : ℕ) :
    d.eval (specRat a q) = ((a * (d.M / q) : ℕ) : ZMod d.M) := by
  simp [eval, specRat]

@[simp] theorem eval_specLabel (d : specFrame) (j : Bool) (i : ℕ) :
    d.eval (specLabel j i) = specAt (d.order j) i := by
  simp [eval, specLabel]

end specFrame
end BilateralAnchor

open Finset

namespace BilateralAnchor

noncomputable def specCoeffBound : Bool ⊕ ℕ → ℝ
  | .inl _ => 1 + specTail 0
  | .inr P => atomNorm (atomPrimes P)

theorem specCoeffBound_nonneg (j : Bool ⊕ ℕ) : 0 ≤ specCoeffBound j := by
  cases j with
  | inl _ => exact add_nonneg zero_le_one (specTail_nonneg 0)
  | inr P => exact zero_le_one.trans (atomNorm_one (atomPrimes P)
      fun _ hp => (mem_atomPrimes.mp hp).1)

namespace specFrame

noncomputable def coeff (d : specFrame) (j : Bool ⊕ ℕ) (c : specCode) : ℂ :=
  match j with
  | .inl i => specHat (d.weight i) (d.eval c)
  | .inr P => specHat (specGate P) (d.eval c)

@[simp] theorem coeff_inl (d : specFrame) (i : Bool) (c : specCode) :
    d.coeff (.inl i) c = specHat (d.weight i) (d.eval c) := rfl

@[simp] theorem coeff_inr (d : specFrame) (P : ℕ) (c : specCode) :
    d.coeff (.inr P) c = specHat (specGate P) (d.eval c) := rfl

/-- Each fixed coefficient index has a bound uniform in the window and the frequency. -/
theorem coeff_bound (d : specFrame) (j : Bool ⊕ ℕ) (c : specCode) :
    ‖d.coeff j c‖ ≤ specCoeffBound j := by
  cases j with
  | inl i =>
    rw [coeff_inl, specCoeffBound]
    rcases le_total ‖specHat (d.weight i) (d.eval c)‖ 1 with h | h
    · exact h.trans (le_add_of_nonneg_right (specTail_nonneg 0))
    have h3 : ‖specHat (d.weight i) (d.eval c)‖ ^ 3 ≤ specTail 0 := by
      refine le_trans ?_ (specRanked_total (d.ranked i))
      exact single_le_sum (f := fun x => ‖specHat (d.weight i) x‖ ^ 3)
        (fun _ _ => by positivity) (mem_univ (d.eval c))
    exact ((le_self_pow₀ h (by decide : (3 : ℕ) ≠ 0)).trans h3).trans
      (le_add_of_nonneg_left zero_le_one)
  | inr P =>
    rw [coeff_inr, specCoeffBound]
    have hM : 0 < (d.M : ℝ) := Nat.cast_pos.mpr (NeZero.pos d.M)
    have hb (n : ZMod d.M) : |specGate P n| ≤ atomNorm (atomPrimes P) := by
      rw [specGate, abs_mul, abs_of_nonneg (specPulse_bounds n).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (specPulse_bounds n).2).trans
        (specRough_le P n)
    refine (norm_specHat_le _ _).trans ((div_le_iff₀ hM).mpr ?_)
    refine (sum_le_sum fun n _ => hb n).trans_eq ?_
    rw [sum_const, nsmul_eq_mul, card_univ, ZMod.card, mul_comm]

end specFrame
end BilateralAnchor

open Finset Filter Topology

namespace BilateralAnchor

/-- Missing the first J ranked labels puts a frequency in the cubic tail. -/
theorem specFrame.coeff_le_tail (d : specFrame) (j : Bool) (c : specCode) (J : ℕ)
    (h : ∀ i ∈ range J, d.eval c ≠ d.eval (specLabel j i)) :
    ‖d.coeff (.inl j) c‖ ^ 3 ≤ specTail J := by
  let m := (d.order j).symm (d.eval c)
  have hr : J ≤ m.val := by
    by_contra! hlt
    apply h m.val (mem_range.mpr hlt)
    rw [specFrame.eval_specLabel, specAt_of_lt _ m.isLt]
    exact ((d.order j).apply_symm_apply (d.eval c)).symm
  rw [specFrame.coeff_inl]
  refine le_trans ?_ ((d.ranked j).2 J)
  exact single_le_sum (f := fun x => ‖specHat (d.weight j) x‖ ^ 3)
    (fun _ _ => by positivity) (mem_filter.mpr ⟨mem_univ (d.eval c), hr⟩)

/-- A code that eventually misses every fixed rank has vanishing coefficient. -/
theorem spec_hidden (d : ℕ → specFrame) (j : Bool) (c : specCode)
    (h : ∀ i : ℕ, ∀ᶠ k in atTop, (d k).eval c ≠ (d k).eval (specLabel j i)) :
    Tendsto (fun k => (d k).coeff (.inl j) c) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨J, hJ⟩ := (specTail_top.eventually (gt_mem_nhds (pow_pos hε 3))).exists
  filter_upwards [(eventually_all_finset (range J)).mpr (fun i _ => h i)] with k hk
  rw [dist_zero_right]
  by_contra! hle
  exact (not_le.mpr hJ) ((pow_le_pow_left₀ hε.le hle 3).trans
    ((d k).coeff_le_tail j c J hk))

end BilateralAnchor

open Filter
namespace BilateralAnchor

def specStable (d : ℕ → specFrame) : Prop :=
  ∀ c : specCode, (∀ᶠ k in atTop, (d k).eval c = 0) ∨ (∀ᶠ k in atTop, (d k).eval c ≠ 0)

def specKernel (d : ℕ → specFrame) : AddSubgroup specCode := {
  carrier := {c | ∀ᶠ k in atTop, (d k).eval c = 0}, add_mem' := by
    intro a b ha hb
    exact (Eventually.and ha hb).mono fun k hk => by
      rw [map_add, hk.1, hk.2, zero_add]
  zero_mem' := Eventually.of_forall fun _ => map_zero _
  neg_mem' := by
    intro a ha
    exact Eventually.mono ha fun k hk => by rw [map_neg, hk, neg_zero] }

abbrev specGroup (d : ℕ → specFrame) := specCode ⧸ specKernel d

def specClass (d : ℕ → specFrame) : specCode →+ specGroup d :=
  QuotientAddGroup.mk' (specKernel d)

theorem specClass_surjective (d : ℕ → specFrame) : Function.Surjective (specClass d) :=
  QuotientAddGroup.mk'_surjective (specKernel d)

theorem specGroup_countable (d : ℕ → specFrame) : Countable (specGroup d) := by
  infer_instance

theorem specClass_eq_zero (d : ℕ → specFrame) (c : specCode) :
    specClass d c = 0 ↔ ∀ᶠ k in atTop, (d k).eval c = 0 :=
  QuotientAddGroup.eq_zero_iff (N := specKernel d) c

theorem specClass_eq (d : ℕ → specFrame) (c c' : specCode) :
    specClass d c = specClass d c' ↔ ∀ᶠ k in atTop, (d k).eval c = (d k).eval c' := by
  simpa only [map_sub, sub_eq_zero] using specClass_eq_zero d (c-c')

theorem specStable.eventually_eq {d : ℕ → specFrame} (h : specStable d) (c c' : specCode) :
    ∀ᶠ k in atTop, ((d k).eval c = (d k).eval c' ↔ specClass d c = specClass d c') := by
  by_cases he : specClass d c = specClass d c'
  · exact ((specClass_eq d c c').mp he).mono fun k hk => iff_of_true hk he
  have hne : specClass d (c-c') ≠ 0 := by rwa [map_sub, sub_ne_zero]
  have hh := (h (c-c')).resolve_left (mt (specClass_eq_zero d _).mpr hne)
  filter_upwards [hh] with k hk
  rw [map_sub, sub_ne_zero] at hk
  exact iff_of_false hk he

theorem specSeq.label_injective {d : ℕ → specFrame} (h : specSeq d) (j : Bool) :
    Function.Injective (specClass d ∘ specLabel j) := by
  intro a b he
  have he' := (specClass_eq d (specLabel j a) (specLabel j b)).mp he
  obtain ⟨k, hk, ha, hb⟩ := (he'.and ((h.grow.eventually_gt_atTop a).and
    (h.grow.eventually_gt_atTop b))).exists
  have h₁ : a < Fintype.card (ZMod (d k).M) := by rwa [ZMod.card]
  have h₂ : b < Fintype.card (ZMod (d k).M) := by rwa [ZMod.card]
  rw [specFrame.eval_specLabel, specFrame.eval_specLabel, specAt_of_lt _ h₁,
    specAt_of_lt _ h₂] at hk
  exact congrArg Fin.val (((d k).order j).injective hk)

end BilateralAnchor

open Filter Topology Finset
namespace BilateralAnchor

def specResidues (d : ℕ → specFrame) : Prop :=
  ∀ q : ℕ, 0 < q → ∃ a b : ℕ, ∀ᶠ k in atTop, (d k).N % q = a ∧ (d k).t % q = b

def specLimits (d : ℕ → specFrame) (f : Bool ⊕ ℕ → specCode → ℂ) : Prop :=
  ∀ j c, Tendsto (fun k => (d k).coeff j c) atTop (𝓝 (f j c))

private theorem spec_residue_limit (q : ℕ) (hq : 0 < q) (x : ℕ → ℕ) (p : ℕ → Prop)
    (h : ∀ a, ∀ᶠ k in atTop, x k % q = a ↔ p a) :
    ∃ a, ∀ᶠ k in atTop, x k % q = a := by
  have h₀ := (eventually_all_finset (range q)).mpr (fun a _ => h a)
  obtain ⟨k,hk⟩ := h₀.exists
  exact ⟨x k % q, (h _).mono fun _ he =>
    he.mpr ((hk _ (mem_range.mpr (Nat.mod_lt _ hq))).mp rfl)⟩

/-- Simultaneously stabilize all integral relations and all residue data.
The complex coordinates include both window measures and every fixed gate. -/
theorem spec_extract (d : ℕ → specFrame) :
    ∃ σ : ℕ → ℕ, ∃ f : Bool ⊕ ℕ → specCode → ℂ, StrictMono σ ∧
      specStable (d ∘ σ) ∧ specResidues (d ∘ σ) ∧ specLimits (d ∘ σ) f := by
  let F := fun j : (Bool ⊕ ℕ) × specCode => fun k => (d k).coeff j.1 j.2
  let P : specCode ⊕ (Bool × ℕ × ℕ) → ℕ → Prop :=
    fun j k => match j with
    | .inl c => (d k).eval c = 0
    | .inr (false,q,a) => (d k).N % q = a
    | .inr (true,q,a) => (d k).t % q = a
  obtain ⟨σ,f,Q,hσ,hf,hQ⟩ := spec_diagonal F (fun j => specCoeffBound j.1)
    (fun j => Eventually.of_forall fun k => (d k).coeff_bound j.1 j.2) P
  refine ⟨σ,fun j c => f (j,c),hσ,?_,?_,fun j c => hf (j,c)⟩
  · intro c
    by_cases hc : Q (.inl c)
    · exact Or.inl ((hQ (.inl c)).mono fun k hk => hk.mpr hc)
    · exact Or.inr ((hQ (.inl c)).mono fun k hk h => hc (hk.mp h))
  · intro q hq
    obtain ⟨a,ha⟩ := spec_residue_limit q hq (fun k => (d (σ k)).N)
      (fun x => Q (.inr (false,q,x))) (fun x => hQ (.inr (false,q,x)))
    obtain ⟨b,hb⟩ := spec_residue_limit q hq (fun k => (d (σ k)).t)
      (fun x => Q (.inr (true,q,x))) (fun x => hQ (.inr (true,q,x)))
    exact ⟨a,b,ha.and hb⟩

end BilateralAnchor

open Filter Topology Finset
namespace BilateralAnchor

theorem specPrefix_limit (a : ℕ → ℕ → ℕ → ℕ → ℂ) (b : ℕ → ℕ → ℕ → ℂ)
    (h : ∀ i j m, Tendsto (fun n => a n i j m) atTop (𝓝 (b i j m))) (J : ℕ) :
    Tendsto (fun n => specPrefix J (a n)) atTop (𝓝 (specPrefix J b)) := by
  unfold specPrefix
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    tendsto_finsetSum _ fun m _ => h i j m

theorem spec_count_limit (d : ℕ → specFrame) (P : ℕ) (j : Bool)
    (hm : Tendsto (fun n => (d n).M) atTop atTop)
    (hq : ∀ᶠ n in atTop, specPeriod P ∣ (d n).M)
    (F : ℕ → ℕ → ℕ → ℂ)
    (hf : ∀ i k m, Tendsto (fun n => (d n).term P j i k m) atTop (𝓝 (F i k m))) :
    ∃ z : ℂ, Tendsto (fun n => ((d n).count P j:ℂ)) atTop (𝓝 z) ∧
      Tendsto (fun J => specPrefix J F) atTop (𝓝 z) := by
  refine spec_iterated _ (fun J n => specPrefix J ((d n).term P j)) _
    (specPrefix_limit _ _ hf) (fun J => specTruncError J * specGateCost P) ?_ ?_
  · simpa only [zero_mul] using specTruncError_top.mul_const (specGateCost P)
  · intro J
    filter_upwards [hq,hm.eventually_ge_atTop J] with n h hd
    exact (d n).approx P J j h hd

theorem spec_count_vanish (d : ℕ → specFrame)
    (hs : ∀ η : ℝ, 0 < η → ∀ᶠ P : ℕ in atTop, ∀ᶠ n in atTop, ∀ j : Bool,
      0 ≤ (d n).count P j ∧ (d n).count P j ≤ η)
    (j : Bool) (z : ℕ → ℂ) (hz : ∀ P,
      Tendsto (fun n => ((d n).count P j:ℂ)) atTop (𝓝 (z P))) :
    Tendsto z atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [hs _ (half_pos he)] with P h
  rw [dist_zero_right]
  apply lt_of_le_of_lt _ (half_lt_self he)
  apply le_of_tendsto (hz P).norm
  filter_upwards [h] with n hn
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hn j).1]
  exact (hn j).2

end BilateralAnchor

open Filter Topology
open scoped Classical

namespace BilateralAnchor

abbrev specData (d : ℕ → specFrame) := Bool ⊕ ℕ → specGroup d → ℂ

def specRepresents (d : ℕ → specFrame) (A : specData d) : Prop :=
  specLimits d (fun j c => A j (specClass d c))

theorem spec_descend {d : ℕ → specFrame} {f : Bool ⊕ ℕ → specCode → ℂ}
    (h : specLimits d f) : ∃ A : specData d, specRepresents d A := by
  have he (c c' : specCode) (hc : specClass d c = specClass d c') (j) : f j c = f j c' := by
    have ht : (fun k => (d k).coeff j c) =ᶠ[atTop] (fun k => (d k).coeff j c') := by
      filter_upwards [(specClass_eq d c c').mp hc] with k hk
      cases j <;> simp only [specFrame.coeff_inl,specFrame.coeff_inr,hk]
    exact tendsto_nhds_unique ((h j c).congr' ht) (h j c')
  let g := Function.surjInv (specClass_surjective d)
  refine ⟨fun j x => f j (g x),?_⟩
  intro j c
  have hh : specClass d (g (specClass d c)) = specClass d c :=
    Function.surjInv_eq (specClass_surjective d) _
  dsimp only
  rw [he _ _ hh j]
  exact h j c

noncomputable def specLimitTerm {d : ℕ → specFrame} (A : specData d)
    (P : ℕ) (j : Bool) (i k m : ℕ) : ℂ :=
  let x := specClass d (specLabel j i)
  let y := specClass d (specLabel j k)
  let z := specClass d (specLabel (!j) m)
  if x + y + z = 0 then
    A (.inl j) x * A (.inl j) y * A (.inl (!j)) z * A (.inr P) ((6:ℕ) • (x-y))
  else 0

theorem spec_term_limit {d : ℕ → specFrame} (hs : specStable d)
    {A : specData d} (ha : specRepresents d A) (P : ℕ) (j : Bool) (i k m : ℕ) :
    Tendsto (fun n => (d n).term P j i k m) atTop (𝓝 (specLimitTerm A P j i k m)) := by
  let x := specLabel j i
  let y := specLabel j k
  let z := specLabel (!j) m
  let v := (6:ℕ) • (x-y)
  have he := hs.eventually_eq (x+y+z) 0
  simp only [map_add,map_zero] at he
  have hm := (((ha (.inl j) x).mul (ha (.inl j) y)).mul (ha (.inl (!j)) z)).mul
    (ha (.inr P) v)
  change Tendsto _ _ (𝓝 (if specClass d x + specClass d y + specClass d z = 0 then
    A (.inl j) (specClass d x) * A (.inl j) (specClass d y) * A (.inl (!j)) (specClass d z) *
    A (.inr P) ((6:ℕ) • (specClass d x-specClass d y)) else 0))
  by_cases h : specClass d x + specClass d y + specClass d z = 0
  · rw [ite_eq_left h]
    dsimp only [v] at hm
    simp only [map_nsmul,map_sub] at hm
    refine hm.congr' ?_
    filter_upwards [he] with n hn
    have h₀ := hn.mpr h
    simp only [x,y,z,specFrame.eval_specLabel] at h₀
    simp only [specFrame.term,specRankTerm,ite_eq_left h₀,specFrame.coeff_inl,
      specFrame.coeff_inr,x,y,z,map_nsmul,map_sub,specFrame.eval_specLabel,nsmul_eq_mul,
      Nat.cast_ofNat]
  · rw [ite_eq_right h]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [he] with n hn
    have h₀ := mt hn.mp h
    simp only [x,y,z,specFrame.eval_specLabel] at h₀
    simp only [specFrame.term,specRankTerm,ite_eq_right h₀]

end BilateralAnchor

open Filter Topology
namespace BilateralAnchor

variable {d : ℕ → specFrame}

theorem specRepresents.outside {A : specData d} (ha : specRepresents d A)
    (hs : specStable d) (j : Bool) (x : specGroup d)
    (hx : ∀ i, x ≠ specClass d (specLabel j i)) : A (.inl j) x = 0 := by
  obtain ⟨c,rfl⟩ := specClass_surjective d x
  refine tendsto_nhds_unique (ha (.inl j) c) (spec_hidden d j c ?_)
  intro i
  exact (hs.eventually_eq c (specLabel j i)).mono fun k hk he => hx i (hk.mp he)

def specVanishing {d : ℕ → specFrame} (A : specData d) : Prop :=
  ∀ j : Bool, ∃ z : ℕ → ℂ, Tendsto z atTop (𝓝 0) ∧
    ∀ P : ℕ, Tendsto (fun k => ((d k).count P j:ℂ)) atTop (𝓝 (z P)) ∧
      Tendsto (fun J => specPrefix J (specLimitTerm A P j)) atTop (𝓝 (z P))

theorem specRepresents.vanish {A : specData d} (ha : specRepresents d A)
    (hd : specSeq d) (hs : specStable d) : specVanishing A := by
  intro j
  choose z hz ht using fun P => spec_count_limit d P j hd.grow
    (hd.2.2.2.1 _ (specPeriod_pos P)) _ (spec_term_limit hs ha P j)
  exact ⟨z,spec_count_vanish d hd.2.2.2.2 j z hz,fun P => ⟨hz P,ht P⟩⟩

/-- A failure of the lower bound forces simultaneous vanishing of the
two limiting spectral counts. The frequencies, coefficients, and residue
limits are obtained from one sequence for every fixed step threshold. -/
theorem spec_transfer (h : deficitSequence) (S : ℕ → ℕ → Finset ℕ)
    (hs : ∀ k : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop, Even N →
      S k N ⊆ startBand N ∧ δ * N ≤ ((S k N).card : ℝ)) :
    ∃ (d : ℕ → specFrame) (σ : ℕ → ℕ) (A : specData d),
      StrictMono σ ∧ (∀ k, (d k).t ∈ S (σ k) (d k).N) ∧
      specSeq d ∧ specStable d ∧ specResidues d ∧ specRepresents d A ∧ specVanishing A := by
  obtain ⟨w,τ,hw,hτ,ht⟩ := spec_sequence h S hs
  obtain ⟨ρ,f,hρ,he,hr,hf⟩ := spec_extract w
  obtain ⟨A,ha⟩ := spec_descend hf
  have hd := hw.subseq hρ
  exact ⟨w ∘ ρ,τ ∘ ρ,A,hτ.comp hρ,fun k => ht (ρ k),hd,he,hr,ha,ha.vanish hd he⟩

end BilateralAnchor

namespace BilateralAnchor

/-- At a period divisible by d*q, a d-th root of the sum of an integer
frequency and a rational frequency can have only d possible rational parts. -/
theorem spec_root (M d q a : ℕ) [NeZero M] (hd : 0 < d) (hq : 0 < q)
    (hdiv : d*q ∣ M) (m : ℤ) (x : ZMod M)
    (hx : (d : ZMod M)*x = (m : ZMod M) + ((a*(M/q) : ℕ) : ZMod M)) :
    (d : ℤ) ∣ m ∧ ∃ j : ℕ, j < d ∧
      x = ((m / (d : ℤ) : ℤ) : ZMod M) + (((a+j*q)*(M/(d*q)) : ℕ) : ZMod M) := by
  let K := M / (d*q)
  have hK : d*q*K = M := Nat.mul_div_cancel' hdiv
  have hdM : d ∣ M := dvd_trans (dvd_mul_right d q) hdiv
  have hqM : q ∣ M := dvd_trans (dvd_mul_left q d) hdiv
  have hpart : M/q = d*K := by
    apply Nat.eq_of_mul_eq_mul_left hq
    rw [Nat.mul_div_cancel' hqM, ← mul_assoc, mul_comm q d, hK]
  have hm : (d : ℤ) ∣ m := by
    have he := congrArg (ZMod.castHom hdM (ZMod d)) hx
    rw [map_mul, map_natCast, ZMod.natCast_self, zero_mul, map_add, map_intCast,
      map_natCast, hpart, Nat.cast_mul, Nat.cast_mul, ZMod.natCast_self,
      zero_mul, mul_zero, add_zero] at he
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd m d).mp he.symm
  refine ⟨hm, ?_⟩
  let b : ZMod M := ((m / (d : ℤ) : ℤ) : ZMod M)
  have hb : (d : ZMod M)*b = (m : ZMod M) := by
    simpa only [b, Int.cast_mul, Int.cast_natCast, mul_comm] using
      congrArg (fun z : ℤ => (z : ZMod M)) (Int.ediv_mul_cancel hm)
  let y : ZMod M := x - (b + (a : ZMod M)*K)
  have hy : (d : ZMod M)*y = 0 := by
    rw [show y = x - (b + (a : ZMod M)*K) from rfl,
      mul_sub, hx, mul_add, hb, hpart, Nat.cast_mul, Nat.cast_mul]
    ring
  have hL : d*(q*K) = M := by rw [← mul_assoc, hK]
  have hval : q*K ∣ y.val := by
    apply Nat.dvd_of_mul_dvd_mul_left hd
    rw [hL, ← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val, hy]
  obtain ⟨j,hj⟩ := hval
  have hjd : j < d := by
    by_contra! hge
    have hle := Nat.mul_le_mul_left (q*K) hge
    rw [mul_comm (q*K) d, hL, ← hj] at hle
    exact y.val_lt.not_ge hle
  refine ⟨j,hjd,?_⟩
  have hj' : y = ((q*K*j : ℕ) : ZMod M) := by rw [← hj, ZMod.natCast_zmod_val]
  change x = b + (((a+j*q)*K : ℕ) : ZMod M)
  rw [show x = y + (b + (a : ZMod M)*K) from (sub_add_cancel _ _).symm, hj']
  push_cast
  ring

end BilateralAnchor

open Filter

namespace BilateralAnchor

theorem specFrame.eval_base (D : specFrame) (m : ℤ) (a q : ℕ) :
    D.eval (m • specOne + specRat a q) = (m : ZMod D.M) + ((a*(D.M/q) : ℕ) : ZMod D.M) := by
  rw [map_add, map_zsmul, eval_specOne, eval_specRat, zsmul_eq_mul, mul_one]

private theorem spec_base_sum {M q r : ℕ} (hq : 0 < q) (hr : 0 < r)
    (h : q*r ∣ M) (a b : ℕ) :
    a*(M/q) + b*(M/r) = (a*r+b*q)*(M/(q*r)) := by
  have h₁ : M/q = r*(M/(q*r)) := by
    apply Nat.eq_of_mul_eq_mul_left hq
    rw [Nat.mul_div_cancel' (dvd_trans (dvd_mul_right q r) h), ← mul_assoc,
      Nat.mul_div_cancel' h]
  have h₂ : M/r = q*(M/(q*r)) := by
    apply Nat.eq_of_mul_eq_mul_left hr
    rw [Nat.mul_div_cancel' (dvd_trans (dvd_mul_left r q) h), ← mul_assoc, mul_comm r q,
      Nat.mul_div_cancel' h]
  rw [h₁, h₂]
  ring

/-- The subgroup of integer shifts and fixed rational frequencies. -/
def specBase (d : ℕ → specFrame) (hd : specSeq d) : AddSubgroup (specGroup d) := {
  carrier := {x | ∃ (m : ℤ) (a q : ℕ), 0 < q ∧ x = specClass d (m • specOne + specRat a q)}, add_mem' := by
    rintro _ _ ⟨m,a,q,hq,rfl⟩ ⟨l,b,r,hr,rfl⟩
    refine ⟨m+l,a*r+b*q,q*r,Nat.mul_pos hq hr,?_⟩
    rw [← map_add, specClass_eq]
    filter_upwards [hd.2.2.2.1 (q*r) (Nat.mul_pos hq hr)] with k hk
    rw [map_add, specFrame.eval_base, specFrame.eval_base, specFrame.eval_base, add_add_add_comm,
      Int.cast_add, ← Nat.cast_add, spec_base_sum hq hr hk]
  zero_mem' := by
    refine ⟨0,0,1,by decide,?_⟩
    symm
    apply (specClass_eq_zero d _).mpr
    exact Eventually.of_forall fun k => by rw [specFrame.eval_base]; simp
  neg_mem' := by
    rintro _ ⟨m,a,q,hq,rfl⟩
    refine ⟨-m,a*(q-1),q,hq,?_⟩
    rw [← map_neg, specClass_eq]
    filter_upwards [hd.2.2.2.1 q hq] with k hk
    have h₁ : a + a*(q-1) = a*q := by
      calc
        _ = a*(1+(q-1)) := by ring
        _ = _ := by rw [show 1 + (q-1) = q by omega]
    have h₂ : a*((d k).M/q) + a*(q-1)*((d k).M/q) = a*(d k).M := by
      rw [← add_mul, h₁, mul_assoc, Nat.mul_div_cancel' hk]
    rw [map_neg, specFrame.eval_base, specFrame.eval_base, Int.cast_neg,
      neg_eq_iff_add_eq_zero, add_add_add_comm, add_neg_cancel, zero_add,
      ← Nat.cast_add, h₂, Nat.cast_mul, ZMod.natCast_self, mul_zero] }

theorem mem_specBase {d : ℕ → specFrame} {hd : specSeq d} {x : specGroup d} :
    x ∈ specBase d hd ↔
      ∃ (m : ℤ) (a q : ℕ), 0 < q ∧ x = specClass d (m • specOne + specRat a q) := Iff.rfl

end BilateralAnchor

open Filter Finset

namespace BilateralAnchor

/-- For a stable sequence, if a positive multiple lies in the base subgroup,
the element itself lies in it. All possible roots are tested at the same
sufficiently late frame. -/
theorem spec_pure (d : ℕ → specFrame) (hd : specSeq d) (hs : specStable d) :
    ∀ n : ℕ, 0 < n → ∀ x : specGroup d, n • x ∈ specBase d hd → x ∈ specBase d hd := by
  intro n hn x hx
  obtain ⟨c,rfl⟩ := specClass_surjective d x
  obtain ⟨m,a,q,hq,he⟩ := mem_specBase.mp hx
  rw [← map_nsmul, specClass_eq] at he
  let r (j : ℕ) := (m / (n : ℤ)) • specOne + specRat (a+j*q) (n*q)
  have ht : ∀ᶠ k in atTop, ∀ j ∈ range n,
      (d k).eval c = (d k).eval (r j) ↔ specClass d c = specClass d (r j) :=
    (eventually_all_finset (range n)).mpr (fun j _ => hs.eventually_eq c (r j))
  obtain ⟨k,hdiv,hval,hstable⟩ :=
    ((hd.2.2.2.1 (n*q) (Nat.mul_pos hn hq)).and (he.and ht)).exists
  rw [map_nsmul, nsmul_eq_mul, specFrame.eval_base] at hval
  obtain ⟨_,j,hj,hroot⟩ := spec_root (d k).M n q a hn hq hdiv m ((d k).eval c) hval
  refine mem_specBase.mpr ⟨m / (n : ℤ), a+j*q, n*q, Nat.mul_pos hn hq,
    (hstable j (mem_range.mpr hj)).mp ?_⟩
  unfold r
  rwa [specFrame.eval_base]

end BilateralAnchor

open Filter
namespace BilateralAnchor

private theorem spec_base_exact_local (M : ℕ) (m m' : ℤ) (a q a' q' : ℕ)
    (hq : 0 < q) (hq' : 0 < q') (hdiv : q*q' ∣ M)
    (hM : q*q'*(m'-m).natAbs < M) :
    (m : ZMod M) + ((a*(M/q) : ℕ) : ZMod M) =
      (m' : ZMod M) + ((a'*(M/q') : ℕ) : ZMod M) ↔
    m = m' ∧ a*q' ≡ a'*q [MOD q*q'] := by
  let K := M / (q*q')
  have hK : q*q'*K = M := Nat.mul_div_cancel' hdiv
  have hk : (m'-m).natAbs < K := by
    apply lt_of_mul_lt_mul_left' (a := q*q')
    rwa [hK]
  have h₁ : M/q = q'*K := by
    apply Nat.eq_of_mul_eq_mul_left hq
    rw [Nat.mul_div_cancel' (dvd_trans (dvd_mul_right q q') hdiv), ← mul_assoc, hK]
  have h₂ : M/q' = q*K := by
    apply Nat.eq_of_mul_eq_mul_left hq'
    rw [Nat.mul_div_cancel' (dvd_trans (dvd_mul_left q' q) hdiv), ← mul_assoc, mul_comm q' q, hK]
  rw [h₁, h₂, ← mul_assoc a, ← mul_assoc a']
  have hrat : (((a*q'*K : ℕ) : ZMod M) = ((a'*q*K : ℕ) : ZMod M)) ↔
      a*q' ≡ a'*q [MOD q*q'] := by
    rw [ZMod.natCast_eq_natCast_iff, ← hK, Nat.ModEq.mul_right_cancel_iff' (by omega : K ≠ 0)]
  constructor
  · intro he
    have hd : K ∣ M := hK ▸ dvd_mul_left K (q*q')
    have hi := congrArg (ZMod.castHom hd (ZMod K)) he
    simp only [map_add, map_intCast, map_mul, map_natCast, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero] at hi
    have hm : m = m' := by
      have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hi
      exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd
        (by simpa only [Int.natAbs_natCast] using hk))).symm
    rw [hm] at he
    exact ⟨hm, hrat.mp (add_left_cancel he)⟩
  · rintro ⟨rfl, he⟩
    rw [hrat.mpr he]

/-- Integer shifts and fixed rational harmonics have no further relations
once the periods grow and are eventually divisible by every fixed denominator. -/
theorem spec_base_eq {d : ℕ → specFrame} (h : specSeq d) (m m' : ℤ)
    (a q a' q' : ℕ) (hq : 0 < q) (hq' : 0 < q') :
    specClass d (m • specOne + specRat a q) =
      specClass d (m' • specOne + specRat a' q') ↔
    m = m' ∧ a*q' ≡ a'*q [MOD q*q'] := by
  rw [specClass_eq]
  have ht := (h.2.2.2.1 (q*q') (Nat.mul_pos hq hq')).and
    (h.grow.eventually_gt_atTop (q*q'*(m'-m).natAbs))
  simp only [specFrame.eval_base]
  constructor
  · intro he
    obtain ⟨k, ⟨hd, hl⟩, hk⟩ := (ht.and he).exists
    exact (spec_base_exact_local _ _ _ _ _ _ _ hq hq' hd hl).mp hk
  · intro he
    exact ht.mono fun k hk => (spec_base_exact_local _ _ _ _ _ _ _ hq hq' hk.1 hk.2).mpr he

theorem spec_base_zero {d : ℕ → specFrame} (h : specSeq d) (m : ℤ)
    (a q : ℕ) (hq : 0 < q) :
    specClass d (m • specOne + specRat a q) = 0 ↔ m = 0 ∧ q ∣ a := by
  have hz : specClass d ((0 : ℤ) • specOne + specRat 0 1) = 0 := by
    rw [specClass_eq_zero]
    exact Eventually.of_forall fun k => by rw [specFrame.eval_base]; simp
  simpa only [hz, mul_one, zero_mul, Nat.modEq_zero_iff_dvd] using
    spec_base_eq h m 0 a q 0 1 hq (by decide)

end BilateralAnchor

open Finset Filter Topology

namespace BilateralAnchor

variable {d : ℕ → specFrame}

/-- A finite set of distinct classes eventually has distinct evaluations. -/
theorem specStable.eventually_injOn (h : specStable d)
    (r : specGroup d → specCode) (hr : ∀ x, specClass d (r x) = x)
    (S : Finset (specGroup d)) :
    ∀ᶠ n in atTop, Set.InjOn (fun x => (d n).eval (r x)) (S : Set (specGroup d)) := by
  have hp : ∀ᶠ n in atTop, ∀ x ∈ S, ∀ y ∈ S,
      ((d n).eval (r x) = (d n).eval (r y) ↔ specClass d (r x) = specClass d (r y)) :=
    (eventually_all_finset S).mpr fun x _ =>
      (eventually_all_finset S).mpr fun y _ => h.eventually_eq (r x) (r y)
  filter_upwards [hp] with n hn
  intro x hx y hy he
  exact (hr x).symm.trans (((hn x hx y hy).mp he).trans (hr y))

/-- Uniform power-sum bounds descend to the stable quotient. -/
theorem spec_sum_limits (h : specStable d) (F : ∀ n : ℕ, ZMod (d n).M → ℂ)
    {A : specGroup d → ℂ} (hc : ∀ c : specCode,
      Tendsto (fun n => F n ((d n).eval c)) atTop (𝓝 (A (specClass d c))))
    (p C : ℝ) (hp : 0 < p) (hf : ∀ᶠ n in atTop, (∑ x, ‖F n x‖ ^ p) ≤ C) :
    Summable (fun x => ‖A x‖ ^ p) ∧ (∑' x, ‖A x‖ ^ p) ≤ C := by
  let r := Function.surjInv (specClass_surjective d)
  have hr (x : specGroup d) : specClass d (r x) = x :=
    Function.surjInv_eq (specClass_surjective d) x
  have hb (S : Finset (specGroup d)) : (∑ x ∈ S, ‖A x‖ ^ p) ≤ C := by
    have ht : Tendsto (fun n => ∑ x ∈ S, ‖F n ((d n).eval (r x))‖ ^ p) atTop
        (𝓝 (∑ x ∈ S, ‖A x‖ ^ p)) := by
      refine tendsto_finsetSum S fun x _ => ?_
      have hx := hc (r x)
      rw [hr] at hx
      exact hx.norm.rpow_const (.inr hp.le)
    apply le_of_tendsto ht
    filter_upwards [h.eventually_injOn r hr S, hf] with n hn hF
    calc
      _ = ∑ y ∈ S.image (fun x => (d n).eval (r x)), ‖F n y‖ ^ p :=
        (sum_image hn).symm
      _ ≤ ∑ y, ‖F n y‖ ^ p := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        fun _ _ _ => Real.rpow_nonneg (norm_nonneg _) _
      _ ≤ C := hF
  have hs : Summable (fun x => ‖A x‖ ^ p) :=
    summable_of_sum_le (fun _ => Real.rpow_nonneg (norm_nonneg _) _) hb
  exact ⟨hs, hs.tsum_le_of_sum_le hb⟩

theorem spec_weight_sum_limits (h : specStable d) (j : Bool) {A : specGroup d → ℂ}
    (hc : ∀ c : specCode,
      Tendsto (fun n => (d n).coeff (.inl j) c) atTop (𝓝 (A (specClass d c)))) :
    Summable (fun x => ‖A x‖ ^ (5/2 : ℝ)) ∧
      (∑' x, ‖A x‖ ^ (5/2 : ℝ)) ≤ specRestriction :=
  spec_sum_limits h (fun n => specHat ((d n).weight j)) hc (5/2) specRestriction
    (by norm_num) (Eventually.of_forall fun n => ((d n).control j).1)

theorem spec_gate_sum_limits (h : specStable d) (hs : specSeq d) (P : ℕ)
    {A : specGroup d → ℂ} (hc : ∀ c : specCode,
      Tendsto (fun n => (d n).coeff (.inr P) c) atTop (𝓝 (A (specClass d c)))) :
    Summable (fun x => ‖A x‖) ∧ (∑' x, ‖A x‖) ≤ specGateCost P := by
  have hf : ∀ᶠ n in atTop, (∑ x : ZMod (d n).M, ‖specHat (specGate P) x‖ ^ (1 : ℝ))
      ≤ specGateCost P := by
    filter_upwards [hs.2.2.2.1 _ (specPeriod_pos P)] with n hn
    simp only [Real.rpow_one]
    exact specGate_norm P hn
  simpa only [Real.rpow_one] using
    (spec_sum_limits h (fun _ => specHat (specGate P)) (A := A) hc 1 (specGateCost P)
      zero_lt_one hf)

end BilateralAnchor
