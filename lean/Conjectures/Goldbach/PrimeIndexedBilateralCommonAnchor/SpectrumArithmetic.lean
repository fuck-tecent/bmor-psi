import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumCoupling
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumExchange
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.GridCost

open Filter Topology MeasureTheory
namespace BilateralAnchor

noncomputable def specMainFreq (M : ℕ) (m : ℤ) (r q : ℕ) : ZMod M :=
  (m : ZMod M) + ((r*(M/q) : ℕ) : ZMod M)

def specMajorLimit (d : ℕ → specFrame) (a : specResidueGroup) (t : ℝ) (u : specArray d) : Prop :=
  ∀ (m : ℤ) (r q : ℕ) [NeZero q], Tendsto (fun k =>
    specHat (u k) (specMainFreq (d k).M m r q)) atTop (𝓝 ((t:ℂ) * specMainTerm a m r q))

variable {d : ℕ → specFrame} {hd : specSeq d} {u : specArray d} {t : ℝ}
    {ρ : Measure specResidueGroup} {a : specResidueGroup}

theorem specMajorLimit.base (h : specMajorLimit d a t u) (e : specEmbedding d hd)
    [IsFiniteMeasure ρ] (hρ : specProfile (specBad a) ρ)
    (α : Measure (ℕ → Solo)) [IsProbabilityMeasure α]
    (c : specCode) (hc : specClass d c ∈ specBase d hd) :
    Tendsto (fun k => specHat (u k) ((d k).eval c)) atTop
      (𝓝 ((t:ℂ) * specMoment (e.reference (specArchLaw.prod ρ) α) c)) := by
  obtain ⟨m,r,q,hq,he⟩ := hc
  let : NeZero q := ⟨hq.ne'⟩
  rw [e.main_term α hρ c m r q he]
  apply (h m r q).congr'
  filter_upwards [(specClass_eq d _ _).mp he] with k hk
  rw [hk,specFrame.eval_base]
  rfl

theorem specHat_cancel {M : ℕ} [NeZero M] (f g : ZMod M → ℝ) (r : ZMod M) :
    specHat (fun x => f x + g x) r - specHat g r = specHat f r := by
  simp only [specHat,Complex.ofReal_add,add_mul,Finset.sum_add_distrib,add_div,add_sub_cancel_right]

end BilateralAnchor

open Filter Topology MeasureTheory Finset

namespace BilateralAnchor

/-- Each fixed positive Fourier threshold confines the large coefficients
to finitely many bounded-denominator major arcs, uniformly along the frames. -/
def specMinor (w : ℕ → specFrame) (s : specArray w) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ᶠ k in atTop, ∀ r : ZMod (w k).M,
    ε ≤ ‖specHat (s k) r‖ → ∃ q : ℕ, 0 < q ∧ q ≤ B ∧
      min (q • r).val (-(q • r)).val ≤ B

variable {w : ℕ → specFrame}

theorem specMinor.zero {s : specArray w} (h : specMinor w s) (hd : specSeq w)
    (hs : specStable w) (c : specCode) (hc : specClass w c ∉ specBase w hd) :
    Tendsto (fun k => specHat (s k) ((w k).eval c)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨B, hB⟩ := h ε hε
  have hoff : ∀ᶠ k in atTop, ∀ q ∈ Ioc 0 B,
      B < min (q • (w k).eval c).val (-(q • (w k).eval c)).val :=
    (eventually_all_finset _).mpr fun q hq =>
      spec_off_base_min w hd hs c hc q (mem_Ioc.mp hq).1 B
  filter_upwards [hB, hoff] with k hk ht
  rw [dist_zero_right]
  by_contra! hlarge
  obtain ⟨q,hq,hqB,hr⟩ := hk _ hlarge
  exact (ht q (mem_Ioc.mpr ⟨hq,hqB⟩)).not_ge hr

theorem specEmbedding.reference_off {hd : specSeq w} (e : specEmbedding w hd)
    (ρ : Measure specBaseAxis) [IsFiniteMeasure ρ] (c : specCode)
    (hc : specClass w c ∉ specBase w hd) :
    specMoment (e.reference ρ specHaar) c = 0 :=
  e.reference_away ρ specHaar c hc

end BilateralAnchor

open Filter Topology Finset

namespace BilateralAnchor

variable {d : ℕ → specFrame} {a : specResidueGroup}

/-- The zero frequency sees only the length of the archimedean interval. -/
theorem specMainTerm_zero (a : specResidueGroup) : specMainTerm a 0 0 1 = 1 / 2 := by
  have hp (x : ZMod 1) : specLocalProd (specSingle (specBad a)) 1 x = 1 := by
    rw [← ZMod.natCast_zmod_val x, specLocalProd_natCast, Nat.primeFactors_one, prod_empty]
  have ht : specHat (specLocalProd (specSingle (specBad a)) 1) ((0 : ℕ) : ZMod 1) = 1 := by
    rw [Nat.cast_zero, specHat_zero]
    simp only [hp, sum_const, card_univ, ZMod.card, one_smul, Nat.cast_one, div_one,
      Complex.ofReal_one]
  rw [specMainTerm, ht, mul_one]
  norm_num [specWave, intervalIntegral.integral_const, Complex.real_smul]

theorem specMajorLimit.zero {t : ℝ} {u : specArray d} (h : specMajorLimit d a t u) :
    Tendsto (fun k => (∑ x, u k x) / ((d k).M : ℝ)) atTop (𝓝 (t / 2)) := by
  have ht := h 0 0 1
  simp only [specMainFreq, Int.cast_zero, zero_mul, Nat.cast_zero, zero_add,
    specHat_zero, specMainTerm_zero, ← mul_div_assoc, mul_one] at ht
  simpa only [Function.comp_def, Complex.ofReal_re, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_div] using (Complex.continuous_re.tendsto _).comp ht

theorem spec_major_pos {l : ℕ → ℕ → ℕ → ℝ} {w s e : specArray d}
    (hw : specMajorLimit d a 1 w) (hs : specMajorLimit d a (Cost.signedMass l) s)
    (he : specMajorLimit d a (Cost.loss l) e)
    (hb : ∀ᶠ k in atTop, ∀ x, w k x ≤ s k x + e k x) (hl : specBoxes l) :
    0 ≤ Cost.signedMass l := by
  have hmass : (1 : ℝ) / 2 ≤ Cost.signedMass l / 2 + Cost.loss l / 2 := by
    apply le_of_tendsto_of_tendsto hw.zero (hs.zero.add he.zero)
    filter_upwards [hb] with k hk
    rw [← add_div, ← sum_add_distrib]
    exact div_le_div_of_nonneg_right (sum_le_sum fun x _ => hk x) (Nat.cast_nonneg _)
  have hu := Cost.upper_budget l (fun i j k h => (hl i j k h).2)
  linarith only [hmass, hu]

end BilateralAnchor

open Finset Filter

namespace BilateralAnchor

noncomputable def specV (N : ℕ) := ⌊Real.rpow (N:ℝ) (99/1000:ℝ)⌋₊
noncomputable def specU (N : ℕ) := ⌊Real.rpow (N:ℝ) (137/1000:ℝ)⌋₊
noncomputable def specW (N : ℕ) := ⌊Real.rpow (N:ℝ) (274/1000:ℝ)⌋₊

/-- Count distinct prime factors in a half-open interval. -/
def specCount (n L R : ℕ) := (n.primeFactors.filter fun p => L < p ∧ p ≤ R).card

noncomputable def specSignedFactor (N n : ℕ) : ℝ :=
  Cost.signedWeight (specCount n (specV N) (specU N)) (specCount n (specU N) (specW N))

noncomputable def specSigned (N n : ℕ) : ℝ :=
  if ∀ p ∈ n.primeFactors, specV N < p then Real.log N * specSignedFactor N n else 0

noncomputable def specLossWeight (N n : ℕ) : ℝ := max 0 (-specSigned N n)

theorem specLossWeight_nonneg (N n : ℕ) : 0 ≤ specLossWeight N n := le_max_left _ _

theorem spec_signed_add_loss_nonneg (N n : ℕ) :
    0 ≤ specSigned N n + specLossWeight N n := by
  rw [add_comm]
  exact neg_le_iff_add_nonneg.mp (show -specSigned N n ≤ specLossWeight N n from le_max_right _ _)

theorem spec_signed_major (N n : ℕ) (hn : n ≤ N) (hp : specV N < n)
    (hw : specW N < n) (hu : specU N < n) :
    w n ≤ specSigned N n + specLossWeight N n := by
  by_cases h : n.Prime
  · have hz (L R : ℕ) (hr : R < n) : specCount n L R = 0 := by
      rw [specCount, h.primeFactors, filter_singleton, ite_eq_right
        (show ¬ (L < n ∧ n ≤ R) from fun hh => hr.not_ge hh.2), card_empty]
    have hs : ∀ p ∈ n.primeFactors, specV N < p := by simpa [h.primeFactors] using hp
    have he : specSigned N n = Real.log N := by
      rw [specSigned, ite_eq_left hs, specSignedFactor, hz _ _ hu, hz _ _ hw,
        show Cost.signedWeight 0 0 = 1 by norm_num [Cost.signedWeight], mul_one]
    rw [w, ite_eq_left h, he]
    exact (Real.log_le_log (Nat.cast_pos.mpr h.pos) (Nat.cast_le.mpr hn)).trans
      (le_add_of_nonneg_right (specLossWeight_nonneg _ _))
  rw [w, ite_eq_right h]
  exact spec_signed_add_loss_nonneg _ _

def specIndex (d : specFrame) (j : Bool) (x : ZMod d.M) : ℕ :=
  if j then d.N - (d.t + x.val) else d.t + x.val

namespace specFrame

noncomputable def signed (d : specFrame) (j : Bool) : ZMod d.M → ℝ :=
  specCut fun x => specSigned d.N (specIndex d j x)

noncomputable def lossWeight (d : specFrame) (j : Bool) : ZMod d.M → ℝ :=
  specCut fun x => specLossWeight d.N (specIndex d j x)

theorem weight_eq_cut (d : specFrame) (j : Bool) :
    d.weight j = specCut (fun x => w (specIndex d j x)) := by
  cases j <;> rfl

theorem lossWeight_nonneg (d : specFrame) (j : Bool) (x : ZMod d.M) :
    0 ≤ d.lossWeight j x :=
  (specCut_bounds (fun x => specLossWeight_nonneg d.N (specIndex d j x)) x).1

theorem signed_add_loss_nonneg (d : specFrame) (j : Bool) (x : ZMod d.M) :
    0 ≤ d.signed j x + d.lossWeight j x := by
  unfold signed lossWeight specCut
  split
  · exact spec_signed_add_loss_nonneg _ _
  · simp

end specFrame

private theorem spec_power_small (r : ℝ) (hr : r < 1) :
    ∀ᶠ N : ℕ in atTop, 8 * ⌊Real.rpow (N : ℝ) r⌋₊ ≤ N := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hr)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_ge_atTop 8, eventually_ge_atTop 1] with N he hn
  change (8 : ℝ) ≤ (N : ℝ) ^ (1 - r) at he
  have hp : 0 < (N : ℝ) := Nat.cast_pos.mpr hn
  have hm : (8 : ℝ) * ⌊Real.rpow (N : ℝ) r⌋₊ ≤ N := by
    calc
      _ ≤ (N : ℝ) ^ (1-r) * (N : ℝ) ^ r :=
        mul_le_mul he (Nat.floor_le (Real.rpow_nonneg hp.le _))
          (Nat.cast_nonneg _) (by positivity)
      _ = N := by rw [← Real.rpow_add hp, sub_add_cancel, Real.rpow_one]
  exact_mod_cast hm

theorem specSeq.index_rows {d : ℕ → specFrame} (hd : specSeq d) :
    ∀ᶠ k in atTop, ∀ j x, specIndex (d k) j x ∈ rows (d k).N := by
  filter_upwards [hd.1.eventually twin_size] with k hk
  intro j x
  have hm := (d k).ready.2.2.1
  have he := hk.2 (d k).M (by omega) (d k).t (hd.2.1 k).2 x.val (mem_range.mpr x.val_lt)
  cases j
  · exact he.1
  · exact he.2

theorem specSeq.signed_major {d : ℕ → specFrame} (hd : specSeq d) :
    ∀ᶠ k in atTop, ∀ j x, (d k).weight j x ≤ (d k).signed j x + (d k).lossWeight j x := by
  filter_upwards [hd.index_rows, hd.1.eventually (eventually_ge_atTop 20),
    hd.1.eventually (spec_power_small (99/1000) (by norm_num)),
    hd.1.eventually (spec_power_small (137/1000) (by norm_num)),
    hd.1.eventually (spec_power_small (274/1000) (by norm_num))] with k hk hn hv hu hw
  intro j x
  have hrow := mem_Icc.mp (hk j x)
  change 8 * specV (d k).N ≤ (d k).N at hv
  change 8 * specU (d k).N ≤ (d k).N at hu
  change 8 * specW (d k).N ≤ (d k).N at hw
  rw [specFrame.weight_eq_cut]
  unfold specFrame.signed specFrame.lossWeight specCut
  split
  · exact spec_signed_major _ _ (by omega) (by omega) (by omega) (by omega)
  · simp

end BilateralAnchor

open MeasureTheory Filter Topology
namespace BilateralAnchor

variable {d : ℕ → specFrame} {hd : specSeq d} {j : Bool}
  {ρ : Measure specResidueGroup} [IsFiniteMeasure ρ] {a : specResidueGroup}

theorem specMajorLimit.sieve (e : specEmbedding d hd) (hs : specStable d)
    (hρ : specProfile (specBad a) ρ)
    {m l : ℝ} (s v : specArray d)
    (hw : specMajorLimit d a 1 (fun k => (d k).weight j))
    (ht : specMajorLimit d a m s) (he : specMajorLimit d a l v)
    (hm : specMinor d s)
    (hb : ∀ᶠ k in atTop, ∀ x, (d k).weight j x ≤ s k x + v k x)
    (hp : ∀ k x, 0 ≤ s k x + v k x) (hv : ∀ k x, 0 ≤ v k x) :
    specSieveInput d hd j (e.reference (specArchLaw.prod ρ) specHaar)
      m l (fun k x => s k x + v k x) v := by
  refine ⟨hb,hp,hv,?_,he.base e hρ specHaar,?_⟩
  · intro c hc
    have ht' := hw.base e hρ specHaar c hc
    rw [Complex.ofReal_one,one_mul] at ht'
    exact ht'
  · intro c
    suffices h : Tendsto (fun k => specHat (s k) ((d k).eval c)) atTop
        (𝓝 ((m:ℂ) * specMoment (e.reference (specArchLaw.prod ρ) specHaar) c)) from
      h.congr' (Eventually.of_forall fun k => (specHat_cancel (s k) (v k) ((d k).eval c)).symm)
    by_cases hc : specClass d c ∈ specBase d hd
    · exact ht.base e hρ specHaar c hc
    · rw [e.reference_off _ _ hc,mul_zero]
      exact hm.zero hd hs _ hc

end BilateralAnchor

open Filter Topology Finset MeasureTheory
namespace BilateralAnchor

def specTypical (d : ℕ → specFrame) (a : Bool → specResidueGroup) (l : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ j : Bool, specMajorLimit d (a j) 1 (fun k => (d k).weight j) ∧
    specMajorLimit d (a j) (Cost.signedMass l) (fun k => (d k).signed j) ∧
    specMajorLimit d (a j) (Cost.loss l) (fun k => (d k).lossWeight j) ∧
    specMinor d (fun k => (d k).signed j)

theorem specTypical.arithmetic (S : ℕ → ℕ → Finset ℕ)
    (h : ∀ (d : ℕ → specFrame) (σ : ℕ → ℕ), StrictMono σ →
      (∀ k, (d k).t ∈ S (σ k) (d k).N) → specSeq d →
      ∀ a : Bool → specResidueGroup, specOffsets d a →
        ∃ l, specBoxes l ∧ specTypical d a l) :
    specArithmetic S := by
  intro d σ hσ ht hd hs hr e
  obtain ⟨a,ha⟩ := spec_offsets hd hr
  obtain ⟨l,hl,hf⟩ := h d σ hσ ht hd a ha
  choose ρ hρ hp using fun j => spec_profile_exists (a j)
  let hfin : ∀ j, IsFiniteMeasure (ρ j) := fun j => inferInstance
  have hb (j : Bool) := hd.signed_major.mono (fun k hk => hk j)
  obtain ⟨hw,hu,hv,_⟩ := hf false
  refine ⟨ρ,l,hfin,specProfile.sampling ha.1 hp,hl,
    spec_major_pos hw hu hv (hb false) hl,?_⟩
  intro j
  obtain ⟨hw,hu,hv,hm⟩ := hf j
  exact ⟨_,_,specMajorLimit.sieve e hs (hp j)
    (fun k => (d k).signed j) (fun k => (d k).lossWeight j) hw hu hv hm
    (hb j) (fun k => (d k).signed_add_loss_nonneg j) (fun k => (d k).lossWeight_nonneg j)⟩

end BilateralAnchor

open Finset Filter Topology MeasureTheory

namespace BilateralAnchor

def specProgressions (d : ℕ → specFrame) (a : specResidueGroup) (t : ℝ) (u : specArray d) : Prop :=
  ∀ (m : ℤ) (q : ℕ) [NeZero q] (b : ZMod q), Tendsto (fun k =>
    (∑ x : ZMod (d k).M, if (x.val : ZMod q) = b then
      (u k x : ℂ) * specWave ((x.val : ℝ) / (d k).M * m) else 0) / ((d k).M : ℂ))
    atTop (𝓝 ((t : ℂ) * (∫ y : ℝ in (1/4 : ℝ)..3/4, specWave (y*m)) *
      (specLocalProd (specSingle (specBad a)) q b : ℂ) / q))

private theorem spec_residue_phase (q : ℕ) [NeZero q] (n r : ℕ) :
    specWave ((n : ℝ) * r / q) = ZMod.stdAddChar ((n : ZMod q) * (r : ZMod q)) := by
  have he : (n : ZMod q) * (r : ZMod q) = (((n : ℤ) * r : ℤ) : ZMod q) := by
    rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
  rw [he, ZMod.stdAddChar_coe, specWave, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_natCast, Complex.ofReal_natCast, Complex.ofReal_natCast,
    Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ← mul_div_assoc]

theorem spec_main_residue (D : specFrame) (u : ZMod D.M → ℝ) (m : ℤ) (r q : ℕ)
    [NeZero q] (hq : q ∣ D.M) :
    (∑ b : ZMod q, ((∑ x : ZMod D.M, if (x.val : ZMod q) = b then
      (u x : ℂ) * specWave ((x.val : ℝ) / D.M * m) else 0) / (D.M : ℂ)) *
      ZMod.stdAddChar (b * (r : ZMod q))) = specHat u (specMainFreq D.M m r q) := by
  simp_rw [div_mul_eq_mul_div (_ : ℂ), sum_mul]
  rw [← sum_div, sum_comm, specHat]
  refine congrArg (fun z : ℂ => z / (D.M : ℂ)) (sum_congr rfl fun x _ => ?_)
  have he := spec_base_phase D m r q hq x
  rw [specFrame.eval_base, spec_residue_phase] at he
  rw [specMainFreq, he]
  simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, mul_assoc]

theorem specProgressions.major {d : ℕ → specFrame} {a : specResidueGroup} {t : ℝ}
    {u : specArray d} (h : specProgressions d a t u) (hd : specSeq d) :
    specMajorLimit d a t u := by
  intro m r q _
  have he : (∑ b : ZMod q, ((t : ℂ) * (∫ y : ℝ in (1/4 : ℝ)..3/4, specWave (y*m)) *
      (specLocalProd (specSingle (specBad a)) q b : ℂ) / q) *
        ZMod.stdAddChar (b * (r : ZMod q))) = (t : ℂ) * specMainTerm a m r q := by
    rw [specMainTerm, specHat, ← mul_assoc, ← mul_div_assoc, mul_sum, sum_div]
    refine sum_congr rfl fun b _ => ?_
    rw [div_mul_eq_mul_div, mul_assoc ((t : ℂ) * _)]
  rw [← he]
  have hs := tendsto_finsetSum (univ : Finset (ZMod q)) (fun b _ =>
    (h m q b).mul_const (ZMod.stdAddChar (b * (r : ZMod q))))
  apply hs.congr'
  filter_upwards [hd.2.2.2.1 q (NeZero.pos q)] with k hk
  exact spec_main_residue (d k) (u k) m r q hk

end BilateralAnchor
