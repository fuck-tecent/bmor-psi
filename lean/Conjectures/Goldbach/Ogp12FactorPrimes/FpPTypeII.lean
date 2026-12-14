import Conjectures.Goldbach.Ogp12FactorPrimes.FpPSecond
import Conjectures.Goldbach.Ogp12FactorWeighted.FwAPartition
import Conjectures.Goldbach.Ogp12FiPrimes.Core

/- Adapts the first-coordinate deweighting from Ogp12FiPrimes.TypeII
   to the grouped line estimate of Ogp12FactorWeighted. Both are based on
   OurGoldbachProofs/fouvry-iwaniec-bv-and-artin, Apache-2.0. -/
namespace Conjectures.Goldbach.Ogp12FactorPrimes_aux

open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Conjectures.Goldbach.Ogp12FactorWeighted_aux
open Conjectures.Goldbach.Ogp12FiPrimes_aux
open Finset Filter ArithmeticFunction
open GaussianChen (gnorm)
open Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
noncomputable section

def fpBilinear (X α β : ℝ) (q c : ℕ) := ∑ p ∈ fwGaussianPairs X α β q c,
  (moebius (gnorm p.1) : ℝ) * beta (fwSmallCut X β) (gnorm p.2)

def fpIndexWeight (X β : ℝ) (i : Σ _ : ℕ × ℤ, ℕ) : ℝ :=
  (moebius i.2 : ℝ) * beta (fwSmallCut X β) (normSq i.1 / i.2)

lemma fpSecondSum_eq_indices (X α β : ℝ) (q c : ℕ) : fpSecondSum X α β q c =
    ∑ i ∈ fwIndices X α β q c, fpIndexWeight X β i := by
  rw [fpSecondSum, fwIndices, sum_sigma]
  refine sum_congr rfl fun t _ => ?_
  rw [typeII]
  symm
  refine sum_subset (s₁ := fwActive X α β t) ?_ ?_
  · intro b hb
    obtain ⟨hd, hl, _⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨hd, hl⟩
  · intro b hb hnot
    obtain ⟨hd, hl⟩ := mem_filter.mp hb
    by_cases hs : Squarefree b
    · have ht : normSq t / b ≤ fwSmallCut X β :=
        le_of_not_gt fun h => hnot (mem_filter.mpr ⟨hd, hl, hs, h⟩)
      simp only [fpIndexWeight, beta_zero ht, mul_zero]
    · simp [fpIndexWeight, moebius_eq_zero_of_not_squarefree hs]

theorem fpSecondSum_eq_bilinear {X α β : ℝ} (hx : 1 ≤ X) (hα : 9 / 16 < α) (q c : ℕ) :
    fpSecondSum X α β q c = fpBilinear X α β q c := by
  rw [fpSecondSum_eq_indices, fpBilinear]
  symm
  refine sum_bij (fun p _ => indexOf p) (fun p hp => fwIndex_mem hx hα hp)
    (fun p hp r hr he => fwIndex_inj hx hα hp hr he) ?_ ?_
  · intro i hi
    obtain ⟨p, hp, he⟩ := fwIndex_surj hi
    exact ⟨p, hp, he⟩
  intro p hp
  have hb : 0 < gnorm p.1 := lt_of_le_of_lt (Nat.zero_le _) (fwMem_gaussianPairs.mp hp).2.2.2.1
  have hd : normSq (indexOf p).1 / (indexOf p).2 = gnorm p.2 := by
    rw [fwIndex_norm hp]; exact Nat.mul_div_cancel_left _ hb
  rw [fpIndexWeight, hd]
  rfl

def fpCoefficient (X β : ℝ) (w z : ℤ × ℤ) : ℂ := by
  classical
  let ℓ := (proj w z).toNat
  exact if fwActiveAxis X ℓ then ((beta (fwSmallCut X β) (rad w) : ℝ) : ℂ) else 0

lemma fpCoefficient_le {X α β : ℝ} (hx : 1 ≤ X) (hl : 1 ≤ Real.log X)
    {w : ℤ × ℤ} (hw : w ∈ fwDirections X α β) (z : ℤ × ℤ) :
    ‖fpCoefficient X β w z‖ ≤ Real.log X ^ 2 := by
  classical
  have hx' : 0 ≤ X := by linarith
  obtain ⟨hp, hle⟩ := fwDirection_size hw
  unfold fpCoefficient
  dsimp only
  split
  next =>
    have hbeta := beta_bounds (fwSmallCut X β) (rad w)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hbeta.1]
    have hlog : Real.log (rad w) ≤ Real.log X :=
      Real.log_le_log (Nat.cast_pos.mpr hp) ((Nat.cast_le.mpr hle).trans (Nat.floor_le hx'))
    exact (hbeta.2.trans hlog).trans (le_self_pow₀ hl (by decide : 2 ≠ 0))
  next => rw [norm_zero]; exact sq_nonneg _

lemma fpCoefficient_pos_norm {X β : ℝ} {w z : ℤ × ℤ} (hc : fpCoefficient X β w z ≠ 0) :
    0 < rad z := by
  classical
  by_contra! h
  have hn : (rad z : ℤ) = 0 := by omega
  rw [rad_int] at hn
  have h1 : z.1 = 0 := by nlinarith [sq_nonneg z.2]
  have h2 : z.2 = 0 := by nlinarith [sq_nonneg z.1]
  exact hc (by simp [fpCoefficient, proj, h1, h2, fwActiveAxis, Nat.not_prime_zero])

lemma fpPair_of_term {X α β : ℝ} {q c : ℕ} {w z : ℤ × ℤ} (hw : w ∈ fwDirections X α β)
    (ht : fpCoefficient X β w z * mask q c w (fwAmplitude X α w) z ≠ 0) :
    (lattice.symm z, lattice.symm w) ∈ fwGaussianPairs X α β q c := by
  classical
  obtain ⟨hcoeff, hmask⟩ := mul_ne_zero_iff.mp ht
  obtain ⟨hmod, ha⟩ := mask_ne hmask
  obtain ⟨ho, hb, hn, hsf⟩ := fwAmplitude_bound ha
  obtain ⟨_, hpr, _, hd, _⟩ := mem_filter.mp hw
  have hax : fwActiveAxis X (proj w z).toNat := by
    by_contra h
    exact hcoeff (by simp [fpCoefficient, h])
  rw [mul_comm] at hn hmod
  exact fwMem_gaussianPairs.mpr ⟨hpr, ho, hsf, hb, hd, hn, hmod, hax.1, hax.2.1⟩

lemma fpTerm_eq {X α β : ℝ} (hx : 1 ≤ X) (hα : 9 / 16 < α) {q c : ℕ} {p : GaussianInt × GaussianInt}
    (hp : p ∈ fwGaussianPairs X α β q c) :
    fpCoefficient X β (lattice p.2) (lattice p.1) *
      mask q c (lattice p.2) (fwAmplitude X α (lattice p.2)) (lattice p.1) =
      (((moebius (gnorm p.1) : ℝ) * beta (fwSmallCut X β) (gnorm p.2) : ℝ) : ℂ) := by
  classical
  obtain ⟨_, ho, _, hb, _, hn, hm, _⟩ := fwMem_gaussianPairs.mp hp
  have hax : fwActiveAxis X (proj (lattice p.2) (lattice p.1)).toNat := (fwDirection_of_pair hx hα hp).2.2
  rw [mul_comm] at hn hm
  simp only [fpCoefficient, hax, ite_true, mask, fwAmplitude, rad, Equiv.symm_apply_apply, hm, ho,
    hb, hn, and_self, Complex.ofReal_mul, Complex.ofReal_intCast]
  ring

theorem fpBilinear_eq_lines {X α β : ℝ} (hx : 1 ≤ X) (hα : 9 / 16 < α) (q c : ℕ) :
    (fpBilinear X α β q c : ℂ) = ∑ w ∈ fwDirections X α β,
      ∑' z, fpCoefficient X β w z * mask q c w (fwAmplitude X α w) z := by
  classical
  let F := fun t : (ℤ × ℤ) × (ℤ × ℤ) =>
    fpCoefficient X β t.1 t.2 * mask q c t.1 (fwAmplitude X α t.1) t.2
  let idx := fun t : (ℤ × ℤ) × (ℤ × ℤ) => (lattice.symm t.2, lattice.symm t.1)
  let S := fwDirections X α β ×ˢ disc X
  let T := S.filter fun t => idx t ∈ fwGaussianPairs X α β q c
  calc
    _ = ∑ t ∈ T, F t := by
      rw [fpBilinear, Complex.ofReal_sum]
      refine sum_bij' (fun p _ => (lattice p.2, lattice p.1)) (fun t _ => idx t)
        ?_ (fun t ht => (mem_filter.mp ht).2) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun p hp => (fpTerm_eq hx hα hp).symm)
      intro p hp
      obtain ⟨hw, hz, _⟩ := fwDirection_of_pair hx hα hp
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hw, hz⟩, hp⟩
    _ = ∑ t ∈ S, F t := by
      refine sum_subset (filter_subset _ _) fun t ht hnot => ?_
      exact of_not_not fun h => hnot (mem_filter.mpr ⟨ht, fpPair_of_term (mem_product.mp ht).1 h⟩)
    _ = _ := by
      unfold S; rw [sum_product]
      refine sum_congr rfl fun w hw => Eq.symm (tsum_eq_sum ?_)
      intro z hz
      exact of_not_not fun h => hz (fwAmplitude_support (fwDirection_size hw).1
        (mask_ne (mul_ne_zero_iff.mp h).2).2)

lemma fpLine_summable {X β : ℝ} (q c : ℕ) {w : ℤ × ℤ} (hw : 0 < rad w)
    {f : ℤ × ℤ → ℂ} (hf : FwSupport X q c w f) :
    Summable fun z => fpCoefficient X β w z * f z := by
  refine summable_of_ne_finset_zero (s := disc X) fun z hz => ?_
  exact of_not_not fun h => hz (mem_disc.mpr
    ((Nat.le_mul_of_pos_left _ hw).trans (hf z (mul_ne_zero_iff.mp h).2).1))

theorem fpAverage_pairing {X β : ℝ} {q : ℕ} (hq : 1 ≤ q) (c : ℕ) {w : ℤ × ℤ}
    (hw : 0 < rad w) {p : ℤ → ℂ}
    {f : ℤ × ℤ → ℂ} (hf : FwSupport X q c w f) (hp : Kernel X q w p) :
    (∑' z, fpCoefficient X β w z * fwAverage q w p f z) =
      ∑' z, fpCoefficient X β w z * f z := by
  let F := fun z => fpCoefficient X β w z * f z
  let K := hp.1.toFinset
  have hp0 : ∀ k ∉ K, p k = 0 := fun k hk => not_ne_iff.mp fun h => hk (hp.1.mem_toFinset.mpr h)
  have hsum : ∑ k ∈ K, p k = 1 := (tsum_eq_sum hp0).symm.trans hp.2.1
  have he (z : ℤ × ℤ) : fpCoefficient X β w z * fwAverage q w p f z =
      ∑ k ∈ K, p k * F (shift q w k z) := by
    rw [fwAverage, tsum_eq_sum (s := K) (fun k hk => by rw [hp0 k hk, zero_mul]), mul_sum]
    refine sum_congr rfl fun k _ => ?_
    have hcoeff : fpCoefficient X β w (shift q w k z) = fpCoefficient X β w z := by
      unfold fpCoefficient; rw [(shift_invariants hq w k z).1]
    unfold F; rw [hcoeff, mul_left_comm]
  have hfin : ∀ k ∈ K, Summable fun z => p k * F (shift q w k z) := by
    intro k _
    have hs : Summable F := fpLine_summable q c hw hf
    exact (hs.comp_injective (Equiv.addRight ((k * (q : ℤ)) • turn w)).injective).mul_left (p k)
  simp_rw [he]
  rw [Summable.tsum_finsetSum hfin]
  calc
    _ = ∑ k ∈ K, p k * (∑' z, F z) := by
      refine sum_congr rfl fun k _ => ?_
      rw [tsum_mul_left]
      exact congrArg (p k * ·) ((Equiv.addRight ((k * (q : ℤ)) • turn w)).tsum_eq F)
    _ = _ := by rw [← sum_mul, hsum, one_mul]

theorem fpAverage_window {X β : ℝ} (hx : 1 ≤ X) {q : ℕ} (hq : 1 ≤ q) (c : ℕ)
    {w : ℤ × ℤ} (hw : 0 < rad w) {p : ℤ → ℂ}
    {f : ℤ × ℤ → ℂ} (hf : FwSupport X q c w f) (hp : Kernel X q w p) :
    (∑' z, fpCoefficient X β w z * f z) =
      ∑ z ∈ window (4 * X) q c w, fpCoefficient X β w z * fwAverage q w p f z := by
  rw [← fpAverage_pairing hq c hw hf hp]
  apply tsum_eq_sum
  intro z hz
  by_contra h
  obtain ⟨hc, ha⟩ := mul_ne_zero_iff.mp h
  exact hz (mem_window.mpr ⟨Nat.mul_pos hw (fpCoefficient_pos_norm hc), fwAverage_support hx hq c hf hp ha⟩)

theorem fpLine_cost {X α β T : ℝ} (hx : 1 ≤ X) (hl : 1 ≤ Real.log X) (ht : 0 < T) {q : ℕ} (hq : 1 ≤ q) (c : ℕ)
    {w : ℤ × ℤ} (hw : w ∈ fwDirections X α β) {p : ℤ → ℂ}
    {f : ℤ × ℤ → ℂ} (hf : FwSupport X q c w f) (hp : Kernel X q w p) :
    ‖∑' z, fpCoefficient X β w z * f z‖ ≤
      ((window (4 * X) q c w).card : ℝ) * (Real.log X ^ 4 / T) + T * fwEnergy q w p f := by
  have hw' := (fwDirection_size hw).1
  rw [fpAverage_window hx hq c hw' hf hp, fwEnergy]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ z ∈ window (4 * X) q c w, (Real.log X ^ 4 / T + T * ‖fwAverage q w p f z‖ ^ 2) := by
      refine sum_le_sum fun z _ => ?_
      rw [norm_mul]
      refine (mul_le_mul_of_nonneg_right (fpCoefficient_le hx hl hw z) (norm_nonneg _)).trans ?_
      rw [← sub_le_iff_le_add, le_div_iff₀ ht]
      nlinarith only [sq_nonneg (Real.log X ^ 2 - T * ‖fwAverage q w p f z‖),
        sq_nonneg (Real.log X ^ 2), sq_nonneg (T * ‖fwAverage q w p f z‖)]
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
      exact add_le_add_right (mul_le_mul_of_nonneg_left ((fwAverage_summable hx hq c hw' hf hp).sum_le_tsum
        _ (fun _ _ => sq_nonneg _)) ht.le) _

def fpPairing (X β : ℝ) (w : ℤ × ℤ) (f : ℤ × ℤ → ℂ) :=
  ∑' z, fpCoefficient X β w z * f z

lemma fpGroup_sum {X θ σ α β : ℝ} {Q : Finset ℕ} {c : ℕ} (η : ℕ → ℂ)
    {R : ℤ × ℤ → ℕ → ℕ} {w : ℤ × ℤ} (hx : 1 ≤ X) (hw : 0 < rad w)
    (hs : Q ⊆ fwUnits X θ σ c) (hR : ∀ q ∈ Q, 1 ≤ R w q ∧ R w q ∣ q) :
    ∑ q ∈ Q, η q * fpPairing X β w (mask q c w (fwAmplitude X α w)) =
    ∑ r ∈ unitModuli X θ (fun _ => c), fpPairing X β w (fwGrouped X α Q c η R r w) := by
  have hm : ∀ q ∈ Q, R w q ∈ unitModuli X θ (fun _ => c) := by
    intro q hq
    obtain ⟨hr, hd⟩ := hR q hq
    obtain ⟨hq, hc⟩ := mem_filter.mp (hs hq)
    obtain ⟨hq, hu⟩ := mem_Icc.mp (fw_all hx hq)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hr, (Nat.le_of_dvd hq hd).trans hu⟩,
      hc.of_dvd_right hd⟩
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun r _ => ?_
  have hs' : ∀ q ∈ Q.filter (fun q => R w q = r),
      Summable (fun z => η q * (fpCoefficient X β w z * mask q c w (fwAmplitude X α w) z)) := by
    intro q _
    apply Summable.mul_left
    refine fpLine_summable q c hw ?_
    intro z hz
    obtain ⟨hm, hn⟩ := mask_ne hz
    exact ⟨(fwAmplitude_bound hn).2.2.1, hm⟩
  unfold fpPairing fwGrouped
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum hs']
  refine tsum_congr fun z => ?_
  rw [mul_sum]
  exact sum_congr rfl fun q _ => mul_left_comm _ _ _

theorem fpBilinear_bound {X θ σ α β T : ℝ} (hx : 1 ≤ X) (hl : 1 ≤ Real.log X) (ht : 0 < T) (hθ : 0 ≤ θ)
    (hθ' : θ < 3 / 22) (c : ℕ) (η : ℕ → ℂ) (Q : ℤ × ℤ → Finset ℕ)
    (R : ℤ × ℤ → ℕ → ℕ) (p : ℕ → ℤ × ℤ → ℤ → ℂ)
    (hs : ∀ w ∈ fwDirections X α β, Q w ⊆ fwUnits X θ σ c)
    (hR : ∀ w ∈ fwDirections X α β, ∀ q ∈ Q w, 1 ≤ R w q ∧ R w q ∣ q)
    (hp : ∀ r ∈ unitModuli X θ (fun _ => c), ∀ w ∈ fwDirections X α β, Kernel X r w (p r w)) :
    ‖∑ w ∈ fwDirections X α β, ∑ q ∈ Q w,
      η q * fpPairing X β w (mask q c w (fwAmplitude X α w))‖ ≤
      192 * X * (1 + Real.log (4 * X)) ^ 64 * (Real.log X ^ 4 / T) +
      T * (∑ r ∈ unitModuli X θ (fun _ => c), ∑ w ∈ fwDirections X α β,
        fwEnergy r w (p r w) (fwGrouped X α (Q w) c η R r w)) := by
  rw [sum_congr rfl (fun w hw => fpGroup_sum (α := α) (β := β) η hx
    (fwDirection_size hw).1 (hs w hw) (hR w hw)), sum_comm]
  refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_right
    (fwWindow_count hx hθ hθ' (fun _ => c) (fwDirections X α β))
    (by positivity : 0 ≤ Real.log X ^ 4 / T)) _)
  rw [sum_mul, mul_sum, ← sum_add_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun r hr => ?_)
  rw [sum_mul, mul_sum, ← sum_add_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun w hw => ?_)
  exact fpLine_cost hx hl ht (mem_Icc.mp (mem_filter.mp hr).1).1 c hw
    (fwGrouped_support (hR w hw)) (hp r hr w hw)

theorem fpPartition_bound {X θ σ α β T : ℝ} (hx : 1 ≤ X) (hl : 1 ≤ Real.log X) (ht : 0 < T) (hθ : 0 ≤ θ)
    (hθ' : θ < 3 / 22) (hα : 9 / 16 < α) (c : ℕ) (η : ℕ → ℂ)
    (hη : ∀ q, η q = fwPhase (fpBilinear X α β q c))
    {ι : Type} (I : Finset ι) (Q : ι → ℤ × ℤ → Finset ℕ) (R : ι → ℤ × ℤ → ℕ → ℕ)
    (p : ι → ℕ → ℤ × ℤ → ℤ → ℂ)
    (hs : ∀ i ∈ I, ∀ w ∈ fwDirections X α β, Q i w ⊆ fwUnits X θ σ c)
    (hu : ∀ w ∈ fwDirections X α β, ∀ q ∈ fwUnits X θ σ c, ∃! i, i ∈ I ∧ q ∈ Q i w)
    (hR : ∀ i ∈ I, ∀ w ∈ fwDirections X α β, ∀ q ∈ Q i w, 1 ≤ R i w q ∧ R i w q ∣ q)
    (hp : ∀ i ∈ I, ∀ r ∈ unitModuli X θ (fun _ => c), ∀ w ∈ fwDirections X α β,
      Kernel X r w (p i r w)) :
    ∑ q ∈ fwUnits X θ σ c, |fpSecondSum X α β q c| ≤
      I.card * (192 * X * (1 + Real.log (4 * X)) ^ 64 * (Real.log X ^ 4 / T)) +
      T * (∑ i ∈ I, ∑ r ∈ unitModuli X θ (fun _ => c), ∑ w ∈ fwDirections X α β,
        fwEnergy r w (p i r w) (fwGrouped X α (Q i w) c η (R i) r w)) := by
  let F := fun (w : ℤ × ℤ) (q : ℕ) =>
    η q * fpPairing X β w (mask q c w (fwAmplitude X α w))
  have he (q : ℕ) : ((|fpSecondSum X α β q c| : ℝ) : ℂ) =
      ∑ w ∈ fwDirections X α β, F w q := by
    rw [fpSecondSum_eq_bilinear hx hα, ← fwPhase_mul, ← hη q, fpBilinear_eq_lines hx hα, mul_sum]
    rfl
  calc
    _ = ‖∑ q ∈ fwUnits X θ σ c, ((|fpSecondSum X α β q c| : ℝ) : ℂ)‖ := by
      rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sum_nonneg fun q _ => abs_nonneg _)]
    _ = ‖∑ i ∈ I, ∑ w ∈ fwDirections X α β, ∑ q ∈ Q i w, F w q‖ := by
      simp_rw [he]
      rw [sum_comm]
      congr 1
      rw [sum_comm (s := I)]
      exact sum_congr rfl fun w hw =>
        fwPartition_sum I (fun i => Q i w) (fun i hi => hs i hi w hw) (hu w hw) (F w)
    _ ≤ _ := by
      rw [← nsmul_eq_mul, ← sum_const, mul_sum, ← sum_add_distrib]
      exact (norm_sum_le _ _).trans (sum_le_sum fun i hi =>
        fpBilinear_bound hx hl ht hθ hθ' c η (Q i) (R i) (p i) (hs i hi) (hR i hi) (hp i hi))

theorem fp_second_estimate {θ σ α β : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 3 / 22)
    (hα : 9 / 16 < α) (h : FwEnergySaving θ σ α β) :
    FpTypeII θ σ α β := by
  obtain ⟨t, h⟩ := h
  intro j
  let m := t + 68 + (j + 1)
  filter_upwards [eventually_gt_atTop 1, log_large (1 + Real.log 4),
    log_large (192 * 2 ^ 64 + 1), h (m + (j + 1))] with X hx hl hl' he
  intro c
  let η := fun q => fwPhase (fpBilinear X α β q c)
  obtain ⟨ι, I, Q, R, p, hi, hs, hu, hR, hp, he⟩ := he c η (fun q => fwPhase_bound _)
  have hlog := Real.log_pos hx
  have hx' : 0 < X := by linarith
  have hv : 1 + Real.log (4 * X) ≤ 2 * Real.log X := by
    rw [Real.log_mul (by norm_num) hx'.ne']; linarith
  have hv' : 0 ≤ 1 + Real.log (4 * X) := by linarith [Real.log_nonneg (show 1 ≤ 4 * X by linarith)]
  refine (fpPartition_bound hx.le (by linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)]) (by positivity : 0 < Real.log X ^ m) hθ hθ' hα c η
    (fun _ => rfl) I Q R p hs hu hR hp).trans ?_
  calc
    _ ≤ Real.log X ^ t * (192 * X * (2 * Real.log X) ^ 64 * (Real.log X ^ 4 / Real.log X ^ m)) +
        Real.log X ^ m * (X / Real.log X ^ (m + (j + 1))) := by gcongr
    _ = (192 * 2 ^ 64 + 1) * (X / Real.log X ^ (j + 1)) := by
      rw [pow_add _ m, show Real.log X ^ m = Real.log X ^ (t + 68) * Real.log X ^ (j + 1)
        from pow_add _ _ _, pow_add _ t, mul_pow]
      field_simp
    _ ≤ Real.log X * (X / Real.log X ^ (j + 1)) := by gcongr
    _ = _ := by rw [pow_succ]; field_simp

end
end Conjectures.Goldbach.Ogp12FactorPrimes_aux
