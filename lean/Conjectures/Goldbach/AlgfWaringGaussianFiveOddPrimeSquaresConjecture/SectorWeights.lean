import Conjectures.Goldbach.AlgfWaringGaussianFiveOddPrimeSquaresConjecture.Residues
import Conjectures.Goldbach.AlgfWaringGaussianFiveOddPrimeSquaresConjecture.Foundations
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.ArchLattice
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.Units
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.ArchLipschitz
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.ModePNT
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.Arithmetic
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.ArchApprox

section

/- Closed integer rectangles, including the empty ones. Clipping the given
rectangle to the original box lets us handle all four edges uniformly. -/
namespace GaussianFive
open Finset
open scoped Classical
noncomputable section

structure Window where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

namespace Window
variable (W : Window)

def cells : Finset GaussianInt :=
  (Icc W.a W.b ×ˢ Icc W.c W.d).map pairToG

def inner (M : ℕ) : Window := ⟨W.a+M, W.b-M, W.c+M, W.d-M⟩

def clip (X : ℕ) (a b c d : ℤ) : Window :=
  ⟨max a (-X:ℤ), min b X, max c (-X:ℤ), min d X⟩

def Limited (X : ℕ) : Prop :=
  -(X:ℤ) ≤ W.a ∧ W.b ≤ X ∧ -(X:ℤ) ≤ W.c ∧ W.d ≤ X

lemma clip_limited (X : ℕ) (a b c d : ℤ) : (clip X a b c d).Limited X :=
  ⟨le_max_right _ _, min_le_right _ _, le_max_right _ _, min_le_right _ _⟩

lemma mem_cells {z : GaussianInt} : z ∈ W.cells ↔ inRect W.a W.b W.c W.d z := by
  rw [cells, Finset.mem_map]
  constructor
  · rintro ⟨⟨a,b⟩, h, rfl⟩
    simp only [mem_product, mem_Icc] at h
    exact ⟨h.1.1,h.1.2,h.2⟩
  · rintro ⟨ha,hb,hc,hd⟩
    exact ⟨(z.re,z.im), mem_product.mpr ⟨mem_Icc.mpr ⟨ha,hb⟩,mem_Icc.mpr ⟨hc,hd⟩⟩, rfl⟩

lemma cells_clip (X : ℕ) (a b c d : ℤ) :
    (clip X a b c d).cells = (box X).filter (inRect a b c d) := by
  ext z
  rw [mem_cells, mem_filter, mem_box]
  simp only [inRect, clip, max_le_iff, le_min_iff]
  omega

lemma cells_box {X : ℕ} (hw : W.Limited X) : W.cells ⊆ box X := by
  intro z hz
  rw [mem_cells, inRect] at hz
  rw [mem_box]
  unfold Limited at hw
  omega

lemma inner_subset (M : ℕ) : (W.inner M).cells ⊆ W.cells := by
  intro z hz
  rw [mem_cells, inRect, inner] at hz
  rw [mem_cells, inRect]
  dsimp at hz
  omega

lemma cells_card : W.cells.card = (W.b+1-W.a).toNat * (W.d+1-W.c).toNat := by
  rw [cells, card_map, card_product, Int.card_Icc, Int.card_Icc]

private lemma card_margin {u v y z M N : ℕ} (hu : u ≤ N) (hv : v ≤ N)
    (hy : y ≤ u) (hz : z ≤ v) (hy' : u ≤ y + 2*M) (hz' : v ≤ z + 2*M) :
    u*v - y*z ≤ 4*N*M := by
  have h₁ := Nat.mul_le_mul_right v hy'
  have h₂ := Nat.mul_le_mul_left y hz'
  have h₃ := Nat.mul_le_mul_left (2*M) hv
  have h₄ := Nat.mul_le_mul_right (2*M) (hy.trans hu)
  apply Nat.sub_le_iff_le_add.mpr
  nlinarith only [h₁,h₂,h₃,h₄]

def edgeCells (M : ℕ) : Finset GaussianInt := insert 0 (W.cells \ (W.inner M).cells)

lemma edge_card {X : ℕ} (hw : W.Limited X) (M : ℕ) :
    (W.edgeCells M).card ≤ 4 * (2*X+1) * M + 1 := by
  unfold Limited at hw
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  rw [card_sdiff_of_subset (W.inner_subset M), cells_card, cells_card]
  simp only [inner]
  exact card_margin (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

end Window
end
end GaussianFive

end

section

/- Identification of the quartic cyclotomic integer ring with the Gaussian lattice.
The embedding in the statement is the one chosen by CMGold for its Fourier modes.
-/

open NumberField CMGold
open scoped Classical
noncomputable section
namespace GaussianFive

variable (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]

theorem quartic_card_place [IsTotallyComplex K] : Fintype.card (InfinitePlace K) = 1 := by
  have h := CMGold.two_mul_card_inf K
  rw [deg_eq, IsCyclotomicExtension.Rat.finrank 4 K] at h
  have h4 : Nat.totient 4 = 2 := by decide
  omega

theorem quartic_single_place [IsTotallyComplex K] : Subsingleton (InfinitePlace K) :=
  Fintype.card_le_one_iff_subsingleton.mp (quartic_card_place K).le

theorem quartic_compatible (v : InfinitePlace K) :
    ∃ e : GaussianInt ≃+* 𝓞 K, ∀ z : GaussianInt, emb (e z) v = (z : ℂ) := by
  have hζ := IsCyclotomicExtension.zeta_spec 4 ℚ K
  let ζ := hζ.toInteger
  have hsq : ζ ^ 2 = -1 := by
    apply RingOfIntegers.ext
    change algebraMap (𝓞 K) K (ζ ^ 2) = algebraMap (𝓞 K) K (-1)
    rw [map_pow, map_neg, map_one]
    exact (hζ.pow (by decide) (by decide : 4 = 2 * 2)).eq_neg_one_of_two_right
  have hv : emb ζ v ^ 2 = Complex.I ^ 2 := by
    change v.embedding (algebraMap (𝓞 K) K ζ) ^ 2 = _
    rw [← map_pow, ← map_pow, hsq, map_neg, map_one, map_neg, map_one, Complex.I_sq]
  obtain ⟨η, hη, he⟩ :
      ∃ η : 𝓞 K, (η = ζ ∨ η = -ζ) ∧ emb η v = Complex.I := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hv with h | h
    · exact ⟨ζ, Or.inl rfl, h⟩
    · exact ⟨-ζ, Or.inr rfl, by rw [emb_neg, Pi.neg_apply, h, neg_neg]⟩
  let r : {r : 𝓞 K // r * r = ↑(-1 : ℤ)} :=
    ⟨η, by rcases hη with h | h <;> simp [h, ← sq, hsq]⟩
  let f : GaussianInt →+* 𝓞 K := Zsqrtd.lift r
  have hfinj : Function.Injective f :=
    Zsqrtd.lift_injective r (by intro n; nlinarith [mul_self_nonneg n])
  have hfsurj : Function.Surjective f := by
    have hη' : η ∈ f.toIntAlgHom.range := by
      refine ⟨⟨0, 1⟩, ?_⟩
      change Zsqrtd.lift r ⟨0, 1⟩ = η
      rw [Zsqrtd.lift_apply_apply]
      simp [r]
    have hle : Algebra.adjoin ℤ ({ζ} : Set (𝓞 K)) ≤ f.toIntAlgHom.range := by
      apply Algebra.adjoin_le
      rw [Set.singleton_subset_iff]
      change ζ ∈ f.toIntAlgHom.range
      rcases hη with h | h
      · rwa [← h]
      · rw [h] at hη'
        simpa using hη'
    rw [IsCyclotomicExtension.Rat.adjoin_singleton_eq_top hζ] at hle
    exact fun x => hle (Algebra.mem_top)
  refine ⟨RingEquiv.ofBijective f ⟨hfinj, hfsurj⟩, fun z => ?_⟩
  change v.embedding (algebraMap (𝓞 K) K (Zsqrtd.lift r z)) = GaussianInt.toComplex z
  rw [Zsqrtd.lift_apply_apply, GaussianInt.toComplex_def, map_add, map_mul,
    map_intCast, map_intCast, map_add, map_mul, map_intCast, map_intCast]
  change _ + _ * emb η v = _
  rw [he]

theorem quartic_pid (v : InfinitePlace K) : IsPrincipalIdealRing (𝓞 K) := by
  obtain ⟨e, _⟩ := quartic_compatible K v
  exact IsPrincipalIdealRing.of_surjective e e.surjective

variable {K}
theorem nrm_eq_norm_sq [IsTotallyComplex K] (v : InfinitePlace K) (x : 𝓞 K) :
    (nrm x : ℝ) = ‖emb x v‖ ^ 2 := by
  let := quartic_single_place K
  rw [← prod_norm_emb_sq, Finset.prod_eq_single v]
  · exact fun w _ hw => False.elim (hw (Subsingleton.elim _ _))
  · simp

end GaussianFive
end

end

section

/- Angular test functions for the Gaussian field. Averaging over the group
of units gives the exact compatibility relation required by the mode estimate.
-/
open NumberField CMGold Finset
open scoped Classical
noncomputable section
namespace GaussianFive

def SlowWeight (b : ℂ → ℂ) (L : ℝ) : Prop :=
  (∀ z, ‖b z‖ ≤ 1) ∧ ∀ z w, ‖b z - b w‖ ≤ L * ‖z - w‖

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
    [IsCyclotomicExtension {4} ℚ K]

lemma quartic_unit_norm (u : (𝓞 K)ˣ) (v : InfinitePlace K) :
    ‖emb (u : 𝓞 K) v‖ = 1 := by
  have hn : nrm (u : 𝓞 K) = 1 := by
    rw [← absNorm_spanI, spanI, Ideal.span_singleton_eq_top.mpr u.isUnit]
    simp
  have h := nrm_eq_norm_sq v (u : 𝓞 K)
  rw [hn, Nat.cast_one] at h
  nlinarith [norm_nonneg (emb (u : 𝓞 K) v)]

lemma finite_quartic_units (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    [IsCyclotomicExtension {4} ℚ K] : Finite (𝓞 K)ˣ := by
  apply Set.finite_univ_iff.mp
  exact (finite_bounded_units K 1).subset fun u _ v => (quartic_unit_norm u v).le

lemma quartic_archPoint (v : InfinitePlace K) (s : DIdx K → ℝ) :
    archPoint s v = circleE (s (.inr v)) := by
  have hr : NumberField.Units.rank K = 0 := by
    rw [NumberField.Units.rank, quartic_card_place]
  have : IsEmpty (Fin (NumberField.Units.rank K)) := by rw [hr]; infer_instance
  simp [archPoint, logLin, phaseLin]

lemma quartic_phase (v : InfinitePlace K) (s : DIdx K → ℝ) :
    circleE (unitPhase (archPoint s v)) = circleE (s (.inr v)) := by
  simpa only [quartic_archPoint, norm_circleE, Complex.ofReal_one, one_mul] using
    dirE_unitPhase (archPoint s v)

variable [Fintype (𝓞 K)ˣ] {d : 𝓞 K}

def unitTest (v : InfinitePlace K) (χ : QChar d) (b : ℂ → ℂ) (r : ℝ) (x : Arch K) : ℂ :=
  ∑ u : (𝓞 K)ˣ, qCharEval χ (u : 𝓞 K) *
    b ((r : ℂ) * (emb (u : 𝓞 K) v * circleE (unitPhase (x v))))

lemma unitTest_scale (v : InfinitePlace K) (χ : QChar d) (b : ℂ → ℂ) (r : ℝ)
    (x : Arch K) (t : ℝ) (ht : 0 < t) :
    unitTest v χ b r (t • x) = unitTest v χ b r x := by
  simp only [unitTest, Pi.smul_apply, Complex.real_smul, unitPhase, Complex.arg_real_mul _ ht]

lemma unitTest_unit (v : InfinitePlace K) (χ : QChar d) (b : ℂ → ℂ) (r : ℝ)
    (x : Arch K) (hx : ∀ w, x w ≠ 0) (u : (𝓞 K)ˣ) :
    qCharEval χ u * unitTest v χ b r (emb (u : 𝓞 K) * x) = unitTest v χ b r x := by
  have he : circleE (unitPhase (emb (u : 𝓞 K) v)) = emb (u : 𝓞 K) v := by
    simpa only [quartic_unit_norm u v, Complex.ofReal_one, one_mul] using
      dirE_unitPhase (emb (u : 𝓞 K) v)
  unfold unitTest
  rw [Finset.mul_sum]
  refine Fintype.sum_bijective _ (Group.mulLeft_bijective u) _ _ fun a => ?_
  rw [Pi.mul_apply, dirE_unitPhase_mul (emb_ne_zero u.ne_zero v) (hx v), he,
    Units.val_mul, qCharEval_mul, emb_mul, Pi.mul_apply, ← mul_assoc, mul_assoc
      (emb (u : 𝓞 K) v), mul_left_comm (emb (u : 𝓞 K) v)]

lemma unitTest_bound (v : InfinitePlace K) (hd : d ≠ 0) (χ : QChar d) {b : ℂ → ℂ}
    {L : ℝ} (hb : SlowWeight b L) (r : ℝ) (x : Arch K) :
    ‖unitTest v χ b r x‖ ≤ Fintype.card (𝓞 K)ˣ := by
  calc
    _ ≤ ∑ _u : (𝓞 K)ˣ, (1:ℝ) := by
      refine norm_sum_le_of_le _ (fun u _ => ?_)
      rw [norm_mul, norm_qCharEval_unit hd, one_mul]
      exact hb.1 _
    _ = _ := by simp

lemma unitTest_radius (v : InfinitePlace K) (hd : d ≠ 0) (χ : QChar d) {b : ℂ → ℂ}
    {L : ℝ} (hb : SlowWeight b L) (r s : ℝ) (x : Arch K) :
    ‖unitTest v χ b r x - unitTest v χ b s x‖ ≤
      Fintype.card (𝓞 K)ˣ * L * |r - s| := by
  unfold unitTest
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _u : (𝓞 K)ˣ, L * |r - s| := by
      refine norm_sum_le_of_le _ (fun u _ => ?_)
      rw [← mul_sub, norm_mul, norm_qCharEval_unit hd, one_mul]
      apply (hb.2 _ _).trans
      rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        norm_mul, quartic_unit_norm, norm_circleE, mul_one, mul_one]
    _ = _ := by simp [mul_assoc]

lemma unitTest_angle (v : InfinitePlace K) (hd : d ≠ 0) (χ : QChar d) {b : ℂ → ℂ}
    {L : ℝ} (hL : 0 ≤ L) (hb : SlowWeight b L) {r : ℝ} (hr : |r| ≤ 4)
    (s t : DIdx K → ℝ) :
    ‖unitTest v χ b r (archPoint s) - unitTest v χ b r (archPoint t)‖ ≤
      (Fintype.card (𝓞 K)ˣ * L * 4 * (2 * Real.pi)) * ‖s - t‖ := by
  unfold unitTest
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _u : (𝓞 K)ˣ, L * (4 * (2 * Real.pi * ‖s - t‖)) := by
      refine norm_sum_le_of_le _ (fun u _ => ?_)
      rw [← mul_sub, norm_mul, norm_qCharEval_unit hd, one_mul]
      apply (hb.2 _ _).trans
      rw [quartic_phase, quartic_phase, ← mul_sub, ← mul_sub, norm_mul, norm_mul,
        quartic_unit_norm, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have hcoord : |s (.inr v) - t (.inr v)| ≤ ‖s-t‖ := by
        simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (s-t) (.inr v)
      exact mul_le_mul_of_nonneg_left (mul_le_mul hr ((dirE_lipschitz _ _).trans
        (mul_le_mul_of_nonneg_left hcoord Real.two_pi_pos.le)) (norm_nonneg _) (by norm_num)) hL
    _ = _ := by simp [mul_assoc]

end GaussianFive
end

end

section

/- A one-sided Lipschitz cutoff for a closed rectangle. It is zero outside
the rectangle and exactly one beyond the boundary layer. -/
namespace GaussianFive.Window
open Finset
open scoped Classical
noncomputable section
variable (W : Window)

def depth (z : ℂ) : ℝ :=
  min (min (z.re - W.a) (W.b - z.re)) (min (z.im - W.c) (W.d - z.im))

lemma depth_lip (z w : ℂ) : |W.depth z - W.depth w| ≤ ‖z-w‖ := by
  have hr : |z.re - w.re| ≤ ‖z-w‖ := Complex.abs_re_le_norm (z-w)
  have hi : |z.im - w.im| ≤ ‖z-w‖ := Complex.abs_im_le_norm (z-w)
  unfold depth
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le
    ((abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_))
    ((abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)))
  · rwa [sub_sub_sub_cancel_right]
  · rwa [sub_sub_sub_cancel_left, abs_sub_comm]
  · rwa [sub_sub_sub_cancel_right]
  · rwa [sub_sub_sub_cancel_left, abs_sub_comm]

lemma depth_iff (M : ℕ) (z : GaussianInt) :
    (M:ℝ) ≤ W.depth (z:ℂ) ↔ z ∈ (W.inner M).cells := by
  rw [depth, ← GaussianInt.intCast_re, ← GaussianInt.intCast_im, mem_cells]
  simp only [le_min_iff, inner, inRect]
  norm_cast
  omega

def cutoff (X : ℕ) (Y : ℝ) (z : ℂ) : ℂ :=
  ((max 0 (min 1 (Y / X * W.depth ((X:ℂ)*z))) : ℝ):ℂ)

lemma cutoff_norm (X : ℕ) (Y : ℝ) (z : ℂ) : ‖W.cutoff X Y z‖ ≤ 1 := by
  rw [cutoff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (min_le_left _ _)

lemma cutoff_diff_one (X : ℕ) (Y : ℝ) (z : ℂ) : ‖(1:ℂ) - W.cutoff X Y z‖ ≤ 1 := by
  unfold cutoff
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hh := max_le zero_le_one (min_le_left 1 (Y / X * W.depth ((X:ℂ)*z)))
  exact abs_le.mpr ⟨by linarith only [hh], sub_le_self _ (le_max_left _ _)⟩

lemma cutoff_slow {X : ℕ} (hX : 0 < X) {Y : ℝ} (hY : 0 ≤ Y) :
    SlowWeight (W.cutoff X Y) Y := by
  refine ⟨W.cutoff_norm _ _, fun z w => ?_⟩
  have hx : (0:ℝ) < X := by positivity
  have hbound : 0 ≤ Y * ‖z-w‖ := by positivity
  simp only [cutoff, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  refine (abs_max_sub_max_le_max _ _ _ _).trans
    (max_le (by simpa using hbound) ((abs_min_sub_min_le_max _ _ _ _).trans
      (max_le (by simpa using hbound) ?_)))
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Y / X)]
  apply (mul_le_mul_of_nonneg_left (W.depth_lip _ _) (by positivity : 0 ≤ Y / X)).trans
  rw [← mul_sub, norm_mul, Complex.norm_natCast, ← mul_assoc, div_mul_cancel₀ _ hx.ne']

lemma cutoff_zero {X : ℕ} (hX : 0 < X) {Y : ℝ} (hY : 0 ≤ Y)
    {z : GaussianInt} (hz : z ∉ W.cells) : W.cutoff X Y ((z:ℂ) / X) = 0 := by
  have hh : W.depth (z:ℂ) < 0 := by
    have h := W.depth_iff 0 z
    simp only [inner, Nat.cast_zero, sub_zero, add_zero] at h
    exact lt_of_not_ge (mt h.mp hz)
  rw [cutoff, mul_div_cancel₀ _ (by exact_mod_cast hX.ne' : (X:ℂ) ≠ 0),
    max_eq_left ((min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos
      (by positivity) hh.le)), Complex.ofReal_zero]

lemma cutoff_one {X : ℕ} (hX : 0 < X) {Y : ℝ} (hY : 0 < Y)
    {M : ℕ} (hM : (X:ℝ) / Y ≤ M)
    {z : GaussianInt} (hz : z ∈ (W.inner M).cells) : W.cutoff X Y ((z:ℂ) / X) = 1 := by
  have hb := hM.trans ((W.depth_iff M z).mpr hz)
  have hh : 1 ≤ Y / X * W.depth (z:ℂ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul, mul_comm]
    exact (div_le_iff₀ hY).mp hb
  rw [cutoff, mul_div_cancel₀ _ (by exact_mod_cast hX.ne' : (X:ℂ) ≠ 0), min_eq_left hh,
    max_eq_right zero_le_one, Complex.ofReal_one]

end
end GaussianFive.Window

end

section

/- A mesh starting at the origin, needed for rectangles which can contain zero.
We measure radii in units of X. For P² ≤ X the first positive cutoff is ≥ X,
so every nonzero cutoff gives the required logarithmic saving. -/
open NumberField CMGold Finset
open scoped Classical
noncomputable section
namespace GaussianFive

variable {K : Type} [Field K] [NumberField K]

def gCut (X P i : ℕ) : ℕ := ⌊(((i:ℝ) / P) * X) ^ 2⌋₊
def gShell (K : Type) [Field K] [NumberField K] (X P i : ℕ) : Finset (Ideal (𝓞 K)) :=
  idealBall K (gCut X P (i+1)) \ idealBall K (gCut X P i)

lemma gCut_zero (X P : ℕ) : gCut X P 0 = 0 := by simp [gCut]

lemma gCut_end (X : ℕ) {P : ℕ} (hP : 1 ≤ P) : gCut X P (4*P) = 16*X^2 := by
  have hp : (P:ℝ) ≠ 0 := by positivity
  rw [gCut, Nat.cast_mul, mul_div_cancel_right₀ _ hp, mul_pow, ← Nat.cast_pow,
    ← Nat.cast_pow, ← Nat.cast_mul, Nat.floor_natCast]
  norm_num

lemma gCut_mono (X P : ℕ) : Monotone (gCut X P) := by
  intro i j hij
  unfold gCut
  gcongr

lemma gCut_min {X P i : ℕ} (hP : 1 ≤ P) (hPX : P^2 ≤ X) (hi : i ≠ 0) :
    X ≤ gCut X P i := by
  refine le_trans ?_ (gCut_mono X P (show 1 ≤ i by omega))
  rw [gCut, Nat.le_floor_iff (by positivity), Nat.cast_one, one_div, mul_pow, inv_pow,
    ← div_eq_inv_mul, le_div_iff₀ (by positivity), sq (X:ℝ)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hPX) (by positivity)

lemma gBall_zero (K : Type) [Field K] [NumberField K] : idealBall K 0 = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr fun I hI => ?_
  obtain ⟨h₁,h₂⟩ := mem_idealBall.mp hI
  exact h₁ (Ideal.absNorm_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h₂))

lemma gBall_mono {N M : ℕ} (h : N ≤ M) : idealBall K N ⊆ idealBall K M :=
  fun _ hI => mem_idealBall.mpr (And.imp_right (fun h' => h'.trans h) (mem_idealBall.mp hI))

lemma gShell_sum {G : Type} [AddCommGroup G] (X : ℕ) {P : ℕ} (hP : 1 ≤ P)
    (f : Ideal (𝓞 K) → G) :
    (∑ I ∈ idealBall K (16*X^2), f I) =
      ∑ i ∈ Finset.range (4*P), ∑ I ∈ gShell K X P i, f I := by
  have h := Finset.sum_range_sub (fun i => ∑ I ∈ idealBall K (gCut X P i), f I) (4*P)
  rw [gCut_end X hP, gCut_zero, gBall_zero, Finset.sum_empty, sub_zero] at h
  refine h.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
  exact (Finset.sum_sdiff_eq_sub (gBall_mono (gCut_mono X P (Nat.le_succ i)))).symm

variable [IsPrincipalIdealRing (𝓞 K)]
variable [IsTotallyComplex K] [IsCyclotomicExtension {4} ℚ K]

def gRadius (v : InfinitePlace K) (X : ℕ) (I : Ideal (𝓞 K)) : ℝ := ‖emb (gen I) v‖ / X

lemma gShell_radius (v : InfinitePlace K) {X P i : ℕ} (hX : 0 < X)
    {I : Ideal (𝓞 K)} (hI : I ∈ gShell K X P i) :
    I ≠ 0 ∧ |gRadius v X I - (i:ℝ) / P| ≤ 1 / (P:ℝ) := by
  obtain ⟨hu, hl⟩ := Finset.mem_sdiff.mp hI
  obtain ⟨hn, hb⟩ := mem_idealBall.mp hu
  have hl' : gCut X P i < Ideal.absNorm I :=
    lt_of_not_ge fun h => hl (mem_idealBall.mpr ⟨hn, h⟩)
  have hx : (0:ℝ) < X := by positivity
  have hnrm : (Ideal.absNorm I:ℝ) = ‖emb (gen I) v‖^2 := by
    rw [← nrm_gen, nrm_eq_norm_sq v]
  have hlt : ((i:ℝ) / P * X)^2 < (Ideal.absNorm I : ℝ) := Nat.lt_of_floor_lt hl'
  have hle : (Ideal.absNorm I : ℝ) ≤ (((i+1:ℕ):ℝ) / P * X)^2 :=
    (Nat.cast_le.mpr hb).trans (Nat.floor_le (by positivity))
  rw [hnrm] at hlt hle
  have h₁ : (i:ℝ) / P ≤ gRadius v X I :=
    (le_div_iff₀ hx).mpr (le_of_sq_le_sq hlt.le (norm_nonneg _))
  have h₂ : gRadius v X I ≤ ((i+1:ℕ):ℝ) / P :=
    (div_le_iff₀ hx).mpr (le_of_sq_le_sq hle (by positivity))
  rw [Nat.cast_add, Nat.cast_one, add_div] at h₂
  exact ⟨hn, by rw [abs_of_nonneg (sub_nonneg.mpr h₁)]; linarith only [h₂]⟩

end GaussianFive
end

end

section

/- Passage between the ideals in the disk and Gaussian lattice points.
Units are included once per generator. The zero ideal has been excluded.
-/
open NumberField CMGold Finset
open scoped Classical
noncomputable section
namespace GaussianFive

def gDisc (X : ℕ) : Finset GaussianInt :=
  (GaussianFive.box (4*X)).filter fun z => z ≠ 0 ∧ ‖(z:ℂ)‖ ≤ 4 * X

lemma mem_gDisc {X : ℕ} {z : GaussianInt} :
    z ∈ gDisc X ↔ z ≠ 0 ∧ ‖(z:ℂ)‖ ≤ 4 * X := by
  rw [gDisc, mem_filter, and_iff_right_of_imp]
  intro h
  have hh : ‖(z:ℂ)‖ ≤ ((4*X:ℕ):ℝ) := by simpa using h.2
  simpa only [Nat.floor_natCast] using box_of_norm hh

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
  [IsCyclotomicExtension {4} ℚ K]
  (v : InfinitePlace K) (e : GaussianInt ≃+* 𝓞 K)
  (he : ∀ z : GaussianInt, emb (e z) v = (z:ℂ))

include he in
lemma gDisc_iff_idealBall (X : ℕ) (z : GaussianInt) :
    z ∈ gDisc X ↔ spanI (e z) ∈ idealBall K (16*X^2) := by
  rw [mem_gDisc, mem_idealBall, ne_eq, ne_eq, spanI_eq_zero, map_eq_zero_iff e e.injective,
    absNorm_spanI, ← Nat.cast_le (α:=ℝ), nrm_eq_norm_sq v, he, Nat.cast_mul, Nat.cast_pow]
  have h : ((16:ℕ):ℝ) * (X:ℝ)^2 = (4*(X:ℝ))^2 := by norm_num; ring
  rw [h, sq_le_sq₀ (norm_nonneg _) (by positivity)]

variable [Fintype (𝓞 K)ˣ] [IsPrincipalIdealRing (𝓞 K)] {d : 𝓞 K}

def gTerm (κ : ℝ) (χ : QChar d) (X : ℕ) (b : ℂ → ℂ) (z : GaussianInt) : ℂ :=
  ((wt (e z) : ℂ) * qCharEval χ (e z) - if χ = 1 then (κ : ℂ) else 0) * b ((z:ℂ) / X)

include he in
lemma gFiber (κ : ℝ) (χ : QChar d) (X : ℕ) (b : ℂ → ℂ)
    {I : Ideal (𝓞 K)} (hi : I ∈ idealBall K (16*X^2)) :
    boxCross κ χ I * unitTest v χ b (gRadius v X I) (emb (gen I)) =
      ∑ z ∈ (gDisc X).filter (fun z => spanI (e z) = I), gTerm e κ χ X b z := by
  let f : (𝓞 K)ˣ → GaussianInt := fun u => e.symm (gen I * (u : 𝓞 K))
  have hf : ∀ u, e (f u) = gen I * (u : 𝓞 K) := fun u => e.apply_symm_apply _
  have hs : ∀ u, spanI (e (f u)) = I := fun u => spanI_eq_iff_exists_unit.mpr ⟨u,hf u⟩
  have hinj : Function.Injective f := by
    intro u u' h
    exact Units.ext (mul_left_cancel₀ (gen_ne_zero (mem_idealBall.mp hi).1)
      ((hf u).symm.trans ((congrArg e h).trans (hf u'))))
  rw [unitTest, Finset.mul_sum]
  refine Finset.sum_bij (fun u _ => f u) ?_ (fun _ _ _ _ h => hinj h) ?_ ?_
  · intro u _
    refine Finset.mem_filter.mpr ⟨(gDisc_iff_idealBall v e he X _).mpr ?_, hs u⟩
    rwa [hs]
  · intro z hz
    obtain ⟨u,hu⟩ := spanI_eq_iff_exists_unit.mp (Finset.mem_filter.mp hz).2
    exact ⟨u,Finset.mem_univ _,e.injective ((hf u).trans hu.symm)⟩
  · intro u _
    have harg : ((gRadius v X I : ℝ):ℂ) * (emb (u : 𝓞 K) v *
        circleE (unitPhase (emb (gen I) v))) = (f u:ℂ) / X := by
      rw [← he, hf, emb_mul, Pi.mul_apply, gRadius, Complex.ofReal_div, Complex.ofReal_natCast]
      calc
        _ = (‖emb (gen I) v‖ : ℂ) * circleE (unitPhase (emb (gen I) v)) *
              emb (u : 𝓞 K) v / X := by ring
        _ = _ := by rw [dirE_unitPhase]
    rw [harg, gTerm, wt, hs, hf, qCharEval_mul, boxCross]
    by_cases hχ : χ = 1
    · subst χ
      rw [ite_eq_left rfl, qCharEval_one_apply (d := d) (u : 𝓞 K),
        ite_eq_left (qIsCoprime_unit d u)]
      ring
    · rw [ite_eq_right hχ]
      ring

include he in
lemma gDisc_identity (κ : ℝ) (χ : QChar d) (X : ℕ) (b : ℂ → ℂ) :
    (∑ z ∈ gDisc X, gTerm e κ χ X b z) =
      ∑ I ∈ idealBall K (16*X^2), boxCross κ χ I *
        unitTest v χ b (gRadius v X I) (emb (gen I)) := by
  have hm : ∀ z ∈ gDisc X, spanI (e z) ∈ idealBall K (16*X^2) :=
    fun z => (gDisc_iff_idealBall v e he X z).mp
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  exact Finset.sum_congr rfl fun _ hI => (gFiber v e he κ χ X b hI).symm

end GaussianFive
end

end

section

/- The average over residue characters has no loss in the modulus. -/
open NumberField CMGold Finset
open scoped Classical
noncomputable section
namespace GaussianFive

variable {K : Type} [Field K] [NumberField K] (e : GaussianInt ≃+* 𝓞 K)

def gResidueEquiv (q : GaussianInt) : Residue q ≃+* QMod (e q) :=
  Ideal.quotientEquiv _ _ e (by rw [Ideal.map_span, Set.image_singleton]; rfl)

omit [NumberField K] in
lemma gResidueEquiv_proj (q z : GaussianInt) :
    gResidueEquiv e q (proj q z) = qModMk (e q) (e z) := rfl

lemma gTotient_eq {q : GaussianInt} (hq : q ≠ 0) : qTotient (e q) = unitCount q := by
  have hd : e q ≠ 0 := (map_ne_zero_iff e e.injective).mpr hq
  let _ := fintypeQMod hd
  let _ : Fintype (QMod (e q))ˣ := Fintype.ofFinite _
  rw [← card_qMod_units_eq_qTotient hd, ← Nat.card_eq_fintype_card, unitCount]
  exact Nat.card_congr (Units.mapEquiv (gResidueEquiv e q).toMulEquiv).symm.toEquiv

lemma gBasis {q : GaussianInt} (hq : q ≠ 0) (r : (Residue q)ˣ)
    [Fintype (QChar (e q))] (κ : ℝ) (z : GaussianInt) :
    (∑ χ : QChar (e q), starRingEnd ℂ (qCharEval χ (e (liftRep q r))) *
      ((wt (e z) : ℂ) * qCharEval χ (e z) - if χ = 1 then (κ:ℂ) else 0)) =
      (unitCount q : ℂ) * (if proj q z = (r:Residue q) then (wt (e z):ℂ) else 0) - κ := by
  have hd : e q ≠ 0 := (map_ne_zero_iff e e.injective).mpr hq
  have hb : IsCoprime (e (liftRep q r)) (e q) := (coprime_liftRep q r).map e.toRingHom
  have heq : qModMk (e q) (e z) = qModMk (e q) (e (liftRep q r)) ↔ proj q z = r := by
    rw [← gResidueEquiv_proj, ← gResidueEquiv_proj, proj_liftRep]
    exact (gResidueEquiv e q).injective.eq_iff
  simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, qCharEval_one_apply, hb, map_one, one_mul]
  simp_rw [mul_left_comm (starRingEnd ℂ _) (wt (e z) : ℂ)]
  rw [← Finset.mul_sum, sum_qChar_eval_orthog hd hb, gTotient_eq e hq, heq]
  split <;> ring

def gResidueError (κ : ℝ) (X : ℕ) (q : GaussianInt) (r : (Residue q)ˣ) (b : ℂ → ℂ) : ℂ :=
  (∑ z ∈ (gDisc X).filter (fun z => proj q z = r), (wt (e z):ℂ) * b ((z:ℂ) / X)) -
    (κ:ℂ) * (∑ z ∈ gDisc X, b ((z:ℂ) / X)) / (unitCount q:ℂ)

lemma gOrthog {q : GaussianInt} (hq : q ≠ 0) (r : (Residue q)ˣ)
    [Fintype (QChar (e q))] (κ : ℝ) (X : ℕ) (b : ℂ → ℂ) :
    (∑ χ : QChar (e q), starRingEnd ℂ (qCharEval χ (e (liftRep q r))) *
      ∑ z ∈ gDisc X, gTerm e κ χ X b z) =
      (unitCount q:ℂ) * gResidueError e κ X q r b := by
  let _ : NeZero q := ⟨hq⟩
  have hφ : (unitCount q:ℂ) ≠ 0 := by exact_mod_cast (unitCount_pos q).ne'
  simp only [gResidueError, mul_sub, mul_div_cancel₀ _ hφ, Finset.sum_filter, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [gTerm, ← mul_assoc, ← Finset.sum_mul, gBasis e hq r κ z]
  split <;> ring

lemma gOrthog_bound {q : GaussianInt} (hq : q ≠ 0) (r : (Residue q)ˣ)
    (κ : ℝ) (X : ℕ) (b : ℂ → ℂ) {E : ℝ}
    (h : ∀ χ : QChar (e q), ‖∑ z ∈ gDisc X, gTerm e κ χ X b z‖ ≤ E) :
    ‖gResidueError e κ X q r b‖ ≤ E := by
  let _ : NeZero q := ⟨hq⟩
  have hd : e q ≠ 0 := (map_ne_zero_iff e e.injective).mpr hq
  let _ := fintypeQChar hd
  have hb : IsCoprime (e (liftRep q r)) (e q) := (coprime_liftRep q r).map e.toRingHom
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (unitCount_pos q) : (0:ℝ) < unitCount q)
  rw [← Complex.norm_natCast (unitCount q), ← norm_mul, ← gOrthog e hq r]
  refine (norm_sum_le_of_le _ (n := fun _ => E) (fun χ _ => ?_)).trans ?_
  · rw [norm_mul, RCLike.norm_conj, norm_qCharEval_eq_one_of_isCoprime hd χ hb, one_mul]
    exact h χ
  · simp [card_qChar_eq_qTotient hd, gTotient_eq e hq]

end GaussianFive
end

end

section

/- Elementary uniform bounds for the disc. -/
open NumberField CMGold Finset
open scoped Classical
noncomputable section
namespace GaussianFive

variable {K : Type} [Field K] [NumberField K] [IsPrincipalIdealRing (𝓞 K)]

lemma gVm_bound {X : ℕ} (hX : 0 < X) (hl : 1 ≤ Real.log X) {I : Ideal (𝓞 K)}
    (hi : I ∈ idealBall K (16*X^2)) : vm I ≤ (Real.log 16 + 2) * Real.log X := by
  obtain ⟨hI,hn⟩ := mem_idealBall.mp hi
  have hp : 0 < Ideal.absNorm I := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI)
  have hb := Real.log_le_log (Nat.cast_pos.mpr hp : (0:ℝ) < Ideal.absNorm I) (Nat.cast_le.mpr hn)
  rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_pow] at hb
  norm_num at hb
  exact (vm_le_log_absNorm I).trans (hb.trans (by
    rw [add_mul]
    exact add_le_add_left (le_mul_of_one_le_right (Real.log_nonneg (by norm_num)) hl) _))

lemma gCross_bound {X : ℕ} (hX : 0 < X) (hl : 1 ≤ Real.log X) {I : Ideal (𝓞 K)}
    (hi : I ∈ idealBall K (16*X^2)) (κ : ℝ) {d : 𝓞 K} (hd : d ≠ 0) (χ : QChar d) :
    ‖boxCross κ χ I‖ ≤ (Real.log 16 + 2 + |κ|) * Real.log X := by
  rw [boxCross, add_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (vm_nonneg I)]
    exact (mul_le_of_le_one_right (vm_nonneg I) (norm_qCharEval_le_one hd _ _)).trans
      (gVm_bound hX hl hi)
  · refine le_trans ?_ (le_mul_of_one_le_right (abs_nonneg κ) hl)
    split <;> simp

variable [IsTotallyComplex K] [IsCyclotomicExtension {4} ℚ K]

lemma gDisc_card {X : ℕ} (hX : 0 < X) : ((gDisc X).card:ℝ) ≤ 81 * (X:ℝ)^2 := by
  apply (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans
  rw [box_card, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_one]
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  norm_num
  calc
    _ ≤ (9*(X:ℝ))^2 := by gcongr; linarith
    _ = _ := by ring

lemma gBall_card (v : InfinitePlace K) {X : ℕ} (hX : 0 < X) :
    ((idealBall K (16*X^2)).card:ℝ) ≤ 81 * (X:ℝ)^2 := by
  obtain ⟨e,he⟩ := quartic_compatible K v
  have hc : (idealBall K (16*X^2)).card ≤ (gDisc X).card := by
    apply Finset.card_le_card_of_injOn (fun I => e.symm (gen I))
    · intro I hi
      rw [Finset.mem_coe, gDisc_iff_idealBall v e he, e.apply_symm_apply, spanI_gen]
      exact hi
    · exact (e.symm.injective.comp gen_injective).injOn
  exact (Nat.cast_le.mpr hc).trans (gDisc_card hX)

lemma gShell_mass (v : InfinitePlace K) (κ : ℝ) {X P : ℕ} (hX : 0 < X)
    (hl : 1 ≤ Real.log X) (hP : 1 ≤ P) {d : 𝓞 K} (hd : d ≠ 0) (χ : QChar d) :
    (∑ i ∈ Finset.range (4*P), ∑ I ∈ gShell K X P i, ‖boxCross κ χ I‖) ≤
      (81 * (Real.log 16 + 2 + |κ|)) * (X:ℝ)^2 * Real.log X := by
  rw [← gShell_sum X hP (fun I => ‖boxCross κ χ I‖)]
  refine (Finset.sum_le_card_nsmul _ _ _ (fun _ hi => gCross_bound hX hl hi κ hd χ)).trans ?_
  rw [nsmul_eq_mul]
  have h₁ : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
  exact (mul_le_mul_of_nonneg_right (gBall_card v hX) (by positivity)).trans_eq (by ring)

end GaussianFive
end

end

section

/- Bounds for mode polynomials on the shells from the origin. The finite
sum rearrangement and the frequency estimate follow CMGold.BoxGrid
(BoxShell.lean, Apache-2.0), with a separate endpoint argument for i = 0.
-/
open NumberField CMGold Finset
open scoped Classical
noncomputable section
namespace GaussianFive

variable {K : Type} [Field K] [NumberField K] [IsPrincipalIdealRing (𝓞 K)]

private lemma gFreq_le {ι : Type} [Fintype ι] {M : ℕ} {m : ι → ℤ}
    (hm : m ∈ freqBox ι M) : ‖fun i => (m i : ℝ)‖ ≤ M := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  rw [Real.norm_eq_abs]
  have h : |m j| ≤ (M:ℤ) := abs_le.mpr (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hm j))
  exact_mod_cast h

lemma gMode_shell {X P B k : ℕ} (hX : 2 ≤ X) (hl : 1 ≤ Real.log X)
    (hP : 1 ≤ P) (hPX : P^2 ≤ X) {C : ℝ} (hC : 0 < C) (κ : ℝ)
    {d : 𝓞 K} (hn : nrm d ≤ P) (χ : QChar d) {m : DIdx K → ℤ}
    (hm : m ∈ freqBox (DIdx K) (P^2))
    (he : ∀ N : ℕ, 2 ≤ N → ‖∑ I ∈ idealBall K N, boxCross κ χ I * mode χ m (emb (gen I))‖ ≤
      C * ((nrm d : ℝ) + ‖fun i => (m i : ℝ)‖ + 2) ^ k * N / Real.log N ^ B)
    {i : ℕ} (hi : i < 4*P) :
    ‖∑ I ∈ gShell K X P i, boxCross κ χ I * mode χ m (emb (gen I))‖ ≤
      2 * (C * (4 * (P:ℝ)^2)^k * (16 * (X:ℝ)^2) / Real.log X ^ B) := by
  have hc : (nrm d : ℝ) + ‖fun i => (m i : ℝ)‖ + 2 ≤ 4 * (P:ℝ)^2 := by
    have h₁ : (nrm d : ℝ) ≤ P := by exact_mod_cast hn
    have h₂ := gFreq_le hm
    rw [Nat.cast_pow] at h₂
    have hp : (1:ℝ) ≤ P := by exact_mod_cast hP
    nlinarith only [h₁,h₂,hp,sq_nonneg ((P:ℝ)-1)]
  have hend (j : ℕ) (hj : j ≤ 4*P) :
      ‖∑ I ∈ idealBall K (gCut X P j), boxCross κ χ I * mode χ m (emb (gen I))‖ ≤
      C * (4 * (P:ℝ)^2)^k * (16 * (X:ℝ)^2) / Real.log X ^ B := by
    by_cases hj0 : j = 0
    · rw [hj0, gCut_zero, gBall_zero, Finset.sum_empty, norm_zero]
      positivity
    have hge := gCut_min hP hPX hj0
    have hu : (gCut X P j : ℝ) ≤ 16 * (X:ℝ)^2 := by
      have h := gCut_mono X P hj
      rw [gCut_end X hP] at h
      exact_mod_cast h
    have hlo := Real.log_le_log (by positivity : 0 < (X:ℝ)) (Nat.cast_le.mpr hge)
    refine (he _ (hX.trans hge)).trans ?_
    exact div_le_div₀ (by positivity)
      (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hc _) hC.le)
        hu (by positivity) (by positivity)) (by positivity)
      (pow_le_pow_left₀ (by positivity) hlo _)
  rw [gShell, Finset.sum_sdiff_eq_sub (gBall_mono (gCut_mono X P (Nat.le_succ i))), two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hend _ hi) (hend _ hi.le))

lemma gPolynomial {S : Finset (Ideal (𝓞 K))} {U : Finset (DIdx K → ℤ)}
    (κ : ℝ) {d : 𝓞 K} (χ : QChar d) (f : Ideal (𝓞 K) → ℂ)
    (a : (DIdx K → ℤ) → ℂ) {E H : ℝ}
    (hf : ∀ I ∈ S, ‖f I - ∑ m ∈ U, a m * mode χ m (emb (gen I))‖ ≤ E)
    (hw : ∀ m ∈ U, ‖a m * ∑ I ∈ S, boxCross κ χ I * mode χ m (emb (gen I))‖ ≤ H) :
    ‖∑ I ∈ S, boxCross κ χ I * f I‖ ≤
      (∑ I ∈ S, ‖boxCross κ χ I‖) * E + (U.card : ℝ) * H := by
  let p (I : Ideal (𝓞 K)) := ∑ m ∈ U, a m * mode χ m (emb (gen I))
  refine (norm_le_norm_sub_add _ (∑ I ∈ S, boxCross κ χ I * p I)).trans (add_le_add ?_ ?_)
  · rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine norm_sum_le_of_le _ (fun I hI => ?_)
    rw [← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left (hf I hI) (norm_nonneg _)
  · have hr : (∑ I ∈ S, boxCross κ χ I * p I) =
        ∑ m ∈ U, a m * ∑ I ∈ S, boxCross κ χ I * mode χ m (emb (gen I)) := by
      simp only [p, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [hr]
    exact (norm_sum_le_of_le U (n := fun _ => H) hw).trans (by simp)

end GaussianFive
end

end

section

/- Uniform Lipschitz test estimates for the complete Gaussian disc.
The two approximation errors are O(L/P), where L is the Lipschitz
constant on the rescaled disc. P² frequencies suffice. -/
open NumberField CMGold Finset
open scoped Classical
noncomputable section
namespace GaussianFive

variable {K : Type} [Field K] [NumberField K] [IsPrincipalIdealRing (𝓞 K)]
  [IsTotallyComplex K] [IsCyclotomicExtension {4} ℚ K] [Fintype (𝓞 K)ˣ]

lemma gShell_approx (v : InfinitePlace K) :
    ∃ A : ℝ, 1 ≤ A ∧
    ∀ {X P : ℕ}, 0 < X → 1 ≤ P → ∀ {d : 𝓞 K}, d ≠ 0 → ∀ χ : QChar d,
    ∀ {b : ℂ → ℂ} {L : ℝ}, 1 ≤ L → SlowWeight b L → ∀ i : ℕ, i < 4*P →
    ∃ a : (DIdx K → ℤ) → ℂ, (∀ m, ‖a m‖ ≤ A) ∧ (∀ m, ¬ModeCompat χ m → a m = 0) ∧
      ∀ I ∈ gShell K X P i,
        ‖unitTest v χ b (gRadius v X I) (emb (gen I)) -
          ∑ m ∈ freqBox (DIdx K) (P^2), a m * mode χ m (emb (gen I))‖ ≤ A * L / P := by
  obtain ⟨C,hC,ha⟩ := exists_mode_approx K
  let U := (Fintype.card (𝓞 K)ˣ:ℝ)
  have hU : 0 ≤ U := Nat.cast_nonneg _
  let D := U * 4 * (2 * Real.pi)
  have hD : 0 ≤ D := by unfold D; positivity
  let A := U + C * (D + U) + 1
  have hA : 1 ≤ A := le_add_of_nonneg_left (by positivity)
  refine ⟨A,hA,?_⟩
  intro X P hX hP d hd χ b L hL hb i hi
  let r := (i:ℝ) / P
  have hr : |r| ≤ 4 := by
    rw [abs_of_nonneg (by unfold r; positivity)]
    exact (div_le_iff₀ (by positivity : (0:ℝ) < P)).mpr (by exact_mod_cast hi.le)
  have hLip : ∀ s t : DIdx K → ℝ, ‖s‖ ≤ 2 → ‖t‖ ≤ 2 →
      ‖unitTest v χ b r (archPoint s) - unitTest v χ b r (archPoint t)‖ ≤ D * L * ‖s-t‖ := by
    intro s t _ _
    exact (unitTest_angle v hd χ (zero_le_one.trans hL) hb hr s t).trans_eq
      (by unfold D U; ring)
  obtain ⟨a,hb₁,hb₂,hf⟩ := ha hd χ (unitTest v χ b r) U (D * L) hU (by positivity)
    (fun s _ => unitTest_bound v hd χ hb r (archPoint s))
    (fun x _ t ht => unitTest_scale v χ b r x t ht)
    (unitTest_unit v χ b r) hLip (P^2) (one_le_pow₀ hP)
  have hUA : U ≤ A := by
    unfold A
    exact (le_add_of_nonneg_right (by positivity : 0 ≤ C * (D + U))).trans
      (le_add_of_nonneg_right zero_le_one)
  refine ⟨a,fun m => (hb₁ m).trans hUA,hb₂,?_⟩
  intro I hI
  obtain ⟨hi₀,hi₁⟩ := gShell_radius v hX hI
  have h₁ := unitTest_radius v hd χ hb (gRadius v X I) r (emb (gen I))
  have h₂ := hf (emb (gen I)) (emb_ne_zero (gen_ne_zero hi₀))
  rw [Nat.cast_pow, Real.sqrt_sq (by positivity)] at h₂
  refine (norm_sub_le_norm_sub_add_norm_sub _ (unitTest v χ b r (emb (gen I))) _).trans ?_
  refine (add_le_add (h₁.trans (mul_le_mul_of_nonneg_left hi₁ (by positivity))) h₂).trans ?_
  calc
    _ = (U * L + C * (D*L + U)) / P := by unfold U; ring
    _ ≤ (U * L + C * (D*L + U*L)) / P := by
      have := le_mul_of_one_le_right hU hL
      gcongr
    _ = (U + C * (D + U)) * L / P := by ring
    _ ≤ A * L / P := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
      (by positivity)

lemma quartic_card_freq (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    [IsCyclotomicExtension {4} ℚ K] (P : ℕ) :
    (freqBox (DIdx K) (P^2)).card = 2 * P^2 + 1 := by
  rw [card_freqBox, Fintype.card_sum, Fintype.card_fin, NumberField.Units.rank,
    quartic_card_place]
  simp

private lemma gPoly_combine {X Y L P A G C : ℝ} (k B : ℕ)
    (hL : 0 ≤ L) (hY : 0 ≤ Y) (hP : 1 ≤ P) (hA : 0 ≤ A) (hC : 0 ≤ C) :
    G * X^2 * Y * (A * L / P) +
      4 * P * ((2*P^2+1) * (A * (2 * (C * (4 * P^2)^k * (16 * X^2) / Y^B)))) ≤
    max (G*A) (384*A*C*4^k) * X^2 * (L * Y / P + P^(3+2*k) / Y^B) := by
  have h : 2 * P^2 + 1 ≤ 3 * P^2 := by nlinarith
  calc
    _ ≤ G * X^2 * Y * (A * L / P) +
        4 * P * ((3*P^2) * (A * (2 * (C * (4 * P^2)^k * (16 * X^2) / Y^B)))) := by gcongr
    _ = G*A * X^2 * (L * Y / P) + 384*A*C*4^k * X^2 * (P^(3+2*k) / Y^B) := by
      rw [mul_pow 4, pow_add, pow_mul]
      ring
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
          (by positivity))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
          (by positivity))

theorem gCharacter (v : InfinitePlace K) {κ : ℝ} (hm : ModeEstimate K κ) :
    ∃ T : ℕ, ∀ B : ℕ, ∃ C : ℝ, 1 ≤ C ∧
    ∀ {X P : ℕ}, 2 ≤ X → 1 ≤ Real.log X → 1 ≤ P → P^2 ≤ X →
      ∀ {d : 𝓞 K}, d ≠ 0 → nrm d ≤ P → ∀ χ : QChar d,
      ∀ {b : ℂ → ℂ} {L : ℝ}, 1 ≤ L → SlowWeight b L →
      ‖∑ I ∈ idealBall K (16*X^2), boxCross κ χ I *
        unitTest v χ b (gRadius v X I) (emb (gen I))‖ ≤
        C * (X:ℝ)^2 * (L * Real.log X / P + (P:ℝ)^T / Real.log X ^ B) := by
  obtain ⟨A,hA,ha⟩ := gShell_approx v
  obtain ⟨k,hk⟩ := hm
  let G := 81 * (Real.log 16 + 2 + |κ|)
  have hG : 1 ≤ G := by
    unfold G
    linarith [Real.log_nonneg (show (1:ℝ) ≤ 16 by norm_num), abs_nonneg κ]
  refine ⟨3+2*k,?_⟩
  intro B
  obtain ⟨C,hC,he⟩ := hk B
  refine ⟨max (G*A) (384*A*C*4^k),
    (one_le_mul_of_one_le_of_one_le hG hA).trans (le_max_left _ _), ?_⟩
  intro X P hX hl hP hPX d hd hn χ b L hL hb
  have hX' : 0 < X := by omega
  have hp : (1:ℝ) ≤ P := by exact_mod_cast hP
  let E := A * L / P
  let H := 2 * (C * (4 * (P:ℝ)^2)^k * (16 * (X:ℝ)^2) / Real.log X ^ B)
  let U := freqBox (DIdx K) (P^2)
  have hH : 0 ≤ H := by unfold H; positivity
  have hE : 0 ≤ E := by unfold E; positivity
  rw [gShell_sum X hP]
  calc
    _ ≤ ∑ i ∈ Finset.range (4*P),
        ((∑ I ∈ gShell K X P i, ‖boxCross κ χ I‖) * E + (U.card:ℝ) * (A * H)) := by
      apply norm_sum_le_of_le
      intro i hi
      have hi' := Finset.mem_range.mp hi
      obtain ⟨a,ha₁,ha₂,haf⟩ := ha hX' hP hd χ hL hb i hi'
      refine gPolynomial (U := U) κ χ
        (fun I => unitTest v χ b (gRadius v X I) (emb (gen I))) a haf ?_
      intro m hmem
      by_cases hmc : ModeCompat χ m
      · rw [norm_mul]
        exact mul_le_mul (ha₁ _) (gMode_shell hX hl hP hPX hC κ hn χ hmem (he hd χ m hmc) hi')
          (norm_nonneg _) (by positivity)
      · rw [ha₂ m hmc, zero_mul, norm_zero]
        positivity
    _ = (∑ i ∈ Finset.range (4*P), ∑ I ∈ gShell K X P i, ‖boxCross κ χ I‖) * E +
        4 * P * ((2 * (P:ℝ)^2 + 1) * (A * H)) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      simp only [U, quartic_card_freq, Nat.cast_mul, Nat.cast_add, Nat.cast_pow,
        Nat.cast_ofNat, Nat.cast_one]
    _ ≤ G * (X:ℝ)^2 * Real.log X * E +
        4 * P * ((2 * (P:ℝ)^2 + 1) * (A * H)) := by
      apply add_le_add_left
      exact mul_le_mul_of_nonneg_right (gShell_mass v κ hX' hl hP hd χ) hE
    _ ≤ _ := gPoly_combine k B (by positivity) (by positivity) hp (by positivity) hC.le

end GaussianFive
end

end
