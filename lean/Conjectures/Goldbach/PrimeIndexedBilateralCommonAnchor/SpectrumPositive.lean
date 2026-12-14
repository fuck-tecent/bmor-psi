import Mathlib
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumLimit
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumSeries

open Matrix
open scoped ComplexOrder

namespace BilateralAnchor

def specPD {G : Type} [AddCommGroup G] (f : G → ℂ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (σ : ι → G),
    (Matrix.of fun i j => f (σ i - σ j)).PosSemidef

end BilateralAnchor

open Filter Topology Matrix
open scoped ComplexOrder ComplexConjugate

namespace BilateralAnchor

/-- With the positive character convention, the Fourier matrix is a
nonnegative linear combination of the outer products of character vectors. -/
theorem specHat_pd {M : ℕ} [NeZero M] (f : ZMod M → ℝ) (hf : ∀ n, 0 ≤ f n) :
    specPD (specHat f) := by
  intro ι _ σ
  let v (n : ZMod M) (i : ι) := ZMod.stdAddChar (n * σ i)
  have hmat : (Matrix.of fun i j => specHat f (σ i - σ j)) =
      ∑ n, (f n / (M : ℝ)) • vecMulVec (v n) (star (v n)) := by
    ext i j
    rw [Matrix.of_apply, specHat, Matrix.sum_apply, Finset.sum_div]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Matrix.smul_apply, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_natCast,
      vecMulVec_apply, Pi.star_apply, Complex.star_def, mul_sub, sub_eq_add_neg,
      AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
    unfold v
    ring
  rw [hmat]
  exact posSemidef_sum _ fun n _ => (posSemidef_vecMulVec_self_star (v n)).smul
    (div_nonneg (hf n) (Nat.cast_nonneg M))

theorem specFrame.coeff_pd (d : specFrame) (j : Bool ⊕ ℕ) : specPD (d.coeff j) := by
  intro ι _ σ
  cases j with
  | inl j =>
    have hw (x : ZMod d.M) : 0 ≤ d.weight j x := by
      cases j
      · exact (specA_bounds _ _).1
      · exact (specB_bounds _ _ _).1
    simp only [specFrame.coeff_inl, map_sub]
    exact specHat_pd _ hw ι (d.eval ∘ σ)
  | inr P =>
    have hg (x : ZMod d.M) : 0 ≤ specGate P x := by
      refine mul_nonneg (specPulse_bounds x).1 ?_
      have h := atomStepWeight_nonneg (P : ℝ) (x.val : ℤ)
      rw [atomStepWeight_eq_rough, Nat.floor_natCast, Int.natAbs_natCast] at h
      exact h
    simp only [specFrame.coeff_inr, map_sub]
    exact specHat_pd _ hg ι (d.eval ∘ σ)

/-- Lift each finite test family to the common label group, take the
entrywise limit there, and use closedness of the positive semidefinite cone. -/
theorem specRepresents.pd {d : ℕ → specFrame} {A : specData d}
    (ha : specRepresents d A) (j : Bool ⊕ ℕ) : specPD (A j) := by
  intro ι _ σ
  choose τ hτ using fun i => specClass_surjective d (σ i)
  let X (k : ℕ) := Matrix.of fun i l => (d k).coeff j (τ i - τ l)
  have ht : Tendsto X atTop (𝓝 (Matrix.of fun i l => A j (σ i - σ l))) := by
    change Tendsto (fun k i l => (d k).coeff j (τ i - τ l)) atTop
      (𝓝 (fun i l => A j (σ i - σ l)))
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun l => ?_
    simpa only [map_sub, hτ] using ha j (τ i - τ l)
  exact isClosed_setOfPred_posSemidef.mem_of_tendsto ht
    (Eventually.of_forall fun k => (d k).coeff_pd j ι τ)

end BilateralAnchor

open Finset Filter Topology
open scoped Classical

namespace BilateralAnchor

private theorem spec_slow_growth (a : ℕ → ℝ) (m : ℕ)
    (ha : 1 ≤ a 0) (hb : ∀ n : ℕ, a n ≤ ((n : ℝ) + 1) ^ m)
    (ε : ℝ) (he : 0 < ε) : ∃ n : ℕ, a (n + 1) ≤ (1 + ε) * a n := by
  by_contra! h
  have hr : 1 < 1 + ε := by linarith
  have hr₀ : 0 < 1 + ε := by linarith
  have hl (n : ℕ) : (1 + ε) ^ n ≤ a n := by
    induction n with
    | zero => simpa using ha
    | succ n ih =>
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left ih hr₀.le).trans (h n).le
  have ht := tendsto_pow_const_div_const_pow_of_one_lt m hr
  obtain ⟨n, hn⟩ := ((ht.eventually (gt_mem_nhds (inv_pos.mpr hr₀))).and
    (eventually_gt_atTop 0)).exists
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.2.ne'
  have hx := (div_lt_iff₀ (pow_pos hr₀ (n + 1))).mp hn.1
  rw [pow_succ', inv_mul_cancel_left₀ hr₀.ne', Nat.cast_succ] at hx
  exact (not_lt_of_ge ((hl n).trans (hb n))) hx

variable {G : Type*} [AddCommGroup G]

private noncomputable def spec_box (S : Finset G) (n : ℕ) : Finset G :=
  univ.image (fun k : S → Fin (n + 1) => ∑ i : S, (k i).val • i.val)

private theorem spec_mem_box {S : Finset G} {n : ℕ} {y : G} :
    y ∈ spec_box S n ↔ ∃ k : S → ℕ, (∀ i, k i ≤ n) ∧ (∑ i : S, k i • i.val) = y := by
  constructor
  · intro h
    obtain ⟨k, _, hk⟩ := mem_image.mp h
    exact ⟨fun i => (k i).val, fun i => Nat.le_of_lt_succ (k i).isLt, hk⟩
  · rintro ⟨k, h, hk⟩
    exact mem_image.mpr ⟨fun i => ⟨k i, Nat.lt_succ_of_le (h i)⟩, mem_univ _, hk⟩

private theorem spec_shift_box {S : Finset G} {n : ℕ} {x y : G}
    (hx : x ∈ S) (hy : y ∈ spec_box S n) : x + y ∈ spec_box S (n + 1) := by
  let z : S := ⟨x, hx⟩
  obtain ⟨k, hk, rfl⟩ := spec_mem_box.mp hy
  refine spec_mem_box.mpr ⟨fun i => (if i = z then 1 else 0) + k i, ?_, ?_⟩
  · intro i
    have := hk i
    dsimp only
    split <;> omega
  · simp [add_smul, sum_add_distrib, ite_smul, z]

/-- A single nonempty finite set nearly invariant under every prescribed shift. -/
theorem spec_folner (S : Finset G) (ε : ℝ) (he : 0 < ε) :
    ∃ A : Finset G, A.Nonempty ∧
      ∀ x ∈ S, (1 - ε) * (A.card : ℝ) ≤ ((A.filter fun y => x + y ∈ A).card : ℝ) := by
  have hn (n : ℕ) : (spec_box S n).Nonempty :=
    ⟨0, spec_mem_box.mpr ⟨fun _ => 0, fun _ => Nat.zero_le _, by simp⟩⟩
  have hcard (n : ℕ) : (spec_box S n).card ≤ (n + 1) ^ S.card := by
    unfold spec_box
    exact card_image_le.trans (by simp)
  obtain ⟨n, h⟩ := spec_slow_growth (fun n => ((spec_box S n).card : ℝ)) S.card
    (by exact_mod_cast card_pos.mpr (hn 0)) (fun n => by exact_mod_cast hcard n) ε he
  let A := spec_box S n
  let B := spec_box S (n + 1)
  have hsub : A ⊆ B := by
    intro y hy
    obtain ⟨k, hk, heq⟩ := spec_mem_box.mp hy
    exact spec_mem_box.mpr ⟨k, fun i => (hk i).trans (Nat.le_succ _), heq⟩
  refine ⟨A, hn n, ?_⟩
  intro x hx
  have hd : (A.filter fun y => x + y ∉ A).card ≤ (B \ A).card := by
    refine card_le_card_of_injOn (fun y => x + y) ?_ (fun _ _ _ _ h => add_left_cancel h)
    intro y hy
    obtain ⟨hy, hy'⟩ := mem_filter.mp hy
    exact mem_sdiff.mpr ⟨spec_shift_box hx hy, hy'⟩
  have h₁ : A.card + A.card ≤ (A.filter fun y => x + y ∈ A).card + B.card := by
    have h₂ := card_filter_add_card_filter_not (s := A) (fun y => x + y ∈ A)
    have h₃ := card_sdiff_add_card_eq_card hsub
    omega
  have h₂ : (A.card : ℝ) + A.card ≤ ((A.filter fun y => x + y ∈ A).card : ℝ) + B.card := by
    exact_mod_cast h₁
  change (B.card : ℝ) ≤ (1 + ε) * A.card at h
  linarith

end BilateralAnchor

open Finset Matrix
open scoped ComplexOrder Classical Pointwise

namespace BilateralAnchor
variable {G : Type} [AddCommGroup G]

theorem specPD.mul {f g : G → ℂ} (hf : specPD f) (hg : specPD g) :
    specPD (fun x => f x * g x) := by
  intro ι h σ
  exact (hf ι σ).hadamard (hg ι σ)

theorem specPD.pull {H : Type} [AddCommGroup H] {f : G → ℂ} (hf : specPD f)
    (p : H → G) (hp : ∀ x y, p (x-y) = p x - p y) :
    specPD (fun x => f (p x)) := by
  intro ι h σ
  simp only [hp]
  exact hf ι (fun i => p (σ i))

theorem specPD.quad {f g h k : G → ℂ} (hf : specPD f) (hg : specPD g)
    (hh : specPD h) (hk : specPD k) :
    specPD (fun w : G × G =>
      f w.1 * g w.2 * h (-(w.1+w.2)) * k ((6:ℕ) • (w.1-w.2))) :=
  (((hf.pull Prod.fst (fun _ _ => rfl)).mul (hg.pull Prod.snd (fun _ _ => rfl))).mul
    (hh.pull (fun w : G × G => -(w.1+w.2)) (by intros; simp only [Prod.fst_sub, Prod.snd_sub]; abel))).mul
    (hk.pull (fun w : G × G => (6:ℕ) • (w.1-w.2)) (by intros; simp only [Prod.fst_sub, Prod.snd_sub]; abel))

theorem specPD.double {f : G → ℂ} (hf : specPD f) (A : Finset G) :
    0 ≤ ∑ y ∈ A, ∑ z ∈ A, f (y-z) := by
  have h := (hf ↥A Subtype.val).dotProduct_mulVec_nonneg (fun _ => (1:ℂ))
  rw [← sum_attach A (fun y => ∑ z ∈ A, f (y-z))]
  have he (y : G) := sum_attach A (fun z => f (y-z))
  simp_rw [← he]
  simpa only [dotProduct,mulVec,Pi.star_apply,star_one,one_mul,mul_one,of_apply,
    ← attach_eq_univ] using h

noncomputable def specOverlap (A : Finset G) (x : G) : ℝ :=
  ((A.filter fun y => x+y ∈ A).card:ℝ) / A.card

theorem specPD.overlap {f : G → ℂ} (hf : specPD f) (A : Finset G) :
    0 ≤ ∑' x, ((specOverlap A x):ℂ) * f x := by
  have he (x : G) : ((specOverlap A x):ℂ) * f x =
      (A.card:ℂ)⁻¹ * ∑ y ∈ A, if x+y ∈ A then f x else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    unfold specOverlap
    push_cast
    ring
  rw [tsum_eq_sum (s := A-A)]
  · simp_rw [he]
    rw [← mul_sum,sum_comm]
    have ha (y : G) (hy : y ∈ A) :
        (∑ x ∈ A-A, if x+y ∈ A then f x else 0) = ∑ z ∈ A, f (z-y) := by
      rw [← sum_filter]
      symm
      refine sum_bij' (fun z _ => z-y) (fun x _ => x+y) ?_ ?_ ?_ ?_ ?_
      · intro z hz
        exact mem_filter.mpr ⟨mem_sub.mpr ⟨z,hz,y,hy,rfl⟩,by simpa⟩
      · exact fun x hx => (mem_filter.mp hx).2
      · exact fun z _ => sub_add_cancel z y
      · exact fun x _ => add_sub_cancel_right x y
      · exact fun z _ => rfl
    rw [sum_congr rfl ha,sum_comm]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (hf.double A)
  · intro x hx
    rw [he,sum_eq_zero,mul_zero]
    intro y hy
    exact ite_eq_right fun h => hx (mem_sub.mpr ⟨x+y,h,y,hy,add_sub_cancel_right x y⟩)

end BilateralAnchor

open Finset Filter Topology
open scoped ComplexOrder Classical
namespace BilateralAnchor
variable {G : Type} [AddCommGroup G]

theorem specOverlap_bounds (A : Finset G) (x : G) :
    0 ≤ specOverlap A x ∧ specOverlap A x ≤ 1 := by
  unfold specOverlap
  exact ⟨by positivity, div_le_one_of_le₀ (Nat.cast_le.mpr (card_filter_le _ _))
    (Nat.cast_nonneg _)⟩

theorem spec_overlap_limit (G : Type) [AddCommGroup G] :
    ∃ A : Finset G × ℕ → Finset G, ∀ x : G,
      Tendsto (fun s => specOverlap (A s) x) atTop (𝓝 1) := by
  choose A hA h using fun s : Finset G × ℕ =>
    spec_folner s.1 (1 / ((s.2:ℝ)+1)) (by positivity)
  refine ⟨A,fun x => ?_⟩
  have hsnd : Tendsto (@Prod.snd (Finset G) ℕ) atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [eventually_ge_atTop ((∅:Finset G),n)] with s hs
    exact hs.2
  have ht : Tendsto (fun s : Finset G × ℕ => 1 - 1 / ((s.2:ℝ)+1)) atTop (𝓝 1) := by
    simpa only [sub_zero,Function.comp_apply] using
      (tendsto_const_nhds (x := (1:ℝ))).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp
          hsnd)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_
    (Eventually.of_forall fun s => (specOverlap_bounds (A s) x).2)
  filter_upwards [eventually_ge_atTop (({x} : Finset G),0)] with s hs
  have ha : 0 < ((A s).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (hA s))
  exact (le_div_iff₀ ha).mpr (h s x (hs.1 (mem_singleton_self x)))

/-- A summable positive definite function has nonnegative total sum.
Averages over differences converge by domination. -/
theorem specPD.tsum {f : G → ℂ} (hf : specPD f) (hs : Summable f) :
    0 ≤ ∑' x, f x := by
  obtain ⟨A,ht⟩ := spec_overlap_limit G
  have hc : Tendsto (fun s => ∑' x, (specOverlap (A s) x:ℂ) * f x) atTop
      (𝓝 (∑' x, f x)) := by
    refine tendsto_tsum_of_dominated_convergence hs.norm (fun x => ?_)
      (Eventually.of_forall fun s x => ?_)
    · simpa only [Function.comp_apply,Complex.ofReal_one, one_mul] using
        (Complex.continuous_ofReal.continuousAt.tendsto.comp (ht x)).mul_const (f x)
    · rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (specOverlap_bounds _ _).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (specOverlap_bounds _ _).2
  exact ge_of_tendsto hc (Eventually.of_forall fun s => hf.overlap (A s))

end BilateralAnchor

open Filter Topology
open scoped ComplexOrder
namespace BilateralAnchor

variable {d : ℕ → specFrame}

def specCubic {G : Type} (f : G → ℂ) := Summable fun x => ‖f x‖ ^ 3

theorem specSeries_nonneg (hs : specStable d) {f g h k : specGroup d → ℂ}
    (hf : specPD f) (hg : specPD g) (hh : specPD h) (hk : specPD k)
    (af : specCubic f) (ag : specCubic g) (ah : specCubic h)
    (ak : Summable fun x => ‖k x‖) :
    0 ≤ specSeries f g h k :=
  (hf.quad hg hh hk).tsum (spec_summable hs af ag ah ak)

/-- Positive definite dominance in each node increases the full series. -/
theorem specSeries_mono (hs : specStable d) {f g h f' g' h' k : specGroup d → ℂ}
    (hf : specPD f) (hg : specPD g) (hh' : specPD h') (hg' : specPD g') (hk : specPD k)
    (df : specPD fun x => f' x - f x) (dg : specPD fun x => g' x - g x)
    (dh : specPD fun x => h' x - h x)
    (af : specCubic f) (ag : specCubic g) (ah : specCubic h)
    (af' : specCubic f') (ag' : specCubic g') (ah' : specCubic h')
    (ak : Summable fun x => ‖k x‖) :
    specSeries f g h k ≤ specSeries f' g' h' k := by
  have a := spec_summable hs af ag ah ak
  have b := spec_summable hs af ag ah' ak
  have c := spec_summable hs af ag' ah' ak
  have e := spec_summable hs af' ag' ah' ak
  calc
    specSeries f g h k ≤ specSeries f g h' k := by
      apply sub_nonneg.mp
      unfold specSeries
      rw [← b.tsum_sub a]
      apply specPD.tsum _ (b.sub a)
      simpa only [mul_sub,sub_mul, Pi.sub_apply] using hf.quad hg dh hk
    _ ≤ specSeries f g' h' k := by
      apply sub_nonneg.mp
      unfold specSeries
      rw [← c.tsum_sub b]
      apply specPD.tsum _ (c.sub b)
      simpa only [mul_sub,sub_mul, Pi.sub_apply] using hf.quad dg hh' hk
    _ ≤ specSeries f' g' h' k := by
      apply sub_nonneg.mp
      unfold specSeries
      rw [← e.tsum_sub c]
      apply specPD.tsum _ (e.sub c)
      simpa only [mul_sub,sub_mul, Pi.sub_apply] using df.quad hg' hh' hk

theorem specRepresents.comparison {A : specData d} (ha : specRepresents d A)
    (hd : specSeq d) (hs : specStable d) (B : Bool → specGroup d → ℂ)
    (hb : ∀ j, specPD (B j)) (hdiff : ∀ j, specPD fun x => A (.inl j) x - B j x)
    (hc : ∀ j, specCubic (B j)) (j : Bool) :
    Tendsto (fun P => specSeries (B j) (B j) (B (!j)) (A (.inr P))) atTop (𝓝 0) := by
  have hw (b : Bool) : specCubic (A (.inl b)) := spec_cube_of_restriction
    (spec_weight_sum_limits hs b (A := A (.inl b)) (ha (.inl b))).1
  have hk (P : ℕ) := (spec_gate_sum_limits hs hd P (A := A (.inr P)) (ha (.inr P))).1
  have hv := (ha.limit hd hs j).1
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun P => norm_nonneg _) ?_ (tendsto_zero_iff_norm_tendsto_zero.mp hv)
  intro P
  have hn := specSeries_nonneg hs (hb j) (hb j) (hb (!j)) (ha.pd (.inr P))
    (hc j) (hc j) (hc (!j)) (hk P)
  have hm := specSeries_mono hs (hb j) (hb j) (ha.pd (.inl (!j))) (ha.pd (.inl j))
    (ha.pd (.inr P)) (hdiff j) (hdiff j) (hdiff (!j)) (hc j) (hc j) (hc (!j))
    (hw j) (hw j) (hw (!j)) (hk P)
  have hn' := hn.trans hm
  rw [← Complex.norm_of_nonneg' hn,← Complex.norm_of_nonneg' hn'] at hm
  exact (Complex.le_def.mp hm).1

end BilateralAnchor
