import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.BaseRank
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.FastChain
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Fourier
import Mathlib.RingTheory.Radical.Basic
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.SignedSurface
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Enlarge
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Conclusion

/-
Full-modulus even moments of shifted Jacobi sums over the polynomial ring over F₃.

The expansion in Basic separates even multiplicities from the correlations.
Euler removes the bad fibres and expresses the remaining correlations through
power sums. Fourier bounds the positive spectrum by detecting its powers on
arbitrarily long chains. SignedSurface and FastChain supply that detection.

The spectral construction uses the Dwork trace formula and finite-dimensional
generalised eigenspaces. BaseRank controls the untwisted surface. In the chain
we retain the stronger coefficient bounds on nonzero eigenspaces. Each step
of StackFold eliminates five directions with those bounds, leaving the time
coordinates and one logarithmic coordinate. RowsClear treats that last system
for a suitable scalar in a finite extension. Conclusion assembles the chains.

The moment problem and the Euler expansion follow Du, Wang and Shen
(https://hexagonmath.org/2612.02854v1). The chain argument is inspired by
https://hexagonmath.org/2611.00789 and Zhang, Lemma 2.6
(https://arxiv.org/abs/2611.30749).
-/

namespace FullMoment
open Polynomial Finset UniqueFactorizationMonoid
open scoped Classical
noncomputable section

lemma radical_monic {Δ : Poly} (h : Δ ≠ 0) : (radical Δ).Monic := by
  apply monic_prod_of_monic
  intro p hp
  obtain ⟨hi,hn,_⟩ := (mem_normalizedFactors_iff' h).mp (mem_primeFactors.mp hp)
  exact (normalize_eq_self_iff_monic hi.ne_zero).mp hn

lemma radical_at {Δ : Poly} (h : Δ ≠ 0)
    {F : Type} [Field F] [Algebra (ZMod 3) F] (t : F) :
    aeval t (radical Δ) = 0 ↔ aeval t Δ = 0 := by
  constructor
  · intro hz
    exact zero_dvd_iff.mp (hz ▸ (map_dvd (aeval t) (radical_dvd_self (a := Δ))))
  · intro hz
    obtain ⟨m,hm⟩ := exists_dvd_radical_self_pow h
    have hu := map_dvd (aeval t) hm
    rw [hz,map_pow,zero_dvd_iff] at hu
    exact eq_zero_of_pow_eq_zero hu

variable {r : ℕ} (b : Fin (2*r) → Poly) {Δ : Poly}

lemma fiber_radical (h : Δ ≠ 0) {F : Type} [Field F] [Fintype F]
    [Algebra (ZMod 3) F] [DecidableEq F] :
    (fiberFn b (radical Δ) : F → ℂ) = fiberFn b Δ := by
  funext t
  simp only [fiberFn, ne_eq, radical_at h]

lemma surface_radical (h : Δ ≠ 0) (j : ℕ) : surface b (radical Δ) j = surface b Δ j := by
  let : Fintype (GaloisField 3 j) := Fintype.ofFinite _
  rw [surface_sum,surface_sum,fiber_radical b h]

def restoreSpectrum (h : Δ ≠ 0) (s : SurfaceSpectrum b (radical Δ)) :
    SurfaceSpectrum b Δ where
  npos := s.npos
  nneg := s.nneg
  top := s.top
  low := s.low
  trace_eq j hj := (surface_radical b h j).symm.trans (s.trace_eq j hj)
  detection := by
    intro k hk
    obtain ⟨d,hd,m,z,hz,hh⟩ := s.detection k hk
    refine ⟨d,hd,m,z,hz,fun u hu => ?_⟩
    obtain ⟨g,c,he⟩ := hh u hu
    refine ⟨g,c,he.trans ?_⟩
    let : Fintype (GaloisField 3 (d*u)) := Fintype.ofFinite _
    simp only [chainDifference,surface_radical b h,fiber_radical b h]

lemma surface_add_zero (Δ : Poly) (j : ℕ) [Fintype (GaloisField 3 j)] :
    surface b Δ j = surface b (X * Δ) j + fiberFn b Δ (0 : GaloisField 3 j) := by
  rw [surface_sum,surface_sum]
  have ht : fiberFn b (X * Δ) (0 : GaloisField 3 j) = 0 := by simp [fiberFn]
  rw [← sum_erase_add _ _ (mem_univ (0 : GaloisField 3 j)),
    ← sum_erase_add _ (fiberFn b (X * Δ)) (mem_univ (0 : GaloisField 3 j)),ht,add_zero]
  refine congrArg (· + _) (sum_congr rfl ?_)
  intro t ht
  simp [fiberFn,(mem_erase.mp ht).1]

lemma surface_remove_zero (Δ : Poly) (j : ℕ) (hj : 1 ≤ j) :
    ‖surface b Δ j - surface b (X * Δ) j‖ ≤ (3:ℝ)^j := by
  let : Fintype (GaloisField 3 j) := Fintype.ofFinite _
  rw [surface_add_zero, add_sub_cancel_left]
  unfold fiberFn
  split
  · rw [Complex.norm_real, Real.norm_eq_abs, rootSum]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (b := ∑ _x : GaloisField 3 j, (1:ℝ)) (sum_le_sum fun x _ =>
      Chowla02.quad_abs_le_one _) ?_
    simp [card_extension hj]
  · rw [norm_zero]
    positivity

end
end FullMoment

namespace FullMoment
open Polynomial Finset UniqueFactorizationMonoid
open scoped Classical
noncomputable section

section Support
variable {r s : ℕ} {A F : Type} [DecidableEq A] [Field F] [DecidableEq F] [Fintype F]

lemma oddSupport_enum (a : Fin (2*r) → A)
    (ho : ¬ ∀ y : A, Even ((univ.filter fun i => a i = y).card)) :
    ∃ s, 1 ≤ s ∧ s ≤ r ∧ Nonempty (Fin (2*s) ≃ ↥(oddSupport a)) := by
  obtain ⟨s, hs⟩ := oddSupport_card_even a
  have hp := card_pos.mpr (oddSupport_nonempty a ho)
  have hb : (oddSupport a).card ≤ 2*r := by
    refine (card_le_card (filter_subset _ _)).trans (card_image_le.trans ?_)
    rw [card_univ, Fintype.card_fin]
  exact ⟨s, by omega, by omega, ⟨(Finset.equivFinOfCardEq (s := oddSupport a) (n := 2*s) (by omega)).symm⟩⟩

lemma oddSupport_back (a : Fin (2*r) → A) (e : Fin (2*s) ≃ ↥(oddSupport a)) :
    ∀ i, ∃ j, a j = (e i).val := by
  intro i
  exact (mem_image.mp (mem_filter.mp (e i).property).1).imp fun _ h => h.2

lemma enum_injective (a : Fin (2*r) → A) (e : Fin (2*s) ≃ ↥(oddSupport a)) :
    Function.Injective (fun i => (e i).val) := fun _ _ h => e.injective (Subtype.ext h)

lemma inj_has_odd (a : Fin (2*s) → A) (hs : 1 ≤ s) (ha : Function.Injective a) :
    ¬ ∀ y : A, Even ((univ.filter fun i => a i = y).card) := by
  let i : Fin (2*s) := ⟨0,by omega⟩
  intro hh
  have he : (univ.filter fun j => a j = a i) = {i} := by
    ext j
    simp [ha.eq_iff]
  have h0 := hh (a i)
  rw [he, card_singleton] at h0
  exact (by decide : ¬Even 1) h0

lemma odd_prod_char (a : Fin (2*r) → A) (e : Fin (2*s) ≃ ↥(oddSupport a)) (f : A → F)
    (hf : ∀ i, f (a i) ≠ 0) :
    quadraticChar F (∏ i, f (a i)) = quadraticChar F (∏ j, f (e j).val) := by
  rw [map_prod, map_prod]
  have hs : (∏ j, quadraticChar F (f (e j).val)) =
      ∏ y ∈ oddSupport a, quadraticChar F (f y) :=
    (e.prod_comp (fun j => quadraticChar F (f j.val))).trans (prod_coe_sort (oddSupport a) (fun y => quadraticChar F (f y)))
  rw [hs, ← prod_fiberwise_of_maps_to' (s := univ) (t := univ.image a) (g := a)
    (fun i hi => mem_image_of_mem _ hi) (fun y => quadraticChar F (f y)),
    oddSupport, prod_filter]
  refine prod_congr rfl fun y hy => ?_
  obtain ⟨i, _, rfl⟩ := mem_image.mp hy
  rw [prod_const]
  let n := (univ.filter fun j => a j = a i).card
  change _ ^ n = if ¬Even n then _ else _
  have hp : quadraticChar F (f (a i)) ^ n = quadraticChar F (f (a i)) ^ (n % 2) := by
    conv_lhs => rw [← Nat.mod_add_div n 2, pow_add, pow_mul, quadraticChar_sq_one (hf i),
      one_pow, mul_one]
  rw [hp]
  by_cases h : Even n
  · rw [ite_eq_right (not_not.mpr h), Nat.even_iff.mp h, pow_zero]
  rw [ite_eq_left h, show n % 2 = 1 by rw [Nat.even_iff] at h; omega, pow_one]

variable [Algebra (ZMod 3) F]

lemma rootSum_delete {H : ℕ} (b : Fin (2*r) → ↥(vec H)) (e : Fin (2*s) ≃ ↥(oddSupport b))
    (t : F) :
    |rootSum (fun i => (b i).val) t - rootSum (fun i => (e i).val.val) t| ≤ 2 * (r:ℝ) := by
  let f := fun y : ↥(vec H) => aeval t y.val
  let Z := univ.image (fun i => -f (b i))
  have hz : (Z.card : ℝ) ≤ 2 * (r:ℝ) := by
    have hc : Z.card ≤ 2*r := card_image_le.trans (by rw [card_univ,Fintype.card_fin])
    exact_mod_cast hc
  rw [rootSum, rootSum, ← sum_sub_distrib]
  rw [← sum_subset (subset_univ Z) (by
    intro x _ hx
    have hne (i) : x + f (b i) ≠ 0 := by
      intro he
      exact hx (mem_image.mpr ⟨i,mem_univ _,(eq_neg_of_add_eq_zero_left he).symm⟩)
    exact sub_eq_zero.mpr (congrArg Int.cast (odd_prod_char b e (fun y => x + f y) hne)))]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ _x ∈ Z, (1:ℝ)) (sum_le_sum fun x hx => ?_) (by simpa using hz)
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  have he : (∏ j, (-f (b i) + aeval t (b j).val)) = 0 :=
    prod_eq_zero (mem_univ i) (neg_add_cancel _)
  rw [he, quadraticChar_zero, Int.cast_zero, zero_sub, abs_neg]
  exact Chowla02.quad_abs_le_one _

end Support

theorem surface_delete {H r s : ℕ} (b : Fin (2*r) → ↥(vec H))
    (e : Fin (2*s) ≃ ↥(oddSupport b)) (Δ : Poly) (j : ℕ) (hj : 1 ≤ j) :
    ‖surface (fun i => (b i).val) Δ j - surface (fun i => (e i).val.val) Δ j‖ ≤
      (2 * (r:ℝ)) * 3^j := by
  let : Fintype (GaloisField 3 j) := Fintype.ofFinite _
  rw [surface_sum, surface_sum, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (b := ∑ _ : GaloisField 3 j, 2 * (r:ℝ)) (sum_le_sum fun t _ => ?_) ?_
  · unfold fiberFn
    split
    · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact rootSum_delete b e t
    rw [sub_zero, norm_zero]
    positivity
  rw [sum_const, card_univ, card_extension hj, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm]

variable (r B N : ℕ)

def HasDistinctSpectra : Prop :=
  ∀ (s : ℕ), 1 ≤ s → s ≤ r →
    ∀ (H : ℕ) (b : Fin (2*s) → ↥(vec H)), Function.Injective b →
      ∀ P : Poly, P.Monic → Squarefree P → 0 < P.natDegree → P.natDegree ≤ (2*r)^2 * H + 1 →
        (∀ i j, i ≠ j → ∃ m : ℕ, (b i).val - (b j).val ∣ P^m) →
        ∃ z : SurfaceSpectrum (fun i => (b i).val) P, z.npos ≤ B * (H+1) ∧ z.nneg ≤ N

theorem reduce_distinct_spectrum (h : HasDistinctSpectra r B N)
    (H : ℕ) (b : Fin (2*r) → ↥(vec H)) (ho : ¬evenTuple (vec H) r b) :
    ∃ Δ : Poly, Δ ≠ 0 ∧ Δ.natDegree ≤ (2*r)^2 * H ∧
      (∀ p : Poly, ¬ p ∣ Δ → ∀ i j, p ∣ (b i).val - (b j).val → (b i).val = (b j).val) ∧
      ∃ (m : ℕ) (z : Fin m → ℂ), m ≤ N ∧ (∀ i, ‖z i‖ ≤ 9) ∧
        ∀ j : ℕ, 1 ≤ j → ‖surface (fun i => (b i).val) Δ j + ∑ i, z i ^ j‖ ≤
          ((B:ℝ) * (H+1) + 1 + 2*r) * 3^j := by
  obtain ⟨Δ, hΔ, hd, hs⟩ := delta_exists b
  refine ⟨Δ,hΔ,hd,hs,?_⟩
  have ho₀ : ¬ ∀ y : ↥(vec H), Even ((univ.filter fun i => b i = y).card) := by
    intro hh
    apply ho
    intro y
    obtain ⟨m,hm⟩ := hh y
    exact ⟨m, Eq.trans (congrArg Finset.card (by ext; simp)) hm⟩
  obtain ⟨s,hs₁,hsr,⟨e⟩⟩ := oddSupport_enum b ho₀
  let b' := fun i => (e i).val
  have hinj : Function.Injective b' := enum_injective b e
  have ho' : ¬ ∀ y : Poly, Even ((univ.filter fun i => (b' i).val = y).card) :=
    inj_has_odd (fun i => (b' i).val) hs₁ (Subtype.val_injective.comp hinj)
  have hs' (p : Poly) (hp : ¬ p ∣ Δ) (i j) :
      p ∣ (b' i).val - (b' j).val → (b' i).val = (b' j).val := by
    obtain ⟨u,hu⟩ := oddSupport_back b e i
    obtain ⟨v,hv⟩ := oddSupport_back b e j
    simpa only [hu,hv,b'] using hs p hp u v
  have hx : X * Δ ≠ 0 := mul_ne_zero X_ne_zero hΔ
  obtain ⟨m,hm⟩ := exists_dvd_radical_self_pow hx
  have hx' : (X : Poly) ∣ radical (X * Δ) :=
    (dvd_radical_iff (prime_X.isRadical) hx).mpr (dvd_mul_right _ _)
  have hpos : 0 < (radical (X*Δ)).natDegree :=
    lt_of_lt_of_le (by simp : 0 < (X : Poly).natDegree)
      (natDegree_le_of_dvd hx' radical_ne_zero)
  have hdeg : (radical (X*Δ)).natDegree ≤ (2*r)^2 * H + 1 := by
    refine (natDegree_le_of_dvd radical_dvd_self hx).trans ?_
    rw [natDegree_mul X_ne_zero hΔ,natDegree_X]
    omega
  have hdiff (i j) (hij : i ≠ j) :
      ∃ m : ℕ, (b' i).val - (b' j).val ∣ radical (X*Δ)^m := by
    have hdiv : (b' i).val - (b' j).val ∣ Δ := by
      by_contra hn
      exact hij (hinj (Subtype.ext (hs' _ hn i j dvd_rfl)))
    exact ⟨m,(dvd_mul_of_dvd_right hdiv X).trans hm⟩
  obtain ⟨z,hp,hn⟩ := h s hs₁ hsr H b' hinj _ (radical_monic hx) squarefree_radical hpos hdeg hdiff
  let t := restoreSpectrum _ hx z
  have hsep (p : Poly) (hp : ¬ p ∣ X * Δ) :=
    hs' p (fun h' => hp (dvd_mul_of_dvd_right h' _))
  refine ⟨t.nneg,t.low,hn,t.low_bound ho' hsep,fun j hj => ?_⟩
  let f := fun i => (b i).val
  let f' := fun i => (b' i).val
  rw [show surface f Δ j + ∑ i, t.low i ^ j =
      ((surface f' (X*Δ) j + ∑ i, t.low i ^ j) + (surface f' Δ j - surface f' (X*Δ) j)) +
      (surface f Δ j - surface f' Δ j) by ring]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add (t.trace_bound ho' hsep j hj) (surface_remove_zero f' Δ j hj)))
    (surface_delete b e Δ j hj)).trans ?_)
  rw [add_mul, add_mul, one_mul]
  gcongr
  change (z.npos:ℝ) ≤ _
  exact_mod_cast hp

theorem moment_of_distinct_spectra (h : HasDistinctSpectra r B N) (C ε : ℝ)
    (hC : 0 < C) (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ (n L H : ℕ) (α : Poly → ℂ),
      (L : ℝ) ≤ C*n → (H : ℝ) ≤ C*n → (∀ b ∈ vec H, ‖α b‖ ≤ 1) →
      mainSum r L H α ≤ M * ((3:ℝ)^((L:ℝ)+ε*n) + (3:ℝ)^(2*(L:ℤ)-(r:ℤ)*H)) := by
  let A := (B:ℝ)*(C+1)+1+2*r
  obtain ⟨M,hM,hm⟩ := surface_to_corr r C ε A 9 N hC hε (by unfold A; positivity) (by norm_num)
  refine ⟨M+(r:ℝ)^(2*r),by positivity,fun n L H α hL hH hα => ?_⟩
  have hc (b : Fin (2*r) → ↥(vec H)) (ho : ¬evenTuple (vec H) r b) :
      |corr (vec H) (rows L) r rowChar b| ≤ M * (3:ℝ)^((L:ℝ)+ε*n) := by
    obtain ⟨Δ,hΔ,hd,hs,m,z,hz,hb,ht⟩ := reduce_distinct_spectrum r B N h H b ho
    refine hm n L H b hL hH ho Δ hΔ hd hs m z hz hb (fun j hj _ => (ht j hj).trans ?_)
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc
      _ ≤ (B:ℝ) * ((C+1)*(n+1)) + (n+1) + 2*r*(n+1) := by
        refine add_le_add ?_ (le_mul_of_one_le_right (by positivity) (by simp))
        gcongr <;> nlinarith
      _ = _ := by unfold A; ring
  refine (main_le_odd_add hα).trans ((add_le_add (oddSum_le hα (by positivity) hc)
    le_rfl).trans ?_)
  rw [mul_add]
  gcongr <;> simp [hM.le]

end
end FullMoment

namespace FullMoment
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment.Germ
open scoped Classical
noncomputable section

variable {r d k M : ℕ} {b : Fin (2*r) → Poly} {Δ P : Poly} {ρ : Radius}
    {Q : MvPolynomial (Fin 6) K} {A B : ℕ}

lemma RanksFor.counts_of_phase (h : RanksFor Q A B)
    (Y : PaddedSixReal b Δ Q ρ) (hy : sixNear b Δ Q ρ)
    (S : Finset K) (hs : ∀ z ∈ S, z ≠ 0) :
    (∑ z ∈ S, ((plainModel Y hy).mult z).toNat) ≤ A ∧
    (∑ z ∈ S, (-(plainModel Y hy).mult z).toNat) ≤ B := by
  obtain ⟨J,j,x,W,e,hP,hb⟩ := h
  have hh := hb.transport ((padTarget_form (phaseCoeffs 1 (sixPoly b Δ))
    (phaseIndices (sixPoly b Δ)) _).trans hP.symm)
  have hn : Fintype.card (Fin 6) = 5+1 := by simp
  have ht := (Y.conjugated_compatible sixMask hy e).counts (Y.conjugated_gains sixMask hy)
    (Y.conjugated_nuclear sixMask hy) hn hh S hs
  rw [plainModel_mult]
  norm_num at ht
  exact ht

lemma RanksFor.model_rebased (h : RanksFor Q A B)
    (hclose : closePoly Q (teichPoly 1 (sixPoly b Δ)))
    (hseq : sixSeq b Δ = sixSeq b P) :
    ∃ F : Model (sixSeq b P), ∀ S : Finset K, (∀ z ∈ S, z ≠ 0) →
      (∑ z ∈ S, (F.mult z).toNat) ≤ A ∧
      (∑ z ∈ S, (-F.mult z).toNat) ≤ B := by
  rw [← hseq]
  obtain ⟨ρ,⟨⟨Y⟩,hy⟩,_⟩ :=
    scaled_six_split b Δ 1 1 (0 : FF 3 1 1) (by decide) 1 (by simp) 0 (by simp) Q hclose
  exact ⟨plainModel Y hy, h.counts_of_phase Y hy⟩

lemma sixClear_of_phase {J : Type} [Fintype J] {x : J → K}
    {W : J → Index (Fin 6)} {e : Forms.Order (Fin 6)}
    (hP : phaseForm x W = Q) (h : Forms.ClearBelow sixMask ∅ x W e 5) :
    sixClear b P Q e :=
  h.transport ((padTarget_form _ _ _).trans hP.symm)

theorem signed_surface_rebased (h : RanksFor Q A B)
    (hclose : closePoly Q (teichPoly 1 (sixPoly b Δ)))
    (hseq : sixSeq b Δ = sixSeq b P)
    (hclear : ∃ e, sixClear b P (sixPolynomial b P 1) e)
    (hc : ∀ k : ℕ, 1 ≤ k → ∃ (M d : ℕ) (c : FF 3 d 1), 0 < d ∧
      FastChain b P k M c) :
    ∃ s : SurfaceSpectrum b P, s.npos ≤ A ∧ s.nneg ≤ B := by
  obtain ⟨F,hm⟩ := h.model_rebased hclose hseq
  refine spectrum_from_operators b P (Crystalline.emb 3).toRingHom F A B
    (fun _ hj => sixSeq_complex b P hj) (fun S hs => (hm S hs).1)
    (fun S hs => (hm S hs).2) (fun k hk => ?_)
  obtain ⟨M,d,c,hd,hQ⟩ := hc k hk
  obtain ⟨ρ',⟨⟨Y'⟩,hy'⟩,⟨⟨Z⟩,hz⟩⟩ := full_six_split b P k M c hd 1 (by simp)
  obtain ⟨e,he⟩ := hclear
  refine ⟨d,hd,_,sectionModel Z hz,fun z hne => (sectionModel_fast_sign Z hz hQ z hne).1,
    sectionModel_fast_hit Y' hy' Z hz he hQ F,fun n hn => ?_⟩
  exact chainSeq_complex b P k M c hd hn


end
end FullMoment

namespace FullMoment
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment.Germ FullMoment.Forms
open scoped Classical
noncomputable section

lemma enlarge_bound {s r H d e : ℕ} (hs : s ≤ r)
    (he : e ≤ (2*r)^2 * H + 1) (hd : d ≤ e + (2*s)^2 * H) :
    (2*s)*(d+1) ≤ 2*r*(2*(2*r)^2 + 2) * (H+1) := by
  have hsr := Nat.mul_le_mul_left 2 hs
  have hsr' : (2*s)^2 * H ≤ (2*r)^2 * H := by gcongr
  rw [Nat.mul_assoc (2*r)]
  refine Nat.mul_le_mul hsr ?_
  calc
    d+1 ≤ (2*r)^2 * H + 1 + (2*r)^2 * H + 1 := by omega
    _ ≤ (2*(2*r)^2+2) * (H+1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.mul_assoc 2]
      omega

theorem distinct_spectra_of_ranks (r : ℕ)
    (hRank : ∀ (s : ℕ), 1 ≤ s → s ≤ r → ∀ b : Fin (2*s) → Poly, Function.Injective b →
      ∀ D : Polynomial K, Affine.Mono D → (∀ i, Connection.delta (liftUni ∘ b) i ∣ D) →
        RanksFor (sixOver (liftUni ∘ b) D) ((2*s)*(D.natDegree+1)) (2*s))
    (hClear : ∀ (s : ℕ), 1 ≤ s → s ≤ r → ∀ b : Fin (2*s) → Poly, Function.Injective b →
      ∀ P : Poly, P.Monic → Squarefree P → 0 < P.natDegree →
        (∀ i l, i ≠ l → ∃ m : ℕ, b i - b l ∣ P^m) →
        ∃ e, sixClear b P (sixPolynomial b P 1) e)
    (hChain : ∀ (s : ℕ), 1 ≤ s → s ≤ r → ∀ b : Fin (2*s) → Poly, Function.Injective b →
      ∀ P : Poly, P.Monic → Squarefree P → 0 < P.natDegree →
        (∀ i l, i ≠ l → ∃ m : ℕ, b i - b l ∣ P^m) →
        ∀ k : ℕ, 1 ≤ k → ∃ (M d : ℕ) (c : FF 3 d 1), 0 < d ∧
          FastChain b P k M c) :
    HasDistinctSpectra r (2*r*(2*(2*r)^2 + 2)) (2*r) := by
  intro s hs hr H b hb P hp hsquare hpos hdeg hd
  let u := fun i => (b i).val
  have hu : Function.Injective u := Subtype.val_injective.comp hb
  have hU (i) : (u i).natDegree ≤ H := by
    by_cases h : u i = 0
    · simp [h]
    exact ((Polynomial.natDegree_lt_iff_degree_lt h).mpr
      ((vec_mem _ _).mp (b i).property)).le
  obtain ⟨Δ,D,hseq,hD,hsize,hdiv,hclose,_⟩ := lift_enlarge hu hU hp hpos hd
  have hc := hclose 1 (by simp)
  rw [one_smul] at hc
  obtain ⟨p,hp',hn⟩ := signed_surface_rebased (hRank s hs hr u hu D hD hdiv) hc hseq
    (hClear s hs hr u hu P hp hsquare hpos hd) (hChain s hs hr u hu P hp hsquare hpos hd)
  exact ⟨p, hp'.trans (enlarge_bound hr hdeg hsize), hn.trans (Nat.mul_le_mul_left 2 hr)⟩


end
end FullMoment

namespace FullMoment
open Polynomial Finset FullMoment.Germ FullMoment.Forms TgfqtLongProof.EvalSum
open scoped Classical
noncomputable section

theorem base_rank {s : ℕ} (hs : 1 ≤ s) {b : Fin (2*s) → Poly} (hb : Function.Injective b)
    {D : Polynomial K} (hd : Affine.Mono D) (hv : ∀ i, Connection.delta (liftUni ∘ b) i ∣ D) :
    RanksFor (sixOver (liftUni ∘ b) D) ((2*s)*(D.natDegree+1)) (2*s) := by
  obtain ⟨J,j,x,W,hP⟩ := expansion_exists (sixOver (liftUni ∘ b) D)
  have he : 1 < Fintype.card (Fin (2*s)) := by rw [Fintype.card_fin]; omega
  have h := good_for b (by omega) hd
  have hu := liftUni_injective.comp hb
  have hx := good_x hb he hd (Connection.compatible_exact hu h.nonempty hd.norm hv)
  simpa only [Fintype.card_fin] using h.six_rank_exact (Fintype.equivFin _) hP hu hv hx

theorem moment_of_chain (r : ℕ)
    (hChain : ∀ (s : ℕ), 1 ≤ s → s ≤ r → ∀ b : Fin (2*s) → Poly, Function.Injective b →
      ∀ P : Poly, P.Monic → Squarefree P → 0 < P.natDegree →
        (∀ i l, i ≠ l → ∃ m : ℕ, b i - b l ∣ P^m) →
        ∀ k : ℕ, 1 ≤ k → ∃ (M d : ℕ) (c : FF 3 d 1), 0 < d ∧
          FastChain b P k M c)
    (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ (n L H : ℕ) (α : Poly → ℂ),
      (L : ℝ) ≤ C*n → (H : ℝ) ≤ C*n → (∀ b ∈ vec H, ‖α b‖ ≤ 1) →
      mainSum r L H α ≤ M * ((3:ℝ)^((L:ℝ)+ε*n) + (3:ℝ)^(2*(L:ℤ)-(r:ℤ)*H)) := by
  apply moment_of_distinct_spectra r (2*r*(2*(2*r)^2 + 2)) (2*r) _ C ε hC hε
  exact distinct_spectra_of_ranks r (fun _ hs _ _ hb _ hd hv => base_rank hs hb hd hv)
    (fun _ hs _ _ hb _ hp _ ht hd => six_clear_lift hs hb hp ht hd) hChain

end
end FullMoment

theorem Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment : (by
  classical
  exact (
  let poly3 : ∀ (k : ℕ), (Fin k → ZMod 3) → Polynomial (ZMod 3) :=
    fun k c => ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ);
  let monic3 : ∀ (k : ℕ), (Fin k → ZMod 3) → Polynomial (ZMod 3) :=
    fun k c => Polynomial.X ^ k + poly3 k c;
  let monicSet3 : ℕ → Finset (Polynomial (ZMod 3)) := fun d =>
    @Finset.image (Fin d → ZMod 3) (Polynomial (ZMod 3)) (Classical.decEq _) (monic3 d) Finset.univ;
  let vecSet3 : ℕ → Finset (Polynomial (ZMod 3)) := fun d =>
    @Finset.image (Fin d → ZMod 3) (Polynomial (ZMod 3)) (Classical.decEq _) (poly3 d) Finset.univ;
  let primeSet3 : ℕ → Finset (Polynomial (ZMod 3)) := fun d =>
    @Finset.filter (Polynomial (ZMod 3)) (fun P => Irreducible P) (Classical.decPred _) (monicSet3 d);
  let mu3 : Polynomial (ZMod 3) → ℝ := fun F =>
    if ¬F.Monic then 0 else if ¬Squarefree F then 0
    else if (UniqueFactorizationMonoid.normalizedFactors F).card % 2 = 0 then 1 else -1;
  let lam3 : Polynomial (ZMod 3) → ℝ := fun F =>
    if ¬F.Monic then 0 else if (UniqueFactorizationMonoid.normalizedFactors F).card % 2 = 0 then 1 else -1;
  let vonM3 : Polynomial (ZMod 3) → ℝ := fun F =>
    if ¬F.Monic ∨ F.natDegree = 0 then 0 else
      let fac := (UniqueFactorizationMonoid.normalizedFactors F).toFinset;
      if fac.card = 1 then ((∑ p ∈ fac, p.natDegree : ℕ) : ℝ) else 0;
  let chi3 : ZMod 3 → ℤ := fun x => if x = 0 then 0 else if x = 1 then 1 else -1;
  let jacobi3 : Polynomial (ZMod 3) → Polynomial (ZMod 3) → ℤ := fun A B =>
    if B = 0 then 0 else
      let Bm : Polynomial (ZMod 3) := Polynomial.C B.leadingCoeff⁻¹ * B;
      if Bm.natDegree = 0 then 1
      else if ¬IsCoprime A Bm then 0
      else ∏ p ∈ (UniqueFactorizationMonoid.normalizedFactors Bm).toFinset,
        let e := (UniqueFactorizationMonoid.normalizedFactors Bm).count p;
        let s := chi3 (Polynomial.resultant p (A % p));
        s ^ e;
  let rho3 : Polynomial (ZMod 3) → Polynomial (ZMod 3) → ℤ := fun A B =>
    ((-1 : ℤ) ^ (A.natDegree * B.natDegree)) *
      (chi3 A.leadingCoeff ^ B.natDegree) * (chi3 B.leadingCoeff ^ A.natDegree);
  (∀ (r : ℕ) (C ε : ℝ), 1 ≤ r → 0 < C → 0 < ε →
    ∃ (C_M : ℝ) (n₀ : ℕ), 0 < C_M ∧ ∀ (n L H₀ : ℕ) (α : Polynomial (ZMod 3) → ℂ),
      n₀ ≤ n → (L : ℝ) ≤ C * (n : ℝ) → (H₀ : ℝ) ≤ C * (n : ℝ) →
      (∀ b ∈ vecSet3 H₀, ‖α b‖ ≤ 1) →
      (∑ Q ∈ (@Finset.filter (Polynomial (ZMod 3)) (fun Q => Squarefree Q) (Classical.decPred _) (monicSet3 L)),
        ∑ c ∈ vecSet3 L,
          ‖(∑ b ∈ vecSet3 H₀, α b * ((jacobi3 (c + b) Q : ℝ) : ℂ)) / ((3 : ℝ) ^ H₀ : ℂ)‖ ^ (2 * r))
        ≤ C_M * ((3 : ℝ) ^ ((L : ℝ) + ε * (n : ℝ)) + (3 : ℝ) ^ ((2 * (L : ℤ) - (r : ℤ) * (H₀ : ℤ)))))
)) := by
  dsimp only
  intro r C ε _ hC hε
  obtain ⟨M,hM,hm⟩ := FullMoment.moment_of_chain r
    (fun _ hs _ _ hb _ hp hsq hpos hdiv k _ =>
      FullMoment.Forms.Stack.fast_chain hs hb hp hsq hpos hdiv k) C ε hC hε
  exact ⟨M,0,hM,fun n L H α _ hL hH hα => hm n L H α hL hH hα⟩
