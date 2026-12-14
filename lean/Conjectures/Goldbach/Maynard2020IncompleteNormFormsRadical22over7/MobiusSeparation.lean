import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.AdjugateDirections
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.ColumnScales
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.TailKernelAverage
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.LargePrimeSlice
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.KernelSeparation
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.DavenportMoment

/- Adapted for the range 3*k < n from Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.MobiusSeparation (goldbach-proofs, commit 2089407, Apache-2.0). -/

namespace MaynardNonArch

open Finset Filter Module NumberField MaynardReducedKernel MaynardReducedBasis MaynardLattice
open MaynardArchDoubleCount MaynardArchIntersection MaynardMinorIndex MaynardDensityTail
open MaynardBigVec MaynardBilinear MaynardCell MaynardMaximal MaynardIdealLift
open MaynardIntegralCoordinates
open scoped Classical nonZeroDivisors Topology

noncomputable section

variable {n k θ M H : ℕ} {a c A B C T X : ℝ}

def badMass (hkn : k ≤ n) (θ : ℕ) (B T : ℝ) (v : Vec n) : ℝ :=
  (badPairs (tailRows hkn (θ:ℤ) v) hkn θ B T).card

theorem short_tail (hk : 1 ≤ k) (hn : 3*k < n) (hθ : 2 ≤ θ) (ha : 0 < a) :
    ∃ Q : ℝ, 0 < Q ∧ ∀ X B T : ℝ, reductionConstant (n-k) ≤ X →
      0 ≤ B → B ≤ X^2 → 1 ≤ T → T ≤ X^(a/2) → ∀ S : Finset (Vec n),
      let hkn := (by omega : k ≤ n)
      (∑ v ∈ S, if short hkn θ X B a v then badMass hkn θ B T v else 0) ≤
        Q*T^(-delta (2*k))*(B*B)^(n-k) * ∑ v ∈ S, 1/(tailCovolume hkn θ v)^2 := by
  obtain ⟨Q,hQ,h⟩ := kernel_pair_saving hk hn hθ ha (by norm_num : (0:ℝ)<2)
  refine ⟨Q,hQ,?_⟩
  intro X B T hX hB hBX hT hTX S hkn
  rw [mul_sum]
  apply sum_le_sum
  intro v _
  split_ifs with hs
  · obtain ⟨b,hb,hshort⟩ := hs
    rw [← Real.rpow_two] at hBX
    apply (h X hX _ b hb B hB hBX hshort T hT hTX).trans_eq
    rw [kernelCovolume_eq_tail hkn θ v b,div_pow,mul_pow B B]
    ring
  · positivity

theorem tail_sum_split (hk : 1 ≤ k) (hn : 3*k < n) (hθ : 2 ≤ θ) (ha : 0 < a) :
    ∃ Q : ℝ, 0 < Q ∧ ∀ X A B T : ℝ, reductionConstant (n-k) ≤ X →
      0 ≤ B → B ≤ X^2 → 1 ≤ T → T ≤ X^(a/2) → ∀ S : Finset (Vec n), S ⊆ vectors n A →
      let hkn := (by omega : k ≤ n)
      (∑ v ∈ S, badMass hkn θ B T v) ≤
        Q*T^(-delta (2*k))*(B*B)^(n-k) * (∑ v ∈ S, 1/(tailCovolume hkn θ v)^2) +
        ∑ v ∈ vectors n A, if short hkn θ X B a v then (0:ℝ)
          else ((points (tailRows hkn (θ:ℤ) v) B).card:ℝ)^2 := by
  obtain ⟨Q,hQ,h⟩ := short_tail hk hn hθ ha
  refine ⟨Q,hQ,?_⟩
  intro X A B T hX hB hBX hT hTX S hS hkn
  let F := fun v => if short hkn θ X B a v then (0:ℝ)
    else ((points (tailRows hkn (θ:ℤ) v) B).card:ℝ)^2
  have hF (v) : 0 ≤ F v := by unfold F; split_ifs <;> positivity
  apply le_trans _ (add_le_add (h X B T hX hB hBX hT hTX S)
    (sum_le_sum_of_subset_of_nonneg hS fun v _ _ => hF v))
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro v _
  unfold F
  split_ifs
  · exact le_add_of_nonneg_right le_rfl
  rw [zero_add]
  unfold badMass badPairs
  apply (Nat.cast_le.mpr (card_le_card (filter_subset ..))).trans_eq
  rw [card_product,Nat.cast_mul,sq]

variable {K : Type} [Field K] [NumberField K] (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hkn : k ≤ n) (b : Fin (n-k) → Fin M) (I : (Ideal (𝓞 K))⁰)

theorem restricted_intersection (V : Finset (Vec n))
    (hV : ∀ x ∈ outsideBall hn E I A C, ∀ y ∈ insideBall hn E I A C H,
      meets hn E b H I x.val y → coordinates hn E x.val ∈ V)
    (S : Finset (↥I.val × ↥I.val)) (hS : S ⊆ insideBall hn E I A C H ×ˢ insideBall hn E I A C H)
    (hbad : ∀ w ∈ S, minorGcd (jointRows hn E hkn I w.1 w.2) = 0 ∨
      T < (minorGcd (jointRows hn E hkn I w.1 w.2):ℝ)) :
    (∑ w ∈ S, intersectionCount hn E b H I A C w.1 w.2) ≤
      ∑ v ∈ V, badMass hkn θ (columnScale n I C * H / A) T v := by
  let F := fun (w : ↥I.val × ↥I.val) (v : Vec n) =>
    v ∈ (jointRows hn E hkn I w.1 w.2).mulVecLin.ker
  have hrow (w) (hw : w ∈ S) : intersectionCount hn E b H I A C w.1 w.2 ≤
      ∑ v ∈ V, if F w v then (1:ℝ) else 0 := by
    rw [sum_boole,intersectionCount]
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun x : ↥(paired I).val => coordinates hn E x.val)
    · intro x hx
      obtain ⟨hout,hy,hz⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hV x hout w.1 (mem_product.mp (hS hw)).1 hy,
        coordinates_mem_joint hn E hkn b H I w.1 w.2 hy hz⟩
    · intro x _ x' _ he
      exact Subtype.ext (coordinates_injective hn E he)
  apply (sum_le_sum (s:=S) hrow).trans
  rw [sum_comm]
  apply sum_le_sum
  intro v _
  rw [sum_boole,badMass,badPairs]
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (pairCoordinates hn E I) _ (pairCoordinates_injective hn E I).injOn
  intro w hw
  obtain ⟨hw,hker⟩ := mem_filter.mp hw
  obtain ⟨hy,hz⟩ := mem_product.mp (hS hw)
  obtain ⟨hleft,hright⟩ := (MaynardDoubleKernel.mem_iff hkn θ v
    (coordinates hn E w.1.val) (coordinates hn E w.2.val)).mp hker
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_points.mpr ⟨hleft,?_⟩,
    mem_points.mpr ⟨hright,?_⟩⟩,hbad w hw⟩
  · rw [mul_div_assoc]
    exact inside_bound hn E I w.1 hy
  · rw [mul_div_assoc]
    exact inside_bound hn E I w.2 hz

end
end MaynardNonArch

namespace MaynardNonArch

open Finset Filter NumberField MaynardReducedKernel MaynardReducedBasis MaynardLattice
open MaynardArchDoubleCount MaynardArchIntersection MaynardMinorIndex MaynardDensityTail
open MaynardBigVec MaynardBilinear MaynardCell MaynardMaximal MaynardIdealLift
open MaynardIntegralCoordinates MaynardAdjugateDirections
open scoped Classical nonZeroDivisors Topology

noncomputable section

variable {n k θ M H : ℕ} {a c A C ε : ℝ}

private theorem log_bound {L X : ℝ} (hL : 1 ≤ L) (hX : 1 ≤ Real.log X)
    (hA : 1 ≤ A) (hAX : A ≤ X) : (1+Real.log A)^L ≤ 2^L * (Real.log X)^L := by
  rw [←Real.mul_rpow (by norm_num) (zero_le_one.trans hX)]
  exact Real.rpow_le_rpow (by have := Real.log_nonneg hA; positivity)
    (by rw [two_mul]; exact add_le_add hX (Real.log_le_log (zero_lt_one.trans_le hA) hAX))
    (zero_le_one.trans hL)

variable {K : Type} [Field K] [NumberField K] (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hkn : k ≤ n) (b : Fin (n-k) → Fin M) (I : (Ideal (𝓞 K))⁰)

theorem large_gcd_abs_bound (hk : 1 ≤ k) (h4 : 3*k < n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ)
    (ha : 0 < a) (hband : MaynardCell.inBand (n:=n) (k:=k) θ b a c)
    (hC : 1 ≤ C) (hε : 0 < ε) :
    ∃ α δ L Q R : ℝ, 0 < α ∧ 0 < δ ∧ 1 ≤ L ∧ 0 < Q ∧ 0 < R ∧
    ∀ᶠ H : ℕ in atTop, ∀ A U : ℝ, 1 ≤ A → (H:ℝ)^(((k:ℝ)+ε)/n) ≤ H/A →
      1 ≤ U → U ≤ (H:ℝ)^α →
      ∀ S : Finset (↥I.val × ↥I.val), S ⊆ insideBall hn E I A C H ×ˢ insideBall hn E I A C H →
      (∀ w ∈ S, minorGcd (jointRows hn E hkn I w.1 w.2) = 0 ∨
        U < (minorGcd (jointRows hn E hkn I w.1 w.2):ℝ)) →
      4 * (∑ w ∈ S, intersectionCount hn E b H I A C w.1 w.2) ≤
          (Q*U^(-delta (2*k))*(Real.log H)^L + R*(H:ℝ)^(-δ)) * ((H:ℝ)^(2*(n-k))/A^n) := by
  let G := (n:ℝ)*C
  let D := columnScale n I C
  have hG : 1 ≤ G := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn) hC
  have hD : 1 ≤ D := columnScale_ge_one hn I hC
  have hG₀ := zero_lt_one.trans_le hG
  have hD₀ := zero_lt_one.trans_le hD
  have hθ₂ : 2 ≤ θ := by
    obtain ⟨p,hp,hpθ,hp₂⟩ := hθ
    exact hp.two_le.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero (by
      intro h
      exact hp₂ (h.symm ▸ dvd_zero _))) hpθ)
  obtain ⟨d,hd,hlo⟩ := outside_lower hn E ha hband (zero_lt_one.trans_le hC)
  obtain ⟨L,hL,hcov⟩ := tail_covolume_sum hk h4 hθ hd hG₀
  obtain ⟨α,δ,hα,hδ,hbig⟩ := big_vec hk h4 hθ (half_pos hε)
  obtain ⟨W,hW,hsplit⟩ := tail_sum_split hk h4 hθ₂ hα
  let Q := 4*W*L*2^L*D^(2*(n-k))
  let R := 4*G^(n-2*k)*D^(2*(n-k))
  have hQ : 0 < Q := by unfold Q; positivity
  have hR : 0 < R := by unfold R; positivity
  refine ⟨α/2,δ,L,Q,R,half_pos hα,hδ,hL,hQ,hR,?_⟩
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [column_scales hn hkn hG hD hε,ht.eventually hbig,
      ht.eventually_ge_atTop (reductionConstant (n-k)),
      (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 1,eventually_gt_atTop (0:ℕ)]
    with H hscale hbigH hred hlog hH
  intro A U hA hB hU hUX S hS hbad
  let B := D*H/A
  let V := (vectors n (G*A)).filter fun v => d*A^n ≤ |((mulMatrix (θ:ℤ) v).det:ℝ)|
  have hA₀ := zero_lt_one.trans_le hA
  have hV : ∀ x ∈ outsideBall hn E I A C, ∀ y ∈ insideBall hn E I A C H,
      meets hn E b H I x.val y → coordinates hn E x.val ∈ V := by
    intro x hx y hy hmeet
    have hx₀ := (meets_nonzero hn E b H I y ha hband hH hmeet).1
    have hne : coordinates hn E x.val ≠ 0 := fun h =>
      hx₀ (coordinates_injective hn E (h.trans (map_zero _).symm))
    have hcoord := (mem_coordinateBall hn E (paired I) (C*A) x).mp hx
    exact mem_filter.mpr ⟨mem_vectors.mpr ⟨hne,
      (euclidean_le_of_coord hcoord).trans_eq (mul_assoc ..).symm⟩,hlo I hA₀ hH x.val y hy hmeet⟩
  obtain ⟨hGA,hB₁,hB₂,hAB,hAH⟩ := hscale A hA hB
  have hB₀ : 0 ≤ B := zero_le_one.trans hB₁
  have hs := hsplit H (G*A) B U hred hB₀ hB₂ hU hUX V (filter_subset ..)
  have hc := hcov A hA V
    (fun v hv i => (coeff_le v i).trans (mem_vectors.mp (mem_filter.mp hv).1).2)
    (fun _ hv => (mem_filter.mp hv).2)
  have hc' := hc.trans (mul_le_mul_of_nonneg_left (log_bound hL hlog hA hAH) (by positivity))
  have hleft := mul_le_mul_of_nonneg_left hc'
    (by positivity : 0 ≤ W*U^(-delta (2*k))*(B*B)^(n-k))
  have hright := hbigH (G*A) B hGA hB₁ hB₂ hAB
  have hint := restricted_intersection hn E hkn b I V hV S hS hbad
  apply (mul_le_mul_of_nonneg_left ((hint.trans hs).trans (add_le_add hleft hright))
    (by norm_num : (0:ℝ) ≤ 4)).trans_eq
  have h₁ : A^(n-2*k)*(B*B)^(n-k) = D^(2*(n-k))*((H:ℝ)^(2*(n-k))/A^n) := by
    simpa only [one_mul,one_pow] using scale_identity (show 2*k ≤ n by omega) 1 D H A hA₀
  have h₂ : (G*A)^(n-2*k)*(B*B)^(n-k) =
      (G^(n-2*k)*D^(2*(n-k)))*((H:ℝ)^(2*(n-k))/A^n) :=
    scale_identity (by omega) G D H A hA₀
  calc
    _ = (4*W*L*2^L*U^(-delta (2*k))*(Real.log H)^L)*(A^(n-2*k)*(B*B)^(n-k)) +
        (4*(H:ℝ)^(-δ))*((G*A)^(n-2*k)*(B*B)^(n-k)) := by ring
    _ = _ := by rw [h₁,h₂]; unfold Q R; ring

private theorem log_cutoff {δ α L : ℝ} (hδ : 0 < δ) (hα : 0 < α) (hL : 1 ≤ L)
    (Q P : ℝ) : ∃ D : ℝ, 0 < D ∧ ∀ᶠ H : ℕ in atTop,
      1 ≤ (Real.log H)^D ∧ (Real.log H)^D ≤ (H:ℝ)^α ∧
        Q*((Real.log H)^D)^(-δ)*(Real.log H)^L ≤ 1/(Real.log H)^P := by
  let D := (1+L+|P|)/δ
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D,hD,?_⟩
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hl := Real.tendsto_log_atTop.comp ht
  have hpow := (isLittleO_log_rpow_rpow_atTop D hα).bound zero_lt_one
  filter_upwards [ht.eventually hpow,hl.eventually_ge_atTop 1,hl.eventually_ge_atTop Q]
    with H hh hH hHQ
  have hp : 0 < Real.log H := zero_lt_one.trans_le hH
  refine ⟨Real.one_le_rpow hH hD.le,?_,?_⟩
  · change ‖(Real.log H)^D‖ ≤ 1 * ‖(H:ℝ)^α‖ at hh
    rwa [one_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (Real.log H)^D),
      Real.norm_of_nonneg (by positivity : 0 ≤ (H:ℝ)^α)] at hh
  rw [←Real.rpow_mul hp.le,mul_assoc,← Real.rpow_add hp]
  calc
    _ ≤ Real.log H * (Real.log H)^(D*(-δ)+L) :=
      mul_le_mul_of_nonneg_right hHQ (by positivity)
    _ = (Real.log H)^(1+(D*(-δ)+L)) := by rw [Real.rpow_add hp 1,Real.rpow_one]
    _ ≤ (Real.log H)^(-P) := by
      apply Real.rpow_le_rpow_of_exponent_le hH
      unfold D
      rw [mul_neg,div_mul_cancel₀ _ hδ.ne']
      linarith only [le_abs_self P]
    _ = _ := by rw [Real.rpow_neg hp.le,one_div]

theorem large_gcd_abs_log_saving (hk : 1 ≤ k) (h4 : 3*k < n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ)
    (ha : 0 < a) (hband : MaynardCell.inBand (n:=n) (k:=k) θ b a c)
    (hC : 1 ≤ C) (hε : 0 < ε) (P : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ H : ℕ in atTop, ∀ A : ℝ, 1 ≤ A → (H:ℝ)^(((k:ℝ)+ε)/n) ≤ H/A →
      ∀ S : Finset (↥I.val × ↥I.val), S ⊆ insideBall hn E I A C H ×ˢ insideBall hn E I A C H →
      (∀ w ∈ S, minorGcd (jointRows hn E hkn I w.1 w.2) = 0 ∨
        (Real.log H)^D < (minorGcd (jointRows hn E hkn I w.1 w.2):ℝ)) →
      4 * (∑ w ∈ S, intersectionCount hn E b H I A C w.1 w.2) ≤
          (H:ℝ)^(2*(n-k))/A^n/(Real.log H)^P := by
  obtain ⟨α,δ,L,Q,R,hα,hδ,hL,hQ,hR,h⟩ :=
    large_gcd_abs_bound hn E hkn b I hk h4 hθ ha hband hC hε
  have hd : 0 < delta (2*k) := by unfold delta; positivity
  obtain ⟨D,hD,hcut⟩ := log_cutoff hd hα hL (2*Q) P
  refine ⟨D,hD,?_⟩
  filter_upwards [h,hcut,exp_absorb zero_lt_one hδ (2*R) P,eventually_gt_atTop (0:ℕ)]
    with H hH hcutH hpow hH₀
  intro A hA hB S hS hbad
  obtain ⟨hl,hu,hshort⟩ := hcutH
  apply (hH A _ hA hB hl hu S hS hbad).trans
  have he : (H:ℝ)^(-δ) = Real.exp (-δ*(Real.log H)^(1:ℝ)) := by
    rw [Real.rpow_one,Real.rpow_def_of_pos (Nat.cast_pos.mpr hH₀),mul_comm]
  have hcoef : Q*((Real.log H)^D)^(-delta (2*k))*(Real.log H)^L + R*(H:ℝ)^(-δ) ≤
      1/(Real.log H)^P := by
    rw [he]
    linarith only [hshort,hpow]
  exact (mul_le_mul_of_nonneg_right hcoef (by positivity : 0 ≤ (H:ℝ)^(2*(n-k))/A^n)).trans_eq
    (by ring)

theorem large_gcd_bound (hk : 1 ≤ k) (h4 : 3*k < n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ)
    (ha : 0 < a) (hband : MaynardCell.inBand (n:=n) (k:=k) θ b a c)
    (hC : 1 ≤ C) (hε : 0 < ε) :
    ∃ α δ L Q R : ℝ, 0 < α ∧ 0 < δ ∧ 1 ≤ L ∧ 0 < Q ∧ 0 < R ∧
    ∀ᶠ H : ℕ in atTop, ∀ A U : ℝ, 1 ≤ A → (H:ℝ)^(((k:ℝ)+ε)/n) ≤ H/A →
      1 ≤ U → U ≤ (H:ℝ)^α →
      ∀ S : Finset (↥I.val × ↥I.val), S ⊆ insideBall hn E I A C H ×ˢ insideBall hn E I A C H →
      (∀ w ∈ S, minorGcd (jointRows hn E hkn I w.1 w.2) = 0 ∨
        U < (minorGcd (jointRows hn E hkn I w.1 w.2):ℝ)) →
      ∀ (J : Finset ℕ) (T : Finset (Ideal (𝓞 K))) (g : ℕ → Ideal (𝓞 K) → ℝ),
        (∀ y ∈ insideBall hn E I A C H, ∑ j ∈ J, |weight I T (g j) y| ≤ 2) →
        (∑ j ∈ J, |partialSecondMoment hn E b I H A C T (g j) S|) ≤
          (Q*U^(-delta (2*k))*(Real.log H)^L + R*(H:ℝ)^(-δ)) * ((H:ℝ)^(2*(n-k))/A^n) := by
  obtain ⟨α,δ,L,Q,R,hα,hδ,hL,hQ,hR,h⟩ :=
    large_gcd_abs_bound hn E hkn b I hk h4 hθ ha hband hC hε
  refine ⟨α,δ,L,Q,R,hα,hδ,hL,hQ,hR,?_⟩
  filter_upwards [h] with H hH
  intro A U hA hB hU hUX S hS hbad J T g hw
  exact (weighted_abs_le hn E b I J T g S hS hw).trans (hH A U hA hB hU hUX S hS hbad)

theorem large_gcd_log_saving (hk : 1 ≤ k) (h4 : 3*k < n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ)
    (ha : 0 < a) (hband : MaynardCell.inBand (n:=n) (k:=k) θ b a c)
    (hC : 1 ≤ C) (hε : 0 < ε) (P : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ H : ℕ in atTop, ∀ A : ℝ, 1 ≤ A → (H:ℝ)^(((k:ℝ)+ε)/n) ≤ H/A →
      ∀ S : Finset (↥I.val × ↥I.val), S ⊆ insideBall hn E I A C H ×ˢ insideBall hn E I A C H →
      (∀ w ∈ S, minorGcd (jointRows hn E hkn I w.1 w.2) = 0 ∨
        (Real.log H)^D < (minorGcd (jointRows hn E hkn I w.1 w.2):ℝ)) →
      ∀ (J : Finset ℕ) (T : Finset (Ideal (𝓞 K))) (g : ℕ → Ideal (𝓞 K) → ℝ),
        (∀ y ∈ insideBall hn E I A C H, ∑ j ∈ J, |weight I T (g j) y| ≤ 2) →
        (∑ j ∈ J, |partialSecondMoment hn E b I H A C T (g j) S|) ≤
          (H:ℝ)^(2*(n-k))/A^n/(Real.log H)^P := by
  obtain ⟨D,hD,h⟩ := large_gcd_abs_log_saving hn E hkn b I hk h4 hθ ha hband hC hε P
  refine ⟨D,hD,?_⟩
  filter_upwards [h] with H hH
  intro A hA hB S hS hbad J T g hw
  exact (weighted_abs_le hn E b I J T g S hS hw).trans (hH A hA hB S hS hbad)

end
end MaynardNonArch

namespace MaynardMinorMobius

open Finset Filter
open scoped Classical ArithmeticFunction.Moebius

noncomputable section

variable {m n g : ℕ} {F : ℕ → ℝ}

def coefficient (m n : ℕ) (F : ℕ → ℝ) (g : ℕ) : ℝ :=
  ∑ D ∈ Icc 1 m, ∑ d ∈ Icc 1 n with D*d ∣ g, (μ d:ℝ) * F D

private theorem inner_eq {D : ℕ} (F : ℕ → ℝ) (hg : 0 < g) (hn : g ≤ n) :
    (∑ d ∈ Icc 1 n with D*d ∣ g, (μ d:ℝ)*F D) =
      if D = g then F D else 0 := by
  by_cases hD : D ∣ g
  · have hpos := Nat.pos_of_dvd_of_pos hD hg
    have hq := Nat.div_pos (Nat.le_of_dvd hg hD) hpos
    have he : (Icc 1 n).filter (fun d => D*d ∣ g) = (g/D).divisors := by
      ext d
      rw [mem_filter,Nat.mem_divisors,Nat.dvd_div_iff_mul_dvd hD]
      exact ⟨fun h => ⟨h.2,hq.ne'⟩,fun h =>
        ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos ((dvd_mul_left d D).trans h.1) hg,
          (Nat.le_of_dvd hg ((dvd_mul_left d D).trans h.1)).trans hn⟩,h.1⟩⟩
    have heq : g/D = 1 ↔ D = g := by
      refine ⟨fun h => ?_,fun h => by rw [h, Nat.div_self hg]⟩
      simpa only [h,one_mul] using Nat.div_mul_cancel hD
    rw [he,←sum_mul,← Int.cast_sum,←ArithmeticFunction.coe_zeta_mul_apply,
      ArithmeticFunction.coe_zeta_mul_moebius,ArithmeticFunction.one_apply]
    simp only [heq]
    split_ifs <;> simp
  · have hne : D ≠ g := by rintro rfl; exact hD dvd_rfl
    rw [ite_eq_right hne]
    apply sum_eq_zero
    intro d hd
    exact (hD ((dvd_mul_right D d).trans (mem_filter.mp hd).2)).elim

theorem coefficient_eq (m : ℕ) (F : ℕ → ℝ) (hg : 0 < g) (hn : g ≤ n) :
    coefficient m n F g = if g ≤ m then F g else 0 := by
  unfold coefficient
  simp only [inner_eq F hg hn]
  simp only [sum_ite_eq',mem_Icc,and_iff_right (show 1 ≤ g from hg)]

private theorem coefficient_abs_card (m n : ℕ)
    {Z : ℝ} (g : ℕ) (hF : ∀ D, D ∣ g → |F D| ≤ Z) :
    |coefficient m n F g| ≤
      ((((Icc 1 m) ×ˢ (Icc 1 n)).filter (fun t => t.1*t.2 ∣ g)).card:ℝ) * Z := by
  let S := ((Icc 1 m) ×ˢ (Icc 1 n)).filter (fun t => t.1*t.2 ∣ g)
  have he : coefficient m n F g = ∑ t ∈ S, (μ t.2:ℝ)*F t.1 := by
    unfold S coefficient
    rw [sum_filter,sum_product]
    simp only [sum_filter]
  rw [he]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _t ∈ S, Z := by
      apply sum_le_sum
      intro t ht
      have hd : t.1 ∣ g := (dvd_mul_right _ _).trans (mem_filter.mp ht).2
      have hm : |(μ t.2:ℝ)| ≤ 1 := by
        rw [← Int.cast_abs]
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=t.2))
      rw [abs_mul]
      exact (mul_le_mul hm (hF _ hd) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = _ := by rw [sum_const,nsmul_eq_mul]

theorem coefficient_abs_trivial (m n : ℕ) {Z : ℝ} (hZ : 0 ≤ Z) (g : ℕ) (hF : ∀ D, D ∣ g → |F D| ≤ Z) :
    |coefficient m n F g| ≤ (m:ℝ)*n*Z := by
  apply (coefficient_abs_card m n g hF).trans
  apply mul_le_mul_of_nonneg_right _ hZ
  apply (Nat.cast_le.mpr (card_le_card (filter_subset ..))).trans_eq
  simp [card_product,Nat.card_Icc]

theorem coefficient_abs_divisors (m n : ℕ) {Z : ℝ} (hZ : 0 ≤ Z) (hg : 0 < g) (hF : ∀ D, D ∣ g → |F D| ≤ Z) :
    |coefficient m n F g| ≤ (g.divisors.card:ℝ)^2 * Z := by
  apply (coefficient_abs_card m n g hF).trans
  apply mul_le_mul_of_nonneg_right _ hZ
  rw [sq,←Nat.cast_mul,←card_product]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro t ht
  have hd := (mem_filter.mp ht).2
  exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨(dvd_mul_right _ _).trans hd,hg.ne'⟩,
    Nat.mem_divisors.mpr ⟨(dvd_mul_left _ _).trans hd,hg.ne'⟩⟩

theorem divisor_log_bound {R : ℝ} (hR : 0 < R) :
    ∀ᶠ H : ℕ in atTop, ∀ g : ℕ, 0 < g → (g:ℝ) ≤ (Real.log H)^R →
      (g.divisors.card:ℝ)^2 ≤ (Real.log H)^2 := by
  have hε : 0 < 1/(2*R) := by positivity
  obtain ⟨C,hC,hτ⟩ := AnalyticNumberTheory.ExponentialSums.card_divisors_le_rpow hε
  have ht := (tendsto_rpow_atTop (show (0:ℝ)<1/2 by norm_num)).comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  filter_upwards [ht.eventually_ge_atTop C,eventually_gt_atTop (1:ℕ)] with H hHC hH
  have hl := Real.log_pos (show 1 < (H:ℝ) by exact_mod_cast hH)
  intro g hg hgR
  apply pow_le_pow_left₀ (Nat.cast_nonneg _)
  apply (hτ g hg).trans
  calc
    _ ≤ (Real.log H)^((1:ℝ)/2) * ((Real.log H)^R)^(1/(2*R)) :=
      mul_le_mul hHC (Real.rpow_le_rpow (Nat.cast_nonneg _) hgR hε.le) (by positivity)
        (by positivity)
    _ = Real.log H := by
      rw [← Real.rpow_mul hl.le,←Real.rpow_add hl,show (1:ℝ)/2 + R*(1/(2*R)) = 1 by
        field_simp
        ring, Real.rpow_one]

variable {W : Type*}

def transform (m n : ℕ) (F : ℕ → W → ℝ) (G : W → ℕ) (S : Finset W) (f : W → ℝ) : ℝ :=
  ∑ D ∈ Icc 1 m, ∑ d ∈ Icc 1 n, (μ d:ℝ) *
    ∑ w ∈ S with D*d ∣ G w, F D w * f w

theorem transform_eq (m n : ℕ) (F : ℕ → W → ℝ) (G : W → ℕ) (S : Finset W) (f : W → ℝ) :
    transform m n F G S f = ∑ w ∈ S, coefficient m n (fun D => F D w) (G w) * f w := by
  unfold transform coefficient
  simp only [sum_filter,mul_sum,sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro D _
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  apply sum_congr rfl
  intro d _
  split_ifs <;> simp [mul_assoc]

def excess (S : Finset W) (G : W → ℕ) (U : ℝ) : Finset W :=
  S.filter fun w => G w = 0 ∨ U < (G w:ℝ)

private theorem error_coefficient {L M N R : ℝ} (hL : 1 ≤ L) (hM : 0 < M) (hMN : M ≤ N)
    (hτ : ∀ g : ℕ, 0 < g → (g:ℝ) ≤ L^R → (g.divisors.card:ℝ)^2 ≤ L^2)
    (g : ℕ) (hF : ∀ D, D ∣ g → |F D| ≤ L) (hdiag : 0 < g → F g = 1) :
    |1 - coefficient ⌊L^M⌋₊ ⌊L^N⌋₊ F g| ≤
      (if g = 0 ∨ L^M < (g:ℝ) then 2*(L^2*L) else 0) +
      (if g = 0 ∨ L^R < (g:ℝ) then 2*(L^(M+N)*L) else 0) := by
  have hL₀ := zero_lt_one.trans_le hL
  have hN := hM.trans_le hMN
  by_cases hb : g = 0 ∨ L^R < (g:ℝ)
  · rw [ite_eq_left hb]
    apply le_add_of_nonneg_of_le (by split_ifs <;> positivity)
    apply (abs_sub ..).trans
    rw [abs_one,two_mul]
    apply add_le_add (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hL (by positivity)) hL)
    apply (coefficient_abs_trivial _ _ hL₀.le g hF).trans
    apply mul_le_mul_of_nonneg_right _ hL₀.le
    rw [Real.rpow_add hL₀]
    exact mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
      (Nat.cast_nonneg _) (by positivity)
  rw [ite_eq_right hb,add_zero]
  push Not at hb
  have hg := Nat.pos_of_ne_zero hb.1
  by_cases h : L^M < (g:ℝ)
  · rw [ite_eq_left (Or.inr h)]
    apply (abs_sub ..).trans
    rw [abs_one,two_mul]
    exact add_le_add (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL) hL)
      ((coefficient_abs_divisors _ _ hL₀.le hg hF).trans
        (mul_le_mul_of_nonneg_right (hτ g hg hb.2) hL₀.le))
  · have hmg := Nat.le_floor (le_of_not_gt h)
    have hng := Nat.le_floor ((le_of_not_gt h).trans (Real.rpow_le_rpow_of_exponent_le hL hMN))
    rw [coefficient_eq _ F hg hng,ite_eq_left hmg,hdiag hg,sub_self,abs_zero]
    split_ifs <;> positivity

private theorem error_size {L M N P X : ℝ} (hL : 4 ≤ L) (hX : 0 ≤ X) :
    2*(L^2*L) * (X/L^(P+4)) + 2*(L^(M+N)*L) * (X/L^(P+(M+N)+2)) ≤ X/L^P := by
  have hp : 0 < L := by linarith
  rw [Real.rpow_add hp P,Real.rpow_add hp (P+(M+N)), Real.rpow_add hp P,Real.rpow_two,
    show L^(4:ℝ) = L^4 by norm_cast]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hL hX]

theorem sum_error {L M N R P X : ℝ} {F : ℕ → W → ℝ} (hL : 4 ≤ L) (hM : 0 < M) (hMN : M ≤ N) (hX : 0 ≤ X)
    (hτ : ∀ g : ℕ, 0 < g → (g:ℝ) ≤ L^R → (g.divisors.card:ℝ)^2 ≤ L^2)
    (J : Finset ℕ) (S : Finset W) (G : W → ℕ) (f : ℕ → W → ℝ) (u : W → ℝ)
    (hF : ∀ w ∈ S, ∀ D, D ∣ G w → |F D w| ≤ L) (hdiag : ∀ w ∈ S, 0 < G w → F (G w) w = 1)
    (hu : ∀ w ∈ S, ∑ j ∈ J, |f j w| ≤ u w)
    (h₁ : (∑ w ∈ excess S G (L^M), u w) ≤ X/L^(P+4))
    (h₂ : (∑ w ∈ excess S G (L^R), u w) ≤ X/L^(P+(M+N)+2)) :
    (∑ j ∈ J, |(∑ w ∈ S, f j w) - transform ⌊L^M⌋₊ ⌊L^N⌋₊ F G S (f j)|) ≤ X/L^P := by
  have hL₁ : 1 ≤ L := by linarith
  let c := fun w => coefficient ⌊L^M⌋₊ ⌊L^N⌋₊ (fun D => F D w) (G w)
  calc
    _ ≤ ∑ j ∈ J, ∑ w ∈ S, |1 - c w| * |f j w| := by
      apply sum_le_sum
      intro j _
      rw [transform_eq,←sum_sub_distrib]
      apply (abs_sum_le_sum_abs ..).trans_eq
      apply sum_congr rfl
      intro w _
      rw [←abs_mul,sub_mul,one_mul]
    _ = ∑ w ∈ S, |1-c w| * ∑ j ∈ J, |f j w| := by rw [sum_comm]; simp only [mul_sum]
    _ ≤ 2*(L^2*L) * (∑ w ∈ excess S G (L^M), u w) +
        2*(L^(M+N)*L) * (∑ w ∈ excess S G (L^R), u w) := by
      unfold excess
      rw [sum_filter,sum_filter,mul_sum,mul_sum,←sum_add_distrib]
      apply sum_le_sum
      intro w hw
      apply (mul_le_mul (error_coefficient (F:=fun D => F D w) hL₁ hM hMN hτ (G w) (hF w hw) (hdiag w hw))
        (hu w hw) (sum_nonneg (fun _ _ => abs_nonneg _))
        ((abs_nonneg _).trans (error_coefficient (F:=fun D => F D w) hL₁ hM hMN hτ (G w) (hF w hw) (hdiag w hw)))).trans_eq
      rw [add_mul]
      simp only [ite_mul,mul_ite,mul_zero,zero_mul]
    _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity))
      (mul_le_mul_of_nonneg_left h₂ (by positivity))).trans (error_size hL hX)

end
end MaynardMinorMobius

namespace MaynardMinorMobius

open Finset Filter NumberField MaynardMinorIndex MaynardArchIntersection MaynardNonArch
open MaynardBilinear MaynardMaximal MaynardIntegralCoordinates MaynardKernelReduction
open scoped Classical nonZeroDivisors ArithmeticFunction.Moebius

noncomputable section

variable {n k θ m : ℕ} {a c C ε : ℝ}
variable {K : Type} [Field K] [NumberField K] (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hkn : k ≤ n) (b : Fin (n-k) → Fin m) (I : (Ideal (𝓞 K))⁰)

def pairGcd (w : ↥I.val × ↥I.val) : ℕ :=
  minorGcd (jointRows hn E hkn I w.1 w.2)

def mobiusMoment (H : ℕ) (A C : ℝ) (T : Finset (Ideal (𝓞 K))) (g : Ideal (𝓞 K) → ℝ)
    (S : Finset (↥I.val × ↥I.val)) (M N : ℝ) (F : ℕ → (↥I.val × ↥I.val) → ℝ) : ℝ :=
  transform ⌊(Real.log H)^M⌋₊ ⌊(Real.log H)^N⌋₊ F (pairGcd hn E hkn I) S fun w =>
    weight I T g w.1 * weight I T g w.2 * intersectionCount hn E b H I A C w.1 w.2

theorem mobiusMoment_one (H : ℕ) (A C : ℝ) (T : Finset (Ideal (𝓞 K))) (g : Ideal (𝓞 K) → ℝ)
    (S : Finset (↥I.val × ↥I.val)) (M N : ℝ) :
    mobiusMoment hn E hkn b I H A C T g S M N (fun _ _ => 1) =
      ∑ D ∈ Icc 1 ⌊(Real.log H)^M⌋₊, ∑ d ∈ Icc 1 ⌊(Real.log H)^N⌋₊, (μ d:ℝ) *
        partialSecondMoment hn E b I H A C T g (S.filter fun w => D*d ∣ pairGcd hn E hkn I w) := by
  simp only [mobiusMoment,transform,partialSecondMoment,one_mul]

theorem mobius_truncation (hk : 1 ≤ k) (h4 : 3*k < n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ)
    (ha : 0 < a) (hband : MaynardCell.inBand (n:=n) (k:=k) θ b a c)
    (hC : 1 ≤ C) (hε : 0 < ε) (P : ℝ) :
    ∃ M N : ℝ, 0 < M ∧ M ≤ N ∧ ∀ᶠ H : ℕ in atTop, ∀ A : ℝ, 1 ≤ A →
      (H:ℝ)^(((k:ℝ)+ε)/n) ≤ H/A →
      ∀ S : Finset (↥I.val × ↥I.val), S ⊆ insideBall hn E I A C H ×ˢ insideBall hn E I A C H →
      ∀ (J : Finset ℕ) (T : Finset (Ideal (𝓞 K))) (g : ℕ → Ideal (𝓞 K) → ℝ),
      (∀ y ∈ insideBall hn E I A C H, ∑ j ∈ J, |weight I T (g j) y| ≤ 2) →
      ∀ F : ℕ → (↥I.val × ↥I.val) → ℝ,
      (∀ w ∈ S, ∀ D, D ∣ pairGcd hn E hkn I w → |F D w| ≤ Real.log H) →
      (∀ w ∈ S, 0 < pairGcd hn E hkn I w → F (pairGcd hn E hkn I w) w = 1) →
        (∑ j ∈ J, |partialSecondMoment hn E b I H A C T (g j) S -
          mobiusMoment hn E hkn b I H A C T (g j) S M N F|) ≤
          (H:ℝ)^(2*(n-k))/A^n/(Real.log H)^P := by
  have htail := large_gcd_abs_log_saving hn E hkn b I hk h4 hθ ha hband hC hε
  obtain ⟨M,hM,h₁⟩ := htail (P+4)
  let N := M+1
  obtain ⟨R,hR,h₂⟩ := htail (P+(M+N)+2)
  have hMN : M ≤ N := le_add_of_nonneg_right zero_le_one
  refine ⟨M,N,hM,hMN,?_⟩
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h₁,h₂,divisor_log_bound hR,hl.eventually_ge_atTop 4] with H h₁H h₂H hτ hL
  intro A hA hB S hS J T g hw F hF hdiag
  let f := fun (j : ℕ) (w : ↥I.val × ↥I.val) =>
    weight I T (g j) w.1 * weight I T (g j) w.2 * intersectionCount hn E b H I A C w.1 w.2
  let u := fun w : ↥I.val × ↥I.val => 4*intersectionCount hn E b H I A C w.1 w.2
  have hu (w) (h : w ∈ S) : (∑ j ∈ J, |f j w|) ≤ u w := by
    simpa only [partialSecondMoment,sum_singleton] using weighted_abs_le hn E b I J T g {w}
      (singleton_subset_iff.mpr (hS h)) hw
  apply sum_error hL hM hMN (by positivity : 0 ≤ (H:ℝ)^(2*(n-k))/A^n)
    hτ J S _ f u hF hdiag hu
  · unfold u
    rw [←mul_sum]
    exact h₁H A hA hB _ ((filter_subset ..).trans hS) (fun _ h => (mem_filter.mp h).2)
  · unfold u
    rw [←mul_sum]
    exact h₂H A hA hB _ ((filter_subset ..).trans hS) (fun _ h => (mem_filter.mp h).2)

def arithmeticAt (D : ℕ) (w : ↥I.val × ↥I.val) : ℝ :=
  let Q := kernelModulus hn E I
  arithmeticFactor hn E hkn I D (castVector (Q*D) (coordinates hn E w.1.val))
    (castVector (Q*D) (coordinates hn E w.2.val))

def arithmeticRatio (D : ℕ) (w : ↥I.val × ↥I.val) : ℝ :=
  arithmeticAt hn E hkn I D w / arithmeticAt hn E hkn I (pairGcd hn E hkn I w) w

theorem arithmeticRatio_mul (D : ℕ) (w : ↥I.val × ↥I.val) (hg : 0 < pairGcd hn E hkn I w) :
    arithmeticRatio hn E hkn I D w * arithmeticAt hn E hkn I (pairGcd hn E hkn I w) w =
      arithmeticAt hn E hkn I D w := by
  unfold arithmeticRatio
  exact div_mul_cancel₀ _ (arithmeticFactor_bound hn E hkn I w.1 w.2 hg dvd_rfl).1.ne'

theorem arithmeticRatio_self (w : ↥I.val × ↥I.val) (hg : 0 < pairGcd hn E hkn I w) :
    arithmeticRatio hn E hkn I (pairGcd hn E hkn I w) w = 1 :=
  div_self (arithmeticFactor_bound hn E hkn I w.1 w.2 hg dvd_rfl).1.ne'

theorem arithmeticRatio_le (D : ℕ) (w : ↥I.val × ↥I.val) (hd : D ∣ pairGcd hn E hkn I w) :
    |arithmeticRatio hn E hkn I D w| ≤ (kernelModulus hn E I:ℝ)^n := by
  let q := kernelModulus hn E I
  let g := pairGcd hn E hkn I w
  have hq : 0 < q := kernelModulus_pos hn E I
  let : NeZero q := ⟨hq.ne'⟩
  let L := fun t => residueLabels hn E hkn I t (castVector (q*t) (coordinates hn E w.1.val))
    (castVector (q*t) (coordinates hn E w.2.val))
  have hld : (L D).card ≤ q^n := by
    apply (card_le_univ _).trans_eq
    rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
  change |((D:ℝ)*(L D).card/q^(n-2*k))/((g:ℝ)*(L g).card/q^(n-2*k))| ≤ (q:ℝ)^n
  by_cases hg : g = 0
  · rw [hg,Nat.cast_zero,zero_mul,zero_div,div_zero,abs_zero]
    positivity
  have hg₀ := Nat.pos_of_ne_zero hg
  have hlg : 1 ≤ (L g).card := by
    apply card_pos.mpr
    exact ⟨_,(jointLabels_eq_residueLabels hn E hkn I w.1 w.2 hg₀ dvd_rfl) ▸
      zero_mem_jointLabels hn E hkn I w.1 w.2⟩
  rw [abs_of_nonneg (by positivity)]
  apply (div_le_iff₀ (by positivity)).mpr
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ (g:ℝ)*q^n := mul_le_mul (Nat.cast_le.mpr (Nat.le_of_dvd hg₀ hd))
      (by exact_mod_cast hld) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [mul_comm (g:ℝ),← mul_assoc]
      exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hlg)

theorem mobius_truncation_one (hk : 1 ≤ k) (h4 : 3*k < n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ)
    (ha : 0 < a) (hband : MaynardCell.inBand (n:=n) (k:=k) θ b a c)
    (hC : 1 ≤ C) (hε : 0 < ε) (P : ℝ) :
    ∃ M N : ℝ, 0 < M ∧ M ≤ N ∧ ∀ᶠ H : ℕ in atTop, ∀ A : ℝ, 1 ≤ A →
      (H:ℝ)^(((k:ℝ)+ε)/n) ≤ H/A →
      ∀ S : Finset (↥I.val × ↥I.val), S ⊆ insideBall hn E I A C H ×ˢ insideBall hn E I A C H →
      ∀ (J : Finset ℕ) (T : Finset (Ideal (𝓞 K))) (g : ℕ → Ideal (𝓞 K) → ℝ),
      (∀ y ∈ insideBall hn E I A C H, ∑ j ∈ J, |weight I T (g j) y| ≤ 2) →
        (∑ j ∈ J, |partialSecondMoment hn E b I H A C T (g j) S -
          (∑ D ∈ Icc 1 ⌊(Real.log H)^M⌋₊, ∑ d ∈ Icc 1 ⌊(Real.log H)^N⌋₊, (μ d:ℝ) *
            partialSecondMoment hn E b I H A C T (g j)
              (S.filter fun w => D*d ∣ pairGcd hn E hkn I w))|) ≤
          (H:ℝ)^(2*(n-k))/A^n/(Real.log H)^P := by
  obtain ⟨M,N,hM,hMN,h⟩ := mobius_truncation hn E hkn b I hk h4 hθ ha hband hC hε P
  refine ⟨M,N,hM,hMN,?_⟩
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h,hl.eventually_ge_atTop 1] with H hH hL
  intro A hA hB S hS J T g hw
  simpa only [mobiusMoment_one] using hH A hA hB S hS J T g hw (fun _ _ => 1)
    (fun _ _ _ _ => (abs_one.trans_le hL)) (fun _ _ _ => rfl)

theorem mobius_truncation_arithmetic (hk : 1 ≤ k) (h4 : 3*k < n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ)
    (ha : 0 < a) (hband : MaynardCell.inBand (n:=n) (k:=k) θ b a c)
    (hC : 1 ≤ C) (hε : 0 < ε) (P : ℝ) :
    ∃ M N : ℝ, 0 < M ∧ M ≤ N ∧ ∀ᶠ H : ℕ in atTop, ∀ A : ℝ, 1 ≤ A →
      (H:ℝ)^(((k:ℝ)+ε)/n) ≤ H/A →
      ∀ S : Finset (↥I.val × ↥I.val), S ⊆ insideBall hn E I A C H ×ˢ insideBall hn E I A C H →
      ∀ (J : Finset ℕ) (T : Finset (Ideal (𝓞 K))) (g : ℕ → Ideal (𝓞 K) → ℝ),
      (∀ y ∈ insideBall hn E I A C H, ∑ j ∈ J, |weight I T (g j) y| ≤ 2) →
        (∑ j ∈ J, |partialSecondMoment hn E b I H A C T (g j) S -
          mobiusMoment hn E hkn b I H A C T (g j) S M N (arithmeticRatio hn E hkn I)|) ≤
          (H:ℝ)^(2*(n-k))/A^n/(Real.log H)^P := by
  obtain ⟨M,N,hM,hMN,h⟩ := mobius_truncation hn E hkn b I hk h4 hθ ha hband hC hε P
  refine ⟨M,N,hM,hMN,?_⟩
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h,hl.eventually_ge_atTop ((kernelModulus hn E I:ℝ)^n)] with H hH hL
  intro A hA hB S hS J T g hw
  exact hH A hA hB S hS J T g hw _ (fun w _ D hd =>
    (arithmeticRatio_le hn E hkn I D w hd).trans hL)
    (fun w _ => arithmeticRatio_self hn E hkn I w)

end
end MaynardMinorMobius

namespace MaynardMinorMobius

open Finset Filter NumberField MaynardMinorIndex MaynardArchIntersection MaynardBilinear
open MaynardMaximal MaynardIntegralCoordinates MaynardKernelReduction MaynardLattice MaynardSplitRows
open scoped Classical nonZeroDivisors ArithmeticFunction.Moebius

noncomputable section

variable {n k θ m : ℕ} {a c ε : ℝ}
variable {K : Type} [Field K] [NumberField K] (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hkn : k ≤ n) (b : Fin (n-k) → Fin m) (I : (Ideal (𝓞 K))⁰)

def archAt (H : ℕ) (A C : ℝ) (w : ↥I.val × ↥I.val) : ℝ :=
  archFactor hkn θ b H (kernelModulus hn E I) A C (fun i => (coordinates hn E w.1.val i:ℝ))
    (fun i => (coordinates hn E w.2.val i:ℝ))

def separatedMoment (H : ℕ) (A C : ℝ) (T : Finset (Ideal (𝓞 K))) (g : Ideal (𝓞 K) → ℝ)
    (S : Finset (↥I.val × ↥I.val)) (M N : ℝ) : ℝ :=
  ∑ D ∈ Icc 1 ⌊(Real.log H)^M⌋₊, ∑ d ∈ Icc 1 ⌊(Real.log H)^N⌋₊, (μ d:ℝ) *
    ∑ w ∈ S with D*d ∣ pairGcd hn E hkn I w,
      weight I T g w.1 * weight I T g w.2 * arithmeticAt hn E hkn I D w * archAt hn E hkn b I H A C w

theorem separatedMoment_eq_transform (H : ℕ) (A C : ℝ) (T : Finset (Ideal (𝓞 K)))
    (g : Ideal (𝓞 K) → ℝ) (S : Finset (↥I.val × ↥I.val)) (M N : ℝ)
    (hne : ∀ w ∈ S, pairGcd hn E hkn I w ≠ 0) :
    separatedMoment hn E hkn b I H A C T g S M N =
      transform ⌊(Real.log H)^M⌋₊ ⌊(Real.log H)^N⌋₊ (arithmeticRatio hn E hkn I)
        (pairGcd hn E hkn I) S (fun w => weight I T g w.1 * weight I T g w.2 *
          separatedMain hn E hkn b H I A C w.1 w.2) := by
  unfold separatedMoment transform
  apply sum_congr rfl
  intro D _
  apply sum_congr rfl
  intro d _
  congr 1
  apply sum_congr rfl
  intro w hw
  have h := Nat.pos_of_ne_zero (hne w (mem_filter.mp hw).1)
  change _ = _ * (_ * (arithmeticAt hn E hkn I (pairGcd hn E hkn I w) w * archAt hn E hkn b I H A C w))
  rw [← arithmeticRatio_mul hn E hkn I D w h]
  ring

private theorem weight_product (H : ℕ) (A C : ℝ) (J : Finset ℕ)
    (T : Finset (Ideal (𝓞 K))) (g : ℕ → Ideal (𝓞 K) → ℝ)
    (hw : ∀ y ∈ insideBall hn E I A C H, ∑ j ∈ J, |weight I T (g j) y| ≤ 2)
    (w : ↥I.val × ↥I.val) (h : w ∈ insideBall hn E I A C H ×ˢ insideBall hn E I A C H) :
    (∑ j ∈ J, |weight I T (g j) w.1 * weight I T (g j) w.2|) ≤ 4 := by
  obtain ⟨hy,hz⟩ := mem_product.mp h
  have hsingle (j) (hj : j ∈ J) : |weight I T (g j) w.2| ≤ 2 :=
    (single_le_sum (f:=fun j => |weight I T (g j) w.2|) (fun _ _ => abs_nonneg _) hj).trans
      (hw _ hz)
  simp only [abs_mul]
  calc
    _ ≤ ∑ j ∈ J, |weight I T (g j) w.1| * 2 :=
      sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hsingle j hj) (abs_nonneg _)
    _ = (∑ j ∈ J, |weight I T (g j) w.1|) * 2 := (sum_mul ..).symm
    _ ≤ 2*2 := mul_le_mul_of_nonneg_right (hw _ hy) (by norm_num)
    _ = 4 := by norm_num

theorem mobius_separation {H : ℕ} (hH : 1 < H) (A C : ℝ) (J : Finset ℕ)
    (T : Finset (Ideal (𝓞 K))) (g : ℕ → Ideal (𝓞 K) → ℝ)
    (S : Finset (↥I.val × ↥I.val)) (M N : ℝ)
    (hS : S ⊆ insideBall hn E I A C H ×ˢ insideBall hn E I A C H)
    (hne : ∀ w ∈ S, pairGcd hn E hkn I w ≠ 0)
    (hw : ∀ y ∈ insideBall hn E I A C H, ∑ j ∈ J, |weight I T (g j) y| ≤ 2) :
    (∑ j ∈ J, |mobiusMoment hn E hkn b I H A C T (g j) S M N (arithmeticRatio hn E hkn I) -
      separatedMoment hn E hkn b I H A C T (g j) S M N|) ≤
      4 * (kernelModulus hn E I:ℝ)^n * (Real.log H)^(M+N) *
      ∑ w ∈ S, |intersectionCount hn E b H I A C w.1 w.2 -
        separatedMain hn E hkn b H I A C w.1 w.2| := by
  let Q := (kernelModulus hn E I:ℝ)^n
  let L := Real.log H
  have hL : 0 < L := Real.log_pos (by exact_mod_cast hH)
  have hQ : 0 ≤ Q := by unfold Q; positivity
  let c := fun w => coefficient ⌊L^M⌋₊ ⌊L^N⌋₊ (fun D => arithmeticRatio hn E hkn I D w)
    (pairGcd hn E hkn I w)
  let e := fun w : ↥I.val × ↥I.val =>
    intersectionCount hn E b H I A C w.1 w.2 - separatedMain hn E hkn b H I A C w.1 w.2
  let u := fun (j : ℕ) (w : ↥I.val × ↥I.val) => weight I T (g j) w.1 * weight I T (g j) w.2
  have hc (w) : |c w| ≤ L^(M+N)*Q := by
    apply (coefficient_abs_trivial _ _ hQ _ (fun D => arithmeticRatio_le hn E hkn I D w)).trans
    rw [Real.rpow_add hL]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity)) (by positivity)
        (by positivity)) hQ
  calc
    _ ≤ ∑ j ∈ J, ∑ w ∈ S, |c w| * |u j w| * |e w| := by
      apply sum_le_sum
      intro j _
      rw [separatedMoment_eq_transform hn E hkn b I H A C T (g j) S M N hne,mobiusMoment,
        transform_eq,transform_eq,←sum_sub_distrib]
      apply (abs_sum_le_sum_abs ..).trans_eq
      apply sum_congr rfl
      intro w _
      rw [←mul_sub,←mul_sub,abs_mul,abs_mul,←mul_assoc]
    _ = ∑ w ∈ S, |c w| * (∑ j ∈ J, |u j w|) * |e w| := by
      rw [sum_comm]
      simp only [sum_mul,mul_sum]
    _ ≤ ∑ w ∈ S, 4 * Q * L^(M+N) * |e w| := by
      apply sum_le_sum
      intro w h
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      apply (mul_le_mul (hc w) (weight_product hn E I H A C J T g hw w (hS h))
        (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)).trans_eq
      ring
    _ = _ := (mul_sum ..).symm

abbrev PairLabel (n q : ℕ) := (Fin n → ZMod q) × (Fin n → ZMod q)

def pairLabel (q : ℕ) (w : ↥I.val × ↥I.val) : PairLabel n q :=
  (castVector q (coordinates hn E w.1.val),castVector q (coordinates hn E w.2.val))

def labelClass (S : Finset (↥I.val × ↥I.val)) (q : ℕ) (t : PairLabel n q) :
    Finset (↥I.val × ↥I.val) :=
  S.filter fun w => pairLabel hn E I q w = t

private def restrictLabel {r q : ℕ} (h : r ∣ q) (v : Fin n → ZMod q) : Fin n → ZMod r :=
  fun i => ZMod.castHom h (ZMod r) (v i)

private theorem restrict_cast {r q : ℕ} (h : r ∣ q) (v : Fin n → ℤ) :
    restrictLabel h (castVector q v) = castVector r v := by
  funext i
  simp only [restrictLabel,castVector,map_intCast]

def localFactor (D d : ℕ) (t : PairLabel n (kernelModulus hn E I * (D*d))) : ℝ :=
  let Q := kernelModulus hn E I
  let h₁ := dvd_mul_left (D*d) Q
  let h₂ := Nat.mul_dvd_mul_left Q (dvd_mul_right D d)
  let U := rawTail hkn (θ:ZMod (D*d))
    (coefficients (restrictLabel h₁ t.1)) (coefficients (restrictLabel h₁ t.2))
  if ∀ j : (Fin k ⊕ Fin k) ↪ Fin n, (U.submatrix id j).det = 0 then
    arithmeticFactor hn E hkn I D (restrictLabel h₂ t.1) (restrictLabel h₂ t.2)
  else 0

theorem localFactor_eval (D d : ℕ) (w : ↥I.val × ↥I.val) :
    localFactor hn E hkn I D d (pairLabel hn E I (kernelModulus hn E I * (D*d)) w) =
      if D*d ∣ pairGcd hn E hkn I w then arithmeticAt hn E hkn I D w else 0 := by
  simp only [localFactor,pairLabel,restrict_cast,arithmeticAt,pairGcd,
    dvd_minorGcd_iff_mod,map_jointRows]

theorem localFactor_bound (D d : ℕ) (t : PairLabel n (kernelModulus hn E I * (D*d))) :
    |localFactor hn E hkn I D d t| ≤ (D:ℝ)*(kernelModulus hn E I:ℝ)^n := by
  let Q := kernelModulus hn E I
  have hQ : 1 ≤ Q := kernelModulus_pos hn E I
  let : NeZero Q := ⟨Nat.ne_of_gt hQ⟩
  have hcard (S : Finset (Fin n → ZMod Q)) : (S.card:ℝ) ≤ (Q:ℝ)^n := by
    have h : S.card ≤ Q^n := (card_le_univ _).trans_eq (by
      rw [Fintype.card_fun,Fintype.card_fin,ZMod.card])
    exact_mod_cast h
  unfold localFactor
  dsimp only
  split_ifs
  · unfold arithmeticFactor
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_self (by positivity) (one_le_pow₀
      (by exact_mod_cast hQ : 1 ≤ (Q:ℝ)))).trans
      (mul_le_mul_of_nonneg_left (hcard _) (Nat.cast_nonneg _))
  · rw [abs_zero]
    positivity

theorem localFactor_sum (D d : ℕ) (S : Finset (↥I.val × ↥I.val))
    (f : (↥I.val × ↥I.val) → ℝ) :
    (∑ w ∈ S with D*d ∣ pairGcd hn E hkn I w, arithmeticAt hn E hkn I D w * f w) =
      let q := kernelModulus hn E I * (D*d)
      ∑ t ∈ S.image (pairLabel hn E I q), localFactor hn E hkn I D d t *
        ∑ w ∈ labelClass hn E I S q t, f w := by
  let q := kernelModulus hn E I * (D*d)
  dsimp only
  rw [sum_filter,←sum_fiberwise_of_maps_to (s:=S) (t:=S.image (pairLabel hn E I q))
    (g:=pairLabel hn E I q) (fun _ h => mem_image_of_mem _ h)]
  apply sum_congr rfl
  intro t _
  rw [mul_sum]
  apply sum_congr rfl
  intro w hw
  rw [←(mem_filter.mp hw).2,localFactor_eval,ite_mul,zero_mul]

def archMoment (H : ℕ) (A C : ℝ) (T : Finset (Ideal (𝓞 K))) (g : Ideal (𝓞 K) → ℝ)
    (S : Finset (↥I.val × ↥I.val)) : ℝ :=
  ∑ w ∈ S, weight I T g w.1 * weight I T g w.2 * archAt hn E hkn b I H A C w

theorem separatedMoment_labels (H : ℕ) (A C : ℝ) (T : Finset (Ideal (𝓞 K))) (g : Ideal (𝓞 K) → ℝ)
    (S : Finset (↥I.val × ↥I.val)) (M N : ℝ) :
    separatedMoment hn E hkn b I H A C T g S M N =
      ∑ D ∈ Icc 1 ⌊(Real.log H)^M⌋₊, ∑ d ∈ Icc 1 ⌊(Real.log H)^N⌋₊, (μ d:ℝ) *
        let q := kernelModulus hn E I * (D*d)
        ∑ t ∈ S.image (pairLabel hn E I q), localFactor hn E hkn I D d t *
          archMoment hn E hkn b I H A C T g (labelClass hn E I S q t) := by
  unfold separatedMoment archMoment
  apply sum_congr rfl
  intro D _
  apply sum_congr rfl
  intro d _
  congr 1
  apply Eq.trans _ (localFactor_sum hn E hkn I D d S (fun w =>
    weight I T g w.1 * weight I T g w.2 * archAt hn E hkn b I H A C w))
  apply sum_congr rfl
  intro w _
  ring

end
end MaynardMinorMobius
