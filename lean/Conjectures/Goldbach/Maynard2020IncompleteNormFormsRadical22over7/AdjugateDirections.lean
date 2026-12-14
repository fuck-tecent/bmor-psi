import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.ArchStep
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.OrderedDispersion
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.GramStability

/- Adapted for the range 3*k < n from Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.AdjugateDirections (goldbach-proofs, commit 2089407, Apache-2.0). -/

namespace MaynardArchIntersection

open Finset Filter NumberField MaynardMaximal MaynardBilinear MaynardCell MaynardIntegralCoordinates
open MaynardReducedKernel MaynardArchDoubleCount MaynardArchDirection MaynardArchScales
open MaynardMinorIndex MaynardArchStep
open scoped Classical nonZeroDivisors Topology

noncomputable section

variable {K : Type} [Field K] [NumberField K] {n k θ M H : ℕ} {a c A C R : ℝ}

def columnScale (n : ℕ) (I : (Ideal (𝓞 K))⁰) (C : ℝ) : ℝ :=
  (n:ℝ)*C*(I.val.absNorm:ℝ)

theorem columnScale_ge_one (hn : 0 < n) (I : (Ideal (𝓞 K))⁰) (hC : 1 ≤ C) :
    1 ≤ columnScale n I C := by
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ n from hn)) hC)
    (by exact_mod_cast (show 1 ≤ I.val.absNorm from Ideal.absNorm_pos_of_nonZeroDivisors I))

variable (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (hkn : k ≤ n)
    (b : Fin (n-k) → Fin M) (I : (Ideal (𝓞 K))⁰)

def pairCoordinates (w : ↥I.val × ↥I.val) : Vec n × Vec n :=
  (coordinates hn E w.1.val, coordinates hn E w.2.val)

theorem pairCoordinates_injective : Function.Injective (pairCoordinates hn E I) := by
  intro x y he
  exact Prod.ext (Subtype.ext (coordinates_injective hn E (congrArg Prod.fst he)))
    (Subtype.ext (coordinates_injective hn E (congrArg Prod.snd he)))

theorem inside_bound (y : ↥I.val) (hy : y ∈ insideBall hn E I A C H) :
    ‖euclidean (coordinates hn E y.val)‖ ≤ columnScale n I C * (H/A) := by
  apply (euclidean_le_of_coord ((mem_coordinateBall hn E I _ y).mp hy)).trans_eq
  unfold columnScale
  ring

def weakPairs (H : ℕ) (A C R : ℝ) : Finset (↥I.val × ↥I.val) :=
  let Y := insideBall hn E I A C H
  (Y ×ˢ Y).filter fun w => minorGcd (jointRows hn E hkn I w.1 w.2) ≠ 0 ∧
    (maxMinor hkn θ (coordinates hn E w.1.val) (coordinates hn E w.2.val):ℝ) ≤ R

theorem weakPairs_subset (H : ℕ) (A C R : ℝ) :
    weakPairs hn E hkn I H A C R ⊆ insideBall hn E I A C H ×ˢ insideBall hn E I A C H :=
  filter_subset ..

def partialSecondMoment (H : ℕ) (A C : ℝ) (T : Finset (Ideal (𝓞 K)))
    (g : Ideal (𝓞 K) → ℝ) (S : Finset (↥I.val × ↥I.val)) : ℝ :=
  ∑ w ∈ S, weight I T g w.1 * weight I T g w.2 * intersectionCount hn E b H I A C w.1 w.2

theorem secondMoment_remove (H : ℕ) (A C : ℝ) (T : Finset (Ideal (𝓞 K)))
    (g : Ideal (𝓞 K) → ℝ) (S : Finset (↥I.val × ↥I.val))
    (hS : S ⊆ insideBall hn E I A C H ×ˢ insideBall hn E I A C H) :
    secondMoment hn E b H I A C T g -
      partialSecondMoment hn E b I H A C T g ((insideBall hn E I A C H ×ˢ insideBall hn E I A C H) \ S) =
    partialSecondMoment hn E b I H A C T g S := by
  rw [secondMoment, partialSecondMoment, sum_sdiff_eq_sub hS, sum_product]
  exact sub_sub_cancel ..

theorem weighted_abs_le (J : Finset ℕ) (T : Finset (Ideal (𝓞 K))) (g : ℕ → Ideal (𝓞 K) → ℝ)
    (S : Finset (↥I.val × ↥I.val)) (hS : S ⊆ insideBall hn E I A C H ×ˢ insideBall hn E I A C H)
    (hw : ∀ y ∈ insideBall hn E I A C H, ∑ j ∈ J, |weight I T (g j) y| ≤ 2) :
    (∑ j ∈ J, |partialSecondMoment hn E b I H A C T (g j) S|) ≤
      4 * ∑ w ∈ S, intersectionCount hn E b H I A C w.1 w.2 := by
  let u := fun j => weight I T (g j)
  let F := fun w : ↥I.val × ↥I.val => intersectionCount hn E b H I A C w.1 w.2
  have hF (w) : 0 ≤ F w := Nat.cast_nonneg _
  have hu (w : ↥I.val × ↥I.val) (h : w ∈ S) : ∑ j ∈ J, |u j w.1| * |u j w.2| ≤ 4 := by
    obtain ⟨hy,hz⟩ := mem_product.mp (hS h)
    have hsingle (j : ℕ) (hj : j ∈ J) : |u j w.2| ≤ 2 :=
      (single_le_sum (f:=fun j => |u j w.2|) (fun _ _ => abs_nonneg _) hj).trans (hw _ hz)
    calc
      _ ≤ ∑ j ∈ J, |u j w.1| * 2 := sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_left (hsingle j hj) (abs_nonneg _)
      _ = (∑ j ∈ J, |u j w.1|)*2 := (sum_mul ..).symm
      _ ≤ 2*2 := mul_le_mul_of_nonneg_right (hw _ hy) (by norm_num)
      _ = 4 := by norm_num
  calc
    _ ≤ ∑ j ∈ J, ∑ w ∈ S, |u j w.1 * u j w.2 * F w| :=
      sum_le_sum fun j _ => abs_sum_le_sum_abs ..
    _ = ∑ w ∈ S, (∑ j ∈ J, |u j w.1| * |u j w.2|)*F w := by
      rw [sum_comm]
      simp only [abs_mul,abs_of_nonneg (hF _),sum_mul]
    _ ≤ ∑ w ∈ S, 4*F w := sum_le_sum fun w h => mul_le_mul_of_nonneg_right (hu w h) (hF w)
    _ = _ := (mul_sum ..).symm

variable (ha : 0 < a) (hband : MaynardCell.inBand (n:=n) (k:=k) θ b a c) (hH : 0 < H)

include ha hband hH

private theorem nonzero_of_intersection {y z : ↥I.val}
    (h : intersectionCount hn E b H I A C y z ≠ 0) :
    coordinates hn E y.val ≠ 0 ∧ coordinates hn E z.val ≠ 0 := by
  let S := (outsideBall hn E I A C).filter fun x =>
    meets hn E b H I x.val y ∧ meets hn E b H I x.val z
  have hcard : S.card ≠ 0 := by
    change (S.card:ℝ) ≠ 0 at h
    exact_mod_cast h
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero hcard)
  obtain ⟨hy,hz⟩ := (mem_filter.mp hx).2
  have hp := (meets_nonzero hn E b H I y ha hband hH hy).2
  have hq := (meets_nonzero hn E b H I z ha hband hH hz).2
  exact ⟨fun he => hp (coordinates_injective hn E (he.trans (map_zero _).symm)),
    fun he => hq (coordinates_injective hn E (he.trans (map_zero _).symm))⟩

theorem intersection_sum_le_triples (S : Finset (↥I.val × ↥I.val))
    (hS : S ⊆ weakPairs hn E hkn I H A C R) :
    (∑ w ∈ S, intersectionCount hn E b H I A C w.1 w.2) ≤
      let V := columnScale n I C * (H/A)
      ((triples hkn θ ((n:ℝ)*C*A) V V (smallMinor hkn θ R)).card:ℝ) := by
  let V := columnScale n I C * (H/A)
  let F := fun w : ↥I.val × ↥I.val => intersectionCount hn E b H I A C w.1 w.2
  let G := fun t : Vec n × Vec n =>
    (((points (pairRows hkn θ t) ((n:ℝ)*C*A)).erase 0).card:ℝ)
  let S' := S.filter (fun w => F w ≠ 0)
  have hs : ∑ w ∈ S, F w = ∑ w ∈ S', F w := by
    symm
    apply sum_subset (filter_subset ..)
    intro w hw h
    exact not_ne_iff.mp (fun hnz => h (mem_filter.mpr ⟨hw,hnz⟩))
  have hsub : S'.image (pairCoordinates hn E I) ⊆ eligiblePairs hkn θ V V (smallMinor hkn θ R) := by
    intro t ht
    obtain ⟨w,hw,rfl⟩ := mem_image.mp ht
    obtain ⟨hw,hnz⟩ := mem_filter.mp hw
    obtain ⟨hm,hg,hr⟩ := mem_filter.mp (hS hw)
    obtain ⟨hy,hz⟩ := mem_product.mp hm
    obtain ⟨h₁,h₂⟩ := nonzero_of_intersection hn E b I ha hband hH hnz
    apply (mem_eligiblePairs hkn θ _ _ _).mpr
    exact ⟨h₁,inside_bound hn E I w.1 hy,h₂,inside_bound hn E I w.2 hz,hg,
      fun j => (minor_le_max hkn θ _ _ j).trans hr⟩
  change (∑ w ∈ S, F w) ≤ ((triples hkn θ ((n:ℝ)*C*A) V V (smallMinor hkn θ R)).card:ℝ)
  rw [hs,card_by_pair]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ => Nat.cast_nonneg _))
  change _ ≤ ∑ t ∈ S'.image (pairCoordinates hn E I), G t
  rw [sum_image (pairCoordinates_injective hn E I).injOn]
  exact sum_le_sum fun w _ => intersectionCount_le_kernel hn E hkn b H I A C w.1 w.2 ha hband hH

open MaynardLattice MaynardKernelArch MaynardDoubleKernel

theorem intersection_sum_le_fibers (S : Finset (↥I.val × ↥I.val))
    (hS : S ⊆ insideBall hn E I A C H ×ˢ insideBall hn E I A C H)
    (P : Vec n × Vec n → Prop) [DecidablePred P] (hP : ∀ w ∈ S, P (pairCoordinates hn E I w)) :
    (∑ w ∈ S, intersectionCount hn E b H I A C w.1 w.2) ≤
      ∑ v ∈ vectors n ((n:ℝ)*C*A),
        (((points (tailRows hkn (θ:ℤ) v) (columnScale n I C * H / A) ×ˢ
          points (tailRows hkn (θ:ℤ) v) (columnScale n I C * H / A)).filter P).card:ℝ) := by
  let V := vectors n ((n:ℝ)*C*A)
  let F := fun (w : ↥I.val × ↥I.val) (v : Vec n) =>
    v ∈ (jointRows hn E hkn I w.1 w.2).mulVecLin.ker
  have hs (w : ↥I.val × ↥I.val) :
      ((points (jointRows hn E hkn I w.1 w.2) ((n:ℝ)*C*A)).erase 0) = V.filter (F w) := by
    ext v
    simp only [V,F,mem_erase,mem_points,mem_filter,mem_vectors]
    tauto
  have hrow (w : ↥I.val × ↥I.val) : intersectionCount hn E b H I A C w.1 w.2 ≤
      ∑ v ∈ V, if F w v then (1:ℝ) else 0 := by
    rw [sum_boole,← hs]
    exact intersectionCount_le_kernel hn E hkn b H I A C w.1 w.2 ha hband hH
  apply (sum_le_sum (s:=S) fun w _ => hrow w).trans
  rw [sum_comm]
  apply sum_le_sum
  intro v _
  rw [sum_boole]
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (pairCoordinates hn E I) _ (pairCoordinates_injective hn E I).injOn
  intro w hw
  obtain ⟨hw,hker⟩ := mem_filter.mp hw
  obtain ⟨hy,hz⟩ := mem_product.mp (hS hw)
  obtain ⟨hleft,hright⟩ := (MaynardDoubleKernel.mem_iff hkn θ v
    (coordinates hn E w.1.val) (coordinates hn E w.2.val)).mp hker
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_points.mpr ⟨hleft,?_⟩,
    mem_points.mpr ⟨hright,?_⟩⟩,hP w hw⟩
  · rw [mul_div_assoc]
    exact inside_bound hn E I w.1 hy
  · rw [mul_div_assoc]
    exact inside_bound hn E I w.2 hz

theorem degenerate_sum_le (S : Finset (↥I.val × ↥I.val))
    (hS : S ⊆ insideBall hn E I A C H ×ˢ insideBall hn E I A C H)
    (hdeg : ∀ w ∈ S, minorGcd (jointRows hn E hkn I w.1 w.2) = 0) :
    (∑ w ∈ S, intersectionCount hn E b H I A C w.1 w.2) ≤
      ∑ v ∈ vectors n ((n:ℝ)*C*A),
        ((smallPairs (tailRows hkn (θ:ℤ) v) hkn θ
          (columnScale n I C * H / A) (columnScale n I C * H / A) 0).card:ℝ) := by
  have hz (w) (hw : w ∈ S) : smallMinor hkn θ 0 (pairCoordinates hn E I w) := by
    intro j
    have he : ((pairRows hkn θ (pairCoordinates hn E I w)).submatrix id j).det = 0 := by
      by_contra h
      exact ((minor_ne_zero_iff hkn θ (coordinates hn E w.1.val)
        (coordinates hn E w.2.val)).mpr ⟨j,h⟩) (hdeg w hw)
    rw [he,Int.cast_zero,abs_zero]
  exact intersection_sum_le_fibers hn E hkn b I ha hband hH S hS
    (fun w => ∀ j : MaynardMinorModel.Cols k n,
      |(((pairRows hkn θ w).submatrix id j).det:ℝ)| ≤ 0) hz

omit ha hband hH

theorem scale_identity (hkn : 2*k ≤ n) (L D X A : ℝ) (hA : 0 < A) :
    (L*A)^(n-2*k) * ((D*X/A)*(D*X/A))^(n-k) =
      (L^(n-2*k)*D^(2*(n-k))) * (X^(2*(n-k))/A^n) := by
  have hpow : A^(2*(n-k)) = A^(n-2*k) * A^n := by
    rw [←pow_add]
    congr 1
    omega
  rw [←sq, ←pow_mul, div_pow, mul_pow, mul_pow, hpow]
  field_simp

theorem exp_absorb {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (Q L : ℝ) :
    ∀ᶠ H : ℕ in atTop, Q * Real.exp (-t*(Real.log H)^r) ≤ 1/(Real.log H)^L := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (L/r) t ht).comp
    ((tendsto_rpow_atTop hr).comp hlog)).const_mul Q
  rw [mul_zero] at h
  filter_upwards [h.eventually_lt_const zero_lt_one,eventually_gt_atTop (1:ℕ)] with H hH hH1
  have hL := Real.log_pos (show 1 < (H:ℝ) by exact_mod_cast hH1)
  change Q * (((Real.log H)^r)^(L/r) * Real.exp (-t*(Real.log H)^r)) < 1 at hH
  rw [←Real.rpow_mul hL.le,mul_div_cancel₀ L hr.ne'] at hH
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hL L),mul_assoc,mul_comm (Real.exp _)]
  exact hH.le

def weakThreshold (n k : ℕ) (X A ε : ℝ) : ℝ :=
  ε^(8*(k:ℝ)/scaleDelta n k) * ((X/A)*(X/A))^k

theorem weakPairs_mono {R R' : ℝ} (hRR' : R ≤ R') :
    weakPairs hn E hkn I H A C R ⊆ weakPairs hn E hkn I H A C R' := by
  intro w hw
  obtain ⟨hx,hg,hm⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨hx,hg,hm.trans hRR'⟩

private theorem row_sizes (a G X A : ℝ) (hG : 1 ≤ G) (hGX : G ≤ X) (hA : 1 ≤ A)
    (hB : X^a ≤ X/A) : X^a ≤ G*(X/A) ∧ G*(X/A) ≤ X^(2:ℝ) := by
  have hx := zero_le_one.trans (hG.trans hGX)
  have hg := zero_le_one.trans hG
  refine ⟨hB.trans (le_mul_of_one_le_left (div_nonneg hx (zero_le_one.trans hA)) hG),?_⟩
  rw [Real.rpow_two,sq]
  exact mul_le_mul hGX (div_le_self hx hA) (div_nonneg hx (zero_le_one.trans hA)) hx

theorem weak_minor_epsilon (hk : 1 ≤ k) (h4 : 3*k < n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ)
    (ha : 0 < a) (hband : MaynardCell.inBand (n:=n) (k:=k) θ b a c)
    (hC : 1 ≤ C) {α r s : ℝ} (hα : 0 < α) (hr : 0 < r) (hs : s < 1) :
    ∃ Q : ℝ, 0 < Q ∧ ∀ᶠ H : ℕ in atTop, ∀ A ε : ℝ, 1 ≤ A → (H:ℝ)^α ≤ H/A →
      Real.exp (-(Real.log H)^s) ≤ ε → ε ≤ Real.exp (-(Real.log H)^r) →
      ∀ S : Finset (↥I.val × ↥I.val), S ⊆ weakPairs hn E hkn I H A C (weakThreshold n k H A ε) →
      ∀ (J : Finset ℕ) (T : Finset (Ideal (𝓞 K))) (g : ℕ → Ideal (𝓞 K) → ℝ),
        (∀ y ∈ insideBall hn E I A C H, ∑ j ∈ J, |weight I T (g j) y| ≤ 2) →
        (∑ j ∈ J, |partialSecondMoment hn E b I H A C T (g j) S|) ≤
          Q*ε^7 * ((H:ℝ)^(2*(n-k))/A^n) := by
  let G := columnScale n I C
  let L := (n:ℝ)*C
  have hG : 1 ≤ G := columnScale_ge_one hn I hC
  have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn) hC
  have hg := zero_lt_one.trans_le hG
  have hl := zero_lt_one.trans_le hL
  obtain ⟨C₀,hC₀,hcount⟩ := main_sum_epsilon (b:=2) hk h4 hθ hα hr hs
  let Q := 4*C₀ * (L^(n-2*k) * G^(2*(n-k)))
  have hQ : 0 < Q := by unfold Q; positivity
  refine ⟨Q,hQ,?_⟩
  have htop := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [htop.eventually hcount,htop.eventually_ge_atTop G,eventually_gt_atTop (0:ℕ)]
    with H hcnt hHG hH
  intro A ε hA hB he he' S hS J T g hw
  have ha0 := zero_lt_one.trans_le hA
  let V := G*((H:ℝ)/A)
  let κ := ε^(8*(k:ℝ)/scaleDelta n k)
  have he0 := (Real.exp_pos _).trans_le he
  have hκ : 0 ≤ κ := by unfold κ; positivity
  have hB0 : 0 ≤ (H:ℝ)/A := by positivity
  have hv : (H:ℝ)/A ≤ V := le_mul_of_one_le_left hB0 hG
  have hR : weakThreshold n k H A ε ≤ κ*(V*V)^k :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hB0 hB0)
      (mul_le_mul hv hv hB0 (hB0.trans hv)) _) hκ
  have hS' := hS.trans (weakPairs_mono hn E hkn I hR)
  have hint := intersection_sum_le_triples hn E hkn b I ha hband hH S hS'
  have hsum := weighted_abs_le hn E b I J T g S (hS.trans (weakPairs_subset ..)) hw
  obtain ⟨hlo,hhi⟩ := row_sizes α G H A hG hHG hA hB
  have hc := hcnt (L*A) V ε κ (one_le_mul_of_one_le_of_one_le hL hA) hlo hhi he he' hκ le_rfl
  apply hsum.trans
  apply (mul_le_mul_of_nonneg_left (hint.trans hc) (by norm_num : (0:ℝ) ≤ 4)).trans_eq
  have hscale : (L*A)^(n-2*k)*(V*V)^(n-k) =
      (L^(n-2*k) * G^(2*(n-k))) * ((H:ℝ)^(2*(n-k))/A^n) := by
    unfold V
    rw [←mul_div_assoc]
    exact scale_identity (by omega) L G H A ha0
  rw [hscale]
  unfold Q
  ring

theorem weak_minor_log_saving (hk : 1 ≤ k) (h4 : 3*k < n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ)
    (ha : 0 < a) (hband : MaynardCell.inBand (n:=n) (k:=k) θ b a c)
    (hC : 1 ≤ C) (L : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ A ε : ℝ, 1 ≤ A → (H:ℝ)^((k:ℝ)/n) ≤ H/A →
      Real.exp (-(Real.log H)^((1:ℝ)/3)) ≤ ε → ε ≤ Real.exp (-(Real.log H)^((1:ℝ)/7)) →
      ∀ S : Finset (↥I.val × ↥I.val), S ⊆ weakPairs hn E hkn I H A C (weakThreshold n k H A ε) →
      ∀ (J : Finset ℕ) (T : Finset (Ideal (𝓞 K))) (g : ℕ → Ideal (𝓞 K) → ℝ),
        (∀ y ∈ insideBall hn E I A C H, ∑ j ∈ J, |weight I T (g j) y| ≤ 2) →
        (∑ j ∈ J, |partialSecondMoment hn E b I H A C T (g j) S|) ≤
          (H:ℝ)^(2*(n-k))/A^n/(Real.log H)^L := by
  have hα : 0 < (k:ℝ)/n := by positivity
  have hr : (0:ℝ) < 1/7 := by norm_num
  obtain ⟨Q,hQ,h⟩ := weak_minor_epsilon hn E hkn b I hk h4 hθ ha hband hC hα hr
    (by norm_num : (1:ℝ)/3 < 1)
  filter_upwards [h,exp_absorb hr (by norm_num : (0:ℝ)<7) Q L] with H hb hd
  intro A ε hA hB he he' S hS J T g hw
  have he0 := (Real.exp_pos _).trans_le he
  have hpow : ε^7 ≤ Real.exp (-7*(Real.log H)^((1:ℝ)/7)) := by
    apply (pow_le_pow_left₀ he0.le he' 7).trans_eq
    rw [←Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hcoef := (mul_le_mul_of_nonneg_left hpow hQ.le).trans hd
  apply (hb A ε hA hB he he' S hS J T g hw).trans
  exact (mul_le_mul_of_nonneg_right hcoef (by positivity : 0 ≤ (H:ℝ)^(2*(n-k))/A^n)).trans_eq (by ring)

end
end MaynardArchIntersection

namespace MaynardAdjugateDirections

open NumberField Finset MaynardBilinear MaynardIntegralCoordinates MaynardMaximal
open MaynardLattice MaynardPureNorm MaynardReducedKernel MaynardDoubleKernel
open MaynardCoefficientMinima MaynardArchDirection MaynardMinorRight
open scoped Classical nonZeroDivisors

noncomputable section

variable {n k θ M : ℕ}

section Outer

open CMGold MaynardCell MaynardEdgeDivisibility MaynardIdealTypeI

variable {K : Type} [Field K] [NumberField K]

theorem coordinate_determinant (hn : 0<n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (x : 𝓞 K) :
    |((mulMatrix (θ:ℤ) (coordinates hn E x)).det:ℝ)| =
      (denominator hn E:ℝ)^n * (nrm x:ℝ) := by
  have hdeg : deg K = n := (deg_eq K).trans (E.toLinearEquiv.finrank_eq.symm.trans (radical_finrank hn θ))
  have he := norm_evalCoeffs_eq_form hn (le_refl n) E (coordinates hn E x)
  rw [←coeffMap_eq_evalCoeffs hn le_rfl E, coeffMap_coordinates, nsmul_eq_mul] at he
  change |((MaynardFrozenLocal.form n (θ:ℤ) (coordinates hn E x):ℤ):ℝ)| = _
  rw [←he,←Int.cast_abs,←Nat.cast_natAbs]
  change ((nrm ((denominator hn E:𝓞 K)*x)):ℝ) = _
  rw [nrm_mul,nrm_natCast,hdeg,Nat.cast_mul,Nat.cast_pow]

theorem coordinate_norm_upper (hn : 0<n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (x : 𝓞 K)
    {B : ℝ} (hB : 0 ≤ B) (hx : ∀ i, |(coordinates hn E x i:ℝ)| ≤ B) :
    (nrm x:ℝ) ≤ ((n.factorial:ℝ)*(max 1 (θ:ℝ))^n)*B^n := by
  have h := coeffMap_norm_bound hn (le_refl n) E _ hB hx
  rw [coeffMap_coordinates,nsmul_eq_mul,Ideal.absNorm_span_singleton] at h
  change (nrm ((denominator hn E:𝓞 K)*x):ℝ) ≤ _ at h
  rw [nrm_mul,nrm_natCast,Nat.cast_mul,Nat.cast_pow] at h
  exact (le_mul_of_one_le_left (Nat.cast_nonneg _)
    (one_le_pow₀ (by exact_mod_cast (show 1 ≤ denominator hn E from denominator_pos hn E)))).trans h

theorem outside_lower (hn : 0<n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    {b : Fin (n-k) → Fin M} {a c C : ℝ} (ha : 0<a)
    (hband : MaynardCell.inBand (n:=n) (k:=k) θ b a c) (hC : 0<C) :
    ∃ d : ℝ, 0<d ∧ ∀ (I : (Ideal (𝓞 K))⁰) {A : ℝ}, 0<A → ∀ {H : ℕ}, 0<H →
      ∀ (x : 𝓞 K) (y : ↥I.val), y ∈ insideBall hn E I A C H → meets hn E b H I x y →
        d*A^n ≤ |((mulMatrix (θ:ℤ) (coordinates hn E x)).det:ℝ)| := by
  let D := ((n.factorial:ℝ)*(max 1 (θ:ℝ))^n)*C^n
  have hD : 0 < D := by unfold D; positivity
  have hdeg : deg K = n := (deg_eq K).trans (E.toLinearEquiv.finrank_eq.symm.trans (radical_finrank hn θ))
  refine ⟨a/D,by positivity,?_⟩
  intro I A hA H hH x y hy hmeet
  let r := (I.val.absNorm:ℝ)
  have hr : 0 < r := Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors I)
  have hH' : 0 < (H:ℝ) := Nat.cast_pos.mpr hH
  have hN : (nrm y.val:ℝ) ≤ D*((r*H)/A)^n := by
    have hh := coordinate_norm_upper hn E y.val (by positivity : 0≤C*r*H/A)
      ((mem_coordinateBall hn E I _ _).mp hy)
    exact hh.trans_eq (by unfold D; rw [mul_assoc _ (C^n),←mul_pow]; ring)
  obtain ⟨u,hu⟩ := hmeet
  have he : (nrm x:ℝ) * (nrm y.val:ℝ) = r^n * (nrm (MaynardBilinear.element hn E b u):ℝ) := by
    rw [←Nat.cast_mul, ←nrm_mul, hu, nrm_mul,nrm_natCast,hdeg,Nat.cast_mul,Nat.cast_pow]
  have hlo : a*(H:ℝ)^n ≤ (nrm (MaynardBilinear.element hn E b u):ℝ) := by
    rw [MaynardBilinear.element,nrm,cell_generator_norm,Nat.cast_natAbs,Int.cast_abs]
    exact (hband H hH u).1.le.trans (le_abs_self _)
  rw [coordinate_determinant]
  apply le_trans _ (le_mul_of_one_le_left (Nat.cast_nonneg _)
    (one_le_pow₀ (by exact_mod_cast (show 1 ≤ denominator hn E from denominator_pos hn E))))
  apply le_of_mul_le_mul_right _ (by positivity : 0 < D*((r*H)/A)^n)
  calc
    _ = r^n * (a*(H:ℝ)^n) := by rw [div_pow, mul_pow r]; field_simp
    _ ≤ r^n * (nrm (MaynardBilinear.element hn E b u):ℝ) := mul_le_mul_of_nonneg_left hlo (pow_nonneg hr.le _)
    _ = _ := he.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg _)

theorem outside_upper (hn : 0<n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (I : (Ideal (𝓞 K))⁰) {A C : ℝ} (hAC : 0 ≤ C*A)
    (x : ↥(MaynardIdealLift.paired I).val) (hx : x ∈ outsideBall hn E I A C) :
    |((mulMatrix (θ:ℤ) (coordinates hn E x.val)).det:ℝ)| ≤
      ((n.factorial:ℝ)*(max 1 (θ:ℝ))^n*C^n)*A^n := by
  have h := coeffMap_norm_bound hn (le_refl n) E _ hAC ((mem_coordinateBall hn E _ _ x).mp hx)
  rw [Ideal.absNorm_span_singleton,coeffMap_eq_evalCoeffs,norm_evalCoeffs_eq_form hn le_rfl E,
    Nat.cast_natAbs,Int.cast_abs,mul_pow C,←mul_assoc] at h
  exact h

end Outer

private theorem matrix_eq (hn : 0<n) (θ : ℕ) (a : Fin n → ℤ) :
    mulMatrix (θ:ℤ) a = Algebra.leftMulMatrix (basis hn (θ:ℤ))
      ((basis hn (θ:ℤ)).equivFun.symm a) := by
  have he : (basis hn (θ:ℤ)).equivFun.symm a = MaynardPureNorm.element n (θ:ℤ) (coefficients a) := by
    rw [Module.Basis.equivFun_symm_apply]
    simp only [MaynardPureNorm.element,basis_apply,coefficients,Fin.is_lt,↓reduceDIte]
  rw [he,leftMulMatrix_eq]
  rfl

theorem matrix_product (hn : 0<n) (θ : ℕ) (a b : Fin n → ℤ) :
    mulMatrix (θ:ℤ) a * mulMatrix (θ:ℤ) b =
      mulMatrix (θ:ℤ) ((mulMatrix (θ:ℤ) b).mulVec a) := by
  let B := basis hn (θ:ℤ)
  let A := B.equivFun.symm a
  let D := B.equivFun.symm b
  have ha : (B.repr A : Fin n → ℤ) = a := B.equivFun.apply_symm_apply a
  have h := Algebra.leftMulMatrix_mulVec_repr B D A
  rw [ha] at h
  have hh : B.equivFun.symm ((mulMatrix (θ:ℤ) b).mulVec a) = D*A := by
    apply B.equivFun.injective
    rw [B.equivFun.apply_symm_apply,matrix_eq hn θ b]
    exact h
  rw [matrix_eq hn θ ((mulMatrix (θ:ℤ) b).mulVec a),hh,matrix_eq hn θ a,matrix_eq hn θ b]
  change Algebra.leftMulMatrix B A * Algebra.leftMulMatrix B D = Algebra.leftMulMatrix B (D*A)
  rw [←map_mul,mul_comm A D]

def direction (θ : ℕ) (x : Fin n → ℤ) (j : Fin n) : Fin n → ℤ :=
  (mulMatrix (θ:ℤ) x).adjugate.col j

theorem matrix_direction (θ : ℕ) (x : Fin n → ℤ) (j : Fin n) :
    (mulMatrix (θ:ℤ) x).mulVec (direction θ x j) =
      (mulMatrix (θ:ℤ) x).det • Pi.single j 1 := by
  rw [direction,←Matrix.mulVec_single_one,Matrix.mulVec_mulVec,Matrix.mul_adjugate,
    Matrix.smul_mulVec,Matrix.one_mulVec]

theorem direction_matrix_product (hn : 0<n) (θ : ℕ) (x : Fin n → ℤ) (j : Fin n) :
    mulMatrix (θ:ℤ) (direction θ x j) * mulMatrix (θ:ℤ) x =
      (mulMatrix (θ:ℤ) x).det • mulMatrix (θ:ℤ) (Pi.single j 1) := by
  rw [matrix_product hn θ,matrix_direction,matrix_eq hn θ,matrix_eq hn θ (Pi.single j 1),
    map_smul,map_smul]

theorem direction_mem (hkn : k ≤ n) (θ : ℕ) (x : Fin n → ℤ) (j : Fin n)
    (hj : j.val < n-k) :
    direction θ x j ∈ (tailRows hkn (θ:ℤ) x).mulVecLin.ker := by
  rw [tailRows_linear,mem_kernel_iff,matrix_direction]
  intro i
  have he : tailIndex hkn i ≠ j := by
    intro h
    have h' := congrArg Fin.val h
    simp only [tailIndex] at h'
    omega
  rw [Pi.smul_apply,Pi.single_eq_of_ne he,smul_zero]

theorem direction_length (hn : 0<n) (θ : ℕ) (x : Fin n → ℤ) (j : Fin n)
    {D : ℝ} (hx : ‖euclidean x‖ ≤ D) :
    ‖euclidean (direction θ x j)‖ ≤ (n:ℝ) * (((n-1).factorial:ℝ)*(max 1 (θ:ℝ)*D)^(n-1)) := by
  let φ := Int.castRingHom ℝ
  let M := mulMatrix (θ:ℤ) x
  have hentry (i j : Fin n) : |φ.mapMatrix M i j| ≤ max 1 (θ:ℝ)*D := raw_entry θ x hx i j
  apply euclidean_le_of_coord
  intro i
  change |φ.mapMatrix M.adjugate i j| ≤ _
  rw [φ.map_adjugate]
  simpa only [Fintype.card_fin] using adjugate_entry _ (by rw [Fintype.card_fin]; exact hn) hentry i j

private theorem shifted_entry (θ : ℕ) (j r s : Fin n) (h : j.val ≤ r.val) :
    mulMatrix (θ:ℤ) (Pi.single j 1) r s = if r.val = s.val+j.val then 1 else 0 := by
  rw [mulMatrix,Matrix.of_apply]
  split_ifs with hs he
  · have hlt : r.val-s.val < n := by omega
    have hidx : (⟨r.val-s.val,hlt⟩:Fin n) = j := Fin.ext (by dsimp; omega)
    rw [coefficients,dite_eq_left hlt,hidx,Pi.single_eq_same]
  · have hlt : r.val-s.val < n := by omega
    rw [coefficients,dite_eq_left hlt,Pi.single_eq_of_ne]
    exact fun e => he (by have := congrArg Fin.val e; dsimp at this; omega)
  · omega
  · have hlt : n+r.val-s.val < n := by omega
    rw [coefficients,dite_eq_left hlt,Pi.single_eq_of_ne,mul_zero]
    intro e
    have := congrArg Fin.val e
    dsimp at this
    omega

private def slot (h2 : 2*k ≤ n) : Fin k ⊕ Fin k → Fin n
  | .inl i => ⟨n-1-i.val,by omega⟩
  | .inr i => ⟨n-1-i.val-k,by omega⟩

private theorem slot_left (hkn : k ≤ n) (h2 : 2*k ≤ n) (i : Fin k) (j : Fin k ⊕ Fin k) :
    (i.castLE hkn).rev.val = (slot h2 j).val + 0 ↔ Sum.inl i = j := by
  cases j <;> simp [slot,Fin.val_rev,Fin.ext_iff] <;> omega

private theorem slot_right (hkn : k ≤ n) (h2 : 2*k ≤ n) (i : Fin k) (j : Fin k ⊕ Fin k) :
    (i.castLE hkn).rev.val = (slot h2 j).val + k ↔ Sum.inr i = j := by
  cases j <;> simp [slot,Fin.val_rev,Fin.ext_iff] <;> omega

private theorem diagonal_product (hk : 0<k) (hkn : k ≤ n) (h2 : 2*k ≤ n)
    (θ : ℕ) (x : Fin n → ℤ) :
    U hkn θ (direction θ x ⟨0,by omega⟩) (direction θ x ⟨k,by omega⟩) *
      (mulMatrix (θ:ℤ) x).submatrix id (slot h2) =
      (mulMatrix (θ:ℤ) x).det • (1 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℤ) := by
  have hn : 0<n := by omega
  ext i j
  rw [Matrix.smul_apply,Matrix.one_apply]
  cases i with
  | inl i =>
    change (mulMatrix (θ:ℤ) (direction θ x ⟨0,hn⟩) * mulMatrix (θ:ℤ) x)
      (i.castLE hkn).rev (slot h2 j) = _
    rw [direction_matrix_product hn θ,Matrix.smul_apply,shifted_entry _ _ _ _ (Nat.zero_le _)]
    simp only [slot_left hkn h2]
  | inr i =>
    change (mulMatrix (θ:ℤ) (direction θ x ⟨k,by omega⟩) * mulMatrix (θ:ℤ) x)
      (i.castLE hkn).rev (slot h2 j) = _
    have hle : k ≤ (i.castLE hkn).rev.val := by rw [Fin.val_rev, Fin.val_castLE]; omega
    rw [direction_matrix_product hn θ,Matrix.smul_apply,shifted_entry _ _ _ _ hle]
    simp only [slot_right hkn h2]

private theorem determinant_lower (hk : 0<k) (hkn : k ≤ n) (h2 : 2*k ≤ n)
    (θ : ℕ) (x : Fin n → ℤ) {D : ℝ} (hx : ‖euclidean x‖ ≤ D) :
    |((mulMatrix (θ:ℤ) x).det:ℝ)|^(2*k) ≤
      ((n:ℝ)*(max 1 (θ:ℝ)*D))^(2*k) *
        (maxMinor hkn θ (direction θ x ⟨0,by omega⟩) (direction θ x ⟨k,by omega⟩):ℝ) := by
  let X := mulMatrix (θ:ℤ) x
  let u := direction θ x ⟨0,by omega⟩
  let v := direction θ x ⟨k,by omega⟩
  let M := U hkn θ u v
  let W := X.submatrix id (slot h2)
  let Y := max 1 (θ:ℝ) * D
  have hdim : Fintype.card (Fin k ⊕ Fin k) = 2*k := by simp [two_mul]
  have hdet : (M*W).det = X.det^(2*k) := by
    have he : M*W = X.det • (1 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℤ) :=
      diagonal_product hk hkn h2 θ x
    rw [he,Matrix.det_smul,Matrix.det_one,mul_one,hdim]
  have hminor (f : Fin k ⊕ Fin k → Fin n) :
      |((M.submatrix id f).det:ℝ)| ≤ (maxMinor hkn θ u v:ℝ) := by
    by_cases hi : Function.Injective f
    · exact minor_le_max hkn θ u v ⟨f,hi⟩
    · rw [MaynardTypeIIMinorIdeal.det_noninjective_zero M hi,Int.cast_zero,abs_zero]
      positivity
  have hentry (i j) : |(W i j:ℝ)| ≤ Y := raw_entry θ x hx i (slot h2 j)
  have hprod (f : Fin k ⊕ Fin k → Fin n) : |((∏ i, W (f i) i:ℤ):ℝ)| ≤ Y^(2*k) := by
    rw [Int.cast_prod,abs_prod]
    calc
      _ ≤ ∏ _ : Fin k ⊕ Fin k, Y := prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hentry (f i) i)
      _ = _ := by rw [prod_const,card_univ,hdim]
  have hD := (norm_nonneg _).trans hx
  have hY : 0 ≤ Y := by unfold Y; positivity
  calc
    _ = |((M*W).det:ℝ)| := by rw [hdet,Int.cast_pow,abs_pow]
    _ = |∑ f : Fin k ⊕ Fin k → Fin n, (((∏ i, W (f i) i:ℤ):ℝ) * ((M.submatrix id f).det:ℝ))| := by
      rw [MaynardMinorIndex.det_rect_mul,Int.cast_sum]
      simp only [Int.cast_mul]
    _ ≤ ∑ _f : Fin k ⊕ Fin k → Fin n, Y^(2*k) * (maxMinor hkn θ u v:ℝ) := by
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro f _
      rw [abs_mul]
      exact mul_le_mul (hprod f) (hminor f) (abs_nonneg _) (pow_nonneg hY _)
    _ = _ := by
      rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,hdim,nsmul_eq_mul,Nat.cast_pow,
        mul_pow (n:ℝ),mul_assoc]

theorem good_directions (hk : 0 < k) (hkn : k ≤ n) (h2 : 2*k < n) (θ : ℕ)
    {L c : ℝ} (hL : 0 < L) (hc : 0 < c) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ {A : ℝ}, 0 < A → ∀ x : Fin n → ℤ,
      ‖euclidean x‖ ≤ L*A → c*A^n ≤ |((mulMatrix (θ:ℤ) x).det:ℝ)| →
      ∃ u v : Fin n → ℤ, u ∈ (tailRows hkn (θ:ℤ) x).mulVecLin.ker ∧
        v ∈ (tailRows hkn (θ:ℤ) x).mulVecLin.ker ∧
        ‖euclidean u‖ ≤ C*A^(n-1) ∧ ‖euclidean v‖ ≤ C*A^(n-1) ∧
        ε*(A^(n-1))^(2*k) ≤ (maxMinor hkn θ u v:ℝ) ∧
        ∃ j : (Fin k ⊕ Fin k) ↪ Fin n, ε*(A^(n-1))^(2*k) ≤ |(((U hkn θ u v).submatrix id j).det:ℝ)| := by
  have hn := hk.trans_le hkn
  let F := max 1 (θ:ℝ)*L
  let C := (n:ℝ)*(((n-1).factorial:ℝ)*F^(n-1))
  let ε := (c/((n:ℝ)*F))^(2*k)
  have hF : 0 < F := by unfold F; positivity
  have hC : 0 < C := by unfold C; positivity
  have hε : 0 < ε := by unfold ε; positivity
  refine ⟨C,ε,hC,hε,?_⟩
  intro A hA x hx hd
  let u := direction θ x ⟨0,hn⟩
  let v := direction θ x ⟨k,by omega⟩
  have hlen (j) : ‖euclidean (direction θ x j)‖ ≤ C*A^(n-1) := by
    apply (direction_length hn θ x j hx).trans_eq
    unfold C F
    rw [←mul_assoc (max 1 (θ:ℝ)) L A, mul_pow _ A]
    ring
  have hlow : ε*(A^(n-1))^(2*k) ≤ (maxMinor hkn θ u v:ℝ) := by
    have hm := (pow_le_pow_left₀ (by positivity) hd (2*k)).trans (determinant_lower hk hkn h2.le θ x hx)
    let R := (n:ℝ)*(max 1 (θ:ℝ)*(L*A))
    have hR : 0 < R := by unfold R; positivity
    apply le_of_mul_le_mul_left _ (pow_pos hR (2*k))
    apply le_trans _ hm
    have he : R*(c/((n:ℝ)*F)*A^(n-1)) = c*A^n := by
      rw [show A^n = A*A^(n-1) by rw [←pow_succ',Nat.sub_add_cancel hn]]
      have hrf : R = (n:ℝ)*F*A := by unfold R F; ring
      rw [hrf]
      field_simp
    unfold ε
    rw [← mul_pow,← mul_pow,he]
  have hmax : 0 < maxMinor hkn θ u v := Nat.cast_pos.mp ((by positivity : 0 < ε*(A^(n-1))^(2*k)).trans_le hlow)
  obtain ⟨j,_,_⟩ := Finset.lt_sup_iff.mp hmax
  obtain ⟨J,hJ⟩ := maxMinor_attained hkn θ u v j
  exact ⟨u,v,direction_mem hkn θ x ⟨0,hn⟩ (by dsimp;omega),
    direction_mem hkn θ x ⟨k,by omega⟩ (by dsimp;omega),hlen _,hlen _,hlow,J,hlow.trans_eq hJ⟩

open MaynardSplitRows

private theorem real_direction_mem (hkn : k ≤ n) (θ : ℕ) (x u : Fin n → ℤ)
    (hu : u ∈ (tailRows hkn (θ:ℤ) x).mulVecLin.ker) (t : ℝ) :
    (fun i => (t • euclidean u) i) ∈
      (tailRows hkn (θ:ℝ) (fun i => (x i:ℝ))).mulVecLin.ker := by
  have he : (tailRows hkn (θ:ℤ) x).map (Int.castRingHom ℝ) =
      tailRows hkn (θ:ℝ) (fun i => (x i:ℝ)) := by
    ext i j
    simp only [Matrix.map_apply,tailRows,mulMatrix,Matrix.submatrix_apply,Matrix.of_apply,coefficients]
    split_ifs <;> simp
  change t • (fun i => (u i:ℝ)) ∈ _
  apply Submodule.smul_mem
  rw [←he,LinearMap.mem_ker]
  funext i
  have hi := (Int.castRingHom ℝ).map_mulVec (tailRows hkn (θ:ℤ) x) u i
  have hz : (tailRows hkn (θ:ℤ) x).mulVec u = 0 := hu
  rw [hz,Pi.zero_apply,map_zero] at hi
  exact hi.symm

private theorem real_pair (hkn : k ≤ n) (θ : ℕ) (u v : Fin n → ℤ) (t : ℝ) :
    rawTail hkn (θ:ℝ) (coefficients (fun i => (t • euclidean u) i))
      (coefficients (fun i => (t • euclidean v) i)) =
        t • (U hkn θ u v).map (Int.castRingHom ℝ) := by
  ext i j
  cases i <;>
    simp only [rawTail,rawMatrix,Matrix.of_apply,coefficients,U,pairRows,Matrix.map_apply,
      Matrix.smul_apply,Sum.elim_inl,Sum.elim_inr,PiLp.smul_apply,euclidean_apply] <;>
    split_ifs <;> simp [mul_left_comm]

theorem normalized_directions (hk : 0<k) (hkn : k ≤ n) (h2 : 2*k<n) (θ : ℕ)
    {L c : ℝ} (hL : 0 < L) (hc : 0 < c) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ {A : ℝ}, 0 < A → ∀ x : Fin n → ℤ,
      ‖euclidean x‖ ≤ L*A → c*A^n ≤ |((mulMatrix (θ:ℤ) x).det:ℝ)| →
      let W := (tailRows hkn (θ:ℝ) (fun i => (x i:ℝ))).mulVecLin.ker
      ∃ u v : EuclideanSpace ℝ (Fin n), (fun i => u i) ∈ W ∧ (fun i => v i) ∈ W ∧
        ‖u‖ ≤ C ∧ ‖v‖ ≤ C ∧ ∃ j : (Fin k ⊕ Fin k) ↪ Fin n,
          ε ≤ |((rawTail hkn (θ:ℝ) (coefficients (fun i => u i)) (coefficients (fun i => v i))).submatrix id j).det| := by
  obtain ⟨C,ε,hC,hε,hdir⟩ := good_directions hk hkn h2 θ hL hc
  refine ⟨C,ε,hC,hε,?_⟩
  intro A hA x hx hd W
  obtain ⟨u,v,hu,hv,hlu,hlv,_,j,hj⟩ := hdir hA x hx hd
  let t := (A^(n-1))⁻¹
  have ht : 0 < t := by unfold t; positivity
  have hlen (z : Fin n → ℤ) (hz : ‖euclidean z‖ ≤ C*A^(n-1)) : ‖t • euclidean z‖ ≤ C := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    unfold t
    exact (inv_mul_le_iff₀ (by positivity)).mpr (by rwa [mul_comm _ C])
  refine ⟨t • euclidean u,t • euclidean v,real_direction_mem hkn θ x u hu t,
    real_direction_mem hkn θ x v hv t,hlen u hlu,hlen v hlv,j,?_⟩
  rw [real_pair hkn θ u v t]
  change ε ≤ |(t • (((U hkn θ u v).map (Int.castRingHom ℝ)).submatrix id j)).det|
  rw [Matrix.det_smul,
    Fintype.card_sum,Fintype.card_fin,←two_mul,abs_mul,abs_of_pos (pow_pos ht _)]
  have he : (((U hkn θ u v).map (Int.castRingHom ℝ)).submatrix id j).det =
      (((U hkn θ u v).submatrix id j).det:ℝ) := (Int.cast_det _).symm
  rw [he,show t = (A^(n-1))⁻¹ from rfl,inv_pow,le_inv_mul_iff₀ (by positivity)]
  rwa [mul_comm]

end
end MaynardAdjugateDirections
