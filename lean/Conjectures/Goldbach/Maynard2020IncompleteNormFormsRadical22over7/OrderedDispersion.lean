import Mathlib
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.CrossingBilinear
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.CellDispersion
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.DoubleKernel

/- Adapted for the range 3*k < n from Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.OrderedDispersion (goldbach-proofs, commit 2089407, Apache-2.0). -/

namespace MaynardOrderPartition

open Finset

def blocks (d i : ℕ) : Finset ℕ := range (2^(d-i))

def width (i : ℕ) : ℕ := 2^(i-1)

def left : ℕ → ℕ → Finset ℕ
  | 0, j => Ico j (j+1)
  | i+1, j => Ico (2*j*2^i) ((2*j+1)*2^i)

def right : ℕ → ℕ → Finset ℕ
  | 0, j => Ico j (j+1)
  | i+1, j => Ico ((2*j+1)*2^i) ((2*j+2)*2^i)

theorem blocks_card (d i : ℕ) : (blocks d i).card = 2^(d-i) := card_range _

theorem left_card (i j : ℕ) : (left i j).card = width i := by
  cases i with
  | zero => simp [left,width]
  | succ i => rw [left,Nat.card_Ico,add_mul,one_mul,Nat.add_sub_cancel_left,width,Nat.succ_sub_one]

theorem right_card (i j : ℕ) : (right i j).card = width i := by
  cases i with
  | zero => simp [right,width]
  | succ i =>
    rw [right,Nat.card_Ico,show 2*j+2 = (2*j+1)+1 from rfl,add_mul (2*j+1),one_mul,
      Nat.add_sub_cancel_left,width,Nat.succ_sub_one]

theorem mem_left_succ {x i j : ℕ} : x ∈ left (i+1) j ↔ x / 2^i = 2*j := by
  have hp : 0 < 2^i := by positivity
  rw [left,mem_Ico,Nat.div_eq_iff hp,add_mul,one_mul]
  omega

theorem mem_right_succ {x i j : ℕ} : x ∈ right (i+1) j ↔ x / 2^i = 2*j+1 := by
  have hp : 0 < 2^i := by positivity
  rw [right,mem_Ico,Nat.div_eq_iff hp,show 2*j+2 = (2*j+1)+1 from rfl,add_mul (2*j+1),one_mul]
  omega

theorem left_parent {x i j : ℕ} (hx : x ∈ left i j) : x / 2^i = j := by
  cases i with
  | zero => simpa [left,Nat.Ico_succ_singleton] using hx
  | succ i =>
    rw [pow_succ,← Nat.div_div_eq_div_mul,mem_left_succ.mp hx]
    omega

theorem right_parent {x i j : ℕ} (hx : x ∈ right i j) : x / 2^i = j := by
  cases i with
  | zero => simpa [right,Nat.Ico_succ_singleton] using hx
  | succ i =>
    rw [pow_succ,← Nat.div_div_eq_div_mul,mem_right_succ.mp hx]
    omega

theorem left_disjoint (i : ℕ) {j k : ℕ} (h : j ≠ k) : Disjoint (left i j) (left i k) :=
  disjoint_left.mpr fun _ hj hk => h ((left_parent hj).symm.trans (left_parent hk))

theorem right_disjoint (i : ℕ) {j k : ℕ} (h : j ≠ k) : Disjoint (right i j) (right i k) :=
  disjoint_left.mpr fun _ hj hk => h ((right_parent hj).symm.trans (right_parent hk))

theorem left_pairwise (d i : ℕ) : (blocks d i : Set ℕ).PairwiseDisjoint (left i) :=
  fun _ _ _ _ h => left_disjoint i h

theorem right_pairwise (d i : ℕ) : (blocks d i : Set ℕ).PairwiseDisjoint (right i) :=
  fun _ _ _ _ h => right_disjoint i h

theorem block_parent_bound {d i j x : ℕ} (hi : i ≤ d) (hj : j ∈ blocks d i)
    (hx : x ∈ left i j ∨ x ∈ right i j) : x < 2^d := by
  have he : x / 2^i = j := hx.elim left_parent right_parent
  have hn : x / 2^i < 2^(d-i) := he ▸ mem_range.mp hj
  have h := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^i)).mp hn
  rwa [← pow_add,Nat.sub_add_cancel hi] at h

theorem block_order {i j x y : ℕ} (hx : x ∈ left i j) (hy : y ∈ right i j) : x ≤ y := by
  cases i with
  | zero => simp only [left,right,mem_Ico] at hx hy; omega
  | succ i => rw [left,mem_Ico] at hx; rw [right,mem_Ico] at hy; exact hx.2.le.trans hy.1

variable {V : Type*} [AddCommMonoid V]

private theorem equality_layer {x y d : ℕ} (hx : x < 2^d) (w : V) :
    (∑ j ∈ blocks d 0, if x ∈ left 0 j ∧ y ∈ right 0 j then w else 0) =
      if x = y then w else 0 := by
  rw [sum_eq_single_of_mem x (show x ∈ blocks d 0 by simpa [blocks] using hx)]
  · simp [left,right,Nat.Ico_succ_singleton,eq_comm]
  intro j _ hj
  simp [left,Nat.Ico_succ_singleton,Ne.symm hj]

private theorem strict_step {x y d i : ℕ} (hx : x < 2^d) (hi : i < d) (w : V) :
    (if x / 2^i < y / 2^i then w else 0) =
      (if x / 2^(i+1) < y / 2^(i+1) then w else 0) +
        ∑ j ∈ blocks d (i+1), if x ∈ left (i+1) j ∧ y ∈ right (i+1) j then w else 0 := by
  let j := x / 2^(i+1)
  have hj : j ∈ blocks d (i+1) := by
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^(i+1))).mpr
    rw [← pow_add,Nat.sub_add_cancel hi]
    exact hx
  rw [sum_eq_single_of_mem j hj]
  · simp only [mem_left_succ,mem_right_succ]
    simp only [j,pow_succ,← Nat.div_div_eq_div_mul]
    split_ifs <;> first | omega | simp
  · intro t _ hne
    exact ite_eq_right (fun h => hne (left_parent h.1).symm)

private theorem telescope {x y d : ℕ} (hx : x < 2^d) (w : V) (t : ℕ) (ht : t ≤ d) :
    (if x ≤ y then w else 0) = (if x / 2^t < y / 2^t then w else 0) +
      ∑ i ∈ range (t+1), ∑ j ∈ blocks d i, if x ∈ left i j ∧ y ∈ right i j then w else 0 := by
  induction t with
  | zero =>
    rw [sum_range_one,equality_layer hx,pow_zero,Nat.div_one,Nat.div_one]
    split_ifs <;> first | omega | simp
  | succ t ih =>
    rw [sum_range_succ,ih (by omega),strict_step hx ht]
    ac_rfl

theorem order_indicator {x y d : ℕ} (hx : x < 2^d) (hy : y < 2^d) (w : V) :
    (if x ≤ y then w else 0) =
      ∑ i ∈ range (d+1), ∑ j ∈ blocks d i, if x ∈ left i j ∧ y ∈ right i j then w else 0 := by
  have h := telescope (y:=y) hx w d le_rfl
  simpa only [Nat.div_eq_of_lt hx,Nat.div_eq_of_lt hy,lt_self_iff_false,ite_false,zero_add] using h

theorem covering_card {x y d : ℕ} (hx : x < 2^d) (hy : y < 2^d) :
    ((range (d+1)).sigma (fun i => (blocks d i).filter
      (fun j => x ∈ left i j ∧ y ∈ right i j))).card = if x ≤ y then 1 else 0 := by
  rw [card_sigma]
  simpa only [sum_boole,Nat.cast_id] using (order_indicator hx hy (1:ℕ)).symm

variable {α β : Type*}

theorem left_filter_disjoint (i : ℕ) {j k : ℕ} (h : j ≠ k) (A : Finset α) (l : α → ℕ) :
    Disjoint (A.filter fun x => l x ∈ left i j) (A.filter fun x => l x ∈ left i k) :=
  disjoint_filter.mpr fun _ _ hx => disjoint_left.mp (left_disjoint i h) hx

theorem right_filter_disjoint (i : ℕ) {j k : ℕ} (h : j ≠ k) (B : Finset β) (r : β → ℕ) :
    Disjoint (B.filter fun y => r y ∈ right i j) (B.filter fun y => r y ∈ right i k) :=
  disjoint_filter.mpr fun _ _ hy => disjoint_left.mp (right_disjoint i h) hy

theorem order_sum (A : Finset α) (B : Finset β) (F : α → β → V) (d : ℕ)
    (l : α → ℕ) (r : β → ℕ) (hl : ∀ x ∈ A, l x < 2^d) (hr : ∀ y ∈ B, r y < 2^d) :
    (∑ x ∈ A, ∑ y ∈ B with l x ≤ r y, F x y) =
      ∑ i ∈ range (d+1), ∑ j ∈ blocks d i,
        ∑ x ∈ A with l x ∈ left i j, ∑ y ∈ B with r y ∈ right i j, F x y := by
  let W := fun x y i j => if l x ∈ left i j ∧ r y ∈ right i j then F x y else 0
  calc
    _ = ∑ x ∈ A, ∑ y ∈ B, ∑ i ∈ range (d+1), ∑ j ∈ blocks d i, W x y i j := by
      apply sum_congr rfl
      intro x hx
      rw [sum_filter]
      exact sum_congr rfl fun y hy => order_indicator (hl x hx) (hr y hy) (F x y)
    _ = ∑ x ∈ A, ∑ i ∈ range (d+1), ∑ j ∈ blocks d i, ∑ y ∈ B, W x y i j := by
      apply sum_congr rfl
      intro x _
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_comm
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [sum_filter]
      apply sum_congr rfl
      intro x _
      rw [sum_filter]
      simp only [W,ite_and,sum_ite_irrel,sum_const_zero]

end MaynardOrderPartition

namespace MaynardBilinear

open Finset NumberField CMGold MaynardCell MaynardMaximal MaynardTruncated MaynardComparison
open MaynardMacroPartition MaynardFrozenSeries MaynardHarman
open scoped Classical

noncomputable section

variable {K : Type} [Field K] [NumberField K]

def active (T : Finset (Ideal (𝓞 K))) (D : Ideal (𝓞 K)) := T.filter (fun P => P ∣ D)

def first (T : Finset (Ideal (𝓞 K))) (r : Ideal (𝓞 K) → ℕ) (D : Ideal (𝓞 K)) :=
  ((active T D).image r).min

omit [NumberField K] in
theorem first_le {T : Finset (Ideal (𝓞 K))} (r : Ideal (𝓞 K) → ℕ)
    {D P : Ideal (𝓞 K)} (hp : P ∈ T) (hd : P ∣ D) :
    first T r D ≤ (r P:WithTop ℕ) :=
  min_le (mem_image_of_mem r (mem_filter.mpr ⟨hp,hd⟩))

omit [NumberField K] in
theorem first_le_iff (T : Finset (Ideal (𝓞 K))) (r : Ideal (𝓞 K) → ℕ)
    (J : Ideal (𝓞 K)) (b : WithTop ℕ) :
    b ≤ first T r J ↔ ∀ P ∈ T, P ∣ J → b ≤ (r P:WithTop ℕ) := by
  constructor
  · exact fun h P hp hd => h.trans (first_le r hp hd)
  · intro h
    apply Finset.le_min
    intro l hl
    obtain ⟨P,hP,rfl⟩ := mem_image.mp hl
    exact h P (mem_filter.mp hP).1 (mem_filter.mp hP).2

theorem active_modulus {X z : ℕ} {u : ℝ} {S : Finset (Ideal (𝓞 K))}
    (hs : S ⊆ pool K X z u) :
    active (pool K X z u) (modulus S) = S := by
  ext P
  rw [active,mem_filter]
  constructor
  · rintro ⟨hp,hd⟩
    obtain ⟨Q,hq,hdiv⟩ := ((prime_of_pool hp).dvd_finsetProd_iff id).mp hd
    have he : P=Q := associated_iff_eq.mp
      ((prime_of_pool hp).associated_of_dvd (prime_of_pool (hs hq)) hdiv)
    exact he.symm ▸ hq
  · exact fun h => ⟨hs h,dvd_prod_of_mem id h⟩

theorem first_prime (T : Finset (Ideal (𝓞 K))) (r : Ideal (𝓞 K) → ℕ)
    (ht : ∀ P ∈ T, Prime P) {P : Ideal (𝓞 K)} (hp : P ∈ T) :
    first T r P = (r P : WithTop ℕ) := by
  apply le_antisymm (first_le r hp (dvd_refl P))
  apply (first_le_iff ..).mpr
  intro Q hq hd
  rw [associated_iff_eq.mp ((ht Q hq).associated_of_dvd (ht P hp) hd)]

theorem first_modulus_iff {X z : ℕ} {u : ℝ} {S : Finset (Ideal (𝓞 K))}
    (hs : S ⊆ pool K X z u) (r : Ideal (𝓞 K) → ℕ) (J : Ideal (𝓞 K)) :
    first (pool K X z u) r (modulus S) ≤ first (pool K X z u) r J ↔
      orderedAfter (pool K X z u) r S J := by
  rw [first_le_iff]
  constructor
  · intro h Q hq hd
    have hle := h Q hq hd
    rw [first,active_modulus hs] at hle
    by_contra! hbad
    have hlt : ((r Q+1:ℕ):WithTop ℕ) ≤ (S.image r).min := by
      apply Finset.le_min
      intro i hi
      obtain ⟨P,hp,rfl⟩ := mem_image.mp hi
      exact WithTop.coe_le_coe.mpr (hbad P hp)
    exact Nat.not_succ_le_self _ (WithTop.coe_le_coe.mp (hlt.trans hle))
  · intro h Q hq hd
    obtain ⟨P,hp,hle⟩ := h Q hq hd
    exact (first_le r (hs hp) (show P ∣ modulus S from dvd_prod_of_mem id hp)).trans
      (WithTop.coe_le_coe.mpr hle)

def orderedSum (W S T U : Finset (Ideal (𝓞 K))) (r : Ideal (𝓞 K) → ℕ)
    (g w : Ideal (𝓞 K) → ℝ) : ℝ :=
  ∑ D ∈ T, ∑ J ∈ S with D*J ∈ W ∧ first U r D ≤ first U r J, g D * w (D*J)

theorem ordered_band (W : Finset (Ideal (𝓞 K))) (Y : ℕ) (hW : W ⊆ idealBall K Y)
    {X : ℕ} (hx : 1<(X:ℝ)) {l u : ℝ} (hlu : l<u) (w : Ideal (𝓞 K) → ℝ) :
    let U := primePool K X u
    ∃ r : Ideal (𝓞 K) → ℕ, Set.InjOn r ↑U ∧
      (∀ P ∈ U, ∀ Q ∈ U, P.absNorm<Q.absNorm → r P<r Q) ∧
      bandSum W X l u w = orderedSum W (idealBall K Y)
        (U.filter (fun P => (X:ℝ)^l < P.absNorm)) U r (fun _ => 1) w := by
  intro U
  obtain ⟨r,hi,ho,_⟩ := exists_norm_rank U
  refine ⟨r,hi,ho,?_⟩
  rw [bandSum_bilinear W Y hW hx hlu U (mem_primePool K X u) r hi ho w,orderedSum]
  have hp (P) (hP : P ∈ U) : Prime P := by
    obtain ⟨h0,hpr,_⟩ := (mem_primePool K X u P).mp hP
    exact Ideal.prime_of_isPrime h0 hpr
  apply sum_congr rfl
  intro P hP
  refine sum_congr ?_ fun J _ => (one_mul (w (P*J))).symm
  ext J
  simp only [mem_filter,first_prime U r hp (mem_filter.mp hP).1,first_le_iff]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  exact ⟨fun h Q hQ hd => WithTop.coe_le_coe.mpr (h Q hQ hd),
    fun h Q hQ hd => WithTop.coe_le_coe.mp (h Q hQ hd)⟩

def crossed (T : Finset (Ideal (𝓞 K))) (r : Ideal (𝓞 K) → ℕ) (B : ℝ) :=
  (crossingSets T r B).image modulus

def parity (T : Finset (Ideal (𝓞 K))) (D : Ideal (𝓞 K)) : ℝ :=
  (-1:ℝ)^(active T D).card

theorem ordered_crossing (W : Finset (Ideal (𝓞 K))) (Y : ℕ) (hW : W ⊆ idealBall K Y)
    (X z : ℕ) (u : ℝ) {B : ℝ} (hB : 1 ≤ B) (w : Ideal (𝓞 K) → ℝ) :
    let U := pool K X z u
    ∃ r : Ideal (𝓞 K) → ℕ, Set.InjOn r ↑U ∧
      (∀ P ∈ U, ∀ Q ∈ U, P.absNorm<Q.absNorm → r P<r Q) ∧
      (∑ I ∈ W, largeCoefficient X z u B I * w I) =
        orderedSum W ((idealBall K Y).filter fun J => (primorial z).Coprime J.absNorm)
          (crossed U r B) U r (parity U) w := by
  intro U
  obtain ⟨r,hi,ho,_⟩ := exists_norm_rank U
  refine ⟨r,hi,ho,?_⟩
  have hinj : Set.InjOn modulus (↑(crossingSets U r B) : Set (Finset (Ideal (𝓞 K)))) :=
    (modulus_injective K X z u).mono fun _ h => (mem_filter.mp h).1
  rw [crossing_bilinear W Y hW r hi hB,orderedSum,crossed,sum_image hinj]
  apply sum_congr rfl
  intro S hS
  have hs := mem_powerset.mp (mem_filter.mp hS).1
  apply sum_congr
  · ext J
    simp only [mem_filter,first_modulus_iff hs r J,U]
    tauto
  · intro J _
    rw [parity, show active U (modulus S) = S from active_modulus hs]

theorem crossed_in_range {X z : ℕ} {u B : ℝ} {r : Ideal (𝓞 K) → ℕ} {D : Ideal (𝓞 K)}
    (hD : D ∈ crossed (pool K X z u) r B) :
    D ≠ 0 ∧ (primorial z).Coprime D.absNorm ∧ B < D.absNorm ∧ (D.absNorm:ℝ) ≤ B*(X:ℝ)^u := by
  obtain ⟨S,hS,rfl⟩ := mem_image.mp hD
  have hs := mem_powerset.mp (mem_filter.mp hS).1
  exact ⟨modulus_ne_zero hs,modulus_coprime hs,crossing_range hS⟩

end
end MaynardBilinear

namespace MaynardBilinear

open Finset NumberField MaynardIdealLift MaynardCell MaynardMaximal MaynardIntegralCoordinates
open MaynardLattice MaynardCoefficientProduct MaynardCoefficientMinima MaynardMacroPartition
open MaynardReducedKernel MaynardDoubleKernel MaynardMinorIndex IncompleteNormTypeI
open scoped nonZeroDivisors Classical

noncomputable section

variable {K : Type} [Field K] [NumberField K] {n k θ M : ℕ}

theorem euclidean_le_of_coord {v : Fin n → ℤ} {B : ℝ}
    (h : ∀ i, |(v i:ℝ)| ≤ B) : ‖euclidean v‖ ≤ (n:ℝ)*B := by
  by_cases hn : n = 0
  · subst n
    rw [show v = 0 from Subsingleton.elim _ _,map_zero,norm_zero,Nat.cast_zero,zero_mul]
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hB := (abs_nonneg _).trans (h ⟨0,Nat.pos_of_ne_zero hn⟩)
  rw [EuclideanSpace.norm_eq,Real.sqrt_le_iff]
  refine ⟨mul_nonneg (Nat.cast_nonneg _) hB,?_⟩
  calc
    _ ≤ ∑ _ : Fin n, B^2 := sum_le_sum fun i _ => by
      rw [euclidean_apply,Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h i) _
    _ = (n:ℝ)*B^2 := by simp
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith : (n:ℝ) ≤ (n:ℝ)^2) (sq_nonneg _)

def productWindow (θ : ℕ) (b : Fin (n-k) → Fin M) (H r : ℕ) (w v : Fin n → ℤ) : Prop :=
  (mulMatrix (θ:ZMod r) (coeffResidues n r v)).mulVec (coeffResidues n r w) = 0 ∧
    ∀ i : Fin (n-k),
      let t := (mulMatrix (θ:ℤ) v).mulVec w (i.castLE (Nat.sub_le n k))
      let l := blockOffset H b i + 1
      (r:ℤ)*l ≤ t ∧ t < (r:ℤ)*(l+H)

theorem coordinateCondition_split (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hkn : k ≤ n) (b : Fin (n-k) → Fin M) (H : ℕ) {r : ℕ} (hr : 0 < r) (w v : Fin n → ℤ) :
    coordinateCondition θ b H r w v ↔
      w ∈ (tailRows hkn (θ:ℤ) v).mulVecLin.ker ∧ productWindow θ b H r w v := by
  have hr' : 0 < (r:ℤ) := by exact_mod_cast hr
  rw [tailRows_linear,productWindow,←mulVec_dvd_iff]
  unfold coordinateCondition
  rw [mulMatrix_comm hn E w v]
  constructor
  · rintro ⟨z,hz,hprod⟩
    obtain ⟨hk,hhead⟩ := (scaled_vector_iff hkn _ _ _ _).mp hprod
    refine ⟨hk,fun i => ?_,fun i => ?_⟩
    · rw [hprod, Pi.smul_apply, nsmul_eq_mul]
      exact dvd_mul_right _ _
    · obtain ⟨hl,hu⟩ := mem_coeffBox.mp hz i
      rw [hhead i]
      exact ⟨mul_le_mul_of_nonneg_left hl hr'.le, mul_lt_mul_of_pos_left hu hr'⟩
  · rintro ⟨hk,hd,hhead⟩
    let z := fun i : Fin (n-k) => (mulMatrix (θ:ℤ) v).mulVec w (i.castLE (Nat.sub_le n k)) / (r:ℤ)
    have he (i : Fin (n-k)) :
        (mulMatrix (θ:ℤ) v).mulVec w (i.castLE (Nat.sub_le n k)) = (r:ℤ)*z i :=
      (Int.mul_ediv_cancel' (hd _)).symm
    refine ⟨z,mem_coeffBox.mpr ?_,(scaled_vector_iff hkn _ _ _ _).mpr ⟨hk,he⟩⟩
    intro i
    have hi := hhead i
    dsimp only at hi
    rw [he] at hi
    exact ⟨Int.le_of_mul_le_mul_left hi.1 hr', Int.lt_of_mul_lt_mul_left hi.2 hr'.le⟩

variable (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hkn : k ≤ n) (b : Fin (n-k) → Fin M) (H : ℕ)
    (I : (Ideal (𝓞 K))⁰) (A C : ℝ) (y z : ↥I.val)

def jointRows := U hkn θ (coordinates hn E y.val) (coordinates hn E z.val)

def pairedResidue (w : Fin n → ℤ) : Prop :=
  ∃ x ∈ (paired I).val,
    coeffResidues n (denominator hn E * (paired I).val.absNorm) (coordinates hn E x) =
      coeffResidues n (denominator hn E * (paired I).val.absNorm) w

def kernelWindow (w : Fin n → ℤ) : Prop :=
  (∀ i, |(w i:ℝ)| ≤ C*A) ∧ pairedResidue hn E I w ∧
    productWindow θ b H (denominator hn E ^ 2 * I.val.absNorm) w (coordinates hn E y.val) ∧
    productWindow θ b H (denominator hn E ^ 2 * I.val.absNorm) w (coordinates hn E z.val)

def jointPoints : Finset (Fin n → ℤ) :=
  ((points (jointRows hn E hkn I y z) ((n:ℝ)*C*A)).erase 0).filter
    (kernelWindow hn E b H I A C y z)

theorem meets_window_iff (x : 𝓞 K) :
    meets hn E b H I x y ↔
      coordinates hn E x ∈ (tailRows hkn (θ:ℤ) (coordinates hn E y.val)).mulVecLin.ker ∧
      productWindow θ b H (denominator hn E ^ 2 * I.val.absNorm)
        (coordinates hn E x) (coordinates hn E y.val) := by
  rw [meets_iff]
  exact coordinateCondition_split hn E hkn b H
    (Nat.mul_pos (pow_pos (denominator_pos hn E) _) (Ideal.absNorm_pos_of_nonZeroDivisors I)) _ _

theorem coordinates_mem_joint {x : 𝓞 K} (hy : meets hn E b H I x y) (hz : meets hn E b H I x z) :
    coordinates hn E x ∈ (jointRows hn E hkn I y z).mulVecLin.ker :=
  (mem_direct hkn θ _ _ _).mpr ⟨(meets_kernel hn E hkn hy).1,(meets_kernel hn E hkn hz).1⟩

variable {a c : ℝ} (ha : 0 < a)
    (hband : MaynardCell.inBand (n:=n) (k:=k) θ b a c) (hH : 0 < H)

include ha hband hH

theorem meets_nonzero {x : 𝓞 K} (hy : meets hn E b H I x y) : x ≠ 0 ∧ y.val ≠ 0 := by
  obtain ⟨u,hu⟩ := hy
  have he : element hn E b u ≠ 0 := by
    have hp := (mul_pos ha (pow_pos (Nat.cast_pos.mpr hH) n)).trans (hband H hH u).1
    intro h
    change integralGenerator hn E (joinBlocks (n-k) M H (b,u)) = 0 at h
    rw [←cell_generator_norm hn E b u,h,Algebra.norm_zero,Int.cast_zero] at hp
    exact (lt_irrefl _ hp)
  have hp : x*y.val ≠ 0 := hu.symm ▸ mul_ne_zero (norm_cast_ne_zero I) he
  exact ⟨left_ne_zero_of_mul hp,right_ne_zero_of_mul hp⟩

theorem intersectionCount_eq_kernel :
    intersectionCount hn E b H I A C y z =
      ((jointPoints hn E hkn b H I A C y z).card : ℝ) := by
  classical
  unfold intersectionCount jointPoints
  apply congrArg Nat.cast
  apply card_bij (fun x _ => coordinates hn E x.val)
  · intro x hx
    obtain ⟨hout,hy,hz⟩ := mem_filter.mp hx
    have hcoord := (mem_coordinateBall hn E (paired I) (C*A) x).mp hout
    have hx0 := (meets_nonzero hn E b H I y ha hband hH hy).1
    have hzero : coordinates hn E x.val ≠ 0 := fun h =>
      hx0 (coordinates_injective hn E (h.trans (map_zero _).symm))
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨hzero,mem_points.mpr ⟨coordinates_mem_joint hn E hkn b H I y z hy hz,
      (euclidean_le_of_coord hcoord).trans_eq (mul_assoc ..).symm⟩⟩,hcoord,⟨x.val,x.property,rfl⟩,
      ((meets_window_iff hn E hkn b H I y x.val).mp hy).2,
      ((meets_window_iff hn E hkn b H I z x.val).mp hz).2⟩
  · intro x _ x' _ he
    exact Subtype.ext (coordinates_injective hn E he)
  · intro w hw
    obtain ⟨hw0,hcoord,hr,hy,hz⟩ := mem_filter.mp hw
    have hker := (mem_points.mp (mem_erase.mp hw0).2).1
    obtain ⟨ky,kz⟩ := (mem_direct hkn θ _ _ _).mp hker
    obtain ⟨x,hx,hR⟩ := (mem_ideal_image_iff_residue hn E (paired I).val w).mpr hr
    refine ⟨⟨x,hx⟩,mem_filter.mpr ⟨(mem_coordinateBall hn E _ _ _).mpr ?_,
      (meets_window_iff hn E hkn b H I y x).mpr ?_,(meets_window_iff hn E hkn b H I z x).mpr ?_⟩,hR⟩
    · change ∀ i, |(coordinates hn E x i:ℝ)| ≤ C*A
      rwa [hR]
    · rw [hR]
      exact ⟨ky,hy⟩
    · rw [hR]
      exact ⟨kz,hz⟩

theorem intersectionCount_le_kernel :
    intersectionCount hn E b H I A C y z ≤
      (((points (jointRows hn E hkn I y z) ((n:ℝ)*C*A)).erase 0).card:ℝ) := by
  rw [intersectionCount_eq_kernel hn E hkn b H I A C y z ha hband hH]
  exact Nat.cast_le.mpr (card_le_card (filter_subset ..))

theorem intersection_shortest_witness (hkn' : 2*k < n)
    (hminor : minorGcd (jointRows hn E hkn I y z) ≠ 0) (hA : 0 ≤ A) (hC : 0 ≤ C)
    {B D : ℝ} (hy : ‖euclidean (coordinates hn E y.val)‖ ≤ B)
    (hz : ‖euclidean (coordinates hn E z.val)‖ ≤ D) :
    ∃ v : Fin n → ℤ, v ≠ 0 ∧ v ∈ (jointRows hn E hkn I y z).mulVecLin.ker ∧
      coordinates hn E y.val ∈ (tailRows hkn (θ:ℤ) v).mulVecLin.ker ∧
      coordinates hn E z.val ∈ (tailRows hkn (θ:ℤ) v).mulVecLin.ker ∧
      1 ≤ ‖euclidean v‖ ∧
      (∀ w ∈ (jointRows hn E hkn I y z).mulVecLin.ker, w ≠ 0 →
        ‖euclidean v‖ ≤ ‖euclidean w‖) ∧
      ‖euclidean v‖^(n-2*k) ≤ shortestFactor n θ * (B*D)^k ∧
      intersectionCount hn E b H I A C y z ≤
        (sideConstant (n-2*k) * ((n:ℝ)*C*A) / ‖euclidean v‖)^(n-2*k) := by
  obtain ⟨v,hv,hker,hvy,hvz,hv1,hmin,hpow,hcard⟩ :=
    shortest_witness hkn hkn' θ _ _ hminor hy hz
  exact ⟨v,hv,hker,hvy,hvz,hv1,hmin,hpow,
    (intersectionCount_le_kernel hn E hkn b H I A C y z ha hband hH).trans
      (hcard _ (by positivity))⟩

theorem intersectionCount_le_of_minimum (hkn' : 2*k < n)
    (hminor : minorGcd (jointRows hn E hkn I y z) ≠ 0) (hA : 0 ≤ A) (hC : 0 ≤ C)
    {V : ℝ} (hV : 0 < V)
    (hmin : ∀ w ∈ (jointRows hn E hkn I y z).mulVecLin.ker, w ≠ 0 → V ≤ ‖euclidean w‖) :
    intersectionCount hn E b H I A C y z ≤ (sideConstant (n-2*k) * ((n:ℝ)*C*A) / V)^(n-2*k) := by
  obtain ⟨v,hv,hker,_,_,_,_,_,h⟩ :=
    intersection_shortest_witness hn E hkn b H I A C y z ha hband hH hkn' hminor hA hC le_rfl le_rfl
  have hp := sideConstant_pos (n-2*k)
  have hv0 := hV.trans_le (hmin v hker hv)
  exact h.trans (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_left (by positivity) hV (hmin v hker hv)) _)

theorem intersectionCount_le_shortest (hkn' : 2*k < n)
    (hminor : minorGcd (jointRows hn E hkn I y z) ≠ 0) (hA : 0 ≤ A) (hC : 0 ≤ C)
    {v : Fin n → ℤ} (hv : v ≠ 0)
    (hmin : ∀ w ∈ (jointRows hn E hkn I y z).mulVecLin.ker, w ≠ 0 → ‖euclidean v‖ ≤ ‖euclidean w‖) :
    intersectionCount hn E b H I A C y z ≤
      (sideConstant (n-2*k) * ((n:ℝ)*C*A) / ‖euclidean v‖)^(n-2*k) :=
  intersectionCount_le_of_minimum hn E hkn b H I A C y z ha hband hH hkn' hminor hA hC
    (zero_lt_one.trans_le (euclidean_ge_one hv)) hmin

end
end MaynardBilinear

namespace MaynardBilinear

open Finset NumberField CMGold MaynardCell MaynardMaximal MaynardTruncated MaynardComparison
open MaynardFrozenSeries MaynardDispersion MaynardIntegralCoordinates MaynardClassOrbit
open scoped Classical nonZeroDivisors

noncomputable section

variable {K : Type} [Field K] [NumberField K] {n k θ M H : ℕ} {a c : ℝ}

def windowWeight (W : Finset (Ideal (𝓞 K))) (w : Ideal (𝓞 K) → ℝ) (I : Ideal (𝓞 K)) : ℝ :=
  if I ∈ W then w I else 0

def bilinear (S T : Finset (Ideal (𝓞 K))) (f g w : Ideal (𝓞 K) → ℝ) : ℝ :=
  ∑ J ∈ S, f J * ∑ D ∈ T, g D * w (D*J)

def modelWeight (K : Type) [Field K] [NumberField K] (n k θ : ℕ) (a c : ℝ) (H : ℕ) :
    Ideal (𝓞 K) → ℝ :=
  windowWeight (window K n a c H)
    (fun _ => singularRatio K n θ (n-k) * (H:ℝ)^(n-k) / (window K n a c H).card)

theorem localized_discrepancy (hn : 0<n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    {b : Fin (n-k) → Fin M} (ha : 0<a) (hac : a<c)
    (hb : MaynardCell.inBand (n:=n) (k:=k) θ b a c) (hH : 0<H) :
    windowWeight (window K n a c H) (discrepancy hn E b a c H) =
      multiplicity hn E b H - modelWeight K n k θ a c H := by
  funext I
  by_cases hi : I ∈ window K n a c H
  · simp only [Pi.sub_apply,modelWeight,windowWeight,hi,ite_true,discrepancy]
  have hzero : (univ.filter (fun u : Fin (n-k) → Fin H => cellIdeal hn E b u = I)) = ∅ := by
    exact filter_eq_empty_iff.mpr fun u _ hu => hi (hu ▸ cellIdeal_mem hn E ha hac hb hH u)
  simp only [Pi.sub_apply,modelWeight,windowWeight,hi,ite_false,MaynardCell.multiplicity,hzero,
    card_empty,Nat.cast_zero,sub_zero]

omit [NumberField K] in
theorem bilinear_split (S T : Finset (Ideal (𝓞 K))) (f g h v w : Ideal (𝓞 K) → ℝ) :
    bilinear S T f g (v-w) =
      bilinear S T f (g-h) v + (bilinear S T f h v - bilinear S T f g w) := by
  unfold bilinear
  simp only [← sum_sub_distrib,← sum_add_distrib,Pi.sub_apply, ← mul_sub,← mul_add]
  apply sum_congr rfl
  intro J _
  congr 1
  exact sum_congr rfl fun D _ => by ring

def bilinearError (hn : 0<n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (b : Fin (n-k) → Fin M)
    (H : ℕ) (a c : ℝ) (S T : Finset (Ideal (𝓞 K))) (f g h : Ideal (𝓞 K) → ℝ) : ℝ :=
  bilinear S T f h (multiplicity hn E b H) - bilinear S T f g (modelWeight K n k θ a c H)

def secondMoment (hn : 0<n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (b : Fin (n-k) → Fin M)
    (H : ℕ) (I : (Ideal (𝓞 K))⁰) (A C : ℝ) (T : Finset (Ideal (𝓞 K))) (g : Ideal (𝓞 K) → ℝ) :=
  let Y := insideBall hn E I A C H
  ∑ y ∈ Y, ∑ z ∈ Y, weight I T g y * weight I T g z * intersectionCount hn E b H I A C y z

theorem coordinateBall_bound (hn : 0<n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (I : (Ideal (𝓞 K))⁰) (B : ℝ) :
    (coordinateBall hn E I B).card ≤ (2*⌊B⌋₊+1)^n := by
  let R := Fintype.piFinset (fun _ : Fin n => Icc (-(⌊B⌋₊:ℤ)) (⌊B⌋₊:ℤ))
  let F (x : ↥I.val) := coordinates hn E x.val
  have hi : Function.Injective F := fun _ _ h => Subtype.ext (coordinates_injective hn E h)
  have hc : (Icc (-(⌊B⌋₊:ℤ)) (⌊B⌋₊:ℤ)).card = 2*⌊B⌋₊+1 := by rw [Int.card_Icc]; omega
  calc
    _ ≤ R.card := by
      apply card_le_card_of_injOn F _ hi.injOn
      intro x hx
      apply Fintype.mem_piFinset.mpr
      intro i
      have hz := (mem_coordinateBall hn E I B x).mp hx i
      have hs : ((F x i).natAbs : ℝ) ≤ B := by
        rw [Nat.cast_natAbs,Int.cast_abs]
        exact hz
      have h := Nat.le_floor hs
      rw [mem_Icc]
      omega
    _ = _ := by simp [R,Fintype.card_piFinset,hc]

theorem secondMoment_nonneg (hn : 0<n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (b : Fin (n-k) → Fin M) (H : ℕ) (I : (Ideal (𝓞 K))⁰) (A C : ℝ)
    (T : Finset (Ideal (𝓞 K))) (g : Ideal (𝓞 K) → ℝ) :
    0 ≤ secondMoment hn E b H I A C T g := by
  let p := fun (x : ↥(MaynardIdealLift.paired I).val) (y : ↥I.val) => meets hn E b H I x.val y
  have h := second_moment (outsideBall hn E I A C) (insideBall hn E I A C H) p (weight I T g)
  exact (sum_nonneg fun _ _ => sq_nonneg _).trans_eq h

theorem block_comparison (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (M : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (I : (Ideal (𝓞 K))⁰) (A : ℝ), 0 < A →
      ∀ (k H : ℕ), 0 < H → ∀ (b : Fin (n-k) → Fin M) (a c : ℝ), 0<a → a<c →
      MaynardCell.inBand (n:=n) (k:=k) θ b a c →
      ∀ (S T : Finset (Ideal (𝓞 K))) (f g h : Ideal (𝓞 K) → ℝ),
        (∀ J ∈ S, J ≠ 0 ∧ idealClass J = ClassGroup.mk0 I ∧ A ≤ rowSize I J ∧
          rowSize I J ≤ 2*A ∧ |f J| ≤ 1) →
        (∀ D ∈ T, D ≠ 0) →
        |bilinear S T f g (windowWeight (window K n a c H) (discrepancy hn E b a c H))| ≤
          |bilinearError hn E b H a c S T f g h| +
          Real.sqrt ((S.card:ℝ) * secondMoment hn E b H I A C T (g-h)) := by
  obtain ⟨C,hC,hd⟩ := dispersion hn E M
  refine ⟨C,hC,?_⟩
  intro I A hA k H hH b a c ha hac hb S T f g h hS hT
  rw [localized_discrepancy hn E ha hac hb hH,bilinear_split S T f g h, add_comm]
  refine (abs_add_le ..).trans (add_le_add le_rfl ?_)
  apply Real.le_sqrt_of_sq_le
  exact hd I A hA k H b S T f (g-h) hS hT

end
end MaynardBilinear

namespace MaynardBilinear

open NumberField CMGold MaynardClassOrbit MaynardIdealLift Finset
open scoped Classical nonZeroDivisors

noncomputable section

variable {K : Type} [Field K] [NumberField K] {Y i : ℕ}
variable {S : Finset (Ideal (𝓞 K))} {C : ClassGroup (𝓞 K)} {J : Ideal (𝓞 K)}

def rowPart (S : Finset (Ideal (𝓞 K))) (C : ClassGroup (𝓞 K)) (i : ℕ) :
    Finset (Ideal (𝓞 K)) :=
  S.filter fun J => idealClass J = C ∧
    (2:ℝ)^i ≤ rowSize (representative K C) J ∧ rowSize (representative K C) J < 2^(i+1)

theorem mem_rowPart :
    J ∈ rowPart S C i ↔ J ∈ S ∧ idealClass J = C ∧
      (2:ℝ)^i ≤ rowSize (representative K C) J ∧ rowSize (representative K C) J < 2^(i+1) :=
  mem_filter

theorem rowPart_subset (S : Finset (Ideal (𝓞 K))) (C : ClassGroup (𝓞 K)) (i : ℕ) :
    rowPart S C i ⊆ S := filter_subset _ _

theorem rowPart_bounds (hS : S ⊆ idealBall K Y) (hJ : J ∈ rowPart S C i) :
    J ≠ 0 ∧ idealClass J = ClassGroup.mk0 (representative K C) ∧
    (2:ℝ)^i ≤ rowSize (representative K C) J ∧ rowSize (representative K C) J ≤ 2*2^i := by
  obtain ⟨hm,hc,hl,hu⟩ := mem_rowPart.mp hJ
  rw [pow_succ'] at hu
  exact ⟨(mem_idealBall.mp (hS hm)).1,hc.trans (mk_representative C).symm,hl,hu.le⟩

private def rowFactor (K : Type) [Field K] [NumberField K] : ℕ :=
  1 + ∑ C : ClassGroup (𝓞 K), (paired (representative K C)).val.absNorm

def rowDepth (K : Type) [Field K] [NumberField K] (Y : ℕ) : ℕ :=
  Nat.log 2 ((Y+2)*rowFactor K) + 1

theorem rowDepth_pos (K : Type) [Field K] [NumberField K] (Y : ℕ) : 0 < rowDepth K Y :=
  Nat.succ_pos _

theorem rowDepth_bound (K : Type) [Field K] [NumberField K] :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ Y : ℕ, (rowDepth K Y:ℝ) ≤ L * (1 + Real.log ((Y:ℝ)+2)) := by
  let P := (rowFactor K:ℝ)
  have hP : 1 ≤ P := by
    unfold P rowFactor
    rw [Nat.cast_add,Nat.cast_one]
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hp := zero_lt_one.trans_le hP
  have hlogP := Real.log_nonneg hP
  have hlog2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  refine ⟨1 + (1 + Real.log P) / Real.log 2,le_add_of_nonneg_right (by positivity),?_⟩
  intro Y
  let z := (Y:ℝ)+2
  have hz : 1 ≤ z := by unfold z; linarith [Nat.cast_nonneg (α:=ℝ) Y]
  have hz0 := zero_lt_one.trans_le hz
  have hlogz := Real.log_nonneg hz
  have hbase : (Nat.log 2 ((Y+2)*rowFactor K) : ℝ) ≤
      (Real.log z + Real.log P) / Real.log 2 := by
    have h := Real.natLog_le_logb ((Y+2)*rowFactor K) 2
    rw [Real.logb,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at h
    exact h.trans_eq (by rw [Real.log_mul hz0.ne' hp.ne'])
  rw [rowDepth,Nat.cast_add,Nat.cast_one]
  apply (add_le_add_left hbase 1).trans
  change _ ≤ (1 + (1 + Real.log P) / Real.log 2) * (1 + Real.log z)
  have hnn : 0 ≤ 1 / Real.log 2 + Real.log z + Real.log P * Real.log z / Real.log 2 := by positivity
  exact (le_add_of_nonneg_right hnn).trans_eq (by ring)

def rowIndex (I : (Ideal (𝓞 K))⁰) (J : Ideal (𝓞 K)) : ℕ :=
  Nat.log 2 ⌊rowSize I J⌋₊

theorem rowSize_bounds (I : (Ideal (𝓞 K))⁰) (hJ : J ≠ 0) :
    1 ≤ rowSize I J ∧ rowSize I J ≤ ((J * (paired I).val).absNorm:ℝ) := by
  have h : (1:ℝ) ≤ (J * (paired I).val).absNorm := by
    exact_mod_cast CMGold.absNorm_pos (mul_ne_zero hJ (nonZeroDivisors.coe_ne_zero (paired I)))
  have hdeg : (1:ℝ) ≤ deg K := by exact_mod_cast deg_pos K
  have hdeg' := zero_lt_one.trans_le hdeg
  exact ⟨Real.one_le_rpow h (by positivity),Real.rpow_le_self_of_one_le h ((div_le_one hdeg').mpr hdeg)⟩

theorem rowIndex_eq_iff (I : (Ideal (𝓞 K))⁰) (hJ : J ≠ 0) :
    rowIndex I J = i ↔ (2:ℝ)^i ≤ rowSize I J ∧ rowSize I J < 2^(i+1) := by
  have hj := (rowSize_bounds I hJ).1
  have hj' := zero_le_one.trans hj
  have hx := (Nat.floor_pos.mpr hj).ne'
  have hlo : 2^i ≤ ⌊rowSize I J⌋₊ ↔ (2:ℝ)^i ≤ rowSize I J := by
    rw [Nat.le_floor_iff hj',Nat.cast_pow,Nat.cast_ofNat]
  have hhi : ⌊rowSize I J⌋₊ < 2^(i+1) ↔ rowSize I J < (2:ℝ)^(i+1) := by
    rw [Nat.floor_lt hj',Nat.cast_pow,Nat.cast_ofNat]
  rw [rowIndex,← hlo,← hhi]
  constructor
  · rintro rfl
    exact ⟨Nat.pow_log_le_self _ hx,Nat.lt_pow_succ_log_self (by decide) _⟩
  exact fun h => Nat.log_eq_of_pow_le_of_lt_pow h.1 h.2

theorem rowIndex_lt (C : ClassGroup (𝓞 K)) (hJ : J ∈ idealBall K Y) :
    rowIndex (representative K C) J < rowDepth K Y := by
  obtain ⟨hn,hY⟩ := mem_idealBall.mp hJ
  have hI : (paired (representative K C)).val.absNorm ≤ rowFactor K := by
    unfold rowFactor
    apply le_trans _ (Nat.le_add_left _ _)
    exact single_le_sum (f:=fun c => (paired (representative K c)).val.absNorm)
      (fun _ _ => Nat.zero_le _) (mem_univ C)
  obtain ⟨hlo,hhi⟩ := rowSize_bounds (representative K C) hn
  unfold rowIndex rowDepth
  apply Nat.lt_succ_of_le
  apply Nat.log_mono_right
  apply Nat.cast_le (α:=ℝ) |>.mp
  refine (Nat.floor_le (zero_le_one.trans hlo)).trans (hhi.trans ?_)
  rw [map_mul]
  exact Nat.cast_le.mpr (Nat.mul_le_mul (hY.trans (Nat.le_add_right _ _)) hI)

theorem row_partition (S : Finset (Ideal (𝓞 K))) {Y : ℕ} (hS : S ⊆ idealBall K Y)
    {V : Type*} [AddCommMonoid V] (F : Ideal (𝓞 K) → V) :
    (∑ J ∈ S, F J) =
      ∑ C : ClassGroup (𝓞 K), ∑ i ∈ range (rowDepth K Y), ∑ J ∈ rowPart S C i, F J := by
  classical
  rw [← sum_fiberwise S idealClass F]
  apply sum_congr rfl
  intro C _
  let U := S.filter (fun J => idealClass J = C)
  let I := representative K C
  have hi (J : Ideal (𝓞 K)) (hJ : J ∈ U) : rowIndex I J ∈ range (rowDepth K Y) :=
    mem_range.mpr (rowIndex_lt C (hS (mem_filter.mp hJ).1))
  rw [← sum_fiberwise_of_maps_to hi F]
  apply sum_congr rfl
  intro i _
  apply sum_congr _ (fun _ _ => rfl)
  ext J
  simp only [U,mem_filter,mem_rowPart]
  by_cases hJ : J ∈ S
  · rw [rowIndex_eq_iff I (mem_idealBall.mp (hS hJ)).1,and_assoc]
  · simp [hJ]

end
end MaynardBilinear

namespace MaynardBilinear

open Finset NumberField CMGold MaynardOrderPartition
open scoped Classical

noncomputable section

variable {K : Type} [Field K]

def firstPosition (S T U : Finset (Ideal (𝓞 K))) (r : Ideal (𝓞 K) → ℕ) (D : Ideal (𝓞 K)) :=
  ((S ∪ T).filter fun I => first U r I < first U r D).card

def depth (S T : Finset (Ideal (𝓞 K))) := Nat.log 2 (S ∪ T).card + 1

theorem position_lt (S T U : Finset (Ideal (𝓞 K))) (r : Ideal (𝓞 K) → ℕ) (D : Ideal (𝓞 K)) :
    firstPosition S T U r D < 2^depth S T :=
  (card_le_card (filter_subset ..)).trans_lt (Nat.lt_pow_succ_log_self (by decide : 1<2) _)

theorem position_le_iff (S T U : Finset (Ideal (𝓞 K))) (r : Ideal (𝓞 K) → ℕ)
    (D : Ideal (𝓞 K)) {J : Ideal (𝓞 K)} (hJ : J ∈ S) :
    firstPosition S T U r D ≤ firstPosition S T U r J ↔ first U r D ≤ first U r J := by
  constructor
  · intro h
    by_contra! hgt
    apply h.not_gt
    apply card_lt_card
    refine ⟨fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.trans hgt⟩,?_⟩
    intro hsub
    have hj := hsub (mem_filter.mpr ⟨mem_union_left T hJ,hgt⟩)
    exact (lt_irrefl _) (mem_filter.mp hj).2
  · intro h
    exact card_le_card (fun _ hm => mem_filter.mpr
      ⟨(mem_filter.mp hm).1,(mem_filter.mp hm).2.trans_le h⟩)

def columnSet (S T U : Finset (Ideal (𝓞 K))) (r : Ideal (𝓞 K) → ℕ) (i j : ℕ) :=
  T.filter fun D => firstPosition S T U r D ∈ left i j

def rowSet (S T U : Finset (Ideal (𝓞 K))) (r : Ideal (𝓞 K) → ℕ) (i j : ℕ) :=
  S.filter fun J => firstPosition S T U r J ∈ right i j

theorem ordered_partition (W S T U : Finset (Ideal (𝓞 K))) (r : Ideal (𝓞 K) → ℕ)
    (g w : Ideal (𝓞 K) → ℝ) :
    orderedSum W S T U r g w =
      ∑ i ∈ range (depth S T+1), ∑ j ∈ blocks (depth S T) i,
        bilinear (rowSet S T U r i j) (columnSet S T U r i j)
          (fun _ => 1) g (windowWeight W w) := by
  let p := firstPosition S T U r
  let F := fun D J => g D * windowWeight W w (D*J)
  have h := order_sum T S F (depth S T) p p
    (fun D _ => position_lt _ _ _ _ D) (fun J _ => position_lt _ _ _ _ J)
  refine Eq.trans ?_ (h.trans ?_)
  · apply sum_congr rfl
    intro D _
    rw [sum_filter,sum_filter]
    apply sum_congr rfl
    intro J hJ
    unfold F windowWeight p
    by_cases hle : first U r D ≤ first U r J
    · rw [ite_eq_left ((position_le_iff _ _ _ _ _ hJ).mpr hle)]
      by_cases hmem : D*J ∈ W
      · rw [ite_eq_left ⟨hmem,hle⟩,ite_eq_left hmem]
      · rw [ite_eq_right (fun h => hmem h.1),ite_eq_right hmem,mul_zero]
    · rw [ite_eq_right (fun h => hle h.2),ite_eq_right (mt (position_le_iff _ _ _ _ _ hJ).mp hle)]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [sum_comm,bilinear]
  simp only [one_mul]
  rfl

theorem ordered_partition_abs (W S T U : Finset (Ideal (𝓞 K))) (r : Ideal (𝓞 K) → ℕ)
    (g w : Ideal (𝓞 K) → ℝ) :
    |orderedSum W S T U r g w| ≤
      ∑ i ∈ range (depth S T+1), ∑ j ∈ blocks (depth S T) i,
        |bilinear (rowSet S T U r i j) (columnSet S T U r i j)
          (fun _ => 1) g (windowWeight W w)| := by
  rw [ordered_partition]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs ..)

theorem weighted_partition_le {α : Type*} (A : Finset α) (p : α → ℕ)
    (i d : ℕ) (w : α → ℝ) (hw : ∀ a ∈ A, 0 ≤ w a) :
    (∑ j ∈ blocks d i, ∑ a ∈ A with p a ∈ left i j, w a) ≤ ∑ a ∈ A, w a := by
  let F := fun j => A.filter fun a => p a ∈ left i j
  have hdis : Set.PairwiseDisjoint (↑(blocks d i) : Set ℕ) F := by
    exact fun _ _ _ _ h => left_filter_disjoint i h A p
  rw [← sum_biUnion hdis]
  exact sum_le_sum_of_subset_of_nonneg (biUnion_subset.mpr fun _ _ => filter_subset ..)
    fun a ha _ => hw a ha

end
end MaynardBilinear

namespace MaynardBilinear

open Finset NumberField CMGold MaynardOrderPartition MaynardCell MaynardMaximal MaynardComparison
open MaynardClassOrbit
open scoped Classical nonZeroDivisors

noncomputable section

variable {K : Type} [Field K] [NumberField K] {n k θ M H Y : ℕ} {a c : ℝ}

theorem enlarge_columns {W : Finset (Ideal (𝓞 K))} (hW : W ⊆ idealBall K Y)
    (S T : Finset (Ideal (𝓞 K))) (f g w : Ideal (𝓞 K) → ℝ) :
    bilinear S T f g (windowWeight W w) =
      bilinear S (idealBall K Y) f (windowWeight T g) (windowWeight W w) := by
  apply sum_congr rfl
  intro J _
  apply congrArg (f J * ·)
  rw [← sum_filter_of_ne (s:=T) (p:=fun D => D ∈ idealBall K Y)]
  · rw [show T.filter (fun D => D ∈ idealBall K Y) =
        (idealBall K Y).filter (fun D => D ∈ T) by ext; simp [and_comm],sum_filter]
    apply sum_congr rfl
    intro D _
    simp only [windowWeight,ite_mul,zero_mul]
  · intro D _ h
    have hmem : D*J ∈ W := by
      by_contra he
      exact h (by simp [windowWeight,he])
    exact cofactor_mem (by rw [mul_comm]; exact hW hmem)

theorem row_partition_bound (S : Finset (Ideal (𝓞 K))) (hS : S ⊆ idealBall K Y)
    (T : Finset (Ideal (𝓞 K))) (g w : Ideal (𝓞 K) → ℝ) :
    |bilinear S T (fun _ => 1) g w| ≤
      ∑ C : ClassGroup (𝓞 K), ∑ i ∈ range (rowDepth K Y),
        |bilinear (rowPart S C i) T (fun _ => 1) g w| := by
  unfold bilinear
  rw [row_partition S hS]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs ..)

theorem disjoint_rows (S T U : Finset (Ideal (𝓞 K))) (r : Ideal (𝓞 K) → ℕ)
    (i : ℕ) (C : ClassGroup (𝓞 K)) (t : ℕ) :
    (∑ j ∈ blocks (depth S T) i, (rowPart (rowSet S T U r i j) C t).card) ≤
      (rowPart S C t).card := by
  let R := fun j => rowPart (rowSet S T U r i j) C t
  have hdis : Set.PairwiseDisjoint (↑(blocks (depth S T) i) : Set ℕ) R := by
    intro j _ j' _ hne
    exact Disjoint.mono (rowPart_subset _ _ _) (rowPart_subset _ _ _)
      (right_filter_disjoint i hne S (firstPosition S T U r))
  rw [← card_biUnion hdis]
  refine card_le_card (biUnion_subset.mpr fun j _ => ?_)
  intro J hJ
  obtain ⟨hm,hh⟩ := mem_rowPart.mp hJ
  exact mem_rowPart.mpr ⟨(mem_filter.mp hm).1,hh⟩

private theorem collect {α : Type*} (P : Finset α) (v e m : α → ℝ) (d : α → ℕ)
    {N : ℕ} (h : ∀ j ∈ P, |v j| ≤ |e j| + Real.sqrt ((d j:ℝ)*m j))
    (hn : ∑ j ∈ P, d j ≤ N) (hm : ∀ j, 0 ≤ m j) :
    ∑ j ∈ P, |v j| ≤ ∑ j ∈ P, |e j| + Real.sqrt ((N:ℝ) * ∑ j ∈ P, m j) := by
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib]
  apply add_le_add_right
  simp_rw [Real.sqrt_mul (Nat.cast_nonneg (d _))]
  refine (Real.sum_sqrt_mul_sqrt_le P (fun j => Nat.cast_nonneg (d j)) hm).trans ?_
  rw [←Nat.cast_sum, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn)
    (sum_nonneg fun j _ => hm j))

def rowCost (hn : 0<n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (b : Fin (n-k) → Fin M) (H Y : ℕ)
    (a c C : ℝ) (S T U : Finset (Ideal (𝓞 K))) (r : Ideal (𝓞 K) → ℕ)
    (g : Ideal (𝓞 K) → ℝ) (i : ℕ) (D : ClassGroup (𝓞 K)) (t : ℕ)
    (h : ℕ → Ideal (𝓞 K) → ℝ) : ℝ :=
  let I := representative K D
  let B := idealBall K Y
  let V := fun j => rowPart (rowSet S T U r i j) D t
  let q := fun j => windowWeight (columnSet S T U r i j) g
  let P := blocks (depth S T) i
  (∑ j ∈ P, |bilinearError hn E b H a c (V j) B (fun _ => 1) (q j) (h j)|) +
    Real.sqrt (((rowPart S D t).card:ℝ) *
      (∑ j ∈ P, secondMoment hn E b H I (2^t) C B (q j - h j)))

abbrev Approximation (K : Type) [Field K] [NumberField K] :=
  ℕ → ClassGroup (𝓞 K) → ℕ → ℕ → Ideal (𝓞 K) → ℝ

def totalCost (hn : 0<n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (b : Fin (n-k) → Fin M) (H Y : ℕ)
    (a c C : ℝ) (S T U : Finset (Ideal (𝓞 K))) (r : Ideal (𝓞 K) → ℕ)
    (g : Ideal (𝓞 K) → ℝ) (h : Approximation K) : ℝ :=
  ∑ i ∈ range (depth S T+1), ∑ D : ClassGroup (𝓞 K), ∑ t ∈ range (rowDepth K Y),
    rowCost hn E b H Y a c C S T U r g i D t (h i D t)

theorem ordered_dispersion (hn : 0<n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (M : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k H : ℕ, 0<H → ∀ (b : Fin (n-k) → Fin M) (a c : ℝ),
      0<a → a<c → MaynardCell.inBand (n:=n) (k:=k) θ b a c →
      ∀ (S T U : Finset (Ideal (𝓞 K))) (r : Ideal (𝓞 K) → ℕ) (g : Ideal (𝓞 K) → ℝ)
        (h : Approximation K),
      let Y := ⌊c*(H:ℝ)^n⌋₊
      S ⊆ idealBall K Y →
      |orderedSum (window K n a c H) S T U r g (discrepancy hn E b a c H)| ≤
        totalCost hn E b H Y a c C S T U r g h := by
  obtain ⟨C,hC,hbnd⟩ := block_comparison hn E M
  refine ⟨C,hC,?_⟩
  intro k H hH b a c ha hac hb S T U r g h Y hS
  let W := window K n a c H
  let w := discrepancy hn E b a c H
  have hW : W ⊆ idealBall K Y := sdiff_subset
  refine (ordered_partition_abs W S T U r g w).trans ?_
  apply sum_le_sum
  intro i _
  let P := blocks (depth S T) i
  let V := fun j => rowSet S T U r i j
  let B := idealBall K Y
  let q := fun j => windowWeight (columnSet S T U r i j) g
  have hv (j) : V j ⊆ idealBall K Y := (filter_subset ..).trans hS
  let v := fun j D t => bilinear (rowPart (V j) D t) B (fun _ => 1) (q j) (windowWeight W w)
  have he (j) : |bilinear (V j) (columnSet S T U r i j) (fun _ => 1) g (windowWeight W w)| ≤
      ∑ D : ClassGroup (𝓞 K), ∑ t ∈ range (rowDepth K Y), |v j D t| := by
    rw [enlarge_columns hW]
    exact row_partition_bound (V j) (hv j) B _ _
  refine (sum_le_sum (s:=P) (fun j _ => he j)).trans ?_
  rw [sum_comm]
  apply sum_le_sum
  intro D _
  rw [sum_comm]
  apply sum_le_sum
  intro t _
  let I := representative K D
  let e := fun j => bilinearError hn E b H a c (rowPart (V j) D t) B (fun _ => 1) (q j) (h i D t j)
  let m := fun j => secondMoment hn E b H I (2^t) C B (q j - h i D t j)
  refine collect P (fun j => v j D t) e m (fun j => (rowPart (V j) D t).card)
    ?_ (disjoint_rows S T U r i D t) (fun j => secondMoment_nonneg ..)
  intro j _
  apply hbnd I (2^t) (by positivity) k H hH b a c ha hac hb
    (rowPart (V j) D t) B (fun _ => 1) (q j) (h i D t j)
  · intro J hJ
    obtain ⟨h0,hc,hl,hu⟩ := rowPart_bounds (hv j) hJ
    exact ⟨h0,hc,hl,hu,by simp⟩
  · exact fun _ hd => (mem_idealBall.mp hd).1

end
end MaynardBilinear
