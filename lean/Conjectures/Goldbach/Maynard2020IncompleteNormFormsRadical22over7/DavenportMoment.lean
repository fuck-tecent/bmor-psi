import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.KernelSeparation
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.ColumnScales
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.AdjugateDirections

/- Adapted for the range 3*k < n from Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.DavenportMoment (goldbach-proofs, commit 2089407, Apache-2.0). -/

namespace MaynardBilinear

open Finset Module NumberField MaynardLattice MaynardLatticeTile MaynardKernelBoundary
open MaynardReducedBasis MaynardReducedKernel MaynardDoubleKernel MaynardMinorIndex
open MaynardMaximal MaynardIntegralCoordinates MaynardKernelReduction
open scoped Classical nonZeroDivisors

noncomputable section

variable {n k m Q : ℕ} {T V : ℝ}

private def shortConstant (n k m Q : ℕ) : ℝ :=
  2 * ((n+(n-k)+(n-k):ℕ):ℝ) * slabConstant m * ((Q:ℝ)*m) *
    reductionConstant m * (1+(Q:ℝ)*m)^(m-1)

private theorem shortConstant_nonneg (n k m Q : ℕ) : 0 ≤ shortConstant n k m Q := by
  have hs := slabConstant_nonneg m
  have hr := zero_le_one.trans (reductionConstant_ge_one m)
  unfold shortConstant
  positivity

private def basicConstant (n k m Q : ℕ) : ℝ :=
  shortConstant n k m Q + (sideConstant m)^m + slabConstant m * reductionConstant m

private theorem basicConstant_pos (n k m Q : ℕ) : 0 < basicConstant n k m Q := by
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_nonneg_of_pos (shortConstant_nonneg ..) (pow_pos (sideConstant_pos _) _))
    (mul_nonneg (slabConstant_nonneg _) (zero_le_one.trans (reductionConstant_ge_one _)))

def davenportConstant (n k Q : ℕ) (C : ℝ) : ℝ :=
  basicConstant n k (n-2*k) Q * (1 + ((n:ℝ)*|C|)^(n-2*k-1))

theorem davenportConstant_pos (n k Q : ℕ) (C : ℝ) : 0 < davenportConstant n k Q C :=
  mul_pos (basicConstant_pos ..) (by positivity)

section Basis

variable {ι ν : Type*} [Fintype ι] {M : Matrix ν ι ℤ}
    {β : Basis (Fin m) ℤ M.mulVecLin.ker}

private theorem length_lower (hβ : IsReduced β) (hV : 0 < V)
    (hmin : ∀ i, V ≤ basisLength β i) (j : Fin m) :
    basisLength β j * V^(m-1) ≤ reductionConstant m * kernelCovolume M β := by
  have hpow : V^(m-1) = ∏ _i ∈ univ.erase j, V := by
    rw [prod_const,card_erase_of_mem (mem_univ j),card_univ,Fintype.card_fin]
  rw [hpow]
  apply le_trans _ hβ.product_le
  rw [←mul_prod_erase univ _ (mem_univ j)]
  exact mul_le_mul_of_nonneg_left
    (prod_le_prod₀ (fun _ _ => hV.le) (fun i _ => hmin i)) (basisLength_pos β j).le

private theorem width_large (hβ : IsReduced β) (hV : 0 < V)
    (hmin : ∀ i, V ≤ basisLength β i) (Q : ℕ) :
    width β Q * V^(m-1) ≤ ((Q:ℝ)*m) * reductionConstant m * kernelCovolume M β := by
  unfold width
  rw [mul_assoc,Finset.sum_mul]
  calc
    _ ≤ (Q:ℝ) * ∑ _i : Fin m, reductionConstant m * kernelCovolume M β :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => length_lower hβ hV hmin i)) (Nat.cast_nonneg _)
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

private theorem short_error (n k Q : ℕ) (hβ : IsReduced β) (hT : 0 ≤ T) (hV : 0 < V)
    (hmin : ∀ i, V ≤ basisLength β i) (hshort : ∀ i, basisLength β i ≤ T) :
    regionError n k m T (width β Q) / kernelCovolume M β ≤
      shortConstant n k m Q * (T/V)^(m-1) := by
  let w := width β Q
  let d := kernelCovolume M β
  let F := 2 * ((n+(n-k)+(n-k):ℕ):ℝ) * slabConstant m
  have hd : 0 < d := MaynardLatticeTile.covolume_pos β
  have hw : 0 ≤ w := width_nonneg β _
  have hf : 0 ≤ F := mul_nonneg (by positivity) (slabConstant_nonneg _)
  have hu : T + w ≤ (1+(Q:ℝ)*m)*T := by
    rw [add_mul,one_mul]
    apply add_le_add le_rfl
    have hsum := sum_le_card_nsmul univ (basisLength β) T (fun i _ => hshort i)
    rw [card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
  have hprod := width_large hβ hV hmin Q
  apply (div_le_iff₀ hd).mpr
  rw [div_pow,←mul_div_assoc,div_mul_eq_mul_div]
  apply (le_div_iff₀ (pow_pos hV (m-1))).mpr
  calc
    _ = F*(w*V^(m-1)) * (T+w)^(m-1) := by unfold F w regionError; ring
    _ ≤ F*(((Q:ℝ)*m)*reductionConstant m*d) * ((1+(Q:ℝ)*m)*T)^(m-1) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hprod hf)
        (pow_le_pow_left₀ (add_nonneg hT hw) hu _) (by positivity)
        (by have := zero_le_one.trans (reductionConstant_ge_one m); positivity)
    _ = _ := by unfold shortConstant F d; rw [mul_pow]; ring

private theorem long_main (hβ : IsReduced β) (hT : 0 ≤ T) (hV : 0 < V)
    (hmin : ∀ i, V ≤ basisLength β i) (j : Fin m) (hj : T ≤ basisLength β j) :
    slabConstant m * T^m / kernelCovolume M β ≤
      slabConstant m * reductionConstant m * (T/V)^(m-1) := by
  have hd := MaynardLatticeTile.covolume_pos β
  have hprod := (mul_le_mul_of_nonneg_right hj (pow_nonneg hV.le (m-1))).trans
    (length_lower hβ hV hmin j)
  have hm : 1 ≤ m := Nat.zero_lt_of_lt j.isLt
  have hp : T^m = T*T^(m-1) := by rw [←pow_succ',Nat.sub_add_cancel hm]
  rw [div_pow,←mul_div_assoc,div_le_div_iff₀ hd (pow_pos hV _),hp]
  calc
    _ = (slabConstant m*T^(m-1)) * (T * V^(m-1)) := by ring
    _ ≤ (slabConstant m*T^(m-1)) * (reductionConstant m * kernelCovolume M β) :=
      mul_le_mul_of_nonneg_left hprod (mul_nonneg (slabConstant_nonneg _) (pow_nonneg hT _))
    _ = _ := by ring

private theorem long_count (hβ : IsReduced β) (hT : 0≤T) (hV : 0<V)
    (hmin : ∀ i, V ≤ basisLength β i) (j : Fin m) (hj : T ≤ basisLength β j) :
    ((points M T).card:ℝ) ≤ (sideConstant m)^m * (1+(T/V)^(m-1)) := by
  let f := fun i => 1 + 2*reductionConstant m*T/basisLength β i
  let G := 2*reductionConstant m
  let Y := max 1 (T/V)
  have hG : 0 ≤ G := mul_nonneg zero_le_two (zero_le_one.trans (reductionConstant_ge_one _))
  have hlen := basisLength_pos β
  have hF (i) : 0 ≤ f i := by
    change 0 ≤ 1 + G*T/basisLength β i
    have := hlen i
    positivity
  have hY : 1 ≤ Y := le_max_left ..
  have hfj : f j ≤ sideConstant m := by
    change 1 + G*T/basisLength β j ≤ 1+G
    rw [mul_div_assoc]
    exact add_le_add le_rfl (mul_le_of_le_one_right hG ((div_le_one (hlen j)).mpr hj))
  have hfi (i) : f i ≤ sideConstant m * Y := by
    change 1 + G*T/basisLength β i ≤ (1+G)*Y
    rw [add_mul,one_mul,mul_div_assoc]
    exact add_le_add hY (mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_left hT hV (hmin i)).trans (le_max_right ..)) hG)
  have hpow : Y^(m-1) ≤ 1+(T/V)^(m-1) := by
    unfold Y
    rcases le_total 1 (T/V) with h|h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left zero_le_one
    · rw [max_eq_left h,one_pow]; exact le_add_of_nonneg_right (by positivity)
  apply (points_card_product hβ hT).trans
  calc
    _ = f j * ∏ i ∈ univ.erase j, f i := (mul_prod_erase univ f (mem_univ j)).symm
    _ ≤ sideConstant m * ∏ _i ∈ univ.erase j, (sideConstant m * Y) :=
      mul_le_mul hfj (prod_le_prod₀ (fun i _ => hF i) (fun i _ => hfi i))
        (prod_nonneg fun i _ => hF i) (sideConstant_pos _).le
    _ = sideConstant m ^ m * Y^(m-1) := by
      rw [prod_const,card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin,mul_pow,
        ←mul_assoc,←pow_succ', Nat.sub_add_cancel (Nat.zero_lt_of_lt j.isLt)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (pow_nonneg (sideConstant_pos _).le _)

private theorem lattice_error (n k Q : ℕ) (hβ : IsReduced β) (hT : 0≤T) (hV : 0<V)
    (hmin : ∀ i, V ≤ basisLength β i) (N W : ℝ)
    (hn : 0 ≤ N) (hcount : N ≤ ((points M T).card:ℝ))
    (hw : 0 ≤ W) (hmain : W ≤ slabConstant m * T^m / kernelCovolume M β)
    (herr : |N-W| ≤ regionError n k m T (width β Q) / kernelCovolume M β) :
    |N-W| ≤ basicConstant n k m Q * (1+(T/V)^(m-1)) := by
  let D := basicConstant n k m Q
  have hs := shortConstant_nonneg n k m Q
  have hp := pow_nonneg (sideConstant_pos m).le m
  have hr : 0 ≤ slabConstant m * reductionConstant m :=
    mul_nonneg (slabConstant_nonneg _) (zero_le_one.trans (reductionConstant_ge_one _))
  have hd : 0 < D := basicConstant_pos ..
  have hpow : 0 ≤ (T/V)^(m-1) := by positivity
  by_cases hshort : ∀ i, basisLength β i ≤ T
  · apply (herr.trans (short_error n k Q hβ hT hV hmin hshort)).trans
    have h : shortConstant n k m Q ≤ D :=
      (le_add_of_nonneg_right hp).trans (le_add_of_nonneg_right hr)
    exact mul_le_mul h (le_add_of_nonneg_left zero_le_one) hpow hd.le
  · push Not at hshort
    obtain ⟨j,hj⟩ := hshort
    apply abs_sub_le_iff.mpr
    constructor
    · have h : sideConstant m ^ m ≤ D :=
        (le_add_of_nonneg_left hs).trans (le_add_of_nonneg_right hr)
      exact (sub_le_self _ hw).trans ((hcount.trans (long_count hβ hT hV hmin j hj.le)).trans
        (mul_le_mul_of_nonneg_right h (add_nonneg zero_le_one hpow)))
    · have h : slabConstant m * reductionConstant m ≤ D := le_add_of_nonneg_left (add_nonneg hs hp)
      exact (sub_le_self _ hn).trans ((hmain.trans (long_main hβ hT hV hmin j hj.le)).trans
        (mul_le_mul h (le_add_of_nonneg_left zero_le_one) hpow hd.le))

end Basis

section Actual

variable {K : Type} [Field K] [NumberField K] {θ M : ℕ}
    (hn : 0<n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (hkn : k ≤ n)
    (b : Fin (n-k) → Fin M) (H : ℕ) (I : (Ideal (𝓞 K))⁰) (A C : ℝ) (y z : ↥I.val)

def separatedMain : ℝ :=
  let Q := kernelModulus hn E I
  let g := minorGcd (jointRows hn E hkn I y z)
  let Y := coordinates hn E y.val
  let Z := coordinates hn E z.val
  arithmeticFactor hn E hkn I g (castVector (Q*g) Y) (castVector (Q*g) Z) *
    archFactor hkn θ b H Q A C (fun i => (Y i:ℝ)) (fun i => (Z i:ℝ))

theorem separatedMain_eq (β : Basis (Fin (n-2*k)) ℤ (jointRows hn E hkn I y z).mulVecLin.ker)
    (hg : minorGcd (jointRows hn E hkn I y z) ≠ 0) :
    separatedMain hn E hkn b H I A C y z =
      ((jointLabels hn E hkn I y z).card:ℝ)/(kernelModulus hn E I:ℝ)^(n-2*k) *
        MeasureTheory.volume.real (sectionRegion hn E hkn b H I A C y z β) /
          kernelCovolume (jointRows hn E hkn I y z) β := by
  unfold separatedMain
  dsimp only [arithmeticFactor,archFactor]
  rw [←jointLabels_eq_residueLabels hn E hkn I y z (Nat.pos_of_ne_zero hg) (dvd_refl _),
    sectionVolume_eq hn E hkn b H I A C y z β,gramDenominator_eq hkn θ _ _ hg β]
  have hg' : (minorGcd (jointRows hn E hkn I y z):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg
  have hQ := kernelModulus_pos hn E I
  have hd := MaynardLatticeTile.covolume_pos β
  unfold jointRows at *
  field_simp

theorem separatedMain_bounds (β : Basis (Fin (n-2*k)) ℤ (jointRows hn E hkn I y z).mulVecLin.ker)
    (h2 : 2*k < n) (hT : 0 ≤ (n:ℝ)*C*A) (hg : minorGcd (jointRows hn E hkn I y z) ≠ 0) :
    0 ≤ separatedMain hn E hkn b H I A C y z ∧
    separatedMain hn E hkn b H I A C y z ≤
      slabConstant (n-2*k)*((n:ℝ)*C*A)^(n-2*k) / kernelCovolume (jointRows hn E hkn I y z) β := by
  rw [separatedMain_eq hn E hkn b H I A C y z β hg]
  have hp : 0 < (kernelModulus hn E I:ℝ) := Nat.cast_pos.mpr (kernelModulus_pos hn E I)
  have hd := MaynardLatticeTile.covolume_pos β
  have hL : ((jointLabels hn E hkn I y z).card:ℝ)/(kernelModulus hn E I:ℝ)^(n-2*k) ≤ 1 :=
    (div_le_one (pow_pos hp _)).mpr (by exact_mod_cast jointLabels_card_le hn E hkn I y z β)
  rw [←sectionVolume_eq]
  have hv := sectionVolume_le hn hkn θ b H (kernelModulus hn E I) A C _ _
    hT (by omega : 0<n-2*k) (realSection_dim hkn θ (coordinates hn E y.val) (coordinates hn E z.val) hg)
  have hvol : 0 ≤ sectionVolume hkn θ b H (kernelModulus hn E I) A C
      (fun i => (coordinates hn E y.val i:ℝ)) (fun i => (coordinates hn E z.val i:ℝ)) :=
    MeasureTheory.measureReal_nonneg
  exact ⟨div_nonneg (mul_nonneg (by positivity) hvol) hd.le,
    div_le_div_of_nonneg_right ((mul_le_of_le_one_left hvol hL).trans hv) hd.le⟩

theorem intersection_davenport {a c : ℝ} (ha : 0<a)
    (hband : MaynardCell.inBand (n:=n) (k:=k) θ b a c) (hH : 0<H)
    (h2 : 2*k < n) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hg : minorGcd (jointRows hn E hkn I y z) ≠ 0) (hV : 0<V)
    (hmin : ∀ x ∈ (jointRows hn E hkn I y z).mulVecLin.ker, x ≠ 0 → V ≤ ‖euclidean x‖) :
    |intersectionCount hn E b H I A C y z - separatedMain hn E hkn b H I A C y z| ≤
      davenportConstant n k (kernelModulus hn E I) C * (1 + (A/V)^(n-2*k-1)) := by
  let X := jointRows hn E hkn I y z
  let Q := kernelModulus hn E I
  let T := (n:ℝ)*C*A
  let D := basicConstant n k (n-2*k) Q
  have hT : 0 ≤ T := by unfold T; positivity
  obtain ⟨β,hβ⟩ := MaynardDoubleKernel.exists_reduced hkn θ (coordinates hn E y.val) (coordinates hn E z.val) hg
  have hlen (i) : V ≤ basisLength β i := hmin (β i).val (β i).property
    (fun he => β.ne_zero i (Subtype.ext he))
  obtain ⟨hmain,hmain'⟩ := separatedMain_bounds hn E hkn b H I A C y z β h2 hT hg
  have hcount : intersectionCount hn E b H I A C y z ≤ ((points X T).card:ℝ) :=
    (intersectionCount_le_kernel hn E hkn b H I A C y z ha hband hH).trans
      (Nat.cast_le.mpr (card_le_card (erase_subset ..)))
  have herr : |intersectionCount hn E b H I A C y z - separatedMain hn E hkn b H I A C y z| ≤
      regionError n k (n-2*k) T (width β Q) / kernelCovolume X β := by
    rw [separatedMain_eq hn E hkn b H I A C y z β hg]
    exact intersectionCount_volume_error hn E hkn b H I A C y z β ha hband hH hT
  apply (lattice_error n k Q hβ hT hV hlen _ _ (Nat.cast_nonneg _) hcount hmain hmain' herr).trans
  rw [davenportConstant,abs_of_nonneg hC,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (basicConstant_pos ..).le
  have ht : T/V = (n:ℝ)*C*(A/V) := by unfold T; ring
  rw [ht,mul_pow]
  have h₁ : 0 ≤ ((n:ℝ)*C)^(n-2*k-1) := by positivity
  have h₂ : 0 ≤ (A/V)^(n-2*k-1) := by positivity
  nlinarith only [h₁,h₂]

end Actual
end
end MaynardBilinear

namespace MaynardDavenport

open Filter Finset MaynardDegenerate MaynardArchStep MaynardArchDoubleCount
  MaynardArchDirection MaynardArchRecurrence MaynardReducedKernel MaynardLattice
  MaynardMinorIndex MaynardDoubleKernel MaynardBigVec
open scoped Classical

noncomputable section

variable {n k θ d : ℕ} {A B V H D γ ε C : ℝ}

def minimumLower (hkn : k ≤ n) (θ : ℕ) (w : Vec n × Vec n) (V : ℝ) : Prop :=
  ∀ x ∈ (pairRows hkn θ w).mulVecLin.ker, x ≠ 0 → V ≤ ‖euclidean x‖

theorem eligible_of_minor (hkn : k ≤ n) (hk : 1 ≤ k) (θ : ℕ) (x y : Vec n)
    (hx : ‖euclidean x‖ ≤ B) (hy : ‖euclidean y‖ ≤ B)
    (hg : minorGcd (U hkn θ x y) ≠ 0) :
    (x,y) ∈ eligiblePairs hkn θ B B (fun _ => True) := by
  obtain ⟨j,hj⟩ := (minor_ne_zero_iff hkn θ x y).mp hg
  have hp : 0 < |(((pairRows hkn θ (x,y)).submatrix id j).det:ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr hj)
  have hm := hp.trans_le (determinant_bound hkn θ x y le_rfl le_rfl j)
  refine (mem_eligiblePairs hkn θ _ x y).mpr ⟨?_,hx,?_,hy,hg,trivial⟩
  · intro h
    simp [h,zero_pow (by omega : k ≠ 0)] at hm
  · intro h
    simp [h,zero_pow (by omega : k ≠ 0)] at hm

def inverseMass (hkn : k ≤ n) (θ : ℕ) (B : ℝ) : ℝ :=
  ∑ v ∈ vectors n (vmax n k θ B B),
    (‖euclidean v‖^(n-2*k))⁻¹ * ((fiber hkn θ B B (fun _ => True) v).card:ℝ)

theorem inverse_mass_bound (hk : 1 ≤ k) (hn : 3*k < n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ) :
    ∃ F G : ℝ, 0 < F ∧ 0 < G ∧ ∀ B : ℝ, 1 ≤ B →
      inverseMass (by omega : k ≤ n) θ B ≤
        F * (1+Real.log (B*B)) * growth G (B*B) * (B*B)^(n-k) := by
  obtain ⟨D,G,hD,hG,hmain⟩ := main_sum_fixed hk hn hθ
  obtain ⟨W,hW,hcount⟩ := vmax_count hk hn θ
  refine ⟨W*D*2^(n-2*k),G,by positivity,hG,fun B hB => ?_⟩
  let hkn : k ≤ n := by omega
  let R := Nat.log 2 ⌊vmax n k θ B B⌋₊ + 1
  let f := fun v => ((fiber hkn θ B B (fun _ => True) v).card:ℝ)
  have hB0 := zero_lt_one.trans_le hB
  have hg := zero_le_one.trans (growth_ge_one hG.le (B*B))
  apply (dyadic_weight_sum (n-2*k) (vmax n k θ B B) f (fun _ => Nat.cast_nonneg _)).trans
  calc
    _ ≤ ∑ _i ∈ range R, D * growth G (B*B) * 2^(n-2*k) * (B*B)^(n-k) := by
      apply sum_le_sum
      intro i _
      have hs : ∑ v ∈ shell n i, f v ≤
          ((triples hkn θ (2^(i+1)) B B (fun _ => True)).card:ℝ) := by
        rw [card_by_first]
        exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => Nat.cast_nonneg _)
      have ht := hs.trans (hmain _ B B (one_le_pow₀ (by norm_num)) hB le_rfl)
      apply (mul_le_mul_of_nonneg_left ht
        (by positivity : 0 ≤ ((2:ℝ)^(i*(n-2*k)))⁻¹)).trans_eq
      rw [pow_succ,mul_pow (2^i:ℝ),←pow_mul]
      field_simp
    _ = (R:ℝ) * (D * growth G (B*B) * 2^(n-2*k) * (B*B)^(n-k)) := by
      rw [sum_const,card_range,nsmul_eq_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right (hcount B B hB le_rfl)
      (by positivity : 0 ≤ D * growth G (B*B) * 2^(n-2*k) * (B*B)^(n-k))).trans_eq (by ring)

private theorem shorten (hd : 1 ≤ d) (hV : 0 < V) (hH : 1 ≤ H) (hγ : 0 < γ)
    (hv : V * H^γ ≤ A) :
    1 + (A/V)^(d-1) ≤ 2*H^(-γ)*A^d*(V^d)⁻¹ := by
  have hH0 := zero_lt_one.trans_le hH
  have h := (le_mul_of_one_le_right hV.le (Real.one_le_rpow hH hγ.le)).trans hv
  have ha := hV.trans_le h
  have hp := one_le_pow₀ (n:=d-1) ((one_le_div hV).mpr h)
  have hu : 1 ≤ H^(-γ)*(A/V) := by
    rw [Real.rpow_neg hH0.le,← div_eq_inv_mul,one_le_div (by positivity),le_div_iff₀ hV,mul_comm]
    exact hv
  calc
    _ ≤ 2 * (A/V)^(d-1) := by linarith
    _ ≤ 2 * (A/V)^(d-1) * (H^(-γ)*(A/V)) := le_mul_of_one_le_right (by positivity) hu
    _ = 2 * H^(-γ) * (A/V)^d := by
      rw [show (A/V)^d = (A/V)^(d-1)*(A/V) by rw [←pow_succ,Nat.sub_add_cancel hd]]
      ring
    _ = _ := by rw [div_pow];ring

variable {α : Type*} (hkn : k ≤ n) (θ : ℕ)
  (S : Finset α) (f : α → Vec n × Vec n) (err : α → ℝ)

private theorem pointwise_sum (hd : 2*k < n) (hH : 1 ≤ H) (hγ : 0 < γ)
    (hC : 0 ≤ C) (hB : 1 ≤ B) (hscale : vmax n k θ B B * H^γ ≤ A)
    (hS : ∀ w ∈ S, f w ∈ eligiblePairs hkn θ B B (fun _ => True))
    (he : ∀ w ∈ S, ∀ V : ℝ, 0 < V → minimumLower hkn θ (f w) V →
      err w ≤ C * (1+(A/V)^(n-2*k-1))) (w : α) (hw : w ∈ S) :
    err w ≤ C*2*H^(-γ)*A^(n-2*k) *
      ∑ v ∈ vectors n (vmax n k θ B B),
        if f w ∈ fiber hkn θ B B (fun _ => True) v then (‖euclidean v‖^(n-2*k))⁻¹ else 0 := by
  obtain ⟨_,hx,_,hy,hg,_⟩ := (mem_eligiblePairs hkn θ _ (f w).1 (f w).2).mp (hS w hw)
  obtain ⟨v,hv,hker,_,_,hv1,hmin,hpow,_⟩ :=
    shortest_witness hkn hd θ (f w).1 (f w).2 hg hx hy
  have hp := zero_lt_one.trans_le hv1
  have hb := zero_le_one.trans hB
  have hm := zero_le_one.trans (vmax_ge_one (by omega : 0 < n) k θ hB le_rfl)
  have hvu : ‖euclidean v‖ ≤ vmax n k θ B B :=
    le_of_pow_le_pow_left₀ (by omega : n-2*k ≠ 0) hm
      (hpow.trans_eq (vmax_pow hd θ hb hb).symm)
  have hsmall := (mul_le_mul_of_nonneg_right hvu
    (Real.rpow_nonneg (zero_le_one.trans hH) γ)).trans hscale
  have hA := (mul_nonneg hm (Real.rpow_nonneg (zero_le_one.trans hH) γ)).trans hscale
  have hpoint : f w ∈ fiber hkn θ B B (fun _ => True) v := mem_filter.mpr ⟨hS w hw,hker⟩
  have hs := single_le_sum (f:=fun a =>
    if f w ∈ fiber hkn θ B B (fun _ => True) a then (‖euclidean a‖^(n-2*k))⁻¹ else 0)
    (fun _ _ => by split <;> positivity)
    (mem_vectors.mpr ⟨hv,hvu⟩ : v ∈ vectors n (vmax n k θ B B))
  rw [ite_eq_left hpoint] at hs
  have hH0 := zero_le_one.trans hH
  apply (he w hw _ hp hmin).trans
  apply (mul_le_mul_of_nonneg_left (shorten (by omega : 1 ≤ n-2*k) hp hH hγ hsmall) hC).trans
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hs
    (by positivity : 0 ≤ C*2*H^(-γ)*A^(n-2*k)))

theorem error_le_inverse_mass (hd : 2*k < n) (hH : 1 ≤ H) (hγ : 0 < γ)
    (hC : 0 ≤ C) (hB : 1 ≤ B) (hscale : vmax n k θ B B * H^γ ≤ A)
    (hinj : Function.Injective f) (hS : ∀ w ∈ S, f w ∈ eligiblePairs hkn θ B B (fun _ => True))
    (he : ∀ w ∈ S, ∀ V : ℝ, 0 < V → minimumLower hkn θ (f w) V →
      err w ≤ C * (1+(A/V)^(n-2*k-1))) :
    (∑ w ∈ S, err w) ≤ C*2*H^(-γ)*A^(n-2*k) * inverseMass hkn θ B := by
  have ht := zero_le_one.trans hH
  have hm := zero_le_one.trans (vmax_ge_one (by omega : 0 < n) k θ hB le_rfl)
  have hA := (mul_nonneg hm (Real.rpow_nonneg ht γ)).trans hscale
  apply (sum_le_sum (pointwise_sum hkn θ S f err hd hH hγ hC hB hscale hS he)).trans
  rw [← Finset.mul_sum,sum_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro v _
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Nat.cast_le.mpr
  have hsub : (S.filter fun w => f w ∈ fiber hkn θ B B (fun _ => True) v).image f ⊆
      fiber hkn θ B B (fun _ => True) v := by
    intro t ht'
    obtain ⟨w,hw,rfl⟩ := mem_image.mp ht'
    exact (mem_filter.mp hw).2
  exact (card_image_of_injective _ hinj).symm.trans_le (card_le_card hsub)


private theorem size_ratio (h2 : 2*k < n) (hH : 0 < H) (hA : 0 < A)
    (hsize : H/A ≤ H^(((n:ℝ)-2*k-ε)/n)) :
    (H/A)^(2*k) * H^ε ≤ A^(n-2*k) := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hh := pow_le_pow_left₀ (by positivity) hsize n
  have he : (n:ℝ)-2*k = ((n-2*k:ℕ):ℝ) := by
    rw [Nat.cast_sub h2.le,Nat.cast_mul,Nat.cast_ofNat]
  rw [←Real.rpow_mul_natCast hH.le,div_mul_cancel₀ _ hn.ne',he] at hh
  apply le_of_mul_le_mul_left _ (pow_pos (div_pos hH hA) (n-2*k))
  rw [←mul_assoc,←pow_add,Nat.sub_add_cancel h2.le,←mul_pow,div_mul_cancel₀ _ hA.ne']
  exact (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ H^ε)).trans_eq
    (by rw [←Real.rpow_add hH,sub_add_cancel,Real.rpow_natCast])

theorem shortest_scale (h2 : 2*k < n) (θ : ℕ) (hD : 1 ≤ D) (hε : 0 < ε) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ H : ℝ in atTop, ∀ A : ℝ, 1 ≤ A →
      H/A ≤ H^(((n:ℝ)-2*k-ε)/n) →
      let B := D * (H/A)
      B ≤ H^2 ∧ vmax n k θ B B * H^γ ≤ A := by
  have hd : 0 < ((n-2*k:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  let γ := ε/2/((n-2*k:ℕ):ℝ)
  have he : γ*((n-2*k:ℕ):ℝ) = ε/2 := div_mul_cancel₀ _ hd.ne'
  let F := shortestFactor n θ * (D*D)^k
  refine ⟨γ,by unfold γ; positivity,?_⟩
  filter_upwards [eventually_ge_atTop D,
    (tendsto_rpow_atTop (half_pos hε)).eventually_ge_atTop F] with H hDH hF
  intro A hA hsize B
  have hD0 := zero_lt_one.trans_le hD
  have hH := hD0.trans_le hDH
  have hA0 := zero_lt_one.trans_le hA
  have hb : 0 < B := by unfold B; positivity
  refine ⟨?_,?_⟩
  · rw [sq]
    exact mul_le_mul hDH (div_le_self hH.le hA) (by positivity) hH.le
  apply le_of_pow_le_pow_left₀ (by omega : n-2*k ≠ 0) hA0.le
  rw [mul_pow,vmax_pow h2 θ hb.le hb.le,←Real.rpow_mul_natCast hH.le,he]
  calc
    _ = (H/A)^(2*k) * (F*H^(ε/2)) := by
      unfold F B
      rw [pow_mul,sq,show D*(H/A)*(D*(H/A)) = D*D*(H/A*(H/A)) by ring,
        mul_pow (D*D)]
      ring
    _ ≤ (H/A)^(2*k) * (H^(ε/2)*H^(ε/2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hF (by positivity)) (by positivity)
    _ ≤ A^(n-2*k) := by rw [←Real.rpow_add hH,add_halves]; exact size_ratio h2 hH hA0 hsize

private theorem absorb_mass {F G : ℝ} (hF : 0 < F) (hG : 0 < G) (hγ : 0 < γ) :
    ∀ᶠ H : ℝ in atTop, ∀ B : ℝ, 1 ≤ B → B ≤ H^2 →
      F*(1+Real.log (B*B))*growth G (B*B) * H^(-γ) ≤ H^(-(γ/2)) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),reference_absorb hG hF (half_pos hγ)] with H hH hs
  intro B hB hB'
  have hH0 := zero_lt_one.trans_le hH
  have hX := one_le_mul_of_one_le_of_one_le hB hB
  have hB0 := zero_lt_one.trans_le hB
  have hX' : B*B ≤ H^5 := by
    rw [←sq]
    exact (pow_le_pow_left₀ hB0.le hB' 2).trans
      (by rw [←pow_mul]; exact pow_le_pow_right₀ hH (by decide))
  have h5 : 1 ≤ H^5 := one_le_pow₀ hH
  have hlog : 1+Real.log (B*B) ≤ (1+Real.log (H^5))^2 :=
    (add_le_add le_rfl (Real.log_le_log (mul_pos hB0 hB0) hX')).trans
      (le_self_pow₀ (le_add_of_nonneg_right (Real.log_nonneg h5)) (by decide))
  have hgr := growth_mono hG.le (mul_pos hB0 hB0)
    (hX'.trans ((le_self_pow₀ h5 (by decide : 2 ≠ 0)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 4))))
  have h := (mul_le_mul (mul_le_mul_of_nonneg_left hlog hF.le)
      hgr (zero_le_one.trans (growth_ge_one hG.le _)) (by positivity)).trans hs
  apply (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ H^(-γ))).trans_eq
  rw [←Real.rpow_add hH0]
  congr 1
  ring

theorem power_saving (hk : 1 ≤ k) (hn : 3*k < n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ)
    (hD : 1 ≤ D) (hC : 0 < C) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ H : ℝ in atTop, ∀ A : ℝ, 1 ≤ A →
      H/A ≤ H^(((n:ℝ)-2*k-ε)/n) → ∀ (S : Finset α) (f : α → Vec n × Vec n) (err : α → ℝ),
      Function.Injective f →
      (∀ w ∈ S, f w ∈ eligiblePairs hkn θ (D*(H/A)) (D*(H/A)) (fun _ => True)) →
      (∀ w ∈ S, ∀ V : ℝ, 0 < V → minimumLower hkn θ (f w) V →
        err w ≤ C * (1+(A/V)^(n-2*k-1))) →
      (∑ w ∈ S, err w) ≤ H^(-δ)*(H^(2*(n-k))/A^n) := by
  have h2 : 2*k < n := by omega
  obtain ⟨γ,hγ,hscale⟩ := shortest_scale h2 θ hD hε
  obtain ⟨F,G,hF,hG,hmain⟩ := inverse_mass_bound hk hn hθ
  have hD0 := zero_lt_one.trans_le hD
  let W := C*2*F*D^(2*(n-k))
  have hW : 0 < W := by unfold W; positivity
  refine ⟨γ/2,half_pos hγ,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),hscale,absorb_mass hW hG hγ] with H hH hs habs
  intro A hA hsize S f err hinj hS he
  let B := D * (H/A)
  obtain ⟨hB',hv⟩ := hs A hA hsize
  have hH0 := zero_lt_one.trans_le hH
  have hA0 := zero_lt_one.trans_le hA
  rcases S.eq_empty_or_nonempty with h|⟨w,hw⟩
  · rw [h,sum_empty]
    positivity
  have hB : 1 ≤ B := by
    obtain ⟨h0,hb,_⟩ := (mem_eligiblePairs hkn θ _ (f w).1 (f w).2).mp (hS w hw)
    exact (euclidean_ge_one h0).trans hb
  have hid : A^(n-2*k)*(B*B)^(n-k) = D^(2*(n-k))*(H^(2*(n-k))/A^n) := by
    simpa only [one_mul,one_pow,mul_div_assoc,B] using
      MaynardArchIntersection.scale_identity h2.le 1 D H A hA0
  apply (error_le_inverse_mass hkn θ S f err h2 hH hγ hC.le hB hv hinj hS he).trans
  apply (mul_le_mul_of_nonneg_left (hmain B hB)
    (by positivity : 0 ≤ C*2*H^(-γ)*A^(n-2*k))).trans
  calc
    _ = C*2*F*(1+Real.log (B*B))*growth G (B*B)*H^(-γ)*(A^(n-2*k)*(B*B)^(n-k)) := by ring
    _ = W*(1+Real.log (B*B))*growth G (B*B)*H^(-γ)*(H^(2*(n-k))/A^n) := by
      rw [hid]
      unfold W
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (habs B hB hB') (by positivity)

end

end MaynardDavenport

namespace MaynardArchIntersection

open NumberField Filter Finset MaynardBilinear MaynardDavenport MaynardMaximal MaynardMinorIndex
open scoped Classical nonZeroDivisors

noncomputable section

variable {K : Type} [Field K] [NumberField K] {n k M θ : ℕ} {a c C ε : ℝ}
    (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (hkn : k ≤ n)
    (b : Fin (n-k) → Fin M) (I : (Ideal (𝓞 K))⁰)

def kernelMainMoment (H : ℕ) (A C : ℝ) (T : Finset (Ideal (𝓞 K)))
    (g : Ideal (𝓞 K) → ℝ) (S : Finset (↥I.val × ↥I.val)) : ℝ :=
  ∑ w ∈ S, weight I T g w.1 * weight I T g w.2 * separatedMain hn E hkn b H I A C w.1 w.2

def davenportError (H : ℕ) (A C : ℝ) (w : ↥I.val × ↥I.val) : ℝ :=
  intersectionCount hn E b H I A C w.1 w.2 - separatedMain hn E hkn b H I A C w.1 w.2

theorem weighted_kernel_le {H : ℕ} {A : ℝ}
    (J : Finset ℕ) (T : Finset (Ideal (𝓞 K))) (g : ℕ → Ideal (𝓞 K) → ℝ)
    (S : Finset (↥I.val × ↥I.val)) (hS : S ⊆ insideBall hn E I A C H ×ˢ insideBall hn E I A C H)
    (hw : ∀ y ∈ insideBall hn E I A C H, ∑ j ∈ J, |weight I T (g j) y| ≤ 2)
    (F : (↥I.val × ↥I.val) → ℝ) :
    (∑ j ∈ J, ∑ w ∈ S, |weight I T (g j) w.1 * weight I T (g j) w.2 * F w|) ≤
      4 * ∑ w ∈ S, |F w| := by
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro w h
  obtain ⟨hy,hz⟩ := mem_product.mp (hS h)
  simp only [abs_mul,← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  calc
    _ ≤ ∑ j ∈ J, |weight I T (g j) w.1| * 2 := by
      apply sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left
        ((single_le_sum (f:=fun j => |weight I T (g j) w.2|)
          (fun _ _ => abs_nonneg _) hj).trans (hw _ hz)) (abs_nonneg _)
    _ = (∑ j ∈ J, |weight I T (g j) w.1|)*2 := (sum_mul ..).symm
    _ ≤ 2*2 := mul_le_mul_of_nonneg_right (hw _ hy) (by norm_num)
    _ = _ := by norm_num

variable (hk : 1 ≤ k) (h4 : 3*k < n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ)
    (ha : 0 < a) (hband : MaynardCell.inBand (n:=n) (k:=k) θ b a c)
    (hC : 1 ≤ C) (hε : 0 < ε)

include hk h4 hθ ha hband hC hε

theorem davenport_power_saving :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ H : ℕ in atTop, ∀ A : ℝ, 1 ≤ A →
      (H:ℝ)/A ≤ H^(((n:ℝ)-2*k-ε)/n) →
      ∀ S : Finset (↥I.val × ↥I.val), S ⊆ insideBall hn E I A C H ×ˢ insideBall hn E I A C H →
      (∀ w ∈ S, minorGcd (jointRows hn E hkn I w.1 w.2) ≠ 0) →
      (∑ w ∈ S, |davenportError hn E hkn b I H A C w|) ≤
        (H:ℝ)^(-δ)*((H:ℝ)^(2*(n-k))/A^n) := by
  obtain ⟨δ,hδ,h⟩ := power_saving (α:=↥I.val × ↥I.val) hkn θ hk h4 hθ
    (columnScale_ge_one hn I hC) (davenportConstant_pos n k (kernelModulus hn E I) C) hε
  refine ⟨δ,hδ,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually h,
    eventually_gt_atTop (0:ℕ)] with H hs hH
  intro A hA hsize S hS hg
  apply hs A hA hsize S _ _ (pairCoordinates_injective hn E I)
  · intro w hw
    obtain ⟨hy,hz⟩ := mem_product.mp (hS hw)
    exact eligible_of_minor hkn hk θ _ _ (inside_bound hn E I w.1 hy) (inside_bound hn E I w.2 hz)
      (hg w hw)
  · intro w hw V hV hmin
    exact intersection_davenport hn E hkn b H I A C w.1 w.2 ha hband hH (by omega)
      (zero_le_one.trans hA) (zero_le_one.trans hC) (hg w hw) hV hmin

theorem davenport_twist_log_saving (R L : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ A : ℝ, 1 ≤ A → (H:ℝ)/A ≤ H^(((n:ℝ)-2*k-ε)/n) →
      ∀ S : Finset (↥I.val × ↥I.val), S ⊆ insideBall hn E I A C H ×ˢ insideBall hn E I A C H →
      (∀ w ∈ S, minorGcd (jointRows hn E hkn I w.1 w.2) ≠ 0) →
      ∀ (J : Finset ℕ) (T : Finset (Ideal (𝓞 K))) (g : ℕ → Ideal (𝓞 K) → ℝ),
      (∀ y ∈ insideBall hn E I A C H, ∑ j ∈ J, |weight I T (g j) y| ≤ 2) →
      ∀ F : (↥I.val × ↥I.val) → ℝ, (∀ w ∈ S, |F w| ≤ (Real.log H)^R) →
        (∑ j ∈ J, ∑ w ∈ S, |weight I T (g j) w.1 * weight I T (g j) w.2 *
          (F w * davenportError hn E hkn b I H A C w)|) ≤
        (H:ℝ)^(2*(n-k))/A^n/(Real.log H)^L := by
  obtain ⟨δ,hδ,hs⟩ := davenport_power_saving hn E hkn b I hk h4 hθ ha hband hC hε
  filter_upwards [hs,exp_absorb zero_lt_one hδ 4 (R+L),
    eventually_gt_atTop (1:ℕ)] with H hp hlog hH
  intro A hA hsize S hS hg J T g hw F hF
  have hh : (1:ℝ) < H := by exact_mod_cast hH
  have hh0 := zero_lt_one.trans hh
  have hℓ := Real.log_pos hh
  have ha0 := zero_lt_one.trans_le hA
  have hh' : 4*(H:ℝ)^(-δ) ≤ 1/(Real.log H)^(R+L) := by
    rw [Real.rpow_one] at hlog
    rw [Real.rpow_def_of_pos hh0,mul_comm _ (-δ)]
    exact hlog
  let X := (H:ℝ)^(2*(n-k))/A^n
  let e := davenportError hn E hkn b I H A C
  have hX : 0 ≤ X := by unfold X; positivity
  apply (weighted_kernel_le hn E I J T g S hS hw (fun w => F w*e w)).trans
  calc
    _ ≤ 4 * ∑ w ∈ S, (Real.log H)^R*|e w| := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine sum_le_sum fun w hw' => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hF w hw') (abs_nonneg _)
    _ ≤ 4 * ((Real.log H)^R * ((H:ℝ)^(-δ)*X)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hp A hA hsize S hS hg) (by positivity)) (by norm_num)
    _ = 4*(H:ℝ)^(-δ)*((Real.log H)^R*X) := by ring
    _ ≤ 1/(Real.log H)^(R+L)*((Real.log H)^R*X) :=
      mul_le_mul_of_nonneg_right hh' (by positivity)
    _ = _ := by rw [Real.rpow_add hℓ];unfold X;field_simp

theorem davenport_log_saving (L : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ A : ℝ, 1 ≤ A → (H:ℝ)/A ≤ H^(((n:ℝ)-2*k-ε)/n) →
      ∀ S : Finset (↥I.val × ↥I.val), S ⊆ insideBall hn E I A C H ×ˢ insideBall hn E I A C H →
      (∀ w ∈ S, minorGcd (jointRows hn E hkn I w.1 w.2) ≠ 0) →
      ∀ (J : Finset ℕ) (T : Finset (Ideal (𝓞 K))) (g : ℕ → Ideal (𝓞 K) → ℝ),
      (∀ y ∈ insideBall hn E I A C H, ∑ j ∈ J, |weight I T (g j) y| ≤ 2) →
        (∑ j ∈ J, |partialSecondMoment hn E b I H A C T (g j) S -
          kernelMainMoment hn E hkn b I H A C T (g j) S|) ≤
        (H:ℝ)^(2*(n-k))/A^n/(Real.log H)^L := by
  filter_upwards [davenport_twist_log_saving hn E hkn b I hk h4 hθ ha hband hC hε 0 L] with H h
  intro A hA hsize S hS hg J T g hw
  apply le_trans _ (h A hA hsize S hS hg J T g hw (fun _ => 1) (by simp))
  apply sum_le_sum
  intro j _
  simp only [partialSecondMoment,kernelMainMoment,←sum_sub_distrib,davenportError,one_mul,mul_sub]
  exact abs_sum_le_sum_abs ..

end

end MaynardArchIntersection
