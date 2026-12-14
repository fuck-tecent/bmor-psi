import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.CellDispersion
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.IdealDesmooth
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.OrderedDispersion
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.KernelReduction
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.MixedOrbitWindow
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.NormGrid

/- Adapted for the range 3*k < n from Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.GridShell (goldbach-proofs, commit 2089407, Apache-2.0). -/

namespace MaynardGridShell

open NumberField Finset CMGold MaynardCell MaynardMaximal MaynardIntegralCoordinates
open MaynardClassOrbit MaynardPureNorm MaynardFullLocalIdeals MaynardIdealTypeI
open scoped Classical nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] {n θ : ℕ} {C : ℝ}

private theorem small_place (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (I : (Ideal (𝓞 K))⁰) (y : ↥I.val) {r : ℝ} (hr : 1 ≤ r)
    (hy : ((quotientIdeal I y).absNorm:ℝ) ≤ r^n) :
    ∃ v : InfinitePlace K, ‖emb y.val v‖ ≤ (I.val.absNorm+1:ℝ)*r := by
  have hdeg : deg K = n := (deg_eq K).trans (E.toLinearEquiv.finrank_eq.symm.trans (radical_finrank hn θ))
  have hr0 := zero_lt_one.trans_le hr
  by_contra! h
  have hlow := nrm_lower_of_le_emb (by positivity : 0 ≤ (I.val.absNorm+1:ℝ)*r)
    (fun v => (h v).le)
  rw [hdeg,mul_pow,←absNorm_spanI,←quotientIdeal_mul I y,map_mul,Nat.cast_mul] at hlow
  have hI : (I.val.absNorm:ℝ) < (I.val.absNorm+1:ℝ)^n := by
    apply lt_of_lt_of_le (by linarith : (I.val.absNorm:ℝ) < I.val.absNorm+1)
    simpa using pow_le_pow_right₀ (by simp : 1 ≤ (I.val.absNorm+1:ℝ)) (show 1 ≤ n from hn)
  have hh := mul_lt_mul_of_pos_right hI (pow_pos hr0 n)
  exact hh.not_ge (hlow.trans ((mul_le_mul_of_nonneg_right hy (Nat.cast_nonneg _)).trans_eq
    (mul_comm ..)))

private theorem first_difference (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (x y : 𝓞 K) (v : InfinitePlace K)
    (ht : ∀ i : Fin n, i ≠ ⟨0,hn⟩ → coordinates hn E x i = coordinates hn E y i) :
    |((coordinates hn E x ⟨0,hn⟩ - coordinates hn E y ⟨0,hn⟩ : ℤ):ℝ)| ≤
      (denominator hn E:ℝ)*(‖emb x v‖+‖emb y v‖) := by
  let a : Fin n := ⟨0,hn⟩
  let z := coordinates hn E x a - coordinates hn E y a
  have he : (z:𝓞 K) = denominator hn E • (x-y) := by
    rw [←coeffMap_coordinates,coeffMap_eq_evalCoeffs]
    change (z:𝓞 K) = ∑ i, (coordinates hn E (x-y) i:𝓞 K)*(rootInteger hn E)^i.val
    rw [sum_eq_single_of_mem a (mem_univ _)]
    · simp [z,a]
    · intro i _ hi
      simp [ht i hi]
  have he' : (z:ℂ) = (denominator hn E:ℂ)*(emb x v-emb y v) := by
    simpa [emb,nsmul_eq_mul] using congrArg (fun u : 𝓞 K => emb u v) he
  change |(z:ℝ)| ≤ _
  rw [← Complex.norm_intCast, he',norm_mul,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Nat.cast_nonneg _)

private theorem tail_fiber_card (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (I : (Ideal (𝓞 K))⁰) (v : InfinitePlace K) (L : ℝ)
    (S : Finset ↥I.val) (hS : ∀ y ∈ S, ‖emb y.val v‖ ≤ L)
    (ht : ∀ x ∈ S, ∀ y ∈ S, ∀ i : Fin n, i ≠ ⟨0,hn⟩ →
      coordinates hn E x.val i = coordinates hn E y.val i) :
    S.card ≤ 2*⌊(denominator hn E:ℝ)*(L+L)⌋₊+1 := by
  rcases S.eq_empty_or_nonempty with h | ⟨y,hy⟩
  · simp [h]
  let a : Fin n := ⟨0,hn⟩
  let R := ⌊(denominator hn E:ℝ)*(L+L)⌋₊
  let f := fun x : ↥I.val => coordinates hn E x.val a - coordinates hn E y.val a
  have hmap : Set.MapsTo f (↑S) (↑(Icc (-(R:ℤ)) (R:ℤ))) := by
    intro x hx
    have h : ((f x).natAbs:ℝ) ≤ (denominator hn E:ℝ)*(L+L) := by
      rw [Nat.cast_natAbs,Int.cast_abs]
      exact (first_difference hn E x.val y.val v (ht x hx y hy)).trans
        (mul_le_mul_of_nonneg_left (add_le_add (hS x hx) (hS y hy)) (Nat.cast_nonneg _))
    have hle : (f x).natAbs ≤ R := Nat.le_floor h
    rw [Finset.mem_coe,mem_Icc]
    omega
  have hi : Set.InjOn f (↑S) := by
    intro x hx u hu he
    apply Subtype.ext
    apply coordinates_injective hn E
    ext i
    by_cases hi : i = a
    · subst i
      exact sub_left_inj.mp he
    exact ht x hx u hu i hi
  exact (card_le_card_of_injOn f hmap hi).trans_eq (by rw [Int.card_Icc]; unfold R; omega)

private theorem small_place_card (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (I : (Ideal (𝓞 K))⁰) (v : InfinitePlace K) (T L : ℝ) :
    ((coordinateBall hn E I T).filter (fun y => ‖emb y.val v‖ ≤ L)).card ≤
      (2*⌊T⌋₊+1)^(n-1)*(2*⌊(denominator hn E:ℝ)*(L+L)⌋₊+1) := by
  let a : Fin n := ⟨0,hn⟩
  let A := (univ : Finset (Fin n)).erase a
  let f := fun y : ↥I.val => fun i : ↥A => coordinates hn E y.val i.val
  let R := Fintype.piFinset fun _ : ↥A => Icc (-(⌊T⌋₊:ℤ)) (⌊T⌋₊:ℤ)
  let S := (coordinateBall hn E I T).filter fun y => ‖emb y.val v‖ ≤ L
  have hm : Set.MapsTo f ↑S ↑R := by
    intro y hy
    apply Fintype.mem_piFinset.mpr
    intro i
    have h : ((f y i).natAbs:ℝ) ≤ T := by
      rw [Nat.cast_natAbs,Int.cast_abs]
      exact (mem_coordinateBall hn E I T y).mp (mem_filter.mp hy).1 i.val
    have hs := Nat.le_floor h
    rw [mem_Icc]
    omega
  have hc : (Icc (-(⌊T⌋₊:ℤ)) (⌊T⌋₊:ℤ)).card = 2*⌊T⌋₊+1 := by rw [Int.card_Icc]; omega
  have hR : R.card = (2*⌊T⌋₊+1)^(n-1) := by simp [R,Fintype.card_piFinset,hc,A]
  rw [card_eq_sum_card_fiberwise hm,←hR,←smul_eq_mul,←sum_const]
  apply sum_le_sum
  intro b _
  apply tail_fiber_card hn E I v L
  · exact fun y hy => (mem_filter.mp (mem_filter.mp hy).1).2
  intro x hx y hy i hi
  have he : f x = f y := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  exact congrFun he ⟨i,mem_erase.mpr ⟨hi,mem_univ _⟩⟩

theorem small_norm_count (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (I : (Ideal (𝓞 K))⁰) (hC : 0 < C) :
    ∃ Q : ℝ, 0 < Q ∧ ∀ B r : ℝ, 1 ≤ r → r ≤ B →
      (((coordinateBall hn E I (C*B)).filter fun y =>
        ((quotientIdeal I y).absNorm:ℝ) ≤ r^n).card:ℝ) ≤ Q*r*B^(n-1) := by
  let d := (denominator hn E:ℝ)
  let P := (I.val.absNorm:ℝ)+1
  let V := (Fintype.card (InfinitePlace K):ℝ)
  have hd : 0 < d := Nat.cast_pos.mpr (denominator_pos hn E)
  have hp : 0 < P := by unfold P; positivity
  have hv : 0 < V := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨V*(2*C+1)^(n-1)*(4*d*P+1),by positivity,fun B r hr hb => ?_⟩
  have hr0 := zero_lt_one.trans_le hr
  have hB0 := hr0.trans_le hb
  let T := coordinateBall hn E I (C*B)
  let S := T.filter fun y => ((quotientIdeal I y).absNorm:ℝ) ≤ r^n
  let f := fun v : InfinitePlace K => T.filter fun y => ‖emb y.val v‖ ≤ P*r
  have hsub : S ⊆ univ.biUnion f := by
    intro y hy
    obtain ⟨ht,h⟩ := mem_filter.mp hy
    obtain ⟨v,hv'⟩ := small_place hn E I y hr h
    exact mem_biUnion.mpr ⟨v,mem_univ _,mem_filter.mpr ⟨ht,hv'⟩⟩
  have hcard : S.card ≤ Fintype.card (InfinitePlace K) *
      ((2*⌊C*B⌋₊+1)^(n-1)*(2*⌊d*(P*r+P*r)⌋₊+1)) := by
    apply ((card_le_card hsub).trans card_biUnion_le).trans
    apply (sum_le_sum (s:=univ) (fun v _ => small_place_card hn E I v (C*B) (P*r))).trans_eq
    rw [sum_const,card_univ,smul_eq_mul]
  have h₁ : 2*(⌊C*B⌋₊:ℝ)+1 ≤ (2*C+1)*B := by
    linarith only [Nat.floor_le (by positivity : 0 ≤ C*B),hr.trans hb]
  have h₂ : 2*(⌊d*(P*r+P*r)⌋₊:ℝ)+1 ≤ (4*d*P+1)*r := by
    linarith only [Nat.floor_le (by positivity : 0 ≤ d*(P*r+P*r)),hr]
  calc
    _ ≤ V*((2*(⌊C*B⌋₊:ℝ)+1)^(n-1)*(2*(⌊d*(P*r+P*r)⌋₊:ℝ)+1)) := by
      unfold V
      exact_mod_cast hcard
    _ ≤ V*(((2*C+1)*B)^(n-1)*((4*d*P+1)*r)) := mul_le_mul_of_nonneg_left
      (mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ _) h₂ (by positivity) (by positivity)) hv.le
    _ = _ := by rw [mul_pow]; ring

end MaynardGridShell

namespace MaynardArchGrid

open Finset Filter MaynardReducedKernel MaynardKernelReduction MaynardBilinear
open scoped Classical

noncomputable section

variable {n H Q : ℕ} {B D W : ℝ}

def grid (B : ℝ) (H : ℕ) (D : ℝ) (x : Fin n → ℤ) : Fin n → ℤ :=
  fun i => ⌊(x i:ℝ)/(B/(Real.log H)^D)⌋

abbrev Label (n Q : ℕ) := (Fin n → ℤ) × (Fin n → ZMod Q)

def label (B : ℝ) (H : ℕ) (D : ℝ) (Q : ℕ) (x : Fin n → ℤ) : Label n Q :=
  (grid B H D x,castVector Q x)

def gridRadius (W : ℝ) (H : ℕ) (D : ℝ) : ℕ := ⌈W * (Real.log H)^D⌉₊

def gridBoxes (n : ℕ) (W : ℝ) (H : ℕ) (D : ℝ) : Finset (Fin n → ℤ) :=
  let R := gridRadius W H D
  Fintype.piFinset fun _ => Icc (-(R:ℤ)) (R:ℤ)

def labels (n : ℕ) (W : ℝ) (H : ℕ) (D : ℝ) (Q : ℕ) [NeZero Q] : Finset (Label n Q) :=
  gridBoxes n W H D ×ˢ univ

theorem grid_mem_iff (hB : 0<B) (hH : 1<H) (D : ℝ) (x c : Fin n → ℤ) :
    grid B H D x = c ↔ ∀ i, (c i:ℝ)*(B/(Real.log H)^D) ≤ (x i:ℝ) ∧
      (x i:ℝ) < ((c i:ℝ)+1)*(B/(Real.log H)^D) := by
  have hlog := Real.log_pos (show 1 < (H:ℝ) by exact_mod_cast hH)
  have hpos : 0 < B/(Real.log H)^D := by positivity
  rw [funext_iff]
  apply forall_congr'
  intro i
  rw [grid,Int.floor_eq_iff,le_div_iff₀ hpos,div_lt_iff₀ hpos]

theorem label_eq_iff (B : ℝ) (H : ℕ) (D : ℝ) (Q : ℕ) (x y : Fin n → ℤ) :
    label B H D Q x = label B H D Q y ↔
      grid B H D x = grid B H D y ∧ castVector Q x = castVector Q y := Prod.mk.injEq .. |>.to_iff

theorem grid_close (hB : 0<B) (hH : 1<H) {x y : Fin n → ℤ}
    (h : grid B H D x = grid B H D y) :
    ‖euclidean x - euclidean y‖ ≤ (n:ℝ)*(B/(Real.log H)^D) := by
  have hx := (grid_mem_iff hB hH D x _).mp h
  have hy := (grid_mem_iff hB hH D y _).mp rfl
  rw [←map_sub]
  apply euclidean_le_of_coord
  intro i
  rw [Pi.sub_apply,Int.cast_sub,abs_le]
  constructor <;> linarith only [hx i,hy i]

theorem mem_gridBoxes (n : ℕ) (W : ℝ) (H : ℕ) (D : ℝ) (c : Fin n → ℤ) :
    c ∈ gridBoxes n W H D ↔ ∀ i, |c i| ≤ (gridRadius W H D:ℤ) := by
  simp only [gridBoxes,Fintype.mem_piFinset,mem_Icc,abs_le]

theorem grid_mem (hB : 0<B) (hH : 1<H) (D : ℝ) (x : Fin n → ℤ)
    (hx : ∀ i, |(x i:ℝ)| ≤ W*B) : grid B H D x ∈ gridBoxes n W H D := by
  have hlog := Real.log_pos (show 1 < (H:ℝ) by exact_mod_cast hH)
  let L := (Real.log H)^D
  have hl : 0 < L := Real.rpow_pos_of_pos hlog _
  let R := gridRadius W H D
  have hr : W*L ≤ (R:ℝ) := Nat.le_ceil _
  rw [mem_gridBoxes]
  intro i
  have hcoord : |(x i:ℝ)/(B/L)| ≤ W*L := by
    rw [abs_div,abs_of_pos (div_pos hB hl),div_le_iff₀ (div_pos hB hl)]
    exact (hx i).trans_eq (by field_simp)
  obtain ⟨hlo,hhi⟩ := abs_le.mp (hcoord.trans hr)
  change |⌊(x i:ℝ)/(B/L)⌋| ≤ (R:ℤ)
  rw [abs_le]
  constructor
  · exact Int.le_floor.mpr (by rwa [Int.cast_neg,Int.cast_natCast])
  · apply (Int.cast_le (R:=ℝ)).mp
    rw [Int.cast_natCast]
    exact (Int.floor_le _).trans hhi

theorem label_mem [NeZero Q] (hB : 0<B) (hH : 1<H) (D : ℝ) (x : Fin n → ℤ)
    (hx : ‖euclidean x‖ ≤ W*B) : label B H D Q x ∈ labels n W H D Q :=
  mem_product.mpr ⟨grid_mem hB hH D x (fun i => (coeff_le x i).trans hx),mem_univ _⟩

theorem gridBoxes_card (n : ℕ) (W : ℝ) (H : ℕ) (D : ℝ) :
    (gridBoxes n W H D).card = (2*gridRadius W H D+1)^n := by
  let R := gridRadius W H D
  have h : (Icc (-(R:ℤ)) (R:ℤ)).card = 2*R+1 := by rw [Int.card_Icc]; omega
  change (Fintype.piFinset (fun _ : Fin n => Icc (-(R:ℤ)) (R:ℤ))).card = _
  rw [Fintype.card_piFinset]
  simp only [h,prod_const,card_univ,Fintype.card_fin]
  rfl

theorem labels_card (n : ℕ) (W : ℝ) (H : ℕ) (D : ℝ) (Q : ℕ) [NeZero Q] :
    (labels n W H D Q).card = (2*gridRadius W H D+1)^n * Q^n := by
  rw [labels,card_product,gridBoxes_card,card_univ,Fintype.card_fun,ZMod.card,Fintype.card_fin]

theorem labels_card_le (n : ℕ) (hW : 0 ≤ W) (hH : 1 ≤ Real.log H) (hD : 0 ≤ D)
    (Q : ℕ) [NeZero Q] :
    ((labels n W H D Q).card:ℝ) ≤ (2*W+3)^n * (Real.log H)^(D*n) * (Q:ℝ)^n := by
  have hl := Real.one_le_rpow hH hD
  have hu : (gridRadius W H D:ℝ) < W*(Real.log H)^D + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg hW (zero_le_one.trans hl))
  rw [labels_card,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
    Real.rpow_mul_natCast (zero_le_one.trans hH),←mul_pow (2*W+3) ((Real.log H)^D)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply pow_le_pow_left₀ (Nat.cast_nonneg _)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
  linarith only [hl,hu]

theorem labels_card_polylog (n : ℕ) (hW : 0 ≤ W) (hH : 1 ≤ Real.log H) (hD : 0 ≤ D)
    [NeZero Q] {P : ℝ} (hQ : (Q:ℝ) ≤ (Real.log H)^P) :
    ((labels n W H D Q).card:ℝ) ≤ (2*W+3)^n * (Real.log H)^((D+P)*n) := by
  apply (labels_card_le n hW hH hD Q).trans
  rw [add_mul,Real.rpow_add (zero_lt_one.trans_le hH),Real.rpow_mul_natCast (zero_le_one.trans hH) P,
    ←mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hQ n)
    (mul_nonneg (by positivity) (Real.rpow_nonneg (zero_le_one.trans hH) _))

end
end MaynardArchGrid

namespace MaynardGridShell

open NumberField Finset MaynardCell MaynardMaximal MaynardIntegralCoordinates MaynardArchGrid
open scoped Classical nonZeroDivisors

noncomputable section

variable {K : Type} [Field K] [NumberField K]
  {n θ H : ℕ} {B r L : ℝ}

def strip (s r : ℝ) : Finset ℤ := Icc ⌈s-r⌉ ⌊s+r⌋

theorem mem_strip (s r : ℝ) (x : ℤ) : x ∈ strip s r ↔ |(x:ℝ)-s| ≤ r := by
  rw [strip,mem_Icc,Int.ceil_le,Int.le_floor,abs_le]
  constructor <;> intro h <;> constructor <;> linarith

theorem strip_card (s : ℝ) (hr : 0 ≤ r) : ((strip s r).card:ℝ) ≤ 2*r+1 := by
  rw [strip,Int.card_Icc]
  by_cases h : 0 ≤ (⌊s+r⌋ + 1 - ⌈s-r⌉:ℤ)
  · rw [←Int.cast_natCast,Int.toNat_of_nonneg h,Int.cast_sub,Int.cast_add,Int.cast_one]
    linarith only [Int.floor_le (s+r),Int.le_ceil (s-r)]
  · rw [Int.toNat_of_nonpos (not_le.mp h).le,Nat.cast_zero]
    positivity

theorem strip_count (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (I : (Ideal (𝓞 K))⁰)
    (hL : 0 < L) (hB : 1 ≤ B) (hr : 1 ≤ r) (i : Fin n) (s : ℝ) :
    (((coordinateBall hn E I (L*B)).filter
      (fun y => |(coordinates hn E y.val i:ℝ)-s| ≤ r)).card:ℝ) ≤
      (3*(2*L+1)^(n-1))*r*B^(n-1) := by
  let A := fun j : Fin n => if j=i then strip s r else strip 0 (L*B)
  have hi : ((coordinateBall hn E I (L*B)).filter
      (fun y => |(coordinates hn E y.val i:ℝ)-s| ≤ r)).card ≤ (Fintype.piFinset A).card := by
    apply card_le_card_of_injOn (fun y => coordinates hn E y.val)
    · intro y hy
      obtain ⟨hy,hs⟩ := mem_filter.mp hy
      apply Fintype.mem_piFinset.mpr
      intro j
      by_cases h : j=i
      · subst j
        simpa only [A,ite_eq_left (rfl : i=i),mem_strip] using hs
      · rw [show A j = strip 0 (L*B) from ite_eq_right h,mem_strip,sub_zero]
        exact (mem_coordinateBall hn E I _ _).mp hy j
    · exact fun _ _ _ _ h => Subtype.ext (coordinates_injective hn E h)
  apply (Nat.cast_le.mpr hi).trans
  rw [Fintype.card_piFinset,Nat.cast_prod,←mul_prod_erase _ _ (mem_univ i)]
  have hB' := zero_lt_one.trans_le hB
  have hr' := zero_lt_one.trans_le hr
  have hi' : ((A i).card:ℝ) ≤ 3*r := by
    rw [show A i = strip s r from ite_eq_left rfl]
    exact (strip_card s hr'.le).trans (by linarith)
  have hj (j : Fin n) (hj : j ∈ univ.erase i) : ((A j).card:ℝ) ≤ (2*L+1)*B := by
    rw [show A j = strip 0 (L*B) from ite_eq_right (mem_erase.mp hj).1]
    exact (strip_card 0 (mul_pos hL hB').le).trans (by linarith)
  apply (mul_le_mul hi' (prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) hj)
    (prod_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)).trans_eq
  rw [prod_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,mul_pow]
  ring

def edges (L B : ℝ) (H : ℕ) (D : ℝ) (c : Fin n → ℤ) (i : Fin n) : Fin 4 → ℝ :=
  ![-(L*B),L*B,(c i:ℝ)*(B/(Real.log H)^D),((c i:ℝ)+1)*(B/(Real.log H)^D)]

def boundary (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (I : (Ideal (𝓞 K))⁰)
    (L B : ℝ) (H : ℕ) (D : ℝ) (c : Fin n → ℤ) (r : ℝ) : Finset ↥I.val :=
  (coordinateBall hn E I (L*B)).filter fun y =>
    ∃ i j, |(coordinates hn E y.val i:ℝ) - edges L B H D c i j| ≤ r

def boundaryConstant (n : ℕ) (L : ℝ) : ℝ := (n:ℝ)*4*(3*(2*L+1)^(n-1))

theorem boundary_count (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (I : (Ideal (𝓞 K))⁰)
    (hL : 0 < L) (hB : 1 ≤ B) (hr : 1 ≤ r) (H : ℕ) (D : ℝ) (c : Fin n → ℤ) :
    ((boundary hn E I L B H D c r).card:ℝ) ≤ boundaryConstant n L*r*B^(n-1) := by
  let S := fun p : Fin n × Fin 4 => (coordinateBall hn E I (L*B)).filter fun y =>
    |(coordinates hn E y.val p.1:ℝ) - edges L B H D c p.1 p.2| ≤ r
  have hs : boundary hn E I L B H D c r ⊆ univ.biUnion S := by
    intro y hy
    obtain ⟨hy,i,j,h⟩ := mem_filter.mp hy
    exact mem_biUnion.mpr ⟨(i,j),mem_univ _,mem_filter.mpr ⟨hy,h⟩⟩
  apply (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)).trans
  rw [Nat.cast_sum]
  apply (sum_le_sum (fun p _ => strip_count hn E I hL hB hr p.1 (edges L B H D c p.1 p.2))).trans_eq
  simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_mul,Nat.cast_ofNat,boundaryConstant]
  ring

theorem interior_stable (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (I : (Ideal (𝓞 K))⁰)
    (hB : 0 < B) (hH : 1 < H) (D : ℝ) (c : Fin n → ℤ) {x y : ↥I.val}
    (hy : y ∈ coordinateBall hn E I (L*B)) (hgrid : grid B H D (coordinates hn E y.val) = c)
    (hi : y ∉ boundary hn E I L B H D c r)
    (hclose : ∀ i, |(coordinates hn E x.val i:ℝ) - (coordinates hn E y.val i:ℝ)| ≤ r) :
    x ∈ coordinateBall hn E I (L*B) ∧ grid B H D (coordinates hn E x.val) = c := by
  have hsep (i : Fin n) (j : Fin 4) :
      r < |(coordinates hn E y.val i:ℝ) - edges L B H D c i j| :=
    lt_of_not_ge (fun h => hi (mem_filter.mpr ⟨hy,i,j,h⟩))
  have hx (i : Fin n) : |(coordinates hn E x.val i:ℝ)| ≤ L*B ∧
      (c i:ℝ)*(B/(Real.log H)^D) ≤ (coordinates hn E x.val i:ℝ) ∧
      (coordinates hn E x.val i:ℝ) < ((c i:ℝ)+1)*(B/(Real.log H)^D) := by
    obtain ⟨hlo,hhi⟩ := abs_le.mp ((mem_coordinateBall hn E I _ y).mp hy i)
    obtain ⟨hgl,hgu⟩ := (grid_mem_iff hB hH D _ _).mp hgrid i
    obtain ⟨hl,hu⟩ := abs_le.mp (hclose i)
    have h₁ : r < |(coordinates hn E y.val i:ℝ)- -(L*B)| := hsep i 0
    have h₂ : r < |(coordinates hn E y.val i:ℝ)-L*B| := hsep i 1
    have h₃ : r < |(coordinates hn E y.val i:ℝ)-(c i:ℝ)*(B/(Real.log H)^D)| := hsep i 2
    have h₄ : r < |(coordinates hn E y.val i:ℝ)-((c i:ℝ)+1)*(B/(Real.log H)^D)| := hsep i 3
    rw [abs_of_nonneg (sub_nonneg.mpr hlo)] at h₁
    rw [abs_of_nonpos (sub_nonpos.mpr hhi)] at h₂
    rw [abs_of_nonneg (sub_nonneg.mpr hgl)] at h₃
    rw [abs_of_nonpos (sub_nonpos.mpr hgu.le)] at h₄
    exact ⟨abs_le.mpr ⟨by linarith only [hl,h₁],by linarith only [hu,h₂]⟩,
      by linarith only [hl,h₃],by linarith only [hu,h₄]⟩
  exact ⟨(mem_coordinateBall hn E I _ x).mpr fun i => (hx i).1,
    (grid_mem_iff hB hH D _ _).mpr fun i => (hx i).2⟩

end
end MaynardGridShell

namespace MaynardGridShell

open NumberField CMGold Finset MaynardMixedModes MaynardClassOrbit MaynardIntegralCoordinates
open MaynardAverageAlgebra MaynardMaximal MaynardBilinear Metric
open scoped Classical nonZeroDivisors

noncomputable section

variable {K : Type} [Field K] [NumberField K]
  {n θ : ℕ} {B T X F R w : ℝ} {S : Set (Arch K)}

def shellCut (S : Set (Arch K)) (T : ℝ) (x : Arch K) : ℂ :=
  if S.Nonempty then ((max (1-T*infDist x S) 0:ℝ):ℂ) else 0

theorem shellCut_range (S : Set (Arch K)) (hT : 0 ≤ T) (x : Arch K) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ shellCut S T x = r := by
  by_cases h : S.Nonempty
  · refine ⟨max (1-T*infDist x S) 0,le_max_right _ _,max_le (sub_le_self _ (mul_nonneg hT infDist_nonneg)) zero_le_one,?_⟩
    rw [shellCut,ite_eq_left h]
  · exact ⟨0,le_rfl,zero_le_one,by rw [shellCut,ite_eq_right h,Complex.ofReal_zero]⟩

theorem shellCut_one {x : Arch K} (hx : x ∈ S) (T : ℝ) : shellCut S T x = 1 := by
  rw [shellCut,ite_eq_left (show S.Nonempty from ⟨x,hx⟩),infDist_zero_of_mem hx,mul_zero,
    sub_zero,max_eq_left zero_le_one,Complex.ofReal_one]

theorem shellCut_near (hT : 0 < T) {x : Arch K} (hx : shellCut S T x ≠ 0) :
    ∃ y ∈ S, ‖x-y‖ < 1/T := by
  have hs : S.Nonempty := by
    by_contra h
    exact hx (by rw [shellCut,ite_eq_right h])
  have hd : infDist x S < 1/T := by
    rw [lt_div_iff₀ hT,mul_comm]
    by_contra! h
    exact hx (by rw [shellCut,ite_eq_left hs,max_eq_right (sub_nonpos.mpr h),Complex.ofReal_zero])
  obtain ⟨y,hy,h⟩ := (infDist_lt_iff hs).mp hd
  exact ⟨y,hy,by rwa [dist_eq_norm] at h⟩

theorem shellCut_weight (hT : 1 ≤ T) (hs : ∀ y ∈ S, ‖y‖ + 1 ≤ T) :
    ShellWeight (shellCut S T) T := by
  have ht := zero_lt_one.trans_le hT
  constructor
  · intro x hx
    by_contra h
    obtain ⟨y,hy,hd⟩ := shellCut_near ht h
    have h1 := div_le_self zero_le_one hT
    linarith only [hx,hs y hy,hd,h1,norm_sub_norm_le x y]
  · intro x
    obtain ⟨r,hr,hr',he⟩ := shellCut_range S ht.le x
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]
    exact hr'.trans hT
  · intro x y
    by_cases h : S.Nonempty
    · rw [shellCut,shellCut,ite_eq_left h,ite_eq_left h,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      apply (abs_max_sub_max_le_abs _ _ _).trans
      rw [sub_sub_sub_cancel_left,←mul_sub,abs_mul,abs_of_pos ht,abs_sub_comm]
      apply mul_le_mul_of_nonneg_left _ ht.le
      simpa only [Real.dist_eq,dist_eq_norm,NNReal.coe_one,one_mul,Real.norm_eq_abs]
        using (lipschitz_infDist_pt S).dist_le_mul x y
    · rw [shellCut,shellCut,ite_eq_right h,ite_eq_right h,sub_zero,norm_zero]
      positivity

def radius (x : 𝓞 K) : ℝ := (nrm x:ℝ)^(1/(deg K:ℝ))

theorem radius_pow (x : 𝓞 K) : (radius x)^(deg K) = (nrm x:ℝ) := by
  rw [radius,one_div,Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (deg_pos K).ne']

theorem radius_pos {x : 𝓞 K} (hx : x ≠ 0) : 0 < radius x :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (nrm_eq_zero.not.mpr hx))) _

theorem radius_upper (x : 𝓞 K) : radius x ≤ ‖emb x‖ := by
  apply le_of_pow_le_pow_left₀ (deg_pos K).ne' (norm_nonneg _)
  rw [radius_pow]
  exact nrm_upper_of_emb_le (norm_nonneg _) (fun v => norm_le_pi_norm _ v)

theorem emb_recover {x : 𝓞 K} (hx : x ≠ 0) :
    radius x • normDir (emb x) = emb x := by
  rw [normDir_emb hx]
  exact smul_inv_smul₀ (radius_pos hx).ne' _

theorem quotient_norm (I : (Ideal (𝓞 K))⁰) (x : ↥I.val) :
    (nrm x.val:ℝ) = ((quotientIdeal I x).absNorm:ℝ)*(I.val.absNorm:ℝ) := by
  rw [←absNorm_spanI,←quotientIdeal_mul,map_mul,Nat.cast_mul]

theorem quotient_ne (I : (Ideal (𝓞 K))⁰) (x : ↥I.val) :
    quotientIdeal I x ≠ 0 ↔ x.val ≠ 0 := by
  rw [Ne,quotientIdeal_eq_iff,zero_mul,eq_comm,spanI_eq_zero]

theorem radius_near (I : (Ideal (𝓞 K))⁰) {x y : ↥I.val} (hw : 0 < w)
    (hx : x.val ≠ 0) (hy : y.val ≠ 0)
    (he : normCode w (quotientIdeal I x) = normCode w (quotientIdeal I y)) :
    radius x.val ≤ (1+w)*radius y.val := by
  have h := (normCode_near hw ((quotient_ne I y).mpr hy) ((quotient_ne I x).mpr hx) he).1
  have hr := radius_pos hy
  have h1 : 1 ≤ 1+w := le_add_of_nonneg_right hw.le
  apply le_of_pow_le_pow_left₀ (deg_pos K).ne' (by positivity)
  rw [mul_pow,radius_pow,radius_pow,quotient_norm,quotient_norm,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply h.le.trans
  rw [mul_comm ((1+w)^deg K)]
  exact mul_le_mul_of_nonneg_left (le_self_pow₀ h1 (deg_pos K).ne') (Nat.cast_nonneg _)

theorem direction_distance (I : (Ideal (𝓞 K))⁰) {x y : ↥I.val} (hw : 0 < w) (hw' : w ≤ 1)
    (hx : x.val ≠ 0) (hy : y.val ≠ 0)
    (he : normCode w (quotientIdeal I x) = normCode w (quotientIdeal I y))
    (hwT : w ≤ 1/T) (hnear : ‖normDir (emb x.val)-normDir (emb y.val)‖ ≤ 1/T) :
    ‖emb x.val-emb y.val‖ ≤ 3 * ‖emb y.val‖ / T := by
  have hp := radius_pos hx
  have hq := radius_pos hy
  have hl := radius_near I hw hx hy he
  have hu := radius_near I hw hy hx he.symm
  have hb : radius x.val ≤ 2 * ‖emb y.val‖ := hl.trans (mul_le_mul (by linarith)
    (radius_upper _) hq.le (by norm_num))
  have hd : |radius x.val-radius y.val| ≤ w * radius y.val := by
    rw [abs_le]
    constructor
    · rcases le_total (radius x.val) (radius y.val) with h|h
      · linarith only [hu,mul_le_mul_of_nonneg_left h hw.le]
      · linarith only [h,mul_pos hw hq]
    · linarith only [hl]
  have hnorm : radius y.val * ‖normDir (emb y.val)‖ = ‖emb y.val‖ := by
    rw [←norm_smul_of_nonneg hq.le,emb_recover hy]
  have heq : emb x.val-emb y.val =
      radius x.val • (normDir (emb x.val)-normDir (emb y.val)) +
      (radius x.val-radius y.val) • normDir (emb y.val) := by
    rw [smul_sub,sub_smul,emb_recover hx,emb_recover hy]
    abel
  rw [heq]
  apply (norm_add_le ..).trans
  rw [norm_smul_of_nonneg hp.le,norm_smul,Real.norm_eq_abs]
  calc
    _ ≤ 2*‖emb y.val‖*(1/T) + w*radius y.val*‖normDir (emb y.val)‖ :=
      (add_le_add (mul_le_mul hb hnear (norm_nonneg _) (by positivity))
        (mul_le_mul_of_nonneg_right hd (norm_nonneg _)))
    _ ≤ 2*‖emb y.val‖*(1/T) + 1/T*‖emb y.val‖ := by
      rw [mul_assoc w,hnorm]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hwT (norm_nonneg _))
    _ = _ := by ring

theorem emb_of_coordinates (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (x : 𝓞 K) (hR : 0 ≤ R) (hx : ∀ i, |(coordinates hn E x i:ℝ)| ≤ R) :
    ‖emb x‖ ≤ (n:ℝ)*max 1 (θ:ℝ)*R := by
  have hd : (1:ℝ) ≤ denominator hn E := by exact_mod_cast denominator_pos hn E
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro v
  have he : embedVector hn E (coordinates hn E x) = (denominator hn E:𝓞 K)*x := by
    rw [←coeffMap_full,coeffMap_coordinates,nsmul_eq_mul]
  have h := embedding_bound hn E _ R hx v.embedding
  rw [he] at h
  change ‖emb ((denominator hn E:𝓞 K)*x) v‖ ≤ _ at h
  rw [emb_mul,Pi.mul_apply,norm_mul,show ‖emb (denominator hn E:𝓞 K) v‖ =
    (denominator hn E:ℝ) by simp [emb]] at h
  exact (le_mul_of_one_le_left (norm_nonneg _) hd).trans h

theorem dir_bound (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (I : (Ideal (𝓞 K))⁰) (y : ↥I.val) (hB : 0 < B) (hX : 0 < X)
    (hsmall : (B/X)^n < ((quotientIdeal I y).absNorm:ℝ))
    (hy : ‖emb y.val‖ ≤ F*B) :
    y.val ≠ 0 ∧ ‖normDir (emb y.val)‖ ≤ F*X := by
  have hnrm : (B/X)^n ≤ (nrm y.val:ℝ) := by
    rw [quotient_norm]
    exact hsmall.le.trans (le_mul_of_one_le_right (Nat.cast_nonneg _)
      (by exact_mod_cast (show 1 ≤ I.val.absNorm from Ideal.absNorm_pos_of_nonZeroDivisors I)))
  have hy0 : y.val ≠ 0 := nrm_eq_zero.not.mp
    (Nat.cast_pos.mp ((pow_pos (div_pos hB hX) n).trans_le hnrm)).ne'
  have hdeg : deg K = n := (deg_eq K).trans
    (E.toLinearEquiv.finrank_eq.symm.trans (MaynardPureNorm.radical_finrank hn θ))
  have hr : B/X ≤ radius y.val := by
    apply le_of_pow_le_pow_left₀ (deg_pos K).ne' (radius_pos hy0).le
    rw [radius_pow,hdeg]
    exact hnrm
  refine ⟨hy0,?_⟩
  apply le_of_mul_le_mul_left _ (div_pos hB hX)
  apply (mul_le_mul_of_nonneg_right hr (norm_nonneg (normDir (emb y.val)))).trans
  rw [←norm_smul_of_nonneg (radius_pos hy0).le,emb_recover hy0]
  exact hy.trans_eq (by field_simp)

theorem box_geometry (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K) {L : ℝ} (hL : 0 < L) :
    ∃ G : ℝ, 1 ≤ G ∧ ∀ {X B w : ℝ}, G ≤ X → 0 < B → 0 < w → w ≤ 1/X^2 →
    ∀ (I : (Ideal (𝓞 K))⁰) (y : ↥I.val),
      (∀ i, |(coordinates hn E y.val i:ℝ)| ≤ L*B) →
      (B/X)^n < ((quotientIdeal I y).absNorm:ℝ) →
      ‖normDir (emb y.val)‖+1 ≤ X^2 ∧
      ∀ x : ↥I.val, x.val ≠ 0 →
      normCode w (quotientIdeal I x) = normCode w (quotientIdeal I y) →
      ‖normDir (emb x.val)-normDir (emb y.val)‖ ≤ 1/X^2 →
      ∀ i, |(coordinates hn E x.val i:ℝ)-(coordinates hn E y.val i:ℝ)| ≤ B/X := by
  obtain ⟨P,hP,hcoord⟩ := coordinates_bound hn E
  let F := (n:ℝ)*max 1 (θ:ℝ)*L
  have hF : 0 < F := by unfold F; positivity
  have hp := zero_lt_one.trans_le hP
  let G := max (F+1) (3*P*F)
  have hG : F+1 ≤ G := le_max_left ..
  have hG' : 1 ≤ G := (le_add_of_nonneg_left hF.le).trans hG
  refine ⟨G,hG',?_⟩
  intro X B w hX hB hw hw' I y hy hs
  have hx := hG'.trans hX
  have hx' := zero_lt_one.trans_le hx
  have hu : ‖emb y.val‖ ≤ F*B :=
    (emb_of_coordinates hn E y.val (by positivity) hy).trans_eq (mul_assoc ..).symm
  obtain ⟨hy0,hdir⟩ := dir_bound hn E I y hB hx' hs hu
  constructor
  · calc
      _ ≤ (F+1)*X := by rw [add_mul,one_mul]; exact add_le_add hdir hx
      _ ≤ _ := by rw [sq]; exact mul_le_mul_of_nonneg_right (hG.trans hX) hx'.le
  intro x hx0 he hd i
  have hw1 := hw'.trans (div_le_self zero_le_one (one_le_pow₀ hx))
  have hdist := direction_distance I hw hw1 hx0 hy0 he hw' hd
  rw [←Int.cast_sub,←Pi.sub_apply,←map_sub]
  apply (hcoord (x.val-y.val) i).trans
  rw [emb_sub]
  calc
    _ ≤ P*(3*(F*B)/X^2) :=
      mul_le_mul_of_nonneg_left (hdist.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hu (by norm_num)) (sq_nonneg X))) hp.le
    _ = (3*P*F)*B/X^2 := by ring
    _ ≤ X*B/X^2 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((le_max_right ..).trans hX) hB.le) (sq_nonneg X)
    _ = B/X := by field_simp

end
end MaynardGridShell

namespace MaynardGridShell

open NumberField CMGold Finset Filter MaynardCell MaynardMaximal MaynardIntegralCoordinates
open MaynardClassOrbit MaynardBilinear MaynardMixedModes MaynardArchGrid
open scoped Classical nonZeroDivisors

noncomputable section

variable {K : Type} [Field K] [NumberField K] {n θ H : ℕ} {B C L T w X a : ℝ}

structure ShellApprox (I : (Ideal (𝓞 K))⁰) (Y : Finset ↥I.val) (w T : ℝ)
    (F : ℤ → Arch K → ℂ) (Bad : Finset ↥I.val) : Prop where
  weight : ∀ j, ShellWeight (F j) T
  bound : ∀ j x, ‖F j x‖ ≤ 1
  real_range : ∀ j x, ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ F j x = r
  subset : Bad ⊆ Y
  support : ∀ y : ↥I.val, F (normCode w (quotientIdeal I y)) (normDir (emb y.val)) ≠ 0 → y ∈ Y
  one : ∀ y ∈ Y, y ∉ Bad → F (normCode w (quotientIdeal I y)) (normDir (emb y.val)) = 1

namespace ShellApprox

variable {I : (Ideal (𝓞 K))⁰} {Y Bad : Finset ↥I.val} {F : ℤ → Arch K → ℂ}

theorem zero (h : ShellApprox I Y w T F Bad) (y : ↥I.val) (hy : y ∉ Y) :
    F (normCode w (quotientIdeal I y)) (normDir (emb y.val)) = 0 :=
  not_ne_iff.mp (fun hh => hy (h.support y hh))

theorem error (h : ShellApprox I Y w T F Bad) (y : ↥I.val) :
    ‖(if y ∈ Y then (1:ℂ) else 0) - F (normCode w (quotientIdeal I y)) (normDir (emb y.val))‖ ≤
      if y ∈ Bad then (1:ℝ) else 0 := by
  by_cases hy : y ∈ Y
  · rw [ite_eq_left hy]
    by_cases hb : y ∈ Bad
    · rw [ite_eq_left hb]
      obtain ⟨r,hr,hr',he⟩ := h.real_range (normCode w (quotientIdeal I y)) (normDir (emb y.val))
      rw [he,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hr')]
      exact sub_le_self _ hr
    · rw [ite_eq_right hb,h.one y hy hb,sub_self,norm_zero]
  · rw [ite_eq_right hy,h.zero y hy,sub_self,norm_zero,ite_eq_right (mt (@h.subset y) hy)]

end ShellApprox

variable (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (I : (Ideal (𝓞 K))⁰)

def gridCell (L B : ℝ) (H : ℕ) (D : ℝ) (c : Fin n → ℤ) : Finset ↥I.val :=
  (coordinateBall hn E I (L*B)).filter fun y => grid B H D (coordinates hn E y.val) = c

def exceptional (L B : ℝ) (H : ℕ) (D : ℝ) (c : Fin n → ℤ) (r : ℝ) : Finset ↥I.val :=
  (gridCell hn E I L B H D c).filter fun y =>
    y ∈ boundary hn E I L B H D c r ∨ ((quotientIdeal I y).absNorm:ℝ) ≤ r^n

theorem exceptional_count (hL : 0 < L) :
    ∃ Q : ℝ, 0 < Q ∧ ∀ B r : ℝ, 1 ≤ r → r ≤ B →
      ∀ (H : ℕ) (D : ℝ) (c : Fin n → ℤ),
      ((exceptional hn E I L B H D c r).card:ℝ) ≤ Q*r*B^(n-1) := by
  obtain ⟨C,hC,hcount⟩ := small_norm_count hn E I hL
  have hQ : 0 < boundaryConstant n L := by unfold boundaryConstant; positivity
  refine ⟨boundaryConstant n L + C,add_pos hQ hC,?_⟩
  intro B r hr hrB H D c
  let small := (coordinateBall hn E I (L*B)).filter
    (fun y => ((quotientIdeal I y).absNorm:ℝ) ≤ r^n)
  have hs : exceptional hn E I L B H D c r ⊆ boundary hn E I L B H D c r ∪ small := by
    intro y hy
    obtain ⟨hm,hd⟩ := mem_filter.mp hy
    exact mem_union.mpr (hd.imp_right fun h => mem_filter.mpr ⟨(mem_filter.mp hm).1,h⟩)
  apply (Nat.cast_le.mpr ((card_le_card hs).trans (card_union_le ..))).trans
  rw [Nat.cast_add,add_mul,add_mul]
  exact add_le_add (boundary_count hn E I hL (hr.trans hrB) hr H D c) (hcount B r hr hrB)

private theorem dir_near_nonzero {x y : 𝓞 K} (hy : y ≠ 0) (hT : 1 ≤ T)
    (h : ‖normDir (emb x)-normDir (emb y)‖ < 1/T) : x ≠ 0 := by
  intro hx
  have h0 : normDir (emb x) = 0 := by
    rw [hx,normDir,show emb (0 : 𝓞 K) = 0 by ext; simp [emb],smul_zero]
  rw [h0,zero_sub,norm_neg] at h
  have he := mul_lt_mul_of_pos_left (h.trans_le (div_le_self zero_le_one hT)) (radius_pos hy)
  rw [←norm_smul_of_nonneg (radius_pos hy).le,emb_recover hy,mul_one] at he
  exact (radius_upper y).not_gt he

theorem finite_grid_shell (hL : 0 < L) :
    ∃ G : ℝ, 1 ≤ G ∧ ∀ X B w : ℝ, G ≤ X → 0 < B → 0 < w → w ≤ 1/X^2 →
      ∀ H : ℕ, 1 < H → ∀ (D : ℝ) (c : Fin n → ℤ),
      ∃ F : ℤ → Arch K → ℂ, ShellApprox I (gridCell hn E I L B H D c) w (X^2) F
        (exceptional hn E I L B H D c (B/X)) := by
  obtain ⟨G,hG,hgeom⟩ := box_geometry hn E hL
  refine ⟨G,hG,?_⟩
  intro X B w hX hB hw hw' H hH D c
  let Y := gridCell hn E I L B H D c
  let Bad := exceptional hn E I L B H D c (B/X)
  let S := fun j : ℤ => {z : Arch K | ∃ y ∈ Y, y ∉ Bad ∧
    normCode w (quotientIdeal I y) = j ∧ normDir (emb y.val) = z}
  have hx := hG.trans hX
  have hx' := zero_lt_one.trans_le hx
  have hT := one_le_pow₀ (n:=2) hx
  have hgood (y : ↥I.val) (hy : y ∈ Y) (hg : y ∉ Bad) :
      y ∉ boundary hn E I L B H D c (B/X) ∧
      (B/X)^n < ((quotientIdeal I y).absNorm:ℝ) :=
    ⟨fun h => hg (mem_filter.mpr ⟨hy,Or.inl h⟩),
      lt_of_not_ge fun h => hg (mem_filter.mpr ⟨hy,Or.inr h⟩)⟩
  have hcoord (y : ↥I.val) (hy : y ∈ Y) :=
    (mem_coordinateBall hn E I _ y).mp (mem_filter.mp hy).1
  refine ⟨fun j => shellCut (S j) (X^2),?_,?_,?_,filter_subset ..,?_,?_⟩
  · intro j
    apply shellCut_weight hT
    rintro z ⟨y,hy,hg,_,rfl⟩
    exact (hgeom hX hB hw hw' I y (hcoord y hy) (hgood y hy hg).2).1
  · intro j z
    obtain ⟨r,hr,hr',he⟩ := shellCut_range (S j) (sq_nonneg X) z
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]
    exact hr'
  · exact fun j => shellCut_range (S j) (sq_nonneg X)
  · intro x h
    obtain ⟨z,⟨y,hy,hg,he,rfl⟩,hd⟩ := shellCut_near (zero_lt_one.trans_le hT) h
    obtain ⟨hbd,hnorm⟩ := hgood y hy hg
    have hy0 : y.val ≠ 0 := (quotient_ne I y).mp (Ideal.absNorm_eq_zero_iff.not.mp
      (Nat.cast_pos.mp ((pow_pos (div_pos hB hx') n).trans hnorm)).ne')
    have hx0 := dir_near_nonzero hy0 hT hd
    have hclose := (hgeom hX hB hw hw' I y (hcoord y hy) hnorm).2 x hx0 he.symm hd.le
    obtain ⟨hmem,hgrid⟩ := mem_filter.mp hy
    exact mem_filter.mpr (interior_stable hn E I hB hH D c hmem hgrid hbd hclose)
  · intro y hy hg
    exact shellCut_one (S:=S (normCode w (quotientIdeal I y))) ⟨y,hy,hg,rfl,rfl⟩ _

private theorem boundary_scale (hn : 0 < n) (R : ℝ) {Q t : ℝ} (hQ : Q ≤ t)
    (ht : 1 ≤ t) (hB : 0 < B) :
    Q*(B/t^(max 1 (R+1)))*B^(n-1) ≤ B^n/t^R := by
  have ht' := zero_lt_one.trans_le ht
  have hpow : Q*t^R ≤ t^(max 1 (R+1)) := by
    apply (mul_le_mul_of_nonneg_right hQ (show 0 ≤ t^R by positivity)).trans
    rw [mul_comm,← Real.rpow_add_one ht'.ne']
    exact Real.rpow_le_rpow_of_exponent_le ht (le_max_right ..)
  rw [le_div_iff₀ (Real.rpow_pos_of_pos ht' R)]
  calc
    _ = Q*t^R * (B^n/t^(max 1 (R+1))) := by
      rw [show B^n = B*B^(n-1) by rw [←pow_succ',Nat.sub_add_cancel hn]]
      ring
    _ ≤ t^(max 1 (R+1)) * (B^n/t^(max 1 (R+1))) :=
      mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = _ := by field_simp

theorem precise_grid_shell (hL : 0 < L) (ha : 0 < a) (R : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ B : ℝ, (H:ℝ)^a ≤ B →
      ∀ D w : ℝ, 0 < w → w ≤ 1/(Real.log H)^(2*max 1 (R+1)) →
      ∀ c : Fin n → ℤ,
      let Bad := exceptional hn E I L B H D c (B/(Real.log H)^(max 1 (R+1)))
      (Bad.card:ℝ) ≤ B^n/(Real.log H)^R ∧
        ∃ F : ℤ → Arch K → ℂ, ShellApprox I (gridCell hn E I L B H D c)
          w ((Real.log H)^(2*max 1 (R+1))) F Bad := by
  let P := max 1 (R+1)
  have hP : 1 ≤ P := le_max_left ..
  obtain ⟨Q,_,hcount⟩ := exceptional_count hn E I hL
  obtain ⟨G,hG,hgood⟩ := finite_grid_shell hn E I hL
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hl := Real.tendsto_log_atTop.comp ht
  have hpow := (isLittleO_log_rpow_rpow_atTop P ha).bound zero_lt_one
  filter_upwards [ht.eventually hpow,hl.eventually_ge_atTop G,hl.eventually_ge_atTop Q,
    eventually_gt_atTop (1:ℕ)] with H hp hg hq hH
  intro B hsize D w hw hw' c Bad
  let X := (Real.log H)^P
  have hlog : 1 ≤ Real.log H := hG.trans hg
  have hlog' := zero_lt_one.trans_le hlog
  have hX : G ≤ X := (show G ≤ Real.log H from hg).trans
    ((Real.rpow_one _).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hlog hP))
  have hX₁ := hG.trans hX
  have hx := zero_lt_one.trans_le hX₁
  have hXB : X ≤ B := by
    change ‖(Real.log H)^P‖ ≤ 1 * ‖(H:ℝ)^a‖ at hp
    rw [one_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (Real.log H)^P),
      Real.norm_of_nonneg (by positivity : 0 ≤ (H:ℝ)^a)] at hp
    exact hp.trans hsize
  have hB := hx.trans_le hXB
  have hsq : (Real.log H)^(2*max 1 (R+1)) = X^2 := by
    rw [mul_comm (2:ℝ),Real.rpow_mul hlog'.le,Real.rpow_two]
  constructor
  · exact (hcount B (B/X) ((one_le_div hx).mpr hXB) (div_le_self hB.le hX₁) H D c).trans
      (boundary_scale hn R hq hlog hB)
  · rw [hsq] at hw' ⊢
    exact hgood X B w hX hB hw hw' H hH D c

theorem grid_shell (hL : 0 < L) (ha : 0 < a) (R : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ B : ℝ, (H:ℝ)^a ≤ B →
      ∀ D w : ℝ, 0 < w → w ≤ 1/(Real.log H)^(2*max 1 (R+1)) →
      ∀ c : Fin n → ℤ, ∃ (F : ℤ → Arch K → ℂ) (Bad : Finset ↥I.val),
        (Bad.card:ℝ) ≤ B^n/(Real.log H)^R ∧
          ShellApprox I (gridCell hn E I L B H D c) w ((Real.log H)^(2*max 1 (R+1))) F Bad := by
  filter_upwards [precise_grid_shell hn E I hL ha R] with H h
  intro B hsize D w hw hw' c
  obtain ⟨hb,F,hF⟩ := h B hsize D w hw hw' c
  exact ⟨F,_,hb,hF⟩

theorem inside_shell (hC : 0 < C) (ha : 0 < a) (R : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ A : ℝ, 1 ≤ A → (H:ℝ)^a ≤ (H:ℝ)/A →
      ∀ D w : ℝ, 0 < w → w ≤ 1/(Real.log H)^(2*max 1 (R+1)) →
      ∀ c : Fin n → ℤ, ∃ (F : ℤ → Arch K → ℂ) (Bad : Finset ↥I.val),
        (Bad.card:ℝ) ≤ ((H:ℝ)/A)^n/(Real.log H)^R ∧
          ShellApprox I ((insideBall hn E I A C H).filter
            (fun y => grid ((H:ℝ)/A) H D (coordinates hn E y.val) = c))
            w ((Real.log H)^(2*max 1 (R+1))) F Bad := by
  have hI : (0:ℝ) < I.val.absNorm := Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors I)
  filter_upwards [grid_shell hn E I (mul_pos hC hI) ha R] with H h
  intro A _ hsize D w hw hw' c
  rw [insideBall,mul_div_assoc]
  exact h _ hsize D w hw hw' c

end
end MaynardGridShell
