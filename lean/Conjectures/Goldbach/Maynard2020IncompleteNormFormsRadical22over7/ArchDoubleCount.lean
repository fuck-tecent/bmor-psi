import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.ArchMinorParameters
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.ReducedKernelTail
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.NiceKernelBasis
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.DoubleKernel

/- Adapted for the range 3*k < n from Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.ArchDoubleCount (goldbach-proofs, commit 2089407, Apache-2.0). -/

namespace MaynardKernelArch

open Module Finset MaynardReducedKernel MaynardReducedBasis MaynardLattice
  MaynardArchParameters MaynardMinorModel MaynardBivariateMinor
open scoped Classical

noncomputable section

variable {n k m θ : ℕ} {U : Matrix (Fin k) (Fin n) ℤ}
  {b c : Basis (Fin m) ℤ U.mulVecLin.ker} {A B C H : ℝ}

def smallPairs (U : Matrix (Fin k) (Fin n) ℤ) (hkn : k ≤ n) (θ : ℕ) (B C H : ℝ) :
    Finset ((Fin n → ℤ) × (Fin n → ℤ)) :=
  (points U B ×ˢ points U C).filter fun w =>
    ∀ j : Cols k n, |(((pairRows hkn θ w).submatrix id j).det : ℝ)| ≤ H

def width (r : ℕ) : ℝ := ((2*r+1:ℕ):ℝ)

def others (s t : Fin m → ℝ) (i u : Fin m) : ℝ :=
  (∏ j ∈ univ.erase i, s j) * ∏ j ∈ univ.erase u, t j

def starts (r s : Fin m → ℕ) : Params m → ℤ :=
  Sum.elim (fun i => -(r i:ℤ)) (fun i => -(s i:ℤ))

def sides (r s : Fin m → ℕ) : Params m → ℕ :=
  Sum.elim (fun i => 2*r i+1) (fun i => 2*s i+1)

private theorem interval_mem {t : ℤ} {r : ℕ} (h : |t| ≤ (r:ℤ)) :
    t ∈ interval (-(r:ℤ)) (2*r+1) := by
  rw [interval,mem_Ico]
  have h' := abs_le.mp h
  omega

private theorem transfer (c : Basis (Fin m) ℤ U.mulVecLin.ker) (hkn : k ≤ n) (θ : ℕ)
    (r s : Fin m → ℕ)
    (hr : ∀ x : ↥(points U B), ∀ i, |pointCoefficients c x i| ≤ (r i:ℤ))
    (hs : ∀ y : ↥(points U C), ∀ i, |pointCoefficients c y i| ≤ (s i:ℤ)) (H : ℝ) :
    (smallPairs U hkn θ B C H).card ≤
      (nearPairs hkn θ (kernelColumns U c).col (starts r s) (sides r s) H).card := by
  apply le_trans _ (card_image_le (f:=decode c))
  apply card_le_card
  rintro ⟨x,y⟩ hxy
  obtain ⟨hp,hsmall⟩ := mem_filter.mp hxy
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  let x' : ↥(points U B) := ⟨x,hx⟩
  let y' : ↥(points U C) := ⟨y,hy⟩
  let z : Params m → ℤ := Sum.elim (pointCoefficients c x') (pointCoefficients c y')
  have he : decode c z = (x,y) := Prod.ext (reconstruct_point c x') (reconstruct_point c y')
  refine mem_image.mpr ⟨z,mem_filter.mpr ⟨?_,?_⟩,he⟩
  · apply Fintype.mem_piFinset.mpr
    intro l
    cases l with
    | inl i => exact interval_mem (hr x' i)
    | inr i => exact interval_mem (hs y' i)
  · rw [← pairRows_decode hkn θ c z,he]
    exact hsmall

private theorem remaining_prod (r s : Fin m → ℕ) (i u : Fin m) :
    (∏ l ∈ remaining i u, (sides r s l:ℝ)) =
      others (fun j => width (r j)) (fun j => width (s j)) i u := by
  rw [← Fintype.prod_ite_mem (remaining i u) (fun l => (sides r s l:ℝ)),
    Fintype.prod_sum_type, others,
    ← Fintype.prod_ite_mem (univ.erase i) (fun j => width (r j)),
    ← Fintype.prod_ite_mem (univ.erase u) (fun j => width (s j))]
  simp [remaining,sides,width]

private theorem box_card (r s : Fin m → ℕ) (i u : Fin m) :
    ((parameterBox (starts r s) (sides r s)).card : ℝ) =
      others (fun j => width (r j)) (fun j => width (s j)) i u *
        (width (r i) * width (s u)) := by
  rw [parameterBox,Fintype.card_piFinset,Nat.cast_prod,Fintype.prod_sum_type]
  simp only [interval_card,sides,Sum.elim_inl,Sum.elim_inr]
  change (∏ j, width (r j)) * (∏ j, width (s j)) = _
  rw [← prod_erase_mul univ (fun j => width (r j)) (mem_univ i),
    ← prod_erase_mul univ (fun j => width (s j)) (mem_univ u),others]
  ring

def pairFactor (k : ℕ) (r s : ℕ) (R : ℝ) : ℝ :=
  min (width r * width s)
    (26*(k:ℝ)^2 * (width r + width s + (1+(Nat.log 2 (2*s+1):ℝ))*R))

theorem count_from_coordinates (c : Basis (Fin m) ℤ U.mulVecLin.ker)
    (hk : 0 < k) (hkn : k ≤ n) (θ : ℕ) (r s : Fin m → ℕ)
    (hr : ∀ x : ↥(points U B), ∀ i, |pointCoefficients c x i| ≤ (r i:ℤ))
    (hs : ∀ y : ↥(points U C), ∀ i, |pointCoefficients c y i| ≤ (s i:ℤ)) (hH : 0 ≤ H)
    (i u : Fin m) (j : Cols k n)
    (hc : directionMinor hkn θ (kernelColumns U c).col i u j ≠ 0) :
    ((smallPairs U hkn θ B C H).card:ℝ) ≤
      others (fun l => width (r l)) (fun l => width (s l)) i u *
        pairFactor k (r i) (s u)
          ((H/|(directionMinor hkn θ (kernelColumns U c).col i u j:ℝ)|)^((k:ℝ)⁻¹)) := by
  let v := (kernelColumns U c).col
  apply (Nat.cast_le.mpr (transfer c hkn θ r s hr hs H)).trans
  have h₁ := parameter_count hk hkn θ v (starts r s) (sides r s) hH i u j hc
  rw [remaining_prod] at h₁
  have h₂ : ((nearPairs hkn θ v (starts r s) (sides r s) H).card:ℝ) ≤
      ((parameterBox (starts r s) (sides r s)).card:ℝ) :=
    Nat.cast_le.mpr (card_le_card (filter_subset _ _))
  rw [box_card r s i u] at h₂
  have hp : 0 ≤ others (fun l => width (r l)) (fun l => width (s l)) i u :=
    mul_nonneg (prod_nonneg fun _ _ => Nat.cast_nonneg _) (prod_nonneg fun _ _ => Nat.cast_nonneg _)
  rw [pairFactor, mul_min_of_nonneg _ _ hp]
  exact le_min h₂ h₁

theorem count_radii (hb : IsReduced b) (hk : 0 < k) (hkn : k ≤ n) (θ : ℕ)
    (B C : ℝ) (hH : 0 ≤ H) (i u : Fin m) (j : Cols k n)
    (hc : directionMinor hkn θ (kernelColumns U b).col i u j ≠ 0) :
    ((smallPairs U hkn θ B C H).card:ℝ) ≤
      others (fun l => width (radii b B l)) (fun l => width (radii b C l)) i u *
        pairFactor k (radii b B i) (radii b C u)
          ((H/|(directionMinor hkn θ (kernelColumns U b).col i u j:ℝ)|)^((k:ℝ)⁻¹)) :=
  count_from_coordinates b hk hkn θ _ _ (pointCoefficients_bound hb)
    (pointCoefficients_bound hb) hH i u j hc

def rangeFactor (x z : ℝ) : ℝ := max 1 (x/z)

def coordRadii (b : Basis (Fin m) ℤ U.mulVecLin.ker) (A B : ℝ) (i : Fin m) : ℕ :=
  ⌊A*B / basisLength b i⌋₊

private theorem coord_bound (hA : 1 ≤ A)
    (hc : ∀ x : U.mulVecLin.ker, ∀ i,
      |((c.repr x i:ℤ):ℝ)| * basisLength b i ≤ A * ‖euclidean x.val‖)
    (x : ↥(points U B)) (i : Fin m) :
    |pointCoefficients c x i| ≤ (coordRadii b A B i:ℤ) := by
  let y : U.mulVecLin.ker := ⟨x.val,(mem_points.mp x.property).1⟩
  have h : |((pointCoefficients c x i:ℤ):ℝ)| ≤ A*B / basisLength b i := by
    apply (le_div_iff₀ (basisLength_pos b i)).mpr
    exact (hc y i).trans (mul_le_mul_of_nonneg_left (mem_points.mp x.property).2 (zero_le_one.trans hA))
  have hl : (pointCoefficients c x i).natAbs ≤ coordRadii b A B i :=
    Nat.le_floor (by rwa [Nat.cast_natAbs,Int.cast_abs])
  exact (Int.natCast_natAbs _).symm.le.trans (Int.ofNat_le.mpr hl)

private theorem width_bound (b : Basis (Fin m) ℤ U.mulVecLin.ker) (hA : 1 ≤ A) (hB : 0 ≤ B)
    (i : Fin m) :
    width (coordRadii b A B i) ≤ (1+2*A)*rangeFactor B (basisLength b i) := by
  have hA' := zero_le_one.trans hA
  have hfloor := Nat.floor_le (div_nonneg (mul_nonneg hA' hB) (basisLength_pos b i).le)
  rw [width,coordRadii,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
  rw [add_comm,add_mul,one_mul]
  apply add_le_add (le_max_left ..)
  rw [mul_assoc,mul_div_assoc] at *
  exact mul_le_mul_of_nonneg_left (hfloor.trans
    (mul_le_mul_of_nonneg_left (le_max_right ..) hA')) (by norm_num)

private theorem other_product_le (r : Fin m → ℕ) (f : Fin m → ℝ) (i : Fin m)
    {L : ℝ} (hf : ∀ j, width (r j) ≤ L*f j) :
    (∏ j ∈ univ.erase i, width (r j)) ≤ L^(m-1) * ∏ j ∈ univ.erase i, f j := by
  calc
    _ ≤ ∏ j ∈ univ.erase i, L*f j :=
      prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun j _ => hf j)
    _ = _ := by
      rw [prod_mul_distrib,prod_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]

private theorem other_sides_bound (b : Basis (Fin m) ℤ U.mulVecLin.ker)
    (hA : 1 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (i u : Fin m) :
    others (fun j => width (coordRadii b A B j)) (fun j => width (coordRadii b A C j)) i u ≤
      ((1+2*A)^(m-1))^2 * others (fun j => rangeFactor B (basisLength b j))
        (fun j => rangeFactor C (basisLength b j)) i u := by
  have h₁ := other_product_le (coordRadii b A B) _ i (width_bound b hA hB)
  have h₂ := other_product_le (coordRadii b A C) _ u (width_bound b hA hC)
  have hp (r : Fin m → ℕ) (j : Fin m) : 0 ≤ ∏ t ∈ univ.erase j, width (r t) :=
    prod_nonneg (fun _ _ => Nat.cast_nonneg _)
  unfold others
  exact (mul_le_mul h₁ h₂ (hp _ _) ((hp _ _).trans h₁)).trans_eq (by ring)

private theorem size_product_le {Z Y z : ℝ} (hZ : 0 < Z) (hY : 0 < Y)
    (hz : Z ≤ z) (hB : Z ≤ B) (hC : B ≤ C) (hD : 1 ≤ B*C/(Z*Y)) :
    rangeFactor B z * rangeFactor C z ≤ B*C/(Z*Y) * rangeFactor Y z := by
  have hzp := hZ.trans_le hz
  have hBp := hZ.trans_le hB
  have hCp := hBp.trans_le hC
  unfold rangeFactor
  by_cases h : C ≤ z
  · rw [max_eq_left ((div_le_one hzp).mpr (hC.trans h)), max_eq_left ((div_le_one hzp).mpr h),
      one_mul]
    exact one_le_mul_of_one_le_of_one_le hD (le_max_left ..)
  · rw [max_eq_right ((one_le_div hzp).mpr (le_of_not_ge h))]
    have hf : max 1 (B/z) ≤ B/Z := max_le ((one_le_div hZ).mpr hB)
      (div_le_div_of_nonneg_left hBp.le hZ hz)
    calc
      _ ≤ B/Z * (C/z) := mul_le_mul_of_nonneg_right hf (by positivity)
      _ = B*C/(Z*Y)*(Y/z) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right ..) (by positivity)

theorem prefix_product (z : Fin m → ℝ) (hp : ∀ j, 0 < z j) (hs : Monotone z)
    (u : Fin m) :
    (∏ j ∈ univ.erase u, rangeFactor (z u) (z j)) =
      (z u)^u.val / ∏ j ∈ Iio u, z j := by
  have hsub : Iio u ⊆ univ.erase u :=
    fun _ h => mem_erase.mpr ⟨(mem_Iio.mp h).ne,mem_univ _⟩
  calc
    _ = ∏ j ∈ Iio u, rangeFactor (z u) (z j) := by
      symm
      apply prod_subset hsub
      intro j _ hj
      have hle := le_of_not_gt (fun h => hj (mem_Iio.mpr h))
      exact max_eq_left ((div_le_one (hp j)).mpr (hs hle))
    _ = ∏ j ∈ Iio u, z u / z j := by
      apply prod_congr rfl
      intro j hj
      exact max_eq_right ((one_le_div (hp j)).mpr (hs (mem_Iio.mp hj).le))
    _ = _ := by rw [prod_div_distrib,prod_const,Fin.card_Iio]

theorem other_shape_bound (z : Fin m → ℝ) (hp : ∀ j, 0 < z j) (hs : Monotone z)
    (i u : Fin m) (hi : i.val = 0) (hB : z i ≤ B) (hC : B ≤ C)
    (hD : 1 ≤ B*C/(z i*z u)) :
    others (fun j => rangeFactor B (z j)) (fun j => rangeFactor C (z j)) i u ≤
      (B*C/(z i*z u))^(m-1) * ((z u)^u.val / ∏ j ∈ Iio u, z j) * (z i/B + z i/z u) := by
  let f := fun j => rangeFactor B (z j)
  let g := fun j => rangeFactor C (z j)
  let D := B*C/(z i*z u)
  have hzi := hp i
  have hzu := hp u
  have hBp := hzi.trans_le hB
  have hCp := hBp.trans_le hC
  have hfi : f i = B/z i := max_eq_right ((one_le_div hzi).mpr hB)
  have hfip : 0 < f i := zero_lt_one.trans_le (le_max_left ..)
  have heq : others f g i u * f i = (∏ j ∈ univ.erase u, f j*g j) * f u := by
    rw [others,prod_mul_distrib,mul_right_comm,prod_erase_mul _ _ (mem_univ i),
      mul_right_comm (∏ j ∈ univ.erase u, f j),prod_erase_mul _ _ (mem_univ u)]
  have hprod : 0 ≤ ∏ j ∈ univ.erase u, f j * g j := prod_nonneg fun j _ =>
    mul_nonneg (zero_le_one.trans (le_max_left ..)) (zero_le_one.trans (le_max_left ..))
  have hmajor : (∏ j ∈ univ.erase u, f j * g j) ≤
      D^(m-1) * ((z u)^u.val / ∏ j ∈ Iio u, z j) := by
    calc
      _ ≤ ∏ j ∈ univ.erase u, D*rangeFactor (z u) (z j) := by
        refine prod_le_prod₀ (fun _ _ => mul_nonneg (zero_le_one.trans (le_max_left ..))
          (zero_le_one.trans (le_max_left ..))) ?_
        intro j _
        have hij : i ≤ j := Fin.le_def.mpr (by omega)
        exact size_product_le hzi hzu (hs hij) hB hC hD
      _ = _ := by
        rw [prod_mul_distrib,prod_const,card_erase_of_mem (mem_univ u),card_univ,Fintype.card_fin,
          prefix_product z hp hs]
  have hfu : f u ≤ (z i/B + z i/z u) * f i := by
    rw [hfi,show (z i/B + z i/z u) * (B/z i) = 1+B/z u by field_simp]
    exact max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left zero_le_one)
  apply (mul_le_mul_iff_left₀ hfip).mp
  rw [heq,mul_assoc (D^(m-1) * _)]
  exact mul_le_mul hmajor hfu (zero_le_one.trans (le_max_left ..)) (hprod.trans hmajor)

theorem count_lengths (hA : 1 ≤ A)
    (hcoord : ∀ x : U.mulVecLin.ker, ∀ i,
      |((c.repr x i:ℤ):ℝ)| * basisLength b i ≤ A * ‖euclidean x.val‖)
    (hk : 0 < k) (hkn : k ≤ n) (θ : ℕ) (hB : 0 ≤ B) (hC : 0 ≤ C) (hH : 0 ≤ H)
    (i u : Fin m) (j : Cols k n)
    (hc : directionMinor hkn θ (kernelColumns U c).col i u j ≠ 0) :
    ((smallPairs U hkn θ B C H).card:ℝ) ≤
      ((1+2*A)^(m-1))^2 * others (fun l => rangeFactor B (basisLength b l))
        (fun l => rangeFactor C (basisLength b l)) i u *
        pairFactor k (coordRadii b A B i) (coordRadii b A C u)
          ((H/|(directionMinor hkn θ (kernelColumns U c).col i u j:ℝ)|)^((k:ℝ)⁻¹)) := by
  refine (count_from_coordinates c hk hkn θ _ _ (coord_bound hA hcoord)
    (coord_bound hA hcoord) hH i u j hc).trans ?_
  apply mul_le_mul_of_nonneg_right (other_sides_bound b hA hB hC i u)
  unfold pairFactor width
  positivity

private theorem pair_generic {L x y R : ℝ} {r s : ℕ} (hk : 0 < k) (hL : 1 ≤ L)
    (hx : 1 ≤ x) (hy : 0 ≤ y) (hR : 0 ≤ R)
    (hr : width r ≤ L*x) (hs : width s ≤ L*(1+y)) :
    pairFactor k r s R ≤
      52*(k:ℝ)^2*L^2*(1+(Nat.log 2 (2*s+1):ℝ))*(x+y+min (x*y) R) := by
  let M := 1+(Nat.log 2 (2*s+1):ℝ)
  have hM : 1 ≤ M := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hM0 := zero_le_one.trans hM
  have hL0 := zero_le_one.trans hL
  have hx0 := zero_le_one.trans hx
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hL₂ : 1 ≤ L^2 := one_le_pow₀ hL
  have hk₂ : (1:ℝ) ≤ (k:ℝ)^2 := one_le_pow₀ hk'
  unfold pairFactor
  rcases le_total R (x*y) with h | h
  · apply le_trans (min_le_right ..)
    rw [min_eq_right h]
    have hsum : width r + width s ≤ 2*L*(x+y) := by
      linarith only [hr, hs, mul_le_mul_of_nonneg_left hx hL0, mul_nonneg hL0 hy]
    have h₁ : L ≤ L^2*M := by
      rw [sq]
      exact (le_mul_of_one_le_right hL0 hL).trans (le_mul_of_one_le_right (by positivity) hM)
    have h₂ : M ≤ 2*L^2*M := le_mul_of_one_le_left hM0 (by linarith)
    have hbound : width r + width s + M*R ≤ 2*L^2*M*(x+y+R) := by
      rw [mul_add (2*L^2*M)]
      apply add_le_add (hsum.trans ?_) (mul_le_mul_of_nonneg_right h₂ hR)
      exact mul_le_mul_of_nonneg_right (by linarith only [h₁]) (by positivity)
    exact (mul_le_mul_of_nonneg_left hbound
      (by positivity : 0 ≤ 26*(k:ℝ)^2)).trans_eq (by unfold M; ring)
  · apply le_trans (min_le_left ..)
    rw [min_eq_left h]
    have h₁ := mul_le_mul hr hs (by unfold width; positivity) (by positivity)
    have h₂ : L^2 ≤ 52*(k:ℝ)^2*L^2*M := by
      apply le_trans (le_mul_of_one_le_left (sq_nonneg L)
        (by linarith only [hk₂] : (1:ℝ) ≤ 52*(k:ℝ)^2))
      exact le_mul_of_one_le_right (by positivity) hM
    have h₃ : x*(1+y) ≤ x+y+x*y := by linarith
    refine h₁.trans ?_
    rw [show L*x*(L*(1+y)) = L^2*(x*(1+y)) by ring]
    exact mul_le_mul h₂ h₃ (by positivity) (by positivity)

private theorem log_width_le {s : ℕ} {L : ℝ} (hs : width s ≤ L*B*C) :
    1 + (Nat.log 2 (2*s+1):ℝ) ≤ 1 + Real.log (L*B*C)/Real.log 2 := by
  apply add_le_add le_rfl
  have ht := Real.natLog_le_logb (2*s+1) 2
  rw [Real.logb,Nat.cast_ofNat] at ht
  exact ht.trans (div_le_div_of_nonneg_right
    (Real.log_le_log (by positivity) hs) (Real.log_pos (by norm_num : (1:ℝ) < 2)).le)

private theorem pair_scale (b : Basis (Fin m) ℤ U.mulVecLin.ker) (hA : 1 ≤ A)
    (hk : 0 < k) (i u : Fin m) (hB : basisLength b i ≤ B) (hC : B ≤ C)
    {R : ℝ} (hR : 0 ≤ R) :
    let Z := basisLength b i
    let Y := basisLength b u
    let L := 1+2*A
    pairFactor k (coordRadii b A B i) (coordRadii b A C u) R ≤
      52*(k:ℝ)^2*L^2*(1+Real.log (L*B*C)/Real.log 2)*
        (B/Z+C/Y+min (B*C/(Z*Y)) R) := by
  intro Z Y L
  have hL : 1 ≤ L := by unfold L; linarith
  have hL0 := zero_le_one.trans hL
  have hZ : 1 ≤ Z := basisLength_ge_one b i
  have hY : 1 ≤ Y := basisLength_ge_one b u
  have hZ0 := zero_lt_one.trans_le hZ
  have hY0 := zero_lt_one.trans_le hY
  have hB1 := hZ.trans hB
  have hC1 := hB1.trans hC
  have hB0 := zero_le_one.trans hB1
  have hC0 := zero_le_one.trans hC1
  have hx : 1 ≤ B/Z := (one_le_div hZ0).mpr hB
  have hy : 0 ≤ C/Y := div_nonneg hC0 hY0.le
  have hleft : width (coordRadii b A B i) ≤ L*(B/Z) := by
    have h := width_bound b hA hB0 i
    change width (coordRadii b A B i) ≤ L * max 1 (B/Z) at h
    rwa [max_eq_right hx] at h
  have hright := width_bound b hA hC0 u
  have hs : width (coordRadii b A C u) ≤ L*(1+C/Y) := by
    exact hright.trans (mul_le_mul_of_nonneg_left
      (max_le (le_add_of_nonneg_right hy) (le_add_of_nonneg_left zero_le_one)) hL0)
  have hlog : width (coordRadii b A C u) ≤ L*B*C := by
    apply hright.trans
    calc
      _ ≤ L*C := mul_le_mul_of_nonneg_left (max_le hC1 (div_le_self hC0 hY)) hL0
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hL0 hB1) hC0
  have h := pair_generic hk hL hx hy hR hleft hs
  rw [div_mul_div_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (log_width_le hlog) (by positivity)) (by positivity))

private theorem gain_aux {a b c s : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1)
    (hb₁ : b ≤ 1) (hs : s ≤ 1) (hbc : b*c ≤ a) :
    (a+b)*(c+a+s) ≤ 4*a+a*c+b*s := by
  linarith only [hbc, mul_le_mul_of_nonneg_left ha₁ ha, mul_le_mul_of_nonneg_right hb₁ ha,
    mul_le_mul_of_nonneg_left hs ha]

theorem recursive_gain {Z Y : ℝ} (hZ : 0 < Z) (hY : Z ≤ Y) (hB : Z ≤ B) (hC : B ≤ C)
    (R : ℝ) :
    let D := B*C/(Z*Y)
    (Z/B+Z/Y)*(B/Z+C/Y+min D R) ≤
      D * (4*(Z/B)+Z*Y/(B*C)+(Z/Y)*min 1 (R/D)) := by
  intro D
  have hY0 := hZ.trans_le hY
  have hB0 := hZ.trans_le hB
  have hC0 := hB0.trans_le hC
  have hD : 0 < D := by unfold D; positivity
  have hbc : Z/Y * (Y/C) ≤ Z/B := by
    rw [div_mul_div_cancel₀ hY0.ne']
    exact div_le_div_of_nonneg_left hZ.le hB0 hC
  have h := gain_aux (div_nonneg hZ.le hB0.le)
    ((div_le_one hB0).mpr hB) ((div_le_one hY0).mpr hY) (min_le_left 1 (R/D)) hbc
  have he : B/Z+C/Y+min D R = D*(Y/C+Z/B+min 1 (R/D)) := by
    rw [mul_add D, mul_min_of_nonneg _ _ hD.le,mul_one,mul_div_cancel₀ _ hD.ne']
    congr 1
    unfold D
    field_simp
  rw [he,mul_left_comm]
  rw [div_mul_div_comm (Z) (B) (Y) (C)] at h
  exact mul_le_mul_of_nonneg_left h hD.le

def archConstant (m k : ℕ) (A B C : ℝ) : ℝ :=
  52*(k:ℝ)^2 * ((1+2*A)^m)^2 * (1+Real.log ((1+2*A)*B*C)/Real.log 2)

def archLoss (Z Y B C R : ℝ) : ℝ :=
  4*(Z/B)+Z*Y/(B*C)+(Z/Y)*min 1 (R/(B*C/(Z*Y)))

private theorem assemble {Z Y R L P M S : ℝ} (hm : 1 ≤ m) (hZ : 0 < Z) (hY : Z ≤ Y)
    (hB : Z ≤ B) (hC : B ≤ C) (hP : 0 ≤ P) (hM : 0 ≤ M)
    (hs : S ≤ (L^(m-1))^2 * ((B*C/(Z*Y))^(m-1)*P*(Z/B+Z/Y)) *
      (52*(k:ℝ)^2*L^2*M*(B/Z+C/Y+min (B*C/(Z*Y)) R))) :
    S ≤ 52*(k:ℝ)^2*(L^m)^2*M*archLoss Z Y B C R*P*(B*C/(Z*Y))^m := by
  have hY' := hZ.trans_le hY
  have hB' := hZ.trans_le hB
  have hC' := hB'.trans_le hC
  let D := B*C/(Z*Y)
  have hD : 0 ≤ D := by unfold D; positivity
  let Q := 52*(k:ℝ)^2*(L^m)^2*M*P
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have gain : (Z/B+Z/Y)*(B/Z+C/Y+min D R) ≤ D*archLoss Z Y B C R :=
    recursive_gain hZ hY hB hC R
  apply hs.trans
  calc
    _ = Q*D^(m-1)*((Z/B+Z/Y)*(B/Z+C/Y+min D R)) := by
      unfold Q D
      rw [show L^m = L^(m-1)*L by rw [←pow_succ,Nat.sub_add_cancel hm]]
      ring
    _ ≤ Q*D^(m-1)*(D*archLoss Z Y B C R) :=
      mul_le_mul_of_nonneg_left gain (by positivity)
    _ = _ := by
      rw [←mul_assoc, mul_assoc Q, ←pow_succ, Nat.sub_add_cancel hm]
      unfold Q D
      ring

theorem recursive_bound (hb : IsReduced b) (hA : 1 ≤ A)
    (hcoord : ∀ x : U.mulVecLin.ker, ∀ i,
      |((c.repr x i:ℤ):ℝ)| * basisLength b i ≤ A * ‖euclidean x.val‖)
    (hk : 0 < k) (hkn : k ≤ n) (θ : ℕ) (hH : 0 ≤ H)
    (i u : Fin m) (hi : i.val = 0) (j : Cols k n)
    (hc : directionMinor hkn θ (kernelColumns U c).col i u j ≠ 0)
    (hB : basisLength b i ≤ B) (hC : B ≤ C) (hD : basisLength b i * basisLength b u ≤ B*C) :
    let Z := basisLength b i
    let Y := basisLength b u
    let R := (H / |(directionMinor hkn θ (kernelColumns U c).col i u j:ℝ)|)^((k:ℝ)⁻¹)
    ((smallPairs U hkn θ B C H).card:ℝ) ≤
      archConstant m k A B C * archLoss Z Y B C R *
      (Y^u.val / ∏ j ∈ Iio u, basisLength b j) * (B*C/(Z*Y))^m := by
  intro Z Y R
  let L := 1+2*A
  let M := 1+Real.log (L*B*C)/Real.log 2
  have hZ : 0 < Z := basisLength_pos b i
  have hY : Z ≤ Y := hb.sorted (Fin.le_def.mpr (by omega))
  have hY' := hZ.trans_le hY
  have hB1 : 1 ≤ B := (basisLength_ge_one b i).trans hB
  have hC1 := hB1.trans hC
  have hB0 := zero_le_one.trans hB1
  have hC0 := zero_le_one.trans hC1
  have hL : 1 ≤ L := by unfold L; linarith
  have hM : 0 ≤ M := by
    have hle := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hL hB1) hC1
    exact add_nonneg zero_le_one (div_nonneg (Real.log_nonneg hle)
      (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)))
  have hR : 0 ≤ R := by unfold R; positivity
  have hP : 0 ≤ Y^u.val / ∏ j ∈ Iio u, basisLength b j :=
    div_nonneg (pow_nonneg hY'.le _) (prod_nonneg (fun t _ => (basisLength_pos b t).le))
  have hm : 1 ≤ m := by omega
  have hD' : 1 ≤ B*C/(Z*Y) := (one_le_div (mul_pos hZ hY')).mpr hD
  have hs := other_shape_bound (basisLength b) (basisLength_pos b) hb.sorted i u hi hB hC hD'
  have hpair := pair_scale b hA hk i u hB hC hR
  apply assemble (m:=m) (k:=k) (R:=R) (L:=L) hm hZ hY hB hC hP hM
  refine (count_lengths hA hcoord hk hkn θ hB0 hC0 hH i u j hc).trans ?_
  refine mul_le_mul (mul_le_mul_of_nonneg_left hs (sq_nonneg _)) hpair ?_ ?_
  · unfold pairFactor width
    positivity
  · have hl : 0 ≤ (B*C/(Z*Y))^(m-1) := pow_nonneg (zero_le_one.trans hD') _
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hl hP) (by positivity))

def normalizedLoss (k : ℕ) (δ κ K Z Y B C : ℝ) : ℝ :=
  4*(Z/B)+Z*Y/(B*C)+(Z/Y)*min 1 ((κ/K)^(δ/(k:ℝ)))

theorem archConstant_nonneg (m k : ℕ) (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C) :
    0 ≤ archConstant m k A B C := by
  have hu : 1 ≤ 1+2*A := by linarith
  have ht := Real.log_nonneg (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hu hB) hC)
  have h2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  unfold archConstant
  positivity

private theorem small_power {x δ : ℝ} (hk : 0 < k) (hx : 0 ≤ x) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    min 1 (x^((k:ℝ)⁻¹)) ≤ min 1 (x^(δ/(k:ℝ))) := by
  have hk' : 0 < (k:ℝ) := by positivity
  rcases le_total x 1 with h | h
  · apply min_le_min_left
    apply Real.rpow_le_rpow_of_exponent_ge_of_imp hx h
    · rw [←one_div]
      exact div_le_div_of_nonneg_right hδ₁ hk'.le
    · intro _ h0
      exact (inv_ne_zero hk'.ne' h0).elim
  · exact (min_le_left ..).trans (le_min le_rfl (Real.one_le_rpow h (by positivity)))

theorem normalized_loss_le {Z Y M K κ δ : ℝ} (hk : 0 < k)
    (hZ : 0 < Z) (hY : 0 < Y) (hB : 0 < B) (hC : 0 < C)
    (hM : 0 < M) (hK : 0 < K) (hKle : K ≤ M/(Z*Y)^k) (hκ : 0 ≤ κ)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    archLoss Z Y B C ((κ*(B*C)^k / M)^((k:ℝ)⁻¹)) ≤ normalizedLoss k δ κ K Z Y B C := by
  let D := B*C/(Z*Y)
  let t := κ/(M/(Z*Y)^k)
  have ht : 0 ≤ t := by unfold t; positivity
  have hD : 0 < D := by unfold D; positivity
  have he : κ * (B*C)^k / M = t*D^k := by
    unfold D t
    rw [div_pow,div_div_eq_mul_div]
    field_simp
  have hr : (κ*(B*C)^k / M)^((k:ℝ)⁻¹) / D = t^((k:ℝ)⁻¹) := by
    rw [he,Real.mul_rpow ht (pow_nonneg hD.le _),Real.pow_rpow_inv_natCast hD.le hk.ne',
      mul_div_cancel_right₀ _ hD.ne']
  unfold archLoss normalizedLoss
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change min 1 ((κ*(B*C)^k / M)^((k:ℝ)⁻¹) / D) ≤ _
  rw [hr]
  apply (small_power hk ht hδ hδ₁).trans
  exact min_le_min_left _ (Real.rpow_le_rpow ht
    (div_le_div_of_nonneg_left hκ hK hKle) (by positivity))

theorem normalized_bound (hb : IsReduced b) (hA : 1 ≤ A)
    (hcoord : ∀ x : U.mulVecLin.ker, ∀ i,
      |((c.repr x i:ℤ):ℝ)| * basisLength b i ≤ A * ‖euclidean x.val‖)
    (hk : 0 < k) (hkn : k ≤ n) (θ : ℕ) (i u : Fin m) (hi : i.val = 0) (j : Cols k n)
    (hc : directionMinor hkn θ (kernelColumns U c).col i u j ≠ 0)
    (hB : basisLength b i ≤ B) (hC : B ≤ C) (hD : basisLength b i * basisLength b u ≤ B*C)
    {K κ δ : ℝ} (hK : 0 < K)
    (hKle : K ≤ |(directionMinor hkn θ (kernelColumns U c).col i u j:ℝ)| /
      (basisLength b i * basisLength b u)^k)
    (hκ : 0 ≤ κ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    let Z := basisLength b i
    let Y := basisLength b u
    ((smallPairs U hkn θ B C (κ*(B*C)^k)).card:ℝ) ≤
      archConstant m k A B C * normalizedLoss k δ κ K Z Y B C *
      (Y^u.val / ∏ j ∈ Iio u, basisLength b j) * (B*C/(Z*Y))^m := by
  intro Z Y
  have hZ : 0 < Z := basisLength_pos b i
  have hY : 0 < Y := basisLength_pos b u
  have hB0 := hZ.trans_le hB
  have hC0 := hB0.trans_le hC
  have hB1 := (basisLength_ge_one b i).trans hB
  have hM : 0 < |(directionMinor hkn θ (kernelColumns U c).col i u j:ℝ)| :=
    abs_pos.mpr (by exact_mod_cast hc)
  have hgain := normalized_loss_le hk hZ hY hB0 hC0 hM hK hKle hκ hδ hδ₁
  apply (recursive_bound hb hA hcoord hk hkn θ (by positivity : 0 ≤ κ*(B*C)^k)
    i u hi j hc hB hC hD).trans
  have hp : 0 ≤ Y^u.val / ∏ j ∈ Iio u, basisLength b j :=
    div_nonneg (pow_nonneg hY.le _) (prod_nonneg fun _ _ => (basisLength_pos b _).le)
  have hm := archConstant_nonneg m k hA hB1 (hB1.trans hC)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgain hm) hp)
    (by positivity : 0 ≤ (B*C/(Z*Y))^m)

open MaynardNiceKernel

theorem tail_arch_bound (hk : 1 ≤ k) (hn : 3*k < n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ) {v : Fin n → ℤ} (hv : v ≠ 0) :
    let hkn := (by omega : k ≤ n)
    let U := tailRows hkn (θ:ℤ) v
    let i := (⟨0,by omega⟩ : Fin (n-k))
    let u := (⟨k,by omega⟩ : Fin (n-k))
    ∃ b c : Basis (Fin (n-k)) ℤ U.mulVecLin.ker,
      IsReduced b ∧ IsNice hk hn θ b c ∧ ∃ j : Cols k n,
      let Z := basisLength b i
      let Y := basisLength b u
      let K := |(directionMinor hkn θ (kernelColumns U c).col i u j:ℝ)|/(Z*Y)^k
      0 < K ∧ ∀ B C κ δ : ℝ, Z ≤ B → B ≤ C → Z*Y ≤ B*C → 0 ≤ κ → 0 < δ → δ ≤ 1 →
        ((smallPairs U hkn θ B C (κ*(B*C)^k)).card:ℝ) ≤
          archConstant (n-k) k (niceConstant (n-k) k) B C * normalizedLoss k δ κ K Z Y B C *
          (Y^k / ∏ j ∈ Iio u, basisLength b j) * (B*C/(Z*Y))^(n-k) := by
  intro hkn U i u
  obtain ⟨b,c,hb,hc⟩ := exists_nice_tail_basis hk hn hθ hv
  obtain ⟨j,hj⟩ := hc.minor
  refine ⟨b,c,hb,hc,j,?_⟩
  intro Z Y K
  have hZ : 0 < Z := basisLength_pos b i
  have hY : 0 < Y := basisLength_pos b u
  have hM : 0 < |(directionMinor hkn θ (kernelColumns U c).col i u j:ℝ)| :=
    abs_pos.mpr (by exact_mod_cast hj)
  have hK : 0 < K := div_pos hM (pow_pos (mul_pos hZ hY) _)
  refine ⟨hK,fun B C κ δ hB hC hD hκ hδ hδ₁ => ?_⟩
  exact normalized_bound hb (niceConstant_ge_one _ _) hc.coordinate hk hkn θ i u rfl j hj
    hB hC hD hK le_rfl hκ hδ hδ₁

end
end MaynardKernelArch

namespace MaynardArchDoubleCount

open Finset Module MaynardLattice MaynardReducedKernel MaynardReducedBasis
open MaynardMinorIndex MaynardDoubleKernel MaynardKernelArch MaynardMinorModel
open scoped Classical

noncomputable section

abbrev Vec (n : ℕ) := Fin n → ℤ

variable {n k : ℕ} {A B C : ℝ}

def vectors (n : ℕ) (T : ℝ) : Finset (Vec n) :=
  (points (0 : Matrix (Fin 0) (Fin n) ℤ) T).erase 0

theorem mem_vectors {x : Vec n} {T : ℝ} :
    x ∈ vectors n T ↔ x ≠ 0 ∧ ‖euclidean x‖ ≤ T := by
  rw [vectors,mem_erase,mem_points,LinearMap.mem_ker]
  simp

def eligiblePairs (hkn : k ≤ n) (θ : ℕ) (B C : ℝ) (P : Vec n × Vec n → Prop) :
    Finset (Vec n × Vec n) :=
  (vectors n B ×ˢ vectors n C).filter fun w => minorGcd (pairRows hkn θ w) ≠ 0 ∧ P w

def triples (hkn : k ≤ n) (θ : ℕ) (A B C : ℝ) (P : Vec n × Vec n → Prop) :
    Finset (Vec n × (Vec n × Vec n)) :=
  (vectors n A ×ˢ eligiblePairs hkn θ B C P).filter fun t =>
    t.1 ∈ (pairRows hkn θ t.2).mulVecLin.ker

def fiber (hkn : k ≤ n) (θ : ℕ) (B C : ℝ) (P : Vec n × Vec n → Prop) (v : Vec n) :
    Finset (Vec n × Vec n) :=
  (eligiblePairs hkn θ B C P).filter fun w => v ∈ (pairRows hkn θ w).mulVecLin.ker

theorem mem_eligiblePairs (hkn : k ≤ n) (θ : ℕ) (P : Vec n × Vec n → Prop) (b c : Vec n) :
    (b,c) ∈ eligiblePairs hkn θ B C P ↔ b ≠ 0 ∧ ‖euclidean b‖ ≤ B ∧ c ≠ 0 ∧
      ‖euclidean c‖ ≤ C ∧ minorGcd (U hkn θ b c) ≠ 0 ∧ P (b,c) := by
  simp only [eligiblePairs, mem_filter, mem_product, mem_vectors, and_assoc]

theorem mem_triples (hkn : k ≤ n) (θ : ℕ) (P : Vec n × Vec n → Prop) (a b c : Vec n) :
    (a,b,c) ∈ triples hkn θ A B C P ↔ a ≠ 0 ∧ ‖euclidean a‖ ≤ A ∧ b ≠ 0 ∧
      ‖euclidean b‖ ≤ B ∧ c ≠ 0 ∧ ‖euclidean c‖ ≤ C ∧
      minorGcd (U hkn θ b c) ≠ 0 ∧ P (b,c) ∧ a ∈ (U hkn θ b c).mulVecLin.ker := by
  simp only [triples,mem_filter,mem_product,mem_vectors,mem_eligiblePairs,and_assoc]

theorem mem_fiber (hkn : k ≤ n) (θ : ℕ) (P : Vec n × Vec n → Prop) (v b c : Vec n) :
    (b,c) ∈ fiber hkn θ B C P v ↔ (b,c) ∈ eligiblePairs hkn θ B C P ∧
      b ∈ (tailRows hkn (θ:ℤ) v).mulVecLin.ker ∧ c ∈ (tailRows hkn (θ:ℤ) v).mulVecLin.ker := by
  rw [fiber,mem_filter]
  exact and_congr_right fun _ => MaynardDoubleKernel.mem_iff hkn θ v b c

theorem fiber_subset (hkn : k ≤ n) (θ : ℕ) (B C : ℝ) (P : Vec n × Vec n → Prop)
    [DecidablePred P] (v : Vec n) :
    fiber hkn θ B C P v ⊆
      (points (tailRows hkn (θ:ℤ) v) B ×ˢ points (tailRows hkn (θ:ℤ) v) C).filter P := by
  rintro ⟨b,c⟩ hbc
  obtain ⟨hw,hb,hc⟩ := (mem_fiber hkn θ P v b c).mp hbc
  obtain ⟨_,hB,_,hC,_,hP⟩ := (mem_eligiblePairs hkn θ P b c).mp hw
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_points.mpr ⟨hb,hB⟩,mem_points.mpr ⟨hc,hC⟩⟩,hP⟩

theorem fiber_empty_of_short (hkn : k ≤ n) (θ : ℕ) (B C : ℝ) (P : Vec n × Vec n → Prop) (v : Vec n)
    {Z : ℝ} (hZ : ∀ b ∈ (tailRows hkn (θ:ℤ) v).mulVecLin.ker, b ≠ 0 → Z ≤ ‖euclidean b‖)
    (hsmall : B < Z ∨ C < Z) : fiber hkn θ B C P v = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro ⟨b,c⟩ hbc
  obtain ⟨hw,hb,hc⟩ := (mem_fiber hkn θ P v b c).mp hbc
  obtain ⟨hb0,hB,hc0,hC,_⟩ := (mem_eligiblePairs hkn θ P b c).mp hw
  exact hsmall.elim (fun h => h.not_ge ((hZ b hb hb0).trans hB))
    (fun h => h.not_ge ((hZ c hc hc0).trans hC))

theorem card_by_first (hkn : k ≤ n) (θ : ℕ) (A B C : ℝ) (P : Vec n × Vec n → Prop) :
    ((triples hkn θ A B C P).card:ℝ) =
      ∑ v ∈ vectors n A, ((fiber hkn θ B C P v).card:ℝ) := by
  rw [triples,natCast_card_filter,sum_product]
  simp only [sum_boole,fiber]

theorem card_by_pair (hkn : k ≤ n) (θ : ℕ) (A B C : ℝ) (P : Vec n × Vec n → Prop) :
    ((triples hkn θ A B C P).card:ℝ) =
      ∑ w ∈ eligiblePairs hkn θ B C P, (((points (pairRows hkn θ w) A).erase 0).card:ℝ) := by
  rw [triples,natCast_card_filter,sum_product,sum_comm]
  apply sum_congr rfl
  intro w _
  rw [sum_boole]
  congr 2
  ext x
  simp only [mem_filter,mem_vectors,mem_erase,mem_points]
  tauto

def vmax (n k θ : ℕ) (B C : ℝ) : ℝ :=
  (shortestFactor n θ * (B*C)^k)^(((n-2*k:ℕ):ℝ)⁻¹)

theorem vmax_pow (hkn' : 2*k < n) (θ : ℕ) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    vmax n k θ B C ^ (n-2*k) = shortestFactor n θ * (B*C)^k := by
  have ht := shortestFactor_pos (by omega : 0<n) θ
  exact Real.rpow_inv_natCast_pow (by positivity) (by omega)

private theorem count_by_witness (hkn : k ≤ n) (hkn' : 2*k < n) (θ : ℕ)
    (hA : 0 ≤ A) (P : Vec n × Vec n → Prop) (w : Vec n × Vec n)
    (hw : w ∈ eligiblePairs hkn θ B C P) :
    (((points (pairRows hkn θ w) A).erase 0).card:ℝ) ≤
      sideConstant (n-2*k)^(n-2*k) * A^(n-2*k) *
      ∑ v ∈ vectors n (vmax n k θ B C),
        if w ∈ fiber hkn θ B C P v then (‖euclidean v‖^(n-2*k))⁻¹ else 0 := by
  rcases w with ⟨b,c⟩
  obtain ⟨_,hB,_,hC,hminor,_⟩ := (mem_eligiblePairs hkn θ P b c).mp hw
  obtain ⟨v,hv,hker,_,_,_,_,hvmax,hcount⟩ := shortest_witness hkn hkn' θ b c hminor hB hC
  have hB0 := (norm_nonneg _).trans hB
  have hC0 := (norm_nonneg _).trans hC
  have hconst := shortestFactor_pos (by omega : 0 < n) θ
  have hvbound : ‖euclidean v‖ ≤ vmax n k θ B C := by
    apply (Real.le_rpow_inv_iff_of_pos (norm_nonneg _) (by positivity)
      (by exact_mod_cast (show 0 < n-2*k by omega))).mpr
    rw [Real.rpow_natCast]
    exact hvmax
  have hvV : v ∈ vectors n (vmax n k θ B C) := mem_vectors.mpr ⟨hv,hvbound⟩
  have hpair : (b,c) ∈ fiber hkn θ B C P v := mem_filter.mpr ⟨hw,hker⟩
  have hc := sideConstant_pos (n-2*k)
  apply (hcount A hA).trans
  rw [div_pow,mul_pow,div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hs := single_le_sum
    (f:=fun a => if (b,c) ∈ fiber hkn θ B C P a then (‖euclidean a‖^(n-2*k))⁻¹ else 0)
    (fun _ _ => by split <;> positivity) hvV
  rwa [ite_eq_left hpair] at hs

theorem weighted_count (hkn : k ≤ n) (hkn' : 2*k < n) (θ : ℕ)
    (hA : 0 ≤ A) (B C : ℝ) (P : Vec n × Vec n → Prop) :
    ((triples hkn θ A B C P).card:ℝ) ≤
      sideConstant (n-2*k)^(n-2*k) * A^(n-2*k) *
        ∑ v ∈ vectors n (vmax n k θ B C),
          (‖euclidean v‖^(n-2*k))⁻¹ * ((fiber hkn θ B C P v).card:ℝ) := by
  rw [card_by_pair]
  apply (sum_le_sum (fun w hw => count_by_witness hkn hkn' θ hA P w hw)).trans_eq
  rw [← Finset.mul_sum,sum_comm]
  congr 1
  apply sum_congr rfl
  intro v _
  rw [← sum_filter, sum_const,nsmul_eq_mul,mul_comm]
  have he : (eligiblePairs hkn θ B C P).filter (fun w => w ∈ fiber hkn θ B C P v) =
      fiber hkn θ B C P v := by
    ext w
    rw [mem_filter,and_iff_right_of_imp]
    exact fun hw => (mem_filter.mp hw).1
  rw [he]

def shell (n i : ℕ) : Finset (Vec n) :=
  (vectors n ((2:ℝ)^(i+1))).filter fun v => (2:ℝ)^i ≤ ‖euclidean v‖

theorem mem_shell {v : Vec n} {i : ℕ} :
    v ∈ shell n i ↔ v ≠ 0 ∧ (2:ℝ)^i ≤ ‖euclidean v‖ ∧ ‖euclidean v‖ ≤ (2:ℝ)^(i+1) := by
  rw [shell,mem_filter,mem_vectors]
  tauto

private def layer (v : Vec n) : ℕ := Nat.log 2 ⌊‖euclidean v‖⌋₊

private theorem belongs_layer {v : Vec n} (hv : v ≠ 0) : v ∈ shell n (layer v) := by
  have hp : 1 ≤ ⌊‖euclidean v‖⌋₊ := Nat.le_floor (by simpa using euclidean_ge_one hv)
  have hlo := Nat.pow_log_le_self 2 (Nat.ne_of_gt hp)
  have hhi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊‖euclidean v‖⌋₊
  apply mem_shell.mpr
  refine ⟨hv,?_,?_⟩
  · have h := (Nat.le_floor_iff (norm_nonneg _)).mp hlo
    simpa only [layer,Nat.cast_pow,Nat.cast_ofNat] using h
  · have h := Nat.lt_of_floor_lt hhi
    simpa only [layer,Nat.succ_eq_add_one,Nat.cast_pow,Nat.cast_ofNat] using h.le

theorem dyadic_weight_sum (d : ℕ) (V : ℝ) (f : Vec n → ℝ) (hf : ∀ v, 0 ≤ f v) :
    (∑ v ∈ vectors n V, (‖euclidean v‖^d)⁻¹ * f v) ≤
      ∑ i ∈ range (Nat.log 2 ⌊V⌋₊ + 1),
        ((2:ℝ)^(i*d))⁻¹ * ∑ v ∈ shell n i, f v := by
  have hmap (v : Vec n) (hv : v ∈ vectors n V) : layer v ∈ range (Nat.log 2 ⌊V⌋₊ + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (Nat.floor_mono (mem_vectors.mp hv).2)))
  rw [← sum_fiberwise_of_maps_to hmap]
  apply sum_le_sum
  intro i _
  have hsub : (vectors n V).filter (fun v => layer v = i) ⊆ shell n i := by
    intro v hv
    obtain ⟨hbase,rfl⟩ := mem_filter.mp hv
    exact belongs_layer (mem_vectors.mp hbase).1
  rw [Finset.mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => mul_nonneg (by positivity) (hf v)))
  apply sum_le_sum
  intro v hv
  have hnorm := (mem_shell.mp (hsub hv)).2.1
  rw [pow_mul]
  exact mul_le_mul_of_nonneg_right
    (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hnorm d)) (hf v)

theorem dyadic_count (hkn : k ≤ n) (hkn' : 2*k < n) (θ : ℕ)
    (hA : 0 ≤ A) (B C : ℝ) (P : Vec n × Vec n → Prop) :
    ((triples hkn θ A B C P).card:ℝ) ≤
      sideConstant (n-2*k)^(n-2*k) * A^(n-2*k) *
      ∑ i ∈ range (Nat.log 2 ⌊vmax n k θ B C⌋₊ + 1),
        ((2:ℝ)^(i*(n-2*k)))⁻¹ *
        ∑ v ∈ shell n i, ((fiber hkn θ B C P v).card:ℝ) := by
  have hc := sideConstant_pos (n-2*k)
  exact (weighted_count hkn hkn' θ hA B C P).trans
    (mul_le_mul_of_nonneg_left (dyadic_weight_sum _ _ _ (fun _ => Nat.cast_nonneg _)) (by positivity))

def smallMinor (hkn : k ≤ n) (θ : ℕ) (H : ℝ) (w : Vec n × Vec n) : Prop :=
  ∀ j : Cols k n, |(((pairRows hkn θ w).submatrix id j).det:ℝ)| ≤ H

theorem fiber_subset_smallPairs (hkn : k ≤ n) (θ : ℕ) (B C H : ℝ) (v : Vec n) :
    fiber hkn θ B C (smallMinor hkn θ H) v ⊆
      smallPairs (tailRows hkn (θ:ℤ) v) hkn θ B C H := by
  intro w hw
  obtain ⟨hmem,hP⟩ := mem_filter.mp (fiber_subset hkn θ B C (smallMinor hkn θ H) v hw)
  exact mem_filter.mpr ⟨hmem,hP⟩

theorem small_minor_count (hkn : k ≤ n) (hkn' : 2*k < n) (θ : ℕ) (hA : 0 ≤ A) (B C H : ℝ) :
    ((triples hkn θ A B C (smallMinor hkn θ H)).card:ℝ) ≤
      sideConstant (n-2*k)^(n-2*k) * A^(n-2*k) *
      ∑ i ∈ range (Nat.log 2 ⌊vmax n k θ B C⌋₊ + 1),
        ((2:ℝ)^(i*(n-2*k)))⁻¹ *
        ∑ v ∈ shell n i, ((smallPairs (tailRows hkn (θ:ℤ) v) hkn θ B C H).card:ℝ) := by
  have hc := sideConstant_pos (n-2*k)
  apply (dyadic_count hkn hkn' θ hA B C (smallMinor hkn θ H)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact sum_le_sum fun v _ => Nat.cast_le.mpr (card_le_card (fiber_subset_smallPairs hkn θ B C H v))

end
end MaynardArchDoubleCount
