import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.KernelBoundary
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.GramStability
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.BoundaryBoxes
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.PrimePowerSlicing
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.ArchDoubleCount
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.DoubleKernel
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.AdjugateDirections
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.TailKernelAverage
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.ColumnScales

/- Adapted for the range 3*k < n from Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.ShortMinorMoment (goldbach-proofs, commit 2089407, Apache-2.0). -/

namespace MaynardShortMinor

open Module Finset MaynardLattice MaynardLatticeTile MaynardReducedKernel MaynardMinorRight
open MaynardDoubleKernel MaynardMinorModel MaynardSplitRows
open scoped Classical

noncomputable section

variable {n k m : ℕ} {θ : ℕ} {D R Q L ε : ℝ}

theorem round_scaled {A : Matrix (Fin k) (Fin n) ℤ} (β : Basis (Fin m) ℤ A.mulVecLin.ker)
    (hsmall : ∀ i, basisLength β i ≤ D) (x : Fin n → ℤ) (hx : x ∈ A.mulVecLin.ker) (r : ℝ) :
    ∃ y : Fin n → ℤ, y ∈ A.mulVecLin.ker ∧
      ‖r • euclidean x - euclidean y‖ ≤ (m:ℝ)*D := by
  let v := r • point β ⟨x,hx⟩
  obtain ⟨y,⟨_,hy⟩,_⟩ := unique_tile β (q:=1) one_pos 0 v
  have h := tileAt_dist β one_pos hy
  have hw : width β 1 ≤ (m:ℝ)*D := by
    rw [width,Nat.cast_one,one_mul]
    exact (sum_le_sum (s:=univ) fun i _ => hsmall i).trans_eq (by simp)
  refine ⟨y.val,y.property,?_⟩
  rw [dist_eq_norm] at h
  change ‖(v:EuclideanSpace ℝ (Fin n)) - (point β y).val‖ ≤ _ at h
  unfold v at h
  rw [Submodule.coe_smul_of_tower,point_val,point_val] at h
  exact h.trans hw

private theorem scaled_coordinate {u u' : Fin n → ℤ} {r : ℝ}
    (hu : ‖r • euclidean u - euclidean u'‖ ≤ D) (t : ℕ) :
    |r*((coefficients u t:ℤ):ℝ) - ((coefficients u' t:ℤ):ℝ)| ≤ D := by
  by_cases h : t < n
  · have h₁ := (PiLp.norm_apply_le _ (⟨t,h⟩ : Fin n)).trans hu
    simpa only [PiLp.sub_apply,PiLp.smul_apply,Real.norm_eq_abs,smul_eq_mul,
      euclidean_apply,coefficients,h,↓reduceDIte] using h₁
  · simpa [coefficients,h] using (norm_nonneg _).trans hu

private theorem scaled_entry (θ : ℕ) {u u' : Fin n → ℤ} {r : ℝ}
    (hu : ‖r • euclidean u - euclidean u'‖ ≤ D) (i j : Fin n) :
    |r*((rawMatrix n (θ:ℤ) (coefficients u) i j : ℤ):ℝ) -
      ((rawMatrix n (θ:ℤ) (coefficients u') i j : ℤ):ℝ)| ≤ max 1 (θ:ℝ)*D := by
  have hD := (norm_nonneg _).trans hu
  simp only [rawMatrix,Matrix.of_apply]
  split
  · exact (scaled_coordinate hu _).trans (le_mul_of_one_le_left hD (le_max_left ..))
  · rw [Int.cast_mul,Int.cast_mul,Int.cast_natCast,mul_left_comm r,←mul_sub,abs_mul,
      abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul (le_max_right ..) (scaled_coordinate hu _) (abs_nonneg _) (by positivity)

def variation (k θ : ℕ) (L : ℝ) : ℝ :=
  ((2*k).factorial:ℝ) * ((2*k:ℕ):ℝ) * max 1 (θ:ℝ) * (max 1 (θ:ℝ)*(L+1))^(2*k-1)

theorem scaled_minor_difference (hkn : k ≤ n) (θ : ℕ) (j : Cols k n)
    {u v u' v' : Fin n → ℤ} (hQ : 0 < Q) (hR : 0 < R) (hL : 0 < L)
    (hu : ‖euclidean u‖ ≤ L*Q) (hv : ‖euclidean v‖ ≤ L*Q)
    (hu' : ‖euclidean u'‖ ≤ (L+1)*R) (hv' : ‖euclidean v'‖ ≤ (L+1)*R)
    (he : ‖(R/Q) • euclidean u - euclidean u'‖ ≤ D)
    (he' : ‖(R/Q) • euclidean v - euclidean v'‖ ≤ D) :
    |(R/Q)^(2*k)*(((U hkn θ u v).submatrix id j).det:ℝ) -
      (((U hkn θ u' v').submatrix id j).det:ℝ)| ≤ variation k θ L * D * R^(2*k-1) := by
  let M := max 1 (θ:ℝ)
  let A := (U hkn θ u v).map (Int.castRingHom ℝ)
  let A' := (U hkn θ u' v').map (Int.castRingHom ℝ)
  let X := (R/Q) • (A.submatrix id j)
  let Y := A'.submatrix id j
  have hD := (norm_nonneg _).trans he
  have hm : 0 < M := zero_lt_one.trans_le (le_max_left ..)
  have hratio := div_pos hR hQ
  have hX (i l) : |X i l| ≤ M*((L+1)*R) := by
    change |(R/Q)*A i (j l)| ≤ _
    rw [abs_mul,abs_of_pos hratio]
    apply (mul_le_mul_of_nonneg_left (double_entry hkn θ u v hu hv i (j l)) hratio.le).trans
    calc
      _ = M * (L*R) := by unfold M; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) hR.le) hm.le
  have hY (i l) : |Y i l| ≤ M*((L+1)*R) := double_entry hkn θ u' v' hu' hv' i (j l)
  have hdiff (i l) : |X i l - Y i l| ≤ M*D := by
    cases i with
    | inl i => exact scaled_entry θ he (i.castLE hkn).rev (j l)
    | inr i => exact scaled_entry θ he' (i.castLE hkn).rev (j l)
  let e := (Fintype.equivFin (Fin k ⊕ Fin k)).symm
  have h := MaynardBoundary.det_difference _ (X.submatrix e e) (Y.submatrix e e)
    (M*((L+1)*R)) (M*D) (by positivity) (by positivity)
    (fun i l => hX (e i) (e l)) (fun i l => hY (e i) (e l)) (fun i l => hdiff (e i) (e l))
  have hc : Fintype.card (Fin k ⊕ Fin k) = 2*k := by simp [two_mul]
  rw [Matrix.det_submatrix_equiv_self, Matrix.det_submatrix_equiv_self,show X = _ from rfl,
    Matrix.det_smul,hc] at h
  have hcast (a b : Fin n → ℤ) :
      (((U hkn θ a b).map (Int.castRingHom ℝ)).submatrix id j).det =
        (((U hkn θ a b).submatrix id j).det:ℝ) := (Int.cast_det _).symm
  change |(R/Q)^(2*k) * (A.submatrix id j).det - (A'.submatrix id j).det| ≤ _ at h
  rw [←hcast,←hcast]
  apply h.trans_eq
  unfold variation
  rw [←mul_assoc M (L+1) R,mul_pow]
  unfold M
  ring

private theorem scaled_norm {u u' : Fin n → ℤ} (hQ : 0 < Q) (hR : 0 < R)
    (hu : ‖euclidean u‖ ≤ L*Q) (hD : D ≤ R)
    (he : ‖(R/Q) • euclidean u - euclidean u'‖ ≤ D) :
    ‖euclidean u'‖ ≤ (L+1)*R := by
  have h := norm_sub_norm_le (euclidean u') ((R/Q) • euclidean u)
  rw [norm_sub_rev, norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hR hQ)] at h
  have hmul := mul_le_mul_of_nonneg_left hu (div_pos hR hQ).le
  rw [show R/Q*(L*Q) = L*R by field_simp] at hmul
  linarith only [h, hmul, he, hD]

theorem scaled_minor_lower (hk : 0 < k) (hkn : k ≤ n) (θ : ℕ) (j : Cols k n)
    {u v u' v' : Fin n → ℤ} (hQ : 0 < Q) (hR : 0 < R) (hL : 0 < L)
    (hu : ‖euclidean u‖ ≤ L*Q) (hv : ‖euclidean v‖ ≤ L*Q)
    (hminor : ε * Q^(2*k) ≤ |(((U hkn θ u v).submatrix id j).det:ℝ)|)
    (he : ‖(R/Q) • euclidean u - euclidean u'‖ ≤ D)
    (he' : ‖(R/Q) • euclidean v - euclidean v'‖ ≤ D) (hD : D ≤ R)
    (hbudget : variation k θ L * D ≤ (ε/2)*R) :
    ‖euclidean u'‖ ≤ (L+1)*R ∧ ‖euclidean v'‖ ≤ (L+1)*R ∧
    (ε/2)*R^(2*k) ≤ |(((U hkn θ u' v').submatrix id j).det:ℝ)| := by
  have hu' := scaled_norm hQ hR hu hD he
  have hv' := scaled_norm hQ hR hv hD he'
  refine ⟨hu',hv',?_⟩
  have hdiff := scaled_minor_difference hkn θ j hQ hR hL hu hv hu' hv' he he'
  have hcap : variation k θ L * D * R^(2*k-1) ≤ ε/2 * R^(2*k) := by
    apply (mul_le_mul_of_nonneg_right hbudget (pow_nonneg hR.le (2*k-1))).trans_eq
    rw [mul_assoc,←pow_succ',Nat.sub_add_cancel (by omega)]
  have hscaled : ε * R^(2*k) ≤ |(R/Q)^(2*k)*(((U hkn θ u v).submatrix id j).det:ℝ)| := by
    rw [abs_mul,abs_of_pos (pow_pos (div_pos hR hQ) _)]
    apply le_trans _ (mul_le_mul_of_nonneg_left hminor (pow_pos (div_pos hR hQ) _).le)
    rw [div_pow]
    exact le_of_eq (by field_simp)
  linarith only [hscaled,hdiff,hcap,
    abs_sub_abs_le_abs_sub ((R/Q)^(2*k)*(((U hkn θ u v).submatrix id j).det:ℝ))
      (((U hkn θ u' v').submatrix id j).det:ℝ)]

theorem rounded_directions (hk : 0 < k) (hkn : k ≤ n) (θ m : ℕ) (hL : 0 < L) (hε : 0 < ε) :
    ∃ G : ℝ, 1 ≤ G ∧ ∀ {A : Matrix (Fin k) (Fin n) ℤ}
      (β : Basis (Fin m) ℤ A.mulVecLin.ker) {D Q : ℝ}, 0 < D → 0 < Q →
      (∀ i, basisLength β i ≤ D) →
      ∀ u v : Fin n → ℤ, u ∈ A.mulVecLin.ker → v ∈ A.mulVecLin.ker →
      ‖euclidean u‖ ≤ L*Q → ‖euclidean v‖ ≤ L*Q →
      ∀ j : Cols k n, ε * Q^(2*k) ≤ |(((U hkn θ u v).submatrix id j).det:ℝ)| →
      ∃ u' v' : Fin n → ℤ, u' ∈ A.mulVecLin.ker ∧ v' ∈ A.mulVecLin.ker ∧
        ‖euclidean u'‖ ≤ G*D ∧ ‖euclidean v'‖ ≤ G*D ∧
        (ε/2)*D^(2*k) ≤ |(((U hkn θ u' v').submatrix id j).det:ℝ)| := by
  let M := max ((m:ℝ)+1) (variation k θ L * m / (ε/2))
  have hM : (m:ℝ)+1 ≤ M := le_max_left ..
  have hm := Nat.cast_nonneg (α:=ℝ) m
  have hM₁ : 1 ≤ M := by linarith only [hM,hm]
  have hM₂ : variation k θ L * m ≤ ε/2*M := by
    rw [mul_comm (ε/2)]
    exact (div_le_iff₀ (by positivity)).mp (le_max_right ..)
  refine ⟨(L+1)*M,one_le_mul_of_one_le_of_one_le (by linarith) hM₁,?_⟩
  intro A β D Q hD hQ hsmall u v hu hv hend hend' j hj
  let R := M*D
  have hDR : D ≤ R := le_mul_of_one_le_left hD.le hM₁
  have hR : 0 < R := hD.trans_le hDR
  obtain ⟨u',hu',he⟩ := round_scaled β hsmall u hu (R/Q)
  obtain ⟨v',hv',he'⟩ := round_scaled β hsmall v hv (R/Q)
  have hsmall' : (m:ℝ)*D ≤ R :=
    mul_le_mul_of_nonneg_right (by linarith only [hM] : (m:ℝ) ≤ M) hD.le
  have hbudget : variation k θ L * (m*D) ≤ (ε/2)*R := by
    unfold R
    rw [←mul_assoc,←mul_assoc]
    exact mul_le_mul_of_nonneg_right hM₂ hD.le
  obtain ⟨hl,hl',htop⟩ :=
    scaled_minor_lower hk hkn θ j hQ hR hL hend hend' hj he he' hsmall' hbudget
  refine ⟨u',v',hu',hv',?_,?_,?_⟩
  · rw [mul_assoc]
    exact hl
  · rw [mul_assoc]
    exact hl'
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD.le hDR _) (by positivity)).trans htop

end
end MaynardShortMinor

namespace MaynardShortMinor

open Module Finset MaynardLattice MaynardReducedKernel MaynardMinorModel MaynardSplitRows
open MaynardKernelArch MaynardFullDetPencil MaynardPolynomialWindow MaynardPrimePowerWindow
open MaynardDoubleKernel
open MaynardBivariateMinor (interval interval_card)
open scoped Classical

noncomputable section

variable {n k m θ d : ℕ} {H B G T r κ e : ℝ} {A : Matrix (Fin k) (Fin n) ℤ}

theorem translation_count {α : Type*} [AddCommGroup α] [DecidableEq α] (S E : Finset α) (w : α) (q : ℕ)
    (R : ℝ) (hshift : ∀ t ∈ interval 0 q, ∀ x ∈ S, x - t • w ∈ E)
    (hline : ∀ y ∈ E, (((interval 0 q).filter fun t => y + t • w ∈ S).card:ℝ) ≤ R) :
    (q:ℝ)*S.card ≤ E.card*R := by
  have hc (t : ℤ) (ht : t ∈ interval 0 q) :
      S.card ≤ (E.filter fun y => y + t • w ∈ S).card := by
    apply card_le_card_of_injOn (fun x => x - t • w)
    · exact fun x hx => mem_filter.mpr ⟨hshift t ht x hx, by rw [sub_add_cancel]; exact hx⟩
    · exact fun _ _ _ _ h => sub_left_inj.mp h
  calc
    _ = ∑ _t ∈ interval 0 q, (S.card:ℝ) := by simp [interval_card]
    _ ≤ ∑ t ∈ interval 0 q, ((E.filter fun y => y + t • w ∈ S).card:ℝ) :=
      sum_le_sum (fun t ht => Nat.cast_le.mpr (hc t ht))
    _ = ∑ y ∈ E, (((interval 0 q).filter fun t => y + t • w ∈ S).card:ℝ) := by
      simp_rw [natCast_card_filter]
      rw [sum_comm]
    _ ≤ ∑ _y ∈ E, R := sum_le_sum hline
    _ = _ := by simp

theorem pairRows_line (hkn : k ≤ n) (θ : ℕ) (w z : (Fin n → ℤ) × (Fin n → ℤ)) (t : ℤ) :
    pairRows hkn θ (z + t • w) = t • pairRows hkn θ w + pairRows hkn θ z := by
  rcases w with ⟨u,v⟩
  rcases z with ⟨x,y⟩
  change pairRows hkn θ (x + t • u,y + t • v) = _
  ext i l
  cases i <;> simp only [pairRows,rawTail,rawMatrix,Matrix.smul_apply,Matrix.add_apply,
    Matrix.of_apply,Sum.elim_inl,Sum.elim_inr,coefficients,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul] <;> split_ifs <;> ring

theorem line_count (hk : 0 < k) (hkn : k ≤ n) (θ : ℕ) (A : Matrix (Fin k) (Fin n) ℤ)
    (B : ℝ) (w z : (Fin n → ℤ) × (Fin n → ℤ)) (j : Cols k n) (q : ℕ)
    (hne : ((pairRows hkn θ w).submatrix id j).det ≠ 0) (hr : 0 ≤ r)
    (hH : H ≤ |(((pairRows hkn θ w).submatrix id j).det:ℝ)| * r^(2*k)) :
    (((interval 0 q).filter fun t => z + t • w ∈ smallPairs A hkn θ B B H).card:ℝ)
      ≤ 2*((2*k:ℕ):ℝ)*(r+1) := by
  let X := (pairRows hkn θ w).submatrix id j
  let Y := (pairRows hkn θ z).submatrix id j
  let f := pencil X Y
  have hd : f.natDegree = 2*k := (pencil_natDegree X Y hne).trans (by simp [two_mul])
  have he (t : ℤ) : f.eval t = ((pairRows hkn θ (z+t • w)).submatrix id j).det := by
    rw [pairRows_line]
    exact pencil_eval X Y t
  have hs : ((interval 0 q).filter fun t => z + t • w ∈ smallPairs A hkn θ B B H) ⊆
      smallSolutions f 1 0 q H := by
    intro t ht
    obtain ⟨ht₁,ht₂⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨ht₁, one_dvd _⟩,?_⟩
    rw [he]
    exact (mem_filter.mp ht₂).2 j
  have h := simultaneous_count f (by omega) (D:=1) one_pos 0 q hr (B:=H)
    (by rw [hd,pencil_leadingCoeff _ _ hne]; exact hH)
  dsimp only at h
  rw [hd,(unit_modulus (2*k) f.leadingCoeff).2,(unit_modulus (2*k) f.leadingCoeff).1] at h
  have hcard := (card_le_card hs).trans (h.trans (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (show min q (⌊2*r⌋₊+1) / 1 ≤ ⌊2*r⌋₊+1 by
      rw [Nat.div_one]; exact min_le_right ..) 1)))
  apply (Nat.cast_le.mpr hcard).trans
  rw [Nat.primeFactors_one,card_empty,pow_zero,mul_one,Nat.cast_mul,Nat.cast_add,Nat.cast_add,Nat.cast_one]
  have hf := Nat.floor_le (show 0 ≤ 2*r by positivity)
  nlinarith only [mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (2*k) : (0:ℝ)≤(2*k:ℕ))]

private theorem translation_mem (hT : 0 < T) {t : ℤ}
    (ht : t ∈ interval 0 (⌊T⌋₊+1)) {u x : Fin n → ℤ}
    (hu : u ∈ A.mulVecLin.ker) (hlu : ‖euclidean u‖ ≤ G*(B/T)) (hx : x ∈ points A B) :
    x - t • u ∈ points A ((1+G)*B) := by
  obtain ⟨hx₁,hx₂⟩ := mem_points.mp hx
  refine mem_points.mpr ⟨A.mulVecLin.ker.sub_mem hx₁ (A.mulVecLin.ker.smul_mem t hu),?_⟩
  rw [map_sub,map_zsmul]
  apply (norm_sub_le ..).trans
  rw [norm_zsmul ℝ,Real.norm_eq_abs]
  have ht' : |(t:ℝ)| ≤ T := by
    rw [interval,mem_Ico] at ht
    apply le_trans _ (Nat.floor_le hT.le)
    exact_mod_cast (show |t| ≤ (⌊T⌋₊:ℤ) by rw [abs_of_nonneg ht.1]; omega)
  apply (add_le_add hx₂ (mul_le_mul ht' hlu (norm_nonneg _) hT.le)).trans_eq
  field_simp

private theorem line_threshold (hd : 0 < d) (he : 0 < e) (hT : 0 < T) (hκ : 0 ≤ κ)
    (hh : e*(B/T)^d ≤ H) :
    κ*B^d ≤ H * ((κ/e)^((d:ℝ)⁻¹) * T)^d := by
  have hp := Real.rpow_nonneg (div_nonneg hκ he.le) ((d:ℝ)⁻¹)
  apply le_trans _ (mul_le_mul_of_nonneg_right hh (pow_nonneg (mul_nonneg hp hT.le) d))
  rw [mul_pow,Real.rpow_inv_natCast_pow (div_nonneg hκ he.le) hd.ne',div_pow]
  exact le_of_eq (by field_simp)

theorem minor_line_card (hk : 0 < k) (hkn : k ≤ n) (θ : ℕ)
    (hB : 0 < B) (hT : 0 < T) (hκ : 0 ≤ κ) (he : 0 < e)
    {u v : Fin n → ℤ} (hu : u ∈ A.mulVecLin.ker) (hv : v ∈ A.mulVecLin.ker)
    (hlu : ‖euclidean u‖ ≤ G*(B/T)) (hlv : ‖euclidean v‖ ≤ G*(B/T))
    (j : Cols k n) (hj : e*(B/T)^(2*k) ≤ |(((U hkn θ u v).submatrix id j).det:ℝ)|) :
    T * (smallPairs A hkn θ B B (κ*B^(2*k))).card ≤
      ((points A ((1+G)*B)).card:ℝ)^2 *
        (2*((2*k:ℕ):ℝ)*((κ/e)^(((2*k:ℕ):ℝ)⁻¹)*T+1)) := by
  let S := smallPairs A hkn θ B B (κ*B^(2*k))
  let P := points A ((1+G)*B)
  let r := (κ/e)^(((2*k:ℕ):ℝ)⁻¹)*T
  have hne : ((U hkn θ u v).submatrix id j).det ≠ 0 := by
    intro hz
    rw [hz,Int.cast_zero,abs_zero] at hj
    exact (not_le_of_gt (by positivity : 0 < e*(B/T)^(2*k))) hj
  have ht : T ≤ ((⌊T⌋₊+1:ℕ):ℝ) := by
    rw [Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one T).le
  apply (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg S.card)).trans
  have hcount := translation_count S (P ×ˢ P) (u,v) (⌊T⌋₊+1) (2*((2*k:ℕ):ℝ)*(r+1))
  rw [card_product,←pow_two P.card,Nat.cast_pow] at hcount
  apply hcount
  · intro t ht w hw
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hw).1
    exact mem_product.mpr ⟨translation_mem hT ht hu hlu hx,translation_mem hT ht hv hlv hy⟩
  · intro z _
    have hr : 0 ≤ r := by unfold r; positivity
    have hbound := line_threshold (d:=2*k) (by omega) he hT hκ hj
    have hline := line_count (H:=κ*B^(2*k)) (r:=r) hk hkn θ A B (u,v) z j (⌊T⌋₊+1) hne hr hbound
    exact hline

end
end MaynardShortMinor

namespace MaynardShortMinor

open Module Finset MaynardLattice MaynardReducedKernel MaynardMinorModel MaynardMinorIndex
open MaynardKernelArch MaynardDoubleKernel MaynardAdjugateDirections
open scoped Classical

noncomputable section

variable {n k m θ d : ℕ} {A B G T κ e C L c : ℝ}

private theorem enlarged_count {W : Matrix (Fin k) (Fin n) ℤ} {β : Basis (Fin m) ℤ W.mulVecLin.ker}
    (hβ : IsReduced β) (hB : 0 < B) (hG : 1 ≤ G) (hT : 1 ≤ T)
    (hsmall : ∀ i, basisLength β i ≤ B/T) :
    ((points W ((1+G)*B)).card:ℝ) ≤
      (sideConstant m^m * (1+G)^m) * (B^m / kernelCovolume W β) := by
  have hG' := zero_lt_one.trans_le hG
  have hshort (i) : basisLength β i ≤ (1+G)*B :=
    ((hsmall i).trans (div_le_self hB.le hT)).trans
      (le_mul_of_one_le_left hB.le (le_add_of_nonneg_right hG'.le))
  apply (Nat.cast_le.mpr (points_card_radii hβ _)).trans
  rw [Nat.cast_prod]
  apply (radii_product hβ (by positivity) hshort).trans_eq
  rw [mul_pow,mul_assoc,mul_div_assoc]

def lineConstant (d : ℕ) (e C : ℝ) : ℝ :=
  2*(d:ℝ)*C^2 * (1 + (e^((d:ℝ)⁻¹))⁻¹)

theorem lineConstant_pos (hd : 0 < d) (he : 0 < e) (hC : 0 < C) :
    0 < lineConstant d e C := by
  unfold lineConstant
  positivity

private theorem normalize_count {S P V : ℝ} (hP : 0 ≤ P)
    (hT : 0 < T) (hκ : 0 ≤ κ) (he : 0 < e) (hE : P ≤ C*V)
    (h : T*S ≤ P^2 * (2*(d:ℝ)*((κ/e)^((d:ℝ)⁻¹)*T+1))) :
    S ≤ lineConstant d e C * (κ^((d:ℝ)⁻¹)+1/T)*V^2 := by
  let a := (d:ℝ)⁻¹
  let M := 1 + (e^a)⁻¹
  have hM : 1 ≤ M := le_add_of_nonneg_right (by positivity)
  have hfrac : (κ/e)^a + 1/T ≤ M*(κ^a + 1/T) := by
    rw [mul_add,Real.div_rpow hκ he.le,div_eq_mul_inv,mul_comm (κ^a)]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity))
      (le_mul_of_one_le_left (by positivity) hM)
  apply le_of_mul_le_mul_left _ hT
  calc
    _ ≤ (C*V)^2 * (2*(d:ℝ)*((κ/e)^a*T+1)) :=
      h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hP hE 2) (by positivity))
    _ = (T*(2*(d:ℝ)*C^2)*V^2) * ((κ/e)^a + 1/T) := by field_simp
    _ ≤ (T*(2*(d:ℝ)*C^2)*V^2) * (M*(κ^a + 1/T)) :=
      mul_le_mul_of_nonneg_left hfrac (by positivity)
    _ = _ := by unfold lineConstant M a; ring

theorem short_pair_bound (hk : 0 < k) (hkn : k ≤ n) (θ : ℕ)
    {W : Matrix (Fin k) (Fin n) ℤ} {β : Basis (Fin m) ℤ W.mulVecLin.ker}
    (hβ : IsReduced β) (hB : 0 < B) (hG : 1 ≤ G) (hT : 1 ≤ T)
    (hκ : 0 ≤ κ) (he : 0 < e) (hsmall : ∀ i, basisLength β i ≤ B/T)
    {u v : Fin n → ℤ} (hu : u ∈ W.mulVecLin.ker) (hv : v ∈ W.mulVecLin.ker)
    (hlu : ‖euclidean u‖ ≤ G*(B/T)) (hlv : ‖euclidean v‖ ≤ G*(B/T))
    (j : Cols k n) (hj : e*(B/T)^(2*k) ≤ |(((U hkn θ u v).submatrix id j).det:ℝ)|) :
    ((smallPairs W hkn θ B B (κ*B^(2*k))).card:ℝ) ≤
      lineConstant (2*k) e (sideConstant m^m * (1+G)^m) *
        (κ^(((2*k:ℕ):ℝ)⁻¹)+1/T)*(B^m / kernelCovolume W β)^2 := by
  have hT' := zero_lt_one.trans_le hT
  exact normalize_count (Nat.cast_nonneg _) hT' hκ he (enlarged_count hβ hB hG hT hsmall)
    (minor_line_card hk hkn θ hB hT' hκ he hu hv hlu hlv j hj)

theorem short_basis_bound (hk : 0 < k) (hkn : k ≤ n) (h2 : 2*k < n) (θ : ℕ)
    (hL : 0 < L) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ A B T κ : ℝ, 0 < A → 0 < B → 1 ≤ T → 0 ≤ κ →
      ∀ x : Fin n → ℤ, ‖euclidean x‖ ≤ L*A →
      c*A^n ≤ |((mulMatrix (θ:ℤ) x).det:ℝ)| →
      ∀ β : Basis (Fin (n-k)) ℤ (tailRows hkn (θ:ℤ) x).mulVecLin.ker,
      IsReduced β → (∀ i, basisLength β i ≤ B/T) →
      ((smallPairs (tailRows hkn (θ:ℤ) x) hkn θ B B (κ*B^(2*k))).card:ℝ) ≤
        C*(κ^(((2*k:ℕ):ℝ)⁻¹)+1/T)*(B^(n-k)/tailCovolume hkn θ x)^2 := by
  obtain ⟨M,ε,hM,hε,hdir⟩ := good_directions hk hkn h2 θ hL hc
  obtain ⟨G,hG,hround⟩ := rounded_directions hk hkn θ (n-k) hM hε
  have hG' := zero_lt_one.trans_le hG
  have hs := sideConstant_pos (n-k)
  let D := sideConstant (n-k)^(n-k) * (1+G)^(n-k)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨lineConstant (2*k) (ε/2) D, lineConstant_pos (by omega) (by positivity) hD,?_⟩
  intro A B T κ hA hB hT hκ x hx hd β hβ hsmall
  have hT' := zero_lt_one.trans_le hT
  obtain ⟨u,v,hu,hv,hlu,hlv,_,j,hj⟩ := hdir hA x hx hd
  obtain ⟨u',v',hu',hv',hlu',hlv',hj'⟩ :=
    hround β (div_pos hB hT') (pow_pos hA (n-1)) hsmall u v hu hv hlu hlv j hj
  rw [← kernelCovolume_eq_tail hkn θ x β]
  exact short_pair_bound hk hkn θ hβ hB hG hT hκ (half_pos hε) hsmall hu' hv' hlu' hlv' j hj'

theorem short_basis_sum (hk : 1 ≤ k) (hn : 3*k < n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ) (hL : 0 < L) (hc : 0 < c) :
    let hkn := (by omega : k ≤ n)
    ∃ C P : ℝ, 0 < C ∧ 1 ≤ P ∧ ∀ A B T κ : ℝ, 1 ≤ A → 0 < B → 1 ≤ T → 0 ≤ κ →
      ∀ S : Finset (Fin n → ℤ), (∀ x ∈ S, ‖euclidean x‖ ≤ L*A) →
      (∀ x ∈ S, c*A^n ≤ |((mulMatrix (θ:ℤ) x).det:ℝ)|) →
      (∀ x ∈ S, ∃ β : Basis (Fin (n-k)) ℤ (tailRows hkn (θ:ℤ) x).mulVecLin.ker,
        IsReduced β ∧ ∀ i, basisLength β i ≤ B/T) →
      (∑ x ∈ S, ((smallPairs (tailRows hkn (θ:ℤ) x) hkn θ B B (κ*B^(2*k))).card:ℝ)) ≤
        C*(κ^(((2*k:ℕ):ℝ)⁻¹)+1/T)*A^(n-2*k)*B^(2*(n-k))*(1+Real.log A)^P := by
  intro hkn
  obtain ⟨D,hD,hpoint⟩ := short_basis_bound hk hkn (by omega) θ hL hc
  obtain ⟨P,hP,hvol⟩ := tail_covolume_sum hk hn hθ hc hL
  have hp := zero_lt_one.trans_le hP
  refine ⟨D*P,P,mul_pos hD hp,hP,?_⟩
  intro A B T κ hA hB hT hκ S hnorm hdet hshort
  have hT' := zero_lt_one.trans_le hT
  have hsum := hvol A hA S (fun x hx i => (coeff_le x i).trans (hnorm x hx)) hdet
  let F := D*(κ^(((2*k:ℕ):ℝ)⁻¹)+1/T)*B^(2*(n-k))
  have hF : 0 ≤ F := by unfold F; positivity
  apply le_trans _ ((mul_le_mul_of_nonneg_left hsum hF).trans_eq (by unfold F; ring : _ = _))
  rw [mul_sum]
  apply sum_le_sum
  intro x hx
  obtain ⟨β,hβ,hsmall⟩ := hshort x hx
  apply (hpoint A B T κ (zero_lt_one.trans_le hA) hB hT hκ x (hnorm x hx) (hdet x hx)
    β hβ hsmall).trans_eq
  unfold F
  rw [div_pow,←pow_mul,Nat.mul_comm (n-k) 2]
  ring

end
end MaynardShortMinor

namespace MaynardArchIntersection

open NumberField Finset Filter MaynardCell MaynardBilinear MaynardMaximal MaynardBigVec MaynardArchDirection
open MaynardIntegralCoordinates MaynardLattice MaynardKernelArch MaynardReducedKernel
open MaynardShortMinor MaynardArchDoubleCount MaynardAdjugateDirections
open scoped Classical nonZeroDivisors

noncomputable section

variable {K : Type} [Field K] [NumberField K] {n k θ M H : ℕ}
  {A B d c C a R ε L D κ X α δ P Q : ℝ}

def normRows (n θ : ℕ) (X d : ℝ) : Finset (Vec n) :=
  (vectors n X).filter fun x => d*X^n ≤ |((mulMatrix (θ:ℤ) x).det:ℝ)|

theorem intersection_sum_le_normRows (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hkn : k ≤ n) (b : Fin (n-k) → Fin M) (I : (Ideal (𝓞 K))⁰)
    (ha : 0 < a) (hband : MaynardCell.inBand (n:=n) (k:=k) θ b a c) (hH : 0 < H)
    (hdet : ∀ (x : 𝓞 K) (y : ↥I.val), y ∈ insideBall hn E I A C H →
      meets hn E b H I x y →
      d*((n:ℝ)*C*A)^n ≤ |((mulMatrix (θ:ℤ) (coordinates hn E x)).det:ℝ)|)
    (S : Finset (↥I.val × ↥I.val))
    (hS : S ⊆ insideBall hn E I A C H ×ˢ insideBall hn E I A C H)
    (hminor : ∀ w ∈ S,
      (maxMinor hkn θ (coordinates hn E w.1.val) (coordinates hn E w.2.val):ℝ) ≤ R) :
    (∑ w ∈ S, intersectionCount hn E b H I A C w.1 w.2) ≤
      ∑ x ∈ normRows n θ ((n:ℝ)*C*A) d,
        ((smallPairs (tailRows hkn (θ:ℤ) x) hkn θ
          (columnScale n I C * H / A) (columnScale n I C * H / A) R).card:ℝ) := by
  let V := normRows n θ ((n:ℝ)*C*A) d
  let F := fun (w : ↥I.val × ↥I.val) (x : Vec n) =>
    x ∈ (jointRows hn E hkn I w.1 w.2).mulVecLin.ker
  have hrow (w : ↥I.val × ↥I.val) (hw : w ∈ S) :
      intersectionCount hn E b H I A C w.1 w.2 ≤ ∑ x ∈ V, if F w x then (1:ℝ) else 0 := by
    rw [sum_boole,intersectionCount]
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun x => coordinates hn E x.val)
    · intro x hx
      obtain ⟨hout,hy,hz⟩ := mem_filter.mp hx
      have hzero : coordinates hn E x.val ≠ 0 := fun h =>
        (meets_nonzero hn E b H I w.1 ha hband hH hy).1
          (coordinates_injective hn E (h.trans (map_zero _).symm))
      have hnorm := euclidean_le_of_coord ((mem_coordinateBall hn E _ _ x).mp hout)
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_vectors.mpr ⟨hzero,?_⟩,
        hdet x.val w.1 (mem_product.mp (hS hw)).1 hy⟩,
        coordinates_mem_joint hn E hkn b H I w.1 w.2 hy hz⟩
      exact hnorm.trans_eq (mul_assoc ..).symm
    · exact fun _ _ _ _ h => Subtype.ext (coordinates_injective hn E h)
  apply (sum_le_sum (s:=S) hrow).trans
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  rw [sum_boole]
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (pairCoordinates hn E I) _ (pairCoordinates_injective hn E I).injOn
  intro w hw
  obtain ⟨hw,hker⟩ := mem_filter.mp hw
  obtain ⟨hy,hz⟩ := mem_product.mp (hS hw)
  obtain ⟨hleft,hright⟩ := (MaynardDoubleKernel.mem_iff hkn θ x
    (coordinates hn E w.1.val) (coordinates hn E w.2.val)).mp hker
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_points.mpr ⟨hleft,?_⟩,
    mem_points.mpr ⟨hright,?_⟩⟩,fun j => (minor_le_max hkn θ _ _ j).trans (hminor w hw)⟩
  · rw [mul_div_assoc]
    exact inside_bound hn E I w.1 hy
  · rw [mul_div_assoc]
    exact inside_bound hn E I w.2 hz

theorem split_normRows (hkn : k ≤ n) (θ : ℕ) (X d B R H α : ℝ) :
    let f := fun x : Vec n => ((smallPairs (tailRows hkn (θ:ℤ) x) hkn θ B B R).card:ℝ)
    (∑ x ∈ normRows n θ X d, f x) ≤
      (∑ x ∈ (normRows n θ X d).filter (short hkn θ H B α), f x) +
      ∑ x ∈ vectors n X, if short hkn θ H B α x then (0:ℝ)
        else ((points (tailRows hkn (θ:ℤ) x) B).card:ℝ)^2 := by
  intro f
  rw [sum_filter]
  let g := fun x : Vec n => if short hkn θ H B α x then (0:ℝ)
    else ((points (tailRows hkn (θ:ℤ) x) B).card:ℝ)^2
  have hg (x) : 0 ≤ g x := by unfold g; split <;> positivity
  apply le_trans _ (add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg
    (show normRows n θ X d ⊆ vectors n X from filter_subset ..) (fun x _ _ => hg x)))
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro x _
  unfold g
  split
  · simp
  · rw [zero_add]
    unfold f smallPairs
    rw [pow_two,←Nat.cast_mul,←card_product]
    exact Nat.cast_le.mpr (card_le_card (filter_subset ..))

theorem normRows_bound (hk : 1 ≤ k) (hn : 3*k < n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ) (hd : 0 < d) (hε : 0 < ε) :
    let hkn := (by omega : k ≤ n)
    ∃ C P α δ : ℝ, 0 < C ∧ 1 ≤ P ∧ 0 < α ∧ 0 < δ ∧
    ∀ᶠ H : ℝ in atTop, ∀ X B κ : ℝ, 1 ≤ X → 1 ≤ B → B ≤ H^2 →
      X^k * H^ε ≤ B^(n-k) → 0 ≤ κ →
      (∑ x ∈ normRows n θ X d,
        ((smallPairs (tailRows hkn (θ:ℤ) x) hkn θ B B (κ*B^(2*k))).card:ℝ)) ≤
        (C*(κ^(((2*k:ℕ):ℝ)⁻¹)+1/H^α)*(1+Real.log X)^P + H^(-δ))*X^(n-2*k)*(B*B)^(n-k) := by
  intro hkn
  obtain ⟨C,P,hC,hP,hshort⟩ := short_basis_sum hk hn hθ zero_lt_one hd
  obtain ⟨α,δ,hα,hδ,hbig⟩ := big_vec hk hn hθ hε
  refine ⟨C,P,α,δ,hC,hP,hα,hδ,?_⟩
  filter_upwards [hbig,eventually_ge_atTop (1:ℝ)] with H hb hH
  intro X B κ hX hB hB' hXB hκ
  let S := (normRows n θ X d).filter (short hkn θ H B α)
  have hT := Real.one_le_rpow hH hα.le
  have hcount := hshort X B (H^α) κ hX (zero_lt_one.trans_le hB) hT hκ S
    (fun x hx => by
      rw [one_mul]
      exact (mem_vectors.mp (mem_filter.mp (mem_filter.mp hx).1).1).2)
    (fun x hx => (mem_filter.mp (mem_filter.mp hx).1).2)
    (fun x hx => by
      obtain ⟨β,hβ,hsmall⟩ := (mem_filter.mp hx).2
      exact ⟨β,hβ,fun i => (le_div_iff₀ (zero_lt_one.trans_le hT)).mpr (hsmall i)⟩)
  apply (split_normRows hkn θ X d B (κ*B^(2*k)) H α).trans
  apply (add_le_add hcount (hb X B hX hB hB' hXB)).trans_eq
  rw [pow_mul,pow_two B]
  ring

private theorem rpow_log_absorb (hα : 0 < α) (R : ℝ) :
    ∀ᶠ H : ℕ in atTop, (H:ℝ)^(-α) ≤ (Real.log H)^(-R) := by
  filter_upwards [exp_absorb zero_lt_one hα 1 R,eventually_gt_atTop (0:ℕ)] with H h hH
  rw [Real.rpow_one,one_mul,one_div,← Real.rpow_neg (by positivity : 0 ≤ (Real.log H))] at h
  rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr hH),mul_comm _ (-α)]
  exact h

private theorem log_absorb_aux {x y Z : ℝ} (hx : 1 ≤ x) (hP : 1 ≤ P)
    (hC : 0 < C) (hQ : 0 < Q) (hy : 0 ≤ y) (hy' : y ≤ 3*x)
    (hZ : Z = |L|+P+1) (hlarge : Q*(C*2*(3:ℝ)^P + 1) ≤ x)
    {u v : ℝ} (hu' : u ≤ x^(-Z)) (hv : v ≤ x^(-Z)) :
    Q*(C*(x^(-Z)+u)*y^P+v) ≤ 1/x^L := by
  have hx0 := zero_lt_one.trans_le hx
  have hp := zero_le_one.trans hP
  have hm : x^(-Z) ≤ x^(-Z+P) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have hu2 : x^(-Z)+u ≤ 2*x^(-Z) := by linarith
  calc
    _ ≤ Q*(C*(2*x^(-Z))*(3*x)^P + x^(-Z+P)) := by
      exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul
        (mul_le_mul_of_nonneg_left hu2 hC.le) (Real.rpow_le_rpow hy hy' hp)
        (by positivity) (by positivity)) (hv.trans hm)) hQ.le
    _ = Q*(C*2*(3:ℝ)^P+1)*x^(-Z+P) := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ)≤3) hx0.le,Real.rpow_add hx0]
      ring
    _ ≤ x*x^(-Z+P) := mul_le_mul_of_nonneg_right hlarge (by positivity)
    _ = x^(-|L|) := by
      conv_lhs => lhs; rw [← Real.rpow_one x]
      rw [←Real.rpow_add hx0]
      congr 1
      linarith only [hZ]
    _ ≤ 1/x^L := by
      rw [one_div,←Real.rpow_neg hx0.le]
      exact Real.rpow_le_rpow_of_exponent_le hx (neg_le_neg (le_abs_self L))

theorem log_minor_absorb {m : ℕ} (hm : 0 < m) (hα : 0 < α) (hδ : 0 < δ)
    (hP : 1 ≤ P) (hC : 0 < C) (hQ : 0 < Q) (L : ℝ) :
    ∃ W : ℝ, 1 ≤ W ∧ ∀ᶠ H : ℕ in atTop, ∀ X : ℝ, 1 ≤ X → X ≤ (H:ℝ)^2 →
      Q*(C*((1/(Real.log H)^W)^((m:ℝ)⁻¹)+1/(H:ℝ)^α)*(1+Real.log X)^P + (H:ℝ)^(-δ))
        ≤ 1/(Real.log H)^L := by
  let Z := |L|+P+1
  have hZ : 1 ≤ Z := le_add_of_nonneg_left (add_nonneg (abs_nonneg L) (zero_le_one.trans hP))
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨Z*m,one_le_mul_of_one_le_of_one_le hZ hm',?_⟩
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [rpow_log_absorb hα Z,rpow_log_absorb hδ Z,
    hlog.eventually_ge_atTop 1,hlog.eventually_ge_atTop (Q*(C*2*(3:ℝ)^P+1)),
    eventually_gt_atTop (0:ℕ)] with H hu hv hL hlarge hH
  intro X hX hX'
  have hH₀ : (0:ℝ) < H := Nat.cast_pos.mpr hH
  have hx := zero_lt_one.trans_le (show 1 ≤ Real.log H from hL)
  have hy : 1+Real.log X ≤ 3*Real.log H := by
    have h := Real.log_le_log (zero_lt_one.trans_le hX) hX'
    rw [Real.log_pow] at h
    norm_num at h
    linarith only [h,show 1 ≤ Real.log H from hL]
  have hpow : (1/(Real.log H)^(Z*m))^((m:ℝ)⁻¹) = (Real.log H)^(-Z) := by
    rw [one_div,←Real.rpow_neg hx.le,← Real.rpow_mul hx.le,neg_mul,mul_inv_cancel_right₀
      (by positivity : (m:ℝ) ≠ 0)]
  rw [hpow,one_div ((H:ℝ)^α),←Real.rpow_neg hH₀.le]
  exact log_absorb_aux hL hP hC hQ (add_nonneg zero_le_one (Real.log_nonneg hX)) hy
    rfl hlarge hu hv

theorem normRows_log_saving (hk : 1 ≤ k) (hn : 3*k < n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ) (hd : 0 < d) (hε : 0 < ε)
    {F : ℝ} (hF : 1 ≤ F) (hD : 1 ≤ D) (L : ℝ) :
    let hkn := (by omega : k ≤ n)
    ∃ W : ℝ, 1 ≤ W ∧ ∀ᶠ H : ℕ in atTop, ∀ A : ℝ, 1 ≤ A →
      (H:ℝ)^(((k:ℝ)+ε)/n) ≤ H/A →
      let B := D*H/A
      4*(∑ x ∈ normRows n θ (F*A) d,
        ((smallPairs (tailRows hkn (θ:ℤ) x) hkn θ B B (1/(Real.log H)^W*B^(2*k))).card:ℝ))
      ≤ (H:ℝ)^(2*(n-k))/A^n/(Real.log H)^L := by
  intro hkn
  let Q := 4*(F^(n-2*k)*D^(2*(n-k)))
  have hF' := zero_lt_one.trans_le hF
  have hD' := zero_lt_one.trans_le hD
  have hQ : 0 < Q := by unfold Q; positivity
  obtain ⟨C,P,α,δ,hC,hP,hα,hδ,hbound⟩ := normRows_bound hk hn hθ hd (half_pos hε)
  obtain ⟨W,hW,hlog⟩ := log_minor_absorb (m:=2*k) (by omega) hα hδ hP hC hQ L
  refine ⟨W,hW,?_⟩
  have htop := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [hlog,column_scales (by omega : 0 < n) hkn hF hD hε,htop.eventually hbound,
    htop.eventually_ge_atTop F,eventually_gt_atTop (1:ℕ)] with H hlog' hscale hb hHF hH
  intro A hA hsize B
  have hA' := zero_lt_one.trans_le hA
  have hlog₀ : 0 < Real.log H := Real.log_pos (by exact_mod_cast hH)
  obtain ⟨hX,hB,hB',hs,hAH⟩ := hscale A hA hsize
  have hX' : F*A ≤ (H:ℝ)^2 := by
    rw [sq]
    exact mul_le_mul hHF hAH hA'.le (Nat.cast_nonneg _)
  have hcount := hb (F*A) B (1/(Real.log H)^W) hX hB hB' hs (by positivity)
  have hsave := hlog' (F*A) hX hX'
  apply (mul_le_mul_of_nonneg_left hcount (by norm_num : (0:ℝ) ≤ 4)).trans
  rw [mul_assoc _ ((F*A)^(n-2*k)),scale_identity (by omega : 2*k ≤ n) F D H A hA']
  exact le_trans (le_of_eq (by unfold Q;ring)) ((mul_le_mul_of_nonneg_right hsave
    (by positivity : 0 ≤ (H:ℝ)^(2*(n-k))/A^n)).trans_eq (by ring))

theorem small_minor_abs_log_saving (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (hkn : k ≤ n)
    (b : Fin (n-k) → Fin M) (I : (Ideal (𝓞 K))⁰)
    (hk : 1 ≤ k) (h4 : 3*k < n) (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ)
    (ha : 0 < a) (hband : MaynardCell.inBand (n:=n) (k:=k) θ b a c)
    (hC : 1 ≤ C) (hε : 0 < ε) (L : ℝ) :
    ∃ W : ℝ, 1 ≤ W ∧ ∀ᶠ H : ℕ in atTop, ∀ A : ℝ, 1 ≤ A → (H:ℝ)^(((k:ℝ)+ε)/n) ≤ H/A →
      ∀ S : Finset (↥I.val × ↥I.val), S ⊆ insideBall hn E I A C H ×ˢ insideBall hn E I A C H →
      (∀ w ∈ S, (maxMinor hkn θ (coordinates hn E w.1.val) (coordinates hn E w.2.val):ℝ)
        ≤ ((H:ℝ)/A)^(2*k)/(Real.log H)^W) →
      4*(∑ w ∈ S, intersectionCount hn E b H I A C w.1 w.2) ≤
          (H:ℝ)^(2*(n-k))/A^n/(Real.log H)^L := by
  let F := (n:ℝ)*C
  let D := columnScale n I C
  have hF : 1 ≤ F := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn) hC
  have hD : 1 ≤ D := columnScale_ge_one hn I hC
  have hF' := zero_lt_one.trans_le hF
  obtain ⟨d,hd,hlower⟩ := outside_lower hn E ha hband (zero_lt_one.trans_le hC)
  obtain ⟨W,hW,hsave⟩ := normRows_log_saving hk h4 hθ (div_pos hd (pow_pos hF' n)) hε hF hD L
  refine ⟨W,hW,?_⟩
  filter_upwards [hsave,eventually_gt_atTop (1:ℕ)] with H hsave' hH
  intro A hA hsize S hS hminor
  have hA' := zero_lt_one.trans_le hA
  have hH' := zero_lt_one.trans hH
  have hlog : 0 < Real.log H := Real.log_pos (by exact_mod_cast hH)
  have hdet (x : 𝓞 K) (y : ↥I.val) (hy : y ∈ insideBall hn E I A C H)
      (h : meets hn E b H I x y) :
      d/F^n*(F*A)^n ≤ |((mulMatrix (θ:ℤ) (coordinates hn E x)).det:ℝ)| := by
    apply le_trans _ (hlower I hA' hH' x y hy h)
    rw [mul_pow F A n,←mul_assoc,div_mul_cancel₀ _ (pow_pos hF' n).ne']
  have hcompare : ((H:ℝ)/A)^(2*k)/(Real.log H)^W ≤
      1/(Real.log H)^W*(D*H/A)^(2*k) := by
    rw [mul_div_assoc,div_mul_eq_mul_div,one_mul]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (le_mul_of_one_le_left (by positivity) hD) _) (by positivity)
  have hint := intersection_sum_le_normRows hn E hkn b I ha hband hH' hdet S hS
    (fun w hw => (hminor w hw).trans hcompare)
  exact (mul_le_mul_of_nonneg_left hint (by norm_num : (0:ℝ) ≤ 4)).trans (hsave' A hA hsize)

theorem small_minor_log_saving (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (hkn : k ≤ n)
    (b : Fin (n-k) → Fin M) (I : (Ideal (𝓞 K))⁰)
    (hk : 1 ≤ k) (h4 : 3*k < n) (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ)
    (ha : 0 < a) (hband : MaynardCell.inBand (n:=n) (k:=k) θ b a c)
    (hC : 1 ≤ C) (hε : 0 < ε) (L : ℝ) :
    ∃ W : ℝ, 1 ≤ W ∧ ∀ᶠ H : ℕ in atTop, ∀ A : ℝ, 1 ≤ A → (H:ℝ)^(((k:ℝ)+ε)/n) ≤ H/A →
      ∀ S : Finset (↥I.val × ↥I.val), S ⊆ insideBall hn E I A C H ×ˢ insideBall hn E I A C H →
      (∀ w ∈ S, (maxMinor hkn θ (coordinates hn E w.1.val) (coordinates hn E w.2.val):ℝ)
        ≤ ((H:ℝ)/A)^(2*k)/(Real.log H)^W) →
      ∀ (J : Finset ℕ) (T : Finset (Ideal (𝓞 K))) (g : ℕ → Ideal (𝓞 K) → ℝ),
        (∀ y ∈ insideBall hn E I A C H, ∑ j ∈ J, |weight I T (g j) y| ≤ 2) →
        (∑ j ∈ J, |partialSecondMoment hn E b I H A C T (g j) S|) ≤
          (H:ℝ)^(2*(n-k))/A^n/(Real.log H)^L := by
  obtain ⟨W,hW,hbound⟩ := small_minor_abs_log_saving hn E hkn b I hk h4 hθ ha hband hC hε L
  refine ⟨W,hW,?_⟩
  filter_upwards [hbound] with H h
  intro A hA hsize S hS hminor J T g hw
  exact (weighted_abs_le hn E b I J T g S hS hw).trans (h A hA hsize S hS hminor)

end
end MaynardArchIntersection
