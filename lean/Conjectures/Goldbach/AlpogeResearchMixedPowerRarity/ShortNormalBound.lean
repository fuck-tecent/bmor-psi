import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.MinorPrimitiveClear

/- ShortNormalDefs -/
section

/-! The four columns are the normalized common differential and the
three normalized elliptic differentials, in that order. -/
namespace MixPow.Short
noncomputable section

def coord (a b : Slot → ℕ) : Col → ℕ := Sum.elim a b

variable {ι : Type}

def dn (a b : Slot → ℕ) (Z : Matrix ι Col ℚ) (k : ι) (i : Slot) : ℚ :=
  2 * (a i : ℚ) * Z k (.inl i) + 3 * (b i : ℚ)^2 * Z k (.inr i)

def forms (n : ℕ) (a b : Slot → ℕ) (Z : Matrix ι Col ℚ) :
    Matrix ι (Option Slot) ℚ :=
  Matrix.of fun k j => match j with
    | none => dn a b Z k 0 / (6 * (n : ℚ))
    | some i => (2 * (b i : ℚ) * Z k (.inl i) - 3 * (a i : ℚ) * Z k (.inr i)) /
        (6 * (n : ℚ))

def cnt [Fintype ι] (J : ι → Option Slot) : ℕ :=
  (Finset.univ.filter fun i => J i ≠ none).card

end
end MixPow.Short

end

/- ShortNormalExpand -/
section

/-! Expansion in columns. Summing over all choices of a column permits a
uniform treatment of repeated indices and of the empty determinant. -/
namespace MixPow.Short
open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem det_expand {β : Type} [Fintype β] (V : Matrix ι β ℚ)
    (W : Matrix ι ι ℚ) (c : ι → β → ℚ) (he : ∀ i k, W k i = ∑ b, c i b * V k b) :
    W.det = ∑ J : ι → β, (∏ i, c i (J i)) * (V.submatrix id J).det := by
  let d := (Matrix.detRowAlternating (n := ι) (R := ℚ)).toMultilinearMap
  let g (i : ι) (j : β) : ι → ℚ := c i j • (fun k => V k j)
  have hW : (fun i k => Wᵀ i k) = (fun i => ∑ j, g i j) := by
    funext i k
    rw [Finset.sum_apply]
    exact he i k
  rw [← det_transpose W]
  change d (fun i k => Wᵀ i k) = _
  rw [hW, d.map_sum (α := fun _ => β) g]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [← det_transpose (V.submatrix id J)]
  exact d.map_smul_univ (fun i => c i (J i)) (fun i k => V k (J i))

end MixPow.Short

end

/- ShortNormalBasis -/
section

/-! Express the normalized forms in the original columns and conversely.
The existence of a nonzero minor transfers by column multilinearity. -/
open Finset Matrix
namespace MixPow.Short
noncomputable section

variable {ι : Type} {n : ℕ} {a b : Slot → ℕ} {Z : Matrix ι Col ℚ}

def coef (n : ℕ) (a b : Slot → ℕ) : Option Slot → Col → ℚ
  | none, .inl i => if i = 0 then 2 * (a 0 : ℚ) / (6 * (n:ℚ)) else 0
  | none, .inr i => if i = 0 then 3 * (b 0 : ℚ)^2 / (6 * (n:ℚ)) else 0
  | some i, .inl j => if j = i then 2 * (b i : ℚ) / (6 * (n:ℚ)) else 0
  | some i, .inr j => if j = i then -(3 * (a i : ℚ) / (6 * (n:ℚ))) else 0

theorem forms_expansion (n : ℕ) (a b : Slot → ℕ) (Z : Matrix ι Col ℚ)
    (k : ι) (j : Option Slot) :
    forms n a b Z k j = ∑ u : Col, coef n a b j u * Z k u := by
  cases j <;> simp [Fintype.sum_sum_type, forms, dn, coef, ite_mul] <;> ring

private def back (a b : Slot → ℕ) : Col → Option Slot → ℚ
  | .inl i, none => 3 * (a i : ℚ)
  | .inr i, none => 2 * (b i : ℚ)
  | .inl i, some j => if j = i then 3 * (b i : ℚ)^2 else 0
  | .inr i, some j => if j = i then -(2 * (a i : ℚ)) else 0

private theorem recover (h : Rep n a b) (hn : 1 ≤ n)
    (ht : ∀ k i j, dn a b Z k i = dn a b Z k j) (k : ι) (u : Col) :
    Z k u = ∑ j, back a b u j * forms n a b Z k j := by
  have hn' : (n:ℚ) ≠ 0 := by positivity
  cases u with
  | inl i =>
    have he : (a i:ℚ)^2 + (b i:ℚ)^3 = n := by exact_mod_cast h.eqn i
    simp [Fintype.sum_option, forms, back, ite_mul]
    rw [ht k 0 i, dn]
    field_simp
    linear_combination -6 * Z k (.inl i) * he
  | inr i =>
    have he : (a i:ℚ)^2 + (b i:ℚ)^3 = n := by exact_mod_cast h.eqn i
    simp [Fintype.sum_option, forms, back, ite_mul]
    rw [ht k 0 i, dn]
    field_simp
    linear_combination -6 * Z k (.inr i) * he

theorem forms_nondegenerate [Fintype ι] [DecidableEq ι] (h : Rep n a b) (hn : 1 ≤ n)
    (hne : ∃ J : ι → Col, (Z.submatrix id J).det ≠ 0)
    (ht : ∀ k i j, dn a b Z k i = dn a b Z k j) :
    ∃ J : ι → Option Slot, ((forms n a b Z).submatrix id J).det ≠ 0 := by
  obtain ⟨I,hI⟩ := hne
  by_contra! hz
  apply hI
  rw [det_expand (forms n a b Z) (Z.submatrix id I) (fun i => back a b (I i)) (fun i k => recover h hn ht k (I i))]
  simp [hz]

end
end MixPow.Short

end

/- ShortNormalSize -/
section

/-! A coordinate in an elliptic column gains the sixth root of n.
The gain is retained separately for every column in a minor. -/

namespace MixPow.Short
open Finset

variable {n : ℕ} {a b : Slot → ℕ} {r : ℝ}

private theorem cross_le (h : Rep n a b) (hr : 0 < r) (hrn : r^6 = n) (i : Slot) :
    (a i : ℝ) * (b i : ℝ) * r ≤ n := by
  have he : (a i:ℝ)^2 + (b i:ℝ)^3 = n := by exact_mod_cast h.eqn i
  have ha : (a i:ℝ) ≤ r^3 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
    rw [← pow_mul, show (3:ℕ)*2 = 6 from rfl, hrn, ← he]
    exact le_add_of_nonneg_right (by positivity)
  have hb : (b i:ℝ) ≤ r^2 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
    rw [← pow_mul, show (2:ℕ)*3 = 6 from rfl, hrn, ← he]
    exact le_add_of_nonneg_left (by positivity)
  calc
    _ ≤ r^3 * r^2 * r := by gcongr
    _ = n := by rw [← hrn]; ring

private theorem coef_le (h : Rep n a b) (hr : 0 < r) (hrn : r^6 = n)
    (j : Option Slot) (u : Col) :
    |(coef n a b j u:ℝ)| * (if j ≠ none then r else 1) * (coord a b u:ℝ) ≤ 1 := by
  have hn : 0 < (n:ℝ) := hrn ▸ pow_pos hr _
  have he : (a 0:ℝ)^2 + (b 0:ℝ)^3 = n := by exact_mod_cast h.eqn 0
  cases j with
  | none =>
    cases u with
    | inl i =>
      by_cases hi : i = 0
      · subst i
        simp [coef, coord]
        rw [abs_of_nonneg (by positivity)]
        field_simp
        nlinarith [show 0 ≤ (b 0:ℝ)^3 by positivity]
      · simp [coef, hi]
    | inr i =>
      by_cases hi : i = 0
      · subst i
        simp [coef, coord]
        rw [abs_of_nonneg (by positivity)]
        field_simp
        nlinarith [sq_nonneg (a 0 : ℝ)]
      · simp [coef, hi]
  | some k =>
    have hcross := cross_le h hr hrn k
    cases u with
    | inl i =>
      by_cases hi : i = k
      · subst i
        simp [coef, coord]
        rw [abs_of_nonneg (by positivity)]
        field_simp
        linarith
      · simp [coef, hi]
    | inr i =>
      by_cases hi : i = k
      · subst i
        simp [coef, coord]
        rw [abs_of_nonneg (by positivity)]
        field_simp
        linarith
      · simp [coef, hi]

variable {ι : Type} [Fintype ι]

private theorem coef_prod (h : Rep n a b) (hr : 0 < r) (hrn : r^6 = n)
    (J : ι → Option Slot) (I : ι → Col) :
    |(∏ i, (coef n a b (J i) (I i) : ℝ))| * r^cnt J *
      (∏ i, (coord a b (I i) : ℝ)) ≤ 1 := by
  have he : r^cnt J = ∏ i, (if J i ≠ none then r else 1) := by
    rw [← prod_filter, prod_const, cnt]
  rw [he, abs_prod, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_le_one₀ ?_ (fun i _ => coef_le h hr hrn (J i) (I i))
  intro i _
  split <;> positivity

theorem coef_term (h : Rep n a b) (hr : 0 < r) (hrn : r^6 = n)
    {B : ℝ} (hB : 0 < B) (J : ι → Option Slot) (I : ι → Col) (Δ : ℤ)
    (hs : |(Δ:ℝ)| < B * ∏ i, (coord a b (I i):ℝ)) :
    |(∏ i, (coef n a b (J i) (I i) : ℝ)) * (Δ:ℝ)| * r^cnt J < B := by
  rw [abs_mul, mul_right_comm]
  let p := |(∏ i, (coef n a b (J i) (I i) : ℝ))| * r^cnt J
  have hp : 0 ≤ p := by unfold p; positivity
  change p * |(Δ:ℝ)| < B
  rcases hp.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]
    exact hB
  calc
    _ < p * (B * ∏ i, (coord a b (I i):ℝ)) := mul_lt_mul_of_pos_left hs h0
    _ = B * (p * ∏ i, (coord a b (I i):ℝ)) := by ring
    _ ≤ B * 1 := mul_le_mul_of_nonneg_left (coef_prod h hr hrn J I) hB.le
    _ = B := mul_one _

end MixPow.Short

end

/- ShortNormalBound -/
section

/-! Bounds for the minors of the normalized forms. The expansion uses
at most 6^6 terms. The same scale is used for every choice of columns. -/

namespace MixPow.Short
open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n X : ℕ} {a b : Slot → ℕ}
    {Z : Matrix ι Col ℚ} {D : ℤ} {Δ : (ι → Col) → ℤ}

private theorem expand_real (hD : D ≠ 0)
    (hd : ∀ I, (Z.submatrix id I).det = (Δ I : ℚ) / D)
    (J : ι → Option Slot) :
    (((D:ℚ) * ((forms n a b Z).submatrix id J).det : ℚ) : ℝ) =
      ∑ I : ι → Col, (∏ i, (coef n a b (J i) (I i) : ℝ)) * (Δ I:ℝ) := by
  have hp : (D:ℚ) ≠ 0 := by exact_mod_cast hD
  have hh : (D:ℚ) * ((forms n a b Z).submatrix id J).det =
      ∑ I : ι → Col, (∏ i, coef n a b (J i) (I i)) * (Δ I:ℚ) := by
    rw [det_expand Z ((forms n a b Z).submatrix id J) (fun i => coef n a b (J i))
        (fun i k => forms_expansion n a b Z k (J i)), mul_sum]
    refine sum_congr rfl fun I _ => ?_
    rw [hd]
    field_simp
  rw [hh]
  push_cast
  rfl

private theorem bound_aux (h : Rep n a b) {r B : ℝ} (hr : 0 < r) (hrn : r^6 = n)
    (hB : 0 < B) (hD : D ≠ 0)
    (hd : ∀ I, (Z.submatrix id I).det = (Δ I : ℚ) / D)
    (hs : ∀ I, |(Δ I:ℝ)| < B * ∏ i, (coord a b (I i):ℝ))
    (J : ι → Option Slot) :
    |(((D:ℚ) * ((forms n a b Z).submatrix id J).det : ℚ) : ℝ)| * r^cnt J <
      6^Fintype.card ι * B := by
  rw [expand_real hD hd]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)) ?_
  rw [sum_mul]
  refine lt_of_lt_of_eq (sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset (ι → Col)).Nonempty)
    (fun I _ => coef_term h hr hrn hB J I (Δ I) (hs I))) ?_
  simp [Col]

private theorem sixth (Y : ℕ) : ((Y:ℝ)^(1/6:ℝ))^6 = Y := by
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

private theorem heights {r T : ℝ} (hr : 0 < r) (hT : 1 ≤ T) (h : r ≤ T)
    {m : ℕ} (hm : m ≤ 6) :
    r^6 * (T^3)⁻¹ ≤ T^(3-m) * r^m := by
  have ht : 0 < T := zero_lt_one.trans_le hT
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), mul_right_comm, ← pow_add]
  calc
    r^6 = r^(6-m) * r^m := by rw [← pow_add, Nat.sub_add_cancel hm]
    _ ≤ T^(6-m) * r^m := by gcongr
    _ ≤ T^(3-m+3) * r^m := by
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hT (by omega)) (by positivity)

private theorem constants {r T : ℝ} (hr : 0 < r) (hT : 1 ≤ T) (h : r ≤ T)
    {d m : ℕ} (hd : d ≤ 6) (hm : m ≤ d) :
    (6 * r^6 * 6^d) * (6^d * (1 / 6^13 * (T^3)⁻¹)) ≤ T^(3-m) * r^m := by
  calc
    _ = (6^d * 6^d / (6:ℝ)^12) * (r^6 * (T^3)⁻¹) := by ring
    _ ≤ 1 * (r^6 * (T^3)⁻¹) := by
      have ht : 0 < T := zero_lt_one.trans_le hT
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [← pow_add, div_le_one (by norm_num)]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ _ := by rw [one_mul]; exact heights hr hT h (hm.trans hd)

theorem minor_bound (h : Rep n a b) (hn : 1 ≤ n) (hX : n ≤ X)
    (hc : Fintype.card ι ≤ 6) (hD : D ≠ 0)
    (hd : ∀ J, (Z.submatrix id J).det = (Δ J : ℚ) / D)
    (hsmall : ∀ J, |(Δ J:ℝ)| < (1/(6:ℝ)^13)*(X:ℝ)^(-(1/2:ℝ))*
      ∏ i,(coord a b (J i):ℝ))
    (J : ι → Option Slot) {e : ℤ}
    (he : (e:ℚ) = (6 * (n:ℚ) * 6^Fintype.card ι * D) *
      ((forms n a b Z).submatrix id J).det) :
    |(e:ℝ)| < ((X:ℝ)^(1/6:ℝ))^(3-cnt J) := by
  let r := (n:ℝ)^(1/6:ℝ)
  let T := (X:ℝ)^(1/6:ℝ)
  have hn' : (0:ℝ) < n := by positivity
  have hX' : (1:ℝ) ≤ X := by exact_mod_cast hn.trans hX
  have hx : (0:ℝ) < X := zero_lt_one.trans_le hX'
  have hr : 0 < r := by unfold r; positivity
  have hT : 1 ≤ T := Real.one_le_rpow hX' (by norm_num)
  have hrT : r ≤ T := Real.rpow_le_rpow hn'.le (by exact_mod_cast hX) (by norm_num)
  have hneg : (X:ℝ)^(-(1/2:ℝ)) = (T^3)⁻¹ := by
    unfold T
    rw [Real.rpow_neg (by positivity), ← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hm : cnt J ≤ Fintype.card ι := by
    exact (card_filter_le _ _).trans_eq card_univ
  have hm' := constants hr hT hrT hc hm
  rw [show r^6 = (n:ℝ) from sixth n, ← hneg] at hm'
  have hh := bound_aux h hr (sixth n) (by positivity) hD hd hsmall J
  have he' : (e:ℝ) = (6 * (n:ℝ) * 6^Fintype.card ι) *
      (((D:ℚ) * ((forms n a b Z).submatrix id J).det : ℚ) : ℝ) := by
    rw [mul_assoc _ (D:ℚ)] at he
    have he1 := congrArg (fun z : ℚ => (z : ℝ)) he
    push_cast at he1 ⊢
    exact he1
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ r^cnt J by positivity)
  rw [he', abs_mul, abs_of_pos (show 0 < 6 * (n:ℝ) * 6^Fintype.card ι by positivity),
    mul_assoc]
  exact (mul_lt_mul_of_pos_left hh (by positivity)).trans_le hm'
end MixPow.Short

end
