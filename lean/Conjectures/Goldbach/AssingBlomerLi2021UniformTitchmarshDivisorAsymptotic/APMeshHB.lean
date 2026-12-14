import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APMeshGridDefs
import Conjectures.Goldbach.HeathBrown1982GeneralizedVaughanIdentity

/-! Reindex the order-four Heath–Brown identity on the product boxes of the mesh.
The two blocks of the public identity are indexed by the two summands of a disjoint
union. On a product fibre the condition of being coprime to D separates exactly. -/

noncomputable section
open Finset Filter
open scoped Classical
namespace TDAP.Mesh
namespace HB

abbrev Idx (j : ℕ) := Fin j ⊕ Fin j

def limits (j M x : ℕ) : Idx j → ℕ := Sum.elim (fun _ => M) (fun _ => x)

def weights {j : ℕ} (r : Fin j) : Idx j → Option Bool :=
  Sum.elim (fun _ => none) (fun i => some (decide (i = r)))

def box (j M x D : ℕ) : Finset (Idx j → ℕ) :=
  rect D (fun _ => 0) (limits j M x)

def raw (j M t : ℕ) : ℝ :=
  ∑ mn ∈ ((Fintype.piFinset (fun _ : Fin j => Icc 1 M)).product
    (Fintype.piFinset (fun _ : Fin j => Icc 1 t))).filter
      (fun mn => (∏ i, mn.1 i) * (∏ i, mn.2 i) = t),
    (∏ i, (ArithmeticFunction.moebius (mn.1 i) : ℝ)) *
      Real.log (∏ i, (mn.2 i : ℝ))

variable {j M x D t y : ℕ}

lemma mem_box {p : Idx j → ℕ} :
    p ∈ box j M x D ↔
      ∀ i, (0 < p i ∧ p i ≤ limits j M x i) ∧ (p i).Coprime D := by
  simp only [box, rect, Fintype.mem_piFinset, piece, mem_filter, mem_Ioc]

lemma cop_box {p : Idx j → ℕ} (hp : p ∈ box j M x D) :
    (∏ i, p i).Coprime D :=
  Nat.coprime_prod_left_iff.mpr fun i _ => (mem_box.mp hp i).2

lemma weight_at (p : Idx j → ℕ) (r : Fin j) :
    prodWt (weights r) p =
      (∏ i, (ArithmeticFunction.moebius (p (.inl i)) : ℝ)) * Real.log (p (.inr r)) := by
  rw [prodWt, Fintype.prod_sum_type]
  congr 1
  trans ∏ i : Fin j, if i = r then Real.log (p (.inr i)) else 1
  · refine prod_congr rfl fun i _ => ?_
    by_cases h : i = r <;> simp [weights, wt, h]
  · rw [prod_ite_eq', ite_eq_left (mem_univ r)]

lemma fibre (j M : ℕ) (ht : 0 < t) (htx : t ≤ x) (htD : t.Coprime D) :
    raw j M t =
      ∑ p ∈ (box j M x D).filter (fun p => (∏ i, p i) = t),
        ∑ r : Fin j, prodWt (weights r) p := by
  symm
  unfold raw
  apply sum_equiv (Equiv.sumArrowEquivProdArrow (Fin j) (Fin j) ℕ)
  · intro p
    change p ∈ _ ↔ ((fun i => p (.inl i)), (fun i => p (.inr i))) ∈ _
    simp only [mem_filter, product_eq_sprod, mem_product, Fintype.mem_piFinset, mem_Icc, mem_box]
    rw [Fintype.prod_sum_type]
    constructor
    · rintro ⟨hp, he⟩
      refine ⟨⟨fun i => (hp (.inl i)).1, fun i => ⟨(hp (.inr i)).1.1, ?_⟩⟩, he⟩
      apply Nat.le_of_dvd ht
      rw [← he, ← Fintype.prod_sum_type p]
      exact dvd_prod_of_mem p (mem_univ (Sum.inr i : Idx j))
    · rintro ⟨⟨hl,hr⟩, he⟩
      refine ⟨fun i => ⟨?_, ?_⟩, he⟩
      · cases i with
        | inl i => exact hl i
        | inr i => exact ⟨(hr i).1, (hr i).2.trans htx⟩
      · apply htD.of_dvd_left
        rw [← he, ← Fintype.prod_sum_type p]
        exact dvd_prod_of_mem p (mem_univ i)
  · intro p hp
    change (∑ r : Fin j, prodWt (weights r) p) =
      (∏ i, (ArithmeticFunction.moebius (p (.inl i)) : ℝ)) *
        Real.log (∏ i, (p (.inr i) : ℝ))
    have hpos (i : Fin j) (_ : i ∈ univ) : (p (.inr i) : ℝ) ≠ 0 := by
      exact_mod_cast (mem_box.mp (mem_filter.mp hp).1 (.inr i)).1.1.ne'
    rw [Real.log_prod hpos, Finset.mul_sum]
    exact sum_congr rfl fun r _ => weight_at p r

def part (M x D y : ℕ) (K : ℕ → ℝ) {j : ℕ} (r : Fin j) : ℝ :=
  ∑ p ∈ box j M x D,
    prodWt (weights r) p * (if (∏ i, p i) ∈ Ioc y x then K (∏ i, p i) else 0)

lemma collect (j M x D y : ℕ) (K : ℕ → ℝ) :
    (∑ t ∈ piece D y x, raw j M t * K t) =
      ∑ r : Fin j, part M x D y K r := by
  calc
    _ = ∑ t ∈ piece D y x, ∑ p ∈ box j M x D,
          (∑ r : Fin j, prodWt (weights r) p) *
            (if (∏ i, p i) = t then K t else 0) := by
      refine sum_congr rfl fun t ht => ?_
      obtain ⟨hty,htD⟩ := mem_filter.mp ht
      obtain ⟨hy,hx⟩ := mem_Ioc.mp hty
      rw [fibre j M (Nat.zero_lt_of_lt hy) hx htD, sum_mul, sum_filter]
      refine sum_congr rfl fun p _ => ?_
      rw [mul_ite, mul_zero]
    _ = ∑ p ∈ box j M x D, ∑ r : Fin j,
          prodWt (weights r) p * (if (∏ i, p i) ∈ Ioc y x then K (∏ i, p i) else 0) := by
      rw [sum_comm]
      refine sum_congr rfl fun p hp => ?_
      rw [← Finset.mul_sum, sum_ite_eq, ← sum_mul]
      by_cases h : (∏ i, p i) ∈ Ioc y x
      · have h' : (∏ i, p i) ∈ piece D y x := mem_filter.mpr ⟨h, cop_box hp⟩
        rw [ite_eq_left h', ite_eq_left h]
      · have h' : (∏ i, p i) ∉ piece D y x := fun h' => h (mem_filter.mp h').1
        rw [ite_eq_right h', ite_eq_right h]
    _ = _ := sum_comm

def coeff (j : ℕ) : ℝ := (-1 : ℝ) ^ (j-1) * ((4 : ℕ).choose j : ℝ) / (j : ℝ)

lemma identity (M t : ℕ) (hM : 1 ≤ M) (ht : 1 ≤ t) (htM : t < M ^ 4) :
    ArithmeticFunction.vonMangoldt t = ∑ j ∈ Icc 1 4, coeff j * raw j M t := by
  rw [Conjectures.Goldbach.HeathBrown1982GeneralizedVaughanIdentity
    4 M t (by decide) hM ht htM]
  refine sum_congr rfl fun j _ => ?_
  unfold coeff raw
  congr!

lemma expand (x D y M : ℕ) (K : ℕ → ℝ) (hM : 1 ≤ M) (hcut : x < M ^ 4) :
    (∑ t ∈ piece D y x, ArithmeticFunction.vonMangoldt t * K t) =
      ∑ j ∈ Icc 1 4, coeff j * ∑ r : Fin j, part M x D y K r := by
  calc
    _ = ∑ t ∈ piece D y x, ∑ j ∈ Icc 1 4, coeff j * raw j M t * K t := by
      refine sum_congr rfl fun t ht => ?_
      obtain ⟨hy,hx⟩ := mem_Ioc.mp (mem_filter.mp ht).1
      rw [← sum_mul]
      rw [identity M t hM (Nat.zero_lt_of_lt hy) (hx.trans_lt hcut)]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      simp only [mul_assoc, ← Finset.mul_sum, collect]

def cut (x : ℕ) : ℕ := ⌊(x : ℝ) ^ (0.25 : ℝ)⌋₊ + 1

lemma cut_pos (x : ℕ) : 1 ≤ cut x := Nat.succ_pos _

lemma cut_pow (x : ℕ) : x < cut x ^ 4 := by
  have h : (x : ℝ) ^ (0.25 : ℝ) < (cut x : ℝ) := by
    rw [cut, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have hpow := pow_lt_pow_left₀ h (by positivity) (by decide : (4 : ℕ) ≠ 0)
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _),
      show (0.25 : ℝ) * (↑(4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at hpow
  exact_mod_cast hpow

lemma cut_bound : ∀ᶠ x : ℕ in atTop,
    (cut x : ℝ) ≤ (x : ℝ) ^ (0.251 : ℝ) ∧ cut x ≤ x := by
  have hlim : Tendsto (fun x : ℕ => (x : ℝ) ^ (0.001 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.001)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, hlim.eventually (eventually_ge_atTop 2)] with x hx hl
  have h1 : 1 ≤ (x : ℝ) := by exact_mod_cast hx
  have h2 : (cut x : ℝ) ≤ (x : ℝ) ^ (0.251 : ℝ) := by
    rw [cut, Nat.cast_add, Nat.cast_one, show (0.251 : ℝ) = 0.25 + 0.001 by norm_num,
        Real.rpow_add (zero_lt_one.trans_le h1)]
    calc
      _ ≤ (x : ℝ) ^ (0.25 : ℝ) + (x : ℝ) ^ (0.25 : ℝ) := by
        exact add_le_add (Nat.floor_le (by positivity)) (Real.one_le_rpow h1 (by norm_num))
      _ ≤ _ := by
        rw [← mul_two]
        exact mul_le_mul_of_nonneg_left hl (by positivity)
  exact ⟨h2, Nat.cast_le (α := ℝ) |>.mp (h2.trans
    ((Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (0.251 : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _)))⟩

def mass : ℝ := ∑ j ∈ Icc 1 4, |coeff j| * (j : ℝ)

lemma bound {K : ℕ → ℝ} (hx : 1 ≤ x) (hc : mass ≤ L x)
    (h : ∀ j ∈ Icc 1 4, ∀ r : Fin j,
      |part (cut x) x D y K r| ≤ (x:ℝ) / L x ^ 270) :
    |∑ t ∈ piece D y x, ArithmeticFunction.vonMangoldt t * K t| ≤
      (x:ℝ) / L x ^ 250 := by
  have hl := one_le_L hx
  have hpos := zero_lt_one.trans_le hl
  rw [expand x D y (cut x) K (cut_pos x) (cut_pow x)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ Icc 1 4, (|coeff j| * (j : ℝ)) * ((x:ℝ) / L x ^ 270) := by
      refine sum_le_sum fun j hj => ?_
      rw [abs_mul, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      refine (abs_sum_le_sum_abs _ _).trans ?_
      simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using
        (sum_le_sum (s := (univ : Finset (Fin j))) fun r _ => h j hj r)
    _ = mass * ((x:ℝ) / L x ^ 270) := (sum_mul _ _ _).symm
    _ ≤ L x ^ 20 * ((x:ℝ) / L x ^ 270) :=
      mul_le_mul_of_nonneg_right (hc.trans (le_self_pow₀ hl (by decide))) (by positivity)
    _ = _ := by
      rw [show 270 = 20 + 250 by decide, pow_add]
      field_simp

end HB

theorem von_of_boxes (H : AllBoxes) : ∀ᶠ x : ℕ in atTop, ∀ {D : ℕ} {K : ℕ → ℝ},
    EdgePay x K → RectPay x D K → MangoldtPay x D K := by
  filter_upwards [H, HB.cut_bound, eventually_ge_atTop 1,
    tendsto_L.eventually (eventually_ge_atTop HB.mass)] with x hb hcut hx hc
  intro D K he hr y hy
  refine HB.bound hx hc ?_
  intro j hj r
  apply hb he hr (HB.limits j (HB.cut x) x) (HB.weights r) _ _ _ _ y hy
  · have h4 := (mem_Icc.mp hj).2
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  · rintro (i | i)
    · exact HB.cut_pos _
    · exact hx
  · rintro (i | i)
    · exact hcut.2
    · exact le_rfl
  · rintro (i | i) hi
    · exact hcut.1
    · simp [HB.weights] at hi

end TDAP.Mesh
end
