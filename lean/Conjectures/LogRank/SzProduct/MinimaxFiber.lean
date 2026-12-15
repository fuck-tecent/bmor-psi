import Conjectures.LogRank.SzProduct.Minimax

namespace SZC.Minimax

variable {I α X : Type} [DecidableEq X]

/-- The first coordinate tracks mass on the original anchors. -/
def atom (π : α → X) (K : α → Matrix I I ℝ) (a : α) : (X → ℝ) × Matrix I I ℝ :=
  (fun x => if π a = x then 1 else 0, K a)

def eligible (π : α → X) (μ : X → ℝ) (K : α → Matrix I I ℝ) :
    Set ((X → ℝ) × Matrix I I ℝ) :=
  {Z | Z ∈ convexHull ℝ (Set.range (atom π K)) ∧ ∀ x, Z.1 x ≤ 4 * μ x}

lemma eligible_convex (π : α → X) (μ : X → ℝ) (K : α → Matrix I I ℝ) :
    Convex ℝ (eligible π μ K) := by
  rintro Q ⟨hQ,hq⟩ R ⟨hR,hr⟩ a b ha hb hab
  refine ⟨convex_convexHull ℝ _ hQ hR ha hb hab, ?_⟩
  intro x
  change a * Q.1 x + b * R.1 x ≤ 4 * μ x
  calc
    _ ≤ a * (4 * μ x) + b * (4 * μ x) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (hq x) ha) (mul_le_mul_of_nonneg_left (hr x) hb)
    _ = _ := by rw [← add_mul, hab, one_mul]

lemma eligible_repr {π : α → X} {μ : X → ℝ} {K : α → Matrix I I ℝ}
    {Z : (X → ℝ) × Matrix I I ℝ} (hZ : Z ∈ eligible π μ K) :
    ∃ (s : Finset α) (w : α → ℝ), (∀ a ∈ s, 0 ≤ w a) ∧ (∑ a ∈ s, w a) = 1 ∧
      (∑ a ∈ s, w a • K a) = Z.2 ∧
      ∀ x, ∑ a ∈ s.filter (fun a => π a = x), w a ≤ 4 * μ x := by
  obtain ⟨hm,hb⟩ := hZ
  rw [convexHull_range_eq_exists_affineCombination] at hm
  obtain ⟨s,w,hw,hw1,he⟩ := hm
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1] at he
  subst Z
  refine ⟨s,w,hw,hw1,?_,?_⟩
  · simp only [Prod.snd_sum, Prod.smul_snd, atom]
  · intro x
    simpa only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, atom,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_filter] using hb x

lemma eligible_witness [Fintype I] (π : α → X) (μ : X → ℝ) (K : α → Matrix I I ℝ) (c : ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (Q : Matrix I I ℝ) (T : Finset X)
    (hT : 1/4 < ∑ x ∈ T, μ x)
    (h : ∀ x ∈ T, ∃ a, π a = x ∧ (Q * K a).trace < c) :
    ∃ Z ∈ eligible π μ K, (Q * Z.2).trace < c := by
  classical
  let D := ∑ x ∈ T, μ x
  have hD : 1/4 < D := hT
  have hd : 0 < D := by linarith
  have hpos : ∃ x ∈ T, 0 < μ x := by
    by_contra! hn
    exact hd.not_ge (Finset.sum_nonpos hn)
  obtain ⟨x₀,hx₀,hpos⟩ := hpos
  have : Nonempty α := ⟨(h x₀ hx₀).choose⟩
  choose! a hπ hK using h
  let w : X → ℝ := fun x => μ x / D
  have hw (x : X) : 0 ≤ w x := div_nonneg (hμ x) hd.le
  have hw1 : ∑ x ∈ T, w x = 1 := by
    simp only [w, ← Finset.sum_div]
    exact div_self hd.ne'
  let Z := ∑ x ∈ T, w x • atom π K (a x)
  refine ⟨Z, ⟨?_,?_⟩, ?_⟩
  · refine (convex_convexHull ℝ _).sum_mem (fun x _ => hw x) hw1 fun x _ => ?_
    exact subset_convexHull ℝ _ ⟨a x, rfl⟩
  · intro x
    have hentry : Z.1 x = ∑ y ∈ T, if y = x then w y else 0 := by
      simp only [Z, Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply,
        atom, smul_eq_mul, mul_ite, mul_one, mul_zero]
      exact Finset.sum_congr rfl fun y hy => by rw [hπ y hy]
    rw [hentry, Finset.sum_ite_eq']
    split
    · exact (div_le_iff₀ hd).mpr (by nlinarith only [mul_le_mul_of_nonneg_left hD.le (hμ x)])
    · exact mul_nonneg (by norm_num) (hμ x)
  · calc
      _ = ∑ x ∈ T, w x * (Q * K (a x)).trace := by
        simp only [Z, Prod.snd_sum, Prod.smul_snd, atom, Finset.mul_sum, mul_smul_comm,
          Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
      _ < ∑ x ∈ T, w x * c := by
        exact Finset.sum_lt_sum
          (fun x hx => mul_le_mul_of_nonneg_left (hK x hx).le (hw x))
          ⟨x₀,hx₀,mul_lt_mul_of_pos_left (hK x₀ hx₀) (div_pos hpos hd)⟩
      _ = c := by rw [← Finset.sum_mul, hw1, one_mul]

/-- The test-dependent conditional laws are mixed while preserving their uniform
domination by the original marginal law. -/
theorem mix_dominated [Fintype I] [DecidableEq I] [Nonempty I]
    (π : α → X) (μ : X → ℝ) (K : α → Matrix I I ℝ) (c : ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hK : ∀ a, (K a).IsSymm)
    (h : ∀ Q : Matrix I I ℝ, Q.PosSemidef → Q.trace = 1 →
      ∃ T : Finset X, 1/4 < ∑ x ∈ T, μ x ∧
        ∀ x ∈ T, ∃ a, π a = x ∧ (Q * K a).trace < c) :
    ∃ (s : Finset α) (w : α → ℝ), (∀ a ∈ s, 0 ≤ w a) ∧ (∑ a ∈ s, w a) = 1 ∧
      (c • (1 : Matrix I I ℝ) - ∑ a ∈ s, w a • K a).PosSemidef ∧
      ∀ x, ∑ a ∈ s.filter (fun a => π a = x), w a ≤ 4 * μ x := by
  let R : eligible π μ K → Matrix I I ℝ := fun Z => Z.val.2
  have hsym (Z : eligible π μ K) : (R Z).IsSymm := by
    obtain ⟨s,w,_,_,he,_⟩ := eligible_repr Z.property
    change Z.val.2.IsSymm
    rw [← he]
    unfold Matrix.IsSymm
    rw [Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun a _ => (hK a).smul (w a)
  have htest : ∀ Q : Matrix I I ℝ, Q.PosSemidef → Q.trace = 1 →
      ∃ Z, (Q * R Z).trace < c := by
    intro Q hQ ht
    obtain ⟨T,hT,hw⟩ := h Q hQ ht
    obtain ⟨Z,hZ,hz⟩ := eligible_witness π μ K c hμ Q T hT hw
    exact ⟨⟨Z,hZ⟩, hz⟩
  obtain ⟨t,u,hu,hu1,hpsd⟩ := mix R c hsym htest
  have hZ : (∑ z ∈ t, u z • z.val) ∈ eligible π μ K :=
    (eligible_convex π μ K).sum_mem hu hu1 fun z _ => z.property
  obtain ⟨s,w,hw,hw1,he,hb⟩ := eligible_repr hZ
  refine ⟨s,w,hw,hw1,?_,hb⟩
  rw [he]
  simpa only [R, Prod.snd_sum, Prod.smul_snd] using hpsd

lemma ev_le [Fintype X] (π : α → X) (μ : X → ℝ) (s : Finset α) (w : α → ℝ)
    (hb : ∀ x, ∑ a ∈ s.filter (fun a => π a = x), w a ≤ 4 * μ x)
    (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ a ∈ s, w a * f (π a) ≤ 4 * ∑ x, μ x * f x := by
  calc
    _ = ∑ x, ∑ a ∈ s, if π a = x then w a * f x else 0 := by
      rw [Finset.sum_comm]
      simp
    _ = ∑ x, (∑ a ∈ s.filter (fun a => π a = x), w a) * f x := by
      simp only [Finset.sum_mul, Finset.sum_filter, ite_mul, zero_mul]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hb x) (hf x)

end SZC.Minimax
