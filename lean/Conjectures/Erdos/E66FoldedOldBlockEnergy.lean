import Mathlib

namespace Fold5

open Finset

noncomputable section

variable {G : Type*} [AddCommGroup G] [Fintype G]

private def conv (v w : G → ℝ) (z : G) : ℝ := ∑ x : G, v x * w (z - x)

private def mixed (v w : G → ℝ) : ℝ := ∑ z : G, conv v w z ^ 2

private def corr (v : G → ℝ) (d : G) : ℝ := ∑ x : G, v x * v (x + d)

private lemma mixed_nonneg (v w : G → ℝ) : 0 ≤ mixed v w :=
  sum_nonneg fun _ _ => sq_nonneg _

private lemma expand_sq {I : Type*} [Fintype I] (h : I → ℝ) :
    (∑ x, h x) ^ 2 = ∑ x, ∑ y, h x * h y := by
  rw [sq, sum_mul]
  simp_rw [mul_sum]

private lemma shift (v w : G → ℝ) (x y : G) :
    (∑ z, v x * w (z - x) * (v y * w (z - y))) = v x * v y * corr w (y - x) := by
  symm
  rw [corr, mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight y) _ _ fun t => ?_
  change _ = v x * w (t + y - x) * (v y * w (t + y - y))
  rw [add_sub_cancel_right, show t + y - x = t + (y - x) by abel]
  ring

private lemma mixed_eq (v w : G → ℝ) :
    mixed v w = ∑ d, corr v d * corr w d := by
  calc
    _ = ∑ x, ∑ y, v x * v y * corr w (y - x) := by
      simp only [mixed, conv, expand_sq]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun y _ => shift v w x y
    _ = ∑ x, ∑ d, v x * v (x + d) * corr w d := by
      refine sum_congr rfl fun x _ => ?_
      symm
      refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun d => ?_
      change _ = v x * v (x + d) * corr w (x + d - x)
      rw [add_sub_cancel_left]
    _ = _ := by
      rw [sum_comm]
      simp only [corr, sum_mul]

private lemma mixed_cs (v w : G → ℝ) :
    mixed v w ^ 2 ≤ mixed v v * mixed w w := by
  rw [mixed_eq, mixed_eq v v, mixed_eq w w]
  simpa only [sq] using sum_mul_sq_le_sq_mul_sq univ (corr v) (corr w)

private lemma mixed_mono {v w : G → ℝ} (hv : ∀ z, 0 ≤ v z) (hle : ∀ z, v z ≤ w z) :
    mixed v v ≤ mixed w w := by
  refine sum_le_sum fun z _ => pow_le_pow_left₀ ?_ ?_ _
  · exact sum_nonneg fun x _ => mul_nonneg (hv x) (hv (z - x))
  · exact sum_le_sum fun x _ => mul_le_mul (hle x) (hle (z - x)) (hv (z - x))
      ((hv x).trans (hle x))

variable {I : Type*} [Fintype I]

-- Split the mass at each residue proportionally to the blocks covering it.
private lemma subblocks {X : Type*} (a : I → X → ℝ) (f : X → ℝ)
    (ha : ∀ i z, 0 ≤ a i z) (hf : ∀ z, 0 ≤ f z) (hle : ∀ z, f z ≤ ∑ i, a i z) :
    ∃ b : I → X → ℝ, (∀ z, f z = ∑ i, b i z) ∧
      (∀ i z, 0 ≤ b i z) ∧ (∀ i z, b i z ≤ a i z) := by
  let r := fun z => f z / ∑ i, a i z
  have hr (z : X) : 0 ≤ r z := div_nonneg (hf z) ((hf z).trans (hle z))
  have hr1 (z : X) : r z ≤ 1 := by
    rcases ((hf z).trans (hle z)).eq_or_lt with h | h
    · simp [r, ← h]
    · exact (div_le_one h).mpr (hle z)
  refine ⟨fun i z => r z * a i z, ?_, fun i z => mul_nonneg (hr z) (ha i z),
    fun i z => mul_le_of_le_one_left (ha i z) (hr1 z)⟩
  intro z
  rw [← mul_sum]
  by_cases hz : (∑ i, a i z) = 0
  · rw [hz, mul_zero]
    exact le_antisymm ((hle z).trans_eq hz) (hf z)
  · exact (div_mul_cancel₀ _ hz).symm

private lemma sum_est (b : I → G → ℝ) (f g : G → ℝ) (hs : ∀ z, f z = ∑ i, b i z)
    (t : I → ℝ) (ht : ∀ i, 0 ≤ t i) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ i, mixed (b i) g ≤ C * (t i)^2) :
    mixed f g ≤ C * (∑ i, t i)^2 := by
  have hc (z : G) : conv f g z = ∑ i, conv (b i) g z := by
    simp only [conv, hs, sum_mul]
    rw [sum_comm]
  calc
    _ = ∑ i, ∑ j, ∑ z, conv (b i) g z * conv (b j) g z := by
      simp only [mixed, hc, expand_sq]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ i, ∑ j, C * (t i * t j) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      apply le_of_sq_le_sq _ (mul_nonneg hC (mul_nonneg (ht i) (ht j)))
      calc
        _ ≤ mixed (b i) g * mixed (b j) g :=
          sum_mul_sq_le_sq_mul_sq univ (conv (b i) g) (conv (b j) g)
        _ ≤ C * (t i)^2 * (C * (t j)^2) :=
          mul_le_mul (h i) (h j) (mixed_nonneg _ _) ((mixed_nonneg _ _).trans (h i))
        _ = _ := by ring
    _ = _ := by rw [expand_sq, mul_sum]; simp_rw [mul_sum]

private lemma combine (a : I → G → ℝ) (f g : G → ℝ) (D : ℝ) (e : I → ℝ)
    (ha : ∀ i z, 0 ≤ a i z) (hf : ∀ z, 0 ≤ f z) (hle : ∀ z, f z ≤ ∑ i, a i z)
    (hD : 0 ≤ D) (he : ∀ i, 0 ≤ e i) (hblock : ∀ i, mixed (a i) (a i) ≤ D * e i) :
    mixed f g ^ 2 ≤ D * (∑ i, Real.sqrt (Real.sqrt (e i)))^4 * mixed g g := by
  obtain ⟨b, hs, hb, hba⟩ := subblocks a f ha hf hle
  have hgg : 0 ≤ D * mixed g g := mul_nonneg hD (mixed_nonneg _ _)
  let C := Real.sqrt (D * mixed g g)
  let t := fun i => Real.sqrt (Real.sqrt (e i))
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have ht (i : I) : 0 ≤ t i := Real.sqrt_nonneg _
  have h (i : I) : mixed (b i) g ≤ C * (t i)^2 := by
    apply le_of_sq_le_sq _ (mul_nonneg hC (sq_nonneg _))
    calc
      _ ≤ mixed (b i) (b i) * mixed g g := mixed_cs _ _
      _ ≤ D * e i * mixed g g := mul_le_mul_of_nonneg_right
        ((mixed_mono (hb i) (hba i)).trans (hblock i)) (mixed_nonneg _ _)
      _ = _ := by
        dsimp only [C, t]
        rw [Real.sq_sqrt (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hgg, Real.sq_sqrt (he i)]
        ring
  calc
    _ ≤ (C * (∑ i, t i)^2)^2 :=
      pow_le_pow_left₀ (mixed_nonneg _ _) (sum_est b f g hs t ht C hC h) _
    _ = _ := by
      dsimp only [C, t]
      rw [mul_pow, Real.sq_sqrt hgg]
      ring

private def block (S : Finset ℕ) {q : ℕ} (z : ZMod (q + 1)) : ℝ :=
  ((S.filter (fun a : ℕ => (a : ZMod (q + 1)) = z)).card : ℝ)

private def countPairs (S : Finset ℕ) (t : ℕ) : ℝ :=
  (((S.product S).filter (fun ab => ab.1 + ab.2 = t)).card : ℝ)

private def ordinary (N : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ t ∈ range (2 * N - 1), countPairs S t ^ 2

private lemma block_conv {N q : ℕ} (S : Finset ℕ) (hS : S ⊆ range N)
    (z : ZMod (q + 1)) :
    conv (block S) (block S) z =
      ∑ t ∈ range (2 * N - 1) with ((t : ℕ) : ZMod (q + 1)) = z, countPairs S t := by
  have hmap : ∀ ab ∈ S ×ˢ S, ab.1 + ab.2 ∈ range (2 * N - 1) := by
    intro ab hab
    obtain ⟨ha, hb⟩ := mem_product.mp hab
    have := mem_range.mp (hS ha)
    have := mem_range.mp (hS hb)
    rw [mem_range]
    omega
  calc
    _ = ∑ a ∈ S, block S (z - (a : ZMod (q + 1))) := by
      have h := sum_fiberwise_of_maps_to'
        (s := S) (t := univ) (g := fun a => (a : ZMod (q + 1))) (fun _ _ => mem_univ _)
        (fun x => block S (z - x))
      simpa only [conv, block, sum_const, nsmul_eq_mul] using h
    _ = ∑ ab ∈ S ×ˢ S,
        if ((ab.1 + ab.2 : ℕ) : ZMod (q + 1)) = z then (1 : ℝ) else 0 := by
      rw [sum_product]
      refine sum_congr rfl fun a _ => ?_
      simp only [block, ← sum_boole, Nat.cast_add, eq_sub_iff_add_eq']
    _ = _ := by
      rw [← sum_fiberwise_of_maps_to' hmap
        (fun t : ℕ => if (t : ZMod (q + 1)) = z then (1 : ℝ) else 0), sum_filter]
      refine sum_congr rfl fun t _ => ?_
      by_cases ht : (t : ZMod (q + 1)) = z <;> simp [ht, countPairs]

private lemma lift_card (N q : ℕ) (z : ZMod (q + 1)) :
    ((range (2 * N - 1)).filter (fun t : ℕ => (t : ZMod (q + 1)) = z)).card ≤
      1 + (2 * N - 2) / (q + 1) := by
  rw [← card_range (1 + (2 * N - 2) / (q + 1))]
  refine card_le_card_of_injOn (fun t => t / (q + 1)) ?_ ?_
  · intro t ht
    have ht' := mem_range.mp (mem_filter.mp ht).1
    have h := Nat.div_le_div_right (c := q + 1) (show t ≤ 2 * N - 2 by omega)
    apply mem_range.mpr
    change t / (q + 1) < 1 + (2 * N - 2) / (q + 1)
    omega
  · intro s hs t ht he
    have hc : (s : ZMod (q + 1)) = t := (mem_filter.mp hs).2.trans (mem_filter.mp ht).2.symm
    have hm : s % (q + 1) = t % (q + 1) :=
      (ZMod.natCast_eq_natCast_iff s t (q + 1)).mp hc
    have h := Nat.mod_add_div s (q + 1)
    change s / (q + 1) = t / (q + 1) at he
    rw [hm, he, Nat.mod_add_div] at h
    exact h.symm

private lemma lift_block (N q : ℕ) (S : Finset ℕ) (hS : S ⊆ range N) :
    mixed (G := ZMod (q + 1)) (block S) (block S) ≤
      ((1 + (2 * N - 2) / (q + 1) : ℕ) : ℝ) * ordinary N S := by
  let D := ((1 + (2 * N - 2) / (q + 1) : ℕ) : ℝ)
  calc
    _ ≤ ∑ z : ZMod (q + 1), D *
        ∑ t ∈ range (2 * N - 1) with ((t : ℕ) : ZMod (q + 1)) = z, countPairs S t ^ 2 := by
      unfold mixed
      refine sum_le_sum fun z _ => ?_
      rw [block_conv S hS z]
      refine sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_right ?_ ?_)
      · exact Nat.cast_le.mpr (lift_card N q z)
      · exact sum_nonneg fun _ _ => sq_nonneg _
    _ = _ := by
      rw [← mul_sum, sum_fiberwise_of_maps_to
        (g := fun t : ℕ => (t : ZMod (q + 1))) (fun _ _ => mem_univ _)]
      rfl

-- This also covers the full multiplicity of each residue among the elements of U.
private lemma dominated (N m q : ℕ) (A : Fin m → Finset ℕ) (U : Finset ℕ)
    (g f : ZMod (q + 1) → ℝ) (hA : ∀ i, A i ⊆ range N) (hU : U ⊆ univ.biUnion A)
    (hf : ∀ z, 0 ≤ f z) (hdom : ∀ z, f z ≤ block U z) :
    mixed f g ^ 2 ≤ ((1 + (2 * N - 2) / (q + 1) : ℕ) : ℝ) *
      (∑ i, Real.sqrt (Real.sqrt (ordinary N (A i)))) ^ 4 * mixed g g := by
  have hle (z : ZMod (q + 1)) : f z ≤ ∑ i, block (A i) z := by
    refine (hdom z).trans ?_
    unfold block
    rw [← Nat.cast_sum]
    apply Nat.cast_le.mpr
    refine (card_le_card (filter_subset_filter _ hU)).trans ?_
    rw [filter_biUnion]
    exact card_biUnion_le
  exact combine (fun i => block (A i)) f g _ (fun i => ordinary N (A i))
    (fun _ _ => Nat.cast_nonneg _) hf hle (Nat.cast_nonneg _)
    (fun _ => sum_nonneg fun _ _ => sq_nonneg _) (fun i => lift_block N q (A i) (hA i))

end

end Fold5

theorem Conjectures.Erdos.E66FoldedOldBlockEnergy : (by
  classical
  exact ∀ (N m q : ℕ) (A : Fin m → Finset ℕ) (U : Finset ℕ)
    (g : ZMod (q + 1) → ℝ),
    let ordinaryEnergy := fun (S : Finset ℕ) =>
      ∑ t ∈ Finset.range (2 * N - 1),
        (((S.product S).filter (fun ab => ab.1 + ab.2 = t)).card : ℝ) ^ 2
    let f := fun (z : ZMod (q + 1)) =>
      ((U.filter (fun a => (a : ZMod (q + 1)) = z)).card : ℝ)
    let conv := fun (v w : ZMod (q + 1) → ℝ) (z : ZMod (q + 1)) =>
      ∑ x : ZMod (q + 1), v x * w (z - x)
    0 < N →
    (∀ i, A i ⊆ Finset.range N) →
    U ⊆ Finset.univ.biUnion A →
    (∑ z : ZMod (q + 1), (conv f g z) ^ 2) ^ 2 ≤
      ((1 + (2 * N - 2) / (q + 1) : ℕ) : ℝ) *
        (∑ i : Fin m, Real.sqrt (Real.sqrt (ordinaryEnergy (A i)))) ^ 4 *
        (∑ z : ZMod (q + 1), (conv g g z) ^ 2)) := by
  intro N m q A U g _E f _c _hN hA hU
  refine Fold5.dominated N m q A U g f hA hU (fun _ => Nat.cast_nonneg _) ?_
  intro z
  dsimp [f, Fold5.block]
  let : DecidableEq (ZMod (q + 1)) := fun a b => Classical.propDecidable (a = b)
  rw [Finset.sup_eq_biUnion, Finset.biUnion_singleton,
    @Finset.filter_image ℕ (ZMod (q + 1)) _ _ U (fun a => a = z)
      (fun a => ZMod.decidableEq (q + 1) a z)]
  exact Nat.cast_le.mpr Finset.card_image_le
