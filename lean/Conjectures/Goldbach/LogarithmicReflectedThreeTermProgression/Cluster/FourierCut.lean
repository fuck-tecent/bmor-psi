import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.Cluster.FourierBilinear

/- Derived from FixedDiameterClusterPowerExceptions.FourierCut in the same project. -/

/-! Residue restrictions and interval estimates from a bilinear bound. -/

noncomputable section
open Finset
namespace FixedCluster
namespace FBound

variable {T : ℝ} {H : ℕ → ℝ}

theorem nonneg (h : FBound T H) : 0 ≤ T := by
  have h' := h {0} {0} id id (Set.injOn_id _) (Set.injOn_id _) (by simp) (fun _ => 1)
  have : |H 0| ≤ T := by simpa using h'
  exact (abs_nonneg _).trans this

theorem mono {U : ℝ} (h : FBound T H) (hU : T ≤ U) : FBound U H := by
  intro A B p r hp hr hpr g
  exact (h A B p r hp hr hpr g).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hU (by positivity)) (by positivity))

theorem add {U : ℝ} {G : ℕ → ℝ} (h : FBound T H) (h' : FBound U G) :
    FBound (T + U) (fun k => H k + G k) := by
  intro A B p r hp hr hpr g
  simp only [mul_add, sum_add_distrib, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h A B p r hp hr hpr g) (h' A B p r hp hr hpr g))

theorem scalar (h : FBound T H) (c : ℝ) :
    FBound (|c| * T) (fun k => c * H k) := by
  intro A B p r hp hr hpr g
  have hv := mul_le_mul_of_nonneg_left (h A B p r hp hr hpr g) (abs_nonneg c)
  rw [← abs_mul, mul_sum] at hv
  simpa only [mul_sum, mul_left_comm _ c, mul_assoc] using hv

theorem sum {ι : Type*} {s : Finset ι} {U : ι → ℝ} {G : ι → ℕ → ℝ}
    (h : ∀ i ∈ s, FBound (U i) (G i)) :
    FBound (∑ i ∈ s, U i) (fun k => ∑ i ∈ s, G i k) := by
  intro A B p r hp hr hpr g
  simp only [mul_sum, sum_mul]
  rw [show (∑ a ∈ A, ∑ b ∈ B, ∑ i ∈ s, g b * G i (p a - r b)) =
       ∑ i ∈ s, ∑ a ∈ A, ∑ b ∈ B, g b * G i (p a - r b) by
         rw [sum_comm (s := s) (t := A)]
         exact sum_congr rfl fun a _ => sum_comm]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => h i hi A B p r hp hr hpr g)

theorem shift (h : FBound T H) (t : ℕ) : FBound T (fun k => H (k + t)) := by
  intro A B p r hp hr hpr g
  have hp' : Set.InjOn (fun i => p i + t) (↑A) :=
    fun i hi j hj hij => hp hi hj (Nat.add_right_cancel hij)
  convert h A B _ r hp' hr (fun i hi j hj => (hpr i hi j hj).trans (Nat.le_add_right _ _)) g using 2
  exact sum_congr rfl fun i hi => sum_congr rfl fun j hj => by
    have := hpr i hi j hj
    simp only [show p i - r j + t = p i + t - r j by omega]

private theorem residue_iff {x y q b : ℕ} (hy : y ≤ x) (hb : b < q) :
    (x-y) % q = b ↔ (y+b) % q = x % q := by
  have h0 := Nat.mod_eq_of_lt hb
  constructor
  · intro he
    rw [← h0] at he
    have h' := Nat.ModEq.add_left y (show x-y ≡ b [MOD q] from he)
    rw [Nat.add_sub_of_le hy] at h'
    exact h'.symm
  · intro he
    rw [← h0]
    apply Nat.ModEq.add_left_cancel' y
    rw [Nat.add_sub_of_le hy]
    exact (show y+b ≡ x [MOD q] from he).symm

theorem residue {q : ℕ} (h : FBound T H) (hq : 0 < q) (b : ℕ) :
    FBound T (fun k => if k % q = b then H k else 0) := by
  have hT := h.nonneg
  intro A B p r hp hr hpr g
  by_cases hb : b < q
  · let L := fun z => A.filter (fun i => p i % q = z)
    let R := fun z => B.filter (fun j => (r j + b) % q = z)
    have hall : (∑ i ∈ A, ∑ j ∈ B, g j * (if (p i-r j) % q = b then H (p i-r j) else 0)) =
        ∑ z ∈ range q, ∑ i ∈ L z, ∑ j ∈ R z, g j * H (p i-r j) := by
      simp only [L, R, sum_filter]
      rw [sum_comm (s := range q) (t := A)]
      refine sum_congr rfl fun i hi => ?_
      rw [sum_eq_single_of_mem (p i % q) (mem_range.mpr (Nat.mod_lt _ hq))]
      · simp only [ite_true]
        refine sum_congr rfl fun j hj => ?_
        simp only [residue_iff (hpr i hi j hj) hb, mul_ite, mul_zero]
      · intro z _ hz
        rw [ite_eq_right (Ne.symm hz)]
    have hc : (∑ z ∈ range q, (↑(L z).card : ℝ)) = A.card := by
      simpa [L] using (sum_fiberwise_of_maps_to (s := A) (t := range q)
        (g := fun i => p i % q) (fun _ _ => mem_range.mpr (Nat.mod_lt _ hq)) (fun _ => (1:ℝ)))
    have hd : (∑ z ∈ range q, ∑ j ∈ R z, g j ^ 2) = ∑ j ∈ B, g j ^ 2 :=
      sum_fiberwise_of_maps_to (s := B) (t := range q) (g := fun j => (r j + b) % q)
        (fun _ _ => mem_range.mpr (Nat.mod_lt _ hq)) (fun j => g j ^ 2)
    rw [hall]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ T * ∑ z ∈ range q,
          Real.sqrt (L z).card * Real.sqrt (∑ j ∈ R z, g j ^ 2) := by
        rw [mul_sum]
        refine sum_le_sum fun z _ => ?_
        rw [← mul_assoc]
        exact h (L z) (R z) p r (hp.mono (filter_subset _ _)) (hr.mono (filter_subset _ _))
          (fun i hi j hj => hpr i (mem_filter.mp hi).1 j (mem_filter.mp hj).1) g
      _ ≤ T * (Real.sqrt (∑ z ∈ range q, (Real.sqrt (L z).card)^2) *
             Real.sqrt (∑ z ∈ range q, (Real.sqrt (∑ j ∈ R z, g j ^ 2))^2)) :=
        mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) hT
      _ = _ := by
        simp only [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (sum_nonneg
          (fun j (_ : j ∈ _) => sq_nonneg (g j))), hc, hd, mul_assoc]
  · have hd : ∀ x, x % q ≠ b := fun x => ne_of_lt ((Nat.mod_lt _ hq).trans_le (not_lt.mp hb))
    simp only [ite_eq_right (hd _), mul_zero, sum_const_zero, abs_zero]
    positivity

theorem periodic {q : ℕ} {M : ℝ} (h : FBound T H)
    (f : ℕ → ℝ) (hq : 0 < q) (hf : Function.Periodic f q) (hM : ∀ i, |f i| ≤ M) :
    FBound ((q : ℝ) * M * T) (fun k => f k * H k) := by
  have ha : (fun k => f k * H k) =
      fun k => ∑ b ∈ range q, f b * (if k % q=b then H k else 0) := by
    funext k
    rw [sum_eq_single_of_mem (k % q) (mem_range.mpr (Nat.mod_lt _ hq))]
    · simp only [ite_true, hf.map_mod_nat]
    · intro b _ hne
      rw [ite_eq_right (Ne.symm hne), mul_zero]
  rw [ha]
  have h' := FBound.sum (s := range q) (U := fun b => |f b| * T)
    (G := fun b k => f b * (if k % q=b then H k else 0))
    (fun b _ => (h.residue hq b).scalar (f b))
  refine h'.mono ?_
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ h.nonneg
  simpa using (sum_le_sum (s := range q) (fun i _ => hM i))

/- A one-dimensional interval can be bounded without any regularity of H.
Translate it by all shifts 0 ≤ i < r. Doubling r changes its average
by two boundary rectangles of shape r × r divided by 2r. -/

private def block (H : ℕ → ℝ) (L n i : ℕ) : ℝ :=
  ∑ j ∈ range n, H (L + i + j)

private theorem rectangle (h : FBound T H) (L r n : ℕ) :
    |∑ i ∈ range r, block H L n i| ≤ T * Real.sqrt r * Real.sqrt n := by
  let p := fun i => L + i + n
  let u := fun j => n - j
  have hp : Set.InjOn p ↑(range r) := by
    intro i hi j hj hij
    dsimp only [p] at hij
    omega
  have hu : Set.InjOn u ↑(range n) := by
    intro i hi j hj hij
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    dsimp only [u] at hij
    omega
  have hpu : ∀ i ∈ range r, ∀ j ∈ range n, u j ≤ p i := by
    intro i _ j _
    dsimp only [p, u]
    omega
  have he := h _ _ _ _ hp hu hpu (fun _ => 1)
  simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at he
  convert he using 2
  exact sum_congr rfl fun i _ => sum_congr rfl fun j hj => by
    have := mem_range.mp hj
    dsimp only [p, u]
    rw [show L + i + n - (n - j) = L + i + j by omega]

private theorem boundary (H : ℕ → ℝ) (L r n i : ℕ) :
    block H L n (r + i) - block H L n i =
      block H (L+n) r i - block H L r i := by
  let S : ℕ → ℝ := fun j => H (L + i + j)
  have he : ∑ j ∈ range (r+n), S j = ∑ j ∈ range (n+r), S j := by rw [Nat.add_comm r n]
  rw [sum_range_add, sum_range_add] at he
  simp only [block, S, add_left_comm, add_comm] at he ⊢
  linarith

private theorem rectangle_sq (h : FBound T H) (L r : ℕ) :
    |∑ i ∈ range r, block H L r i| ≤ T * r := by
  have he := h.rectangle L r r
  rwa [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)] at he

private theorem doubling (h : FBound T H) (L r n : ℕ) :
    |(∑ i ∈ range r, block H L n (r+i)) - ∑ i ∈ range r, block H L n i| ≤ 2 * T * r := by
  rw [← sum_sub_distrib]
  simp_rw [boundary]
  rw [sum_sub_distrib]
  refine (abs_sub _ _).trans ?_
  exact (add_le_add (h.rectangle_sq (L+n) r) (h.rectangle_sq L r)).trans_eq (by ring)

private theorem dyadic (h : FBound T H) (L n k : ℕ) :
    |((2^k : ℕ) : ℝ) * block H L n 0 - ∑ i ∈ range (2^k), block H L n i| ≤
      (2^k : ℕ) * (k : ℝ) * T := by
  induction k with
  | zero => simp
  | succ k ih =>
    let r : ℕ := 2^k
    let v := block H L n
    rw [pow_succ, Nat.mul_two, sum_range_add, Nat.cast_add, Nat.cast_succ]
    change |((r:ℝ) + r) * v 0 - ((∑ i ∈ range r, v i) + ∑ i ∈ range r, v (r+i))| ≤ _
    rw [show ((r:ℝ) + r) * v 0 - ((∑ i ∈ range r, v i) + ∑ i ∈ range r, v (r+i)) =
       2 * ((r:ℝ) * v 0 - ∑ i ∈ range r, v i) -
       ((∑ i ∈ range r, v (r+i)) - ∑ i ∈ range r, v i) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    refine (add_le_add (mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℝ) ≤ 2))
      (h.doubling L r n)).trans_eq ?_
    unfold r
    ring

theorem interval (h : FBound T H) {L U Z : ℕ} (hU : U ≤ Z) :
    |∑ j ∈ Ioc L U, H j| ≤ T * ((Nat.log 2 Z : ℝ) + 2) := by
  let k := Nat.log 2 Z + 1
  let r : ℕ := 2^k
  let n := U-L
  have hr : Z < r := Nat.lt_pow_succ_log_self (by decide) _
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hn : n ≤ r := by unfold n; omega
  have hT := h.nonneg
  have he : (∑ j ∈ Ioc L U, H j) = block H (L+1) n 0 := by
    rw [show Ioc L U = Ico (L+1) (U+1) by ext x; simp, sum_Ico_eq_sum_range]
    simp [block, n]
  have hlast : |∑ i ∈ range r, block H (L+1) n i| ≤ T * r := by
    refine (h.rectangle _ r n).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hT
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr hn))
      (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (Nat.cast_nonneg _))
  rw [he]
  apply (mul_le_mul_iff_of_pos_left hr0).mp
  rw [← abs_of_pos hr0, ← abs_mul]
  let a := (r : ℝ) * block H (L+1) n 0
  let b := ∑ i ∈ range r, block H (L+1) n i
  change |a| ≤ _
  rw [show a = a-b+b by ring]
  refine (abs_add_le _ _).trans ((add_le_add (h.dyadic (L+1) n k) hlast).trans_eq ?_)
  rw [abs_of_pos hr0]
  simp only [r, k, Nat.cast_add, Nat.cast_one]
  ring

end FBound
end FixedCluster
