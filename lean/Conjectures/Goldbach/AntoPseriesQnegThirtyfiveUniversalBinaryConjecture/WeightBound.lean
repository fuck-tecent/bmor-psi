import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.ElementWeights

/-! Uniform control on the original and reflected annuli. The same constant
works for every shift. Only the starting scale depends on that shift. -/
open Finset Filter Topology Real
open scoped Classical
noncomputable section
namespace Disc35
open UniqueFactorizationMonoid

def annulus (X : ℕ) := disk X \ disk (X/2)

theorem mem_annulus {a : R} {X : ℕ} :
    a ∈ annulus X ↔ (X:ℝ)/2 < massN (prin a) ∧ massN (prin a) ≤ X := by
  rw [annulus,Finset.mem_sdiff,disk_norm,disk_norm,not_le,massN,div_lt_iff₀ (by norm_num : (0:ℝ) < 2)]
  norm_cast
  omega

theorem annulus_nz {a : R} {X : ℕ} (ha : a ∈ annulus X) : prin a ≠ 0 :=
  nonzero_of_norm (by
    have hh : 0 < massN (prin a) := lt_of_le_of_lt (by positivity) (mem_annulus.mp ha).1
    exact Nat.cast_pos.mp hh)

theorem massN_sub (a z : R) : massN (prin (z-a)) ≤ 2*(massN (prin z) + massN (prin a)) := by
  have h : 0 ≤ massN (prin (z+a)) := Nat.cast_nonneg _
  simp only [massN,norm_cast,QuadraticAlgebra.re_add,QuadraticAlgebra.re_sub,QuadraticAlgebra.im_add,
    QuadraticAlgebra.im_sub,Int.cast_add,Int.cast_sub] at h ⊢
  linarith

def Near (X : ℕ) (a : R) := 55 < coord X (prin a) ∧ coord X (prin a) ≤ 65

theorem near_of_bounds {X : ℕ} (hx : 1 < X) (hs : log 8 ≤ logScale X) {a : R}
    (hl : (X:ℝ)/8 < massN (prin a)) (hu : massN (prin a) ≤ 4*X) : Near X a := by
  have hx' : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hz : prin a ≠ 0 :=
    nonzero_of_norm (Nat.cast_pos.mp ((by positivity : (0:ℝ) < X/8).trans hl))
  have h := (exp_le_exp.mpr hs)
  rw [exp_log (by norm_num : (0:ℝ) < 8)] at h
  have he : exp (64*logScale X) = X := by
    rw [cutoff_eq X hx,div_self (by norm_num : (64:ℝ) ≠ 0),Real.rpow_one]
  rw [Near,coord_gt_iff hx hz,coord_le_iff hx hz]
  constructor
  · refine lt_of_le_of_lt ?_ hl
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 8)]
    apply (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans
    rw [← exp_add,← he,exp_le_exp]
    linarith [logScale_pos hx]
  apply hu.trans
  rw [show 65*logScale X = logScale X + 64*logScale X by ring,exp_add,he]
  exact mul_le_mul_of_nonneg_right (by linarith) hx'.le

theorem shifted_near (z : R) :
    ∀ᶠ X : ℕ in atTop, ∀ a ∈ annulus X, Near X a ∧ Near X (z-a) := by
  filter_upwards [eventually_gt_atTop 1,logScale_top.eventually (eventually_ge_atTop (log 8)),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop (8 * massN (prin z)))] with X hx hs hz
  intro a ha
  obtain ⟨hl,hu⟩ := mem_annulus.mp ha
  have h : (0:ℝ) ≤ X := Nat.cast_nonneg _
  have h' := massN_sub (z-a) z
  rw [sub_sub_cancel] at h'
  exact ⟨near_of_bounds hx hs (by linarith) (by linarith),
    near_of_bounds hx hs (by linarith) (by linarith [massN_sub a z])⟩

theorem coord_prod (X : ℕ) {l : List Idl} (h : ∀ p ∈ l, Prime p) :
    coord X l.prod = (l.map (coord X)).sum := by
  induction l with
  | nil => simp only [List.prod_nil,coord,ell,massN_one,log_one,zero_div,List.map_nil,List.sum_nil]
  | cons p l ih =>
    rw [List.forall_mem_cons] at h
    rw [List.prod_cons,coord_mul X h.1.ne_zero
      (List.prod_ne_zero (fun e => (h.2 0 e).ne_zero rfl)),ih h.2,List.map_cons,List.sum_cons]

theorem rough_card {I : Idl} {X : ℕ} (hr : Rough X I) (hb : coord X I ≤ 65) :
    (normalizedFactors I).card ≤ 21 := by
  let l := (normalizedFactors I).toList
  have hl : (l : Multiset Idl) = normalizedFactors I := Multiset.coe_toList _
  have hp (i : Idl) (hi : i ∈ l) := prime_of_normalized_factor i (Multiset.mem_toList.mp hi)
  have he : l.prod = I := by
    change (l : Multiset Idl).prod = _
    rw [hl]
    exact Ideal.prod_normalizedFactors_eq_self hr.1
  have h : (l.map fun _ => (3:ℝ)).sum ≤ (l.map (coord X)).sum :=
    List.sum_le_sum (fun i hi => (hr.2 i (hp i hi)
      (dvd_of_mem_normalizedFactors (Multiset.mem_toList.mp hi))).le)
  rw [← coord_prod X hp,he] at h
  have hc := h.trans hb
  simp only [l,List.map_const',List.sum_replicate,nsmul_eq_mul,Multiset.length_toList] at hc
  norm_cast at hc
  omega

def dataSize (d : Signed.Data) :=
  |d.F| + |d.P| + |d.N| + |d.V| + |d.J| + |d.W|

theorem dataSize_bounds {C : ℝ} {d : Signed.Data} (hd : dataSize d ≤ C) :
    |d.F| ≤ C ∧ |d.P| ≤ C ∧ |d.N| ≤ C ∧ |d.V| ≤ C ∧ |d.J| ≤ C ∧ |d.W| ≤ C := by
  unfold dataSize at hd
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
    linarith [abs_nonneg d.F,abs_nonneg d.P,abs_nonneg d.N,abs_nonneg d.V,
      abs_nonneg d.J,abs_nonneg d.W]

theorem bounded_vectors :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (g : Prop) (c : ℕ → ℕ), (∀ i, c i ≤ 21) →
      dataSize (Weights.vector g c) ≤ C := by
  let f (v : Bool × (Fin 23 → Fin 22)) :=
    dataSize (Weights.vector (v.1 = true) (fun j => (v.2 ⟨j % 23,by omega⟩).val))
  obtain ⟨C,hC⟩ := (Set.finite_range f).bddAbove
  refine ⟨max 1 C,le_max_left _ _,?_⟩
  intro g c hc
  let v : Bool × (Fin 23 → Fin 22) := (decide g, fun j => ⟨c j.val,Nat.lt_succ_of_le (hc _)⟩)
  have h : f v ≤ C := hC ⟨v,rfl⟩
  refine le_trans (le_of_eq ?_) (h.trans (le_max_right _ _))
  unfold f
  apply congrArg dataSize
  apply Weights.vector_congr (by simp [v])
  intro i _ hi
  exact congrArg c (Nat.mod_eq_of_lt (show i < 23 by omega)).symm

theorem bounded_near :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (X : ℕ) (a : R), coord X (prin a) ≤ 65 →
      dataSize (data_of_element X a) ≤ C := by
  obtain ⟨C,hc,h⟩ := bounded_vectors
  refine ⟨C,hc,fun X a ha => ?_⟩
  rw [data_of_element]
  split
  · rename_i hr
    apply h
    intro i
    exact (Multiset.count_le_card i _).trans (by rw [Multiset.card_map]; exact rough_card hr ha)
  simp only [dataSize,Weights.zero,Signed.Data.W,sub_zero,abs_zero,add_zero]
  exact zero_le_one.trans hc

theorem bounded_data :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z : R, ∀ᶠ X : ℕ in atTop, ∀ a ∈ annulus X,
      dataSize (data_of_element X a) ≤ C ∧ dataSize (data_of_element X (z-a)) ≤ C := by
  obtain ⟨C,hc,h⟩ := bounded_near
  refine ⟨C,hc,fun z => ?_⟩
  filter_upwards [shifted_near z] with X hx
  exact fun a ha => ⟨h _ _ (hx a ha).1.2,h _ _ (hx a ha).2.2⟩

end Disc35
end
