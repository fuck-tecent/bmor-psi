import Conjectures.Goldbach.Anon13Zeros.Search

noncomputable section

namespace Anon13Zeros

open NumberField Height
open OAI.NumberTheory.EffectiveVojta.Product (Context total atFinite unionCost covered_hit
  mean_unionCost unionCost_nonneg)
open OAI.NumberTheory.EffectiveVojta.Transfer.StandardArithmetic (hit mean)
open OAI.NumberTheory.Transcendence.Arith (height height_eq FinPlace)

variable {field : Type} [Field field] [NumberField field] {arity : ℕ}

theorem contact_support (values : Fin arity → field) (hnz : ∀ idx, values idx ≠ 0) :
    ∃ places : Finset (FinitePlace field), ∀ place, place ∈ places ↔
      ∃ left right, place (values left) ≠ place (values right) := by
  classical
  have hfin : {place : FinitePlace field |
      ∃ left right, place (values left) ≠ place (values right)}.Finite := by
    refine (Set.finite_iUnion (fun idx => show {place : FinitePlace field |
      place (values idx) ≠ 1}.Finite from FinitePlace.hasFiniteMulSupport (hnz idx))).subset ?_
    rintro place ⟨left,right,hne⟩
    apply Set.mem_iUnion.mpr
    by_cases he : place (values left) = 1
    · exact ⟨right,fun hr => hne (he.trans hr.symm)⟩
    exact ⟨left,he⟩
  exact ⟨hfin.toFinset,fun _ => hfin.mem_toFinset⟩

theorem tuple_bound (vec : Fin arity → field) : logHeight vec ≤ ∑ idx, logHeight₁ (vec idx) := by
  classical
  let pairs : Fin arity → Fin 2 → field := fun idx => ![vec idx,1]
  have hnz (idx) : pairs idx ≠ 0 := by simp [pairs]
  let prod : (Fin arity → Fin 2) → field := fun choice => ∏ idx, pairs idx (choice idx)
  let single := fun idx pos : Fin arity => if pos = idx then (0 : Fin 2) else 1
  have he : vec = prod ∘ single := by
    funext idx
    change vec idx = ∏ pos, pairs pos (single idx pos)
    rw [Finset.prod_eq_single idx]
    · simp [pairs,single]
    · intro pos _ hne
      simp [single,hne,pairs]
    · simp
  calc
    _ = logHeight (prod ∘ single) := congrArg logHeight he
    _ ≤ logHeight prod := logHeight_comp_le _ _
    _ = ∑ idx, logHeight (pairs idx) :=
      logHeight_fun_prod_eq (ι := fun _ : Fin arity => Fin 2) (x := pairs) hnz
    _ = _ := Finset.sum_congr rfl fun idx _ => (logHeight₁_eq_logHeight _).symm

theorem binary_test (vec : Fin arity → field) (first : Fin arity)
    (hsum : (∑ idx, vec idx) = 0)
    (hproper : ∀ part : Finset (Fin arity), part.Nonempty → part ≠ Finset.univ →
      (∑ idx ∈ part, vec idx) ≠ 0)
    (mask : Fin arity → field) (hm : ∀ idx, mask idx = 0 ∨ mask idx = 1) :
    (∑ idx, mask idx * vec idx) = 0 ↔ ∀ idx, mask idx = mask first := by
  classical
  constructor
  · intro hz
    let part := Finset.univ.filter fun idx => mask idx = 1
    have hzero : (∑ idx ∈ part, vec idx) = 0 := by
      unfold part
      rw [Finset.sum_filter]
      refine Eq.trans (Finset.sum_congr rfl ?_) hz
      intro idx _
      rcases hm idx with he | he <;> simp [he]
    by_cases hne : part.Nonempty
    · have hall : part = Finset.univ := Classical.byContradiction fun h => hproper part hne h hzero
      have hone (idx) : mask idx = 1 :=
        (Finset.mem_filter.mp (show idx ∈ part by rw [hall]; simp)).2
      exact fun idx => (hone idx).trans (hone first).symm
    · have hnull (idx) : mask idx = 0 := (hm idx).resolve_right fun he =>
        hne ⟨idx,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩
      exact fun idx => (hnull idx).trans (hnull first).symm
  · intro hall
    calc
      _ = ∑ idx, mask first * vec idx := Finset.sum_congr rfl fun idx _ => by rw [hall idx]
      _ = 0 := by rw [← Finset.mul_sum,hsum,mul_zero]

theorem covered_ratio (values : Fin arity → field) (hnz : ∀ idx, values idx ≠ 0)
    (places : Finset (FinitePlace field))
    (hplaces : ∀ place, place ∈ places ↔ ∃ left right, place (values left) ≠ place (values right))
    (first idx : Fin arity) : hit ((values first)⁻¹ * values idx) ≤ unionCost places := by
  apply covered_hit
  intro place hoff
  have hout : place.mathlib ∉ places := by
    intro hin
    apply hoff
    refine Finset.mem_map.mpr ⟨place.mathlib,hin,?_⟩
    change OAI.NumberTheory.Transcendence.Arith.Place.fin (FinitePlace.equivHeightOneSpectrum
      (FinitePlace.equivHeightOneSpectrum.symm place)) = _
    rw [Equiv.apply_symm_apply]
  have he : place.mathlib (values idx) = place.mathlib (values first) := by
    by_contra hne
    exact hout ((hplaces _).mpr ⟨idx,first,hne⟩)
  rw [← pow_eq_one_iff_of_nonneg (place.abv.nonneg _) place.deg_pos.ne', place.abv_pow_deg,
    map_mul, map_inv₀, he, inv_mul_cancel₀]
  exact (map_ne_zero _).mpr (hnz _)

set_option maxHeartbeats 1300000 in
theorem uniformRadical : UniformEstimate := by
  classical
  refine ⟨Search.cutoff,Search.computable_cutoff,?_⟩
  intro arity degree hm _ field _ _ hdegree values hnz hsum hproper rank
  obtain ⟨places,hplaces⟩ := contact_support values hnz
  refine ⟨places,hplaces,?_⟩
  let first : Fin arity := ⟨0,by omega⟩
  let scalar := (values first)⁻¹
  have hscalar : scalar ≠ 0 := inv_ne_zero (hnz _)
  let vec : Fin arity → field := scalar • values
  let data : ℕ → field := fun idx => if hi : idx < arity then vec ⟨idx,hi⟩ else 0
  let ctx : Context := ⟨field,data,unionCost places⟩
  have hdata (idx : ℕ) (hi : idx < arity) : ctx.x idx = vec ⟨idx,hi⟩ := dite_eq_left hi
  have hscaled (part : Finset (Fin arity)) :
      (∑ idx ∈ part, vec idx) = scalar * ∑ idx ∈ part, values idx := by
    rw [Finset.mul_sum]
    rfl
  have hsum' : (∑ idx,vec idx) = 0 := by rw [hscaled,hsum,mul_zero]
  have hproper' (part : Finset (Fin arity)) (hp : part.Nonempty) (hne : part ≠ Finset.univ) :
      (∑ idx ∈ part,vec idx) ≠ 0 := by rw [hscaled]; exact mul_ne_zero hscalar (hproper _ hp hne)
  have htotal : logHeight values / rank ≤ total ctx arity := by
    rw [← logHeight_smul_eq_logHeight values hscalar]
    exact (div_le_div_of_nonneg_right (tuple_bound vec) (Nat.cast_nonneg _)).trans_eq (by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun idx _ => ?_
      rw [hdata idx.val idx.isLt,height_eq])
  apply htotal.trans
  rw [← mean_unionCost]
  conv_rhs => rhs; rw [← mul_one (Search.cutoff (arity,degree) : ℝ)]
  rw [← mul_add]
  by_contra! hbad
  apply Search.sufficient arity degree hm ctx
  refine ⟨hdegree,unionCost_nonneg _,?_,?_,?_,hbad⟩
  · rw [hdata 0 (by omega)]
    exact inv_mul_cancel₀ (hnz first)
  · intro idx hi
    rw [hdata idx hi]
    exact ⟨mul_ne_zero hscalar (hnz _),covered_ratio values hnz places hplaces first _⟩
  · intro mask hmask
    have he : Search.weighted ctx mask arity = ∑ idx : Fin arity, mask idx.val * vec idx :=
      Finset.sum_congr rfl fun idx _ => congrArg (mask idx.val * ·) (hdata _ idx.isLt)
    rw [he, binary_test vec first hsum' hproper' (fun idx => mask idx.val)
      (fun idx => hmask _ idx.isLt)]
    exact ⟨fun hall idx hi => hall ⟨idx,hi⟩,fun hall idx => hall _ idx.isLt⟩

end Anon13Zeros
