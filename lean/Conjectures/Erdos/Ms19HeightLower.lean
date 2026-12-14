import Mathlib
open Height Matrix Finset
namespace CobaltHeight
noncomputable section
variable {K : Type} [Field K] [NumberField K]
lemma select {I J : Type} [Finite I] [Finite J] (x : I → K) (y : J → K)
    (h : ∀ j, y j = 0 ∨ ∃ i, y j = x i) : logHeight y ≤ logHeight x := by
  classical
  have aux (j : J) : ∃ t : I ⊕ Unit, y j = Sum.elim x (0 : Unit → K) t := by
    rcases h j with e | ⟨i,e⟩
    · exact ⟨.inr (),e⟩
    · exact ⟨.inl i,e⟩
  choose f hf using aux
  rw [show y = Sum.elim x (0 : Unit → K) ∘ f from funext hf]
  exact (logHeight_comp_le _ _).trans_eq (logHeight_sumElim_zero_eq _)

lemma prodBound {I J T : Type} [Finite I] [Finite J] (x : I → K)
    (s : Finset T) (a : T → J → K) (h : ∀ t ∈ s, ∀ j, a t j = 0 ∨ ∃ i, a t j = x i) :
    logHeight (fun j => ∏ t ∈ s, a t j) ≤ (s.card : ℝ) * logHeight x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert t s ht ih =>
    simp_rw [prod_insert ht, card_insert_of_notMem ht, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    rw [add_comm]
    exact (logHeight_mul_le (a t) (fun j => ∏ k ∈ s, a k j)).trans
      (add_le_add (select x _ (h t (by simp))) (ih fun k hk => h k (by simp [hk])))

set_option maxHeartbeats 1000000 in
lemma lower {I J : Type} [Finite I] [Fintype J] [DecidableEq J]
    (x : I → K) (M : Matrix J J K) (a : J → K)
    (hm : ∀ i j, M i j = 0 ∨ ∃ k, M i j = x k) (hd : M.det ≠ 0) :
    logHeight a ≤ (Module.finrank ℚ K : ℝ) * Real.log ((Fintype.card J).factorial : ℝ)
      + (↑(Fintype.card J - 1) : ℝ) * logHeight x + logHeight (M *ᵥ a) := by
  classical
  let b := M *ᵥ a
  let S (j : J) := univ.erase j
  let e (j : J) := (Fintype.equivFinOfCardEq
    (show Fintype.card ↥(S j) = Fintype.card J - 1 by simp [S])).symm
  let P (t : Fin (Fintype.card J - 1)) (z : J × Equiv.Perm J) :=
    M (z.2 (e z.1 t).val) (e z.1 t).val
  let B (z : J × Equiv.Perm J) := b (z.2 z.1)
  let A (z : J × Equiv.Perm J) := B z * ∏ t, P t z
  let u (σ : Equiv.Perm J) := (↑(Equiv.Perm.sign σ) : ℤ) |> fun n => (n : K)
  have hu : logHeight u = 0 := by
    have h2 : u ^ 2 = 1 := by
      funext σ
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [Pi.pow_apply,u,h]
    have h := logHeight_pow u 2
    rw [h2, logHeight_one] at h
    norm_num at h
    linarith
  have ha : logHeight A ≤ logHeight b + (↑(Fintype.card J - 1) : ℝ) * logHeight x := by
    refine (logHeight_mul_le B (fun z => ∏ t, P t z)).trans (add_le_add ?_ ?_)
    · exact logHeight_comp_le (fun z : J × Equiv.Perm J => z.2 z.1) b
    · simpa only [card_univ,Fintype.card_fin] using prodBound x univ P (fun _ _ _ => hm _ _)
  have he : (fun j => ∑ σ, A (j,σ) * u σ) = M.cramer b := by
    funext j
    rw [cramer_apply,det_apply']
    refine sum_congr rfl fun σ _ => ?_
    rw [mul_comm, ← mul_prod_erase univ _ (mem_univ j), updateCol_self]
    have eq : (∏ t, P t (j,σ)) = ∏ k ∈ S j, (M.updateCol j b) (σ k) k := by
      rw [prod_subtype (S j) (p := fun k => k ∈ S j) (fun _ => Iff.rfl),
        ← Equiv.prod_comp (e j)]
      apply prod_congr rfl
      intro t _
      rw [updateCol_ne (mem_erase.mp (e j t).property).1]
    unfold A
    rw [eq]
  have l := logHeight_linearMap_apply_le A u
  rw [he,cramer_eq_adjugate_mulVec,show b = M *ᵥ a from rfl,mulVec_mulVec,
    adjugate_mul,smul_mulVec,one_mulVec,logHeight_smul_eq_logHeight a hd,
    hu,add_zero,Nat.card_eq_fintype_card,Fintype.card_perm,NumberField.totalWeight_eq_finrank] at l
  exact l.trans (by rw [add_assoc,add_comm (_ * logHeight x)]; exact add_le_add le_rfl ha)
section
omit [NumberField K]
open Polynomial
variable {d : ℕ}
abbrev Co (K : Type) (d : ℕ) := Fin 2 × Fin (d+1) → K
def pol (F : Co K d) (i : Fin 2) : K[X] :=
  ∑ j : Fin (d+1), C (F (i,j)) * X ^ j.val
lemma coeffPol (F : Co K d) (i : Fin 2) (j : ℕ) (h : j ≤ d) :
    (pol F i).coeff j = F (i,⟨j, by omega⟩) := by
  rw [pol,finsetSum_coeff,sum_eq_single (⟨j, by omega⟩ : Fin (d+1))]
  · simp
  · intro k _ hk
    rw [coeff_C_mul_X_pow, ite_eq_right (fun e => hk (Fin.ext e.symm))]
  · simp
lemma degPol (F : Co K d) (i : Fin 2) : (pol F i).natDegree ≤ d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [pol,finsetSum_coeff]
  apply sum_eq_zero
  intro k _
  rw [coeff_C_mul_X_pow,ite_eq_right (by omega)]
def good (F : Co K d) : Prop := ∀ x y : AlgebraicClosure K, x ≠ 0 ∨ y ≠ 0 →
    ∃ i : Fin 2, (∑ j : Fin (d+1), algebraMap K (AlgebraicClosure K) (F (i,j)) *
      x ^ j.val * y ^ (d-j.val)) ≠ 0
lemma resLeft (f g : K[X]) (hc : IsCoprime f g) (hf : f.natDegree ≤ d)
    (hg : g.natDegree ≤ d) (h : f.coeff d ≠ 0) : resultant f g d d ≠ 0 := by
  have hfd : f.natDegree = d := le_antisymm hf (le_natDegree_of_ne_zero h)
  have e := resultant_add_right_deg f g d g.natDegree (d-g.natDegree) le_rfl
  rw [Nat.add_sub_of_le hg] at e
  rw [e]
  exact mul_ne_zero (pow_ne_zero _ h) (by rw [← hfd]; exact resultant_ne_zero _ _ hc)
def mat (F : Co K d) := (sylvester (pol F 0) (pol F 1) d d)ᵀ
lemma detGood (F : Co K d) (h : good F) : (mat F).det ≠ 0 := by
  have hc : IsCoprime (pol F 0) (pol F 1) := by
    apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed K (AlgebraicClosure K) _ _).mpr
    intro a
    obtain ⟨i,hi⟩ := h a 1 (.inr one_ne_zero)
    fin_cases i
    · left; simpa [pol] using hi
    · right; simpa [pol] using hi
  obtain ⟨i,hi⟩ := h 1 0 (.inl one_ne_zero)
  rw [sum_eq_single (Fin.last d)] at hi
  · have hi' : (pol F i).coeff d ≠ 0 := by
      rw [coeffPol _ _ _ le_rfl]
      simpa [Fin.last] using hi
    rw [mat,det_transpose]
    change resultant (pol F 0) (pol F 1) d d ≠ 0
    fin_cases i
    · exact resLeft _ _ hc (degPol ..) (degPol ..) hi'
    · rw [resultant_comm]
      exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
        (resLeft _ _ hc.symm (degPol ..) (degPol ..) hi')
  · intro j _ hj
    have hn : d - j.val ≠ 0 := by
      have : j.val ≠ d := fun he => hj (Fin.ext he)
      omega
    rw [zero_pow hn,mul_zero]
  · simp
def mon (v : Fin 2 → K) (n j : ℕ) := v 0 ^ j * v 1 ^ (n-j)
def out (F : Co K d) (v : Fin 2 → K) (i : Fin 2) :=
  ∑ j : Fin (d+1), F (i,j) * v 0 ^ j.val * v 1 ^ (d-j.val)
def vec (v : Fin 2 → K) (d : ℕ) (k : Fin (d+d)) := mon v (d+d-1) k.val
def row (F : Co K d) (i : Fin 2) (j : Fin d) (k : Fin (d+d)) :=
  if k.val ∈ Set.Icc j.val (j.val+d) then (pol F i).coeff (k.val-j.val) else 0
lemma rowval (F : Co K d) (i : Fin 2) (j : Fin d) (k : Fin (d+d)) :
    row F i j k = 0 ∨ ∃ t, row F i j k = F t := by
  unfold row
  split
  · rename_i h
    rw [Set.mem_Icc] at h
    right
    rw [coeffPol _ _ _ (by omega)]
    exact ⟨_,rfl⟩
  · exact .inl rfl
lemma matval (F : Co K d) (r k : Fin (d+d)) :
    mat F r k = 0 ∨ ∃ t, mat F r k = F t := by
  induction r using Fin.addCases with
  | left j => simpa only [mat,transpose_apply,sylvester,of_apply,Fin.addCases_left,row] using rowval F 1 j k
  | right j => simpa only [mat,transpose_apply,sylvester,of_apply,Fin.addCases_right,row] using rowval F 0 j k
lemma rowdot (F : Co K d) (v : Fin 2 → K) (i : Fin 2) (j : Fin d) :
    (row F i j) ⬝ᵥ (vec v d) = out F v i * mon v (d-1) j.val := by
  let e : Fin (d+1) → Fin (d+d) := fun l => ⟨j.val + l.val, by omega⟩
  have he : Function.Injective e := by
    intro a b h
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h : j.val + a.val = j.val + b.val))
  rw [dotProduct,out,sum_mul]
  symm
  refine Fintype.sum_of_injective e he _ _ ?_ ?_
  · intro k hk
    have hn : k.val ∉ Set.Icc j.val (j.val+d) := by
      rw [Set.mem_Icc]
      intro h
      exact hk ⟨⟨k.val-j.val, by omega⟩, Fin.ext (Nat.add_sub_of_le h.1)⟩
    rw [row,ite_eq_right hn,zero_mul]
  · intro l
    have h : (e l).val = j.val + l.val := rfl
    rw [row,ite_eq_left (by rw [Set.mem_Icc,h]; omega),h,Nat.add_sub_cancel_left,
      coeffPol F i _ (by omega),vec,mon,mon,h,
      show d+d-1-(j.val+l.val) = (d-l.val)+(d-1-j.val) by omega,pow_add,pow_add]
    ring
lemma imageval (F : Co K d) (v : Fin 2 → K) (r : Fin (d+d)) :
    ∃ p : Fin 2 × Fin d, (mat F *ᵥ vec v d) r = out F v p.1 * mon v (d-1) p.2.val := by
  induction r using Fin.addCases with
  | left j =>
    refine ⟨(1,j),?_⟩
    simpa only [mat,mulVec,dotProduct,transpose_apply,sylvester,of_apply,Fin.addCases_left,row] using rowdot F v 1 j
  | right j =>
    refine ⟨(0,j),?_⟩
    simpa only [mat,mulVec,dotProduct,transpose_apply,sylvester,of_apply,Fin.addCases_right,row] using rowdot F v 0 j
lemma monprod (v : Fin 2 → K) (n j : ℕ) (h : j ≤ n) :
    mon v n j = ∏ t ∈ range n, if t < j then v 0 else v 1 := by
  conv_rhs => rw [← Nat.add_sub_of_le h,prod_range_add]
  rw [prod_congr (s₂ := range j) rfl (g := fun _ => v 0)
    (fun t ht => ite_eq_left (mem_range.mp ht))]
  simp [mon]
end
variable {d : ℕ}
lemma imageBound (F : Co K d) (v : Fin 2 → K) :
    logHeight (mat F *ᵥ vec v d) ≤ logHeight (out F v) + ↑(d-1 : ℕ) * logHeight v := by
  choose p hp using imageval F v
  let B (r : Fin (d+d)) := out F v (p r).1
  let A (t : ℕ) (r : Fin (d+d)) := if t < (p r).2.val then v 0 else v 1
  have eq : mat F *ᵥ vec v d = B * (fun r => ∏ t ∈ range (d-1), A t r) := by
    funext r
    rw [hp,monprod _ _ _ (by omega)]
    rfl
  rw [eq]
  refine (logHeight_mul_le _ _).trans (add_le_add ?_ ?_)
  · exact logHeight_comp_le (fun r => (p r).1) (out F v)
  · conv_rhs => rw [← card_range (d-1)]
    apply prodBound
    intro t _ r
    unfold A
    split <;> exact .inr ⟨_,rfl⟩
lemma vecBound (v : Fin 2 → K) (hd : 2 ≤ d) :
    (↑(d+d-1 : ℕ) : ℝ) * logHeight v ≤ logHeight (vec v d) := by
  rw [← logHeight_pow]
  apply select
  intro i
  right
  fin_cases i
  · exact ⟨⟨d+d-1,by omega⟩, by simp [vec,mon,Pi.pow_apply]⟩
  · exact ⟨⟨0,by omega⟩, by simp [vec,mon,Pi.pow_apply]⟩
open scoped Classical in
lemma normalizeHeight (v : Fin 2 → K) :
    logHeight (Option.elim (if v 1 = 0 then (none : Option K) else some (v 0 / v 1))
      ![(1 : K),0] (fun z => ![z,1])) = logHeight v := by
  have e : ![v 0,v 1] = v := by funext i; fin_cases i <;> rfl
  split
  · rename_i h
    change logHeight ![(1 : K),0] = _
    conv_rhs => rw [← e,h]
    simp only [logHeight_cons_cons_zero,logHeight_eq_zero_of_subsingleton]
  · change logHeight ![v 0 / v 1,(1 : K)] = _
    rw [← logHeight₁_eq_logHeight,logHeight₁_div_eq_logHeight,e]
end
end CobaltHeight
open CobaltHeight Height

theorem Conjectures.Erdos.Ms19HeightLower : (by
  classical
  exact
  ∀ (d : ℕ), 2 ≤ d → ∀ (K : Type) [Field K] [NumberField K],
  let C := Fin 2 × Fin (d+1) → K
  let lift : Option K → Fin 2 → K := fun x => Option.elim x ![1,0] (fun z => ![z,1])
  let proj := fun v : Fin 2 → K => if v 1 = 0 then (none : Option K) else some (v 0 / v 1)
  let eval := fun (A : C) (v : Fin 2 → K) (i : Fin 2) =>
    ∑ j : Fin (d+1), A (i,j) * v 0 ^ j.val * v 1 ^ (d-j.val)
  let good := fun A : C => ∀ x y : AlgebraicClosure K, x ≠ 0 ∨ y ≠ 0 →
    ∃ i : Fin 2, (∑ j : Fin (d+1), algebraMap K (AlgebraicClosure K) (A (i,j)) *
      x ^ j.val * y ^ (d-j.val)) ≠ 0
  let act := fun (A : C) (x : Option K) => proj (eval A (lift x))
  let h := fun x : Option K => Height.logHeight (lift x) / (Module.finrank ℚ K : ℝ)
  let ht := fun A : C => Height.logHeight A / (Module.finrank ℚ K : ℝ)
  ∀ F : C, good F →
  let f := act F
  ∀ x : Option K, d * h x - h (f x) ≤
    (2*(d : ℝ)-1) * ht F + Real.log (Nat.factorial (2*d) : ℝ)) := by
  intro d hd K _ _ C lift proj eval good' act h ht F hF f x
  let v := lift x
  change d * (logHeight v / (Module.finrank ℚ K : ℝ)) - logHeight (lift (proj (out F v))) / (Module.finrank ℚ K : ℝ) ≤
    (2 * (d : ℝ) - 1) * (logHeight F / (Module.finrank ℚ K : ℝ)) + Real.log (Nat.factorial (2*d) : ℝ)
  have hn : logHeight (lift (proj (out F v))) = logHeight (out F v) := CobaltHeight.normalizeHeight (out F v)
  rw [hn]
  have hb := (vecBound v hd).trans (lower F (mat F) (vec v d) (matval F) (detGood F hF))
  have hi := imageBound F v
  have hh := hb.trans (add_le_add le_rfl hi)
  rw [Fintype.card_fin, ← two_mul d] at hh
  rw [Nat.cast_sub (by omega : 1 ≤ 2*d),Nat.cast_mul,Nat.cast_two,Nat.cast_one] at hh
  rw [Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one] at hh
  have hp : 0 < (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast Module.finrank_pos
  field_simp
  linarith only [hh]
