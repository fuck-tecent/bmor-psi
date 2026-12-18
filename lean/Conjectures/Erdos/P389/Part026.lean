import Conjectures.Erdos.P389.Part025


                
section
open Finset
noncomputable section

open E396Batch

variable {Ω I A V W : Type} [Fintype Ω] [Fintype I] [DecidableEq I] [Fintype A]
    [DecidableEq A] [Nonempty A] {B t : ℕ}

section

omit [Fintype A] [Nonempty A] in
                                                                   
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Batch.violations (O : Finset A) (s : I → A) : ℝ :=
  (∑ i, ∑ a ∈ O, if s i = a then 1 else 0) +
    ∑ i, ∑ j, if i = j then 0 else if s i = s j then 1 else 0

omit [Fintype A] [Nonempty A] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Batch.violations_nonneg (O : Finset A) (s : I → A) :
    0 ≤ violations O s := by
  apply add_nonneg
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num

omit [Fintype A] [Nonempty A] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Batch.of_violations_lt_one {O : Finset A} {s : I → A} (h : violations O s < 1) :
    Function.Injective s ∧ ∀ i, s i ∉ O := by
  let c (i : I) (a : A) := if s i = a then (1:ℝ) else 0
  let d (i j : I) := if i=j then (0:ℝ) else c i (s j)
  have hc : ∀ i a, 0 ≤ c i a := by intro i a; unfold c; split <;> norm_num
  have hd : ∀ i j, 0 ≤ d i j := by
    intro i j
    unfold d
    split
    · exact le_rfl
    · exact hc _ _
  have gc : ∀ i, 0 ≤ ∑ a ∈ O, c i a := fun i => sum_nonneg (fun a _ => hc i a)
  have gd : ∀ i, 0 ≤ ∑ j, d i j := fun i => sum_nonneg (fun j _ => hd i j)
  change (∑ i, ∑ a ∈ O, c i a) + (∑ i, ∑ j, d i j) < 1 at h
  constructor
  · intro i j he
    by_contra hn
    have hu := single_le_sum (f:=d i) (fun k _ => hd i k) (mem_univ j)
    have hv := single_le_sum (f:=fun i => ∑ j, d i j) (fun k _ => gd k) (mem_univ i)
    have hh := sum_nonneg (s:=univ) (fun i _ => gc i)
    rw [show d i j = 1 by simp [d,c,hn,he]] at hu
    exact h.not_ge ((hu.trans hv).trans (le_add_of_nonneg_left hh))
  · intro i hi
    have hu := single_le_sum (f:=c i) (fun a _ => hc i a) hi
    have hv := single_le_sum (f:=fun i => ∑ a ∈ O, c i a) (fun k _ => gc k) (mem_univ i)
    have hh := sum_nonneg (s:=univ) (fun i _ => gd i)
    rw [show c i (s i) = 1 by simp [c]] at hu
    exact h.not_ge ((hu.trans hv).trans (le_add_of_nonneg_right hh))

omit [Fintype A] [Nonempty A] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Batch.violations_mean (p : Ω → ℝ) (O : Finset A) (s : Ω → I → A)
    {r : ℝ} (hr : 0 ≤ r)
    (hs : ∀ i a, ∑ z, p z * (if s z i = a then 1 else 0) ≤ r)
    (hc : ∀ i j, i ≠ j → ∑ z, p z * (if s z i = s z j then 1 else 0) ≤ r) :
    ∑ z, p z * violations O (s z) ≤
      (Fintype.card I:ℝ) * (Fintype.card I + (O.card:ℝ)) * r := by
  unfold violations
  simp only [mul_add,mul_sum,sum_add_distrib]
  calc
    _ ≤ (∑ _ : I, ∑ _ ∈ O, r) + (∑ _ : I, ∑ _ : I, r) := by
      apply add_le_add
      · rw [sum_comm]
        apply sum_le_sum
        intro i _
        rw [sum_comm]
        exact sum_le_sum (fun a _ => hs i a)
      · rw [sum_comm]
        apply sum_le_sum
        intro i _
        rw [sum_comm]
        apply sum_le_sum
        intro j _
        by_cases he : i = j
        · simpa only [he,ite_true,mul_zero,sum_const_zero] using hr
        · simpa only [ite_eq_right he] using hc i j he
    _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul]; ring

end

section

variable [Fintype V] [DecidableEq V] [Fintype W]

omit [DecidableEq A] [Nonempty A] in
                                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Batch.list_marginal {f : V → (Fin t → A) → W → ℝ}
    (hf1 : ∀ x l, ∑ w, f x l w = 1) (C : (Fin t → A) → ℝ) :
    ∑ z, weight f z * C z.1 =
      ∑ l : Fin t → A, mass (fun _ _ => (Fintype.card A:ℝ)⁻¹) l * C l := by
  rw [weighted_sum f (fun l _ _ => C l),batchMean_list f hf1 C]
  simp only [mass,prod_const,card_univ,Fintype.card_fin,Fintype.card_fun,
    Nat.cast_pow,inv_pow,mul_sum]

omit [DecidableEq A] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Batch.uniform_sum : (∑ _ : A, (Fintype.card A:ℝ)⁻¹) = 1 := by
  rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Batch.slot_marginal {f : V → (Fin t → A) → W → ℝ}
    (hf1 : ∀ x l, ∑ w, f x l w = 1) (i : Fin t) (a : A) :
    ∑ z, weight f z * (if z.1 i = a then 1 else 0) = (Fintype.card A:ℝ)⁻¹ := by
  rw [list_marginal hf1 (fun l => if l i = a then 1 else 0)]
  rw [mass_slot (f:=fun _ : Fin t => fun _ : A => (Fintype.card A:ℝ)⁻¹)
    (fun _ => uniform_sum) i (fun x => if x = a then 1 else 0)]
  simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Batch.slot_collision {f : V → (Fin t → A) → W → ℝ}
    (hf1 : ∀ x l, ∑ w, f x l w = 1) {i j : Fin t} (hij : i ≠ j) :
    ∑ z, weight f z * (if z.1 i = z.1 j then 1 else 0) = (Fintype.card A:ℝ)⁻¹ := by
  rw [list_marginal hf1 (fun l => if l i = l j then 1 else 0)]
  rw [mass_pair (f:=fun _ : Fin t => fun _ : A => (Fintype.card A:ℝ)⁻¹)
    (fun _ => uniform_sum) hij (fun x y => if x = y then 1 else 0)]
  simp only [mul_assoc,← mul_sum]
  simp only [sum_ite_eq,mem_univ,ite_true]
  rw [sum_const,card_univ,nsmul_eq_mul,mul_one,inv_mul_cancel₀ (by positivity),mul_one]

end




variable {A V W : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype V] [DecidableEq V] [Fintype W] {B t : ℕ}

                                                                  
                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Batch.iid_slot_collision {f : V → (Fin t → A) → W → ℝ}
    (hf1 : ∀ x l, ∑ w, f x l w = 1) (i j : Fin B × Fin t) (hij : i ≠ j) :
    ∑ u : Fin B → Trial V W (Fin t → A), mass (fun _ => weight f) u *
      (if (u i.1).1 i.2 = (u j.1).1 j.2 then 1 else 0) = (Fintype.card A:ℝ)⁻¹ := by
  classical
  have hn := fun _ : Fin B => weight_sum hf1
  by_cases he : i.1 = j.1
  · have hne : i.2 ≠ j.2 := fun h => hij (Prod.ext he h)
    rw [he,mass_slot (f:=fun _ => weight f) hn j.1
      (fun z => if z.1 i.2 = z.1 j.2 then 1 else 0),slot_collision hf1 hne]
  rw [mass_pair (f:=fun _ => weight f) hn he
    (fun z w => if z.1 i.2 = w.1 j.2 then 1 else 0)]
  simp only [mul_assoc,← mul_sum]
  have hs (z : Trial V W (Fin t → A)) :
      ∑ w, weight f w * (if z.1 i.2 = w.1 j.2 then 1 else 0) = (Fintype.card A:ℝ)⁻¹ := by
    simpa only [eq_comm] using slot_marginal hf1 j.2 (z.1 i.2)
  simp only [hs,← sum_mul,weight_sum hf1,one_mul]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Batch.iid_violations (B : ℕ) (O : Finset A)
    (hsize : 8*B*t*(B*t + O.card) < Fintype.card A)
    {f : V → (Fin t → A) → W → ℝ} (hf1 : ∀ x l, ∑ w, f x l w = 1) :
    ∑ u : Fin B → Trial V W (Fin t → A), mass (fun _ => weight f) u *
      violations O (fun i : Fin B × Fin t => (u i.1).1 i.2) ≤ 1/8 := by
  refine le_trans (violations_mean _ _ _ (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card A)))
    ?_ (fun i j h => (iid_slot_collision hf1 i j h).le)) ?_
  · intro i a
    rw [mass_slot (f:=fun _ : Fin B => weight f) (fun _ => weight_sum hf1) i.1
      (fun z => if z.1 i.2 = a then 1 else 0)]
    exact (slot_marginal hf1 _ _).le
  · simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num)]
    have hh : (8:ℝ) * B * t * (B*t + (O.card:ℝ)) < Fintype.card A := by exact_mod_cast hsize
    linarith


end
end

                 
section
open Finset
noncomputable section

open E396Batch

section
variable {Ω : Type} [Fintype Ω] {p : Ω → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Batch.four_tail (hp0 : ∀ z, 0 ≤ p z) (C : Ω → ℝ)
    (hC : ∀ z, 0 ≤ C z) {c : ℝ} (hc : ∑ z, p z * C z ≤ c) :
    ∑ z, p z * (if 4*c < C z then 1 else 0) ≤ 1/4 := by
  have hn := fun z (_ : z ∈ univ) => mul_nonneg (hp0 z) (hC z)
  rcases ((sum_nonneg hn).trans hc).eq_or_lt with he|he
  · subst c
    have hu := (sum_eq_zero_iff_of_nonneg hn).mp (hc.antisymm (sum_nonneg hn))
    refine le_trans (sum_nonpos ?_) (by norm_num)
    intro z _
    split
    · rename_i h
      rw [(mul_eq_zero.mp (hu z (mem_univ _))).resolve_right (by linarith),zero_mul]
    · rw [mul_zero]
  · apply le_of_mul_le_mul_right _ (show 0 < 4*c by positivity)
    rw [sum_mul]
    refine le_trans (sum_le_sum (g:=fun z => p z * C z) ?_) ?_
    · intro z _
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (hp0 z)
      split
      · rw [one_mul]; exact le_of_lt (by assumption)
      · rw [zero_mul]; exact hC z
    · linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Batch.weighted_pick (hp0 : ∀ z, 0 ≤ p z) (hp1 : ∑ z, p z = 1)
    (U R S : Ω → ℝ) (hu : ∀ z, 0 ≤ U z) (hr : ∀ z, 0 ≤ R z) (hs : ∀ z, 0 ≤ S z)
    {r s : ℝ} (hU : ∑ z, p z * U z ≤ 1/8)
    (hR : ∑ z, p z * R z ≤ r) (hS : ∑ z, p z * S z ≤ s) :
    ∃ z, 0 < p z ∧ U z < 1 ∧ R z ≤ 4*r ∧ S z ≤ 4*s := by
  by_contra h
  have hx (z : Ω) : p z ≤ p z * U z + p z * (if 4*r < R z then 1 else 0) +
      p z * (if 4*s < S z then 1 else 0) := by
    rcases (hp0 z).eq_or_lt with he|he
    · rw [← he]; simp
    have hne : ¬ (U z < 1 ∧ R z ≤ 4*r ∧ S z ≤ 4*s) := fun h' => h ⟨z,he,h'⟩
    rw [← mul_add,← mul_add]
    refine le_mul_of_one_le_right he.le ?_
    split_ifs
    · linarith [hu z]
    · linarith [hu z]
    · linarith [hu z]
    · rw [add_zero,add_zero]
      exact le_of_not_gt fun h' => hne ⟨h',le_of_not_gt (by assumption),le_of_not_gt (by assumption)⟩
  have hall := sum_le_sum (s:=univ) (fun z _ => hx z)
  rw [hp1,sum_add_distrib,sum_add_distrib] at hall
  linarith [four_tail hp0 R hr hR, four_tail hp0 S hs hS]

end

variable {A V W : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype V] [DecidableEq V] [Fintype W] {t : ℕ}

                                                                    
                                                                     
                                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Batch.batch_select (B : ℕ) (hB : 0 < B) (O : Finset A)
    (hsize : 8*B*t*(B*t + O.card) < Fintype.card A)
    (f : V → (Fin t → A) → W → ℝ) (hf0 : ∀ x l w, 0 ≤ f x l w)
    (hf1 : ∀ x l, ∑ w, f x l w = 1) (α : ℝ) (hα : 0 < α)
    (D : V → (Fin t → A) → W → W → ℝ)
    (hD : ∀ x l a b, 0 ≤ D x l a b ∧ D x l a b ≤ 2*t)
    (hd : ∀ x, batchMean f (fun l u v => D x l (u x) (v x)) ≤ α*t/2)
    (C : (Fin t → A) → (V → W) → (V → W) → ℝ)
    (hC : ∀ l u v, 0 ≤ C l u v) :
    ∃ (l : Fin B → Fin t → A) (u v : Fin B → V → W),
      (∀ i x, 0 < f x (l i) (u i x) ∧ 0 < f x (l i) (v i x)) ∧
      Function.Injective (fun ij : Fin B × Fin t => l ij.1 ij.2) ∧
      (∀ i j, l i j ∉ O) ∧
      (∑ i, C (l i) (u i) (v i)) ≤ 4*B*batchMean f C ∧
      ((univ.filter (fun x : V => α*B*t < ∑ i, D x (l i) (u i x) (v i x))).card:ℝ) ≤
        64 * Fintype.card V / (α^2 * B) := by
  let Z := Trial V W (Fin t → A)
  let c (z : Z) := C z.1 z.2.1 z.2.2
  let d (x : V) (z : Z) := D x z.1 (z.2.1 x) (z.2.2 x)
  let S (u : Fin B → Z) := ((univ.filter (fun x => α*B*t < ∑ i, d x (u i))).card:ℝ)
  let R (u : Fin B → Z) := ∑ i, c (u i)
  let U (u : Fin B → Z) := violations O (fun i : Fin B × Fin t => (u i.1).1 i.2)
  let p := mass (fun _ : Fin B => weight f)
  have hp0 (u : Fin B → Z) : 0 ≤ p u := mass_nonneg (fun _ => weight_nonneg hf0) u
  have hp1 : ∑ u, p u = 1 := mass_sum (fun _ => weight_sum hf1)
  have hr (u : Fin B → Z) : 0 ≤ R u := sum_nonneg fun _ _ => hC _ _ _
  have hs (u : Fin B → Z) : 0 ≤ S u := Nat.cast_nonneg _
  have hR : ∑ u, p u * R u ≤ (B:ℝ)*batchMean f C := by
    rw [← weighted_sum]
    exact (iid_first (weight_sum hf1) c).le
  have hd' (x : V) : ∑ z, weight f z * d x z ≤ α*t/2 := by
    have hu := hd x
    rw [← weighted_sum f (fun l u v => D x l (u x) (v x))] at hu
    exact hu
  have hS : ∑ u, p u * S u ≤ 16 * Fintype.card V / (α^2 * B) :=
    iid_bad_vertices (weight_nonneg hf0) (weight_sum hf1) hB hα (Nat.cast_nonneg t)
      d (fun _ _ => hD _ _ _ _) hd'
  obtain ⟨z,hz,hzU,hzR,hzS⟩ :=
    weighted_pick hp0 hp1 U R S (fun _ => violations_nonneg _ _) hr hs
      (iid_violations B O hsize hf1) hR hS
  have hu := of_violations_lt_one hzU
  refine ⟨fun i => (z i).1,fun i => (z i).2.1,fun i => (z i).2.2,?_,hu.1,
    fun i j => hu.2 (i,j),?_,?_⟩
  · intro i
    exact weight_pos hf0 (mass_pos (fun _ => weight_nonneg hf0) hz i)
  · rw [mul_assoc]
    exact hzR
  · refine hzS.trans ?_
    apply le_of_eq
    ring


end
end

                
section
open Finset

                                                                           
                                                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_kernel {W A : Type} [Fintype W] [Fintype A] [DecidableEq A]
    (ρ : W → A) (δ C : ℝ)
    (hstep : ∀ (m : W → ℝ), (∀ a, 0 ≤ m a) →
      ∃ J : W → A → ℝ, (∀ a b, 0 ≤ J a b) ∧ (∀ a, ∑ b, J a b = 1) ∧
        (∀ b, ∑ a, m a * J a b = (∑ a, m a) / (Fintype.card A : ℝ)) ∧
        δ * (∑ a, ∑ b, (m a * J a b) * (if ρ a ≠ b then 1 else 0)) ≤
          (∑ a, m a * Real.log (m a)) - (∑ a, m a) * Real.log (∑ a, m a) +
            (∑ a, m a) * C)
    (t : ℕ) (p : (Fin t → W) → ℝ) (hp : ∀ w, 0 ≤ p w) :
    ∃ K : (Fin t → W) → (Fin t → A) → ℝ, (∀ w l, 0 ≤ K w l) ∧
      (∀ w, ∑ l, K w l = 1) ∧
      (∀ l, ∑ w, p w * K w l = (∑ w, p w) / (Fintype.card A : ℝ)^t) ∧
      δ * (∑ w, ∑ l, (p w * K w l) * e396_lift_cost ρ w l) ≤
          (∑ w, p w * Real.log (p w)) - (∑ w, p w) * Real.log (∑ w, p w) +
            (∑ w, p w) * (t * C) := by
  induction t with
  | zero =>
    refine ⟨fun _ _ => 1, ?_⟩
    simp [e396_lift_cost]
  | succ t ih =>
    let m (a : W) := ∑ u : Fin t → W, p (Fin.cons a u)
    have hm (a : W) : 0 ≤ m a := sum_nonneg fun _ _ => hp _
    obtain ⟨J,hJ0,hJ1,hJc,hJδ⟩ := hstep m hm
    choose K hK0 hK1 hKc hKδ using fun a : W =>
      ih (fun u => p (Fin.cons a u)) (fun _ => hp _)
    refine ⟨e396_lift_prepend J K, fun _ _ => mul_nonneg (hJ0 _ _) (hK0 _ _ _),
      e396_lift_prepend_row J K hJ1 hK1,
      e396_lift_prepend_col J K p m (fun _ => rfl) hJc hKc, ?_⟩
    rw [e396_lift_prepend_cost ρ J K p m (fun _ => rfl) hJ1 hK1,mul_add]
    have htails := sum_le_sum (s := univ) (fun a _ => hKδ a)
    rw [← mul_sum] at htails
    refine (add_le_add hJδ htails).trans_eq ?_
    have hpm : ∑ w, p w = ∑ a, m a := e396_lift_cons_sum p
    have hpf : (∑ w, p w * Real.log (p w)) =
        ∑ a, ∑ u : Fin t → W, p (Fin.cons a u) * Real.log (p (Fin.cons a u)) :=
      e396_lift_cons_sum _
    rw [sum_add_distrib,sum_sub_distrib,← sum_mul,hpm,hpf]
    push_cast
    unfold m
    ring
end

                
section
open Finset

                                                                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_normalize_marginal {A : Type} [Fintype A] [Nonempty A] (d : A → ℝ)
    (hd : ∀ a, 0 ≤ d a) : ∃ q : A → ℝ, (∀ a, 0 ≤ q a) ∧ (∑ a, q a) = 1 ∧
      ∀ a, (∑ b, d b) * q a = d a := by
  by_cases h : ∑ b, d b = 0
  · have hzero := (sum_eq_zero_iff_of_nonneg (fun a _ => hd a)).mp h
    refine ⟨fun _ => (Fintype.card A : ℝ)⁻¹, fun _ => by positivity, ?_, ?_⟩
    · rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]
    · intro a
      rw [h,zero_mul,hzero a (mem_univ _)]
  · have hpos : 0 < ∑ b, d b := lt_of_le_of_ne (sum_nonneg fun a _ => hd a) (Ne.symm h)
    refine ⟨fun a => d a / (∑ b, d b), fun a => div_nonneg (hd a) hpos.le, ?_, ?_⟩
    · rw [← sum_div,div_self h]
    · exact fun a => mul_div_cancel₀ _ h

                                                                             
                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_complete_letter {Ω A : Type} [Fintype Ω] [Fintype A] [Nonempty A] [DecidableEq A]
    (p r : Ω → ℝ) (u : Ω → A) (hr : ∀ a, 0 ≤ r a ∧ r a ≤ p a)
    (hroom : ∀ b, (∑ a, r a * (if u a = b then 1 else 0)) ≤ (∑ a, p a) / Fintype.card A) :
    ∃ K : Ω → A → ℝ, (∀ a b, 0 ≤ K a b) ∧ (∀ a, ∑ b, K a b = 1) ∧
      (∀ b, ∑ a, p a * K a b = (∑ a, p a) / Fintype.card A) ∧
      (∑ a, ∑ b, (p a * K a b) * (if u a ≠ b then 1 else 0)) ≤ ∑ a, (p a - r a) := by
  let I := fun a b => if u a = b then (1:ℝ) else 0
  have hi (a : Ω) : ∑ b, I a b = 1 := by simp [I]
  have hi0 (a : Ω) (b : A) : 0 ≤ I a b := by unfold I; split <;> norm_num
  let d := fun b => (∑ a, p a) / Fintype.card A - ∑ a, r a * I a b
  have hd (b : A) : 0 ≤ d b := sub_nonneg.mpr (hroom b)
  have he : ∑ b, d b = ∑ a, (p a - r a) := by
    unfold d
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity),
      sum_comm (f := fun b a => r a * I a b)]
    simp only [← mul_sum,hi,mul_one,sum_sub_distrib]
  obtain ⟨q,hq,hq1,hq2⟩ := e396_normalize_marginal d hd
  let W := fun a b => r a * I a b + (p a - r a) * q b
  have hw (a : Ω) (b : A) : 0 ≤ W a b :=
    (add_nonneg) (mul_nonneg (hr a).1 (hi0 a b)) (mul_nonneg (sub_nonneg.mpr (hr a).2) (hq b))
  have hw1 (a : Ω) : ∑ b, W a b = p a := by
    simp only [W,sum_add_distrib,←mul_sum,hi,hq1,mul_one,add_sub_cancel]
  have hw2 (b : A) : ∑ a, W a b = (∑ a, p a) / Fintype.card A := by
    unfold W
    rw [sum_add_distrib,←sum_mul,←he,hq2]
    exact add_sub_cancel _ _
  let K := fun a b => if p a = 0 then I a b else W a b / p a
  have hk (a : Ω) (b : A) : p a * K a b = W a b := by
    unfold K
    split
    · rename_i h
      rw [h,zero_mul]
      exact ((sum_eq_zero_iff_of_nonneg (fun j _ => hw a j)).mp ((hw1 a).trans h) b (mem_univ _)).symm
    · exact mul_div_cancel₀ _ ‹p a ≠ 0›
  refine ⟨K,?_,?_,?_,?_⟩
  · intro a b
    unfold K
    split
    · exact hi0 _ _
    · exact div_nonneg (hw a b) ((hr a).1.trans (hr a).2)
  · intro a
    by_cases h : p a = 0
    · simp only [K,h,ite_true,hi]
    · simp only [K,ite_eq_right h,←sum_div,hw1,div_self h]
  · intro b
    simp only [hk,hw2]
  · apply sum_le_sum
    intro a _
    calc
      _ ≤ ∑ b, (p a - r a) * q b := by
        apply sum_le_sum
        intro b _
        rw [hk]
        by_cases h : u a = b
        · rw [ite_eq_right (not_not.mpr h),mul_zero]
          exact mul_nonneg (sub_nonneg.mpr (hr a).2) (hq b)
        · simp only [W,I,ite_eq_right h,ite_eq_left h,mul_zero,zero_add,mul_one, le_refl]
      _ = p a - r a := by rw [←mul_sum,hq1,mul_one]

                                                                        
                                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_letter {A J : Type} [Fintype A] [Fintype J] [Nonempty A] [Nonempty J]
    [DecidableEq A] (p : A × A × J → ℝ) (hp : ∀ a, 0 ≤ p a) :
    ∃ K : (A × A × J) → A → ℝ, (∀ a b, 0 ≤ K a b) ∧
      (∀ a, ∑ b, K a b = 1) ∧
      (∀ b, ∑ a, p a * K a b = (∑ a, p a) / Fintype.card A) ∧
      (∑ a, ∑ b, (p a * K a b) * (if a.2.1 ≠ b then 1 else 0)) ≤
        (∑ a, (p a - min (p a) ((∑ c, p c) / Fintype.card (A × A × J)))) := by
  let q := (∑ c, p c) / Fintype.card (A × A × J)
  have hq : 0 ≤ q := div_nonneg (sum_nonneg fun c _ => hp c) (by positivity)
  refine e396_complete_letter p (fun a => min (p a) q) (fun a => a.2.1)
    (fun a => ⟨le_min (hp a) hq,min_le_left _ _⟩) ?_
  intro b
  calc
    _ ≤ ∑ a : A × A × J, q * (if a.2.1 = b then 1 else 0) := by
      exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (min_le_right _ _) (by split <;> norm_num)
    _ = (∑ a, p a) / Fintype.card A := by
      have hcnt : (∑ y : A × J, if y.1 = b then (1:ℝ) else 0) = Fintype.card J := by
        rw [Fintype.sum_prod_type,sum_comm]
        simp
      conv_lhs => rw [← mul_sum, Fintype.sum_prod_type]
      change q * (∑ _ : A, ∑ y : A × J, if y.1 = b then (1:ℝ) else 0) = _
      rw [sum_const,card_univ,nsmul_eq_mul,hcnt]
      unfold q
      rw [Fintype.card_prod,Fintype.card_prod]
      push_cast
      field_simp
end

                 
section
open Finset

                                                              
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_hellinger {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    (Real.sqrt p - Real.sqrt q)^2 ≤ p * Real.log p - p * Real.log q - (p-q) := by
  rcases hp.eq_or_lt with he | hp'
  · subst p
    simp [Real.sq_sqrt hq.le]
  have hs : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp'
  have hu : p * (Real.sqrt q / Real.sqrt p) = Real.sqrt q * Real.sqrt p := by
    rw [← mul_div_assoc,div_eq_iff hs.ne']
    rw [mul_assoc,Real.mul_self_sqrt hp,mul_comm]
  have hh := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
    (div_pos (Real.sqrt_pos.mpr hq) hs)) hp
  rw [Real.log_div (Real.sqrt_pos.mpr hq).ne' hs.ne',Real.log_sqrt hq.le,
    Real.log_sqrt hp,mul_sub p _ 1,hu] at hh
  linarith only [hh, Real.sq_sqrt hp,Real.sq_sqrt hq.le]

                                                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_pinsker_point {p q δ : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (hδ : 0 < δ) :
    δ * (p - min p q) ≤
      p * Real.log p - p * Real.log q + (δ/2-1) * (p-q) + δ^2/4 * (p+q) := by
  have ha : |p-q| = |Real.sqrt p - Real.sqrt q| * (Real.sqrt p + Real.sqrt q) := by
    rw [← abs_of_nonneg (by positivity : 0 ≤ Real.sqrt p + Real.sqrt q), ← abs_mul,
      mul_comm, ← sq_sub_sq,Real.sq_sqrt hp,Real.sq_sqrt hq.le]
  have hb : (Real.sqrt p + Real.sqrt q)^2 ≤ 2*(p+q) := by
    linarith only [sq_nonneg (Real.sqrt p - Real.sqrt q),Real.sq_sqrt hp,Real.sq_sqrt hq.le]
  have hu : δ * |p-q| / 2 ≤ (Real.sqrt p - Real.sqrt q)^2 + δ^2/4 * (p+q) := by
    rw [ha]
    have hv := sq_nonneg (2 * |Real.sqrt p - Real.sqrt q| - δ * (Real.sqrt p + Real.sqrt q))
    rw [sub_sq,mul_pow,sq_abs] at hv
    linarith only [hv,mul_le_mul_of_nonneg_left hb (sq_nonneg δ),sq_nonneg (Real.sqrt p - Real.sqrt q)]
  have he : p - min p q ≤ (p-q)/2 + |p-q|/2 := by
    rcases le_total p q with h|h
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
      linarith
    · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
      linarith
  linarith only [mul_le_mul_of_nonneg_left he hδ.le,hu,e396_lift_hellinger hp hq]

                                                                               
                                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_pinsker {W : Type} [Fintype W] [Nonempty W] (p : W → ℝ)
    (hp : ∀ a, 0 ≤ p a) (δ : ℝ) (hδ : 0 < δ) :
    δ * (∑ a, (p a - min (p a) ((∑ b, p b) / Fintype.card W))) ≤
      (∑ a, p a * Real.log (p a)) - (∑ a, p a) * Real.log (∑ a, p a) +
        (∑ a, p a) * (Real.log (Fintype.card W) + δ^2/2) := by
  have hm : 0 ≤ ∑ a, p a := sum_nonneg fun a _ => hp a
  rcases hm.eq_or_lt with he|hm'
  · have hz : ∀ a, p a = 0 := fun a => le_antisymm
      ((single_le_sum (f := p) (fun b _ => hp b) (mem_univ a)).trans he.ge) (hp a)
    simp [hz]
  let q := (∑ b, p b) / (Fintype.card W : ℝ)
  have hc : (0:ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  have hq : 0 < q := div_pos hm' hc
  have hsum : ∑ _ : W, q = ∑ b, p b := by
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact mul_div_cancel₀ _ hc.ne'
  rw [mul_sum]
  refine (sum_le_sum (s := univ) (fun a _ => e396_lift_pinsker_point (hp a) hq hδ)).trans_eq ?_
  rw [sum_add_distrib,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,← mul_sum,
    sum_sub_distrib,sum_add_distrib,hsum]
  unfold q
  rw [Real.log_div hm'.ne' hc.ne']
  ring
end

                
section
open Finset

                                                                           
                                                                      
                                                               
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_couple {A J : Type} [Fintype A] [Fintype J] [DecidableEq A]
    [Nonempty A] [Nonempty J] {t : ℕ} (ht : 0 < t)
    (S : Finset (Fin t → A × A × J)) (hS : S.Nonempty) (σ : ℝ) (hσ : 0 < σ)
    (hcard : ((Fintype.card (A × A × J) : ℝ)^t) ≤ Real.exp (σ*t) * S.card) :
    ∃ f : (Fin t → A) → (Fin t → A × A × J) → ℝ,
      (∀ l w, 0 ≤ f l w) ∧ (∀ l, ∑ w, f l w = 1) ∧
      (∀ l w, 0 < f l w → w ∈ S) ∧
      (∀ l w, f l w ≤ Real.exp (σ*t) * (Fintype.card A : ℝ)^t /
        (Fintype.card (A × A × J) : ℝ)^t) ∧
      (∑ l, ∑ w, f l w * ((Finset.univ.filter fun i => (w i).2.1 ≠ l i).card : ℝ)) ≤
        (Fintype.card A : ℝ)^t * Real.sqrt (2*σ) * t := by
  classical
  let ρ (a : A × A × J) := a.2.1
  let M := (Fintype.card (A × A × J) : ℝ)
  let N := (Fintype.card A : ℝ)^t
  let δ := Real.sqrt (2*σ)
  have hSp : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr hS
  have hM : 0 < M := by unfold M; positivity
  have hN : 0 < N := by unfold N; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  let p (w : Fin t → A × A × J) := if w ∈ S then (S.card : ℝ)⁻¹ else 0
  have hp (w) : 0 ≤ p w := by unfold p; split <;> positivity
  have hps : ∑ w, p w = 1 := by
    unfold p
    rw [← sum_filter]
    simp [hSp.ne']
  have hplog : ∑ w, p w * Real.log (p w) = -Real.log S.card := by
    trans ∑ w, p w * Real.log (S.card : ℝ)⁻¹
    · apply sum_congr rfl
      intro w _
      by_cases hw : w ∈ S <;> simp [p,hw]
    · rw [← sum_mul,hps,one_mul,Real.log_inv]
  obtain ⟨K,hK0,hK1,hKc,hKδ⟩ :=
    e396_lift_kernel ρ δ (Real.log M + δ^2/2) (fun m hm => by
      obtain ⟨L,hL0,hL1,hLc,hLδ⟩ := e396_lift_letter m hm
      exact ⟨L,hL0,hL1,hLc,(mul_le_mul_of_nonneg_left hLδ hδ.le).trans
        (e396_lift_pinsker m hm δ hδ)⟩) t p hp
  have hcost : (∑ w, ∑ l, (p w * K w l) * e396_lift_cost ρ w l) ≤ δ*t := by
    have hlog : Real.log (M^t) ≤ Real.log (Real.exp (σ*t) * S.card) :=
      Real.log_le_log (by positivity) hcard
    rw [Real.log_pow,Real.log_mul (Real.exp_pos _).ne' hSp.ne',Real.log_exp] at hlog
    have hd : δ^2 = 2*σ := Real.sq_sqrt (by positivity)
    rw [hplog,hps,Real.log_one,hd] at hKδ
    apply le_of_mul_le_mul_left _ hδ
    rw [← mul_assoc,← sq,hd]
    linarith only [hlog,hKδ]
  let f (l : Fin t → A) (w : Fin t → A × A × J) := N * (p w * K w l)
  refine ⟨f,fun l w => mul_nonneg hN.le (mul_nonneg (hp _) (hK0 _ _)),?_,?_,?_,?_⟩
  · intro l
    unfold f
    rw [← mul_sum,hKc,hps]
    exact mul_div_cancel₀ _ hN.ne'
  · intro l w h
    by_contra hw
    simp [f,p,hw] at h
  · intro l w
    have hkl : K w l ≤ 1 :=
      (single_le_sum (f:=K w) (fun j _ => hK0 w j) (mem_univ l)).trans_eq (hK1 w)
    have hbound : (S.card:ℝ)⁻¹ ≤ Real.exp (σ*t) / M^t := by
      rw [← one_div,div_le_div_iff₀ hSp (by positivity),one_mul]
      exact hcard
    have hpw : p w ≤ (S.card:ℝ)⁻¹ := by unfold p; split <;> first | exact le_rfl | positivity
    refine (mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_right (hp w) hkl).trans (hpw.trans hbound)) hN.le).trans_eq ?_
    rw [← mul_div_assoc,mul_comm N]
  · have hm (w : Fin t → A × A × J) (l : Fin t → A) :
        ((univ.filter fun i => (w i).2.1 ≠ l i).card : ℝ) = e396_lift_cost ρ w l := by
      exact (sum_boole (fun i => (w i).2.1 ≠ l i) univ).symm
    rw [sum_comm]
    simp only [hm,f,mul_assoc,← mul_sum]
    simpa only [mul_assoc,← mul_sum] using mul_le_mul_of_nonneg_left hcost hN.le
end

               
section
open Finset E396Batch

variable {A J V : Type} [Fintype A] [DecidableEq A] [Fintype J] [Fintype V] [DecidableEq V]
    {T B D t : ℕ} {cost a b : ℕ → ℕ} {σ α c ε : ℝ}

                                                                     
                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_loss_mean
    (f : V → (Fin t → A) → E396LiftWord A J t → ℝ)
    (hf1 : ∀ x l, ∑ w, f x l w = 1) (x : V) :
    batchMean f (fun l u v => e396LiftLoss l (u x) (v x)) =
      (Fintype.card A:ℝ)⁻¹ ^ t *
        (2 * ∑ l, ∑ w, f x l w * (e396LiftGap l w).card) := by
  rw [batchMean_pair f hf1 x x e396LiftLoss,Fintype.card_fun,Fintype.card_fin,
    Nat.cast_pow,inv_pow,two_mul,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro l _
  unfold e396LiftLoss
  simp only [mul_add,mul_assoc,sum_add_distrib,← mul_sum,← sum_mul,hf1,one_mul]

                                                                     
                                                                      
                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_batch
    (h : E396LiftBounds (Fintype.card A) (Fintype.card J) T B D cost a b σ α c ε)
    (ht : T ≤ t) (hD : t ≤ D)
    (S : V → Finset (E396LiftWord A J t))
    (hcard : ∀ x, e396_lift_eta σ t * (Fintype.card (E396LiftLabel A J):ℝ)^t ≤
      (S x).card)
    (C : (Fin t → A) → (V → E396LiftWord A J t) → (V → E396LiftWord A J t) → ℝ)
    (hC : ∀ l u v, 0 ≤ C l u v)
    (hc : ∀ f : V → (Fin t → A) → E396LiftWord A J t → ℝ,
      (∀ x l w, 0 ≤ f x l w) → (∀ x l, ∑ w, f x l w = 1) →
      (∀ x l w, f x l w ≤ Real.exp (σ*t)*(Fintype.card A:ℝ)^t /
        (Fintype.card (E396LiftLabel A J):ℝ)^t) →
      4*B*batchMean f C ≤ Fintype.card V*ε^2*e396_lift_eta σ t) :
    ∃ (l : Fin B → Fin t → A) (u v : Fin B → V → E396LiftWord A J t),
      (∀ i x, u i x ∈ S x ∧ v i x ∈ S x) ∧
      Function.Injective (fun ij : Fin B × Fin t => l ij.1 ij.2) ∧
      (∑ i, C (l i) (u i) (v i)) ≤ Fintype.card V*ε^2*e396_lift_eta σ t ∧
      ((univ.filter (fun x : V => α*B*t <
        ∑ i, e396LiftLoss (l i) (u i x) (v i x))).card:ℝ) ≤ ε*Fintype.card V := by
  have : Nonempty A := Fintype.card_pos_iff.mp h.hM
  have : Nonempty J := Fintype.card_pos_iff.mp h.hJ
  have ht' := h.hT.trans_le ht
  have hσ := h.hσ
  have hs (x : V) : (S x).Nonempty := by
    have hu : (0:ℝ) < (S x).card :=
      lt_of_lt_of_le (by unfold e396_lift_eta; positivity) (hcard x)
    exact card_pos.mp (by exact_mod_cast hu)
  have he (x : V) : (Fintype.card (A × A × J):ℝ)^t ≤ Real.exp (σ*t)*(S x).card := by
    have hx := hcard x
    rw [e396_lift_eta,neg_mul,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at hx
    exact hx
  choose f hf0 hf1 hsupport hatom hgap using
    fun x => e396_lift_couple ht' (S x) (hs x) σ hσ (he x)
  have hmean (x : V) :
      batchMean f (fun l u v => e396LiftLoss l (u x) (v x)) ≤ α*t/2 := by
    rw [e396_lift_loss_mean f hf1 x,inv_pow,inv_mul_le_iff₀ (by positivity)]
    refine le_trans (mul_le_mul_of_nonneg_left (hgap x) (by norm_num : (0:ℝ) ≤ 2)) ?_
    have hh := mul_le_mul_of_nonneg_left h.coupling
      (show 0 ≤ (Fintype.card A:ℝ)^t * t by positivity)
    linarith
  have hsize : 8*B*t*(B*t + (∅ : Finset A).card) < Fintype.card A :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _
      (Nat.add_le_add_left (by simp : (∅ : Finset A).card ≤ B*t) _))
      (h.collisions t ht hD)
  obtain ⟨l,u,v,hpos,hinj,_,hcost,hcount⟩ :=
    batch_select B h.hB ∅ hsize f hf0 hf1 α h.hα (fun _ => e396LiftLoss)
      (fun _ => e396LiftLoss_bounds) hmean C hC
  refine ⟨l,u,v,fun i x =>
    ⟨hsupport x _ _ (hpos i x).1,hsupport x _ _ (hpos i x).2⟩,
    hinj,hcost.trans (hc f hf0 hf1 hatom),hcount.trans ?_⟩
  have hα := h.hα
  have hB := h.hB
  rw [div_le_iff₀ (by positivity)]
  have hh := mul_le_mul_of_nonneg_right h.batches (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))
  linarith
end

               
section
open Finset

variable {A J : Type} {t : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_letter_mem {w : E396LiftWord A J t} {p : A} :
    p ∈ e396LiftLetters (List.ofFn w) ↔
      (∃ i, (w i).1 = p) ∨ (∃ i, (w i).2.1 = p) := by
  rw [e396LiftLetters,List.mem_flatMap]
  constructor
  · rintro ⟨x,hx,hp⟩
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    exact hp.imp (fun h => ⟨i,h.symm⟩) (fun h => ⟨i,h.symm⟩)
  rintro (⟨i,rfl⟩|⟨i,rfl⟩)
  · exact ⟨w i,List.mem_ofFn.mpr ⟨i,rfl⟩,by simp⟩
  exact ⟨w i,List.mem_ofFn.mpr ⟨i,rfl⟩,by simp⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_of_fresh (w : E396LiftWord A J t)
    (h : (e396LiftLetters (List.ofFn w)).Nodup) : e396_liftFresh w := by
  induction t with
  | zero =>
    exact ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ t ih =>
    let v : E396LiftWord A J t := fun i => w i.succ
    have hh : e396LiftLetters (List.ofFn w) =
        (w 0).1 :: (w 0).2.1 :: e396LiftLetters (List.ofFn v) := by
      rw [List.ofFn_succ]
      rfl
    rw [hh,List.nodup_cons,List.nodup_cons,List.mem_cons] at h
    obtain ⟨h0,h1,hv⟩ := h
    obtain ⟨hnu,hnd⟩ := ih v hv
    let W := e396LiftLetters (List.ofFn v)
    have hden (i) : (w (Fin.succ i)).1 ∈ W := e396_lift_letter_mem.mpr (.inl ⟨i,rfl⟩)
    have hnum (i) : (w (Fin.succ i)).2.1 ∈ W := e396_lift_letter_mem.mpr (.inr ⟨i,rfl⟩)
    constructor
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · exact fun _ => rfl
      · exact fun he => (h1 ((show (w 0).2.1 = (w j.succ).2.1 from he).symm ▸ hnum j)).elim
      · exact fun he => (h1 ((show (w i.succ).2.1 = (w 0).2.1 from he) ▸ hnum i)).elim
      exact fun he => congrArg Fin.succ (hnu he)
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · exact fun he => h0 (.inl he)
    · exact fun he => h0 (.inr (he.symm ▸ hnum j))
    · exact fun he => h1 (he ▸ hden i)
    exact hnd _ _
end

                     
section
open Finset

variable {V A J C K : Type} {t T B : ℕ} {cost : ℕ → ℕ}
    [Fintype V] [DecidableEq A] [DecidableEq K]
    {G : E396LiftGraph V (E396LiftLabel A J)} {R : E396LiftLaw G C}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftLaw.Comparison.den_of_error (H : R.Comparison K T B cost) {Q : R.Chart}
    {w : E396LiftList A J} {d : e396_liftData V A J t} (hd : R.triple Q w d)
    {i : Fin t} (hi : i ∈ R.errors w d) (hw : d.2.1 i ∉ e396LiftLetters w) :
    d.2.1 i ∈ H.den (H.key d.1 w (List.ofFn d.2.2.1) (List.ofFn d.2.2.2)) := by
  obtain ⟨hx,hu,hv⟩ := hd
  obtain ⟨hm,hc⟩ := (R.errors_mem _ _ _).mp hi
  obtain ⟨h₁,h₂⟩ := e396_liftMatch.mp hm
  by_contra hh
  refine hc (H.cancel _ _ _ _ _ hx.1 hu.1 hv.1 hu.2.1.1 hv.2.1.1 ?_ ?_ hw hh)
  · exact List.mem_map.mpr ⟨d.2.2.1 i,List.mem_ofFn.mpr ⟨i,rfl⟩,h₁⟩
  exact List.mem_map.mpr ⟨d.2.2.2 i,List.mem_ofFn.mpr ⟨i,rfl⟩,h₂⟩

variable [Fintype A] [Fintype J] [Nonempty A]

open scoped Classical in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftLaw.Comparison.scarce_count (H : R.Comparison K T B cost) (Q : R.Chart)
    (ht : T ≤ t) (hB : t = T ∨ B*t ≤ 2*Q.slots.card)
    (w : E396LiftList A J) (hw : w.length ≤ t) (a b : ℕ) :
    (univ.filter (R.scarce (t:=t) Q w a b)).card ≤
      Fintype.card V * cost t * 2^t * (Fintype.card A * Fintype.card J)^(2*t) *
        Fintype.card A^(3*a) * t^b * Fintype.card A^(t-b) := by
  let S := univ.filter (R.scarce (t:=t) Q w a b)
  let key := fun d : e396_liftData V A J t =>
    H.key d.1 w (List.ofFn d.2.2.1) (List.ofFn d.2.2.2)
  have hs : ∀ d ∈ S, R.scarce Q w a b d := fun _ h => (mem_filter.mp h).2
  have hr : ∀ d ∈ S, R.triple Q w d := fun d h => (hs d h).1
  refine e396_lift_scarce S key Fintype.card_pos (fun d hd => (hs d hd).2.2.1) ?_ ?_ ?_
  · intro U hu
    exact H.count t Q ht hB w hw U (fun d hd => hr d (hu hd))
  · intro d hd e he hh heq
    have hu := (hr d hd).2.1.1
    unfold key at hh
    rw [heq] at hh hu
    exact H.start _ _ _ _ _ hu (hr e he).2.1.1 hh
  refine e396_lift_hidden S key H.den (e396LiftLetters w).toFinset (R.errors w) ?_ ?_
    (fun d hd => (hs d hd).2.2.2) ?_
  · intro d hd
    exact ⟨e396_lift_of_fresh _ (hr d hd).2.1.2.1.1,e396_lift_of_fresh _ (hr d hd).2.2.2.1.1⟩
  · intro d hd p hp
    obtain ⟨hx,hu,hv⟩ := hr d hd
    have ha := H.support _ _ _ _ hx.1 hu.1 hv.1 p hp
    simpa only [e396_lift_letter_mem,or_assoc,List.mem_toFinset] using ha
  intro d hd i hi
  have hv := (hs d hd).2.1 i
  exact ⟨((R.errors_mem _ _ _).mp hi).1,H.den_of_error (hr d hd) hi hv,
    fun h => hv (List.mem_toFinset.mp h)⟩
end

                 
section
open Finset

open scoped Classical in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_scarce_batch {V W L : Type} [Fintype V] [Fintype W] [Fintype L]
    [DecidableEq V] (f : V → L → W → ℝ) (hf0 : ∀ x l w, 0 ≤ f x l w)
    (hf1 : ∀ x l, ∑ w, f x l w = 1) {C : ℝ}
    (hc : 0 ≤ C) (hfmax : ∀ x l w, f x l w ≤ C)
    (P : V × L × W × W → Prop) (y : V → V) :
    E396Batch.batchMean f (fun l u v => ∑ x, if P (x,l,u x,v (y x)) then 1 else 0) ≤
      (Fintype.card L:ℝ)⁻¹ * C^2 * (univ.filter P).card := by
  let c := fun x l u v => if P (x,l,u,v) then (1:ℝ) else 0
  have he (x : V) :
      E396Batch.batchMean f (fun l u v => c x l (u x) (v (y x))) =
      (Fintype.card L:ℝ)⁻¹ * ∑ l, ∑ a, ∑ b, f x l a * f (y x) l b * c x l a b :=
    E396Batch.batchMean_pair f hf1 x (y x) (c x)
  rw [E396Batch.batchMean_sum f univ (fun x l u v => c x l (u x) (v (y x)))]
  simp_rw [he]
  rw [←mul_sum,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hc' : ((univ.filter P).card:ℝ) = ∑ x, ∑ l, ∑ u, ∑ v, c x l u v := by
    rw [show ((univ.filter P).card:ℝ) =
      ∑ z : V × L × W × W, if P z then (1:ℝ) else 0 by rw [←sum_filter]; simp]
    simp only [Fintype.sum_prod_type,c]
  rw [hc',mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun l _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun u _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun v _ => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (hfmax x l u) (hfmax (y x) l v) (hf0 _ _ _) hc) (by unfold c; split <;> simp)
end

                  
section
open Finset

variable {V A J C K : Type} {t T B D : ℕ} {cost a b : ℕ → ℕ} {σ α c ε : ℝ}
    [Fintype V] [Fintype A] [Fintype J] [Nonempty A] [DecidableEq V]
    [DecidableEq A] [DecidableEq K]
    {G : E396LiftGraph V (E396LiftLabel A J)} {R : E396LiftLaw G C}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftLaw.Comparison.mark_mean (H : R.Comparison K T B cost) (Q : R.Chart)
    (h : E396LiftBounds (Fintype.card A) (Fintype.card J) T B D cost a b σ α c ε)
    (ht : T ≤ t) (hD : t ≤ D) (hB : t = T ∨ B*t ≤ 2*Q.slots.card)
    (w : E396LiftList A J) (hw : w.length ≤ t)
    (f : V → (Fin t → A) → E396LiftWord A J t → ℝ)
    (hf0 : ∀ x l w, 0 ≤ f x l w) (hf1 : ∀ x l, ∑ w, f x l w = 1)
    (hfmax : ∀ x l w, f x l w ≤
      Real.exp (σ*t)*(Fintype.card A:ℝ)^t/(Fintype.card (E396LiftLabel A J):ℝ)^t) :
    12*B*E396Batch.batchMean f (fun l u v => ∑ x, R.mark Q (a t) (b t) x w l u v) ≤
      (Fintype.card V:ℝ)*ε^2*e396_lift_eta σ t := by
  classical
  have he := e396_scarce_batch f hf0 hf1 (by positivity) hfmax
    (R.scarce Q w (a t) (b t)) (fun x => G.finish x w)
  have hc := Nat.cast_le (α:=ℝ) |>.mpr (H.scarce_count Q ht hB w hw (a t) (b t))
  have hg := he.trans (mul_le_mul_of_nonneg_left hc (by positivity))
  rw [mul_assoc (Fintype.card V:ℝ)]
  refine (mul_le_mul_of_nonneg_left hg
    (by positivity : 0 ≤ 12*(B:ℝ))).trans (le_trans ?_
      (mul_le_mul_of_nonneg_left (h.scarce t ht hD) (Nat.cast_nonneg _)))
  simp only [Fintype.card_fun,Fintype.card_fin,E396LiftLabel,Fintype.card_prod,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_pow]
  exact le_of_eq (by ring)
end

               
section
open Finset

variable {V A J C : Type} {t B : ℕ} [Fintype V] [Fintype A] [Fintype J] [DecidableEq A]
  {G : E396LiftGraph V (E396LiftLabel A J)} (R : E396LiftLaw G C)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396LiftLaw.score (Q : R.Chart) (a b s : ℕ) (x : V)
    (l : Fin t → A) (u v : V → E396LiftWord A J t) : ℝ :=
  ((Fintype.card (E396LiftLabel A J):ℝ)^s)⁻¹ *
    ∑ w : E396LiftWord A J s, R.mark Q a b x (List.ofFn w) l u v

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396LiftLaw.total (Q : R.Chart) (a b : ℕ)
    (l : Fin t → A) (u v : V → E396LiftWord A J t) : ℝ :=
  ∑ x, (R.score Q a b 0 x l u v + R.score Q a b 1 x l u v + R.score Q a b t x l u v)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396LiftLaw.excess (Q : R.Chart) (a b : ℕ) (ε σ : ℝ)
    (l : Fin B → Fin t → A) (u v : Fin B → V → E396LiftWord A J t) : Finset V := by
  classical
  exact univ.filter (fun x => ε * e396_lift_eta σ t <
    ∑ i, (R.score Q a b 0 x (l i) (u i) (v i) + R.score Q a b 1 x (l i) (u i) (v i) +
      R.score Q a b t x (l i) (u i) (v i)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftLaw.score_nonneg (Q : R.Chart) (a b s : ℕ) (x : V)
    (l : Fin t → A) (u v : V → E396LiftWord A J t) :
    0 ≤ R.score Q a b s x l u v :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => R.mark_nonneg Q a b x _ l u v)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftLaw.total_nonneg (Q : R.Chart) (a b : ℕ)
    (l : Fin t → A) (u v : V → E396LiftWord A J t) :
    0 ≤ R.total Q a b l u v :=
  sum_nonneg fun x _ => add_nonneg
    (add_nonneg (R.score_nonneg Q a b 0 x l u v) (R.score_nonneg Q a b 1 x l u v))
    (R.score_nonneg Q a b t x l u v)
end

                
section
open Finset

variable {V A J C : Type} {t B : ℕ} [Fintype V] [Fintype A] [Fintype J] [DecidableEq A]
  {G : E396LiftGraph V (E396LiftLabel A J)} (R : E396LiftLaw G C)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftLaw.excess_card (Q : R.Chart) (a b : ℕ) (ε σ : ℝ)
    (l : Fin B → Fin t → A) (u v : Fin B → V → E396LiftWord A J t)
    (hcost : ∑ i, R.total Q a b (l i) (u i) (v i) ≤
      (Fintype.card V:ℝ)*ε^2*e396_lift_eta σ t) (hε : 0 < ε) :
    ((R.excess Q a b ε σ l u v).card : ℝ) ≤ ε * Fintype.card V := by
  classical
  let S := R.excess Q a b ε σ l u v
  let c (x : V) := ∑ i, (R.score Q a b 0 x (l i) (u i) (v i) +
    R.score Q a b 1 x (l i) (u i) (v i) + R.score Q a b t x (l i) (u i) (v i))
  have hc : ∀ x ∈ S, ε * e396_lift_eta σ t ≤ c x :=
    fun x hx => le_of_lt (mem_filter.mp hx).2
  have hn : ∀ x, 0 ≤ c x := fun x => sum_nonneg fun i _ =>
    (add_nonneg) (add_nonneg (R.score_nonneg Q a b 0 x _ _ _) (R.score_nonneg Q a b 1 x _ _ _))
      (R.score_nonneg Q a b t x _ _ _)
  have he : 0 < ε * e396_lift_eta σ t := mul_pos hε (Real.exp_pos _)
  apply (mul_le_mul_iff_left₀ he).mp
  calc
    _ ≤ ∑ x ∈ S, c x := by simpa only [nsmul_eq_mul] using card_nsmul_le_sum S c _ hc
    _ ≤ ∑ x, c x := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hn x)
    _ = ∑ i, R.total Q a b (l i) (u i) (v i) := by
        unfold c E396LiftLaw.total
        rw [sum_comm]
    _ ≤ _ := hcost.trans_eq (by ring)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftLaw.score_bound [Nonempty A] [Nonempty J] (Q : R.Chart)
    (a b : ℕ) (ε σ : ℝ) (l : Fin B → Fin t → A) (u v : Fin B → V → E396LiftWord A J t)
    (x : V) (hx : x ∉ R.excess Q a b ε σ l u v)
    (s : ℕ) (hs : s ∈ ({0,1,t}:Finset ℕ)) :
    ∑ i, ∑ w : E396LiftWord A J s, R.mark Q a b x (List.ofFn w) (l i) (u i) (v i) ≤
      ε * e396_lift_eta σ t * (Fintype.card (E396LiftLabel A J):ℝ)^s := by
  classical
  rw [E396LiftLaw.excess,mem_filter] at hx
  have he := le_of_not_gt (fun h => hx ⟨mem_univ _,h⟩)
  have hc : ∑ i, R.score Q a b s x (l i) (u i) (v i) ≤ ε * e396_lift_eta σ t := by
    refine le_trans (sum_le_sum ?_) he
    intro i _
    have h₀ := R.score_nonneg Q a b 0 x (l i) (u i) (v i)
    have h₁ := R.score_nonneg Q a b 1 x (l i) (u i) (v i)
    have ht := R.score_nonneg Q a b t x (l i) (u i) (v i)
    simp only [mem_insert,mem_singleton] at hs
    rcases hs with rfl|rfl|rfl <;> linarith
  rw [←div_le_iff₀ (by positivity : 0 < (Fintype.card (E396LiftLabel A J):ℝ)^s),
    div_eq_inv_mul,mul_sum]
  exact hc
end

               
section
open Finset

variable {V A J C K : Type} {t T B D : ℕ} {cost a b : ℕ → ℕ} {σ α c ε : ℝ}
    [Fintype V] [Fintype A] [Fintype J] [Nonempty A] [Nonempty J] [DecidableEq V]
    [DecidableEq A] [DecidableEq K]
    {G : E396LiftGraph V (E396LiftLabel A J)} {R : E396LiftLaw G C}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftLaw.Comparison.score_mean (H : R.Comparison K T B cost) (Q : R.Chart)
    (h : E396LiftBounds (Fintype.card A) (Fintype.card J) T B D cost a b σ α c ε)
    (ht : T ≤ t) (hD : t ≤ D) (hB : t = T ∨ B*t ≤ 2*Q.slots.card)
    (f : V → (Fin t → A) → E396LiftWord A J t → ℝ)
    (hf0 : ∀ x l w, 0 ≤ f x l w) (hf1 : ∀ x l, ∑ w, f x l w = 1)
    (hfmax : ∀ x l w, f x l w ≤
      Real.exp (σ*t)*(Fintype.card A:ℝ)^t/(Fintype.card (E396LiftLabel A J):ℝ)^t)
    (s : ℕ) (hs : s ≤ t) :
    12*B*E396Batch.batchMean f (fun l u v => ∑ x, R.score Q (a t) (b t) s x l u v) ≤
      (Fintype.card V:ℝ)*ε^2*e396_lift_eta σ t := by
  let P (w : E396LiftWord A J s) (l : Fin t → A) (u v : V → E396LiftWord A J t) :=
    ∑ x, R.mark Q (a t) (b t) x (List.ofFn w) l u v
  let L : ℝ := Fintype.card (E396LiftLabel A J)
  have he (l : Fin t → A) (u v : V → E396LiftWord A J t) :
      ∑ x, R.score Q (a t) (b t) s x l u v = (L^s)⁻¹ * ∑ w, P w l u v := by
    unfold E396LiftLaw.score P L
    rw [←mul_sum,sum_comm]
  simp_rw [he]
  rw [E396Batch.batchMean_const_mul,E396Batch.batchMean_sum f univ P,mul_left_comm,
    inv_mul_le_iff₀ (by unfold L; positivity : 0 < L^s),mul_sum]
  refine (sum_le_card_nsmul _ _ ((Fintype.card V:ℝ)*ε^2*e396_lift_eta σ t) ?_).trans_eq ?_
  · intro w _
    exact H.mark_mean Q h ht hD hB (List.ofFn w) (by simpa using hs) f hf0 hf1 hfmax
  rw [nsmul_eq_mul,card_univ]
  simp only [E396LiftWord,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,L]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftLaw.Comparison.total_mean (H : R.Comparison K T B cost) (Q : R.Chart)
    (h : E396LiftBounds (Fintype.card A) (Fintype.card J) T B D cost a b σ α c ε)
    (ht : T ≤ t) (hD : t ≤ D) (hB : t = T ∨ B*t ≤ 2*Q.slots.card)
    (f : V → (Fin t → A) → E396LiftWord A J t → ℝ)
    (hf0 : ∀ x l w, 0 ≤ f x l w) (hf1 : ∀ x l, ∑ w, f x l w = 1)
    (hfmax : ∀ x l w, f x l w ≤
      Real.exp (σ*t)*(Fintype.card A:ℝ)^t/(Fintype.card (E396LiftLabel A J):ℝ)^t) :
    4*B*E396Batch.batchMean f (R.total Q (a t) (b t)) ≤
      (Fintype.card V:ℝ)*ε^2*e396_lift_eta σ t := by
  have he := H.score_mean Q h ht hD hB f hf0 hf1 hfmax
  have ht0 : 1 ≤ t := h.hT.trans_le ht
  unfold E396LiftLaw.total
  simp only [sum_add_distrib,E396Batch.batchMean_add]
  linarith only [he 0 (Nat.zero_le _),he 1 ht0,he t le_rfl]
end

                
section
open Finset

variable {V A J C : Type} {T B D t s : ℕ} {σ α c ε : ℝ} {cost a b : ℕ → ℕ}
    {G : E396LiftGraph V (E396LiftLabel A J)}
    [DecidableEq A] [Fintype V] [Fintype A] [Fintype J]
    [DecidableEq V] [Nonempty A] [Nonempty J]
    {K : Type} [DecidableEq K] {R : E396LiftLaw G C}
    {Q : R.Chart} {U : Finset V} {z : ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftLaw.Comparison.select (P : R.Comparison K T B cost)
    (H : E396LiftBounds (Fintype.card A) (Fintype.card J) T B D cost a b σ α c ε)
    (ht : T ≤ t) (hD : t ≤ D) (hB : t = T ∨ B*t ≤ 2*Q.slots.card)
    (hr : R.rich 16 Q U t (e396_lift_F B D t) (4*e396_lift_eta σ t))
    (hz : G.budget T c U z) :
    ∃ (Z : E396LiftDraw V A J B t) (W : Finset V), W ⊆ U ∧ G.core T c W ∧
      G.budget T c W (z + 2*ε*Fintype.card V) ∧ Z.Sound R Q W (a t) (b t) α ε σ := by
  classical
  let S (x : V) := if x ∈ U then R.good 16 Q U x ∅ t else univ
  have hc (x : V) :
      e396_lift_eta σ t * (Fintype.card (E396LiftLabel A J):ℝ)^t ≤ (S x).card := by
    unfold S
    split
    · next hx =>
        apply le_trans _ (hr x hx ∅ (by simp))
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hη : 0 < e396_lift_eta σ t := Real.exp_pos _
        linarith
    · rw [card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
      exact mul_le_of_le_one_left (by positivity) (e396_lift_eta_le H.hσ.le t)
  obtain ⟨l,u,v,hm,hi,he,hf⟩ :=
    e396_lift_batch H ht hD S hc (R.total Q (a t) (b t))
      (R.total_nonneg Q (a t) (b t)) (P.total_mean Q H ht hD hB)
  let Z : E396LiftDraw V A J B t := ⟨l,u,v,hi⟩
  let F := R.excess Q (a t) (b t) ε σ l u v
  let E := univ.filter (fun x : V => α*B*t < Z.loss x)
  have hcF : (F.card : ℝ) ≤ ε * Fintype.card V := R.excess_card _ _ _ _ _ _ _ _ he H.hε
  have hcE : (E.card : ℝ) ≤ ε * Fintype.card V := hf
  have hcU : ((F ∪ E).card : ℝ) ≤ 2*ε*Fintype.card V := by
    apply (Nat.cast_le (α:=ℝ) |>.mpr (card_union_le _ _)).trans
    rw [Nat.cast_add]
    linarith only [hcF,hcE]
  obtain ⟨W,hw,hcore,hz'⟩ := hz.prune H.hc.le _ hcU
  have hwU := hw.trans sdiff_subset
  have hw' (x : V) (hx : x ∈ W) : x ∉ F ∧ x ∉ E :=
    not_or.mp (fun h => (mem_sdiff.mp (hw hx)).2 (mem_union.mpr h))
  have hs (x : V) (hx : x ∈ W) (w : E396LiftWord A J t) (hm' : w ∈ S x) :
      R.ready Q x (List.ofFn w) := by
    simp only [S,hwU hx,ite_true] at hm'
    obtain ⟨h1,h2,_⟩ := R.good_mem.mp hm'
    exact ⟨G.walk_mono (subset_univ _) h1,h2⟩
  refine ⟨Z,W,hwU,hcore,hz',?_,?_,?_,?_⟩
  · intro x hx
    exact le_of_not_gt fun h => (hw' x hx).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
  · exact fun x hx i => hs x hx _ (hm i x).1
  · exact fun x hx i => hs x hx _ (hm i x).2
  · exact fun x hx s hs =>
      (Z.refused_bound R Q _ _ x s).trans
        (R.score_bound Q _ _ _ _ _ _ _ x (hw' x hx).1 s hs)
end

                 
section
open Finset

variable {V A J C : Type} {T B D t s : ℕ} {σ α c ε : ℝ} {cost a b : ℕ → ℕ}
    {G : E396LiftGraph V (E396LiftLabel A J)}
    [DecidableEq A] [Fintype V] [Fintype A] [Fintype J]
    [Nonempty A] [Nonempty J] [DecidableEq J] [DecidableEq V]
    {K : Type} [DecidableEq K] {R : E396LiftLaw G C} {Q : R.Chart}
    {U : Finset V} {z κ : ℝ}

                                                                 
                                    
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396LiftLaw.Before (R : E396LiftLaw G C) (Q : R.Chart) (U : Finset V)
    (T B D t : ℕ) (σ c z κ : ℝ) : Prop where
  core : G.core T c U
  budget : G.budget T c U z
  slots : t = T ∨ B*t ≤ 2*Q.slots.card
  rich : ∀ W ⊆ U, G.core T c W →
    R.rich 16 Q W t (e396_lift_F B D t) (4*e396_lift_eta σ t)
  lost : ∀ x ∈ U, ((R.lost 16 Q U x).card:ℝ) ≤ κ * Fintype.card (E396LiftLabel A J)

                                                                      
                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396LiftLaw.After (R : E396LiftLaw G C) (Q : R.Chart) (U : Finset V)
    (T B D t : ℕ) (σ c z κ : ℝ) : Prop where
  core : G.core T c U
  budget : G.budget T c U z
  slots : Q.slots.card = B*t
  rich : ∀ W ⊆ U, G.core T c W →
    R.rich 32 Q W t (e396_lift_F B D t - B*t) (2*e396_lift_eta σ t)
  lost : ∀ x ∈ U, ((R.lost 32 Q U x).card:ℝ) ≤ κ * Fintype.card (E396LiftLabel A J)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftLaw.Before.advance (P : R.Comparison K T B cost)
    (H : E396LiftBounds (Fintype.card A) (Fintype.card J) T B D cost a b σ α c ε)
    (ht : T ≤ t) (hD : t ≤ D)
    (I : R.Before Q U T B D t σ c z κ) :
    ∃ (Q' : R.Chart) (W : Finset V), R.After Q' W T B D t σ c
      (z + 2*ε*Fintype.card V) (κ + 2*ε) := by
  obtain ⟨Z,W,hw,hcore,hz,S⟩ :=
    P.select H ht hD I.slots (I.rich U (Subset.rfl) I.core) I.budget
  refine ⟨Z.chart R,W,hcore,hz,Z.primes_card,?_,?_⟩
  · intro W' hw' hc
    exact S.rich H ht hD hw' (I.rich W' (hw'.trans hw) hc)
  · intro x hx
    exact S.lost H ht hD hw hx (I.lost x (hw hx))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftLaw.After.double
    (I : R.After Q U T B D t σ c z κ) (ht : t+t ≤ D) :
    R.Before Q U T B D (t+t) σ c z κ := by
  refine ⟨I.core,I.budget,Or.inr ?_,?_,?_⟩
  · rw [I.slots,mul_add,two_mul]
  · intro W hw hc
    rw [← e396_lift_eta_double]
    apply R.double (I.rich W hw hc) (by unfold e396_lift_eta; positivity)
    exact Nat.le_sub_of_add_le (e396_lift_F_step ht)
  · intro x hx
    exact (Nat.cast_le.mpr (card_le_card (R.lost_down Q x U))).trans (I.lost x hx)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftLaw.firstStage (R : E396LiftLaw G C)
    (H : E396LiftBounds (Fintype.card A) (Fintype.card J) T B D cost a b σ α c ε) :
    ∃ (Q : R.Chart) (W : Finset V), R.Before Q W T B D T σ c 0 ε := by
  obtain ⟨W,hw,hc,hz⟩ := (G.budget_init T c).prune H.hc.le ∅
    (show ((∅:Finset V).card : ℝ) ≤ 0 by simp)
  rw [add_zero] at hz
  exact ⟨R.initial,W,hc,hz,Or.inl rfl,fun _ _ h => R.initial_rich H h,
    fun x _ => R.initial_edges H W x⟩
end

                  
section
open Finset

variable {A J V C Y : Type} {D r : ℕ} {G : E396LiftGraph V (E396LiftLabel A J)}

                                                                    
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396LiftRatio (w : E396LiftList A J) : Multiset A × Multiset A :=
  (w.map Prod.fst, w.map (fun a => a.2.1))

variable [Fintype V] (R : E396LiftLaw G C)

                                                                        
                                                                        
                                                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396LiftLaw.Terminal (Y : Type) (D r : ℕ) where
  solve : V → E396LiftList A J → E396LiftList A J → Y
  legal : V → Y → Prop
  agree : V → A → C → Y → Prop
  edge : V → E396LiftLabel A J → Y → Y → Prop
  solve_ok : ∀ x w v, w.length = D → v.length = D →
    G.walk univ x w → G.walk univ x v →
    (e396LiftLetters w).Nodup → (e396LiftLetters v).Nodup →
    G.finish x w = G.finish x v → e396LiftRatio w ≠ e396LiftRatio v →
    legal x (solve x w v) ∧ ∃ O : Finset A, O.card ≤ r ∧
      ∀ p ∉ O, p ∉ e396LiftLetters w → p ∉ e396LiftLetters v →
      ∀ c d, R.legal x p c → R.legal (G.finish x w) p d →
        R.compat x w p c d → R.compat x v p c d → agree x p c (solve x w v)
  edge_ok : ∀ x a y z, G.ok x a → legal x y → legal (G.step x a) z →
    ∀ S : Finset A, r ≤ S.card →
    (∀ p ∈ S, p ∉ e396LiftLetters [a] ∧ ∃ c d,
      R.legal x p c ∧ R.legal (G.step x a) p d ∧ R.compat x [a] p c d ∧
      agree x p c y ∧ agree (G.step x a) p d z) →
    edge x a y z

variable [Fintype J]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396LiftRatio_bound (S : Finset (E396LiftWord A J D)) (w : E396LiftWord A J D)
    (h : ∀ v ∈ S, e396LiftRatio (List.ofFn v) = e396LiftRatio (List.ofFn w)) :
    S.card ≤ D.factorial^2 * Fintype.card J ^ D := by
  classical
  let f (v : E396LiftWord A J D) := (List.ofFn v).map Prod.fst
  let g (v : E396LiftWord A J D) := (List.ofFn v).map (fun a => a.2.1)
  let aux (v : E396LiftWord A J D) (i : Fin D) := (v i).2.2
  let I := (f w).permutations.toFinset
  let K := (g w).permutations.toFinset
  have hd : I.card ≤ D.factorial := by
    refine (List.toFinset_card_le _).trans ?_
    simp only [f,List.length_permutations,List.length_map,List.length_ofFn,le_refl]
  have hk : K.card ≤ D.factorial := by
    refine (List.toFinset_card_le _).trans ?_
    simp only [g,List.length_permutations,List.length_map,List.length_ofFn,le_refl]
  refine le_trans (card_le_card_of_injOn (fun v => (f v,g v,aux v))
    (t := I ×ˢ (K ×ˢ univ)) ?_ ?_) ?_
  · intro v hv
    have hf : (f v).Perm (f w) := Multiset.coe_eq_coe.mp (congrArg Prod.fst (h _ hv))
    have hg : (g v).Perm (g w) := Multiset.coe_eq_coe.mp (congrArg Prod.snd (h _ hv))
    exact mem_product.mpr ⟨List.mem_toFinset.mpr (List.mem_permutations.mpr hf),
      mem_product.mpr ⟨List.mem_toFinset.mpr (List.mem_permutations.mpr hg),mem_univ _⟩⟩
  · intro v _ u _ he
    simp only [Prod.mk.injEq,f,g,List.map_ofFn] at he
    funext i
    exact Prod.ext (congrFun (List.ofFn_injective he.1) i)
      (Prod.ext (congrFun (List.ofFn_injective he.2.1) i) (congrFun he.2.2 i))
  · rw [card_product,card_product,card_univ,Fintype.card_fun,Fintype.card_fin,
      ← mul_assoc,sq]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hd hk)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396LiftRatio_pair (x : V) (S : Finset (E396LiftWord A J D))
    (h : Fintype.card V * (D.factorial^2 * Fintype.card J ^ D) < S.card) :
    ∃ w ∈ S, ∃ v ∈ S, G.finish x (List.ofFn w) = G.finish x (List.ofFn v) ∧
      e396LiftRatio (List.ofFn w) ≠ e396LiftRatio (List.ofFn v) := by
  by_contra! hbad
  refine h.not_ge (e396_scarce_univ S (fun w => G.finish x (List.ofFn w)) _ ?_)
  intro T ht hn he
  obtain ⟨w,hw⟩ := hn
  exact e396LiftRatio_bound T w (fun v hv => hbad v (ht hv) w (ht hw) (he v hv w hw))


                      
end

                 
section
open Finset

variable {A J V C Y : Type} {D r : ℕ} {σ κ : ℝ} {G : E396LiftGraph V (E396LiftLabel A J)}
  [Fintype V] {R : E396LiftLaw G C} {Q : R.Chart} {U : Finset V}

omit [Fintype V] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftLaw.cert.compat {x : V} {w : E396LiftList A J} {p : A} (hc : R.cert 32 Q x w)
    (hp : p ∈ Q.slots) (hb : p ∉ R.bad Q x w) :
    p ∉ e396LiftLetters w ∧ R.compat x w p (Q.jet x p) (Q.jet (G.finish x w) p) := by
  refine ⟨fun h => hc.1.2 p h hp,?_⟩
  by_contra hn
  exact hb ((R.bad_mem _ _ _ _).mpr ⟨hp,hn⟩)

variable (H : R.Terminal Y D r)

                                                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396LiftLaw.Terminal.matches (Q : R.Chart) (x : V) (y : Y) : Prop :=
  H.legal x y ∧ ∃ O : Finset A, 32 * O.card ≤ 2 * Q.slots.card + 32 * r ∧
    ∀ p ∈ Q.slots, p ∉ O → H.agree x p (Q.jet x p) y

variable [DecidableEq A] [Fintype A] [Fintype J]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftLaw.Terminal.from_pair {x : V} {w v : E396LiftWord A J D}
    (hw : w ∈ R.good 32 Q U x ∅ D) (hv : v ∈ R.good 32 Q U x ∅ D)
    (he : G.finish x (List.ofFn w) = G.finish x (List.ofFn v))
    (hr : e396LiftRatio (List.ofFn w) ≠ e396LiftRatio (List.ofFn v)) :
    H.matches Q x (H.solve x (List.ofFn w) (List.ofFn v)) := by
  obtain ⟨hwg,hwc,_⟩ := R.good_mem.mp hw
  obtain ⟨hvg,hvc,_⟩ := R.good_mem.mp hv
  obtain ⟨hl,O,hO,ha⟩ := H.solve_ok x _ _ List.length_ofFn List.length_ofFn
    (G.walk_mono (subset_univ U) hwg) (G.walk_mono (subset_univ U) hvg)
    hwc.1.1 hvc.1.1 he hr
  let W := R.bad Q x (List.ofFn w)
  let Z := R.bad Q x (List.ofFn v)
  refine ⟨hl,O ∪ (W ∪ Z),?_,?_⟩
  · have h1 := card_union_le O (W ∪ Z)
    have h2 := card_union_le W Z
    have h3 : 32 * W.card ≤ Q.slots.card := hwc.2
    have h4 : 32 * Z.card ≤ Q.slots.card := hvc.2
    omega
  · intro p hp h
    simp only [mem_union,not_or] at h
    obtain ⟨hpw,hcw⟩ := hwc.compat hp h.2.1
    obtain ⟨hpv,hcv⟩ := hvc.compat hp h.2.2
    rw [← he] at hcv
    exact ha p h.1 hpw hpv _ _ (Q.legal _ _) (Q.legal _ _) hcw hcv

omit [Fintype A] [Fintype J] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftLaw.Terminal.exact_of_matches {x : V} {a : E396LiftLabel A J} {y z : Y}
    (hslots : 4*r ≤ Q.slots.card) (hx : H.matches Q x y) (hz : H.matches Q (G.step x a) z)
    (hok : G.ok x a) (hc : R.cert 32 Q x [a]) : H.edge x a y z := by
  obtain ⟨hlx,O,hO,hy⟩ := hx
  obtain ⟨hlz,T,hT,ht⟩ := hz
  let B := R.bad Q x [a]
  refine H.edge_ok _ _ _ _ hok hlx hlz (Q.slots \ (B ∪ (O ∪ T))) ?_ ?_
  · refine le_trans ?_ (le_card_sdiff _ _)
    have h1 := card_union_le B (O ∪ T)
    have h2 := card_union_le O T
    have h3 : 32 * B.card ≤ Q.slots.card := hc.2
    omega
  · intro p hp
    simp only [mem_sdiff,mem_union,not_or] at hp
    obtain ⟨hn,hc'⟩ := hc.compat hp.1 hp.2.1
    exact ⟨hn,_,_,Q.legal x p,Q.legal (G.step x a) p,hc',
      hy p hp.1 hp.2.2.1,ht p hp.1 hp.2.2.2⟩


                                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftLaw.Terminal.reconstruct
    (hslots : 4*r ≤ Q.slots.card)
    (hcount : (Fintype.card V:ℝ)*(D.factorial:ℝ)^2*(Fintype.card J:ℝ)^D <
      2 * e396_lift_eta σ D * (Fintype.card A * Fintype.card A * Fintype.card J:ℝ)^D)
    (hwalk : ∀ x ∈ U, 2 * e396_lift_eta σ D * (Fintype.card (E396LiftLabel A J):ℝ)^D ≤
      ((R.good 32 Q U x ∅ D).card:ℝ)) :
    ∃ d : V → Y, (∀ x ∈ U, H.legal x (d x)) ∧ ∀ x ∈ U, ∀ a,
      G.ok x a → G.step x a ∈ U → R.cert 32 Q x [a] → H.edge x a (d x) (d (G.step x a)) := by
  classical
  have hex (x : V) : ∃ y : Y, x ∈ U → H.matches Q x y := by
    by_cases hx : x ∈ U
    · have h := hwalk x hx
      simp only [E396LiftLabel,Fintype.card_prod,Nat.cast_mul,← mul_assoc] at h
      have hh := hcount.trans_le h
      rw [mul_assoc (Fintype.card V:ℝ)] at hh
      have hs : Fintype.card V * (D.factorial^2 * Fintype.card J ^ D) <
          (R.good 32 Q U x ∅ D).card := by exact_mod_cast hh
      obtain ⟨w,hw,v,hv,he,hr⟩ := e396LiftRatio_pair (G := G) x _ hs
      exact ⟨_,fun _ => H.from_pair hw hv he hr⟩
    · exact ⟨H.solve x [] [],fun h => False.elim (hx h)⟩
  choose d hd using hex
  refine ⟨d,fun x hx => (hd x hx).1,fun x hx a ha hy hc => ?_⟩
  exact H.exact_of_matches hslots (hd x hx) (hd _ hy) ha hc


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396LiftLaw.Terminal.satisfies (d : V → Y) (x : V) (a : E396LiftLabel A J) : Prop :=
  H.edge x a (d x) (d (G.step x a))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396LiftLaw.Terminal.lost (U : Finset V) (d : V → Y)
    (x : V) : Finset (E396LiftLabel A J) := by
  classical
  exact univ.filter fun a => G.ok x a ∧ G.step x a ∈ U ∧ ¬H.satisfies d x a

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftLaw.Terminal.recover
    (hslots : 4*r ≤ Q.slots.card)
    (hcount : (Fintype.card V:ℝ)*(D.factorial:ℝ)^2*(Fintype.card J:ℝ)^D <
      2 * e396_lift_eta σ D * (Fintype.card A * Fintype.card A * Fintype.card J:ℝ)^D)
    (hwalk : ∀ x ∈ U, 2 * e396_lift_eta σ D * (Fintype.card (E396LiftLabel A J):ℝ)^D ≤
      ((R.good 32 Q U x ∅ D).card:ℝ))
    (hlost : ∀ x ∈ U, ((R.lost 32 Q U x).card:ℝ) ≤ κ * Fintype.card (E396LiftLabel A J)) :
    ∃ d : V → Y, (∀ x ∈ U, H.legal x (d x)) ∧ ∀ x ∈ U,
      ((H.lost U d x).card:ℝ) ≤ κ * Fintype.card (E396LiftLabel A J) := by
  classical
  obtain ⟨d,hd,he⟩ := H.reconstruct hslots hcount hwalk
  refine ⟨d,hd,fun x hx => le_trans ?_ (hlost x hx)⟩
  apply Nat.cast_le.mpr
  apply card_le_card
  intro a ha
  obtain ⟨_,hok,hy,hn⟩ := mem_filter.mp ha
  exact R.lost_mem.mpr ⟨hok,hy,fun hc => hn (he x hx a hok hy hc)⟩


                      
end

                   
section
open Finset

variable {V A J C : Type} {T B D t s : ℕ} {σ α c ε : ℝ} {cost a b : ℕ → ℕ}
    {G : E396LiftGraph V (E396LiftLabel A J)}
    [DecidableEq A] [Fintype V] [Fintype A] [Fintype J]
    [Nonempty A] [Nonempty J] [DecidableEq J] [DecidableEq V]
    {K : Type} [DecidableEq K] {R : E396LiftLaw G C} {Q : R.Chart}
    {U : Finset V} {z κ : ℝ}

                                                                   
                                                                    
                                                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftLaw.Comparison.propagate (P : R.Comparison K T B cost)
    (H : E396LiftBounds (Fintype.card A) (Fintype.card J) T B D cost a b σ α c ε)
    (n : ℕ) (hn : T * 2^n ≤ D) :
    ∃ (Q : R.Chart) (U : Finset V), R.After Q U T B D (T*2^n) σ c
      (2*((n:ℝ)+1)*ε*Fintype.card V) (ε + 2*((n:ℝ)+1)*ε) := by
  induction n with
  | zero =>
    obtain ⟨Q,U,h⟩ := R.firstStage H
    simpa using h.advance P H le_rfl H.hD
  | succ n ih =>
    have he : T*2^(n+1) = T*2^n + T*2^n := by ring
    rw [he] at hn ⊢
    obtain ⟨Q,U,h⟩ := ih (by omega)
    have ht : T ≤ T*2^n := Nat.le_mul_of_pos_right _ (by positivity)
    obtain ⟨Q',U',h'⟩ := (h.double hn).advance P H (by omega) hn
    refine ⟨Q',U',?_⟩
    rw [Nat.cast_succ, show 2*((n:ℝ)+1+1)*ε*Fintype.card V =
      2*((n:ℝ)+1)*ε*Fintype.card V+2*ε*Fintype.card V by ring,
      show ε+2*((n:ℝ)+1+1)*ε = ε+2*((n:ℝ)+1)*ε+2*ε by ring]
    exact h'


                                                                       
                                                                    
                                                                  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftLaw.Comparison.global {Y : Type} {r : ℕ}
    (P : R.Comparison K T B cost) (L : R.Terminal Y D r)
    (H : E396LiftBounds (Fintype.card A) (Fintype.card J) T B D cost a b σ α c ε)
    (n : ℕ) (hn : T * 2^n = D) (hr : 4*r ≤ B*D)
    (hcount : (Fintype.card V:ℝ)*(D.factorial:ℝ)^2*(Fintype.card J:ℝ)^D <
      2 * e396_lift_eta σ D * (Fintype.card A * Fintype.card A * Fintype.card J:ℝ)^D) :
    ∃ (U : Finset V) (d : V → Y), G.core T c U ∧
      G.budget T c U (2*((n:ℝ)+1)*ε*Fintype.card V) ∧ (∀ x ∈ U, L.legal x (d x)) ∧
      ∀ x ∈ U, ((L.lost U d x).card:ℝ) ≤
        (ε + 2*((n:ℝ)+1)*ε) * Fintype.card (E396LiftLabel A J) := by
  obtain ⟨Q,U,h⟩ := P.propagate H n hn.le
  rw [hn] at h
  have hh : 4*r ≤ Q.slots.card := hr.trans_eq h.slots.symm
  obtain ⟨d,hlegal,hlost⟩ := L.recover hh hcount
    (fun x hx => h.rich U Subset.rfl h.core x hx ∅ (by simp)) h.lost
  exact ⟨U,d,h.core,h.budget,hlegal,hlost⟩
end

                 
section
open Finset

variable {V L : Type} (G : E396LiftGraph V L) (P : V → L → Prop)

                                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396LiftGraph.permits : V → List L → Prop
  | _, [] => True
  | x, a :: w => P x a ∧ E396LiftGraph.permits (G.step x a) w

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.permits_nil (x : V) : G.permits P x [] := trivial

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.permits_cons (x : V) (a : L) (w : List L) :
    G.permits P x (a :: w) ↔ P x a ∧ G.permits P (G.step x a) w := Iff.rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.permits_append (x : V) (u v : List L) :
    G.permits P x (u ++ v) ↔ G.permits P x u ∧ G.permits P (G.finish x u) v := by
  induction u generalizing x with
  | nil => simp only [List.nil_append,G.permits_nil,G.finish_nil,true_and]
  | cons a u ih =>
    rw [List.cons_append,G.permits_cons,G.permits_cons,G.finish_cons,ih]
    simp only [and_assoc]

variable [Fintype L]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396LiftGraph.allowed (U : Finset V) (x : V) (t : ℕ) :
    Finset (Fin t → L) := by
  classical
  exact (G.paths U x t).filter fun w => G.permits P x (List.ofFn w)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396LiftGraph.blocked (U : Finset V) (x : V) : Finset L := by
  classical
  exact univ.filter fun a => G.ok x a ∧ G.step x a ∈ U ∧ ¬P x a

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396LiftGraph.accepted (U : Finset V) (x : V) : Finset L := by
  classical
  exact univ.filter fun a => G.ok x a ∧ G.step x a ∈ U ∧ P x a

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.mem_allowed {U : Finset V} {x : V} {t : ℕ} {w : Fin t → L} :
    w ∈ G.allowed P U x t ↔ G.walk U x (List.ofFn w) ∧ G.permits P x (List.ofFn w) := by
  classical
  simp only [allowed,mem_filter,G.mem_paths]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.mem_blocked {U : Finset V} {x : V} {a : L} :
    a ∈ G.blocked P U x ↔ G.ok x a ∧ G.step x a ∈ U ∧ ¬P x a := by
  classical
  simp only [blocked,mem_filter,mem_univ,true_and]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.mem_accepted {U : Finset V} {x : V} {a : L} :
    a ∈ G.accepted P U x ↔ G.ok x a ∧ G.step x a ∈ U ∧ P x a := by
  classical
  simp only [accepted,mem_filter,mem_univ,true_and]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.allowed_card_zero (U : Finset V) (x : V) :
    (G.allowed P U x 0).card = (G.paths U x 0).card := by
  classical
  congr 1
  ext w
  simp only [G.mem_allowed,G.mem_paths,List.ofFn_zero,G.permits_nil,and_true]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.allowed_card_succ {U : Finset V} {x : V} (hx : x ∈ U) (t : ℕ) :
    (G.allowed P U x (t+1)).card =
      ∑ a ∈ G.accepted P U x, (G.allowed P U (G.step x a) t).card := by
  classical
  let e := Fin.consEquiv (fun _ : Fin (t+1) => L)
  have he (a : L) (w : Fin t → L) :
      (G.walk U x (List.ofFn (e (a,w))) ∧ G.permits P x (List.ofFn (e (a,w)))) ↔
        (G.ok x a ∧ G.step x a ∈ U ∧ P x a) ∧
        (G.walk U (G.step x a) (List.ofFn w) ∧ G.permits P (G.step x a) (List.ofFn w)) := by
    change (G.walk U x (List.ofFn (Fin.cons a w)) ∧ G.permits P x (List.ofFn (Fin.cons a w))) ↔ _
    rw [List.ofFn_cons, G.walk_cons, G.permits_cons]
    exact ⟨fun h => ⟨⟨h.1.2.1,G.walk_start h.1.2.2,h.2.1⟩,h.1.2.2,h.2.2⟩,
      fun h => ⟨⟨hx,h.1.1,h.2.1⟩,h.1.2.2,h.2.2⟩⟩
  unfold allowed paths accepted
  simp only [filter_filter,card_filter]
  rw [← e.sum_comp, Fintype.sum_prod_type, sum_filter]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : G.ok x a ∧ G.step x a ∈ U ∧ P x a
  · simp only [he,ha,true_and,ite_true]
  · simp only [he,ha,false_and,ite_false,sum_const_zero]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.labels_add (U : Finset V) (x : V) (f : L → ℕ) :
    (∑ a ∈ G.labels U x, f a) =
      (∑ a ∈ G.blocked P U x, f a) + ∑ a ∈ G.accepted P U x, f a := by
  classical
  have he : G.labels U x = G.blocked P U x ∪ G.accepted P U x := by
    ext a
    simp only [G.mem_labels,mem_union,G.mem_blocked,G.mem_accepted]
    tauto
  have hd : Disjoint (G.blocked P U x) (G.accepted P U x) :=
    disjoint_left.mpr fun _ hb ha => (G.mem_blocked P |>.mp hb).2.2 (G.mem_accepted P |>.mp ha).2.2
  rw [he,sum_union hd]

variable {U : Finset V} {κ : ℝ}

                                                                       
                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.allowed_loss (hκ : 0 ≤ κ)
    (hP : ∀ x ∈ U, ((G.blocked P U x).card:ℝ) ≤ κ * Fintype.card L)
    (t : ℕ) (x : V) (hx : x ∈ U) :
    ((G.paths U x t).card:ℝ) - (G.allowed P U x t).card ≤
      (t:ℝ) * κ * (Fintype.card L:ℝ)^t := by
  induction t generalizing x with
  | zero => simp [G.allowed_card_zero P]
  | succ t ih =>
    have hb : (∑ a ∈ G.blocked P U x, ((G.paths U (G.step x a) t).card:ℝ)) ≤
        (κ * Fintype.card L) * (Fintype.card L:ℝ)^t := by
      calc
        _ ≤ ∑ _a ∈ G.blocked P U x, (Fintype.card L:ℝ)^t := by
          refine sum_le_sum fun a _ => ?_
          have h := card_le_univ (G.paths U (G.step x a) t)
          rw [Fintype.card_fun,Fintype.card_fin] at h
          exact_mod_cast h
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (hP x hx) (by positivity)
    have ha :
        (∑ a ∈ G.accepted P U x,
          (((G.paths U (G.step x a) t).card:ℝ) - (G.allowed P U (G.step x a) t).card)) ≤
          (Fintype.card L:ℝ) * (t * κ * (Fintype.card L:ℝ)^t) := by
      calc
        _ ≤ ∑ _a ∈ G.accepted P U x, (t:ℝ) * κ * (Fintype.card L:ℝ)^t :=
          sum_le_sum fun a h => ih _ ((G.mem_accepted P).mp h).2.1
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (by positivity)
    rw [G.paths_card_succ hx,G.labels_add P,G.allowed_card_succ P hx,
      Nat.cast_add,Nat.cast_sum,Nat.cast_sum,Nat.cast_sum,add_sub_assoc,← sum_sub_distrib]
    refine le_trans (add_le_add hb ha) ?_
    rw [Nat.cast_succ,pow_succ]
    exact le_of_eq (by ring)

variable {G P} {T : ℕ} {c : ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.core.allowed (h : G.core T c U) (P : V → L → Prop) (hκ : 0 ≤ κ)
    (hP : ∀ x ∈ U, ((G.blocked P U x).card:ℝ) ≤ κ * Fintype.card L) :
    ∀ x ∈ U, (c - (T:ℝ)*κ) * (Fintype.card L:ℝ)^T ≤ (G.allowed P U x T).card := by
  intro x hx
  linarith only [h x hx,G.allowed_loss P hκ hP T x hx]
end

                    
section
open Finset

variable {V A J : Type} (G : E396LiftGraph V (E396LiftLabel A J))
  (P : V → E396LiftLabel A J → Prop) [Fintype A] [Fintype J]

                                                                       
                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396LiftGraph.freshPaths (U : Finset V) (x : V)
    (O : Finset A) (t : ℕ) : Finset (E396LiftWord A J t) := by
  classical
  exact (G.allowed P U x t).filter fun w => e396LiftFresh O (List.ofFn w)

variable {U : Finset V} {x : V} {O : Finset A} {m n : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.mem_freshPaths {w : E396LiftWord A J m} :
    w ∈ G.freshPaths P U x O m ↔
      G.walk U x (List.ofFn w) ∧ G.permits P x (List.ofFn w) ∧
        e396LiftFresh O (List.ofFn w) := by
  classical
  simp only [freshPaths,mem_filter,G.mem_allowed,and_assoc]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.freshPaths_zero (hx : x ∈ U) (O : Finset A) :
    (G.freshPaths P U x O 0).card = 1 := by
  classical
  have he : G.freshPaths P U x O 0 = univ := by
    ext w
    simp only [G.mem_freshPaths,List.ofFn_zero,G.walk_nil,hx,G.permits_nil,
      e396LiftFresh,e396LiftLetters,List.flatMap_nil,List.nodup_nil,List.not_mem_nil,
      false_implies,implies_true,mem_univ,and_true]
  rw [he,card_univ,Fintype.card_fun,Fintype.card_fin,pow_zero]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.freshPaths_append {u : E396LiftWord A J m} {v : E396LiftWord A J n}
    {O' : Finset A} (hu : u ∈ G.freshPaths P U x O m)
    (hv : v ∈ G.freshPaths P U (G.finish x (List.ofFn u)) O' n)
    (ho : ∀ p, p ∈ O ∨ p ∈ e396LiftLetters (List.ofFn u) → p ∈ O') :
    Fin.append u v ∈ G.freshPaths P U x O (m+n) := by
  obtain ⟨hu1,hu2,hu3,hu4⟩ := (G.mem_freshPaths P).mp hu
  obtain ⟨hv1,hv2,hv3,hv4⟩ := (G.mem_freshPaths P).mp hv
  rw [G.mem_freshPaths,e396LiftList_append,G.walk_append,G.permits_append,
    e396LiftFresh,e396LiftLetters_append]
  refine ⟨⟨hu1,hv1⟩,⟨hu2,hv2⟩,List.nodup_append.mpr ⟨hu3,hv3,?_⟩,?_⟩
  · intro p hp q hq he
    exact hv4 q hq (ho _ (Or.inr (he ▸ hp)))
  · intro p hp h
    exact (List.mem_append.mp hp).elim (fun h' => hu4 p h' h)
      (fun h' => hv4 p h' (ho _ (Or.inl h)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.freshPaths_mul {a b : ℝ} (hb : 0 ≤ b)
    (hs : a * (Fintype.card (E396LiftLabel A J):ℝ)^m ≤
      (G.freshPaths P U x O m).card)
    (ht : ∀ y ∈ U, ∀ O' : Finset A, O'.card ≤ O.card + 2*m →
      b * (Fintype.card (E396LiftLabel A J):ℝ)^n ≤
        (G.freshPaths P U y O' n).card) :
    a * b * (Fintype.card (E396LiftLabel A J):ℝ)^(m+n) ≤
      (G.freshPaths P U x O (m+n)).card := by
  classical
  let S := G.freshPaths P U x O m
  let D (u : E396LiftWord A J m) := O ∪ (e396LiftLetters (List.ofFn u)).toFinset
  let W (u : E396LiftWord A J m) := G.freshPaths P U (G.finish x (List.ofFn u)) (D u) n
  have hi : (S.sigma W).card ≤ (G.freshPaths P U x O (m+n)).card := by
    apply card_le_card_of_injOn (fun z => Fin.append z.1 z.2)
    · intro z hz
      obtain ⟨hu,hv⟩ := mem_sigma.mp hz
      exact G.freshPaths_append P hu hv fun _ h => mem_union.mpr (h.imp_right List.mem_toFinset.mpr)
    · intro z _ y _ he
      have hu : z.1 = y.1 := funext fun i => by
        simpa only [Fin.append_left] using congrFun he (Fin.castAdd n i)
      have hv : z.2 = y.2 := funext fun i => by
        simpa only [Fin.append_right] using congrFun he (Fin.natAdd m i)
      exact Sigma.ext hu (heq_of_eq hv)
  have hW (u) (hu : u ∈ S) :
      b * (Fintype.card (E396LiftLabel A J):ℝ)^n ≤ (W u).card := by
    apply ht _ (G.walk_end ((G.mem_freshPaths P).mp hu).1)
    have h := List.toFinset_card_le (e396LiftLetters (List.ofFn u))
    rw [e396LiftLetters_length,List.length_ofFn] at h
    exact (card_union_le _ _).trans (Nat.add_le_add_left h _)
  refine le_trans ?_ (Nat.cast_le.mpr hi)
  rw [card_sigma,Nat.cast_sum,pow_add]
  refine le_trans ?_ (sum_le_sum hW)
  rw [sum_const,nsmul_eq_mul,mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_right hs (by positivity)

                                                                      
                                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.freshPaths_chunks {T : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (m : ℕ) (O : Finset A)
    (h : ∀ O' : Finset A, O'.card + 2*T ≤ O.card + 2*(m*T) →
      ∀ y ∈ U, ρ * (Fintype.card (E396LiftLabel A J):ℝ)^T ≤
        (G.freshPaths P U y O' T).card) :
    ∀ x ∈ U, ρ^m * (Fintype.card (E396LiftLabel A J):ℝ)^(m*T) ≤
      (G.freshPaths P U x O (m*T)).card := by
  induction m generalizing O with
  | zero =>
    intro x hx
    rw [Nat.zero_mul,pow_zero,pow_zero,mul_one,G.freshPaths_zero P hx,Nat.cast_one]
  | succ m ih =>
    intro x hx
    have he : m.succ*T = T + m*T := by rw [Nat.succ_mul,add_comm]
    rw [he] at h
    rw [he,pow_succ']
    refine G.freshPaths_mul P (pow_nonneg hρ m) (h O (by omega) x hx) ?_
    intro y hy O' ho'
    exact ih O' (fun O'' ho'' => h O'' (by omega)) y hy
end

                
section
open Finset

variable {V A J : Type} {G : E396LiftGraph V (E396LiftLabel A J)}
  [Fintype A] [Fintype J] [Nonempty A] [Nonempty J]
  {U : Finset V} {T : ℕ} {c κ ρ : ℝ}

                                                                     
                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.core.fresh_chunk (h : G.core T c U)
    (P : V → E396LiftLabel A J → Prop) (hκ : 0 ≤ κ)
    (hP : ∀ x ∈ U, ((G.blocked P U x).card:ℝ) ≤ κ * Fintype.card (E396LiftLabel A J))
    (O : Finset A)
    (hO : 2*(T:ℝ)*(O.card + 2*(T:ℝ)) ≤ (c - (T:ℝ)*κ - ρ)*(Fintype.card A:ℝ)) :
    ∀ x ∈ U, ρ * (Fintype.card (E396LiftLabel A J):ℝ)^T ≤
      (G.freshPaths P U x O T).card := by
  classical
  intro x hx
  let B := univ.filter fun w : E396LiftWord A J T => ¬e396LiftFresh O (List.ofFn w)
  have hc : (G.allowed P U x T).card ≤ (G.freshPaths P U x O T).card + B.card := by
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro w hw
    by_cases hf : e396LiftFresh O (List.ofFn w)
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hw,hf⟩))
    exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _,hf⟩))
  have hb : (B.card:ℝ) ≤
      (c - (T:ℝ)*κ - ρ) * (Fintype.card (E396LiftLabel A J):ℝ)^T := by
    refine le_trans (e396_lift_collision (J := J) T O) ((div_le_iff₀ (by positivity)).mpr ?_)
    rw [mul_right_comm _ _ (Fintype.card A:ℝ)]
    exact mul_le_mul_of_nonneg_right hO (by positivity)
  have hc' := Nat.cast_le (α := ℝ) |>.mpr hc
  rw [Nat.cast_add] at hc'
  linarith only [hc',hb,h.allowed P hκ hP x hx]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.core.fresh_chunks (h : G.core T c U)
    (P : V → E396LiftLabel A J → Prop) (hκ : 0 ≤ κ)
    (hP : ∀ x ∈ U, ((G.blocked P U x).card:ℝ) ≤ κ * Fintype.card (E396LiftLabel A J))
    (hρ : 0 ≤ ρ) (m : ℕ) (O : Finset A)
    (hO : 2*(T:ℝ)*(O.card + 2*((m*T:ℕ):ℝ)) ≤
      (c - (T:ℝ)*κ - ρ)*(Fintype.card A:ℝ)) :
    ∀ x ∈ U, ρ^m * (Fintype.card (E396LiftLabel A J):ℝ)^(m*T) ≤
      (G.freshPaths P U x O (m*T)).card := by
  apply G.freshPaths_chunks P hρ
  intro O' ho'
  apply h.fresh_chunk P hκ hP O'
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hO
  exact_mod_cast ho'

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.core.fresh_exp (h : G.core T c U)
    (P : V → E396LiftLabel A J → Prop) (hκ : 0 ≤ κ)
    (hP : ∀ x ∈ U, ((G.blocked P U x).card:ℝ) ≤ κ * Fintype.card (E396LiftLabel A J))
    (σ : ℝ) (m : ℕ) (O : Finset A)
    (hO : 2*(T:ℝ)*(O.card + 2*((m*T:ℕ):ℝ)) ≤
      (c - (T:ℝ)*κ - e396_lift_eta σ T)*(Fintype.card A:ℝ)) :
    ∀ x ∈ U, e396_lift_eta σ (m*T) * (Fintype.card (E396LiftLabel A J):ℝ)^(m*T) ≤
      (G.freshPaths P U x O (m*T)).card := by
  have he : e396_lift_eta σ (m*T) = e396_lift_eta σ T ^ m := by
    unfold e396_lift_eta
    rw [Nat.cast_mul,← Real.exp_nat_mul]
    congr 1
    ring
  rw [he]
  exact h.fresh_chunks P hκ hP (Real.exp_pos _).le m O hO

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.core.fresh_divisible (h : G.core T c U)
    (P : V → E396LiftLabel A J → Prop) (hκ : 0 ≤ κ)
    (hP : ∀ x ∈ U, ((G.blocked P U x).card:ℝ) ≤ κ * Fintype.card (E396LiftLabel A J))
    (σ : ℝ) {t : ℕ} (ht : T ∣ t) (O : Finset A)
    (hO : 2*(T:ℝ)*(O.card + 2*(t:ℝ)) ≤
      (c - (T:ℝ)*κ - e396_lift_eta σ T)*(Fintype.card A:ℝ)) :
    ∀ x ∈ U, e396_lift_eta σ t * (Fintype.card (E396LiftLabel A J):ℝ)^t ≤
      (G.freshPaths P U x O t).card := by
  obtain ⟨m,rfl⟩ := ht
  rw [Nat.mul_comm T m] at hO ⊢
  exact h.fresh_exp P hκ hP σ m O hO
end

                    
section
open Finset

variable {V L : Type} (G : E396LiftGraph V L) (P : V → L → Prop)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396LiftGraph.turn (e : V × L) : V × L := (G.step e.1 e.2,G.rev e.2)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.turn_turn {x : V} {a : L} (h : G.ok x a) :
    G.turn (G.turn (x,a)) = (x,a) :=
  Prod.ext (G.back x a h).2 (G.invol a)

                                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396LiftGraph.guarded (O : V → Finset L) (x : V) (a : L) : Prop :=
  P x a ∧ a ∉ O x ∧ G.rev a ∉ O (G.step x a)

variable [Fintype L]

                                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396LiftGraph.kept (U : Finset V) : Finset (V × L) := by
  classical
  exact (U ×ˢ univ).filter fun z => z.2 ∈ G.accepted P U z.1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.mem_kept {x : V} {a : L} {U : Finset V} :
    (x,a) ∈ G.kept P U ↔ x ∈ U ∧ G.ok x a ∧ G.step x a ∈ U ∧ P x a := by
  classical
  simp only [kept,mem_filter,mem_product,mem_univ,and_true,G.mem_accepted]

open scoped Classical in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_source_card (U : Finset V) (O : V → Finset L) :
    ((U ×ˢ univ).filter fun z => z.2 ∈ O z.1).card = ∑ x ∈ U, (O x).card := by
  rw [card_filter,sum_product]
  refine sum_congr rfl fun x _ => ?_
  simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.kept_card (U : Finset V) :
    (G.kept P U).card = ∑ x ∈ U, (G.accepted P U x).card :=
  e396_lift_source_card U (G.accepted P U)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.kept_add (U : Finset V) :
    ((G.kept P U).card:ℝ) + (∑ x ∈ U, ((G.blocked P U x).card:ℝ)) =
      ∑ x ∈ U, ((G.labels U x).card:ℝ) := by
  rw [G.kept_card,Nat.cast_sum,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have h : (G.labels U x).card = (G.blocked P U x).card + (G.accepted P U x).card := by
    simpa using G.labels_add P U x (fun _ => 1)
  rw [h,Nat.cast_add,add_comm]

                                                                     
                                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.guard_loss (U : Finset V) (O : V → Finset L) :
    ((G.kept P U).card:ℝ) - (G.kept (G.guarded P O) U).card ≤
      2 * ∑ x ∈ U, ((O x).card:ℝ) := by
  classical
  let D := (U ×ˢ univ).filter fun z => z.2 ∈ O z.1
  have hd : D.card = ∑ x ∈ U, (O x).card := e396_lift_source_card U O
  have hs : G.kept P U ⊆ G.kept (G.guarded P O) U ∪ (D ∪ D.image G.turn) := by
    rintro ⟨x,a⟩ h
    obtain ⟨hx,hok,hy,hp⟩ := (G.mem_kept P).mp h
    rw [mem_union,mem_union]
    by_cases h₁ : a ∈ O x
    · exact Or.inr (Or.inl (mem_filter.mpr ⟨mem_product.mpr ⟨hx,mem_univ _⟩,h₁⟩))
    by_cases h₂ : G.rev a ∈ O (G.step x a)
    · exact Or.inr (Or.inr (mem_image.mpr ⟨G.turn (x,a),
        mem_filter.mpr ⟨mem_product.mpr ⟨hy,mem_univ _⟩,h₂⟩,G.turn_turn hok⟩))
    exact Or.inl ((G.mem_kept _).mpr ⟨hx,hok,hy,hp,h₁,h₂⟩)
  have hc : (G.kept P U).card ≤ (G.kept (G.guarded P O) U).card + (D.card + D.card) :=
    (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add (le_refl _)
      ((card_union_le _ _).trans (Nat.add_le_add (le_refl _) card_image_le))))
  rw [hd] at hc
  have hh := Nat.cast_le (α := ℝ) |>.mpr hc
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_sum] at hh
  linarith only [hh]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_exclusion_total [Fintype V] {U : Finset V} {O : V → Finset L}
    {η : ℝ} (hη : 0 ≤ η) (hO : ∀ x ∈ U, ((O x).card:ℝ) ≤ η * Fintype.card L) :
    (∑ x ∈ U, ((O x).card:ℝ)) ≤ η * Fintype.card V * Fintype.card L := by
  refine le_trans (sum_le_sum hO) ?_
  rw [sum_const,nsmul_eq_mul,mul_assoc η,mul_left_comm η]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (by positivity)

variable {G P} [Fintype V] [Nonempty L] {U : Finset V} {T : ℕ} {c z κ η : ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.budget.kept_loss (hb : G.budget T c U z) (hc : 0 ≤ c) (hT : 0 < T)
    (P : V → L → Prop) (hκ : 0 ≤ κ)
    (hP : ∀ x ∈ U, ((G.blocked P U x).card:ℝ) ≤ κ * Fintype.card L) :
    (Fintype.card V:ℝ) * Fintype.card L - (G.kept P U).card ≤
      (2*(T:ℝ)*G.missing + (2*(T:ℝ)+1)*(c*(Fintype.card V:ℝ)+z) +
        κ * Fintype.card V) * Fintype.card L := by
  linarith only [hb.edge_card_loss hc hT,G.kept_add P U,e396_lift_exclusion_total hκ hP]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.budget.guarded_loss (hb : G.budget T c U z) (hc : 0 ≤ c) (hT : 0 < T)
    (P : V → L → Prop) (hκ : 0 ≤ κ)
    (hP : ∀ x ∈ U, ((G.blocked P U x).card:ℝ) ≤ κ * Fintype.card L)
    (O : V → Finset L) (hη : 0 ≤ η)
    (hO : ∀ x ∈ U, ((O x).card:ℝ) ≤ η * Fintype.card L) :
    (Fintype.card V:ℝ) * Fintype.card L - (G.kept (G.guarded P O) U).card ≤
      (2*(T:ℝ)*G.missing + (2*(T:ℝ)+1)*(c*(Fintype.card V:ℝ)+z) +
        (κ + 2*η) * Fintype.card V) * Fintype.card L := by
  linarith only [hb.kept_loss hc hT P hκ hP,G.guard_loss P U O,e396_lift_exclusion_total hη hO]
end

                 
section
open Finset

variable {V A J C : Type} {T B D t s : ℕ} {σ α c ε : ℝ} {cost a b : ℕ → ℕ}
    {G : E396LiftGraph V (E396LiftLabel A J)}
    [DecidableEq A] [Fintype V] [Fintype A] [Fintype J]
    [Nonempty A] [Nonempty J] [DecidableEq J] [DecidableEq V]
    {K : Type} [DecidableEq K] {R : E396LiftLaw G C} {Q : R.Chart}
    {U : Finset V} {z κ : ℝ}
    {δ η : ℝ} {Y : Type} {r n Z : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_small_loss (T : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    let c := δ/(4*T+2)
    ∃ η : ℝ, 0 < η ∧ 2*T*η + (2*T+1)*(c+η) + (η+2*η) ≤ δ ∧ (T:ℝ)*η ≤ c/4 := by
  intro c
  have hc : 0 < c := by unfold c; positivity
  let η := min (δ/(8*T+8)) (c/(4*T+4))
  have hη : 0 < η := by unfold η; positivity
  have he : c * (4*T+2) = δ := div_mul_cancel₀ _ (by positivity)
  have he' : η * (8*T+8) ≤ δ :=
    (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have he'' : η * (4*T+4) ≤ c :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  exact ⟨η,hη,by linarith,by linarith⟩

                                                                        
                                                                  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396LiftLaw.Terminal.Fit (L : R.Terminal Y D r) (Z T : ℕ)
    (σ η δ : ℝ) (U : Finset V) (d : V → Y) : Prop where
  legal : ∀ x ∈ U, L.legal x (d x)
  vertex : (Fintype.card V:ℝ) - U.card ≤ δ * Fintype.card V
  edge : ∀ (O : V → Finset (E396LiftLabel A J)),
    (∀ x ∈ U, ((O x).card:ℝ) ≤ η * Fintype.card (E396LiftLabel A J)) →
    (Fintype.card V:ℝ)*Fintype.card (E396LiftLabel A J) -
      (G.kept (G.guarded (L.satisfies d) O) U).card ≤
        δ * Fintype.card V * Fintype.card (E396LiftLabel A J)
  paths : ∀ t : ℕ, T ∣ t → t ≤ Z^2 → ∀ O : Finset A, O.card ≤ Z^2 →
    ∀ x ∈ U, e396_lift_eta σ t * (Fintype.card (E396LiftLabel A J):ℝ)^t ≤
      (G.freshPaths (L.satisfies d) U x O t).card

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftLaw.Terminal.fit_of_global (L : R.Terminal Y D r)
    (H : E396LiftBounds (Fintype.card A) (Fintype.card J) T B D cost a b σ α c ε)
    (hη : 0 < η) (hcut : 2*T*η + (2*T+1)*(c+η) + (η+2*η) ≤ δ)
    (hl : (T:ℝ)*η ≤ c/4)
    (hZ : 12*(T:ℝ)*(Z:ℝ)^2 ≤ c*Fintype.card A)
    (hG : G.missing ≤ η * Fintype.card V)
    (d : V → Y) (hd : ∀ x ∈ U, L.legal x (d x))
    (hcore : G.core T c U) (hz : G.budget T c U (η*Fintype.card V))
    (he : ∀ x ∈ U, ((G.blocked (L.satisfies d) U x).card:ℝ) ≤
      η * Fintype.card (E396LiftLabel A J)) :
    L.Fit Z T σ η δ U d := by
  have hc : 2*(T:ℝ)*G.missing +
      (2*T+1)*(c*Fintype.card V+η*Fintype.card V) + (η+2*η)*Fintype.card V ≤
      δ*Fintype.card V := by
    linarith only [mul_le_mul_of_nonneg_right hcut
      (Nat.cast_nonneg (α:=ℝ) (Fintype.card V)),
      mul_le_mul_of_nonneg_left hG (by positivity : 0 ≤ 2*(T:ℝ))]
  refine ⟨hd,?_,?_,?_⟩
  · exact (hz.card_loss H.hc.le).trans ((le_add_of_nonneg_right (by positivity)).trans hc)
  · intro O hO
    exact (hz.guarded_loss H.hc.le H.hT _ hη.le he O hη.le hO).trans
      (mul_le_mul_of_nonneg_right hc (by positivity))
  · intro t ht htZ O hO
    apply hcore.fresh_divisible _ hη.le he σ ht O
    have hu : (O.card:ℝ) + 2*t ≤ 3*(Z:ℝ)^2 := by
      exact_mod_cast (show O.card + 2*t ≤ 3*Z^2 by omega)
    have hv : c/2 ≤ c - (T:ℝ)*η - e396_lift_eta σ T := by
      linarith only [hl,H.chunk,H.hc]
    apply le_trans _ (mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg _))
    linarith only [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2*(T:ℝ)), hZ]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftLaw.Comparison.fit (P : R.Comparison K T B cost)
    (L : R.Terminal Y D r)
    (H : E396LiftBounds (Fintype.card A) (Fintype.card J) T B D cost a b σ α c ε)
    (hn : T * 2^n = D) (hr : 4*r ≤ B*D)
    (hcount : (Fintype.card V:ℝ)*(D.factorial:ℝ)^2*(Fintype.card J:ℝ)^D <
      2 * e396_lift_eta σ D * (Fintype.card A * Fintype.card A * Fintype.card J:ℝ)^D)
    (hη : 0 < η) (hcut : 2*T*η + (2*T+1)*(c+η) + (η+2*η) ≤ δ)
    (hl : (T:ℝ)*η ≤ c/4)
    (hZ : 12*(T:ℝ)*(Z:ℝ)^2 ≤ c*Fintype.card A)
    (hε : 3*((n:ℝ)+1)*ε ≤ η)
    (hG : G.missing ≤ η * Fintype.card V) :
    ∃ (U : Finset V) (d : V → Y), L.Fit Z T σ η δ U d := by
  obtain ⟨U,d,hcore,hz,hd,he⟩ := P.global L H n hn hr hcount
  have he' : ε + 2*((n:ℝ)+1)*ε ≤ η := by
    linarith only [hε,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) H.hε.le]
  refine ⟨U,d,L.fit_of_global H hη hcut hl hZ hG d hd hcore (hz.mono ?_) ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith only [he',H.hε]) (by positivity)
  · exact fun x hx => (he x hx).trans (mul_le_mul_of_nonneg_right he' (by positivity))
end

             
section
open Filter Finset Topology

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_lift_a (t : ℕ) := t/10000

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_lift_b (t : ℕ) := t/128

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_lift_eps (Z : ℕ) : ℝ := ((Z:ℝ)^3)⁻¹

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_slot_bound {α : ℝ} (hα : α ≤ 1/100000000) {t : ℕ} (ht : 10000 ≤ t) :
    64 * (2*α*t*((e396_lift_a t:ℝ)+t) + (e396_lift_b t:ℝ)*e396_lift_a t) ≤
      (t:ℝ)*e396_lift_a t := by
  let a := e396_lift_a t
  let b := e396_lift_b t
  have ha : t ≤ 20000*a := by unfold a e396_lift_a; omega
  have hb : 128*b ≤ t := by unfold b e396_lift_b; omega
  have ha' : (t:ℝ) ≤ 20000*a := by exact_mod_cast ha
  have hb' : (128:ℝ)*b ≤ t := by exact_mod_cast hb
  have h₁ : 256 * α * ((a:ℝ)+t) ≤ a := by
    have := mul_le_mul_of_nonneg_right hα (by positivity : 0 ≤ (a:ℝ)+t)
    linarith
  have h₂ := mul_le_mul_of_nonneg_right hb' (Nat.cast_nonneg a)
  have h₃ := mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg t)
  change 64 * (2*α*t*((a:ℝ)+t) + (b:ℝ)*a) ≤ (t:ℝ)*a
  linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_record_bound {t M Z C : ℕ} (ht : 10000 ≤ t)
    (hM : 1 ≤ M) (hz : Z^(14*2048) ≤ M) (hc : C^2048 ≤ M^t) :
    C * (Z^14)^t * M^(3*e396_lift_a t) ≤ M^(e396_lift_b t) := by
  have h : t+t+(3*e396_lift_a t)*2048 ≤ e396_lift_b t * 2048 := by
    unfold e396_lift_a e396_lift_b
    omega
  apply le_of_pow_le_pow_left₀ (by decide : (2048:ℕ) ≠ 0) (Nat.zero_le _)
  rw [mul_pow,mul_pow,← pow_mul (Z^14) t 2048,mul_comm t 2048,pow_mul (Z^14),
    ← pow_mul Z 14,← pow_mul M (3*_),← pow_mul M (e396_lift_b t)]
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul hc (Nat.pow_le_pow_left hz t))).trans ?_
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right hM h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_numeric_scarce_rewrite {M J : ℝ} (hm : 0 < M) (hj : 0 < J)
    (B C E Z : ℝ) {a b t : ℕ} (hb : b ≤ t) :
    12*B*((M^t)⁻¹*(E*M^t/(M*M*J)^t)^2*
      (C*2^t*(M*J)^(2*t)*M^(3*a)*(t:ℝ)^b*M^(t-b))) * M^b * E * Z^6 =
      12*B*Z^6*C*2^t*E^3*M^(3*a)*(t:ℝ)^b := by
  rw [mul_comm 2 t,pow_mul (M*J),show M*M*J = M*(M*J) by ring,mul_pow M]
  have hM : M^(t-b) * M^b = M^t := by rw [← pow_add, Nat.sub_add_cancel hb]
  rw [div_pow]
  field_simp
  ring_nf
  rw [← hM]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_numeric_scarce_power {Z C M : ℝ} (hZ : 12 ≤ Z) (hc : 0 ≤ C) (hm : 0 ≤ M)
    {t a b : ℕ} (ht : 0 < t) (ht' : (t:ℝ) ≤ Z^2) (hb : b ≤ t)
    {σ : ℝ} (he : 2*Real.exp (3*σ) ≤ Z) :
    12*Z^4*Z^6*C*2^t*Real.exp (σ*t)^3*M^(3*a)*(t:ℝ)^b ≤
      C*(Z^14)^t*M^(3*a) := by
  have hz : 1 ≤ Z := by linarith
  have h₁ : 12*Z^4*Z^6 ≤ (Z^11)^t := by
    refine le_trans ?_ (le_self_pow₀ (one_le_pow₀ hz) ht.ne')
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hZ
      (by positivity : 0 ≤ Z^4)) (by positivity : 0 ≤ Z^6)).trans_eq (by ring)
  have h₂ : (t:ℝ)^b ≤ (Z^2)^t :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) ht' b).trans (pow_le_pow_right₀ (one_le_pow₀ hz) hb)
  have h₃ : Real.exp (σ*t)^3 = Real.exp (3*σ)^t := by
    rw [← Real.exp_nat_mul,← Real.exp_nat_mul]
    push_cast
    congr 1
    ring
  rw [h₃]
  calc
    _ = C*(12*Z^4*Z^6)*(2*Real.exp (3*σ))^t*(t:ℝ)^b*M^(3*a) := by rw [mul_pow]; ring
    _ ≤ C*(Z^11)^t*Z^t*(Z^2)^t*M^(3*a) := by gcongr
    _ = _ := by
      rw [mul_assoc C, mul_assoc C,← mul_pow,← mul_pow,show Z^11*Z*Z^2 = Z^14 by ring]


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_numeric_scarce {Z C M J t : ℕ} (hZ : 12 ≤ Z) (hm : 0 < M) (hj : 0 < J)
    (ht : 10000 ≤ t) (ht' : t ≤ Z^2) {σ : ℝ} (he : 2*Real.exp (3*σ) ≤ Z)
    (hz : Z^(14*2048) ≤ M) (hc : C^2048 ≤ M^t) :
    12*((Z^4:ℕ):ℝ)*(((M:ℝ)^t)⁻¹*(Real.exp (σ*t)*(M:ℝ)^t/(M*M*J:ℝ)^t)^2*
      (C*2^t*(M*J:ℝ)^(2*t)*(M:ℝ)^(3*e396_lift_a t)*(t:ℝ)^(e396_lift_b t)*
        (M:ℝ)^(t-e396_lift_b t))) ≤ (e396_lift_eps Z)^2*e396_lift_eta σ t := by
  have hb : e396_lift_b t ≤ t := Nat.div_le_self _ _
  have hZ' : (12:ℝ) ≤ Z := by exact_mod_cast hZ
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (M:ℝ)^e396_lift_b t)
  apply le_of_mul_le_mul_right _ (Real.exp_pos (σ*t))
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (Z:ℝ)^6)
  have h₁ := e396_lift_numeric_scarce_rewrite (by positivity : 0 < (M:ℝ)) (by positivity : 0 < (J:ℝ))
    ((Z:ℝ)^4) (C:ℝ) (Real.exp (σ*t)) (Z:ℝ) (a:=e396_lift_a t) hb
  have h₂ := e396_lift_numeric_scarce_power hZ' (Nat.cast_nonneg C) (Nat.cast_nonneg M)
    (by omega : 0 < t) (by exact_mod_cast ht') hb (a:=e396_lift_a t) he
  have h₃ : (C:ℝ)*((Z:ℝ)^14)^t*(M:ℝ)^(3*e396_lift_a t) ≤ (M:ℝ)^(e396_lift_b t) :=
    by exact_mod_cast e396_lift_record_bound ht hm hz hc
  rw [Nat.cast_pow,h₁]
  refine (h₂.trans h₃).trans_eq ?_
  rw [e396_lift_eps,e396_lift_eta,neg_mul,Real.exp_neg]
  field_simp


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_forbidden {Z D T M : ℕ} (hZ : 2 ≤ Z) (ht : T ≤ D) (hd : D ≤ Z^2)
    (hM : Z^9 ≤ M) {c : ℝ} (hc : 0 < c) (hc' : 72 ≤ c*Z) :
    2*(T:ℝ)*(e396_lift_F (Z^4) D T + 2*(T:ℝ)) ≤ c*M/2 := by
  have hz : 1 ≤ Z := by omega
  have hf : e396_lift_F (Z^4) D T ≤ 16*Z^6 := by
    calc
      _ ≤ 4*(Z^4 + Z^4)*(2*Z^2) := by
        unfold e396_lift_F
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _
          (Nat.add_le_add_left (one_le_pow₀ hz) _)) (by omega)
      _ = _ := by ring
  have he : 2*T*(e396_lift_F (Z^4) D T + 2*T) ≤ 36*Z^8 := by
    have hh : T ≤ Z^6 := (ht.trans hd).trans (Nat.pow_le_pow_right hz (by decide))
    calc
      _ ≤ 2*Z^2*(16*Z^6 + 2*Z^6) := by gcongr; exact ht.trans hd
      _ = _ := by ring
  have he' : 2*(T:ℝ)*(e396_lift_F (Z^4) D T + 2*(T:ℝ)) ≤ 36*(Z:ℝ)^8 :=
    by exact_mod_cast he
  refine he'.trans ?_
  have h₁ := mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ (Z:ℝ)^8)
  have h₂ := mul_le_mul_of_nonneg_left (by exact_mod_cast hM : (Z:ℝ)^9 ≤ M) hc.le
  linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_collisions {Z t M : ℕ} (hZ : 16 < Z) (ht : t ≤ Z^2)
    (hM : Z^13 ≤ M) :
    8*Z^4*t*(Z^4*t+Z^4*t) < M := by
  calc
    _ ≤ 8*Z^4*Z^2*(Z^4*Z^2+Z^4*Z^2) := by gcongr
    _ = 16*Z^12 := by ring
    _ < Z*Z^12 := mul_lt_mul_of_pos_right hZ (by positivity)
    _ = Z^13 := by ring
    _ ≤ _ := hM

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_deletion {Z t M : ℕ} (hZ : 2 ≤ Z) (ht : t ≤ Z^2)
    (hM : Z^10 ≤ M) :
    2*((Z^4:ℕ):ℝ)*t ≤ e396_lift_eps Z*M := by
  rw [e396_lift_eps,le_inv_mul_iff₀ (by positivity)]
  have he : Z^3*(2*Z^4*t) ≤ M := by
    calc
      _ ≤ Z^3*(Z*Z^4*Z^2) := by gcongr
      _ = Z^10 := by ring
      _ ≤ _ := hM
  exact_mod_cast he


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_pow_lower {Z K M : ℕ} (hz : 0 < Z) (hm : Z^K ≤ M) (k : ℕ) (hk : k ≤ K) :
    Z^k ≤ M := (Nat.pow_le_pow_right hz hk).trans hm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_numeric {Z D M J T : ℕ} {σ α c : ℝ} {C : ℕ → ℕ}
    (hZ : 16 < Z) (hD : T ≤ D) (hd : D ≤ Z^2) (hT : 10000 ≤ T)
    (hj : 0 < J) (hσ : 0 < σ) (hα : 0 < α) (hc : 0 < c)
    (hc' : 72 ≤ c*Z) (hα' : α ≤ 1/100000000) (hαZ : 64 ≤ α^2*Z)
    (he : 2*Real.exp (3*σ) ≤ Z)
    (hchunk : 4*e396_lift_eta σ T ≤ c/2) (hcoupling : 4*Real.sqrt (2*σ) ≤ α)
    (hm : Z^(14*2048) ≤ M) (hC : ∀ t, T ≤ t → t ≤ D → (C t)^2048 ≤ M^t) :
    E396LiftBounds M J T (Z^4) D C e396_lift_a e396_lift_b σ α c (e396_lift_eps Z) := by
  have hz : 2 ≤ Z := by omega
  have hz' : 0 < Z := by omega
  have hm' : 0 < M := lt_of_lt_of_le (by positivity) hm
  have hmk := e396_lift_pow_lower hz' hm
  refine ⟨hm',hj,by omega,by positivity,hD,hσ,hα,hc,?_,?_,hchunk,
    e396_lift_forbidden hz hD hd (hmk 9 (by decide)) hc hc',hcoupling,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold e396_lift_eps
    positivity
  · rw [e396_lift_eps,← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      ((by exact_mod_cast hz : (2:ℝ) ≤ Z).trans (le_self_pow₀ (by exact_mod_cast (show 1 ≤ Z by omega)) (by decide)))
  · rw [e396_lift_eps,Nat.cast_pow]
    exact hαZ.trans_eq (by field_simp)
  · intro t ht _
    unfold e396_lift_a
    omega
  · intro t ht _
    unfold e396_lift_b
    omega
  · intro t ht _
    exact e396_lift_slot_bound hα' (hT.trans ht)
  · intro t _ ht
    exact e396_lift_collisions hZ (ht.trans hd) (hmk 13 (by decide))
  · intro t _ ht
    exact e396_lift_deletion hz (ht.trans hd) (hmk 10 (by decide))
  · intro t ht ht'
    exact e396_lift_numeric_scarce (by omega) hm' hj (hT.trans ht) (ht'.trans hd) he hm (hC t ht ht')


                                                                    
                                               
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_terminal {V Z X D M P J : ℕ} {σ : ℝ} (hv : V ≤ X^2)
    (hx : X^2 ≤ P^D) (hd : D ≤ Z^2) (hp : P ≤ M*Z^10) (he : Real.exp σ ≤ Z)
    (hm : Z^15 ≤ M) (hM : 0 < M) (hJ : 0 < J) :
    (V:ℝ)*(D.factorial:ℝ)^2*(J:ℝ)^D < 2*e396_lift_eta σ D*(M*M*J:ℝ)^D := by
  have he₁ : P*D^2*Z ≤ M*M := by
    calc
      _ ≤ M*Z^10*(Z^2)^2*Z := by gcongr
      _ = M*Z^15 := by ring
      _ ≤ M*M := Nat.mul_le_mul_left _ hm
  have hh : V*D.factorial^2*Z^D ≤ (M*M)^D := by
    refine le_trans ?_ (Nat.pow_le_pow_left he₁ D)
    rw [mul_pow,mul_pow,← pow_mul D 2,mul_comm 2 D,pow_mul D]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (hv.trans hx)
      (Nat.pow_le_pow_left (Nat.factorial_le_pow D) _))
  have hh' : (V:ℝ)*(D.factorial:ℝ)^2*(Z:ℝ)^D ≤ ((M:ℝ)*M)^D := by exact_mod_cast hh
  have he' : Real.exp (σ*D) ≤ (Z:ℝ)^D := by
    rw [mul_comm,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le he _
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ Real.exp (σ*D))
  rw [e396_lift_eta,neg_mul,Real.exp_neg,mul_pow ((M:ℝ)*M)]
  calc
    _ ≤ ((M:ℝ)*M)^D*(J:ℝ)^D := by
      rw [mul_right_comm _ ((J:ℝ)^D)]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left he' (by positivity)).trans hh') (by positivity)
    _ < 2*(((M:ℝ)*M)^D*(J:ℝ)^D) := by
      exact lt_mul_of_one_lt_left (by positivity) (by norm_num)
    _ = _ := by field_simp
end
