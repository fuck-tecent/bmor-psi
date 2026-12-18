import Conjectures.Erdos.P389.Part028


             
section
open Finset Function Filter Topology
open scoped BigOperators Classical

section

                                                                    
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_grid_nodes (A H : ℕ) := range (A/H)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_grid_pitch (A H : ℕ) : ℝ := Real.log 2 / ((A/H:ℕ):ℝ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_grid_node (A H : ℕ) (i : ℕ) : ℝ :=
  A * Real.exp ((i:ℝ) * e396_grid_pitch A H)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_grid_near (A H i : ℕ) : Finset ℕ :=
  (Ico A (A*2)).filter (fun n => |(n:ℝ) - e396_grid_node A H i| ≤ (H:ℝ)^2)

variable {A H i j n : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_num (hH : 0 < H) (hA : H ≤ A) : 0 < A/H ∧ A ≤ 2*(A/H)*H := by
  have ht := Nat.div_pos hA hH
  refine ⟨ht,(Nat.lt_mul_div_succ A hH).le.trans ?_⟩
  rw [mul_comm H]
  exact Nat.mul_le_mul_right _ (by omega)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_pitch_bound (hH : 0 < H) (hA : H ≤ A) :
    0 < e396_grid_pitch A H ∧
    (H:ℝ)/2 ≤ A * e396_grid_pitch A H ∧ A * e396_grid_pitch A H ≤ 2 * H := by
  obtain ⟨hn,ha⟩ := e396_grid_num hH hA
  have hb : (0:ℝ) < ((A/H:ℕ):ℝ) := by exact_mod_cast hn
  have h₁ : ((A/H:ℕ):ℝ)*H ≤ A := by exact_mod_cast Nat.div_mul_le_self A H
  have h₂ : (A:ℝ) ≤ 2*((A/H:ℕ):ℝ)*H := by exact_mod_cast ha
  have hl : 1/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hu : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  unfold e396_grid_pitch
  rw [← mul_div_assoc]
  refine ⟨div_pos (by linarith) hb,(le_div_iff₀ hb).mpr ?_,(div_le_iff₀ hb).mpr ?_⟩
  · have := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) A)
    linarith
  · have := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) A)
    linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_node_range (hH : 0 < H) (hA : H ≤ A) (hi : i ≤ A/H) :
    (A:ℝ) ≤ e396_grid_node A H i ∧ e396_grid_node A H i ≤ 2*A := by
  have h := (e396_grid_pitch_bound hH hA).1
  unfold e396_grid_node
  have hh : (i:ℝ) * e396_grid_pitch A H ≤ Real.log 2 := by
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) h.le).trans_eq ?_
    unfold e396_grid_pitch
    exact mul_div_cancel₀ _ (by exact_mod_cast (e396_grid_num hH hA).1.ne')
  constructor
  · exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr (by positivity))
  · rw [mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr hh).trans_eq
      (Real.exp_log (by norm_num))) (by positivity)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_node_diff (hH : 0 < H) (hA : H ≤ A) (hi : i ≤ j) (hj : j ≤ A/H) :
    ((j:ℝ)-i) * H / 2 ≤ e396_grid_node A H j - e396_grid_node A H i ∧
    e396_grid_node A H j - e396_grid_node A H i ≤ ((j:ℝ)-i) * (4*H) := by
  let s := e396_grid_pitch A H
  let D := ((j:ℝ)-i)*s
  have hs := e396_grid_pitch_bound hH hA
  have h₀ : 0 ≤ (j:ℝ)-i := sub_nonneg.mpr (Nat.cast_le.mpr hi)
  have hd : 0 ≤ D := mul_nonneg h₀ hs.1.le
  let x := e396_grid_node A H i
  let y := e396_grid_node A H j
  have hx : (A:ℝ) ≤ x := (e396_grid_node_range hH hA (hi.trans hj)).1
  have hy : y ≤ 2*A := (e396_grid_node_range hH hA hj).2
  have e : y = x * Real.exp D := by
    unfold x y e396_grid_node D s
    rw [mul_assoc, ← Real.exp_add, sub_mul, add_sub_cancel]
  have e' : x = y * Real.exp (-D) := by
    rw [e,mul_assoc, ← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
  have hp := mul_le_mul_of_nonneg_left (Real.add_one_le_exp D)
    ((Nat.cast_nonneg A).trans hx)
  have hq := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-D))
    (show 0 ≤ y by unfold y e396_grid_node; positivity)
  have h₁ := mul_le_mul_of_nonneg_right hx hd
  have h₂ := mul_le_mul_of_nonneg_right hy hd
  have h₃ := mul_le_mul_of_nonneg_left hs.2.1 h₀
  have h₄ := mul_le_mul_of_nonneg_left hs.2.2 h₀
  rw [← e] at hp
  rw [← e'] at hq
  change _ ≤ y - x ∧ y - x ≤ _
  dsimp only [D,s] at h₁ h₂ hp hq
  constructor <;> linarith

end
end

                 
section
open Finset Function Filter Topology
open scoped BigOperators Classical

section

                                                                  
                                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_grid_label (A H p : ℕ) : ℤ :=
  ⌊Real.log p / e396_grid_pitch A H⌋

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_grid_jump (A H p q : ℕ) (u : ℤ) : ℤ :=
  e396_grid_label A H q - e396_grid_label A H p + u

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_jump_neg (A H p q : ℕ) (u : ℤ) :
    e396_grid_jump A H q p (-u) = -e396_grid_jump A H p q u := by
  unfold e396_grid_jump
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_jump_add (A H p q r : ℕ) (u v : ℤ) :
    e396_grid_jump A H p q u + e396_grid_jump A H q r v = e396_grid_jump A H p r (u+v) := by
  unfold e396_grid_jump
  ring

variable {A H p q : ℕ} {u : ℤ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_jump_error (hH : 0 < H) (hA : H ≤ A) (p q : ℕ) (hu : |u| ≤ 1) :
    |(e396_grid_jump A H p q u:ℝ) * e396_grid_pitch A H - (Real.log q - Real.log p)| ≤
      2 * e396_grid_pitch A H := by
  have hs := (e396_grid_pitch_bound hH hA).1
  have he (r : ℕ) :
      (e396_grid_label A H r:ℝ) * e396_grid_pitch A H ≤ Real.log r ∧
      Real.log r < ((e396_grid_label A H r:ℝ)+1) * e396_grid_pitch A H :=
    ⟨(le_div_iff₀ hs).mp (Int.floor_le _),(div_lt_iff₀ hs).mp (Int.lt_floor_add_one _)⟩
  have hu' : |(u:ℝ)| ≤ 1 := by exact_mod_cast hu
  have hc := (abs_le.mp hu')
  have hlo := mul_le_mul_of_nonneg_right hc.1 hs.le
  have hhi := mul_le_mul_of_nonneg_right hc.2 hs.le
  unfold e396_grid_jump
  push_cast
  exact abs_le.mpr ⟨by linarith [he p,he q],by linarith [he p,he q]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_log_distance {a b C : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hca : a ≤ C) (hcb : b ≤ C) :
    |a-b| ≤ C * |Real.log a - Real.log b| := by
  have he (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : x - y ≤ x * (Real.log x - Real.log y) := by
    have hu := Real.log_le_sub_one_of_pos (div_pos hy hx)
    rw [Real.log_div hy.ne' hx.ne'] at hu
    have hh := mul_le_mul_of_nonneg_left hu hx.le
    rw [mul_sub,mul_sub,mul_div_cancel₀ _ hx.ne'] at hh
    linarith
  have hh (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (hc : x ≤ C) :
      x - y ≤ C * |Real.log x - Real.log y| :=
    (he x y hx hy).trans ((mul_le_mul_of_nonneg_left (le_abs_self _) hx.le).trans
      (mul_le_mul_of_nonneg_right hc (abs_nonneg _)))
  refine abs_le.mpr ⟨?_,hh a b ha hb hca⟩
  rw [neg_le,neg_sub,abs_sub_comm]
  exact hh b a hb ha hcb

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_log_node (hA : 0 < A) (H i : ℕ) :
    Real.log (e396_grid_node A H i) = Real.log A + i * e396_grid_pitch A H := by
  unfold e396_grid_node
  rw [Real.log_mul (by positivity) (by positivity),Real.log_exp]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_jump_node {i j : ℕ} (hH : 0 < H) (hA : H ≤ A)
    (hi : i ∈ e396_grid_nodes A H) (hj : j ∈ e396_grid_nodes A H)
    (hp : 0 < p) (hq : 0 < q) (hqp : q ≤ 2*p) (hu : |u| ≤ 1)
    (he : (j:ℤ) = i + e396_grid_jump A H p q u) :
    |e396_grid_node A H j - (q:ℝ)/p * e396_grid_node A H i| ≤ 16*H := by
  have hx := e396_grid_node_range hH hA (mem_range.mp hi).le
  have hy := e396_grid_node_range hH hA (mem_range.mp hj).le
  have ha : 0 < (A:ℝ) := by exact_mod_cast hH.trans_le hA
  have hp' : 0 < (p:ℝ) := by positivity
  have hqp' : (q:ℝ)/p ≤ 2 := (div_le_iff₀ hp').mpr (by exact_mod_cast hqp)
  have han := ha.trans_le hx.1
  refine (e396_grid_log_distance (ha.trans_le hy.1) (by positivity : 0 < (q:ℝ)/p *
    e396_grid_node A H i) (C:=4*A) (by linarith) ?_).trans ?_
  · exact (mul_le_mul hqp' hx.2 han.le (by norm_num)).trans_eq (by ring)
  rw [Real.log_mul (by positivity) han.ne', Real.log_div (by positivity) hp'.ne',
    e396_grid_log_node (hH.trans_le hA),e396_grid_log_node (hH.trans_le hA)]
  have he' : (j:ℝ) = i + (e396_grid_jump A H p q u:ℝ) := by exact_mod_cast he
  rw [he']
  have hf := e396_grid_jump_error hH hA p q hu
  refine (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) hf)
    (by positivity : (0:ℝ) ≤ 4*A)).trans ?_
  · congr 1
    ring
  · linarith [(e396_grid_pitch_bound hH hA).2.2]

end
end

                      
section
open Finset Function Filter Topology
open scoped BigOperators Classical

section

variable {A H p q R B : ℕ} {u : ℤ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_log_ratio (hp : 0 < p) (hq : 0 < q) (hb : 0 < B)
    (hpr : R ≤ p) (hqb : q*B ≤ R*(B+1)) :
    Real.log q - Real.log p ≤ 1/(B:ℝ) := by
  have he : (q:ℝ)*B ≤ p*((B:ℝ)+1) := by
    exact_mod_cast hqb.trans (Nat.mul_le_mul_right _ hpr)
  rw [← Real.log_div (by positivity) (by positivity)]
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  field_simp
  linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_jump_bound (hH : 0 < H) (hA : H ≤ A) (hp : 0 < p) (hq : 0 < q)
    (hb : 0 < B) (hpr : R ≤ p) (hqr : R ≤ q) (hpb : p*B ≤ R*(B+1))
    (hqb : q*B ≤ R*(B+1)) (hu : |u| ≤ 1) :
    (e396_grid_jump A H p q u).natAbs ≤ 2 + 2*(A/H)/B := by
  have hn := (e396_grid_num hH hA).1
  have hs := (e396_grid_pitch_bound hH hA).1
  have he := e396_grid_jump_error hH hA p q hu
  have hr : |Real.log q-Real.log p| ≤ 1/(B:ℝ) := abs_le.mpr
    ⟨by linarith only [e396_grid_log_ratio hq hp hb hqr hpb],
     e396_grid_log_ratio hp hq hb hpr hqb⟩
  let N := A/H
  let j := (e396_grid_jump A H p q u).natAbs
  have he' : (j:ℝ) * e396_grid_pitch A H ≤ 2 * e396_grid_pitch A H + 1/(B:ℝ) := by
    unfold j
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs, ← abs_of_pos hs, ← abs_mul,abs_of_pos hs]
    have h := abs_sub_le ((e396_grid_jump A H p q u:ℝ) * e396_grid_pitch A H)
      (Real.log q - Real.log p) 0
    rw [sub_zero,sub_zero] at h
    exact h.trans (add_le_add he hr)
  have hc : (j:ℝ)*B ≤ 2*B + 2*(N:ℝ) := by
    have hc : (j:ℝ) ≤ 2 + 2*(N:ℝ)/B := by
      apply le_of_mul_le_mul_right _ hs
      rw [add_mul]
      refine he'.trans (add_le_add le_rfl ?_)
      have hl : 1/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      change _ ≤ 2*(N:ℝ)/B * (Real.log 2 / (N:ℝ))
      have hN : 0 < N := hn
      field_simp
      linarith
    have h' := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) B)
    rw [add_mul,div_mul_cancel₀ _ (by positivity)] at h'
    exact h'
  have hn' : j*B ≤ 2*B + 2*N := by exact_mod_cast hc
  change j ≤ 2 + 2*N/B
  rw [add_comm, ← Nat.sub_le_iff_le_add, Nat.le_div_iff_mul_le hb,Nat.sub_mul]
  omega

end
end

               
section
open Finset Function Filter Topology
open scoped BigOperators Classical

section

variable {A H i j n : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_grid_cover (A H n : ℕ) :=
  (e396_grid_nodes A H).filter (fun i => |(n:ℝ) - e396_grid_node A H i| ≤ (H:ℝ)^2)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_cover_upper (hH : 0 < H) (hA : H ≤ A) (n : ℕ) :
    (e396_grid_cover A H n).card ≤ 5*H := by
  let S := e396_grid_cover A H n
  by_cases hs : S.Nonempty
  · let i := S.min' hs
    have hi : i ∈ S := min'_mem _ _
    have hi' := (mem_filter.mp hi).2
    have hu : S ⊆ Icc i (i+4*H) := by
      intro j hj
      have h := min'_le S j hj
      obtain ⟨hj',hr⟩ := mem_filter.mp hj
      have hle := (e396_grid_node_diff hH hA h (mem_range.mp hj').le).1
      have hx : ((j:ℝ)-i) * H / 2 ≤ 2*(H:ℝ)^2 := by
        linarith only [hle,(abs_le.mp hi').2,(abs_le.mp hr).1]
      have hH' : 0 < (H:ℝ) := by exact_mod_cast hH
      have hj'' : (j:ℝ) ≤ i+4*H := by
        apply le_of_mul_le_mul_right _ hH'
        linarith only [hx]
      exact mem_Icc.mpr ⟨h,by exact_mod_cast hj''⟩
    exact (card_le_card hu).trans (by rw [Nat.card_Icc]; omega)
  · change S.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp hs]
    simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_node_end (hH : 0 < H) (hA : H ≤ A) :
    e396_grid_node A H (A/H) = 2*A := by
  have hn := (e396_grid_num hH hA).1.ne'
  unfold e396_grid_node e396_grid_pitch
  rw [mul_div_cancel₀ _ (by exact_mod_cast hn),Real.exp_log (by norm_num),mul_comm]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_find (hH : 0 < H) (hA : H ≤ A) (hn : n ∈ Ico A (A*2)) :
    ∃ i ∈ e396_grid_nodes A H, e396_grid_node A H i ≤ n ∧
      (n:ℝ) < e396_grid_node A H (i+1) := by
  let S := (e396_grid_nodes A H).filter (fun i => e396_grid_node A H i ≤ n)
  have hy : 0 ∈ S := mem_filter.mpr ⟨mem_range.mpr (e396_grid_num hH hA).1,
    by simpa [e396_grid_node] using (show (A:ℝ) ≤ n by exact_mod_cast (mem_Ico.mp hn).1)⟩
  let i := S.max' ⟨0,hy⟩
  have hi : i ∈ S := max'_mem _ _
  obtain ⟨hi',hle⟩ := mem_filter.mp hi
  refine ⟨i,hi',hle,?_⟩
  rcases (Nat.succ_le_of_lt (mem_range.mp hi')).eq_or_lt with h|h
  · rw [show i+1 = A/H by omega,e396_grid_node_end hH hA,mul_comm]
    exact_mod_cast (mem_Ico.mp hn).2
  · by_contra! hne
    have hu : i+1 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),hne⟩
    exact (Nat.not_succ_le_self i) (le_max' _ _ hu)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_cover_lower (hH : 8 ≤ H) (hA : H^2 ≤ A) (hn : n ∈ Ico A (A*2)) :
    H ≤ 8*(e396_grid_cover A H n).card := by
  have hp : 0 < H := by omega
  have ha := (Nat.le_self_pow (by decide : 2 ≠ 0) H).trans hA
  have hm : H ≤ A/H := (Nat.le_div_iff_mul_le hp).mpr (by rwa [← sq])
  obtain ⟨i,hi,h₁,h₂⟩ := e396_grid_find hp ha hn
  have hi' := mem_range.mp hi
  let m := min i (A/H - 1 - H/8)
  have hu : Icc m (m+H/8) ⊆ e396_grid_cover A H n := by
    intro j hj
    obtain ⟨hmj,hjm⟩ := mem_Icc.mp hj
    have hj' : j < A/H := by unfold m at *; omega
    refine mem_filter.mpr ⟨mem_range.mpr hj',?_⟩
    have hd (a b : ℕ) (hab : a ≤ b) (hb : b ≤ A/H) (hh : b ≤ a+H/8+1) :
        e396_grid_node A H b - e396_grid_node A H a ≤ (H:ℝ)^2 := by
      refine (e396_grid_node_diff hp ha hab hb).2.trans ?_
      have hc : (4:ℝ) * ((b:ℝ)-a) ≤ H := by
        have h : 4*b ≤ H+4*a := by omega
        linarith only [show (4:ℝ)*b ≤ H+4*a by exact_mod_cast h]
      linarith only [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) H)]
    rcases le_or_gt j i with h|h
    · have h₃ := (e396_grid_node_diff hp ha h hi'.le).1
      have h₄ := hd j (i+1) (by omega) hi' (by unfold m at *; omega)
      have hs := mul_nonneg (sub_nonneg.mpr ((Nat.cast_le (α:=ℝ)).mpr h))
        (Nat.cast_nonneg (α:=ℝ) H)
      exact abs_le.mpr ⟨by linarith [sq_nonneg (H:ℝ)], by linarith [sq_nonneg (H:ℝ)]⟩
    · have h₃ := (e396_grid_node_diff hp ha h hj'.le).1
      have h₄ := hd i j h.le hj'.le (by unfold m at *; omega)
      have hs := mul_nonneg (sub_nonneg.mpr ((Nat.cast_le (α:=ℝ)).mpr h))
        (Nat.cast_nonneg (α:=ℝ) H)
      exact abs_le.mpr ⟨by linarith [sq_nonneg (H:ℝ)], by linarith [sq_nonneg (H:ℝ)]⟩
  have he := card_le_card hu
  rw [Nat.card_Icc] at he
  omega

end
end

                 
section
open Finset Function Filter Topology
open scoped BigOperators Classical

section

variable {A H p q R B i j n : ℕ} {u : ℤ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_grid_trim (A H B : ℕ) := 3*H + (2 + 2*(A/H)/B)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_grid_core (A H B : ℕ) :=
  Ico (e396_grid_trim A H B) (A/H-e396_grid_trim A H B)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_core_sub (A H B : ℕ) :
    e396_grid_core A H B ⊆ e396_grid_nodes A H := by
  intro i hi
  exact mem_range.mpr ((mem_Ico.mp hi).2.trans_le (Nat.sub_le _ _))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_core_jump (hH : 0 < H) (hA : H ≤ A) (hp : 0 < p) (hq : 0 < q)
    (hb : 0 < B) (hpr : R ≤ p) (hqr : R ≤ q) (hpb : p*B ≤ R*(B+1))
    (hqb : q*B ≤ R*(B+1)) (hu : |u| ≤ 1) (hi : i ∈ e396_grid_core A H B) :
    ∃ j ∈ e396_grid_nodes A H, (j:ℤ) = i + e396_grid_jump A H p q u ∧
      3*H ≤ j ∧ j+3*H ≤ A/H := by
  have he := e396_grid_jump_bound hH hA hp hq hb hpr hqr hpb hqb hu
  obtain ⟨hl,hr⟩ := mem_Ico.mp hi
  unfold e396_grid_trim at hl hr
  refine ⟨((i:ℤ)+e396_grid_jump A H p q u).toNat,mem_range.mpr ?_,?_⟩ <;> omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_trim_no_clip (hH : 0 < H) (hA : H ≤ A) (hl : 3*H ≤ i)
    (hu : i+3*H ≤ A/H) :
    n ∈ e396_grid_near A H i ↔ |(n:ℝ)-e396_grid_node A H i| ≤ (H:ℝ)^2 := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  have hh : i ≤ A/H := by omega
  have hr := (e396_grid_node_diff hH hA (Nat.zero_le i) hh).1
  have hs := (e396_grid_node_diff hH hA hh le_rfl).1
  have ho : e396_grid_node A H 0 = A := by simp [e396_grid_node]
  rw [ho,Nat.cast_zero] at hr
  rw [e396_grid_node_end hH hA] at hs
  have hx : 3*(H:ℝ) ≤ i := by exact_mod_cast hl
  have hy : (i:ℝ)+3*H ≤ ((A/H:ℕ):ℝ) := by exact_mod_cast hu
  have hp : (0:ℝ) < H := by exact_mod_cast hH
  have hx' := mul_le_mul_of_nonneg_right hx hp.le
  have hy' := mul_le_mul_of_nonneg_right hy hp.le
  refine mem_Ico.mpr ⟨?_,?_⟩
  · exact_mod_cast (show (A:ℝ) ≤ n by linarith [(abs_le.mp h).1,sq_nonneg (H:ℝ)])
  · exact_mod_cast (show (n:ℝ) < A*2 by linarith [(abs_le.mp h).2,sq_pos_of_pos hp])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_core_loss (hH : 0 < H) (hA : H^3 ≤ A) (hb : 0 < B) :
    (((e396_grid_nodes A H \ e396_grid_core A H B).card:ℝ) / (e396_grid_nodes A H).card)
      ≤ 10/(H:ℝ)+4/(B:ℝ) := by
  have ha := (Nat.le_self_pow (by decide : 3 ≠ 0) H).trans hA
  have hm := (e396_grid_num hH ha).1
  let N := A/H
  let D := e396_grid_trim A H B
  have hN : H^2 ≤ N := (Nat.le_div_iff_mul_le hH).mpr (by rwa [← pow_succ])
  have hd : (e396_grid_nodes A H \ e396_grid_core A H B).card ≤ 2*D := by
    rw [card_sdiff_of_subset (e396_grid_core_sub A H B)]
    unfold e396_grid_nodes e396_grid_core D
    rw [card_range,Nat.card_Ico]
    omega
  have hd' : D*B ≤ (5*H)*B+2*N := by
    unfold D e396_grid_trim
    rw [Nat.add_mul,Nat.add_mul]
    have h₁ := Nat.div_mul_le_self (2*N) B
    have h₂ := Nat.mul_le_mul_right B (by omega : 3*H+2 ≤ 5*H)
    rw [Nat.add_mul] at h₂
    unfold N at *
    omega
  have he : (D:ℝ)*B ≤ (5*H:ℝ)*B+2*N := by exact_mod_cast hd'
  have hn : 0 < N := hm
  have h₀ : (H:ℝ)^2 ≤ N := by exact_mod_cast hN
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr hd) (by positivity)).trans ?_
  rw [e396_grid_nodes,card_range,Nat.cast_mul,Nat.cast_ofNat]
  change 2*(D:ℝ)/N ≤ _
  field_simp
  linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) H),
    mul_le_mul_of_nonneg_right h₀ (Nat.cast_nonneg (α:=ℝ) B)]

end
end

              
section
open Finset Function Filter Topology
open scoped BigOperators Classical

section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_grid_local (A H i : ℕ) (f : ℕ → ℝ) :=
  ((H:ℝ)^2)⁻¹ * ∑ n ∈ e396_grid_near A H i, f n

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_grid_node_avg (A H : ℕ) (f : ℕ → ℝ) :=
  𝔼 i ∈ e396_grid_nodes A H, e396_grid_local A H i f

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_node_avg_eq (A H : ℕ) (f : ℕ → ℝ) :
    e396_grid_node_avg A H f =
      ∑ n ∈ Ico A (A*2), (((e396_grid_cover A H n).card:ℝ) /
        (((A/H : ℕ) : ℝ) * (H:ℝ)^2)) * f n := by
  unfold e396_grid_node_avg e396_grid_local e396_grid_near e396_grid_cover
  simp only [expect_eq_sum_div_card,sum_filter,← mul_sum]
  rw [sum_comm]
  simp only [mul_sum,sum_div]
  refine sum_congr rfl fun n _ => ?_
  rw [← sum_div,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul]
  simp only [e396_grid_nodes,card_range]
  ring

variable {A H n : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_mesh_weight (hH : 8 ≤ H) (hA : H^2 ≤ A) (hn : n ∈ Ico A (A*2)) :
    let w := ((e396_grid_cover A H n).card:ℝ) / (((A/H : ℕ) : ℝ) * (H:ℝ)^2)
    (n:ℝ)⁻¹ / 8 ≤ w ∧ w ≤ 20 * (n:ℝ)⁻¹ := by
  let c := (e396_grid_cover A H n).card
  let N := A/H
  have hp : 0 < H := by omega
  have ha := (Nat.le_self_pow (by decide : 2 ≠ 0) H).trans hA
  obtain ⟨hl,hu⟩ := mem_Ico.mp hn
  have hn' := hp.trans_le (ha.trans hl)
  obtain ⟨hN,hS⟩ := e396_grid_num hp ha
  have hi : N*H^2 ≤ n*c*8 := by
    calc
      _ = N*H*H := by ring
      _ ≤ n*H := Nat.mul_le_mul_right _ ((Nat.div_mul_le_self A H).trans hl)
      _ ≤ n*(8*c) := Nat.mul_le_mul_left _ (e396_grid_cover_lower hH hA hn)
      _ = _ := by ring
  have hj : n*c ≤ 20*(N*H^2) := by
    calc
      _ ≤ (A*2)*(5*H) := Nat.mul_le_mul hu.le (e396_grid_cover_upper hp ha n)
      _ ≤ ((2*N*H)*2)*(5*H) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 2 hS)
      _ = _ := by ring
  change _ ≤ (c:ℝ) / ((N:ℝ) * (H:ℝ)^2) ∧ _ ≤ _
  have : 0 < N := hN
  constructor
  · field_simp
    linarith only [show (N:ℝ)*H^2 ≤ n*c*8 by exact_mod_cast hi]
  · field_simp
    linarith only [show (n:ℝ)*c ≤ 20*(N*H^2:ℝ) by exact_mod_cast hj]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_mesh_compare (hH : 8 ≤ H) (hA : H^2 ≤ A) (f : ℕ → ℝ)
    (hf : ∀ n ∈ Ico A (A*2), 0 ≤ f n) :
    (∑ n ∈ Ico A (A*2), (n:ℝ)⁻¹ * f n) / 8 ≤ e396_grid_node_avg A H f ∧
    e396_grid_node_avg A H f ≤ 20 * (∑ n ∈ Ico A (A*2), (n:ℝ)⁻¹ * f n) := by
  rw [e396_grid_node_avg_eq,sum_div,mul_sum]
  constructor
  · refine sum_le_sum fun n hn => ?_
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (e396_grid_mesh_weight hH hA hn).1 (hf n hn)
  · refine sum_le_sum fun n hn => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (e396_grid_mesh_weight hH hA hn).2 (hf n hn)

end
end

                 
section
open Finset Function Filter Topology
open scoped BigOperators Classical

section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_dyadic_sum (X t : ℕ) (f : ℕ → ℝ) :
    (∑ b ∈ range t, ∑ n ∈ Ico (X*2^b) (X*2^b*2), f n) =
      ∑ n ∈ Ico X (X*2^t), f n := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, ih, pow_succ, ← Nat.mul_assoc]
    exact sum_Ico_consecutive f (Nat.le_mul_of_pos_right _ (by positivity))
      (Nat.le_mul_of_pos_right _ (by decide))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_grid_mesh_avg (X H : ℕ) (f : ℕ → ℝ) :=
  𝔼 b ∈ range (Nat.sqrt (Nat.log 2 X)), e396_grid_node_avg (X*2^b) H f

variable {X H : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_mesh_law (ht : 0 < Nat.sqrt (Nat.log 2 X)) (hH : 8 ≤ H)
    (hx : H^2 ≤ X) (f : ℕ → ℝ) (hf : ∀ n : ℕ, 0 ≤ f n) :
    lowDigitRAvg X (e396_B X) f / 16 ≤ e396_grid_mesh_avg X H f ∧
      e396_grid_mesh_avg X H f ≤ 20 * lowDigitRAvg X (e396_B X) f := by
  let t := Nat.sqrt (Nat.log 2 X)
  let F (n : ℕ) := (n:ℝ)⁻¹ * f n
  let S := ∑ n ∈ Ico X (X*2^t), F n
  have hh (b : ℕ) := e396_grid_mesh_compare hH
    (hx.trans (Nat.le_mul_of_pos_right X (by positivity : 0 < (2:ℕ)^b)))
      f (fun n _ => hf n)
  have he : lowDigitRAvg X (e396_B X) f = S / lowDigitHarm X (e396_B X) := by
    unfold lowDigitRAvg lowDigitWeightAB S F t e396_B
    simp only [div_mul_eq_mul_div,sum_div]
  have hX : 0 < X := (pow_pos (by omega : 0 < H) 2).trans_le hx
  have hn : (0:ℝ) < t := by exact_mod_cast ht
  have hp := e396_harm_dyadic hX t
  have hs : 0 ≤ S := sum_nonneg fun n _ => mul_nonneg (by positivity) (hf n)
  have hl : S/8 ≤ ∑ b ∈ range t, e396_grid_node_avg (X*2^b) H f := by
    unfold S
    rw [← e396_grid_dyadic_sum,sum_div]
    exact sum_le_sum fun b _ => (hh b).1
  have hu : (∑ b ∈ range t, e396_grid_node_avg (X*2^b) H f) ≤ 20*S := by
    unfold S
    rw [← e396_grid_dyadic_sum,mul_sum]
    exact sum_le_sum fun b _ => (hh b).2
  rw [e396_grid_mesh_avg,expect_eq_sum_div_card,card_range,he]
  change S / lowDigitHarm X (X*2^t) / 16 ≤ _ ∧ _ ≤ 20 * (S / lowDigitHarm X (X*2^t))
  constructor
  · refine le_trans ?_ (div_le_div_of_nonneg_right hl hn.le)
    change _ ≤ S / 8 / (t:ℝ)
    rw [div_div,div_div]
    exact div_le_div_of_nonneg_left hs (by positivity) (by linarith [hp.1])
  · refine le_trans (div_le_div_of_nonneg_right hu hn.le) ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hs
      (by linarith [hp.1]) hp.2) (by norm_num)

end
end

                 
section
open Finset Function Filter Topology
open scoped BigOperators Classical

section

variable {w : E396Window} {H R : ℕ → ℕ} {F : w.A} {Q : ℕ → Finset ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.slowScale.grid_log_size (h : w.slowScale H) :
    Tendsto (fun X => Real.log ((H X:ℝ)+1) / lowDigitHarm X (e396_B X))
      w.base (𝓝 0) := by
  obtain ⟨k,_,he,hk⟩ := h
  have ht := ((e396_H_pow_div_harm 2).add (e396_H_pow_div_harm 1)).add (e396_H_pow_div_harm 0)
  rw [zero_add,zero_add] at ht
  apply squeeze_zero' _ _ (ht.mono_left w.cofinal)
  · exact Eventually.of_forall fun X => div_nonneg
      (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))) (lowDigitHarm_nonneg _ _)
  filter_upwards [hk] with X hx
  rw [he,← add_div,← add_div]
  refine div_le_div_of_nonneg_right ((e396_log_pow_bound _ _).trans ?_)
    (lowDigitHarm_nonneg _ _)
  have hc : ((k X + 1:ℕ):ℝ) ≤ (e396_H X:ℝ) := Nat.cast_le.mpr
    ((Nat.le_self_pow (Nat.succ_ne_zero (k X)) (k X + 1)).trans hx)
  change ((e396_H X:ℝ)+1) * ((k X + 1:ℕ):ℝ) + 1 ≤ _
  linarith only [mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (e396_H X:ℝ)+1)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.slowScale.grid_loss (h : w.slowScale H) (C : ℝ) :
    Tendsto (fun X => C*((1+Real.log ((H X:ℝ)+1)) / lowDigitHarm X (e396_B X)))
      w.base (𝓝 0) := by
  have ht := ((e396_B_long.const_div_atTop 1).mono_left w.cofinal).add h.grid_log_size
  simpa only [zero_add,mul_zero,add_div,id_eq] using! ht.const_mul C

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.grid_bounds (h : w.StableBand F H R Q)
    (a : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X in w.base, ∀ p ∈ Q X, p.Prime ∧ p^a ≤ H X ∧ p ≤ H X ∧ w.dilationLoss F X p < ε := by
  obtain ⟨k,hk,hb⟩ := h.good
  have ht : Tendsto (fun X => 16/((k X:ℝ)+1)) w.base (𝓝 0) := by
    simpa only [mul_zero,← mul_div_assoc,mul_one,Function.comp_apply] using!
      ((show Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) from
        tendsto_one_div_add_atTop_nhds_zero_nat).comp hk).const_mul (16:ℝ)
  filter_upwards [hb,hk.eventually_ge_atTop a,ht.eventually (gt_mem_nhds hε)] with X hv ha he p hp
  have hp' := hv.prime p hp
  exact ⟨hp',(Nat.pow_le_pow_right hp'.pos (by omega)).trans (hv.top p hp),
    (Nat.le_self_pow (by omega : k X + 4 ≠ 0) p).trans (hv.top p hp),
    (hv.cost p hp).trans_lt he⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.grid_many (h : w.StableBand F H R Q) (a : ℕ) :
    ∀ᶠ X in w.base, (Nat.log 2 X)^a ≤ (Q X).card := by
  obtain ⟨k,hk,hb⟩ := h.good
  filter_upwards [hb,hk.eventually_ge_atTop (a+10),
    w.cofinal (e396_tendsto_log.eventually_gt_atTop 0)] with X hv ha hl
  refine Nat.le_of_mul_le_mul_right ?_ (pow_pos hl 10)
  rw [← pow_add]
  exact (Nat.pow_le_pow_right hl (by omega)).trans (hv.low.trans hv.many)

end
end

                  
section
open Finset Function Filter Topology
open scoped BigOperators Classical

section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_grid_on_p (p : ℕ) (g : ℤ → ℝ) (n : ℕ) : ℝ :=
  (p:ℝ) * (if (p:ℤ) ∣ (n:ℤ) then g (n/(p:ℤ)) else 0)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_grid_pair (p q : ℕ) (V : ℤ → ℝ) (m : ℤ) : ℝ :=
  (V (p*m) - V (q*m))^2

variable {X H p q : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_mesh_sample (ht : 0 < Nat.sqrt (Nat.log 2 X)) (hH : 8 ≤ H)
    (hx : H^2 ≤ X) (hp : 0 < p) (hph : p ≤ H)
    (g : ℤ → ℝ) (hg : ∀ m : ℤ, 0 ≤ g m ∧ g m ≤ 1) :
    e396_grid_mesh_avg X H (e396_grid_on_p p g) ≤
      20 * (lowDigitRAvg X (e396_B X) (fun n => g n) +
        2*((1+Real.log ((H:ℝ)+1)) / lowDigitHarm X (e396_B X))) := by
  refine (e396_grid_mesh_law ht hH hx _ (fun n => ?_)).2.trans
    (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  · unfold e396_grid_on_p
    apply mul_nonneg (by positivity)
    split
    · exact (hg _).1
    · exact le_rfl
  have hX : 0 < X := (pow_pos (by omega : 0 < H) 2).trans_le hx
  have hh := e396_sample_bound hX (e396_B_ge X) hp g zero_le_one
    (fun n => (abs_of_nonneg (hg n).1).le.trans (hg n).2)
  have he := (sub_le_iff_le_add'.mp (abs_le.mp hh).2)
  have he' : lowDigitRAvg X (e396_B X) (e396_grid_on_p p g) =
      (p:ℝ) * lowDigitRAvg X (e396_B X)
      (fun n => if (p:ℤ) ∣ (n:ℤ) then g (n/(p:ℤ)) else 0) := by
    unfold lowDigitRAvg e396_grid_on_p
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [he']
  refine (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans ?_
  have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [mul_add, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hp', one_mul, one_mul,mul_one]
  have hl := Real.log_le_log (by positivity : 0 < (p:ℝ))
    ((Nat.cast_le.mpr hph).trans (le_add_of_nonneg_right zero_le_one))
  gcongr
  exact lowDigitHarm_nonneg _ _

variable {w : E396Window} {V : w.A}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.grid_pair_unit (hv : 0 ≤ V ∧ V ≤ 1) (X p q : ℕ) (m : ℤ) :
    0 ≤ e396_grid_pair p q (V.val X) m ∧ e396_grid_pair p q (V.val X) m ≤ 1 := by
  unfold e396_grid_pair
  refine ⟨Erdos389Aux.rootSqNonnegative _,?_⟩
  have hh (n : ℤ) : 0 ≤ V.val X n ∧ V.val X n ≤ 1 := ⟨hv.1 X n,hv.2 X n⟩
  have hu : |V.val X (↑p*m)-V.val X (↑q*m)| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hh (↑p*m),hh (↑q*m)],by linarith [hh (↑p*m),hh (↑q*m)]⟩
  simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) hu 2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.grid_pair_cost (w : E396Window) (V : w.A) (X p q : ℕ) :
    w.avg X (e396_grid_pair p q (V.val X)) ≤
      2 * (w.dilationLoss V X p + w.dilationLoss V X q) := by
  unfold dilationLoss
  rw [← map_add, ← smul_eq_mul, ← map_smul]
  apply w.mono
  intro m
  simp only [e396_grid_pair,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  nlinarith only [Erdos389Aux.rootSqNonnegative (V.val X (↑p*m)+V.val X (↑q*m)-2*V.val X m)]

end
end

                   
section
open Finset Function Filter Topology
open scoped BigOperators Classical

section

variable {w : E396Window} {d u : ℕ} {H R : ℕ → ℕ} {V : w.A} {Q : ℕ → Finset ℕ}

                                                                     
                                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.SuperProjection.grid_mesh_pair
    (hv : w.SuperProjection d u H V) (hw : w.harmonic e396_B) (hq : w.StableBand V H R Q)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X in w.base, ∀ p ∈ Q X, ∀ q ∈ Q X,
      e396_grid_mesh_avg X (H X) (e396_grid_on_p p (e396_grid_pair p q (V.val X))) < ε := by
  have he : 0 < ε/200 := by positivity
  filter_upwards [hw,hq.grid_bounds 1 he,(hv.slow.grid_loss 2).eventually (gt_mem_nhds he),
    w.cofinal (e396_tendsto_sqrt_log.eventually_gt_atTop 0),
    hv.scale.tendsto.eventually_ge_atTop 8,hv.scale.2] with X hwX hp hl ht hH hx p h q h'
  have hu := hp p h
  have hv' := hp q h'
  have hs := (Nat.pow_le_pow_right (by omega : 0 < H X) (by decide : 2 ≤ 4)).trans hx
  refine lt_of_le_of_lt (e396_grid_mesh_sample ht hH hs hu.1.pos hu.2.2.1 _
    (E396Window.grid_pair_unit hv.unit X p q)) ?_
  rw [← hwX (e396_grid_pair p q (V.val X))]
  linarith only [w.grid_pair_cost V X p q,hu.2.2.2,hv'.2.2.2,hl,hε]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.SuperProjection.grid_mesh_nonzero
    (hv : w.SuperProjection d u H V) (hw : w.harmonic e396_B) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X in w.base,
      c < e396_grid_mesh_avg X (H X) (fun n => (V.val X n-w.E (w.Y u))^2) := by
  let μ := w.E (w.Y u)
  let W := V-μ • (1:w.A)
  have he : w.E ((w.Y u-μ • (1:w.A))*W) ≠ 0 := by
    have hh := hv.positive
    unfold W
    rw [mul_sub,map_sub,mul_smul_comm,mul_one,map_smul,map_sub (f := w.E) (w.Y u),
      map_smul,w.E_one]
    simpa [μ] using hh.ne'
  have hp : 0 < w.E (W^2) := by
    by_contra! h
    have hi := w.E_cs (w.Y u-μ • (1:w.A)) W
    rw [h.antisymm (w.E_sq W),mul_zero] at hi
    exact hi.not_gt (sq_pos_of_ne_zero he)
  refine ⟨w.E (W^2)/32,by positivity,?_⟩
  filter_upwards [(hw.limit (W^2)).eventually (lt_mem_nhds (half_lt_self hp)),
    w.cofinal (e396_tendsto_sqrt_log.eventually_gt_atTop 0),
    hv.scale.tendsto.eventually_ge_atTop 8,hv.scale.2] with X hf ht hH hx
  have hs := (Nat.pow_le_pow_right (by omega : 0 < H X) (by decide : 2 ≤ 4)).trans hx
  refine lt_of_lt_of_le ?_ (e396_grid_mesh_law ht hH hs _ (fun n => Erdos389Aux.rootSqNonnegative _)).1
  have hfn : lowDigitRAvg X (e396_B X) (fun n => (V.val X n-w.E (w.Y u))^2) =
      lowDigitRAvg X (e396_B X) (fun n => (W^2 : w.A).val X n) := by
    simp [W,μ]
  rw [hfn]
  linarith

end
end

                     
section
open Finset Function Filter Topology
open scoped BigOperators Classical

section

variable {A H p q R B i j n : ℕ} {u : ℤ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_mesh_interval (hH : 0 < H) (hA : H^2 ≤ A) (hl : 3*H ≤ i)
    (hu : i+3*H ≤ A/H) :
    ∃ z M : ℕ, (H^2 ≤ M ∧ M ≤ 3*H^2) ∧ e396_grid_near A H i = Ico z (z+M) := by
  let x := e396_grid_node A H i
  have ha := (Nat.le_self_pow (by decide : 2 ≠ 0) H).trans hA
  have hx : (H:ℝ)^2 ≤ x := le_trans (by exact_mod_cast hA : (H:ℝ)^2 ≤ A)
    (e396_grid_node_range hH ha (by omega : i ≤ A/H)).1
  let z := ⌈x-(H:ℝ)^2⌉₊
  let y := ⌊x+(H:ℝ)^2⌋₊+1
  have h₁ : x-(H:ℝ)^2 ≤ z := Nat.le_ceil _
  have h₂ : (z:ℝ) < x-(H:ℝ)^2+1 := Nat.ceil_lt_add_one (sub_nonneg.mpr hx)
  have h₃ : x+(H:ℝ)^2 < y := by simpa [y] using Nat.lt_floor_add_one (x+(H:ℝ)^2)
  have h₄ : (y:ℝ) ≤ x+(H:ℝ)^2+1 := by
    have hc := Nat.floor_le (add_nonneg ((sq_nonneg _).trans hx) (sq_nonneg (H:ℝ)))
    simpa [y] using hc
  have hs : (1:ℝ) ≤ (H:ℝ)^2 := by exact_mod_cast (show 1 ≤ H^2 from pow_pos hH _)
  have h₅ : z+H^2 ≤ y := by
    exact_mod_cast (show (z:ℝ)+(H:ℝ)^2 ≤ y by linarith)
  have h₆ : y ≤ z+3*H^2 := by
    exact_mod_cast (show (y:ℝ) ≤ z+3*(H:ℝ)^2 by linarith)
  refine ⟨z,y-z,⟨by omega,by omega⟩,?_⟩
  rw [Nat.add_sub_of_le (by omega : z ≤ y)]
  ext n
  rw [e396_grid_trim_no_clip hH ha hl hu,mem_Ico]
  change |(n:ℝ)-x| ≤ (H:ℝ)^2 ↔ _ ≤ n ∧ n < _
  rw [abs_le]
  have hy : 0 ≤ x+(H:ℝ)^2 := add_nonneg ((sq_nonneg _).trans hx) (sq_nonneg _)
  unfold z y
  rw [Nat.ceil_le,Nat.lt_succ_iff,Nat.le_floor_iff hy]
  constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith

end
end

                
section
open Finset Function Filter Topology
open scoped BigOperators Classical

section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_grid_cut (p : ℕ) (r : ℤ) (f : ℤ → ℝ) (n : ℕ) :=
  (if (p:ℤ) ∣ (n:ℤ)-r then (p:ℝ) else 0) * f n

variable {A H i p z M : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_cut_le (hH : 0 < H) (hM : H^2 ≤ M) (hu : M ≤ 3*H^2)
    (hi : e396_grid_near A H i = Ico z (z+M)) (p : ℕ) (r : ℤ) (f : ℤ → ℝ) :
    |e396_grid_local A H i (e396_grid_cut p r f) - e396_grid_local A H i (fun n => f n)| ≤
      3 * e396_grid_gap M p z r f := by
  have hm := (pow_pos hH 2).trans_le hM
  have he : e396_grid_local A H i (e396_grid_cut p r f) - e396_grid_local A H i (fun n => f n) =
      ((M:ℝ)/(H:ℝ)^2) * e396_grid_stride M p z r f := by
    unfold e396_grid_local e396_grid_stride
    rw [← mul_sub,← sum_sub_distrib,hi,sum_Ico_eq_sum_range, Nat.add_sub_cancel_left,
      expect_eq_sum_div_card,card_univ,Fintype.card_fin,← Fin.sum_univ_eq_sum_range]
    simp only [e396_grid_cut, Nat.cast_add, sub_mul, one_mul]
    field_simp

  rw [he,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (M:ℝ)/(H:ℝ)^2)]
  refine mul_le_mul ?_ (le_add_of_nonneg_right (abs_nonneg _)) (abs_nonneg _) (by norm_num)
  exact (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hu)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_cut_pattern {d U L t : ℕ} {ε : ℝ} {V : ℤ → ℝ}
    (hH : 0 < H) (hA : H^2 ≤ A) (hl : 3*H ≤ i)
    (hu : i+3*H ≤ A/H) (hL : 3*H^2 ≤ L)
    (h : e396_grid_affine_law d U L t ε V)
    (P : Finset ℕ) (hP : U ≤ P.card) (hp : ∀ p ∈ P, p.Prime)
    (hM : ∀ p ∈ P, p^(2^d+2) ≤ H) (c b : Fin t → ℤ)
    (hc : ∀ j, (c j).natAbs * (3*H^2) ≤ L) (r : ℕ → ℤ) :
    let f (y : ℤ) := ∏ j, V (b j+c j*y)
    (𝔼 p ∈ P, |e396_grid_local A H i (e396_grid_cut p (r p) f) -
      e396_grid_local A H i (fun n => f n)|) < 3*ε := by
  obtain ⟨z,M,⟨h₁,h₂⟩,he⟩ := e396_grid_mesh_interval hH hA hl hu
  have hc' (j : Fin t) := (Nat.mul_le_mul_left (c j).natAbs h₂).trans (hc j)
  have he' : H ≤ M := (Nat.le_self_pow (by decide : 2 ≠ 0) H).trans h₁
  have ht := h M P hP hp (fun p hh => (hM p hh).trans he') (h₂.trans hL)
    c b hc' z r
  intro f
  refine lt_of_le_of_lt (expect_le_expect fun p _ =>
    e396_grid_cut_le hH h₁ h₂ he p (r p) f) ?_
  rw [← mul_expect]
  exact mul_lt_mul_of_pos_left ht (by norm_num)

end
end

                     
section
open Finset Function Filter Topology
open scoped BigOperators Classical

section

variable {w : E396Window} {d u : ℕ} {H R : ℕ → ℕ} {V : w.A} {Q : ℕ → Finset ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.GridPatterns.mesh
    (hg : w.GridPatterns d H (Nat.log 2) V) (hs : w.superScale H)
    (hq : w.StableBand V H R Q) (t a : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X in w.base, ∀ A ≥ X, ∀ i : ℕ,
    3*H X ≤ i → i+3*H X ≤ A/H X → ∀ (c b : Fin t → ℤ),
      (∀ j, (c j).natAbs ≤ H X^a) → ∀ (r : ℕ → ℤ),
      let f (y : ℤ) := ∏ j, V.val X (b j+c j*y)
      (𝔼 p ∈ Q X, |e396_grid_local A (H X) i (e396_grid_cut p (r p) f) -
        e396_grid_local A (H X) i (fun n => f n)|) < ε := by
  filter_upwards [hg (a+3) t (ε/3) (by positivity), hq.grid_many 1,
    hq.grid_bounds (2^d+2) hε,hs.2, hs.tendsto.eventually_ge_atTop 3]
    with X hx hmany hp hX hH A hA i hi hi' c b hc r
  have hh : 0 < H X := by omega
  have h₀ := (Nat.pow_le_pow_right hh (by decide : 2 ≤ 4)).trans (hX.trans hA)
  have he : 3*H X^2 ≤ H X^3 := by
    rw [pow_succ' (H X) 2]
    exact Nat.mul_le_mul_right _ hH
  have hL := he.trans (Nat.pow_le_pow_right hh (show 3 ≤ a+3 by omega))
  rw [pow_one] at hmany
  have hc' (j : Fin t) : (c j).natAbs * (3*(H X)^2) ≤ (H X)^(a+3) := by
    rw [pow_add]
    exact Nat.mul_le_mul (hc j) he
  refine lt_of_lt_of_eq (e396_grid_cut_pattern hh h₀ hi hi' hL hx (Q X) hmany
    (fun p h => (hp p h).1) (fun p h => (hp p h).2.1) c b hc' r) ?_
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.superScale.mesh_loss (hs : w.superScale H) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X in w.base, ∀ A ≥ X,
      (((e396_grid_nodes A (H X) \ e396_grid_core A (H X) ((Nat.log 2 X)^4)).card:ℝ) /
        (e396_grid_nodes A (H X)).card) < ε := by
  have hh : Tendsto (fun X => (H X:ℝ)) w.base atTop :=
    tendsto_natCast_atTop_atTop.comp hs.tendsto
  have hh' : Tendsto (fun X => (((Nat.log 2 X)^4:ℕ):ℝ)) w.base atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono
      (fun X => Nat.le_self_pow (by decide : 4 ≠ 0) (Nat.log 2 X))
      (e396_tendsto_log.mono_left w.cofinal))
  have ht := (hh.const_div_atTop 10).add (hh'.const_div_atTop 4)
  simp only [zero_add] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hε),hs.2,
    w.cofinal (e396_tendsto_log.eventually_gt_atTop 0),
    hs.tendsto.eventually_gt_atTop 0] with X he hx hl hH A hA
  have hA' := (Nat.pow_le_pow_right hH (by decide : 3 ≤ 4)).trans (hx.trans hA)
  exact (e396_grid_core_loss hH hA' (pow_pos hl 4)).trans_lt he

end
end

                  
section
open Finset Function Filter Topology
open scoped BigOperators Classical

section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_grid_coord (A H i : ℕ) (n : ℝ) :=
  (n - e396_grid_node A H i) / (H:ℝ)^2

variable {A H p q R B i j : ℕ} {u : ℤ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_level_ratio (hp : 0 < p) (hb : 0 < B) (hpr : R ≤ p) (hqr : R ≤ q)
    (hpb : p*B ≤ R*(B+1)) (hqb : q*B ≤ R*(B+1)) :
    q ≤ 2*p ∧ |1-(q:ℝ)/p| ≤ 1/(B:ℝ) := by
  have he : (q:ℝ)*B ≤ p*((B:ℝ)+1) := by
    exact_mod_cast hqb.trans (Nat.mul_le_mul_right _ hpr)
  have he' : (p:ℝ)*B ≤ q*(B:ℝ)+p := by
    have hh := hpb
    rw [Nat.mul_add,Nat.mul_one] at hh
    exact_mod_cast hh.trans (Nat.add_le_add (Nat.mul_le_mul_right _ hqr) hpr)
  constructor
  · apply Nat.le_of_mul_le_mul_right _ hb
    refine hqb.trans ((Nat.mul_le_mul_right _ hpr).trans ?_)
    rw [Nat.mul_comm 2, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  · rw [abs_le]
    constructor <;> field_simp <;> linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_coord_move (hH : 0 < H) (hA : H ≤ A) (hi : i ∈ e396_grid_nodes A H)
    (hj : j ∈ e396_grid_nodes A H) (hp : 0 < p) (hq : 0 < q)
    (hb : 0 < B) (hpr : R ≤ p) (hqr : R ≤ q) (hpb : p*B ≤ R*(B+1))
    (hqb : q*B ≤ R*(B+1)) (hu : |u| ≤ 1) (he : (j:ℤ) = i + e396_grid_jump A H p q u)
    (m : ℝ) (hm : |e396_grid_coord A H i (p*m)| ≤ 1) :
    |e396_grid_coord A H i (p*m)-e396_grid_coord A H j (q*m)| ≤
      1/(B:ℝ) + 16/(H:ℝ) := by
  obtain ⟨hl,hr⟩ := e396_grid_level_ratio hp hb hpr hqr hpb hqb
  have hh := e396_grid_jump_node hH hA hi hj hp hq hl hu he
  have ht : e396_grid_coord A H i (p*m) - e396_grid_coord A H j (q*m) =
      (1-(q:ℝ)/p)*e396_grid_coord A H i (p*m) +
      (e396_grid_node A H j - (q:ℝ)/p * e396_grid_node A H i)/(H:ℝ)^2 := by
    unfold e396_grid_coord
    field_simp
    ring
  rw [ht]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hm).trans hr
  · rw [abs_div,abs_of_nonneg (sq_nonneg (H:ℝ))]
    refine (div_le_div_of_nonneg_right hh (by positivity)).trans_eq ?_
    field_simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396GridEdge (A H B i j p q : ℕ) (u : ℤ) : Prop where
  left : i ∈ e396_grid_nodes A H
  right : j ∈ e396_grid_nodes A H
  jump : (j:ℤ) = i + e396_grid_jump A H p q u
  left_free : ∀ n : ℕ, n ∈ e396_grid_near A H i ↔
    |(n:ℝ) - e396_grid_node A H i| ≤ (H:ℝ)^2
  right_free : ∀ n : ℕ, n ∈ e396_grid_near A H j ↔
    |(n:ℝ) - e396_grid_node A H j| ≤ (H:ℝ)^2
  move : ∀ m : ℝ, |e396_grid_coord A H i (p*m)| ≤ 1 →
    |e396_grid_coord A H i (p*m)-e396_grid_coord A H j (q*m)| ≤
      1/(B:ℝ) + 16/(H:ℝ)
  back : ∀ m : ℝ, |e396_grid_coord A H j (q*m)| ≤ 1 →
    |e396_grid_coord A H j (q*m)-e396_grid_coord A H i (p*m)| ≤
      1/(B:ℝ) + 16/(H:ℝ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396GridEdge.reverse (h : E396GridEdge A H B i j p q u) :
    E396GridEdge A H B j i q p (-u) :=
  ⟨h.right,h.left,by rw [e396_grid_jump_neg,h.jump]; ring,h.right_free,h.left_free,h.back,h.move⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_mesh_edge (hH : 0 < H) (hA : H ≤ A) (hp : 0 < p) (hq : 0 < q)
    (hb : 0 < B) (hpr : R ≤ p) (hqr : R ≤ q) (hpb : p*B ≤ R*(B+1))
    (hqb : q*B ≤ R*(B+1)) (hu : |u| ≤ 1) (hi : i ∈ e396_grid_core A H B) :
    ∃ j : ℕ, E396GridEdge A H B i j p q u := by
  obtain ⟨j,hj,he,h₁,h₂⟩ := e396_grid_core_jump hH hA hp hq hb hpr hqr hpb hqb hu hi
  have hi' := e396_grid_core_sub A H B hi
  obtain ⟨hl,hr⟩ := mem_Ico.mp hi
  change e396_grid_trim A H B ≤ i at hl
  change i < A/H - e396_grid_trim A H B at hr
  unfold e396_grid_trim at hl hr
  have h₃ : 3*H ≤ i := (Nat.le_add_right _ _).trans hl
  have h₄ : i+3*H ≤ A/H := by
    have h₅ := Nat.lt_sub_iff_add_lt.mp hr
    exact (Nat.add_le_add_left (Nat.le_add_right _ _) _).trans h₅.le
  refine ⟨j,hi',hj,he,fun _ => e396_grid_trim_no_clip hH hA h₃ h₄,
    fun _ => e396_grid_trim_no_clip hH hA h₁ h₂,
    e396_grid_coord_move hH hA hi' hj hp hq hb hpr hqr hpb hqb hu he,?_⟩
  exact e396_grid_coord_move hH hA hj hi' hq hp hb hqr hpr hqb hpb
    (by simpa using hu : |-u| ≤ 1) (by rw [e396_grid_jump_neg,he]; ring)

end
end

                 
section
noncomputable section

variable {ι κ : Type} {v : κ → ℕ} {rat : Bool} (G : E396Nil ι) {d : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.AgreeOne (x' x : ι → ℝ) : Prop := ∀ i, G.w i = 1 → x' i = x i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.mul_one_coord (x y : ι → ℝ) {i : ι} (hi : G.w i = 1) :
    G.mul x y i = x i + y i :=
  G.triangular x y i (fun j hj => by have := G.pos j; omega)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.inv_one_coord (x : ι → ℝ) {i : ι} (hi : G.w i = 1) :
    G.inv x i = -x i := by
  have h := G.mul_one_coord (G.inv x) x hi
  rw [G.inv_mul,Pi.zero_apply] at h
  exact eq_neg_of_add_eq_zero_left h.symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.agreeOne_mul {x' x y' y : ι → ℝ}
    (hx : G.AgreeOne x' x) (hy : G.AgreeOne y' y) :
    G.AgreeOne (G.mul x' y') (G.mul x y) := by
  intro i hi
  rw [G.mul_one_coord x' y' hi,G.mul_one_coord x y hi,hx i hi,hy i hi]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.agreeOne_inv {x' x : ι → ℝ} (hx : G.AgreeOne x' x) :
    G.AgreeOne (G.inv x') (G.inv x) := by
  intro i hi
  rw [G.inv_one_coord _ hi,G.inv_one_coord _ hi,hx i hi]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.top_right (hd : ∀ i, G.w i ≤ d) {c : ι → ℝ}
    (hc : ∀ i, G.w i < d → c i = 0) (x : ι → ℝ) : G.mul x c = x + c := by
  funext i
  exact G.triangular x c i (fun j hj => hc j (hj.trans_le (hd i)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.top_left (hd : ∀ i, G.w i ≤ d) {c : ι → ℝ}
    (hc : ∀ i, G.w i < d → c i = 0) (x : ι → ℝ) : G.mul c x = x + c := by
  funext i
  have he := (G.mul_poly i).top_add (by rintro (j|j) <;> exact G.pos j)
    (Sum.elim (0 : ι → ℝ) x) (Sum.elim c (0 : ι → ℝ))
    (by rintro (j|j) hj; exact hc j (hj.trans_le (hd i)); rfl)
  change G.mul (0+c) (x+0) i = G.mul 0 x i + (G.mul c 0 i - G.mul 0 0 i) at he
  simpa [G.mul_zero,G.zero_mul] using he

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.top_adjust_mul (hd : ∀ i, G.w i ≤ d) {c c' : ι → ℝ}
    (hc : ∀ i, G.w i < d → c i = 0) (hc' : ∀ i, G.w i < d → c' i = 0) (x y : ι → ℝ) :
    G.mul (x+c) (y+c') = G.mul x y + (c+c') := by
  rw [← G.top_left hd hc x,← G.top_right hd hc' y,G.assoc,← G.assoc x y,
    G.top_left hd hc,G.top_right hd hc']
  abel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.top_adjust_inv (hd : ∀ i, G.w i ≤ d) {c : ι → ℝ}
    (hc : ∀ i, G.w i < d → c i = 0) (x : ι → ℝ) :
    G.inv (x+c) = G.inv x + -c := by
  have hn : ∀ i, G.w i < d → (-c) i = 0 := by
    intro i hi
    simp [hc i hi]
  have h := G.top_adjust_mul hd hc hn x (G.inv x)
  rw [G.mul_inv,add_neg_cancel,zero_add] at h
  simpa only [G.inv_mul_cancel,G.mul_zero] using (congrArg (G.mul (G.inv (x+c))) h).symm

                                                                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396Nil.PairIdx (d : ℕ) := {i : ι // G.w i < d} ⊕ {i : ι // 1 < G.w i}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.pairWeight (d : ℕ) : G.PairIdx d → ℕ :=
  Sum.elim (fun i => G.w i) (fun i => G.w i - 1)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.pairWeight_pos (i : G.PairIdx d) : 0 < G.pairWeight d i := by
  rcases i with i|i
  · exact G.pos i
  · exact Nat.sub_pos_of_lt i.property

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.pairWeight_lt (hd : ∀ i, G.w i ≤ d) (i : G.PairIdx d) :
    G.pairWeight d i < d := by
  rcases i with i|i
  · exact i.property
  · change G.w i - 1 < d
    have := i.property
    have := hd i
    omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.pairProj (d : ℕ) (x' x : ι → ℝ) : G.PairIdx d → ℝ :=
  Sum.elim (fun i => x i) (fun i => x' i - x i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.pairBase (d : ℕ) (z : G.PairIdx d → ℝ) (i : ι) : ℝ :=
  if h : G.w i < d then z (.inl ⟨i,h⟩) else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.pairDelta (d : ℕ) (z : G.PairIdx d → ℝ) (i : ι) : ℝ :=
  if h : 1 < G.w i then z (.inr ⟨i,h⟩) else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.pairFirst (d : ℕ) (z : G.PairIdx d → ℝ) : ι → ℝ :=
  G.pairBase d z + G.pairDelta d z

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.pair_agree (z : G.PairIdx d → ℝ) :
    G.AgreeOne (G.pairFirst d z) (G.pairBase d z) := by
  intro i hi
  simp [E396Nil.pairFirst,E396Nil.pairDelta,hi]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.pairProj_section (z : G.PairIdx d → ℝ) :
    G.pairProj d (G.pairFirst d z) (G.pairBase d z) = z := by
  funext i
  rcases i with i|i
  · simp [E396Nil.pairProj,E396Nil.pairBase,i.property]
  · simp [E396Nil.pairProj,E396Nil.pairFirst,E396Nil.pairDelta,i.property]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.pairProj_zero (d : ℕ) : G.pairProj d 0 0 = 0 := by
  funext i
  rcases i with i|i <;> simp [E396Nil.pairProj]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.pairProj_shift {c : ι → ℝ} (hc : ∀ i, G.w i < d → c i = 0)
    (x' x : ι → ℝ) : G.pairProj d (x'+c) (x+c) = G.pairProj d x' x := by
  funext i
  rcases i with i|i
  · simp [E396Nil.pairProj,hc i i.property]
  · simp [E396Nil.pairProj]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.pair_section_proj (d : ℕ) {x' x : ι → ℝ} (hx : G.AgreeOne x' x) :
    ∃ c : ι → ℝ, (∀ i, G.w i < d → c i = 0) ∧
      G.pairFirst d (G.pairProj d x' x) = x' + c ∧
      G.pairBase d (G.pairProj d x' x) = x + c := by
  let c := G.pairBase d (G.pairProj d x' x) - x
  have he : G.pairBase d (G.pairProj d x' x) = x + c := by dsimp [c]; abel
  refine ⟨c,?_,?_,he⟩
  · intro i hi
    simp [c,E396Nil.pairBase,E396Nil.pairProj,hi]
  · unfold E396Nil.pairFirst
    rw [he]
    funext i
    by_cases hi : 1 < G.w i
    · simp [E396Nil.pairDelta,E396Nil.pairProj,hi]
      ring
    · have h : G.w i = 1 := by have := G.pos i; omega
      simp [E396Nil.pairDelta,hi,hx i h]
end
end

             
section
noncomputable section

variable {ι κ : Type} {v : κ → ℕ} {rat : Bool} (G : E396Nil ι) {d : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.pairBase_poly (d : ℕ) :
    E396WMap rat (G.pairWeight d) G.w (G.pairBase d) := by
  intro i
  by_cases h : G.w i < d
  · simp only [E396Nil.pairBase,dite_eq_left h]
    exact .var (w:=G.pairWeight d) (.inl ⟨i,h⟩)
  · simp only [E396Nil.pairBase,dite_eq_right h]
    exact .zero

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.pairDelta_poly (d : ℕ) (i : ι) :
    E396WPoly rat (G.pairWeight d) (G.w i - 1) (fun z => G.pairDelta d z i) := by
  by_cases h : 1 < G.w i
  · simp only [E396Nil.pairDelta,dite_eq_left h]
    exact .var (w:=G.pairWeight d) (.inr ⟨i,h⟩)
  · simp only [E396Nil.pairDelta,dite_eq_right h]
    exact .zero

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.pairFirst_poly (d : ℕ) :
    E396WMap rat (G.pairWeight d) G.w (G.pairFirst d) :=
  fun i => .add (G.pairBase_poly d i) (.mono (G.pairDelta_poly d i) (Nat.sub_le _ _))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.pairSub_poly (d : ℕ) (i : ι) :
    E396WPoly rat (G.pairWeight d) (G.w i - 1)
      (fun z => G.pairFirst d z i - G.pairBase d z i) := by
  simp only [E396Nil.pairFirst,Pi.add_apply,add_sub_cancel_left]
  exact G.pairDelta_poly d i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.pairBase_int {z : G.PairIdx d → ℝ} (hz : e396_intPoint z) :
    e396_intPoint (G.pairBase d z) := by
  intro i
  unfold E396Nil.pairBase
  split
  next h => exact hz (.inl ⟨i,h⟩)
  next _ => exact ⟨0,by simp⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.pairFirst_int {z : G.PairIdx d → ℝ} (hz : e396_intPoint z) :
    e396_intPoint (G.pairFirst d z) := by
  intro i
  obtain ⟨n,hn⟩ := G.pairBase_int hz i
  simp only [E396Nil.pairFirst,E396Nil.pairDelta,Pi.add_apply,← hn]
  split
  next h =>
    obtain ⟨m,hm⟩ := hz (.inr ⟨i,h⟩)
    exact ⟨n+m,by rw [Int.cast_add,hm]⟩
  next _ => exact ⟨n,by simp⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.pairProj_int (d : ℕ) {x' x : ι → ℝ}
    (hx' : e396_intPoint x') (hx : e396_intPoint x) :
    e396_intPoint (G.pairProj d x' x) := by
  rintro (i|i)
  · exact hx i
  · obtain ⟨n,hn⟩ := hx' i
    obtain ⟨m,hm⟩ := hx i
    exact ⟨n-m,by rw [Int.cast_sub,hn,hm]; rfl⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.pairMul (d : ℕ) (z t : G.PairIdx d → ℝ) : G.PairIdx d → ℝ :=
  G.pairProj d (G.mul (G.pairFirst d z) (G.pairFirst d t))
    (G.mul (G.pairBase d z) (G.pairBase d t))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.pairInv (d : ℕ) (z : G.PairIdx d → ℝ) : G.PairIdx d → ℝ :=
  G.pairProj d (G.inv (G.pairFirst d z)) (G.inv (G.pairBase d z))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.pairMul_proj (hd : ∀ i, G.w i ≤ d) {x' x y' y : ι → ℝ}
    (hx : G.AgreeOne x' x) (hy : G.AgreeOne y' y) :
    G.pairMul d (G.pairProj d x' x) (G.pairProj d y' y) =
      G.pairProj d (G.mul x' y') (G.mul x y) := by
  obtain ⟨c,hc,h₁,h₂⟩ := G.pair_section_proj d hx
  obtain ⟨e,he,h₃,h₄⟩ := G.pair_section_proj d hy
  unfold E396Nil.pairMul
  rw [h₁,h₂,h₃,h₄,G.top_adjust_mul hd hc he,G.top_adjust_mul hd hc he]
  exact G.pairProj_shift (fun i hi => by simp [hc i hi,he i hi]) _ _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.pairInv_proj (hd : ∀ i, G.w i ≤ d) {x' x : ι → ℝ}
    (hx : G.AgreeOne x' x) :
    G.pairInv d (G.pairProj d x' x) = G.pairProj d (G.inv x') (G.inv x) := by
  obtain ⟨c,hc,h₁,h₂⟩ := G.pair_section_proj d hx
  unfold E396Nil.pairInv
  rw [h₁,h₂,G.top_adjust_inv hd hc,G.top_adjust_inv hd hc]
  exact G.pairProj_shift (fun i hi => by simp [hc i hi]) _ _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.pairMul_poly (d : ℕ) :
    E396WMap true (Sum.elim (G.pairWeight d) (G.pairWeight d)) (G.pairWeight d)
      (fun z => G.pairMul d (z ∘ Sum.inl) (z ∘ Sum.inr)) := by
  have p := G.pairFirst_poly (rat:=true) d
  have q := G.pairBase_poly (rat:=true) d
  have l := E396WMap.fst (rat:=true) (w:=G.pairWeight d) (v:=G.pairWeight d)
  have r := E396WMap.snd (rat:=true) (w:=G.pairWeight d) (v:=G.pairWeight d)
  rintro (i|i)
  · exact G.mprod (q.comp l) (q.comp r) i
  · exact (G.mul_poly i).diff (t:=1)
      ((p.comp l).pair (p.comp r)) ((q.comp l).pair (q.comp r))
      (by rintro (j|j) hj <;> exact False.elim (Nat.not_lt.mpr (G.pos j) hj))
      (by
        rintro (j|j) _
        · exact (G.pairSub_poly d j).comp l
        · exact (G.pairSub_poly d j).comp r)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.pairInv_poly (d : ℕ) :
    E396WMap true (G.pairWeight d) (G.pairWeight d) (G.pairInv d) := by
  rintro (i|i)
  · exact G.minv (G.pairBase_poly d) i
  · exact (G.inv_poly i).diff (t:=1) (G.pairFirst_poly d) (G.pairBase_poly d)
      (by intro j hj; exact False.elim (Nat.not_lt.mpr (G.pos j) hj))
      (fun j _ => G.pairSub_poly d j)

                                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.pair (d : ℕ) (hd : ∀ i, G.w i ≤ d) : E396Nil (G.PairIdx d) where
  w := G.pairWeight d
  pos := G.pairWeight_pos
  mul := G.pairMul d
  inv := G.pairInv d
  assoc z t u := by
    have hz := G.pair_agree z
    have ht := G.pair_agree t
    have hu := G.pair_agree u
    rw [← G.pairProj_section z,← G.pairProj_section t,← G.pairProj_section u]
    rw [G.pairMul_proj hd hz ht,G.pairMul_proj hd (G.agreeOne_mul hz ht) hu,
      G.pairMul_proj hd ht hu,G.pairMul_proj hd hz (G.agreeOne_mul ht hu),
      G.assoc,G.assoc]
  zero_mul z := by
    have hz := G.pair_agree z
    rw [← G.pairProj_section z,← G.pairProj_zero d,
      G.pairMul_proj hd (fun _ _ => rfl) hz,G.zero_mul,G.zero_mul]
  mul_zero z := by
    have hz := G.pair_agree z
    rw [← G.pairProj_section z,← G.pairProj_zero d,
      G.pairMul_proj hd hz (fun _ _ => rfl),G.mul_zero,G.mul_zero]
  inv_mul z := by
    have hz := G.pair_agree z
    rw [← G.pairProj_section z,G.pairInv_proj hd hz,
      G.pairMul_proj hd (G.agreeOne_inv hz) hz,G.inv_mul,G.inv_mul,G.pairProj_zero]
  mul_inv z := by
    have hz := G.pair_agree z
    rw [← G.pairProj_section z,G.pairInv_proj hd hz,
      G.pairMul_proj hd hz (G.agreeOne_inv hz),G.mul_inv,G.mul_inv,G.pairProj_zero]
  mul_poly := G.pairMul_poly d
  inv_poly := G.pairInv_poly d
  int_mul hx hy := G.pairProj_int d
    (G.int_mul (G.pairFirst_int hx) (G.pairFirst_int hy))
    (G.int_mul (G.pairBase_int hx) (G.pairBase_int hy))
  int_inv hx := G.pairProj_int d
    (G.int_inv (G.pairFirst_int hx)) (G.int_inv (G.pairBase_int hx))
end
end

                  
section
noncomputable section

variable {ι κ μ : Type} {v : κ → ℕ} {u : μ → ℕ} (G : E396Nil ι) {d : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.pair_mul (hd : ∀ i, G.w i ≤ d) {x' x y' y : ι → ℝ}
    (hx : G.AgreeOne x' x) (hy : G.AgreeOne y' y) :
    (G.pair d hd).mul (G.pairProj d x' x) (G.pairProj d y' y) =
      G.pairProj d (G.mul x' y') (G.mul x y) :=
  G.pairMul_proj hd hx hy

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.pair_inv (hd : ∀ i, G.w i ≤ d) {x' x : ι → ℝ}
    (hx : G.AgreeOne x' x) :
    (G.pair d hd).inv (G.pairProj d x' x) = G.pairProj d (G.inv x') (G.inv x) :=
  G.pairInv_proj hd hx

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.pair_lt (hd : ∀ i, G.w i ≤ d) (i : G.PairIdx d) :
    (G.pair d hd).w i < d := G.pairWeight_lt hd i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.pair_surj (d : ℕ) (z : G.PairIdx d → ℝ) :
    ∃ x' x : ι → ℝ, G.AgreeOne x' x ∧ G.pairProj d x' x = z :=
  ⟨_,_,G.pair_agree z,G.pairProj_section z⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.diff_shift {f : (κ → ℝ) → ℝ} (hf : E396APoly v d f)
    (hv : ∀ i, 0 < v i) (h : κ → ℝ) :
    E396APoly v (d-1) (fun n => f (n+h) - f n) := by
  apply hf.diff (t:=1) (a:=fun n => n+h) (b:=id) _ .id
  · intro j hj
    exact False.elim (Nat.not_lt.mpr (hv j) hj)
  · intro j _
    simp only [Pi.add_apply,id_eq,add_sub_cancel_left]
    exact .num _
  · intro j
    exact .add (.var _) (.num _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.diff_left_right (hv : ∀ i, 0 < v i) {g : (κ → ℝ) → ι → ℝ}
    (hg : E396WMap false v G.w g) (a b : ι → ℝ) (h : κ → ℝ) (i : ι) :
    E396APoly v (G.w i - 1) (fun n => G.mul (G.mul a (g (n+h))) b i - g n i) := by
  have hh : E396WMap false v v (fun n => n + h) := fun j => .add (.var _) (.num _)
  have hc : E396WMap false v G.w (fun n => G.mul a (g (n+h))) :=
    G.mprod (.const a (by simp)) (hg.comp hh)
  have he (j : ι) : E396APoly v (G.w j - 1)
      (fun n => G.mul a (g (n+h)) j - g n j) := by
    have e := (G.mul_poly j).real.diff (t:=1)
      ((E396WMap.const a (by simp)).pair (hg.comp hh)) (E396WMap.zero.pair hg)
      (by rintro (k|k) hk <;> exact False.elim (Nat.not_lt.mpr (G.pos k) hk))
      (by
        rintro (k|k) _
        · exact .num (a k - 0)
        · exact (hg k).diff_shift hv h)
    change E396APoly v (G.w j - 1) (fun n => G.mul a (g (n+h)) j - G.mul 0 (g n) j) at e
    simpa only [G.zero_mul] using e
  have e := (G.mul_poly i).real.diff (t:=1)
    (hc.pair (.const b (by simp))) (hg.pair .zero)
    (by rintro (k|k) hk <;> exact False.elim (Nat.not_lt.mpr (G.pos k) hk))
    (by
      rintro (k|k) _
      · exact he k
      · exact .num (b k - 0))
  change E396APoly v (G.w i - 1)
      (fun n => G.mul (G.mul a (g (n+h))) b i - G.mul (g n) 0 i) at e
  simpa only [G.mul_zero] using e

                                                                                    
                                                                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.pair_orbit (hd : ∀ i, G.w i ≤ d)
    (hv : ∀ i, 0 < v i) {g : (κ → ℝ) → ι → ℝ} (hg : E396WMap false v G.w g)
    (a b : ι → ℝ) (h : κ → ℝ) :
    E396WMap false v (G.pair d hd).w
      (fun n => G.pairProj d (G.mul (G.mul a (g (n+h))) b) (g n)) := by
  rintro (i|i)
  · exact hg i
  · exact G.diff_left_right hv hg a b h i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.pair_translate_agree {a b x' x : ι → ℝ}
    (h : ∀ i, G.w i = 1 → x' i - x i = a i + b i) :
    G.AgreeOne (G.mul (G.mul (G.inv a) x') (G.inv b)) x := by
  intro i hi
  rw [G.mul_one_coord _ _ hi,G.mul_one_coord _ _ hi,
    G.inv_one_coord _ hi,G.inv_one_coord _ hi]
  linarith [h i hi]
end
end

              
section
noncomputable section

variable {ι κ : Type} {G : E396Nil ι} {χ ψ : (ι → ℝ) → ℝ}
    {d r : ℕ} {w : ι → ℕ}

                                                                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Nil.Horiz (G : E396Nil ι) (χ : (ι → ℝ) → ℝ) : Prop where
  poly : ∃ d, E396RPoly G.w d χ
  law : ∀ x y, χ (G.mul x y) = χ x + χ y

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.rat_value (hf : E396RPoly w d χ) {x : ι → ℝ} (hx : e396_ratPoint x) :
    ∃ c : ℚ, (c:ℝ) = χ x := by
  induction hf with
  | const _ ha => exact ha rfl
  | var i => exact hx i
  | add _ _ h₁ h₂ =>
    obtain ⟨a,ha⟩ := h₁
    obtain ⟨b,hb⟩ := h₂
    exact ⟨a+b,by rw [Rat.cast_add,ha,hb]⟩
  | mul _ _ h₁ h₂ =>
    obtain ⟨a,ha⟩ := h₁
    obtain ⟨b,hb⟩ := h₂
    exact ⟨a*b,by rw [Rat.cast_mul,ha,hb]⟩
  | mono _ _ h => exact h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Horiz.continuous (hχ : G.Horiz χ) : Continuous χ :=
  hχ.poly.choose_spec.continuous

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Horiz.rat_value (hχ : G.Horiz χ) {x : ι → ℝ} (hx : e396_ratPoint x) :
    ∃ c : ℚ, (c:ℝ) = χ x := hχ.poly.choose_spec.rat_value hx

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Horiz.zero (hχ : G.Horiz χ) : χ 0 = 0 := by
  have h := hχ.law 0 0
  rw [G.zero_mul] at h
  linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Horiz.inv (hχ : G.Horiz χ) (x : ι → ℝ) : χ (G.inv x) = -χ x := by
  have h := hχ.law (G.inv x) x
  rw [G.inv_mul,hχ.zero] at h
  exact eq_neg_of_add_eq_zero_left h.symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Horiz.sub (hχ : G.Horiz χ) (hψ : G.Horiz ψ) :
    G.Horiz (fun x => χ x - ψ x) := by
  constructor
  · obtain ⟨d,h⟩ := hχ.poly
    obtain ⟨e,k⟩ := hψ.poly
    exact ⟨max d e,(h.mono (le_max_left _ _)).sub (k.mono (le_max_right _ _))⟩
  · intro x y
    rw [hχ.law,hψ.law]
    ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Horiz.comp {H : E396Nil κ} {F : (κ → ℝ) → ι → ℝ}
    (hχ : G.Horiz χ) (hp : E396WMap true H.w G.w F)
    (hm : ∀ x y, F (H.mul x y) = G.mul (F x) (F y)) : H.Horiz (fun x => χ (F x)) := by
  obtain ⟨d,h⟩ := hχ.poly
  exact ⟨⟨d,h.comp hp⟩,fun x y => by rw [hm,hχ.law]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.instCountableHoriz [Finite ι] (G : E396Nil ι) :
    Countable {χ : (ι → ℝ) → ℝ // G.Horiz χ} := by
  choose p hp using fun χ : {χ : (ι → ℝ) → ℝ // G.Horiz χ} =>
    χ.property.poly.choose_spec.rat_repr
  have he : Function.Injective p := by
    intro χ ψ h
    apply Subtype.ext
    funext x
    rw [hp χ,h,hp ψ]
  exact he.countable
end
end

                    
section
noncomputable section

variable {ι : Type} (G : E396Nil ι) {χ : (ι → ℝ) → ℝ} {r : ℕ} {c : ι → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.epow_add (c : ι → ℝ) (s t : ℝ) :
    G.epow c (s+t) = G.mul (G.epow c s) (G.epow c t) := by
  let v : Bool → ℕ := fun _ => 1
  have hl : ∀ i, G.w i < 1 → c i = 0 := fun i hi => False.elim (Nat.not_lt.mpr (G.pos i) hi)
  have he (f : (Bool → ℝ) → ℝ) (h : E396APoly v 1 f) :=
    G.epow_poly (c:=c) (by simp) hl h
  funext i
  have h := (he _ (.add (.var (w:=v) false) (.var (w:=v) true)) i).int_ext
    (G.mprod (he _ (.var (w:=v) false)) (he _ (.var (w:=v) true)) i)
    (fun z hz => by
      obtain ⟨a,ha⟩ := hz false
      obtain ⟨b,hb⟩ := hz true
      dsimp only
      rw [← ha,← hb,← Int.cast_add,G.epow_int,G.epow_int,G.epow_int,add_comm a b,
        zpow_add,Equiv.Perm.mul_apply,G.rtrans_shift c ((G.rtrans c ^ a) 0) b])
  exact congrFun h (fun b => if b then t else s)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.epow_low_real (hl : ∀ i, G.w i < r → c i = 0) (t : ℝ)
    (i : ι) (hi : G.w i ≤ r) : G.epow c t i = t * c i := by
  let v : Unit → ℕ := fun _ => 1
  have h₁ := G.epow_poly (rat:=false) (by simp) (r:=1) (c:=c)
    (fun j hj => False.elim (Nat.not_lt.mpr (G.pos j) hj)) (.var (w:=v) ()) i
  have h₂ : E396APoly v (G.w i) (fun z => z () * c i) :=
    .mono ((E396WPoly.var (rat:=false) (w:=v) ()).mul (.num (d:=0) _)) (G.pos i)
  have h := h₁.int_ext h₂ (fun z hz => by
    obtain ⟨a,ha⟩ := hz ()
    dsimp only
    rw [← ha,G.epow_low hl a i hi])
  exact congrFun h (fun _ => t)


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Horiz.epow_int {G : E396Nil ι} (hχ : G.Horiz χ) (c : ι → ℝ) (z : ℤ) :
    χ (G.epow c z) = z * χ c := by
  induction z using Int.induction_on with
  | zero => simp [G.epow_zero,hχ.zero]
  | succ n ih => rw [G.epow_succ,hχ.law,ih]; push_cast; ring
  | pred n ih =>
    have h := G.epow_succ c (-↑n-1)
    rw [sub_add_cancel] at h
    rw [h,hχ.law] at ih
    push_cast at ih ⊢
    linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Horiz.epow {G : E396Nil ι} (hχ : G.Horiz χ) (c : ι → ℝ) (t : ℝ) :
    χ (G.epow c t) = t * χ c := by
  let v : Unit → ℕ := fun _ => 1
  obtain ⟨d,hd⟩ := hχ.poly
  have h₁ := (hd.real.comp (G.epow_poly (rat:=false) (by simp) (r:=1) (c:=c)
    (fun j hj => False.elim (Nat.not_lt.mpr (G.pos j) hj)) (.var (w:=v) ()))).mono
      (le_max_left d 1)
  have h₂ : E396APoly v (max d 1) (fun z => z () * χ c) :=
    .mono ((E396WPoly.var (rat:=false) (w:=v) ()).mul (.num (d:=0) _)) (le_max_right _ _)
  have h := h₁.int_ext h₂ (fun z hz => by
    obtain ⟨a,ha⟩ := hz ()
    rw [← ha,hχ.epow_int])
  exact congrFun h (fun _ => t)
end
end

                   
section
open Finset
noncomputable section

variable {ι : Type} [DecidableEq ι] {G : E396Nil ι} {χ : (ι → ℝ) → ℝ} {d : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_ratPoint_single (i : ι) : e396_ratPoint (Pi.single i (1:ℝ)) := by
  intro j
  by_cases h : j = i
  · exact ⟨1,by simp [h]⟩
  · exact ⟨0,by simp [h]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.single_low (G : E396Nil ι) (i : ι) (t : ℝ)
    (j : ι) (h : G.w j < G.w i) : (Pi.single i t : ι → ℝ) j = 0 :=
  Pi.single_eq_of_ne (show j ≠ i by intro he; simp [he] at h) _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.epow_single_low (G : E396Nil ι) (i : ι) (t : ℝ)
    (j : ι) (h : G.w j ≤ G.w i) :
    G.epow (Pi.single i 1) t j = (Pi.single i t : ι → ℝ) j := by
  rw [G.epow_low_real (G.single_low i 1) t j h]
  by_cases he : j = i <;> simp [he]

                                                                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Horiz.poly_part (hχ : G.Horiz χ)
    (hd : ∀ i, d < G.w i → χ (Pi.single i 1) = 0) (S : Finset ι)
    (hs : ∀ a ∉ S, ∀ b ∈ S, G.w a ≤ G.w b) :
    ∃ f, E396RPoly G.w d f ∧ ∀ x : ι → ℝ, (∀ a ∉ S, x a = 0) → χ x = f x := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.Nonempty
    · obtain ⟨i,hi,hle⟩ := S.exists_min_image G.w h
      have hh : ∀ a ∉ S.erase i, ∀ b ∈ S.erase i, G.w a ≤ G.w b := by
        intro a ha b hb
        obtain ⟨_,hb'⟩ := mem_erase.mp hb
        by_cases he : a = i
        · rw [he]; exact hle b hb'
        · exact hs a (fun h => ha (mem_erase.mpr ⟨he,h⟩)) b hb'
      obtain ⟨f,hf,hval⟩ := ih (S.erase i) (erase_ssubset hi) hh
      let F := fun x : ι → ℝ => G.mul x (G.epow (Pi.single i 1) (-x i))
      have hp : E396WMap true G.w G.w F :=
        G.mprod .id (G.epow_poly (fun _ => e396_ratPoint_single i) (G.single_low i 1)
          (.neg (.var i)))
      have ht : E396RPoly G.w d (fun x => x i * χ (Pi.single i 1)) := by
        by_cases hiw : G.w i ≤ d
        · obtain ⟨q,hq⟩ := hχ.rat_value (e396_ratPoint_single i)
          rw [← hq]
          exact .mono ((E396WPoly.var (w:=G.w) i).mul (.ratCast (d:=0) q)) hiw
        · simp [hd i (lt_of_not_ge hiw)]
          exact .zero
      refine ⟨_,(hf.comp hp).add ht,?_⟩
      intro x hx
      have hz : ∀ a ∉ S.erase i, F x a = 0 := by
        intro a ha
        have hle' : G.w a ≤ G.w i := by
          by_cases he : a = i
          · exact he ▸ le_rfl
          exact hs a (fun h => ha (mem_erase.mpr ⟨he,h⟩)) i hi
        unfold F
        rw [G.triangular _ _ a (fun j hj => by
          have hji := hj.trans_le hle'
          rw [G.epow_single_low i _ j hji.le,G.single_low i _ j hji]),
          G.epow_single_low i _ a hle']
        by_cases he : a = i
        · simp [he]
        · simp [he,hx a (fun h => ha (mem_erase.mpr ⟨he,h⟩))]
      rw [← hval _ hz]
      unfold F
      rw [hχ.law,hχ.epow]
      ring
    · refine ⟨_,.zero,?_⟩
      intro x hx
      have hx' : x = 0 := funext fun a => hx a (fun h' => h ⟨a,h'⟩)
      rw [hx',hχ.zero]


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Horiz.poly_bounded [Fintype ι] (hχ : G.Horiz χ)
    (hd : ∀ i, d < G.w i → χ (Pi.single i 1) = 0) : E396RPoly G.w d χ := by
  obtain ⟨f,hf,h⟩ := hχ.poly_part hd univ (by simp)
  have he : χ = f := funext fun x => h x (by simp)
  rw [he]
  exact hf

                                                                                   
                                                                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Horiz.lower_idx [Fintype ι] (hχ : G.Horiz χ)
    (h : ∃ x, G.AgreeOne x 0 ∧ χ x ≠ 0) :
    ∃ i : ι, 1 < G.w i ∧ E396RPoly G.w (G.w i) χ ∧
      ∃ c : ℚ, c ≠ 0 ∧ ∀ x t, χ (x + Pi.single i t) = χ x + (c:ℝ)*t := by
  let S := univ.filter (fun i => χ (Pi.single i 1) ≠ 0)
  have hhigh : ∃ i ∈ S, 1 < G.w i := by
    by_contra! hnone
    have hh : E396RPoly G.w 1 χ := hχ.poly_bounded (fun i hi => by
      by_contra h'
      exact hi.not_ge (hnone i (mem_filter.mpr ⟨mem_univ _,h'⟩)))
    obtain ⟨x,hx,hne⟩ := h
    exact hne ((hh.agree x 0 (fun j hj => hx j (by have := G.pos j; omega))).trans hχ.zero)
  obtain ⟨a,ha,ha'⟩ := hhigh
  obtain ⟨i,hi,hi'⟩ := S.exists_max_image G.w ⟨a,ha⟩
  have hp : E396RPoly G.w (G.w i) χ := hχ.poly_bounded (fun j hj => by
    by_contra h'
    exact hj.not_ge (hi' j (mem_filter.mpr ⟨mem_univ _,h'⟩)))
  obtain ⟨c,hc⟩ := hχ.rat_value (e396_ratPoint_single i)
  refine ⟨i,ha'.trans_le (hi' a ha),hp,c,?_,?_⟩
  · intro hzero
    exact (mem_filter.mp hi).2 (by rw [← hc,hzero,Rat.cast_zero])
  · intro x t
    rw [hp.top_add G.pos x _ (G.single_low i t),hχ.zero,sub_zero,
      hp.agree _ (G.epow (Pi.single i 1) t)
        (fun j hj => (G.epow_single_low i t j hj).symm),hχ.epow,hc,mul_comm]
end
end

                 
section
noncomputable section

variable {ι κ : Type} {v : κ → ℕ} {w : ι → ℕ} {rat : Bool} {d r : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.comp_dilate {f : (ι → ℝ) → ℝ} (hf : E396WPoly rat w d f)
    {p : (κ → ℝ) → ι → ℝ}
    (hp : ∀ i, E396WPoly rat v (w i * r) (fun z => p z i)) :
    E396WPoly rat v (d*r) (fun z => f (p z)) := by
  induction hf with
  | const _ ha => rw [Nat.zero_mul]; exact .const _ ha
  | var i => exact hp i
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | mul _ _ h₁ h₂ => rw [Nat.add_mul]; exact h₁.mul h₂
  | mono _ h h₁ => exact .mono h₁ (Nat.mul_le_mul_right _ h)

variable (G : E396Nil ι)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.agreeOne_refl (x : ι → ℝ) : G.AgreeOne x x := fun _ _ => rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.agreeOne_swap (x y : ι → ℝ) :
    G.AgreeOne (G.mul x y) (G.mul y x) := by
  intro i hi
  rw [G.mul_one_coord _ _ hi,G.mul_one_coord _ _ hi,add_comm]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.pairDiag_poly (hd : ∀ i, G.w i ≤ d) :
    E396WMap true G.w (G.pair d hd).w (fun x => G.pairProj d x x) := by
  rintro (i|i)
  · exact .var i.val
  · simp only [E396Nil.pairProj,Sum.elim_inr,sub_self]
    exact .zero

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.pairProj_dilate (hd : ∀ i, G.w i ≤ d)
    {x y : (κ → ℝ) → ι → ℝ} (hx : E396WMap rat v G.w x) (hy : E396WMap rat v G.w y)
    (i : G.PairIdx d) :
    E396WPoly rat v ((G.pair d hd).w i * 2) (fun z => G.pairProj d (x z) (y z) i) := by
  rcases i with i|i
  · exact .mono (hy i) (show G.w i ≤ G.w i * 2 by omega)
  · exact .mono ((hx i).sub (hy i)) (show G.w i ≤ (G.w i - 1) * 2 by
      have := i.property
      omega)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.pairChar (η : (G.PairIdx d → ℝ) → ℝ) (x y : ι → ℝ) : ℝ :=
  η (G.pairProj d x y) - η (G.pairProj d y y)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.pairSkew (η : (G.PairIdx d → ℝ) → ℝ) (x y : ι → ℝ) : ℝ :=
  G.pairChar η (G.mul x y) (G.mul y x)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.pairChar_refl (η : (G.PairIdx d → ℝ) → ℝ) (x : ι → ℝ) :
    G.pairChar η x x = 0 := sub_self _

variable {G} {hd : ∀ i, G.w i ≤ d} {η : (G.PairIdx d → ℝ) → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Horiz.pairDiag (hη : (G.pair d hd).Horiz η) :
    G.Horiz (fun x => η (G.pairProj d x x)) :=
  hη.comp (G.pairDiag_poly hd)
    (fun x y => (G.pair_mul hd (G.agreeOne_refl x) (G.agreeOne_refl y)).symm)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Horiz.pairChar_poly (hη : (G.pair d hd).Horiz η)
    {x y : (κ → ℝ) → ι → ℝ} (hx : E396WMap true v G.w x) (hy : E396WMap true v G.w y) :
    ∃ r, E396RPoly v r (fun z => G.pairChar η (x z) (y z)) := by
  obtain ⟨e,he⟩ := hη.poly
  exact ⟨e*2,(he.comp_dilate (p:=fun z => G.pairProj d (x z) (y z))
    (G.pairProj_dilate hd hx hy)).sub
    (he.comp_dilate (p:=fun z => G.pairProj d (y z) (y z)) (G.pairProj_dilate hd hy hy))⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Horiz.pairChar_mul (hη : (G.pair d hd).Horiz η)
    {a b x y : ι → ℝ} (ha : G.AgreeOne a b) (hx : G.AgreeOne x y) :
    G.pairChar η (G.mul a x) (G.mul b y) = G.pairChar η a b + G.pairChar η x y := by
  unfold E396Nil.pairChar
  rw [← G.pair_mul hd ha hx,← G.pair_mul hd (G.agreeOne_refl b) (G.agreeOne_refl y),
    hη.law,hη.law]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Horiz.pairChar_inv (hη : (G.pair d hd).Horiz η)
    {x y : ι → ℝ} (hx : G.AgreeOne x y) :
    G.pairChar η (G.inv x) (G.inv y) = - G.pairChar η x y := by
  unfold E396Nil.pairChar
  rw [← G.pair_inv hd hx,← G.pair_inv hd (G.agreeOne_refl y),hη.inv,hη.inv]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Horiz.pairChar_right (hη : (G.pair d hd).Horiz η)
    {x y : ι → ℝ} (hx : G.AgreeOne x y) (a : ι → ℝ) :
    G.pairChar η (G.mul x a) (G.mul y a) = G.pairChar η x y := by
  rw [hη.pairChar_mul hx (G.agreeOne_refl a),G.pairChar_refl,add_zero]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Horiz.pairChar_left (hη : (G.pair d hd).Horiz η)
    {x y : ι → ℝ} (hx : G.AgreeOne x y) (a : ι → ℝ) :
    G.pairChar η (G.mul a x) (G.mul a y) = G.pairChar η x y := by
  rw [hη.pairChar_mul (G.agreeOne_refl a) hx,G.pairChar_refl,zero_add]


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Horiz.pairChar_trans (hη : (G.pair d hd).Horiz η)
    {x y z : ι → ℝ} (h : G.AgreeOne x y) (k : G.AgreeOne y z) :
    G.pairChar η x z = G.pairChar η x y + G.pairChar η y z := by
  have he := hη.pairChar_mul (G.agreeOne_mul h (G.agreeOne_refl (G.inv y))) k
  rw [hη.pairChar_right h,G.mul_inv,G.zero_mul,G.assoc,G.inv_mul,G.mul_zero] at he
  exact he

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Horiz.pairChar_symm (hη : (G.pair d hd).Horiz η)
    {x y : ι → ℝ} (h : G.AgreeOne x y) :
    G.pairChar η y x = -G.pairChar η x y := by
  have he := hη.pairChar_trans (show G.AgreeOne y x from fun i hi => (h i hi).symm) h
  rw [G.pairChar_refl] at he
  exact eq_neg_of_add_eq_zero_left he.symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Horiz.pairSkew_flip (hη : (G.pair d hd).Horiz η) (x y : ι → ℝ) :
    G.pairSkew η y x = -G.pairSkew η x y :=
  hη.pairChar_symm (G.agreeOne_swap x y)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Horiz.pairSkew_mul_left (hη : (G.pair d hd).Horiz η)
    (x y z : ι → ℝ) :
    G.pairSkew η (G.mul x y) z = G.pairSkew η x z + G.pairSkew η y z := by
  have hx := G.agreeOne_refl x
  have hy := G.agreeOne_refl y
  have h₁ := G.agreeOne_mul hx (G.agreeOne_swap y z)
  have h₂ := G.agreeOne_mul (G.agreeOne_swap x z) hy
  rw [G.assoc,G.assoc] at h₂
  unfold E396Nil.pairSkew
  rw [G.assoc x y z,hη.pairChar_trans h₁ h₂,hη.pairChar_left (G.agreeOne_swap y z),
    ← G.assoc x z y,← G.assoc z x y,hη.pairChar_right (G.agreeOne_swap x z),add_comm]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Horiz.pairSkew_mul_right (hη : (G.pair d hd).Horiz η)
    (x y z : ι → ℝ) :
    G.pairSkew η x (G.mul y z) = G.pairSkew η x y + G.pairSkew η x z := by
  rw [hη.pairSkew_flip (G.mul y z) x,hη.pairSkew_mul_left,
    hη.pairSkew_flip x y,hη.pairSkew_flip x z]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Horiz.pairSkew_eq_right (hη : (G.pair d hd).Horiz η)
    (x : ι → ℝ) {y z : ι → ℝ} (h : G.AgreeOne y z) :
    G.pairSkew η x y = G.pairSkew η x z := by
  have h₁ := hη.pairChar_trans (G.agreeOne_mul (G.agreeOne_refl x) h) (G.agreeOne_swap x z)
  have h₂ := hη.pairChar_trans (G.agreeOne_swap x y) (G.agreeOne_mul h (G.agreeOne_refl x))
  rw [hη.pairChar_left h] at h₁
  rw [hη.pairChar_right h] at h₂
  unfold E396Nil.pairSkew
  linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Horiz.pairSkew_eq_left (hη : (G.pair d hd).Horiz η)
    {x y : ι → ℝ} (h : G.AgreeOne x y) (z : ι → ℝ) :
    G.pairSkew η x z = G.pairSkew η y z := by
  rw [hη.pairSkew_flip z x,hη.pairSkew_flip z y,hη.pairSkew_eq_right z h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Horiz.pairSkew_horiz (hη : (G.pair d hd).Horiz η)
    {y : ι → ℝ} (hy : e396_ratPoint y) :
    G.Horiz (fun x => G.pairSkew η x y) :=
  ⟨hη.pairChar_poly (G.mprod .id (.const _ (fun _ => hy))) (G.mprod (.const _ (fun _ => hy)) .id),
    fun x z => hη.pairSkew_mul_left x z y⟩
end
end

                   
section
open Finset
noncomputable section

variable {ι : Type} (G : E396Nil ι) {d : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396Nil.FirstIdx := {i : ι // G.w i = 1}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.firstProj (x : ι → ℝ) (i : G.FirstIdx) : ℝ := x i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.firstSec (v : G.FirstIdx → ℝ) (i : ι) : ℝ :=
  if hi : G.w i = 1 then v ⟨i,hi⟩ else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.firstProj_sec (v : G.FirstIdx → ℝ) :
    G.firstProj (G.firstSec v) = v := by
  funext i
  simp [E396Nil.firstProj,E396Nil.firstSec,i.property]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.firstSec_zero : G.firstSec 0 = 0 := by
  funext i
  simp [E396Nil.firstSec]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.firstSec_agree (x : ι → ℝ) : G.AgreeOne x (G.firstSec (G.firstProj x)) := by
  intro i hi
  simp [E396Nil.firstSec,E396Nil.firstProj,hi]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.firstProj_mul (x y : ι → ℝ) :
    G.firstProj (G.mul x y) = G.firstProj x + G.firstProj y := by
  funext i
  exact G.mul_one_coord x y i.property

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.firstProj_inv (x : ι → ℝ) :
    G.firstProj (G.inv x) = -G.firstProj x := by
  funext i
  exact G.inv_one_coord x i.property

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.firstProj_eq {x y : ι → ℝ} : G.firstProj x = G.firstProj y ↔ G.AgreeOne x y :=
  ⟨fun h i hi => congrFun h ⟨i,hi⟩,fun h => funext fun i => h i i.property⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.firstProj_poly :
    E396WMap true G.w (fun _ => 1) G.firstProj := by
  intro i
  exact .mono (.var i.val) i.property.le

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.firstSec_poly :
    E396WMap true (fun _ => 1) G.w G.firstSec := by
  intro i
  by_cases hi : G.w i = 1
  · simp only [E396Nil.firstSec,dite_eq_left hi]
    exact .mono (.var (w:=fun _ : G.FirstIdx => 1) ⟨i,hi⟩) hi.ge
  · simp only [E396Nil.firstSec,dite_eq_right hi]
    exact .zero


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.firstSec_int {v : G.FirstIdx → ℝ} (hv : e396_intPoint v) :
    e396_intPoint (G.firstSec v) := by
  intro i
  by_cases hi : G.w i = 1
  · simp only [E396Nil.firstSec,dite_eq_left hi]
    exact hv ⟨i,hi⟩
  · exact ⟨0,by simp [E396Nil.firstSec,hi]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.firstSec_rat {v : G.FirstIdx → ℝ} (hv : e396_ratPoint v) :
    e396_ratPoint (G.firstSec v) :=
  fun i => (G.firstSec_poly i).rat_value hv

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.firstSec_continuous : Continuous G.firstSec :=
  continuous_pi fun i => (G.firstSec_poly i).continuous

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.pairProj_continuous (d : ℕ) :
    Continuous (fun z : (ι → ℝ) × (ι → ℝ) => G.pairProj d z.1 z.2) := by
  refine continuous_pi ?_
  rintro (i|i)
  · exact (continuous_apply i.val).comp continuous_snd
  · exact ((continuous_apply i.val).comp continuous_fst).sub
      ((continuous_apply i.val).comp continuous_snd)

variable {G} {hd : ∀ i, G.w i ≤ d} {η : (G.PairIdx d → ℝ) → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Horiz.pairSkew_cont (hη : (G.pair d hd).Horiz η) (x : ι → ℝ) :
    Continuous (G.pairSkew η x) := by
  have hc : Continuous (fun y => G.mul x y) :=
    G.continuous_mul.comp (continuous_const.prodMk continuous_id)
  have he : Continuous (fun y => G.mul y x) :=
    G.continuous_mul.comp (continuous_id.prodMk continuous_const)
  exact (hη.continuous.comp ((G.pairProj_continuous d).comp (hc.prodMk he))).sub
    (hη.continuous.comp ((G.pairProj_continuous d).comp (he.prodMk he)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Horiz.pairSkew_linear (hη : (G.pair d hd).Horiz η) (x : ι → ℝ) :
    ∃ L : (G.FirstIdx → ℝ) →L[ℝ] ℝ, ∀ y, G.pairSkew η x y = L (G.firstProj y) := by
  let f : (G.FirstIdx → ℝ) →+ ℝ := {
    toFun := fun v => G.pairSkew η x (G.firstSec v)
    map_zero' := by
      simp only [G.firstSec_zero,E396Nil.pairSkew,G.zero_mul,G.mul_zero,G.pairChar_refl]
    map_add' := by
      intro v w
      rw [← hη.pairSkew_mul_right]
      exact hη.pairSkew_eq_right x (G.firstProj_eq.mp (by
        rw [G.firstProj_sec,G.firstProj_mul,G.firstProj_sec,G.firstProj_sec])) }
  exact ⟨f.toRealLinearMap ((hη.pairSkew_cont x).comp G.firstSec_continuous),
    fun y => hη.pairSkew_eq_right x (G.firstSec_agree y)⟩
end
end

                
section
open Finset
noncomputable section

variable {ι : Type} {G : E396Nil ι} {d : ℕ} {hd : ∀ i, G.w i ≤ d}
    {η : (G.PairIdx d → ℝ) → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Horiz.pairSkew_sum [Fintype ι] [DecidableEq ι]
    (hη : (G.pair d hd).Horiz η) (x y : ι → ℝ) :
    G.pairSkew η x y =
      ∑ i : G.FirstIdx, G.pairSkew η x (G.firstSec (Pi.single i 1)) * y i := by
  obtain ⟨L,hL⟩ := hη.pairSkew_linear x
  rw [hL y,← Finset.univ_sum_single (G.firstProj y),map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he : Pi.single i (G.firstProj y i) = (y i) • (Pi.single i 1 : G.FirstIdx → ℝ) := by
    funext j
    by_cases h : j = i <;> simp [h,E396Nil.firstProj]
  rw [he,map_smul,hL,G.firstProj_sec,smul_eq_mul,mul_comm]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Horiz.pairSkew_first [DecidableEq ι]
    (hη : (G.pair d hd).Horiz η) (i : G.FirstIdx) :
    G.Horiz (fun x => G.pairSkew η x (G.firstSec (Pi.single i 1))) :=
  hη.pairSkew_horiz (G.firstSec_rat (e396_ratPoint_single i))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Horiz.pairSkew_vanish [Fintype ι] [DecidableEq ι]
    (hη : (G.pair d hd).Horiz η)
    (hz : ∀ i : G.FirstIdx, (fun x => G.pairSkew η x (G.firstSec (Pi.single i 1))) = 0) :
    ∀ x y, G.pairSkew η x y = 0 := by
  intro x y
  rw [hη.pairSkew_sum]
  exact Finset.sum_eq_zero (fun i _ => by rw [congrFun (hz i) x]; simp)
end
end

                  
section
noncomputable section

variable {ι : Type} {G : E396Nil ι} {d : ℕ} {hd : ∀ i, G.w i ≤ d}
    {η : (G.PairIdx d → ℝ) → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Horiz.pairChar_untranslate (hη : (G.pair d hd).Horiz η)
    {x y a b : ι → ℝ} (h : G.AgreeOne y (G.mul (G.mul a x) b)) :
    G.pairChar η (G.mul (G.mul (G.inv a) y) (G.inv b)) x =
      G.pairChar η y (G.mul (G.mul a x) b) := by
  have he := hη.pairChar_right (G.agreeOne_mul (G.agreeOne_refl (G.inv a)) h) (G.inv b)
  rw [hη.pairChar_left h,← G.assoc (G.inv a) (G.mul a x),
    G.inv_mul_cancel,G.mul_inv_right] at he
  exact he


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Horiz.pair_split (hη : (G.pair d hd).Horiz η)
    {x y a b c : ι → ℝ} (hy : G.AgreeOne y (G.mul x c))
    (hc : G.AgreeOne c (G.mul a b)) :
    η (G.pairProj d (G.mul (G.mul (G.inv a) y) (G.inv b)) x) =
      η (G.pairProj d x x) + G.pairChar η y (G.mul x c) +
        G.pairSkew η x a + G.pairChar η c (G.mul a b) := by
  have h₁ := G.agreeOne_mul (G.agreeOne_refl x) hc
  have h₂ := G.agreeOne_mul (G.agreeOne_swap x a) (G.agreeOne_refl b)
  rw [G.assoc x a b] at h₂
  have h₃ : G.AgreeOne (G.mul x c) (G.mul (G.mul a x) b) :=
    fun i hi => (h₁ i hi).trans (h₂ i hi)
  have h₄ : G.AgreeOne y (G.mul (G.mul a x) b) := fun i hi => (hy i hi).trans (h₃ i hi)
  have he := hη.pairChar_untranslate h₄
  rw [hη.pairChar_trans hy h₃,hη.pairChar_trans h₁ h₂,hη.pairChar_left hc,
    ← G.assoc x a b,hη.pairChar_right (G.agreeOne_swap x a)] at he
  unfold E396Nil.pairSkew
  exact (sub_eq_iff_eq_add.mp he).trans (by ring)
end
end

                   
section
open Finset
noncomputable section

variable {ι : Type} {G : E396Nil ι} {d : ℕ} {hd : ∀ i, G.w i ≤ d}
    {η : (G.PairIdx d → ℝ) → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.pairEq (G : E396Nil ι) (η : (G.PairIdx d → ℝ) → ℝ) (x y : ι → ℝ) : Prop :=
  G.AgreeOne x y ∧ G.pairChar η x y = 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.pairEq_refl (G : E396Nil ι) (η : (G.PairIdx d → ℝ) → ℝ) (x : ι → ℝ) :
    G.pairEq η x x := ⟨G.agreeOne_refl x,G.pairChar_refl η x⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Horiz.pairEq_trans (hη : (G.pair d hd).Horiz η) {x y z : ι → ℝ}
    (h : G.pairEq η x y) (k : G.pairEq η y z) : G.pairEq η x z :=
  ⟨fun i hi => (h.1 i hi).trans (k.1 i hi),
    by rw [hη.pairChar_trans h.1 k.1,h.2,k.2,add_zero]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Horiz.pairEq_mul (hη : (G.pair d hd).Horiz η) {x y z w : ι → ℝ}
    (h : G.pairEq η x y) (k : G.pairEq η z w) :
    G.pairEq η (G.mul x z) (G.mul y w) :=
  ⟨G.agreeOne_mul h.1 k.1,by rw [hη.pairChar_mul h.1 k.1,h.2,k.2,add_zero]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Horiz.pairEq_interchange (hη : (G.pair d hd).Horiz η)
    (hz : ∀ x y, G.pairSkew η x y = 0) (a b x y : ι → ℝ) :
    G.pairEq η (G.mul (G.mul a b) (G.mul x y)) (G.mul (G.mul a x) (G.mul b y)) := by
  have he : G.pairEq η (G.mul b x) (G.mul x b) := ⟨G.agreeOne_swap b x,hz b x⟩
  have h := hη.pairEq_mul (G.pairEq_refl η a) (hη.pairEq_mul he (G.pairEq_refl η y))
  simpa only [G.assoc] using h


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Horiz.pairSection_part [DecidableEq ι] (hη : (G.pair d hd).Horiz η)
    (hz : ∀ x y, G.pairSkew η x y = 0) (S : Finset ι)
    (hS : ∀ i ∈ S, G.w i = 1) :
    ∃ s : (ι → ℝ) → ι → ℝ, E396WMap true G.w G.w s ∧
      (∀ x i, G.w i = 1 → s x i = if i ∈ S then x i else 0) ∧
      (∀ x y, G.AgreeOne x y → s x = s y) ∧
      ∀ x y, G.pairEq η (s (G.mul x y)) (G.mul (s x) (s y)) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0,.zero,by simp,fun _ _ _ => rfl,?_⟩
    intro x y
    rw [G.zero_mul]
    exact G.pairEq_refl _ _
  | @insert i S hi ih =>
    obtain ⟨s,hp,hs,he,hq⟩ := ih (fun j hj => hS j (mem_insert_of_mem hj))
    let e := (Pi.single i 1 : ι → ℝ)
    have hw := hS i (mem_insert_self i S)
    refine ⟨fun x => G.mul (s x) (G.epow e (x i)),
      G.mprod hp (G.epow_poly (fun _ => e396_ratPoint_single i) (G.single_low i 1)
        (.var i)),?_,?_,?_⟩
    · intro x j hj
      dsimp only
      rw [G.mul_one_coord _ _ hj,hs x j hj]
      unfold e
      rw [G.epow_single_low i _ j (hj.le.trans hw.ge)]
      by_cases h : j = i
      · simp [h,hi]
      · simp [h]
    · intro x y h
      dsimp only
      rw [he x y h,h i hw]
    · intro x y
      dsimp only
      rw [G.mul_one_coord x y hw,G.epow_add]
      exact hη.pairEq_trans (hη.pairEq_mul (hq x y) (G.pairEq_refl η _))
        (hη.pairEq_interchange hz _ _ _ _)


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Horiz.pair_extension [Fintype ι] (hη : (G.pair d hd).Horiz η)
    (hz : ∀ x y, G.pairSkew η x y = 0) :
    ∃ Q, G.Horiz Q ∧ ∀ x y, G.AgreeOne x y → G.pairChar η x y = Q x - Q y := by
  classical
  let S := univ.filter (fun i => G.w i = 1)
  obtain ⟨s,hp,hs,he,hq⟩ := hη.pairSection_part hz S (fun _ hi => (mem_filter.mp hi).2)
  have hc (x : ι → ℝ) : G.AgreeOne x (s x) := by
    intro i hi
    rw [hs x i hi,if_pos (show i ∈ S from mem_filter.mpr ⟨mem_univ _,hi⟩)]
  let Q := fun x => G.pairChar η x (s x)
  refine ⟨Q,⟨hη.pairChar_poly .id hp,?_⟩,?_⟩
  · intro x y
    have e := hη.pairChar_trans (hc (G.mul x y)) (hq x y).1
    rw [(hq x y).2,add_zero,hη.pairChar_mul (hc x) (hc y)] at e
    exact e.symm
  · intro x y h
    have e := hη.pairChar_trans h (hc y)
    rw [← he x y h] at e
    unfold Q
    rw [he x y h] at e ⊢
    linarith
end
end

              
section
open Finset

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_wdist (x : ℝ) : ℝ := ‖(x : UnitAddCircle)‖

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wdist_nonneg (x : ℝ) : 0 ≤ e396_wdist x := norm_nonneg _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wdist_eq (x : ℝ) : e396_wdist x = |x - (round x : ℝ)| :=
  UnitAddCircle.norm_eq

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wdist_add (x y : ℝ) :
    e396_wdist (x + y) ≤ e396_wdist x + e396_wdist y := by
  unfold e396_wdist
  rw [AddCircle.coe_add]
  exact norm_add_le _ _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wdist_sub (x y : ℝ) :
    e396_wdist (x - y) ≤ e396_wdist x + e396_wdist y := by
  unfold e396_wdist
  rw [AddCircle.coe_sub]
  exact norm_sub_le _ _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wdist_sum {α : Type*} (S : Finset α) (f : α → ℝ) :
    e396_wdist (∑ j ∈ S, f j) ≤ ∑ j ∈ S, e396_wdist (f j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [e396_wdist_eq]
  | insert j S hj ih =>
    rw [sum_insert hj, sum_insert hj]
    exact (e396_wdist_add _ _).trans (add_le_add le_rfl ih)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wdist_mul (m : ℕ) (x : ℝ) :
    e396_wdist ((m : ℝ)*x) ≤ m * e396_wdist x := by
  unfold e396_wdist
  rw [← nsmul_eq_mul, AddCircle.coe_nsmul]
  exact norm_nsmul_le

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wdist_multiples (x ε : ℝ) (M : ℕ) (hM : 0 < M) (he : ε ≤ 1/4)
    (h : ∀ m : ℕ, m ≤ M → e396_wdist ((m:ℝ)*x) ≤ ε) :
    M * e396_wdist x ≤ ε := by
  let y := x - (round x : ℝ)
  have heq : ∀ m : ℕ, e396_wdist ((m:ℝ)*y) = e396_wdist ((m:ℝ)*x) := by
    intro m
    simp only [e396_wdist_eq, y, mul_sub]
    rw [show (m:ℝ) * (round x : ℝ) = ((m * round x : ℤ) : ℝ) by push_cast; rfl,
      round_sub_intCast, Int.cast_sub, sub_sub_sub_cancel_right]
  have hy : |y| ≤ ε := by simpa [e396_wdist_eq,y] using h 1 hM
  have ha (m : ℕ) (hm : m ≤ M) : (m:ℝ) * |y| ≤ ε := by
    induction m with
    | zero => simpa using (abs_nonneg y).trans hy
    | succ m ih =>
      have hh := h (m+1) hm
      rw [← heq] at hh
      unfold e396_wdist at hh
      rw [(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2,
        abs_mul, Nat.abs_cast] at hh
      · exact hh
      rw [abs_mul, Nat.abs_cast, Nat.cast_add, Nat.cast_one, abs_one]
      linarith only [ih (by omega),hy,he]
  rw [e396_wdist_eq]
  exact ha M le_rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wdist_collision {N L : ℕ} (H : Finset ℕ) (hH : H ⊆ range N)
    (hL : 2*N < H.card*L) (m : ℕ) (hm : L*m ≤ N) :
    ∃ a ∈ H, ∃ b ∈ H, ∃ d : ℕ, 0 < d ∧ d ≤ L ∧ a + d*m = b := by
  have hm' : Finset.card (range (2*N)) < Finset.card (H ×ˢ range L) := by
    simpa using hL
  have hmap : Set.MapsTo (fun k : ℕ × ℕ => k.1 + k.2 * m)
      (↑(H ×ˢ range L)) (↑(range (2*N))) := by
    intro k hk
    obtain ⟨ha,hb⟩ := mem_product.mp hk
    have := mem_range.mp (hH ha)
    have hbm := (Nat.mul_le_mul_right m (mem_range.mp hb).le).trans hm
    exact mem_range.mpr (by dsimp; omega)
  obtain ⟨⟨a,u⟩,hau,⟨b,v⟩,hbv,hne,he⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to hm' hmap
  simp only [mem_product, mem_range] at hau hbv
  change a + u*m = b + v*m at he
  rcases lt_trichotomy u v with hl|hl|hl
  · exact ⟨b,hbv.1,a,hau.1,v-u,by omega,by omega,by
      rw [Nat.sub_mul]; have := Nat.mul_le_mul_right m hl.le; omega⟩
  · subst v
    exact False.elim (hne (Prod.ext (by dsimp; omega) rfl))
  · exact ⟨a,hau.1,b,hbv.1,u-v,by omega,by omega,by
      rw [Nat.sub_mul]; have := Nat.mul_le_mul_right m hl.le; omega⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wdist_many {N L : ℕ} (H : Finset ℕ) (hH : H ⊆ range N)
    (hL : 2*N < H.card*L) (hl : 0 < L) (hn : 2*L ≤ N)
    (x y W C : ℝ) (hw : 0 < W) (hc : 0 ≤ C) (he : 8 * L.factorial * C ≤ W)
    (h : ∀ m ∈ H, e396_wdist ((m:ℝ)*x - y) * W ≤ C) :
    e396_wdist ((L.factorial:ℝ)*x) * (N * W) ≤ 4 * L * L.factorial * C := by
  let M := N/L
  have hm : 0 < M := Nat.div_pos (by omega) hl
  have hb (m : ℕ) (hm' : m ≤ M) :
      e396_wdist ((m:ℝ)*((L.factorial:ℝ)*x)) ≤ 2 * L.factorial * C / W := by
    obtain ⟨a,ha,b,hb,d,hd,hdl,hab⟩ := e396_wdist_collision H hH hL m
      ((Nat.mul_le_mul_left L hm').trans (Nat.mul_div_le N L))
    have hac : (a:ℝ) + d*m = b := by exact_mod_cast hab
    obtain ⟨e,he'⟩ := Nat.dvd_factorial hd hdl
    have hee : e ≤ L.factorial := by
      rw [he']
      exact Nat.le_mul_of_pos_left e hd
    have hcalc : (m:ℝ) * ((L.factorial:ℝ)*x) =
        e * (((b:ℝ)*x-y) - ((a:ℝ)*x-y)) := by
      rw [← hac, he', Nat.cast_mul]; ring
    rw [hcalc]
    apply (e396_wdist_mul e _).trans
    apply (mul_le_mul_of_nonneg_left (e396_wdist_sub _ _) (Nat.cast_nonneg e)).trans
    rw [le_div_iff₀ hw,mul_assoc,add_mul]
    have hec : (e:ℝ) ≤ L.factorial := by exact_mod_cast hee
    calc
      _ ≤ (e:ℝ) * (C + C) := mul_le_mul_of_nonneg_left (add_le_add (h b hb) (h a ha))
        (Nat.cast_nonneg e)
      _ ≤ (L.factorial:ℝ) * (C + C) := by gcongr
      _ = _ := by ring
  have hsmall : 2 * L.factorial * C / W ≤ 1/4 := by
    rw [div_le_iff₀ hw]
    linarith only [he]
  have hmain := (le_div_iff₀ hw).mp (e396_wdist_multiples _ _ M hm hsmall hb)
  have hlm : N ≤ 2 * L * M := by
    have := Nat.lt_mul_div_succ N hl
    change N < L * (M+1) at this
    have h := Nat.mul_le_mul_left L (show M+1 ≤ 2*M by omega)
    rw [show 2*L*M = L*(2*M) by ring]
    exact this.le.trans h
  have hlm' : (N:ℝ) ≤ 2 * L * M := by exact_mod_cast hlm
  calc
    _ ≤ e396_wdist ((L.factorial:ℝ)*x) * (2 * L * M * W) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlm' hw.le)
        (e396_wdist_nonneg _)
    _ = 2 * L * (M * e396_wdist ((L.factorial:ℝ)*x) * W) := by ring
    _ ≤ 2 * L * (2 * L.factorial * C) := mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = _ := by ring
end

              
section
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_wdeg (j : ι → ℕ) := ∑ i, j i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_windices (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ) : Finset (ι → ℕ) :=
  (Fintype.piFinset (fun _ : ι => range (d+1))).filter fun j => e396_wdeg j ≤ d

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_wbox (N : ι → ℕ) : Finset (ι → ℕ) :=
  Fintype.piFinset fun i => range (N i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_wprod (j : ι → ℕ) (x : ι → ℝ) := ∏ i, x i ^ j i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_wweight (N j : ι → ℕ) :=
  e396_wprod j fun i => (N i : ℝ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_wpoly (d : ℕ) (a : (ι → ℕ) → ℝ) (x : ι → ℝ) :=
  ∑ j ∈ e396_windices ι d, a j * e396_wprod j x

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_wcoeffs (d : ℕ) (a : (ι → ℕ) → ℝ) : Prop :=
  ∀ j, d < e396_wdeg j → a j = 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_wdiff (d : ℕ) (a : (ι → ℕ) → ℝ) (i : ι) (h : ℕ) (j : ι → ℕ) :=
  ∑ r ∈ range (d+1), (h : ℝ)^(r+1) * ((j i + (r+1)).choose (r+1) : ℝ) *
    a (j + Pi.single i (r+1))

omit [DecidableEq ι] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wdeg_ge (j : ι → ℕ) (i : ι) : j i ≤ e396_wdeg j :=
  Finset.single_le_sum (f:=j) (fun _ _ => Nat.zero_le _) (mem_univ i)

omit [DecidableEq ι] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wdeg_eq_zero {j : ι → ℕ} : e396_wdeg j = 0 ↔ j = 0 := by
  constructor
  · intro h
    funext i
    exact Nat.eq_zero_of_le_zero ((e396_wdeg_ge j i).trans h.le)
  · rintro rfl; simp [e396_wdeg]

omit [DecidableEq ι] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wdeg_add (j k : ι → ℕ) :
    e396_wdeg (j+k) = e396_wdeg j + e396_wdeg k := by
  simp [e396_wdeg,sum_add_distrib]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wdeg_single (i : ι) (r : ℕ) :
    e396_wdeg (Pi.single i r) = r := by
  simp [e396_wdeg, Pi.single_apply]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wdeg_inc (j : ι → ℕ) (i : ι) (r : ℕ) :
    e396_wdeg (j+Pi.single i r) = e396_wdeg j + r := by
  rw [e396_wdeg_add,e396_wdeg_single]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_windices_mem {j : ι → ℕ} {d : ℕ} :
    j ∈ e396_windices ι d ↔ e396_wdeg j ≤ d := by
  rw [e396_windices,mem_filter,Fintype.mem_piFinset]
  exact ⟨And.right,fun h => ⟨fun i => mem_range.mpr
    (Nat.lt_succ_of_le ((e396_wdeg_ge j i).trans h)), h⟩⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wbox_mem {x N : ι → ℕ} : x ∈ e396_wbox N ↔ ∀ i, x i < N i := by
  simp [e396_wbox,Fintype.mem_piFinset]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wbox_card (N : ι → ℕ) : (e396_wbox N).card = ∏ i, N i := by
  simp [e396_wbox,Fintype.card_piFinset]

omit [DecidableEq ι] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wprod_add (j k : ι → ℕ) (x : ι → ℝ) :
    e396_wprod (j+k) x = e396_wprod j x * e396_wprod k x := by
  simp [e396_wprod,pow_add,prod_mul_distrib]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wprod_single (i : ι) (r : ℕ) (x : ι → ℝ) :
    e396_wprod (Pi.single i r) x = x i ^ r := by
  unfold e396_wprod
  rw [prod_eq_single_of_mem i (mem_univ _)]
  · simp
  intro j _ hj
  simp [Pi.single_eq_of_ne hj]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wweight_inc (N j : ι → ℕ) (i : ι) (r : ℕ) :
    e396_wweight N (j+Pi.single i r) = e396_wweight N j * N i ^ r := by
  rw [e396_wweight,e396_wprod_add,e396_wprod_single]
  rfl

omit [DecidableEq ι] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wweight_nonneg (N j : ι → ℕ) : 0 ≤ e396_wweight N j :=
  prod_nonneg fun _ _ => pow_nonneg (Nat.cast_nonneg _) _

omit [Fintype ι] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wsplit {j : ι → ℕ} (hj : j ≠ 0) :
    ∃ (i : ι) (k : ι → ℕ), k + Pi.single i 1 = j := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hj
  have hp : 0 < j i := Nat.pos_of_ne_zero hi
  refine ⟨i,j - Pi.single i 1,?_⟩
  funext u
  by_cases hu : u = i
  · subst u; simp [Nat.sub_add_cancel hp]
  simp [Pi.single_eq_of_ne hu]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wweight_large (N : ι → ℕ) (T : ℕ) (ht : 0 < T) (hn : ∀ i, T ≤ N i)
    {j : ι → ℕ} (hj : j ≠ 0) : (T:ℝ) ≤ e396_wweight N j := by
  obtain ⟨i,k,rfl⟩ := e396_wsplit hj
  rw [e396_wweight_inc,pow_one]
  refine (show (T:ℝ) ≤ N i by exact_mod_cast hn i).trans
    (le_mul_of_one_le_left (Nat.cast_nonneg _) ?_)
  apply one_le_prod₀
  intro u _
  exact one_le_pow₀ (show (1:ℝ) ≤ N u by exact_mod_cast show 1 ≤ N u from ht.trans_le (hn u))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wcoeffs.diff {d : ℕ} {a : (ι → ℕ) → ℝ} (ha : e396_wcoeffs (d+1) a)
    (i : ι) (h : ℕ) : e396_wcoeffs d (e396_wdiff d a i h) := by
  intro j hj
  apply sum_eq_zero
  intro r _
  apply mul_eq_zero_of_right
  apply ha
  rw [e396_wdeg_inc]
  omega

omit [DecidableEq ι] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wcoeffs.sub {d : ℕ} {a b : (ι → ℕ) → ℝ} (ha : e396_wcoeffs d a)
    (hb : e396_wcoeffs d b) : e396_wcoeffs d (a-b) := by
  intro j hj
  simp [ha j hj,hb j hj]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wpoly_sub (d : ℕ) (a b : (ι → ℕ) → ℝ) (x : ι → ℝ) :
    e396_wpoly d (a-b) x = e396_wpoly d a x - e396_wpoly d b x := by
  simp only [e396_wpoly,Pi.sub_apply,sub_mul,sum_sub_distrib]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wprod_shift {d : ℕ} (j : ι → ℕ) (x : ι → ℝ) (i : ι) (h : ℕ)
    (hj : j i ≤ d+1) :
    e396_wprod j (x+Pi.single i (h : ℝ)) - e396_wprod j x =
    ∑ r ∈ range (d+1), (h:ℝ)^(r+1) * ((j i).choose (r+1) : ℝ) *
      e396_wprod (j - Pi.single i (r+1)) x := by
  let A := ∏ k ∈ (univ : Finset ι).erase i, x k ^ j k
  have hs : e396_wprod j (x+Pi.single i (h : ℝ)) = A * ((h:ℝ) + x i) ^ j i := by
    unfold e396_wprod
    rw [← prod_erase_mul _ _ (mem_univ i)]
    congr 1
    · exact prod_congr rfl fun k hk => by simp [Pi.single_eq_of_ne (mem_erase.mp hk).1]
    simp [add_comm]
  have hw (r : ℕ) : e396_wprod (j - Pi.single i r) x = A * x i ^ (j i - r) := by
    unfold e396_wprod
    rw [← prod_erase_mul _ _ (mem_univ i)]
    congr 1
    · exact prod_congr rfl fun k hk => by simp [Pi.single_eq_of_ne (mem_erase.mp hk).1]
    simp
  have hw' : e396_wprod j x = A * x i ^ j i := by simpa using hw 0
  rw [hs,hw',add_pow,sum_range_succ',pow_zero,one_mul,Nat.sub_zero,Nat.choose_zero_right,
    Nat.cast_one,mul_one,mul_add,add_sub_cancel_right,mul_sum]
  refine (sum_congr rfl (g:=fun r => (h:ℝ)^(r+1) * ((j i).choose (r+1) : ℝ) *
      e396_wprod (j - Pi.single i (r+1)) x) (fun r _ => by rw [hw]; ring)).trans ?_
  apply sum_subset (range_mono hj)
  intro r _ hr
  have := mt mem_range.mpr hr
  rw [Nat.choose_eq_zero_of_lt (by omega : j i < r+1)]
  simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wpoly_diff {d : ℕ} {a : (ι → ℕ) → ℝ} (ha : e396_wcoeffs (d+1) a)
    (x : ι → ℝ) (i : ι) (h : ℕ) :
    e396_wpoly d (e396_wdiff d a i h) x =
      e396_wpoly (d+1) a (x+Pi.single i (h:ℝ)) - e396_wpoly (d+1) a x := by
  unfold e396_wpoly e396_wdiff
  rw [← sum_sub_distrib]
  conv_rhs =>
    enter [2,j]
    rw [← mul_sub]
  have he : ∀ j ∈ e396_windices ι (d+1),
      a j * (e396_wprod j (x+Pi.single i (h:ℝ)) - e396_wprod j x) =
      ∑ r ∈ range (d+1), a j * ((h:ℝ)^(r+1) * ((j i).choose (r+1) : ℝ) *
        e396_wprod (j - Pi.single i (r+1)) x) := by
    intro j hj
    rw [e396_wprod_shift j x i h ((e396_wdeg_ge j i).trans (e396_windices_mem.mp hj)),
      mul_sum]
  rw [sum_congr rfl he]
  simp only [sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  refine sum_bij_ne_zero (fun k _ _ => k + Pi.single i (r+1)) ?_ ?_ ?_ ?_
  · intro k _ hne
    by_contra ht
    rw [ha _ (lt_of_not_ge (mt e396_windices_mem.mpr ht)), mul_zero, zero_mul] at hne
    exact hne rfl
  · intro k _ _ j _ _ heq
    exact add_right_cancel heq
  · intro j hj hne
    have hji : r+1 ≤ j i := by
      by_contra! hji
      simp [Nat.choose_eq_zero_of_lt hji] at hne
    let k := j - Pi.single i (r+1)
    have hkj : k + Pi.single i (r+1) = j := by
      funext u
      by_cases hu : u = i
      · subst u; simp [k,Nat.sub_add_cancel hji]
      simp [k,Pi.single_eq_of_ne hu]
    refine ⟨k,e396_windices_mem.mpr ?_,?_,hkj⟩
    · have hdo := e396_windices_mem.mp hj
      rw [← hkj,e396_wdeg_inc] at hdo
      omega
    · rw [hkj, show k i + (r+1) = j i by simpa using congrFun hkj i]
      change _ * _ * a j * e396_wprod (j - Pi.single i (r+1)) x ≠ 0
      convert hne using 1
      ring
  · intro k _ _
    simp only [Pi.add_apply,Pi.single_eq_same]
    rw [add_tsub_cancel_right]
    ring
end
