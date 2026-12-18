import Conjectures.Erdos.P389.Part045


              
section
open Finset Filter Function Topology
open scoped BigOperators Classical
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_left_len (A H i : ℕ) := ⌊e396_grid_node A H i * ((H:ℝ)^2 / (2 * A))⌋₊
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_left_stop (A H i : ℕ) := ⌊e396_grid_node A H i⌋₊
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_left_start (A H i : ℕ) := e396_left_stop A H i - e396_left_len A H i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_left_span (A H i : ℕ) := Ico (e396_left_start A H i) (e396_left_stop A H i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_left_cover (A H n : ℕ) :=
  (e396_grid_nodes A H).filter (fun i => n ∈ e396_left_span A H i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_left_mean (A H i : ℕ) (f : ℕ → ℝ) :=
  𝔼 k ∈ range (e396_left_len A H i), f (e396_left_start A H i + k)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_left_avg (A H : ℕ) (f : ℕ → ℝ) :=
  𝔼 i ∈ e396_grid_nodes A H, e396_left_mean A H i f

variable {A H n i : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_left_len_bounds (hH : 64 ≤ H) (hA : H^2 ≤ A) (hi : i ∈ e396_grid_nodes A H) :
    (H:ℝ)^2 / 4 ≤ e396_left_len A H i ∧ e396_left_len A H i < H^2 ∧
      H^2 ≤ e396_left_stop A H i := by
  have hp : 0 < H := by omega
  have ha := (Nat.le_self_pow (by decide : 2 ≠ 0) H).trans hA
  have hA' : 0 < A := hp.trans_le ha
  have hi' := mem_range.mp hi
  have h1 := (e396_grid_node_range hp ha hi'.le).1
  have h2 : e396_grid_node A H i < 2*(A:ℝ) := by
    have hh := (e396_grid_node_diff hp ha hi'.le le_rfl).1
    rw [e396_grid_node_end hp ha] at hh
    have ht : 0 < ((A/H:ℕ):ℝ)-i := sub_pos.mpr (by exact_mod_cast hi')
    linarith only [hh,mul_pos ht (by exact_mod_cast hp : 0 < (H:ℝ))]
  have h3 : (H:ℝ)^2/2 ≤ e396_grid_node A H i * ((H:ℝ)^2 / (2 * A)) := by
    rw [← mul_div_assoc]
    field_simp
    exact h1
  have h4 : e396_grid_node A H i * ((H:ℝ)^2 / (2 * A)) < (H:ℝ)^2 := by
    rw [← mul_div_assoc]
    field_simp
    linarith only [h2]
  refine ⟨?_,?_,Nat.le_floor (by exact_mod_cast (show (H:ℝ)^2 ≤ _ from
    (by exact_mod_cast hA : (H:ℝ)^2 ≤ A).trans h1))⟩
  · have hh : (64:ℝ) ≤ H := by exact_mod_cast hH
    have ht := Nat.lt_floor_add_one (e396_grid_node A H i * ((H:ℝ)^2 / (2 * A)))
    unfold e396_left_len
    nlinarith only [h3,ht,hh]
  · have := (Nat.floor_le ((by positivity : 0 ≤ (H:ℝ)^2/2).trans h3)).trans_lt h4
    exact Nat.cast_lt.mp (this.trans_eq (Nat.cast_pow H 2).symm)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_left_mean_eq (hH : 64 ≤ H) (hA : H^2 ≤ A) (hi : i ∈ e396_grid_nodes A H)
    (f : ℕ → ℝ) : e396_left_mean A H i f =
      (∑ n ∈ e396_left_span A H i, f n) / (e396_left_len A H i:ℝ) := by
  obtain ⟨_,h1,h2⟩ := e396_left_len_bounds hH hA hi
  rw [e396_left_mean,expect_eq_sum_div_card,card_range]
  congr 1
  refine sum_bij' (fun k _ => e396_left_start A H i+k)
    (fun n _ => n-e396_left_start A H i) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  all_goals
    simp only [e396_left_span,e396_left_start,mem_Ico,mem_range]
    intros
    omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_left_span_near (hH : 64 ≤ H) (hA : H^2 ≤ A) (hi : i ∈ e396_grid_nodes A H)
    (hn : n ∈ e396_left_span A H i) : |(n:ℝ)-e396_grid_node A H i| ≤ (H:ℝ)^2 := by
  obtain ⟨_,hl,_⟩ := e396_left_len_bounds hH hA hi
  have hlo : e396_left_stop A H i + 1 ≤ n + H^2 := by
    simp only [e396_left_span,e396_left_start,mem_Ico] at hn
    omega
  have hup := (mem_Ico.mp hn).2
  have hi' := mem_range.mp hi
  have ha := (Nat.le_self_pow (by decide : 2 ≠ 0) H).trans hA
  have hp := (Nat.cast_nonneg (α:=ℝ) A).trans
    (e396_grid_node_range (by omega : 0 < H) ha hi'.le).1
  have ht : e396_grid_node A H i < (e396_left_stop A H i:ℝ) + 1 := Nat.lt_floor_add_one _
  have hu : (n:ℝ) ≤ e396_grid_node A H i :=
    (Nat.cast_le.mpr hup.le).trans (Nat.floor_le hp)
  have hh : (e396_left_stop A H i:ℝ)+1 ≤ n+(H:ℝ)^2 := by exact_mod_cast hlo
  exact abs_le.mpr ⟨by linarith only [ht,hh],by linarith only [hu,sq_nonneg (H:ℝ)]⟩



set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_left_core_span {B : ℕ} (hH : 64 ≤ H) (hA : H^2 ≤ A)
    (hi : i ∈ e396_grid_core A H B) : e396_left_span A H i ⊆ e396_grid_near A H i := by
  have hp : 0 < H := by omega
  have ha := (Nat.le_self_pow (by decide : 2 ≠ 0) H).trans hA
  have hi' := e396_grid_core_sub A H B hi
  have hl : 3*H ≤ e396_grid_trim A H B := Nat.le_add_right _ _
  have hx : 3*H ≤ i := hl.trans (mem_Ico.mp hi).1
  have hy : i+3*H ≤ A/H :=
    (Nat.add_le_add_left hl i).trans (Nat.lt_sub_iff_add_lt.mp (mem_Ico.mp hi).2).le
  intro n hn
  exact (e396_grid_trim_no_clip hp ha hx hy).mpr (e396_left_span_near hH hA hi' hn)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.mem_near (x : E396Site) {H : ℕ → ℕ} (hH : 64 ≤ H x.X) (hA : H x.X ^2 ≤ x.A)
    (hi : x.core H) {n : ℕ} (hn : n < x.len H) :
    x.start H + n ∈ e396_grid_near x.A (H x.X) x.i := by
  apply e396_left_core_span hH hA hi
  have hi' := e396_grid_core_sub _ _ _ hi
  obtain ⟨_,hl,hu⟩ := e396_left_len_bounds hH hA hi'
  change x.len H < _ at hl
  change _ ≤ x.stop H at hu
  change x.start H+n ∈ Ico (x.start H) (x.stop H)
  unfold E396Site.start
  exact mem_Ico.mpr ⟨Nat.le_add_right _ _,by omega⟩
end
end

                   
section
open Finset Filter Function MeasureTheory Topology
open scoped BigOperators Classical
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_jump_on_p_nonneg {p : ℕ} {g : ℤ → ℝ} (hg : ∀ m, 0 ≤ g m) (n : ℕ) :
    0 ≤ e396_grid_on_p p g n := by
  unfold e396_grid_on_p
  apply mul_nonneg (by positivity)
  split
  · exact hg _
  · exact le_rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_jump_on_p_mul {p : ℕ} (hp : 0 < p) (g : ℤ → ℝ) (n : ℕ) :
    e396_grid_on_p p g (p*n) = (p:ℝ) * g n := by
  unfold e396_grid_on_p
  rw [Nat.cast_mul,ite_eq_left (dvd_mul_right _ _),Int.mul_ediv_cancel_left _ (by positivity)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_jump_sample_local {A H i p m k : ℕ}
    (hH : 0 < H) (hp : 0 < p) (hk : 0 < k) (hs : H^2 ≤ 12*(p*k))
    (hm : ∀ n < k, p*(m+n) ∈ e396_grid_near A H i)
    (g : ℤ → ℝ) (hg : ∀ a, 0 ≤ g a) :
    (𝔼 n ∈ range k, g ((m:ℤ)+n)) ≤ 12 * e396_grid_local A H i (e396_grid_on_p p g) := by
  let f := fun n => p*(m+n)
  have he : (range k).image f ⊆ e396_grid_near A H i := by
    intro a ha
    obtain ⟨n,hn,rfl⟩ := mem_image.mp ha
    exact hm n (mem_range.mp hn)
  have hi : Function.Injective f := by
    intro a b h
    exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left hp h)
  have hu := sum_le_sum_of_subset_of_nonneg he
    (fun n _ _ => e396_jump_on_p_nonneg (p:=p) hg n)
  rw [sum_image hi.injOn] at hu
  simp only [f,e396_jump_on_p_mul hp,Nat.cast_add,← mul_sum] at hu
  rw [expect_eq_sum_div_card,card_range,e396_grid_local,← div_eq_inv_mul,← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hs' : (H:ℝ)^2 ≤ 12*((p:ℝ)*k) := by exact_mod_cast hs
  calc
    _ ≤ (∑ n ∈ range k, g ((m:ℤ)+n)) * (12*((p:ℝ)*k)) :=
      mul_le_mul_of_nonneg_left hs' (sum_nonneg fun _ _ => hg _)
    _ = 12 * ((p:ℝ) * ∑ n ∈ range k, g ((m:ℤ)+n)) * k := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by norm_num))
      (by positivity)


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Jump.test (H : ℕ → ℕ) (g : ℕ → ℕ → ℕ → ℤ → ℝ) (e : E396Jump) : ℝ :=
  𝔼 n ∈ range (e.len H), g e.x.X e.p e.q ((e.first H:ℤ)+n)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Jump.test_le (e : E396Jump) (H : ℕ → ℕ) (g : ℕ → ℕ → ℕ → ℤ → ℝ)
    (hg : ∀ X p q a, 0 ≤ g X p q a ∧ g X p q a ≤ 1) (hH : 64 ≤ H e.x.X)
    (ha : H e.x.X ^ 2 ≤ e.x.A) (hp : 0 < e.p) (hb : e.x.core H → e.Bounds H) :
    e.test H g ≤ 12 * e396_grid_local e.x.A (H e.x.X) e.x.i
      (e396_grid_on_p e.p (g e.x.X e.p e.q)) + if ¬ e.x.core H then 1 else 0 := by
  have hn := fun a => (hg e.x.X e.p e.q a).1
  by_cases h : e.x.core H
  · simp only [h,not_true_eq_false,ite_false,add_zero]
    apply e396_jump_sample_local (by omega) hp (hb h).positive (hb h).scale_left _ _ hn
    intro n hlt
    rw [Nat.mul_add,e.first_left H hp,add_assoc]
    exact e.x.mem_near hH ha h
      ((Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hlt hp) _).trans_le (hb h).inside_left)
  · simp only [h,not_false_eq_true,ite_true]
    have hn' : 0 ≤ e396_grid_local e.x.A (H e.x.X) e.x.i
        (e396_grid_on_p e.p (g e.x.X e.p e.q)) :=
      mul_nonneg (by positivity) (sum_nonneg fun _ _ => e396_jump_on_p_nonneg hn _)
    refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (by norm_num) hn'))
    apply (le_abs_self _).trans
    apply e396_plot_expect_bound zero_le_one
    intro n _
    rw [abs_of_nonneg (hn _)]
    exact (hg _ _ _ _).2
end
end

                   
section
open Finset Filter Function Topology
open scoped BigOperators Classical
noncomputable section

variable {A H n i j : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_left_cover_hit (hH : 64 ≤ H) (hA : H^2 ≤ A)
    (hx : e396_grid_node A H i ≤ n) (hy : (n:ℝ) < e396_grid_node A H (i+1))
    (hj : j ∈ e396_grid_nodes A H) (hu : i+2 ≤ j) (hv : j ≤ i+H/16) :
    n ∈ e396_left_span A H j := by
  have hp : 0 < H := by omega
  have ha := (Nat.le_self_pow (by decide : 2 ≠ 0) H).trans hA
  have hj' := mem_range.mp hj
  have h1 := (e396_grid_node_diff hp ha (show i+1 ≤ j by omega) hj'.le).1
  have h2 := (e396_grid_node_diff hp ha (show i ≤ j by omega) hj'.le).2
  have h3 := (e396_left_len_bounds hH hA hj).1
  have h4 : (i:ℝ)+2 ≤ j := by exact_mod_cast hu
  have h5 : 16*(j:ℝ) ≤ 16*i+H := by exact_mod_cast (show 16*j ≤ 16*i+H by omega)
  have h6 : (64:ℝ) ≤ H := by exact_mod_cast hH
  have hh : 0 ≤ (H:ℝ) := Nat.cast_nonneg _
  have hx' : e396_grid_node A H j ≤ (n:ℝ) + e396_left_len A H j := by
    linarith only [hx,h2,h3,mul_le_mul_of_nonneg_right h5 hh]
  have hy' : (n:ℝ)+1 ≤ e396_grid_node A H j := by
    rw [Nat.cast_add,Nat.cast_one] at h1
    linarith only [hy,h1,mul_le_mul_of_nonneg_right h4 hh,h6]
  have h7 : n+1 ≤ e396_left_stop A H j := Nat.le_floor (by simpa only [Nat.cast_add,Nat.cast_one] using hy')
  have h8 : e396_left_stop A H j ≤ n + e396_left_len A H j := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [Nat.cast_add]
    exact (Nat.floor_le (by linarith only [hy',Nat.cast_nonneg (α:=ℝ) n])).trans hx'
  exact mem_Ico.mpr ⟨Nat.sub_le_iff_le_add.mpr h8,h7⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_left_cover_lower (hH : 64 ≤ H) (hA : H^2 ≤ A) (hn : n ∈ Ico A (A*2))
    (hc : n + H^2 ≤ A*2) : H ≤ 32*(e396_left_cover A H n).card := by
  have hp : 0 < H := by omega
  have ha := (Nat.le_self_pow (by decide : 2 ≠ 0) H).trans hA
  obtain ⟨i,hi,hx,hy⟩ := e396_grid_find hp ha hn
  have hi' := mem_range.mp hi
  have h1 := (e396_grid_node_diff hp ha hi'.le le_rfl).2
  rw [e396_grid_node_end hp ha] at h1
  have h2 : (n:ℝ) + (H:ℝ)^2 ≤ A*2 := by exact_mod_cast hc
  have h3 : i + H/16 < A/H := by
    by_contra! h
    have hh : 16*((A/H:ℕ):ℝ) ≤ 16*i + H :=
      by exact_mod_cast (show 16*(A/H) ≤ 16*i + H by omega)
    linarith only [h1,h2,hx,mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) H),
      sq_pos_of_pos (show 0 < (H:ℝ) by exact_mod_cast hp)]
  have he : Icc (i+2) (i+H/16) ⊆ e396_left_cover A H n := by
    intro j hj
    obtain ⟨hu,hv⟩ := mem_Icc.mp hj
    have hj' : j ∈ e396_grid_nodes A H := mem_range.mpr (hv.trans_lt h3)
    exact mem_filter.mpr ⟨hj',e396_left_cover_hit hH hA hx hy hj' hu hv⟩
  have ht := card_le_card he
  rw [Nat.card_Icc] at ht
  omega
end
end

                   
section
open Finset Filter Function Topology
open scoped BigOperators Classical
noncomputable section

variable {A H n i : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_left_core_upper (hH : 64 ≤ H) (hA : H^2 ≤ A)
    (hi : i ∈ e396_grid_core A H H) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    e396_left_mean A H i f ≤ 4 * e396_grid_local A H i f := by
  have hp : 0 < H := by omega
  have hi' := e396_grid_core_sub A H H hi
  have hs := e396_left_core_span hH hA hi
  have he := (e396_left_len_bounds hH hA hi').1
  have hl : 0 < (e396_left_len A H i:ℝ) := lt_of_lt_of_le (by positivity) he
  rw [e396_left_mean_eq hH hA hi',e396_grid_local,← mul_assoc,div_eq_inv_mul]
  refine mul_le_mul ?_ (sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => hf j))
    (sum_nonneg fun j _ => hf j) (by positivity)
  field_simp
  linarith only [he]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_left_avg_upper (hH : 64 ≤ H) (hA : H^3 ≤ A)
    (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n ∧ f n ≤ 1) :
    e396_left_avg A H f ≤ 4 * e396_grid_node_avg A H f + 14/(H:ℝ) := by
  have hp : 0 < H := by omega
  have ha := (Nat.pow_le_pow_right hp (by decide : 2 ≤ 3)).trans hA
  let S := e396_grid_nodes A H
  let T := e396_grid_core A H H
  let b := fun i => if i ∈ S \ T then (1:ℝ) else 0
  have hb : (𝔼 i ∈ S, b i) ≤ 14/(H:ℝ) := by
    have hu : S.filter (fun i => i ∈ S \ T) = S \ T := by
      ext i
      rw [mem_filter]
      exact ⟨And.right,fun hx => ⟨(mem_sdiff.mp hx).1,hx⟩⟩
    rw [expect_eq_sum_div_card,show (∑ i ∈ S, b i) = ((S \ T).card : ℝ) by
      unfold b
      rw [← sum_filter,hu,sum_const,nsmul_eq_mul,mul_one]]
    exact (e396_grid_core_loss hp hA hp).trans_eq (by ring)
  refine le_trans ?_ (add_le_add le_rfl hb)
  rw [e396_left_avg,e396_grid_node_avg,mul_expect,← expect_add_distrib]
  apply expect_le_expect
  intro i hi
  by_cases ht : i ∈ T
  · exact (e396_left_core_upper hH ha ht f (fun n => (hf n).1)).trans
      (le_add_of_nonneg_right (by unfold b; split <;> norm_num))
  have hl : 0 < e396_left_len A H i := by
    apply Nat.cast_pos (α:=ℝ) |>.mp
    exact lt_of_lt_of_le (by positivity) (e396_left_len_bounds hH ha hi).1
  have h1 : e396_left_mean A H i f ≤ 1 := by
    refine le_trans ?_ (expect_const ⟨0,mem_range.mpr hl⟩ (1:ℝ)).le
    exact expect_le_expect fun n _ => (hf _).2
  have h2 : 0 ≤ e396_grid_local A H i f :=
    mul_nonneg (by positivity) (sum_nonneg fun n _ => (hf n).1)
  have he : b i = 1 := ite_eq_left (mem_sdiff.mpr ⟨hi,ht⟩)
  rw [he]
  linarith only [h1,h2]
end
end

                 
section
open Filter Finset Function MeasureTheory Topology
open scoped ENNReal BigOperators
noncomputable section

variable {Ω Ξ : Type}

variable [MeasurableSpace (Ultrafilter Ω)] [BorelSpace (Ultrafilter Ω)]
variable [MeasurableSpace (Ultrafilter Ξ)] [BorelSpace (Ultrafilter Ξ)]

                                                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.map_of_avg (L : E396Law Ω) (M : E396Law Ξ) (h : L.w = M.w) (p : Ω → Ξ)
    (hf : ∀ᶠ X in L.w.base, ∀ f : Ξ → ℝ, L.avg X (f ∘ p) = M.avg X f) :
    Measure.map (Ultrafilter.map p) L.μ = M.μ := by
  have := M.probability
  have := L.probability
  have hm := (E396Law.continuous_map p).measurable.aemeasurable (μ:=L.μ)
  have := (Measure.isProbabilityMeasure_map_iff hm).mpr L.probability
  apply Measure.eq_of_le_of_isProbabilityMeasure
  have hh := L.map_le M h p (zero_le_one' ℝ) (hf.mono fun _ e f _ =>
    (e f).le.trans_eq (one_mul _).symm)
  simpa only [ENNReal.ofReal_one,one_smul] using hh

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.ae_of_map {L : E396Law Ω} {M : E396Law Ξ} {p : Ω → Ξ}
    (hm : Measure.map (Ultrafilter.map p) L.μ = M.μ)
    {P : Ultrafilter Ξ → Prop} (hp : ∀ᵐ W ∂M.μ, P W) :
    ∀ᵐ V ∂L.μ, P (Ultrafilter.map p V) := by
  rw [← hm] at hp
  exact ae_of_ae_map (E396Law.continuous_map p).measurable.aemeasurable hp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_mesh_rotate (m : ℕ) (z : ℤ) (i : ℕ) : ℕ := ((i+z) % (m:ℤ)).toNat

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mesh_rotate_lt {m i : ℕ} (hi : i < m) (z : ℤ) : e396_mesh_rotate m z i < m := by
  have hp : (0:ℤ) < m := by omega
  have he := Int.emod_lt_of_pos ((i:ℤ)+z) hp
  unfold e396_mesh_rotate
  omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mesh_rotate_back {m i : ℕ} (hi : i < m) (z : ℤ) :
    e396_mesh_rotate m (-z) (e396_mesh_rotate m z i) = i := by
  have hp : (m:ℤ) ≠ 0 := by omega
  have he := Int.emod_nonneg ((i:ℤ)+z) hp
  unfold e396_mesh_rotate
  rw [Int.toNat_of_nonneg he,Int.emod_add_emod,add_neg_cancel_right,
    Int.emod_eq_of_lt (by omega) (by omega),Int.toNat_natCast]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mesh_rotate_avg (m : ℕ) (z : ℤ) (f : ℕ → ℝ) :
    (𝔼 i ∈ range m, f (e396_mesh_rotate m z i)) = 𝔼 i ∈ range m, f i := by
  refine expect_bij' (fun i _ => e396_mesh_rotate m z i) (fun i _ => e396_mesh_rotate m (-z) i)
    (fun i hi => mem_range.mpr (e396_mesh_rotate_lt (mem_range.mp hi) z))
    (fun i hi => mem_range.mpr (e396_mesh_rotate_lt (mem_range.mp hi) (-z)))
    (fun i hi => e396_mesh_rotate_back (mem_range.mp hi) z) ?_ (fun _ _ => rfl)
  intro i hi
  simpa only [neg_neg] using e396_mesh_rotate_back (mem_range.mp hi) (-z)

variable (H : ℕ → ℕ) (e : E396Jump)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Jump.rev : E396Jump := ⟨e.y H,e.q,e.p,Fin.rev e.u⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Jump.delta_rev : (e.rev H).delta H = -e.delta H := by
  have he : (((Fin.rev e.u).val:ℤ) - 1) = -((e.u.val:ℤ)-1) := by
    have hu := e.u.isLt
    simp only [Fin.val_rev]
    omega
  change e396_grid_jump e.x.A (H e.x.X) e.q e.p (((Fin.rev e.u).val:ℤ) - 1) = _
  rw [he,e396_grid_jump_neg]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Jump.y_rev (hi : e.x.i < e.x.width H) : (e.rev H).y H = e.x := by
  have he : ((e.rev H).y H).i = e.x.i := by
    change e396_mesh_rotate (e.x.width H) ((e.rev H).delta H)
      (e396_mesh_rotate (e.x.width H) (e.delta H) e.x.i) = e.x.i
    rw [e.delta_rev,e396_mesh_rotate_back hi]
  exact congrArg (fun i => E396Site.mk e.x.X e.x.j i) he

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Jump.rev_rev (hi : e.x.i < e.x.width H) : (e.rev H).rev H = e := by
  change E396Jump.mk ((e.rev H).y H) e.p e.q (Fin.rev (Fin.rev e.u)) = e
  rw [e.y_rev H hi,Fin.rev_rev]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Jump.first_rev (hi : e.x.i < e.x.width H) : (e.rev H).first H = e.first H := by
  rw [first,e.y_rev H hi,max_comm]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Jump.last_rev (hi : e.x.i < e.x.width H) : (e.rev H).last H = e.last H := by
  rw [last,e.y_rev H hi,min_comm]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Jump.len_rev (hi : e.x.i < e.x.width H) : (e.rev H).len H = e.len H := by
  rw [len,e.last_rev H hi,e.first_rev H hi]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Jump.left_rev (hi : e.x.i < e.x.width H) : (e.rev H).left H = e.right H := by
  rw [left,e.first_rev H hi]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Jump.word_rev {w : E396Window} (F : w.A) (c : ℝ) (hi : e.x.i < e.x.width H) :
    E396Jump.word H F c (e.rev H) = E396Jump.word' H F c e := by
  funext n
  rw [word,e.first_rev H hi]
  rfl
end
end

                  
section
open Filter Finset Function MeasureTheory Topology
open scoped ENNReal BigOperators
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.avg_expect {Ω ι : Type} (L : E396Law Ω) (X : ℕ) (I : Finset ι)
    (f : Ω → ι → ℝ) :
    L.avg X (fun x => 𝔼 i ∈ I, f x i) = 𝔼 i ∈ I, L.avg X (fun x => f x i) := by
  simp only [avg,expect_eq_sum_div_card,← mul_div_assoc,mul_sum,← sum_div]
  rw [sum_comm]

variable {w : E396Window} {H R : ℕ → ℕ} {F : w.A} {Q : ℕ → Finset ℕ}
    (hQ : w.StableBand F H R Q) (hH : w.superScale H)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.superScale.sites_rotate (X p q : ℕ) (u : Fin 3) (f : E396Site → ℝ) :
    hH.sites.avg X (fun x => f ((E396Jump.mk x p q u).y H)) = hH.sites.avg X f := by
  rw [hH.sites_avg,hH.sites_avg]
  apply expect_congr rfl
  intro b _
  exact e396_mesh_rotate_avg ((X*2^b)/(H X))
    (e396_grid_jump (X*2^b) (H X) p q ((u.val:ℤ)-1)) (fun i => f ⟨X,b,i⟩)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.jumps_first (X : ℕ) (f : E396Jump → ℝ) :
    (hQ.jumps hH).avg X f =
      𝔼 p ∈ Q X, 𝔼 q ∈ Q X, 𝔼 u : Fin 3, hH.sites.avg X (fun x => f ⟨x,p,q,u⟩) := by
  rw [hQ.jumps_avg]
  simp only [E396Law.avg_expect]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.jumps_avg_y (X : ℕ) (f : E396Site → ℕ → ℕ → Fin 3 → ℝ) :
    (hQ.jumps hH).avg X (fun e => f (e.y H) e.p e.q e.u) =
      hH.sites.avg X (fun x => 𝔼 p ∈ Q X, 𝔼 q ∈ Q X, 𝔼 u : Fin 3, f x p q u) := by
  rw [hQ.jumps_first]
  simp only [E396Law.avg_expect]
  apply expect_congr rfl
  intro p _
  apply expect_congr rfl
  intro q _
  apply expect_congr rfl
  intro u _
  exact hH.sites_rotate X p q u (fun x => f x p q u)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.jumps_avg_rev (X : ℕ) (f : E396Jump → ℝ) :
    (hQ.jumps hH).avg X (f ∘ E396Jump.rev H) = (hQ.jumps hH).avg X f := by
  have he := hQ.jumps_avg_y hH X (fun x p q u => f ⟨x,q,p,Fin.rev u⟩)
  refine he.trans ?_
  rw [hQ.jumps_avg]
  congr 1
  funext x
  rw [expect_comm]
  apply expect_congr rfl
  intro p _
  apply expect_congr rfl
  intro q _
  exact Fintype.expect_equiv
    (show Equiv.Perm (Fin 3) from ⟨Fin.rev,Fin.rev,Fin.rev_rev,Fin.rev_rev⟩) _ _ (fun _ => rfl)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.jumps_avg_x :
    ∀ᶠ X in w.base, ∀ f : E396Site → ℝ,
      (hQ.jumps hH).avg X (f ∘ E396Jump.x) = hH.sites.avg X f := by
  filter_upwards [hQ.grid_many 0] with X hc f
  have he : (Q X).Nonempty := Finset.card_pos.mp (by simpa using hc)
  rw [hQ.jumps_avg]
  simp only [comp_apply,Fintype.expect_const,expect_const he]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.jumps_avg_y_site :
    ∀ᶠ X in w.base, ∀ f : E396Site → ℝ,
      (hQ.jumps hH).avg X (f ∘ E396Jump.y H) = hH.sites.avg X f := by
  filter_upwards [hQ.jumps_avg_x hH] with X he f
  exact (hQ.jumps_avg_rev hH X (f ∘ E396Jump.x)).trans (he f)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.jumps_map_x
    [MeasurableSpace (Ultrafilter E396Site)] [BorelSpace (Ultrafilter E396Site)]
    [MeasurableSpace (Ultrafilter E396Jump)] [BorelSpace (Ultrafilter E396Jump)] :
    Measure.map (Ultrafilter.map E396Jump.x) (hQ.jumps hH).μ = hH.sites.μ :=
  (hQ.jumps hH).map_of_avg hH.sites rfl _ (hQ.jumps_avg_x hH)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.jumps_map_y
    [MeasurableSpace (Ultrafilter E396Site)] [BorelSpace (Ultrafilter E396Site)]
    [MeasurableSpace (Ultrafilter E396Jump)] [BorelSpace (Ultrafilter E396Jump)] :
    Measure.map (Ultrafilter.map (E396Jump.y H)) (hQ.jumps hH).μ = hH.sites.μ :=
  (hQ.jumps hH).map_of_avg hH.sites rfl _ (hQ.jumps_avg_y_site hH)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.jumps_map_rev
    [MeasurableSpace (Ultrafilter E396Jump)] [BorelSpace (Ultrafilter E396Jump)] :
    Measure.map (Ultrafilter.map (E396Jump.rev H)) (hQ.jumps hH).μ = (hQ.jumps hH).μ :=
  (hQ.jumps hH).map_of_avg (hQ.jumps hH) rfl _ (Eventually.of_forall (hQ.jumps_avg_rev hH))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.ae_jump_x
    [MeasurableSpace (Ultrafilter E396Site)] [BorelSpace (Ultrafilter E396Site)]
    [MeasurableSpace (Ultrafilter E396Jump)] [BorelSpace (Ultrafilter E396Jump)] {P : Ultrafilter E396Site → Prop}
    (h : ∀ᵐ W ∂hH.sites.μ, P W) :
    ∀ᵐ V ∂(hQ.jumps hH).μ, P (V.map E396Jump.x) :=
  E396Law.ae_of_map (hQ.jumps_map_x hH) h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.ae_jump_y
    [MeasurableSpace (Ultrafilter E396Site)] [BorelSpace (Ultrafilter E396Site)]
    [MeasurableSpace (Ultrafilter E396Jump)] [BorelSpace (Ultrafilter E396Jump)] {P : Ultrafilter E396Site → Prop}
    (h : ∀ᵐ W ∂hH.sites.μ, P W) :
    ∀ᵐ V ∂(hQ.jumps hH).μ, P (V.map (E396Jump.y H)) :=
  E396Law.ae_of_map (hQ.jumps_map_y hH) h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.ae_jump_rev
    [MeasurableSpace (Ultrafilter E396Jump)] [BorelSpace (Ultrafilter E396Jump)] {P : Ultrafilter E396Jump → Prop}
    (h : ∀ᵐ W ∂(hQ.jumps hH).μ, P W) :
    ∀ᵐ V ∂(hQ.jumps hH).μ, P (V.map (E396Jump.rev H)) :=
  E396Law.ae_of_map (hQ.jumps_map_rev hH) h
end
end

                  
section
open Filter Finset Topology MeasureTheory
open scoped ENNReal BigOperators
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_integral_summable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℝ} (hi : ∀ i, Integrable (f i) μ) (hn : ∀ i X, 0 ≤ f i X)
    (hs : Summable fun i => ∫ X, f i X ∂μ) :
    ∀ᵐ X ∂μ, Summable fun i => f i X := by
  have hm (i) : AEMeasurable (fun X => ENNReal.ofReal (f i X)) μ :=
    (hi i).1.aemeasurable.ennreal_ofReal
  have h : (∫⁻ X, ∑' i, ENNReal.ofReal (f i X) ∂μ) ≠ ∞ := by
    rw [lintegral_tsum hm]
    have he (i) : (∫⁻ X, ENNReal.ofReal (f i X) ∂μ) = ENNReal.ofReal (∫ X, f i X ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal (hi i) (Eventually.of_forall (hn i))).symm
    rw [funext he]
    exact hs.tsum_ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) h] with X hx
  simpa only [ENNReal.toReal_ofReal (hn _ _)] using ENNReal.summable_toReal hx.ne

variable {Ω : Type} (L : E396Law Ω)

variable [MeasurableSpace (Ultrafilter Ω)] [BorelSpace (Ultrafilter Ω)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.tendsto_energy (N : Ω → ℕ) {f : Ω → ℕ → ℝ} (hf : E396UnitBound f) :
    Tendsto (fun X => L.avg X (fun x => 𝔼 n ∈ range (N x), (f x n)^2)) L.w.base
      (𝓝 (∫ U, E396Inner U N f f ∂L.μ)) := by
  simp only [sq]
  apply L.tendsto_integral_limUnder _ (C:=1)
  intro x
  refine e396_plot_expect_bound zero_le_one fun n _ => ?_
  rw [abs_mul]
  exact (mul_le_mul (hf x n) (hf x n) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.ae_energy (N : Ω → ℕ) (f : ℕ → Ω → ℕ → ℝ)
    (h : ∀ i,E396UnitBound (f i)) (C : ℝ) (_hc : 0 ≤ C)
    (havg : ∀ (i : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ X in L.w.base,
      L.avg X (fun x => 𝔼 n ∈ range (N x), (f i x n)^2) ≤ C/(2:ℝ)^i + ε) :
    ∀ᵐ U ∂L.μ, Tendsto (fun i => E396Inner U N (f i) (f i)) atTop (𝓝 0) := by
  have := L.probability
  let F := fun i U => E396Inner U N (f i) (f i)
  have hi (i) : Integrable (F i) L.μ := ((h i).continuous_inner N (h i)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hn (i U) : 0 ≤ F i U := E396Inner.nonneg ((h i).bound U N)
  have hb (i) : (∫ U, F i U ∂L.μ) ≤ C/2^i := by
    apply le_of_forall_pos_le_add
    exact fun ε hε => le_of_tendsto (L.tendsto_energy N (h i)) (havg i ε hε)
  have hs : Summable (fun i => C/2^(i:ℕ)) := by
    simpa only [mul_div_cancel_right₀ _ (by norm_num : (2:ℝ) ≠ 0)] using summable_geometric_two' (C*2)
  have ht := Summable.of_nonneg_of_le (fun i => integral_nonneg (hn i)) hb hs
  exact (e396_integral_summable hi hn ht).mono fun _ h => h.tendsto_atTop_zero

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.ae_distance (N : Ω → ℕ) (f : Ω → ℕ → ℝ) (g : ℕ → Ω → ℕ → ℝ)
    (h : ∀ i X n, |f X n - g i X n| ≤ 1) (C : ℝ) (hc : 0 ≤ C)
    (havg : ∀ (i : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ X in L.w.base,
      L.avg X (fun x => 𝔼 n ∈ range (N x), (f x n - g i x n)^2) ≤ C/(2:ℝ)^i + ε) :
    ∀ᵐ U ∂L.μ, Tendsto (fun i => E396Distance U N f (g i)) atTop (𝓝 0) :=
  L.ae_energy N (fun i => f-g i) h C hc havg
end
end

                  
section
variable {α : Type*} {ι J : Type} [Fintype ι] [DecidableEq ι]

                                                                    
                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.normalize_packets (G : E396Nil ι) (a : J → α → ℝ → ι → ℝ)
    (ha : ∀ i X, G.Seq (a i X)) (n : α → ℤ) :
    ∃ x : J → α → E396JetIdx G.w → ℝ, (∀ i X j, |x i X j| ≤ 1) ∧
      ∀ (d : ℕ) (τ : ℝ) (U : Ultrafilter α) (N : α → ℕ) (f : α → ℕ → ℝ)
        (A : Finset J) (z : J → α → ℕ → ℝ),
        G.Packets d τ U N f A a z →
        G.Packets d τ U N f A (fun i X t => e396_jet_curve G.w (x i X) ((n X:ℝ)+t)) z := by
  choose x h hb hs _hi he hm using fun i => G.normalize_offset (a i) (ha i) n
  refine ⟨x,hb,?_⟩
  intro d τ U N f A z p
  refine p.change (fun i _ => hm i U N) ?_
  intro i _ X
  rw [funext (he i X)]
  exact (ha i X).group_mul (hs i X)
end

              
section
open Finset
noncomputable section

variable {ι : Type} [Fintype ι] {G : E396Nil ι} {X k m d : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.rjRate (G : E396Nil ι) :=
  G.jetArchRate (Φ:=fun _ : Unit => id) (fun _ => E396WMap.id)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.rjRate_ok (G : E396Nil ι) :
    G.ArchControl (fun _ : Unit => id) G.rjRate :=
  G.jetArchControl (fun _ => E396WMap.id)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.rjCut (G : E396Nil ι) (k : ℕ) :=
  k + 2 + G.rjRate + e396JetInterp k

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.rjCut_bounds (G : E396Nil ι) (hX : G.rjCut k ≤ X) :
    1 ≤ X ∧ k+2 ≤ X ∧ G.rjRate ≤ X ∧ e396JetInterp k ≤ X := by
  unfold rjCut at hX
  omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.rj_eval (G : E396Nil ι) (hw : ∀ i, G.w i ≤ k)
    (hX : G.rjCut k ≤ X) {x : E396JetIdx G.w → ℝ} (hx : ∀ i, |x i| ≤ ((X^m:ℕ):ℝ))
    {a b : ℝ} (ha : |a| ≤ (X:ℝ)^d) (hb : |b| ≤ (X:ℝ)^d)
    (j : ℕ) (hj : j ≤ k) :
    e396_wsize G.w ((X:ℝ)^(m+d+2)) (e396_jet_curve G.w x (a*j+b)) := by
  obtain ⟨hpos,hk,_⟩ := G.rjCut_bounds hX
  have one : (1:ℝ) ≤ X := by exact_mod_cast hpos
  have h₀ : (1:ℝ) ≤ (X:ℝ)^d := one_le_pow₀ one
  have hj' : (j:ℝ)+2 ≤ X := by exact_mod_cast (show j+2 ≤ X by omega)
  have he : 1+|a*j+b| ≤ (X:ℝ)^(d+1) := by
    refine le_trans (add_le_add le_rfl (abs_add_le _ _)) ?_
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) j),pow_succ]
    have h₁ := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℝ) j)
    have h₂ := mul_le_mul_of_nonneg_left hj' (by positivity : 0 ≤ (X:ℝ)^d)
    linarith only [h₀,h₁,h₂,hb]
  refine (G.jet_eval_size hw _ hx _).mono (by positivity) ?_
  have hh : (((k+1)*X^m:ℕ):ℝ) ≤ (X:ℝ)^(m+1) := by
    rw [pow_succ']
    exact_mod_cast Nat.mul_le_mul_right (X^m) (show k+1 ≤ X by omega)
  rw [show m+d+2 = (m+1)+(d+1) by omega,pow_add]
  exact mul_le_mul hh he (by positivity) (by positivity)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.rj_mul (G : E396Nil ι) (hX : G.rjCut k ≤ X)
    {x y : ι → ℝ} (hx : e396_wsize G.w ((X:ℝ)^m) x) (hy : e396_wsize G.w ((X:ℝ)^m) y) :
    e396_wsize G.w ((X:ℝ)^(m+1)) (G.mul x y) := by
  obtain ⟨hp,_,hr,_⟩ := G.rjCut_bounds hX
  rw [pow_succ']
  exact (G.rjRate_ok.mul _ (one_le_pow₀ (by exact_mod_cast hp)) _ _ hx hy).mono
    (by positivity) (mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (by positivity))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.rj_inv (G : E396Nil ι) (hX : G.rjCut k ≤ X)
    {x : ι → ℝ} (hx : e396_wsize G.w ((X:ℝ)^m) x) :
    e396_wsize G.w ((X:ℝ)^(m+1)) (G.inv x) := by
  obtain ⟨hp,_,hr,_⟩ := G.rjCut_bounds hX
  rw [pow_succ']
  exact (G.rjRate_ok.inv _ (one_le_pow₀ (by exact_mod_cast hp)) _ hx).mono
    (by positivity) (mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (by positivity))

                                                   
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.RJBound (G : E396Nil ι) (X m : ℕ) (g : ℝ → ι → ℝ) :=
  ∃ x : E396JetIdx G.w → ℝ, (∀ j, |x j| ≤ (X:ℝ)^m) ∧ ∀ t, e396_jet_curve G.w x t = g t

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Seq.rj_bound {g : ℝ → ι → ℝ} (hg : G.Seq g)
    (hw : ∀ i, G.w i ≤ k) (hX : G.rjCut k ≤ X)
    (h : ∀ j : ℕ, j ≤ k → e396_wsize G.w ((X:ℝ)^m) (g j)) :
    G.RJBound X (m*k+1) g := by
  obtain ⟨hpos,_,_,hp⟩ := G.rjCut_bounds hX
  have hX' : (1:ℝ) ≤ X := by exact_mod_cast hpos
  obtain ⟨u,hu,he⟩ := hg.jet_bounded hw (show 0 < ((X:ℝ)^m)^k from by positivity)
    (fun j hj i => (h j hj i).trans (pow_le_pow_right₀ (one_le_pow₀ hX') (hw i)))
  refine ⟨u,fun j => (hu j).trans ?_,he⟩
  rw [pow_succ',pow_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (by positivity)
end
end

                
section
open Finset
noncomputable section

variable {V A J κ : Type} {n k M D Hgt X m N p d : ℕ} {δ : ℝ}
    {G : E396Nil (Fin n)} {P : G.RJAlphabet κ} {W : E396LiftGraph V (E396LiftLabel A J)}
    {B : E396Nil.RJGraph P W k M D Hgt}
    [Fintype V] [Fintype A] [Fintype J] (C : B.Correction X m N p δ)
    {g : V → E396JetIdx G.w → ℝ} (hg : ∀ x j, |g x j| ≤ 1) (hX : G.rjCut k ≤ X)
    {a b u v : ℝ} (ha : |a| ≤ (X:ℝ)^d) (hb : |b| ≤ (X:ℝ)^d)
    (hu : |u| ≤ (X:ℝ)^d) (hv : |v| ≤ (X:ℝ)^d)

include hg hX ha hb in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJGraph.Correction.h_size (x : V) (j : ℕ) (hj : j ≤ k) :
    e396_wsize G.w ((X:ℝ)^(m+d+3)) (C.h g x (a*j+b)) := by
  have hh (i : E396JetIdx G.w) : |g x i| ≤ ((X^m:ℕ):ℝ) :=
    (hg x i).trans (by exact_mod_cast Nat.one_le_pow m _ (G.rjCut_bounds hX).1)
  exact G.rj_mul hX (G.rj_eval B.hw hX hh ha hb j hj)
    (G.rj_eval B.hw hX (C.height x) ha hb j hj)

include hX ha hb in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJGraph.Correction.v_size (x : V) (j : ℕ) (hj : j ≤ k) :
    e396_wsize G.w ((X:ℝ)^(m+d+3)) (C.v x (a*j+b)) :=
  G.rj_inv hX (G.rj_eval B.hw hX (C.height x) ha hb j hj)

include hg hX ha hb in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJGraph.Correction.h_bound (x : V) :
    G.RJBound X ((m+d+3)*k+1) (fun t => C.h g x (a*t+b)) :=
  ((C.h_seq g x).reparam a b).rj_bound B.hw hX (C.h_size hg hX ha hb x)

include hX ha hb in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJGraph.Correction.v_bound (x : V) :
    G.RJBound X ((m+d+3)*k+1) (fun t => C.v x (a*t+b)) :=
  ((C.v_seq x).reparam a b).rj_bound B.hw hX (C.v_size hX ha hb x)

include hg hX ha hb hu hv in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJGraph.Correction.mixed_bound (x : V) :
    G.RJBound X ((m+d+4)*k+1) (fun t => C.mixed g x (a*t+b) (u*t+v)) :=
  (((C.h_seq g x).reparam a b).group_mul ((C.v_seq x).reparam u v)).rj_bound
    B.hw hX (fun j hj => G.rj_mul hX (C.h_size hg hX ha hb x j hj)
      (C.v_size hX hu hv x j hj))
end
end

                    
section
open Finset Polynomial
noncomputable section

variable {ι : Type} {G : E396Nil ι} {g : ℝ → ι → ℝ} {D X m : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Period.left_const (hg : G.Period g D) (u : ι → ℝ) :
    G.Period (fun t => G.mul u (g t)) D := by
  intro n
  obtain ⟨z,hz,he⟩ := (G.proj_eq_mul _ _).mp (hg n)
  dsimp only
  rw [← he,← G.assoc,G.proj_mul_int _ hz]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Period.congr_mod (hg : G.Period g D) {a b : ℤ}
    (h : a ≡ b [ZMOD D]) : G.proj (g a) = G.proj (g b) := by
  obtain ⟨q,hq⟩ := Int.modEq_iff_dvd.mp h
  have he := hg.periodic.zsmul q a
  change G.proj (g (a+q • (D:ℤ):ℤ)) = G.proj (g a) at he
  rw [zsmul_eq_mul,Int.cast_id,show a+q*D=b by linear_combination -hq] at he
  exact he.symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJBound.seq (hg : G.RJBound X m g) : G.Seq g := by
  obtain ⟨x,_,he⟩ := hg
  rw [← funext he]
  exact G.rjSeq _

variable [Fintype ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJBound.rescale (hg : G.RJBound X m g) (d : ℕ) :
    (G.rescale d).RJBound X m (fun t => (G.rescaleCover d).F.symm (g t)) := by
  obtain ⟨x,hx,he⟩ := hg
  unfold RJBound
  rw [G.rescale_weight]
  let R : ℝ := G.rescaleDegree d
  have hr : 1 ≤ R := by
    unfold R
    exact_mod_cast (show 1 ≤ G.rescaleDegree d from G.rescaleDegree_pos d)
  have hpos : 0 < R := zero_lt_one.trans_le hr
  refine ⟨fun j => R⁻¹*x j,fun j => ?_,fun t => ?_⟩
  · rw [abs_mul,abs_inv,abs_of_pos hpos]
    exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ hr)).trans (hx j)
  apply (G.rescaleCover d).F.injective
  rw [Equiv.apply_symm_apply,G.rescaleCover_apply,← he t]
  funext i
  simp only [e396_jet_curve,e396_jet_expand,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,
    Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_assoc,← mul_assoc,mul_inv_cancel₀ hpos.ne',one_mul]


section

variable {V A J κ : Type} {n k M D Hgt X m N p d : ℕ} {δ : ℝ}
    {G : E396Nil (Fin n)} {P : G.RJAlphabet κ} {W : E396LiftGraph V (E396LiftLabel A J)}
    {B : E396Nil.RJGraph P W k M D Hgt}
    [Fintype V] [Fintype A] [Fintype J] (C : B.Correction X m N p δ)
    (g : V → E396JetIdx G.w → ℝ) (hd : G.rescaleDegree d ∣ N)

include hd in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJGraph.Correction.v_project (x : V) :
    (G.rescale d).Period (fun t => (G.rescaleCover d).F.symm (C.v x t)) (C.period x) := by
  apply C.v_cover _ hd _ x
  intro z hz
  rw [← G.rescaleCover_apply,Equiv.symm_apply_apply]
  exact hz

include hd in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJGraph.Correction.v_project_affine (x : V) (a b : ℤ) :
    (G.rescale d).Seq (fun t => (G.rescaleCover d).F.symm (C.v x (a*t+b))) ∧
    (G.rescale d).Period (fun t => (G.rescaleCover d).F.symm (C.v x (a*t+b))) (C.period x) := by
  refine ⟨?_,(C.v_project hd x).affine a b⟩
  apply ((C.v_seq x).reparam a b).map
  rw [G.rescale_weight]
  exact (G.rescaleCover d).inv_poly.real

include hd in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJGraph.Correction.mixed_project_affine (x : V) (z : ℝ) (a b : ℤ) :
    (G.rescale d).Seq (fun t => (G.rescaleCover d).F.symm (C.mixed g x z (a*t+b))) ∧
    (G.rescale d).Period (fun t => (G.rescaleCover d).F.symm (C.mixed g x z (a*t+b)))
      (C.period x) := by
  obtain ⟨hs,hp⟩ := C.v_project_affine hd x a b
  simp only [mixed,E396Nil.Cover.symm_mul]
  exact ⟨hs.left_const _,hp.left_const _⟩

include hd in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJGraph.Correction.mixed_mod (x : V) (z : ℝ) {a b : ℤ}
    (he : a ≡ b [ZMOD C.period x]) :
    (G.rescale d).proj ((G.rescaleCover d).F.symm (C.mixed g x z a)) =
      (G.rescale d).proj ((G.rescaleCover d).F.symm (C.mixed g x z b)) := by
  simp only [mixed,E396Nil.Cover.symm_mul]
  exact ((C.v_project hd x).left_const _).congr_mod he

include hd in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJGraph.Correction.mixed_scramble (x : V) {a b : ℤ}
    (he : a*b ≡ 1 [ZMOD C.period x]) (z : ℤ) :
    (G.rescale d).proj ((G.rescaleCover d).F.symm (C.mixed g x z (a*(b*z)))) =
      (G.rescale d).proj ((G.rescaleCover d).F.symm (e396_jet_curve G.w (g x) z)) := by
  have hh : a*(b*z) ≡ z [ZMOD C.period x] := by
    simpa only [mul_assoc,one_mul] using he.mul_right z
  simpa only [Int.cast_mul,C.diagonal] using C.mixed_mod g hd x z hh


end
end
end

              
section
open Filter Function Finset Topology
noncomputable section

variable {α : Type*} {ι κ : Type} [Fintype ι] [Fintype κ]
    {G : E396Nil ι} {H : E396Nil κ} {T : H.Morphism G}
    {U : Ultrafilter α} {N : α → ℕ} {l r : α → ℝ → ι → ℝ}

omit [Fintype κ] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Smooth.plot_uniform (hl : G.Smooth U N l) (p : G.Plot) :
    ∃ F : ℝ → ι → ℝ, G.Seq F ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ X in (U : Filter α),
      ∀ t : E396Unit, ∀ b : ZMod p.D, ∀ x : G.Space,
        |p.obs (t,b,G.act (l X ((N X:ℝ)*t)) x) - p.obs (t,b,G.act (F t) x)| ≤ ε := by
  let : NeZero p.D := ⟨p.pos.ne'⟩
  let Q : C(G.Space,C(E396Unit × ZMod p.D,ℝ)) :=
    ContinuousMap.curry (show C(G.Space × (E396Unit × ZMod p.D),ℝ) from
      ⟨fun y => p.obs (y.2.1,y.2.2,y.1), p.obs.continuous.comp
        ((continuous_fst.comp continuous_snd).prodMk ((continuous_snd.comp continuous_snd).prodMk
          continuous_fst))⟩)
  obtain ⟨F,hF,he⟩ := hl.limit_test Q
  refine ⟨F,hF,?_⟩
  intro ε hε
  filter_upwards [he 1 ε hε] with X he t b x
  have ht : |(t:ℝ)| ≤ 1 := by rw [abs_of_nonneg t.property.1]; exact t.property.2
  have hh := ((Q (G.act (l X ((N X:ℝ)*t)) x) - Q (G.act (F t) x)).norm_coe_le_norm
    (t,b)).trans (he t ht x)
  rw [Real.norm_eq_abs] at hh
  exact hh

                                                                       
                                                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Plot.pull_separate (p : G.Plot) (hT : T.Filtered)
    (hl : G.Smooth U N l) (hr : G.Rational U r) :
    ∃ D : ℕ, 0 < D ∧ ∀ d : ℕ, 0 < d → D ∣ d → ∃ q : (H.rescale d).Plot,
      ∀ ε : ℝ, 0 < ε → ∀ᶠ X in (U : Filter α), ∀ (t : E396Unit) (n : ℕ) (x : κ → ℝ),
        |p.obs (t,n,G.proj (G.mul (l X ((N X:ℝ)*t)) (G.mul (T.F x) (r X n)))) -
          q.obs (t,n,(H.rescale d).proj ((H.rescaleCover d).F.symm x))| ≤ ε := by
  obtain ⟨M,hM,y,hy,hr'⟩ := hr.periodic
  obtain ⟨F,hF,hl'⟩ := hl.plot_uniform p
  obtain ⟨D,hD,hp⟩ := p.packet hT hF hM hy
  refine ⟨D,hD,?_⟩
  intro d hd hD'
  obtain ⟨q,c,hq,hc,hc',hp'⟩ := hp d hd hD'
  refine ⟨q,?_⟩
  intro ε hε
  filter_upwards [hr',hl' ε hε] with X he hs t n x
  have hn : G.proj (r X n) = G.proj (y n) := by
    simpa only [Int.cast_natCast] using he n
  rw [hp',map_natCast,hc',Equiv.apply_symm_apply,G.assoc,← G.act_proj,← G.act_proj,hn]
  simpa only [G.act_proj] using hs t n (G.act (T.F x) (G.proj (y n)))

                                                                   
                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Plot.pull_separate_cover {c : ℕ} (p : (G.rescale c).Plot) (hT : T.Filtered)
    (hl : G.Smooth U N l) (hr : G.Rational U r) :
    ∃ D : ℕ, 0 < D ∧ ∀ d : ℕ, 0 < d → D ∣ d → ∃ q : (H.rescale d).Plot,
      ∀ ε : ℝ, 0 < ε → ∀ᶠ X in (U : Filter α), ∀ (t : E396Unit) (n : ℕ) (x : κ → ℝ),
        |p.obs (t,n,(G.rescale c).proj ((G.rescaleCover c).F.symm
            (G.mul (l X ((N X:ℝ)*t)) (G.mul (T.F x) (r X n))))) -
          q.obs (t,n,(H.rescale d).proj ((H.rescaleCover d).F.symm x))| ≤ ε := by
  have hs : E396WMap true G.w (G.rescale c).w (G.rescaleCover c).F.symm := by
    rw [G.rescale_weight]
    exact (G.rescaleCover c).inv_poly
  let S : G.Morphism (G.rescale c) :=
    ⟨(G.rescaleCover c).F.symm,(G.rescaleCover c).symm_mul,hs.any⟩
  have hS : S.Filtered := hs
  have hST : (T.chain hS hT).Filtered := fun i => (hS i).comp hT
  simp only [E396Nil.Cover.symm_mul]
  exact p.pull_separate hST (hl.map hS) (hr.map hS)
end
end

               
section
open Function Finset Filter E396Nil
open scoped BigOperators Classical
noncomputable section

variable {w : E396Window} {d : ℕ} (H : ℕ → ℕ) (F : w.A) (M : E396Nil.Model d)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Model.fit_site (x : E396Site) :
    ∃ g : M.Path,
      ∀ n : ℕ, (∃ h : M.Path, ∀ k : ℕ, k < x.len H → F.val x.X ((x.start H:ℤ)+k) = M.eval h k) →
        n < x.len H → F.val x.X ((x.start H:ℤ)+n) = M.eval g n := by
  by_cases hx : ∃ h : M.Path, ∀ n : ℕ, n < x.len H → F.val x.X ((x.start H:ℤ)+n) = M.eval h n
  · obtain ⟨g,hg⟩ := hx
    exact ⟨g,fun n _ => hg n⟩
  exact ⟨⟨_,M.G.seq_const 0⟩,fun _ h => (hx h).elim⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.Model.siteCandidate : Candidate E396Site d where
  dim := @Fintype.card M.ι M.finite
  group := M.G.reindex (@Fintype.equivFin M.ι M.finite)
  path x t := (M.fit_site H F x).choose.val t ∘ (@Fintype.equivFin M.ι M.finite).symm
  seq x := M.G.reindexSeq _ (M.fit_site H F x).choose.property
  weight _ := M.weight _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.Model.sitePlot (c : ℝ) : (M.siteCandidate H F).group.Plot where
  D := 1
  pos := one_pos
  obs := ⟨fun z => M.F (M.G.unindex (@Fintype.equivFin M.ι M.finite) z.2.2) - c,
    (M.cont.comp ((M.G.unindex_continuous (@Fintype.equivFin M.ι M.finite)).comp
      (continuous_snd.comp continuous_snd))).sub continuous_const⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Model.sitePlot_eval (c : ℝ) (x : E396Site) (n : ℕ) :
    (M.sitePlot H F c).eval (x.len H) ((M.siteCandidate H F).path x) n =
      M.eval (M.fit_site H F x).choose n - c := by
  let e := @Fintype.equivFin M.ι M.finite
  let g := (M.fit_site H F x).choose
  change M.F (M.G.unindex e ((M.G.reindex e).proj (g.val n ∘ e.symm))) - c =
    M.F (M.G.proj (g.val (n:ℤ))) - c
  simp only [unindex_proj,comp_def,Equiv.symm_apply_apply,Int.cast_natCast]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Model.sitePlot_of_eval (c : ℝ) (x : E396Site) (g : M.Path)
    (hg : ∀ n : ℕ, n < x.len H → F.val x.X ((x.start H:ℤ)+n) = M.eval g ((x.start H:ℤ)+n)) :
    ∀ n : ℕ, n < x.len H → E396Site.word H F c x n =
      (M.sitePlot H F c).eval (x.len H) ((M.siteCandidate H F).path x) n := by
  have he : ∃ h : M.Path, ∀ n : ℕ, n < x.len H →
      F.val x.X ((x.start H:ℤ)+n) = M.eval h n := by
    refine ⟨M.shift g (x.start H),?_⟩
    intro n hn
    rw [M.eval_shift,add_comm (n:ℤ)]
    exact hg n hn
  intro n hn
  rw [M.sitePlot_eval,E396Site.word,(M.fit_site H F x).choose_spec n he hn]

end
end

                  
section
open Filter Finset Function
open scoped BigOperators Classical
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Site.inBlock (H : ℕ → ℕ) (x : E396Site) :=
  ∀ n : ℕ, n < x.len H →
    e396_blockIndex (H x.X ^ 3) 0 ((x.start H:ℤ)+n) = (x.stop H / H x.X ^ 3 : ℕ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.inBlock_of_start (x : E396Site) (H : ℕ → ℕ)
    (hp : 0 < H x.X) (hl : x.len H ≤ x.stop H)
    (hb : x.stop H / H x.X^3 * H x.X^3 ≤ x.start H) : x.inBlock H := by
  intro n hn
  have hd : 0 < H x.X^3 := by positivity
  have hu : x.start H + n < x.stop H := by unfold start; omega
  have hq : x.stop H < x.stop H / H x.X^3 * H x.X^3 + H x.X^3 := by
    simpa only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one,Nat.mul_comm (H x.X^3)] using
      Nat.lt_mul_div_succ (x.stop H) hd
  rw [e396_blockIndex_eq_iff hd,mem_Ico,zero_add]
  exact ⟨by exact_mod_cast hb.trans (Nat.le_add_right _ n),by exact_mod_cast hu.trans hq⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.inBlock_failure (x : E396Site) (H : ℕ → ℕ)
    (hp : 0 < H x.X) (hi : x.i ∈ e396_grid_nodes x.A (H x.X))
    (hl : x.len H ≤ x.stop H) (hu : x.len H ≤ H x.X^2) (hs : x.stop H ≤ 2*x.A)
    (hn : ¬ x.inBlock H) :
    x.i ∈ (range (2*x.A / H x.X^3 + 1)).biUnion fun b =>
      e396_grid_cover x.A (H x.X) (b * H x.X^3) := by
  let b := x.stop H / H x.X^3
  have hb : x.start H < b*H x.X^3 :=
    lt_of_not_ge (fun h => hn (x.inBlock_of_start H hp hl h))
  have hl' : b*H x.X^3 ≤ x.stop H := Nat.div_mul_le_self _ _
  have hu' : x.stop H + 1 ≤ b*H x.X^3 + H x.X^2 := by
    unfold start at hb
    omega
  refine mem_biUnion.mpr ⟨b,mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hs)),
    mem_filter.mpr ⟨hi,?_⟩⟩
  have hn' : 0 ≤ x.node H := by unfold node e396_grid_node; positivity
  have h1 : (↑(b*H x.X^3) : ℝ) ≤ x.node H :=
    (Nat.cast_le.mpr hl').trans (Nat.floor_le hn')
  have h2 : x.node H < (↑(b*H x.X^3) : ℝ) + (H x.X:ℝ)^2 := by
    apply (Nat.lt_floor_add_one (x.node H)).trans_le
    exact_mod_cast hu'
  change |(↑(b*H x.X^3) : ℝ) - x.node H| ≤ _
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h1)]
  linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_block_loss {A h : ℕ} (hh : 0 < h) (ha : h^3 ≤ A) :
    (((range (2*A / h^3 + 1)).biUnion fun b =>
      e396_grid_cover A h (b*h^3)).card : ℝ) / (A / h : ℕ) ≤ 30 / (h:ℝ) := by
  let V := (range (2*A / h^3 + 1)).biUnion fun b => e396_grid_cover A h (b*h^3)
  have he : h ≤ A := (Nat.le_self_pow (by decide : 3 ≠ 0) h).trans ha
  have hn := e396_grid_num hh he
  have hc : V.card ≤ (2*A/h^3+1)*(5*h) := by
    apply card_biUnion_le.trans
    have hu := sum_le_sum (s:=range (2*A/h^3+1))
      (fun b _ => e396_grid_cover_upper hh he (b*h^3))
    simpa only [sum_const,card_range,smul_eq_mul] using hu
  have hu : (2*A/h^3+1)*h^3 ≤ 3*A := by
    rw [add_mul,one_mul]
    have := Nat.div_mul_le_self (2*A) (h^3)
    omega
  have hv : V.card * h ≤ 30*(A/h) := by
    apply Nat.le_of_mul_le_mul_right _ hh
    calc
      _ ≤ ((2*A/h^3+1)*(5*h)) * h * h := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)
      _ = 5*((2*A/h^3+1)*h^3) := by ring
      _ ≤ 5*(3*A) := Nat.mul_le_mul_left _ hu
      _ ≤ _ := by linarith only [hn.2]
  rw [div_le_div_iff₀ (by exact_mod_cast hn.1) (by exact_mod_cast hh)]
  exact_mod_cast hv

end
end

               
section
open Function Finset Filter Topology MeasureTheory
open scoped BigOperators Classical
noncomputable section

variable {w : E396Window} {H : ℕ → ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.dyadic_block_loss {X : ℕ} (j : ℕ) (hH : 3 ≤ H X) (hX : H X ^ 4 ≤ X) :
    (𝔼 i ∈ e396_grid_nodes (X*2^j) (H X),
      if ¬(E396Site.mk X j i).inBlock H then (1:ℝ) else 0) ≤ 30 / (H X:ℝ) := by
  let A := X*2^j
  have hp : 0 < H X := by omega
  have h2 : H X ^ 2 ≤ X := (Nat.pow_le_pow_right hp (by decide : 2 ≤ 4)).trans hX
  have ha : H X ^ 3 ≤ A := ((Nat.pow_le_pow_right hp (by decide : 3 ≤ 4)).trans hX).trans
    (Nat.le_mul_of_pos_right _ (by positivity))
  rw [expect_eq_sum_div_card,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  refine le_trans ?_ (e396_grid_block_loss hp ha)
  rw [show (e396_grid_nodes (X*2^j) (H X)).card = A/H X from card_range _]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (by positivity)
  intro i hi
  obtain ⟨hi,hn⟩ := mem_filter.mp hi
  let x := E396Site.mk X j i
  exact x.inBlock_failure H hp hi (x.len_le_stop H hH h2 hi)
    (x.len_bounds H hH h2 hi).2 (x.stop_le H hH h2 hi) hn

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.superScale.sites_block_loss (hH : w.superScale H) :
    Tendsto (fun X => hH.sites.avg X (fun x => if ¬x.inBlock H then (1:ℝ) else 0))
      w.base (𝓝 0) := by
  have ht : Tendsto (fun X => 30 / (H X:ℝ)) w.base (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hH.tendsto)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · exact Eventually.of_forall fun X => sum_nonneg fun x hx =>
      mul_nonneg (hH.sites.nonneg X x hx) (by dsimp only; split <;> norm_num)
  filter_upwards [hH.tendsto.eventually_ge_atTop 3,hH.2,
    w.cofinal (e396_tendsto_sqrt_log.eventually_gt_atTop 0)] with X hp hx ht
  rw [hH.sites_avg]
  calc
    _ ≤ 𝔼 _ ∈ range (Nat.sqrt (Nat.log 2 X)), 30 / (H X:ℝ) :=
      expect_le_expect fun j _ => E396Site.dyadic_block_loss j hp hx
    _ = _ := expect_const ⟨0,mem_range.mpr ht⟩ _

variable [MeasurableSpace (Ultrafilter E396Site)] [BorelSpace (Ultrafilter E396Site)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.superScale.ae_inBlock (hH : w.superScale H) :
    ∀ᵐ (U : Ultrafilter E396Site) ∂hH.sites.μ, ∀ᶠ x in (U : Filter E396Site), x.inBlock H := by
  rw [hH.sites.ae_event_iff_zero]
  apply tendsto_nhds_unique (hH.sites.event_tendsto {x | ¬x.inBlock H})
  refine hH.sites_block_loss.congr' (Eventually.of_forall fun X => ?_)
  refine sum_congr rfl fun x _ => ?_
  simp only [Set.mem_ofPred_eq,mul_ite,mul_one,mul_zero]

end
end

                    
section
open Function Finset Filter Topology MeasureTheory E396Nil
open scoped BigOperators Classical
noncomputable section

variable {w : E396Window} {H : ℕ → ℕ} {d : ℕ} {U : Ultrafilter E396Site}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.model_on_window {F : w.A} {L : List (E396Nil.Model d)}
    (hL : ∀ᶠ X in w.base, ∀ b : ℤ, ∃ M ∈ L, ∃ g : M.Path, ∀ n : ℤ,
      e396_blockIndex (H X ^ 3) 0 n = b → F.val X n = M.eval g n)
    (hU : Tendsto E396Site.X (U : Filter E396Site) w.base)
    (hb : ∀ᶠ x in (U : Filter E396Site), x.inBlock H) (c : ℝ) :
    ∃ j : Fin L.length, ∀ᶠ x in (U : Filter E396Site), ∀ n : ℕ, n < x.len H →
      E396Site.word H F c x n = ((L.get j).sitePlot H F c).eval (x.len H)
        (((L.get j).siteCandidate H F).path x) n := by
  let P (x : E396Site) (j : Fin L.length) := ∀ n : ℕ, n < x.len H →
    E396Site.word H F c x n = ((L.get j).sitePlot H F c).eval (x.len H)
      (((L.get j).siteCandidate H F).path x) n
  have he : ∀ᶠ x in (U : Filter E396Site), ∃ j, P x j := by
    filter_upwards [hU.eventually hL,hb] with x hx h
    obtain ⟨M,hm,g,hg⟩ := hx (x.stop H / H x.X^3 : ℕ)
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hm
    exact ⟨j,(L.get j).sitePlot_of_eval H F c x g (fun n hn => hg _ (h n hn))⟩
  change ∃ j, ∀ᶠ x in (U : Filter E396Site), P x j
  by_contra hn
  have hn' : ∀ j, ∀ᶠ x in (U : Filter E396Site), ¬P x j :=
    fun j => Ultrafilter.eventually_not.mpr (fun hj => hn ⟨j,hj⟩)
  obtain ⟨x,⟨j,hj⟩,hx⟩ := (he.and (eventually_all.mpr hn')).exists
  exact hx j hj

variable [MeasurableSpace (Ultrafilter E396Site)] [BorelSpace (Ultrafilter E396Site)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.superScale.site_candidates_exact (hH : w.superScale H)
    (G : ℕ → w.A) (hg : ∀ i, w.blockNil d (fun X => H X^3) (fun _ => 0) (G i)) (c : ℝ) :
    ∃ (r : ℕ → E396Nil.Candidate E396Site d) (p : ∀ j, (r j).group.Plot),
      ∀ᵐ (U : Ultrafilter E396Site) ∂hH.sites.μ, ∀ i, ∃ j,
        ∀ᶠ x in (U : Filter E396Site), ∀ n : ℕ, n < x.len H →
          E396Site.word H (G i) c x n = (p j).eval (x.len H) ((r j).path x) n := by
  unfold blockNil at hg
  choose L hL using hg
  let J := Σ i : ℕ, Fin (L i).length
  let M : Option J → E396Nil.Model d
    | none => E396Nil.Model.zero d
    | some ⟨i,j⟩ => (L i).get j
  let F : Option J → w.A
    | none => G 0
    | some ⟨i,_⟩ => G i
  obtain ⟨a,ha⟩ := exists_surjective_nat (Option J)
  refine ⟨fun n => (M (a n)).siteCandidate H (F (a n)),
    fun n => (M (a n)).sitePlot H (F (a n)) c,?_⟩
  filter_upwards [hH.ae_inBlock,hH.sites.ae_level] with U hb hu i
  obtain ⟨j,hj⟩ := E396Site.model_on_window (hL i) hu hb c
  obtain ⟨n,hn⟩ := ha (some ⟨i,j⟩)
  let P (t : Option J) := ∀ᶠ x in (U : Filter E396Site), ∀ k : ℕ, k < x.len H →
    E396Site.word H (G i) c x k =
      ((M t).sitePlot H (F t) c).eval (x.len H) (((M t).siteCandidate H (F t)).path x) k
  exact ⟨n,(congrArg P hn).mpr hj⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.superScale.site_candidates (hH : w.superScale H)
    (G : ℕ → w.A) (hg : ∀ i, w.blockNil d (fun X => H X^3) (fun _ => 0) (G i)) (c : ℝ) :
    ∃ r : ℕ → E396Nil.Candidate E396Site d,
      ∀ᵐ (U : Ultrafilter E396Site) ∂hH.sites.μ, ∀ i, ∃ j,
        (r j).group.View U (E396Site.len H) (r j).path (E396Site.word H (G i) c) := by
  obtain ⟨r,p,hr⟩ := hH.site_candidates_exact G hg c
  refine ⟨r,?_⟩
  filter_upwards [hr] with U hu i
  obtain ⟨j,hj⟩ := hu i
  refine ⟨j,p j,?_⟩
  intro ε hε
  filter_upwards [hj] with x hx n hn
  simpa only [hx n hn,sub_self,abs_zero] using hε.le

end
end

                
section
open Filter MeasureTheory Topology

noncomputable section

variable {α : Type} {L : E396Law α} {U : Ultrafilter α}
    {N : α → ℕ} {f : α → ℕ → ℝ} {d n : ℕ} {G : E396Nil (Fin n)} {τ : ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Active.reindex (h : G.Active τ U N f) (e : Equiv.Perm (Fin n)) :
    (G.reindex e).Active τ U N f := by
  obtain ⟨g,k,hg,hs,hk,hl⟩ := h
  let a := fun X t => g X t ∘ e.symm
  have hm : (G.reindex e).Match G U N a g := G.match_reindex e
  exact ⟨a,k,fun X i => hg X _,hm.image.strong hs hg,hm.project_iff.mpr hk,hl⟩

variable [MeasurableSpace (Ultrafilter α)] [BorelSpace (Ultrafilter α)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.active_packets_ordered (hf : E396UnitBound f)
    (hN : ∀ᵐ (U : Ultrafilter α) ∂L.μ, Tendsto N (U : Filter α) atTop)
    (hm : ∀ᵐ U ∂L.μ, E396Nil.LocalModels d U N f)
    (hp : ¬ ∀ᵐ U ∂L.μ, E396Inner U N f f = 0) :
    ∃ (n : ℕ) (G : E396Nil (Fin n)) (τ : ℝ) (K : ℕ)
      (a : Fin K → α → ℝ → Fin n → ℝ) (z : Fin K → α → ℕ → ℝ) (A : α → Finset (Fin K)),
      0 < τ ∧ Monotone G.w ∧ (∀ i, G.w i < d) ∧ (∀ i X,G.Seq (a i X)) ∧ (∀ i,E396UnitBound (z i)) ∧
      (∀ᵐ (U : Ultrafilter α) ∂L.μ, ∃ B, (∀ᶠ X in (U : Filter α), A X = B) ∧
        G.Packets d τ U N f B a z) ∧
      ¬ ∀ᵐ (U : Ultrafilter α) ∂L.μ, ∀ᶠ X in (U : Filter α), A X = ∅ := by
  obtain ⟨n,H,τ,ht,hw',hmin,hn'⟩ := E396Law.active hf hN hm hp
  let e := (Tuple.sort H.w).symm
  let G := H.reindex e
  have ho : Monotone G.w := Tuple.monotone_sort H.w
  have hw (i) : G.w i < d := hw' _
  have hn : ¬ ∀ᵐ U ∂L.μ, ¬ G.Active τ U N f := fun h =>
    hn' (h.mono fun _ hu hu' => hu (hu'.reindex e))
  obtain ⟨K,hK⟩ := exists_nat_gt (1/τ)
  obtain ⟨a,z,A,ha,hz,hA⟩ := E396Law.local_packets hf hN hm hmin hw ht
    ((div_lt_iff₀ ht).mp hK).le
  refine ⟨n,G,τ,K,a,z,A,ht,ho,hw,ha,hz,hA,fun h => hn ?_⟩
  filter_upwards [hA,h] with U hA h
  rintro ⟨g,k,hg,hs,hk,hl⟩
  obtain ⟨B,hB,hp⟩ := hA
  obtain ⟨i,hi,_⟩ := hp.full _ _ hg hs hk hl
  obtain ⟨X,hX,hX'⟩ := (hB.and h).exists
  rw [← hX,hX'] at hi
  exact Finset.notMem_empty _ hi
end
end

                  
section
open Filter Finset
noncomputable section

variable {V A J κ : Type} [Fintype κ] {n k c Y H X M D : ℕ} {C : ℝ}
    {G : E396Nil (Fin n)} (P : G.RJAlphabet κ)
    {W : E396LiftGraph V (E396LiftLabel A J)} {π : A → ℕ}

                                                                   
                                                                     
                                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.RJAlphabet.LocalPair (k D : ℕ) (C : ℝ) (H p q : ℕ) (o : ℤ)
    (i : κ) (x y : E396JetIdx G.w → ℝ) : Prop :=
  ∃ (m : ℤ) (M N : ℕ) (ε γ : ℝ → Fin n → ℝ),
    H^2 ≤ 3*N ∧ N ≤ 2*(p*M) ∧ |(p:ℤ)*m - (o-N)| ≤ N ∧
    G.Seq ε ∧ (∀ t : ℝ, |t| ≤ (6*(k:ℝ)+18)*M → ∀ i, |ε t i| ≤ C) ∧
    G.Seq γ ∧ (∀ n : ℤ, ∀ i, e396_clear D (γ n i)) ∧
    ∀ t : ℝ, e396_jet_curve G.w x (p*(m+t)) = G.mul (ε t)
      (G.mul (P.Φ i (e396_jet_curve G.w y (q*(m+t)))) (γ t))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.RJAlphabet.GridPairs (k D : ℕ) (C : ℝ) (L : W.Grid π c Y H)
    (tag : V → E396LiftLabel A J → κ) (g : V → E396JetIdx G.w → ℝ) : Prop :=
  ∀ x a, W.ok x a → P.LocalPair k D C H (π a.1) (π a.2.1) ⌊L.center x⌋
    (tag x a) (g x) (g (W.step x a))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.Grid.osize (L : W.Grid π c Y H) (hY : Y ≤ X^2) (x : V) :
    |(⌊L.center x⌋:ℝ)| ≤ 2*(X:ℝ)^2 := by
  have hh : 0 ≤ L.center x := (Nat.cast_nonneg Y).trans (L.range x).1
  rw [abs_of_nonneg (by exact_mod_cast Int.floor_nonneg.mpr hh)]
  exact (Int.floor_le _).trans ((L.range x).2.trans (by exact_mod_cast Nat.mul_le_mul_left 2 hY))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJAlphabet.pairGraph (hord : Monotone G.w) (hw : ∀ i, G.w i ≤ k)
    (hX : P.jetCut k (e396JetLeftSize k C) ≤ X) (hY : Y ≤ X^2)
    (hM : 0 < M) (hM' : 2*M ≤ X^2) (hD : 0 < D)
    (hinj : Function.Injective π) (hπ : ∀ p, (π p).Prime ∧ M ≤ π p ∧ π p ≤ 2*M)
    (L : W.Grid π c Y H) (tag : V → E396LiftLabel A J → κ)
    (g : V → E396JetIdx G.w → ℝ) (hg : ∀ x j, |g x j| ≤ 1) (h : P.GridPairs k D C L tag g) :
    ∃ B : E396Nil.RJGraph P W k M (e396JetIntDen D k) (X^3),
      B.label = π ∧ B.j = tag ∧
      (∀ x a, W.ok x a → ∀ i, e396_clear D (e396_jet_curve G.w (B.γ x a) 0 i)) ∧
      ∃ L' : W.Grid B.label c Y H, (∀ x, L'.node x = L.node x ∧ L'.port x = L.port x) ∧
        B.GridStep L' g (e396JetLeftSize k C) := by
  classical
  have he (x : V) (a : E396LiftLabel A J) (ha : W.ok x a) :
      ∃ e z, (∀ j, |e j| ≤ (e396JetLeftSize k C:ℝ)) ∧
        E396JetHeight G.w (e396JetIntDen D k) (X^3) z ∧
        (∀ i, e396_clear D (e396_jet_curve G.w z 0 i)) ∧
        ∀ t : ℝ, e396_jet_curve G.w (g x) (π a.1*t) =
          G.mul (e396_jet_curve G.w e (L.unitCoord x (π a.1*t)))
            (G.mul (P.Φ (tag x a) (e396_jet_curve G.w (g (W.step x a)) (π a.2.1*t)))
              (e396_jet_curve G.w z t)) := by
    obtain ⟨m,M,N,ε,γ,hN,hl,hm,hε,he,hγ,hz,ht⟩ := h x a ha
    obtain ⟨e,z,he',hz',hv,h'⟩ := P.pairJet (tag x a) hw hX L.pos (L.osize hY x)
      ((hπ _).2.2.trans hM') ((hπ _).2.2.trans hM') (hπ _).1.pos hN hl hm
      (hg x) (hg (W.step x a)) hε he hγ hD hz ht
    refine ⟨e,z,he',hz',?_,?_⟩
    · rw [hv,zero_sub]
      simpa only [Int.cast_neg] using hz (-m)
    intro t
    unfold E396LiftGraph.Grid.unitCoord E396LiftGraph.Grid.origin
    push_cast
    exact h' t
  choose! e z he hz hv ht using he
  let B : E396Nil.RJGraph P W k M (e396JetIntDen D k) (X^3) :=
    ⟨hord,hw,π,hinj,fun p => (hπ p).1,fun p => (hπ p).2.1,fun p => (hπ p).2.2,hM,
      e396JetIntDen_pos hD k,pow_pos ((P.jetCut_pos k (e396JetLeftSize_pos k C)).trans_le hX) _,
      tag,z,hz⟩
  exact ⟨B,rfl,rfl,hv,L,fun _ => ⟨rfl,rfl⟩,fun x a ha => ⟨e x a,he x a ha,ht x a ha⟩⟩
end
end

                 
section
open Finset Filter Function Polynomial
noncomputable section

                                                                
                                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Nil.JetRule {n : ℕ} (G : E396Nil (Fin n)) where
  m : G.Morphism G
  sub : m.Submersion
  B : Fin n → ℕ
  D : Fin n → ℕ
  pos : ∀ i, 0 < D i

variable {α : Type*} {n k : ℕ} {G : E396Nil (Fin n)} (R : G.JetRule)
    {U : Ultrafilter α} {M : α → ℕ} {x y : α → ℝ → Fin n → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.JetRule.LocalTrack (N : ℕ) (g h : ℝ → Fin n → ℝ) :=
  R.m.LocalTrack R.B R.D N g h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.jetMatch :
    G.Match G U M x y ↔ ∃ R : G.JetRule, ∀ᶠ X in (U : Filter α), R.LocalTrack (M X) (x X) (y X) := by
  constructor
  · rintro ⟨m,hs,_,h⟩
    obtain ⟨B,D,hd,he⟩ := m.track_iff_local.mp h
    exact ⟨⟨m,hs,B,D,hd⟩,he⟩
  rintro ⟨R,h⟩
  exact ⟨R.m,R.sub,R.sub.injective_of_card rfl,R.m.track_iff_local.mpr ⟨R.B,R.D,R.pos,h⟩⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.JetRule.rev :=
  (R.sub.inverse (R.sub.injective_of_card rfl)).choose

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.JetRule.rev_spec :
    R.rev.Submersion ∧ RightInverse R.rev.F R.m.F ∧ LeftInverse R.rev.F R.m.F :=
  (R.sub.inverse (R.sub.injective_of_card rfl)).choose_spec

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396Nil.JetRule.Tags (S : Finset G.JetRule) := Option (↥S × Bool)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.JetRule.alphabet (S : Finset G.JetRule) : G.RJAlphabet (Tags S) where
  m
    | none => Morphism.ident G
    | some (r,false) => r.val.m
    | some (r,true) => r.val.rev
  filtered := by
    rintro (_|⟨r,_|_⟩)
    · exact Morphism.filtered_ident G
    · exact r.val.sub.1
    exact r.val.rev_spec.1.1
  rev := Option.map (fun x => (x.1,!x.2))
  inv := by
    rintro (_|⟨r,_|_⟩) x
    · rfl
    · exact r.val.rev_spec.2.2 x
    exact r.val.rev_spec.2.1 x
  inv' := by
    rintro (_|⟨r,_|_⟩) x
    · rfl
    · exact r.val.rev_spec.2.1 x
    exact r.val.rev_spec.2.2 x

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.JetRule.den (S : Finset G.JetRule) := ∏ r ∈ S, ∏ i, r.D i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.JetRule.den_pos (S : Finset G.JetRule) : 0 < den S :=
  prod_pos fun r _ => prod_pos fun i _ => r.pos i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.JetRule.dvd_den {S : Finset G.JetRule} (h : R ∈ S) (i : Fin n) :
    R.D i ∣ den S :=
  (dvd_prod_of_mem R.D (mem_univ i)).trans (dvd_prod_of_mem (fun r : G.JetRule => ∏ i, r.D i) h)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.JetRule.bound (S : Finset G.JetRule) (k : ℕ) : ℝ :=
  ∑ r ∈ S, ∑ i, ∑ j ∈ range (G.w i+1), (r.B i:ℝ)*(6*(k:ℝ)+18)^j

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.JetRule.control {S : Finset G.JetRule} (h : R ∈ S)
    {N : ℕ} {g : ℝ → Fin n → ℝ} (hg : G.Seq g)
    (hb : ∀ i, ∀ P : ℝ[X], (∀ t, P.eval t = g t i) → ∀ j, |P.coeff j| * (N:ℝ)^j ≤ R.B i)
    {t : ℝ} (ht : |t| ≤ (6*(k:ℝ)+18)*N) (i : Fin n) : |g t i| ≤ bound S k := by
  obtain ⟨P,hP,he⟩ := hg i
  rw [he,eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
  unfold bound
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (single_le_sum (fun r _ => by positivity) h))
  refine le_trans ?_ (single_le_sum (fun i _ => by positivity) (mem_univ i))
  refine sum_le_sum ?_
  intro j _
  rw [abs_mul,abs_pow]
  calc
    _ ≤ |P.coeff j| *((6*(k:ℝ)+18)*N)^j :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ht j) (abs_nonneg _)
    _ = |P.coeff j| *(N:ℝ)^j*(6*(k:ℝ)+18)^j := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hb i P (fun t => (he t).symm) j) (by positivity)
end
end

                  
section
open Finset Filter Function
noncomputable section

variable {α : Type*} {n k s l : ℕ} (G : E396Nil (Fin n)) {U : Ultrafilter α}
    {M : α → ℕ} {x y : α → ℝ → Fin n → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.JetRule.countable : Countable G.JetRule := by
  have _ct : Countable (G.Morphism G) := E396Nil.Morphism.instCountable
  let f (r : G.JetRule) := (r.m,r.B,r.D)
  have hc : Injective f := by
    rintro ⟨m,hm,B,D,hD⟩ ⟨m',hm',B',D',hD'⟩ h
    change (m,B,D) = (m',B',D') at h
    cases h
    rfl
  exact hc.countable

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.jetRuleCode : G.JetRule ↪ ℕ := by
  have _ct := JetRule.countable G
  exact ⟨(Countable.exists_injective_nat G.JetRule).choose,
    (Countable.exists_injective_nat G.JetRule).choose_spec⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.jetRules (s : ℕ) : Finset G.JetRule :=
  (range s).preimage G.jetRuleCode G.jetRuleCode.injective.injOn

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.mem_jetRules (r : G.JetRule) :
    r ∈ G.jetRules s ↔ G.jetRuleCode r < s := mem_preimage.trans mem_range

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.jetRules_mono : Monotone G.jetRules :=
  fun _ _ h _ hr => (G.mem_jetRules _).mpr (((G.mem_jetRules _).mp hr).trans_le h)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.jetLocal (s N : ℕ) (u v : ℝ → Fin n → ℝ) : Prop :=
  ∃ r ∈ G.jetRules s, r.LocalTrack N u v

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.jetLocal_mono (h : s ≤ l) {N : ℕ} {u v : ℝ → Fin n → ℝ} :
    G.jetLocal s N u v → G.jetLocal l N u v :=
  fun ⟨r,hr,h0⟩ => ⟨r,G.jetRules_mono h hr,h0⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.match_iff_jetLocal :
    G.Match G U M x y ↔ ∃ s : ℕ, ∀ᶠ X in (U : Filter α), G.jetLocal s (M X) (x X) (y X) := by
  rw [E396Nil.jetMatch]
  constructor
  · rintro ⟨r,hr⟩
    exact ⟨G.jetRuleCode r + 1,hr.mono fun _ h => ⟨r,(G.mem_jetRules _).mpr (by omega),h⟩⟩
  rintro ⟨s,h⟩
  by_contra hn
  have hh (r : G.JetRule) (_ : r ∈ G.jetRules s) :
      ∀ᶠ X in (U : Filter α), ¬ r.LocalTrack (M X) (x X) (y X) :=
    Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp (fun he => hn ⟨r,he⟩))
  obtain ⟨X,⟨r,hr,hx⟩,he⟩ := (h.and ((Finset.eventually_all _).mpr hh)).exists
  exact he r hr hx

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396Nil.jetTags (s : ℕ) := JetRule.Tags (G.jetRules s)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.jetAlphabet (s : ℕ) : G.RJAlphabet (G.jetTags s) :=
  JetRule.alphabet (G.jetRules s)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.jetDen (s : ℕ) := JetRule.den (G.jetRules s)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.jetDen_pos (s : ℕ) : 0 < G.jetDen s := JetRule.den_pos _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.jetBound (s k : ℕ) := JetRule.bound (G.jetRules s) k

variable {G}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.jetLocal.localPair {H p q M N : ℕ} {o m : ℤ}
    {x y : E396JetIdx G.w → ℝ}
    (h : G.jetLocal s M (fun t => e396_jet_curve G.w x (p*(m+t)))
      (fun t => e396_jet_curve G.w y (q*(m+t))))
    (hN : H^2 ≤ 3*N) (hl : N ≤ 2*(p*M)) (hm : |(p:ℤ)*m - (o-N)| ≤ N) (k : ℕ) :
    ∃ i, (G.jetAlphabet s).LocalPair k (G.jetDen s) (G.jetBound s k) H p q o i x y := by
  obtain ⟨r,hr,ε,γ,hε,hγ,he,hz,ht⟩ := h
  refine ⟨some (⟨r,hr⟩,false),m,M,N,ε,γ,hN,hl,hm,hε,
    fun _ hu i => r.control hr hε he hu i,hγ,fun n i =>
      (hz i n).mono (r.dvd_den hr i),?_⟩
  intro t
  exact (ht t).trans (G.assoc _ _ _)
end
end

                 
section
open Filter Finset
noncomputable section

variable {α : Type*} {n s l : ℕ} (G : E396Nil (Fin n)) (H : ℕ → ℕ)
    (e : E396Jump) (x y : E396JetIdx G.w → ℝ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.jetEdge (s : ℕ) (H : ℕ → ℕ) (e : E396Jump)
    (x y : E396JetIdx G.w → ℝ) : Prop :=
  G.jetLocal s (e.len H)
    (fun t => e396_jet_curve G.w x (e.p*(e.first H+t)))
    (fun t => e396_jet_curve G.w y (e.q*(e.first H+t)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.jetEdge_mono (h : s ≤ l) :
    G.jetEdge s H e x y → G.jetEdge l H e x y := G.jetLocal_mono h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.match_iff_jetEdge {U : Ultrafilter α} (e : α → E396Jump)
    (x y : α → E396JetIdx G.w → ℝ) :
    G.Match G U (fun X => (e X).len H)
      (fun X t => e396_jet_curve G.w (x X) ((e X).p*((e X).first H+t)))
      (fun X t => e396_jet_curve G.w (y X) ((e X).q*((e X).first H+t))) ↔
      ∃ s : ℕ, ∀ᶠ X in (U : Filter α), G.jetEdge s H (e X) (x X) (y X) :=
  G.match_iff_jetLocal

                                                                  
                                                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Jump.Room : Prop where
  jump : ((e.y H).i:ℤ) = e.x.i + e.delta H
  large : H e.x.X ^ 2 ≤ 3 * e.x.len H
  half : e.x.len H ≤ 2*(e.p*e.len H)
  first : |(e.p:ℤ)*e.first H - (⌊e.x.node H⌋-e.x.len H)| ≤ e.x.len H

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Jump.room (hH : 3 ≤ H e.x.X) (hX : H e.x.X^2 ≤ e.x.X)
    (hi : e.x.i ∈ e396_grid_nodes e.x.A (H e.x.X)) (hp : 0 < e.p)
    (hj : ((e.y H).i:ℤ) = e.x.i + e.delta H)
    (hi' : e.left H + e.p*e.len H ≤ e.x.len H) (hh : e.x.len H ≤ 2*(e.p*e.len H)) :
    e.Room H := by
  refine ⟨hj,(e.x.len_bounds H hH hX hi).1,hh,?_⟩
  have hn := (Nat.cast_nonneg _).trans (e.x.node_range H hH hX hi).1
  have he : (e.x.stop H:ℤ) = ⌊e.x.node H⌋ := Int.natCast_floor_eq_floor hn
  rw [← he,← Nat.cast_mul, e.first_left H hp,← e.x.start_len H hH hX hi]
  rw [abs_le]
  omega

variable {G H e x y}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.jetEdge.localPair (h : G.jetEdge s H e x y) (hr : e.Room H) (k : ℕ) :
    ∃ i, (G.jetAlphabet s).LocalPair k (G.jetDen s) (G.jetBound s k)
      (H e.x.X) e.p e.q ⌊e.x.node H⌋ i x y := by
  unfold jetEdge at h
  simp only [← Int.cast_natCast (R:=ℝ) (e.first H)] at h
  exact h.localPair hr.large hr.half hr.first k

                                                                        
                                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.jetEdge.least (h : G.jetEdge s H e x y) :
    ∃ r : G.JetRule, (∀ l, G.jetEdge l H e x y → r ∈ G.jetRules l) ∧
      r.LocalTrack (e.len H)
        (fun t => e396_jet_curve G.w x (e.p*(e.first H+t)))
        (fun t => e396_jet_curve G.w y (e.q*(e.first H+t))) := by
  classical
  have he : ∃ l, G.jetEdge l H e x y := ⟨s,h⟩
  have h0 := Nat.find_spec he
  obtain ⟨r,hr,h0⟩ := h0
  exact ⟨r,fun _ hl => G.jetRules_mono (Nat.find_min' he hl) hr,h0⟩
end
end

                 
section
open Filter Finset
noncomputable section

                                                                    
                                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.jetGood {n c : ℕ} (G : E396Nil (Fin n)) (s : ℕ) (H : ℕ → ℕ)
    (S : E396Site → Finset (Fin c)) (g : Fin c → E396Site → E396JetIdx G.w → ℝ)
    (e : E396Jump) : Prop :=
  ∀ i ∈ S e.x, ∃ l ∈ S (e.y H),
    G.jetEdge s H e (g i e.x) (g l (e.y H)) ∧
    G.jetEdge s H (e.rev H) (g l (e.y H)) (g i e.x) ∧
    (∀ r ∈ S (e.y H), G.jetEdge s H e (g i e.x) (g r (e.y H)) → r = l) ∧
    (∀ r ∈ S e.x, G.jetEdge s H (e.rev H) (g l (e.y H)) (g r e.x) → r = i)
end
end

              
section
open Filter MeasureTheory Topology

noncomputable section

variable {α β γ : Type*} {ι J K : Type} [Fintype ι] [DecidableEq ι]
    {U : Ultrafilter α} {V : Ultrafilter β} {W : Ultrafilter γ}
    {N : α → ℕ} {M : β → ℕ} {R : γ → ℕ}
    {f : α → ℕ → ℝ} {v v' : β → ℕ → ℝ} {f' : γ → ℕ → ℝ}
    {d : ℕ} {G : E396Nil ι} {τ : ℝ} {A : Finset J} {B : Finset K}
    {a : J → α → ℝ → ι → ℝ} {z : J → α → ℕ → ℝ}
    {a' : K → γ → ℝ → ι → ℝ} {z' : K → γ → ℕ → ℝ}
    {s : E396Sample U N V M} {r : E396Sample W R V M}

                                                                           
                                                                         
                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Packets.cross (p : G.Packets d τ U N f A a z)
    (q : G.Packets d τ W R f' B a' z') (ht : 0 ≤ τ) (hw : ∀ i,G.w i < d)
    (hf : E396UnitBound f) (hf' : E396UnitBound f')
    (hv : E396UnitBound v) (hv' : E396UnitBound v')
    (hs : s.Structured d f v) (hr : r.Structured d f' v') (he : E396Distance V M v v' = 0)
    (i : J) (hi : i ∈ A) :
    ∃! j, j ∈ B ∧ G.Match G V M (s.path (a i)) (r.path (a' j)) := by
  obtain ⟨b,hb,_⟩ := p.sample ht hw hf hv hs
  obtain ⟨b',hb',_⟩ := q.sample ht hw hf' hv' hr
  have h := hb.congr (hv.bound V M) (hv'.bound V M) he
  obtain ⟨j,hj,hm⟩ := hb'.full _ _ (h.seq i hi) (h.strong i hi) (h.project i hi) (h.large i hi)
  refine ⟨j,⟨hj,hm⟩,?_⟩
  rintro k ⟨hk,hk'⟩
  by_contra hn
  exact hb'.apart k hk j hj hn (hk'.symm.trans hm)

                                                                             
                                                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Packets.common (p : G.Packets d τ U N f A a z)
    (q : G.Packets d τ W R f' B a' z')
    (hf : E396UnitBound f) (hf' : E396UnitBound f')
    (hv : E396UnitBound v) (hv' : E396UnitBound v')
    (hs : s.Structured d f v) (hr : r.Structured d f' v') (he : E396Distance V M v v' = 0)
    {i : J} (hi : i ∈ A) {j : K} (hj : j ∈ B)
    (hm : G.Match G V M (s.path (a i)) (r.path (a' j))) :
    ∃ b, E396UnitBound b ∧ s.Regular G (a i) (z i) b ∧ r.Regular G (a' j) (z' j) b ∧
      E396Inner U N (z i) (z i) = E396Inner W R (z' j) (z' j) ∧
      (∀ k, G.Sees U N (a i) k → E396Distance U N (z i) k = E396Distance V M b (s.read k)) ∧
      (∀ l, G.Sees W R (a' j) l → E396Distance W R (z' j) l = E396Distance V M b (r.read l)) := by
  obtain ⟨b,hb⟩ := G.project_exists s.sampled (s.path (a i)) hv
  have hb' := hm.project_iff.mp (hb.congr (hv.bound V M) (hv'.bound V M) he)
  have hc := hs.projects hf hv (p.seq i hi) (p.project i hi) hb
  have hc' := hr.projects hf' hv' (q.seq j hj) (q.project j hj) hb'
  exact ⟨b,hb.unit,hc.1,hc'.1,hc.2.trans hc'.2.symm,
    fun _ hk => hs.project_distance hf hv (p.seq i hi) (p.project i hi) hb hk,
    fun _ hl => hr.project_distance hf' hv' (q.seq j hj) (q.project j hj) hb' hl⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Packets.cross_distance (p : G.Packets d τ U N f A a z)
    (q : G.Packets d τ W R f' B a' z')
    (hf : E396UnitBound f) (hf' : E396UnitBound f')
    (hv : E396UnitBound v) (hv' : E396UnitBound v')
    (hs : s.Structured d f v) (hr : r.Structured d f' v') (he : E396Distance V M v v' = 0)
    {i : J} (hi : i ∈ A) {j : K} (hj : j ∈ B)
    (hm : G.Match G V M (s.path (a i)) (r.path (a' j)))
    {k : α → ℕ → ℝ} {l : γ → ℕ → ℝ} (hk : G.Sees U N (a i) k) (hl : G.Sees W R (a' j) l) :
    E396Distance V M (s.read k) (r.read l) ≤
      2 * (E396Distance U N (z i) k + E396Distance W R (z' j) l) := by
  obtain ⟨b,hb,_,_,_,hc,hc'⟩ := p.common q hf hf' hv hv' hs hr he hi hj hm
  rw [hc _ hk,hc' _ hl,E396Distance.comm V M b (s.read k)]
  exact E396Distance.triangle (s.bound hk.bound) (hb.bound V M) (r.bound hl.bound)
end
end

                 
section
open Filter MeasureTheory Topology

noncomputable section

variable {α : Type*} {n K : ℕ} (G : E396Nil (Fin n)) (H : ℕ → ℕ)
    (g : Fin K → E396Site → E396JetIdx G.w → ℝ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.jetLocal_eventually_iff (U : Ultrafilter α) (M : α → ℕ)
    (x y : α → ℝ → Fin n → ℝ) :
    ∀ᶠ l in atTop, ∀ᶠ X in (U : Filter α),
      G.jetLocal l (M X) (x X) (y X) ↔ G.Match G U M x y := by
  by_cases h : G.Match G U M x y
  · obtain ⟨s,hs⟩ := G.match_iff_jetLocal.mp h
    filter_upwards [eventually_ge_atTop s] with l hl
    exact hs.mono fun _ hx => iff_of_true (G.jetLocal_mono hl hx) h
  exact Eventually.of_forall fun l => (Ultrafilter.eventually_not.mpr
    (fun hx => h (G.match_iff_jetLocal.mpr ⟨l,hx⟩))).mono fun _ hx => iff_of_false hx h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.meshPath (i : Fin K) (x : E396Site) (t : ℝ) :=
  e396_jet_curve G.w (g i x) (((x.start H:ℤ):ℝ)+t)

variable {U : Ultrafilter E396Jump}
    {s : E396Sample (U.map E396Jump.x) (E396Site.len H) U (E396Jump.len H)}
    {r : E396Sample (U.map (E396Jump.y H)) (E396Site.len H) U (E396Jump.len H)}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.meshPath_left
    (hπ : s.π = E396Jump.x) (hp : s.p = E396Jump.p) (hq : s.q = E396Jump.left H) :
    ∀ᶠ e in (U : Filter E396Jump), ∀ i,
      s.path (G.meshPath H g i) e =
        fun t => e396_jet_curve G.w (g i e.x) (e.p*((e.first H:ℝ)+t)) := by
  filter_upwards [s.prime] with e he i
  rw [hp] at he
  funext t
  have ha : (e.p:ℝ) * (e.first H:ℝ) = (e.x.start H:ℝ) + (e.left H:ℝ) := by
    exact_mod_cast e.first_left H he.pos
  simp only [E396Sample.path,meshPath,hπ,hp,hq,Int.cast_natCast]
  rw [Erdos389Aux.rootMulAdd,ha]
  congr 1
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.meshPath_right
    (hπ : r.π = E396Jump.y H) (hp : r.p = E396Jump.q) (hq : r.q = E396Jump.right H) :
    ∀ᶠ e in (U : Filter E396Jump), ∀ i,
      r.path (G.meshPath H g i) e =
        fun t => e396_jet_curve G.w (g i (e.y H)) (e.q*((e.first H:ℝ)+t)) := by
  filter_upwards [r.prime] with e he i
  rw [hp] at he
  funext t
  have ha : (e.q:ℝ) * (e.first H:ℝ) = ((e.y H).start H:ℝ) + (e.right H:ℝ) := by
    exact_mod_cast e.first_right H he.pos
  simp only [E396Sample.path,meshPath,hπ,hp,hq,Int.cast_natCast]
  rw [Erdos389Aux.rootMulAdd,ha]
  congr 1
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.jetEdge_eventually
    (hX : ∀ᶠ e in (U : Filter E396Jump), e.x.i < e.x.width H)
    (hπ : s.π = E396Jump.x) (hp : s.p = E396Jump.p) (hq : s.q = E396Jump.left H)
    (hπ' : r.π = E396Jump.y H) (hp' : r.p = E396Jump.q) (hq' : r.q = E396Jump.right H)
    (i j : Fin K) :
    ∀ᶠ l in atTop, ∀ᶠ e in (U : Filter E396Jump),
      (G.jetEdge l H e (g i e.x) (g j (e.y H)) ↔ G.Match G U (E396Jump.len H)
        (s.path (G.meshPath H g i)) (r.path (G.meshPath H g j))) ∧
      (G.jetEdge l H (e.rev H) (g j (e.y H)) (g i e.x) ↔ G.Match G U (E396Jump.len H)
        (r.path (G.meshPath H g j)) (s.path (G.meshPath H g i))) := by
  let x := s.path (G.meshPath H g i)
  let y := r.path (G.meshPath H g j)
  filter_upwards [G.jetLocal_eventually_iff U (E396Jump.len H) x y,
    G.jetLocal_eventually_iff U (E396Jump.len H) y x] with l hl hr
  filter_upwards [hX,G.meshPath_left H g hπ hp hq,G.meshPath_right H g hπ' hp' hq',hl,hr]
    with e he hx hy hf hb
  unfold x y at hf hb
  rw [hx i,hy j] at hf hb
  unfold jetEdge
  rw [e.len_rev H he,e.first_rev H he]
  exact ⟨hf,hb⟩
end
end

              
section
open Filter Finset Function Topology MeasureTheory
open scoped BigOperators Classical
noncomputable section

variable {w : E396Window} {H R : ℕ → ℕ} {F : w.A} {Q : ℕ → Finset ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.core_density (H : ℕ → ℕ) (X b : ℕ) :
    (𝔼 i ∈ e396_grid_nodes (X*2^b) (H X),
      if ¬ (⟨X,b,i⟩ : E396Site).core H then (1:ℝ) else 0) =
      (((e396_grid_nodes (X*2^b) (H X) \
        e396_grid_core (X*2^b) (H X) ((Nat.log 2 X)^4)).card : ℝ) /
          (e396_grid_nodes (X*2^b) (H X)).card) := by
  have he : {i ∈ e396_grid_nodes (X*2^b) (H X) | ¬ (⟨X,b,i⟩ : E396Site).core H} =
      e396_grid_nodes (X*2^b) (H X) \ e396_grid_core (X*2^b) (H X) ((Nat.log 2 X)^4) := by
    ext i
    rw [mem_filter,Finset.mem_sdiff]
    rfl
  rw [expect_eq_sum_div_card,← sum_filter,he,sum_const,nsmul_eq_mul,mul_one]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.superScale.sites_core_loss (hH : w.superScale H) :
    Tendsto (fun X => hH.sites.avg X (fun x => if ¬ x.core H then 1 else 0)) w.base (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hH.mesh_loss (half_pos hε),
    w.cofinal (e396_tendsto_sqrt_log.eventually_gt_atTop 0)] with X he ht
  simp only [Real.dist_eq,sub_zero,hH.sites_avg,E396Site.core_density]
  rw [abs_of_nonneg (expect_nonneg fun _ _ => by positivity)]
  exact lt_of_le_of_lt (expect_le ⟨0,mem_range.mpr ht⟩
    (fun b _ => (he _ (Nat.le_mul_of_pos_right _ (by positivity : 0 < (2:ℕ)^b))).le))
      (half_lt_self hε)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.superScale.ae_core
    [MeasurableSpace (Ultrafilter E396Site)] [BorelSpace (Ultrafilter E396Site)] (hH : w.superScale H) :
    ∀ᵐ (V : Ultrafilter E396Site) ∂hH.sites.μ, ∀ᶠ x in (V : Filter E396Site), x.core H := by
  filter_upwards [hH.sites.ae_support] with V hV
  exact (hH.sites.support_avoid hV (fun x => ¬ x.core H) hH.sites_core_loss).mono
    fun _ h => not_not.mp h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.card_tendsto (hQ : w.StableBand F H R Q) :
    Tendsto (fun X => ((Q X).card : ℝ)) w.base atTop := by
  apply tendsto_natCast_atTop_atTop.comp
  refine tendsto_atTop_mono' _ ?_ (e396_tendsto_log.mono_left w.cofinal)
  filter_upwards [hQ.grid_many 1] with X h
  simpa only [pow_one] using h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.jumps_x_test (hQ : w.StableBand F H R Q)
    (hH : w.superScale H) :
    ∀ᶠ X in w.base, ∀ f : E396Site → ℝ,
      (hQ.jumps hH).avg X (fun e => f e.x) = hH.sites.avg X f := by
  filter_upwards [hQ.grid_many 0] with X h f
  have hne : (Q X).Nonempty := Finset.card_pos.mp (by simpa using h)
  simp only [hQ.jumps_avg hH,Fintype.expect_const,expect_const hne]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.jumps_core_loss (hQ : w.StableBand F H R Q)
    (hH : w.superScale H) :
    Tendsto (fun X => (hQ.jumps hH).avg X
      (fun e => if ¬ e.x.core H then 1 else 0)) w.base (𝓝 0) := by
  exact hH.sites_core_loss.congr'
    ((hQ.jumps_x_test hH).mono fun _ h => (h _).symm)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.ae_jump_core
    [MeasurableSpace (Ultrafilter E396Jump)] [BorelSpace (Ultrafilter E396Jump)] (hQ : w.StableBand F H R Q)
    (hH : w.superScale H) :
    ∀ᵐ (V : Ultrafilter E396Jump) ∂(hQ.jumps hH).μ,
      ∀ᶠ e in (V : Filter E396Jump), e.x.core H := by
  filter_upwards [(hQ.jumps hH).ae_support] with V hV
  exact ((hQ.jumps hH).support_avoid hV (fun e => ¬ e.x.core H)
    (hQ.jumps_core_loss hH)).mono fun _ h => not_not.mp h
end
end

                 
section
open Finset Filter Function MeasureTheory Topology
open scoped BigOperators Classical
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.avg_mul_add {Ω : Type} (L : E396Law Ω) (X : ℕ) (c : ℝ) (f g : Ω → ℝ) :
    L.avg X (fun x => c * f x + g x) = c * L.avg X f + L.avg X g := by
  simp only [avg,mul_add,sum_add_distrib,mul_sum]
  exact congrArg (· + _) (sum_congr rfl fun x _ => mul_left_comm _ _ _)

variable {w : E396Window} {H R : ℕ → ℕ} {F : w.A} {Q : ℕ → Finset ℕ}
    (hQ : w.StableBand F H R Q) (hH : w.superScale H)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.superScale.sites_grid_local (X : ℕ) (f : ℕ → ℝ) :
    hH.sites.avg X (fun x => e396_grid_local x.A (H X) x.i f) =
      e396_grid_mesh_avg X (H X) f := by
  rw [hH.sites_avg]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.jump_avg_bound
    (g : ℕ → ℕ → ℕ → ℤ → ℝ) (hg : ∀ X p q a, 0 ≤ g X p q a ∧ g X p q a ≤ 1) (B : ℝ)
    (hu : ∀ δ : ℝ, 0 < δ → ∀ᶠ X in w.base, ∀ p ∈ Q X, ∀ q ∈ Q X,
      e396_grid_mesh_avg X (H X) (e396_grid_on_p p (g X p q)) ≤ B + δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X in w.base, (hQ.jumps hH).avg X (E396Jump.test H g) ≤ 12 * B + ε := by
  have he : 0 < ε/16 := by positivity
  filter_upwards [hH.tendsto.eventually_ge_atTop 64,hH.2,hQ.grid_many 0,hQ.grid_bounds 1 he,
    hQ.jump_bounds hH,hH.sites_core_loss.eventually (gt_mem_nhds he),hu _ he]
    with X hH' hs hne hq hb hl h
  have hx := (Nat.pow_le_pow_right (by omega : 0 < H X) (by decide : 2 ≤ 4)).trans hs
  have hQ' : (Q X).Nonempty := Finset.card_pos.mp (by simpa using hne)
  rw [hQ.jumps_first]
  apply expect_le hQ'
  intro p hp
  apply expect_le hQ'
  intro q hq'
  apply expect_le univ_nonempty
  intro u _
  let f := fun x : E396Site =>
    e396_grid_local x.A (H X) x.i (e396_grid_on_p p (g X p q))
  let r := fun x : E396Site => if ¬ x.core H then (1:ℝ) else 0
  refine le_trans (hH.sites.avg_mono X (g:=fun x => 12 * f x + r x) ?_) ?_
  · intro x hm
    have hX := ((E396Site.mem_box H X x).mp hm).1
    have ha := hx.trans (hX ▸ x.X_le_A : X ≤ x.A)
    have h' := (E396Jump.mk x p q u).test_le H g hg (by simpa only [hX] using hH')
      (by simpa only [hX] using ha) (hq _ hp).1.pos
        (hb _ ((E396Jump.mem_box H Q X _).mpr ⟨hm,hp,hq'⟩))
    dsimp only at h'
    rw [hX] at h'
    exact h'
  · rw [hH.sites.avg_mul_add]
    change 12 * hH.sites.avg X (fun x => e396_grid_local x.A (H X) x.i
      (e396_grid_on_p p (g X p q))) + _ ≤ _
    rw [hH.sites_grid_local]
    change hH.sites.avg X r < ε/16 at hl
    linarith only [h p hp q hq',hl,hε]
end
end

                  
section
open Finset Filter Function MeasureTheory Topology
open scoped BigOperators Classical
noncomputable section

variable {w : E396Window} {H R : ℕ → ℕ} {F K : w.A} {Q : ℕ → Finset ℕ}
    {d u : ℕ} {G : ℕ → w.A}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Window.jump_cost (F K : w.A) (X p _q : ℕ) (n : ℤ) : ℝ :=
  (F.val X (p*n)-K.val X (p*n))^2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.jump_unit_diff (hf : 0 ≤ F ∧ F ≤ 1) (hk : 0 ≤ K ∧ K ≤ 1)
    (X : ℕ) (m n : ℤ) :
    |F.val X m - K.val X n| ≤ 1 := by
  have ha : 0 ≤ F.val X m := hf.1 X m
  have hb : F.val X m ≤ 1 := hf.2 X m
  have hc : 0 ≤ K.val X n := hk.1 X n
  have hd : K.val X n ≤ 1 := hk.2 X n
  exact abs_le.mpr ⟨by linarith only [ha,hd],by linarith only [hb,hc]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.jump_cost_unit (hf : 0 ≤ F ∧ F ≤ 1) (hk : 0 ≤ K ∧ K ≤ 1)
    (X p q : ℕ) (n : ℤ) :
    0 ≤ E396Window.jump_cost F K X p q n ∧ E396Window.jump_cost F K X p q n ≤ 1 := by
  refine ⟨Erdos389Aux.rootSqNonnegative _,?_⟩
  simpa only [jump_cost,sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _)
    (E396Window.jump_unit_diff hf hk X (↑p*n) (↑p*n)) 2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.SuperProjection.grid_mesh_jump
    (hf : w.SuperProjection d u H F) (hw : w.harmonic e396_B)
    (hN : w.NilStable d F H R Q G) (i : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X in w.base, ∀ p ∈ Q X, ∀ q ∈ Q X,
      e396_grid_mesh_avg X (H X) (e396_grid_on_p p
        (E396Window.jump_cost F (G i) X p q)) ≤ 320/(2:ℝ)^i + ε := by
  have he : 0 < ε/200 := by positivity
  filter_upwards [hw,hN.band.grid_bounds 1 he,(hf.slow.grid_loss 2).eventually (gt_mem_nhds he),
    w.cofinal (e396_tendsto_sqrt_log.eventually_gt_atTop 0),
    hf.scale.tendsto.eventually_ge_atTop 8,hf.scale.2,hN.sampled i]
    with X hwX hp hl ht hH hx hi p h q _
  have hu := hp p h
  have hs := (Nat.pow_le_pow_right (by omega : 0 < H X) (by decide : 2 ≤ 4)).trans hx
  refine le_trans (e396_grid_mesh_sample ht hH hs hu.1.pos hu.2.2.1 _
    (E396Window.jump_cost_unit hf.unit (hN.unit i) X p q)) ?_
  rw [← hwX (E396Window.jump_cost F (G i) X p q)]
  change 20 * (w.grid_sample_cost F (G i) X p + _) ≤ _
  rw [show (320:ℝ) / 2^i = 20 * (16 / 2^i) by ring]
  linarith only [hi _ h,hl,hε]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.SuperProjection.jump_avg_cost
    (hf : w.SuperProjection d u H F) (hw : w.harmonic e396_B)
    (hN : w.NilStable d F H R Q G) (i : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X in w.base, (hN.band.jumps hf.scale).avg X
      (E396Jump.test H (E396Window.jump_cost F (G i))) ≤ 3840/(2:ℝ)^i + ε := by
  rw [show (3840:ℝ) / 2^i = 12 * (320 / 2^i) by ring]
  exact hN.band.jump_avg_bound hf.scale _
    (E396Window.jump_cost_unit hf.unit (hN.unit i)) _ (fun _ => hf.grid_mesh_jump hw hN i) hε

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.SuperProjection.jump_avg_pair
    (hf : w.SuperProjection d u H F) (hw : w.harmonic e396_B)
    (hQ : w.StableBand F H R Q) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X in w.base, (hQ.jumps hf.scale).avg X
      (E396Jump.test H (fun X p q => e396_grid_pair p q (F.val X))) ≤ ε := by
  have h := hQ.jump_avg_bound hf.scale _ (E396Window.grid_pair_unit hf.unit) 0
    (fun δ hδ => by
      filter_upwards [hf.grid_mesh_pair hw hQ hδ] with X hu p hp q hq
      rw [zero_add]
      exact (hu p hp q hq).le) hε
  simpa only [mul_zero,zero_add] using h
end
end

                 
section
open Finset Filter Function MeasureTheory Topology
open scoped BigOperators Classical
noncomputable section

variable {w : E396Window} {H R : ℕ → ℕ} {F K : w.A} {Q : ℕ → Finset ℕ}
    {d u : ℕ} {G : ℕ → w.A}

variable [MeasurableSpace (Ultrafilter E396Jump)] [BorelSpace (Ultrafilter E396Jump)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.SuperProjection.ae_jump_pair
    (hf : w.SuperProjection d u H F) (hw : w.harmonic e396_B)
    (hQ : w.StableBand F H R Q) (c : ℝ) :
    ∀ᵐ V ∂(hQ.jumps hf.scale).μ,
      E396Distance V (E396Jump.len H) (E396Jump.word H F c) (E396Jump.word' H F c) = 0 := by
  have hh : ∀ i : ℕ, ∀ e n, |E396Jump.word H F c e n - E396Jump.word' H F c e n| ≤ 1 := by
    intro i e n
    rw [E396Jump.word,E396Jump.word',sub_sub_sub_cancel_right]
    exact E396Window.jump_unit_diff hf.unit hf.unit _ _ _
  have hu := (hQ.jumps hf.scale).ae_distance (E396Jump.len H) (E396Jump.word H F c)
    (fun _ => E396Jump.word' H F c) hh 0 le_rfl
  suffices ht : ∀ᵐ V ∂(hQ.jumps hf.scale).μ,
      Tendsto (fun _ : ℕ => E396Distance V (E396Jump.len H)
        (E396Jump.word H F c) (E396Jump.word' H F c)) atTop (𝓝 0) from
    ht.mono fun _ h => tendsto_nhds_unique tendsto_const_nhds h
  apply hu
  intro i ε hε
  simp only [zero_div,zero_add,E396Jump.word,E396Jump.word',sub_sub_sub_cancel_right]
  exact hf.jump_avg_pair hw hQ hε

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.SuperProjection.ae_jump_cost
    (hf : w.SuperProjection d u H F) (hw : w.harmonic e396_B)
    (hN : w.NilStable d F H R Q G) (c : ℝ) :
    ∀ᵐ V ∂(hN.band.jumps hf.scale).μ,
      Tendsto (fun i => E396Distance V (E396Jump.len H)
        (E396Jump.word H F c) (E396Jump.word H (G i) c)) atTop (𝓝 0) := by
  apply (hN.band.jumps hf.scale).ae_distance (E396Jump.len H) (E396Jump.word H F c)
    (fun i => E396Jump.word H (G i) c) _ 3840 (by norm_num)
  · intro i ε hε
    simp only [E396Jump.word,sub_sub_sub_cancel_right]
    exact hf.jump_avg_cost hw hN i hε
  · intro i e n
    rw [E396Jump.word,E396Jump.word,sub_sub_sub_cancel_right]
    exact E396Window.jump_unit_diff hf.unit (hN.unit i) _ _ _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.SuperProjection.ae_jump_cost_right
    (hf : w.SuperProjection d u H F) (hw : w.harmonic e396_B)
    (hN : w.NilStable d F H R Q G) (c : ℝ) :
    ∀ᵐ V ∂(hN.band.jumps hf.scale).μ,
      Tendsto (fun i => E396Distance V (E396Jump.len H)
        (E396Jump.word' H F c) (E396Jump.word' H (G i) c)) atTop (𝓝 0) := by
  apply (hN.band.jumps hf.scale).ae_distance (E396Jump.len H) (E396Jump.word' H F c)
    (fun i => E396Jump.word' H (G i) c) _ 3840 (by norm_num)
  · intro i ε hε
    filter_upwards [hf.jump_avg_cost hw hN i hε] with X hu
    rw [← hN.band.jumps_avg_rev] at hu
    refine le_trans ((hN.band.jumps hf.scale).avg_mono X ?_) hu
    intro e he
    have hi := ((E396Site.mem_box H X e.x).mp ((E396Jump.mem_box H Q X e).mp he).1).2.2
    rw [comp_apply,E396Jump.test,e.len_rev H hi,e.first_rev H hi]
    simp only [E396Jump.word',sub_sub_sub_cancel_right]
    exact le_rfl
  · intro i e n
    rw [E396Jump.word',E396Jump.word',sub_sub_sub_cancel_right]
    exact E396Window.jump_unit_diff hf.unit (hN.unit i) _ _ _
end
end

                   
section
open Finset Filter Function Topology
open scoped BigOperators Classical
noncomputable section

variable {A H n i : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_left_fubini (hH : 64 ≤ H) (hA : H^2 ≤ A) (f : ℕ → ℝ)
    (hf : ∀ n, 0 ≤ f n) :
    (∑ n ∈ Ico A (A*2), ((e396_left_cover A H n).card:ℝ) * f n) ≤
      ((A/H:ℕ):ℝ) * (H:ℝ)^2 * e396_left_avg A H f := by
  have hp : 0 < H := by omega
  have ha := (Nat.le_self_pow (by decide : 2 ≠ 0) H).trans hA
  have hm := (e396_grid_num hp ha).1
  have he : (∑ n ∈ Ico A (A*2), ((e396_left_cover A H n).card:ℝ) * f n) =
      ∑ i ∈ e396_grid_nodes A H, ∑ n ∈ (Ico A (A*2)).filter (· ∈ e396_left_span A H i), f n := by
    simp only [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro n _
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    rfl
  rw [he,e396_left_avg,expect_eq_sum_div_card,e396_grid_nodes,card_range,
    mul_comm _ ((H:ℝ)^2),mul_assoc,mul_div_cancel₀ _ (by exact_mod_cast hm.ne'),mul_sum]
  apply sum_le_sum
  intro i hi
  rw [e396_left_mean_eq hH hA hi f]
  have hl := e396_left_len_bounds hH hA hi
  have hl' : 0 < (e396_left_len A H i:ℝ) := lt_of_lt_of_le (by positivity) hl.1
  have hu : (e396_left_len A H i:ℝ) ≤ (H:ℝ)^2 := by exact_mod_cast hl.2.1.le
  refine (sum_le_sum_of_subset_of_nonneg (fun _ hx => (mem_filter.mp hx).2)
    (fun j _ _ => hf j)).trans ?_
  rw [← mul_div_assoc,le_div_iff₀ hl',mul_comm]
  exact mul_le_mul_of_nonneg_right hu (sum_nonneg fun j _ => hf j)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_left_tail (hH : 64 ≤ H) (hA : H^2 ≤ A) (f : ℕ → ℝ)
    (hf : ∀ n, 0 ≤ f n ∧ f n ≤ 1) :
    (∑ n ∈ Ico A (A*2), ((e396_grid_cover A H n).card:ℝ) * f n) ≤
      160*(∑ n ∈ Ico A (A*2), ((e396_left_cover A H n).card:ℝ) * f n) +
        5 * H * (H:ℝ)^2 := by
  have hp : 0 < H := by omega
  have ha := (Nat.le_self_pow (by decide : 2 ≠ 0) H).trans hA
  let T := (Ico A (A*2)).filter (fun n => A*2 < n+H^2)
  have ht : T ⊆ Ico (A*2-H^2) (A*2) := by
    intro n hn
    obtain ⟨hl,hu⟩ := mem_filter.mp hn
    exact mem_Ico.mpr ⟨Nat.sub_le_iff_le_add.mpr hu.le,(mem_Ico.mp hl).2⟩
  have hs : T.card ≤ H^2 := (card_le_card ht).trans (by rw [Nat.card_Ico]; omega)
  have hx : (∑ n ∈ T, (5:ℝ)*H) ≤ 5 * H * (H:ℝ)^2 := by
    rw [sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hs) (by positivity)
  refine le_trans ?_ (add_le_add le_rfl hx)
  unfold T
  rw [sum_filter,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro n hn
  have hu : ((e396_grid_cover A H n).card:ℝ) ≤ 5*H := by
    exact_mod_cast e396_grid_cover_upper hp ha n
  split
  · have hh : 0 ≤ 160 * (((e396_left_cover A H n).card:ℝ) * f n) :=
      mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (hf n).1)
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (hf n).2).trans (hu.trans (le_add_of_nonneg_left hh))
  next h =>
    have hl : (H:ℝ) ≤ 32*(e396_left_cover A H n).card := by
      exact_mod_cast e396_left_cover_lower hH hA hn (le_of_not_gt h)
    rw [add_zero,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [hu,hl]) (hf n).1



set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_left_avg_lower (hH : 64 ≤ H) (hA : H^3 ≤ A)
    (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n ∧ f n ≤ 1) :
    e396_grid_node_avg A H f ≤ 160 * e396_left_avg A H f + 5/(H:ℝ) := by
  have hp : 0 < H := by omega
  have ha := (Nat.pow_le_pow_right hp (by decide : 2 ≤ 3)).trans hA
  have hn : H^2 ≤ A/H := (Nat.le_div_iff_mul_le hp).mpr (by rwa [← pow_succ])
  have hn' : 0 < A/H := (pow_pos hp _).trans_le hn
  have h : (H:ℝ)^2 ≤ ((A/H:ℕ):ℝ) := by exact_mod_cast hn
  have he : 5 * H * (H:ℝ)^2 ≤ 5/(H:ℝ) * (((A/H:ℕ):ℝ) * (H:ℝ)^2) := by
    field_simp
    linarith only [h]
  rw [e396_grid_node_avg_eq]
  simp only [div_mul_eq_mul_div,← sum_div]
  rw [div_le_iff₀ (by positivity),add_mul]
  refine (e396_left_tail hH ha f hf).trans (add_le_add ?_ he)
  rw [mul_assoc,mul_comm (e396_left_avg A H f)]
  exact mul_le_mul_of_nonneg_left (e396_left_fubini hH ha f (fun n => (hf n).1)) (by norm_num)
end
end

                 
section
open Finset Filter Function Topology MeasureTheory
open scoped BigOperators Classical
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_left_mesh (X H : ℕ) (f : ℕ → ℝ) :=
  𝔼 b ∈ range (Nat.sqrt (Nat.log 2 X)), e396_left_avg (X*2^b) H f

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_left_mesh_compare {X H : ℕ} (ht : 0 < Nat.sqrt (Nat.log 2 X))
    (hH : 64 ≤ H) (hX : H^3 ≤ X) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n ∧ f n ≤ 1) :
    e396_grid_mesh_avg X H f ≤ 160 * e396_left_mesh X H f + 5/(H:ℝ) ∧
    e396_left_mesh X H f ≤ 4 * e396_grid_mesh_avg X H f + 14/(H:ℝ) := by
  have hn : (range (Nat.sqrt (Nat.log 2 X))).Nonempty := ⟨0,mem_range.mpr ht⟩
  have ha (b : ℕ) := hX.trans (Nat.le_mul_of_pos_right X (by positivity : 0 < (2:ℕ)^b))
  unfold e396_left_mesh e396_grid_mesh_avg
  constructor
  · rw [← expect_const hn (5/(H:ℝ)),mul_expect,← expect_add_distrib]
    exact expect_le_expect fun b _ => e396_left_avg_lower hH (ha b) f hf
  rw [← expect_const hn (14/(H:ℝ)),mul_expect,← expect_add_distrib]
  exact expect_le_expect fun b _ => e396_left_avg_upper hH (ha b) f hf

variable {w : E396Window} {H : ℕ → ℕ} {d u : ℕ} {F : w.A}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.superScale.sites_mesh (hH : w.superScale H) (X : ℕ) (f : ℕ → ℕ → ℝ) :
    hH.sites.avg X (fun x => 𝔼 n ∈ range (x.len H), f x.X (x.start H+n)) =
      e396_left_mesh X (H X) (f X) := by
  rw [hH.sites_avg]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.superScale.sites_energy (hH : w.superScale H) (X : ℕ)
    (F : w.A) (c : ℝ) :
    hH.sites.avg X (fun x => 𝔼 n ∈ range (x.len H), (E396Site.word H F c x n)^2) =
      e396_left_mesh X (H X) (fun n => (F.val X n-c)^2) := by
  simpa only [E396Site.word,Nat.cast_add] using hH.sites_mesh X (fun x n => (F.val x n-c)^2)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.superScale.sites_error (hH : w.superScale H) (X : ℕ)
    (F G : w.A) (c : ℝ) :
    hH.sites.avg X (fun x => 𝔼 n ∈ range (x.len H),
      (E396Site.word H F c x n - E396Site.word H G c x n)^2) =
      e396_left_mesh X (H X) (fun n => (F.val X n-G.val X n)^2) := by
  simpa only [E396Site.word,Nat.cast_add,sub_sub_sub_cancel_right] using
    hH.sites_mesh X (fun x n => (F.val x n-G.val x n)^2)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.mesh_abs_unit {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) :
    |a-b| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.mesh_sq_unit {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) :
    0 ≤ (a-b)^2 ∧ (a-b)^2 ≤ 1 := by
  refine ⟨Erdos389Aux.rootSqNonnegative _,?_⟩
  simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (mesh_abs_unit ha hb) 2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.mesh_mean_unit (w : E396Window) (u : ℕ) :
    0 ≤ w.E (w.Y u) ∧ w.E (w.Y u) ≤ 1 :=
  ⟨(map_zero w.E).symm.trans_le (w.E_mono (w.Y_unit u).1),
    (w.E_mono (w.Y_unit u).2).trans_eq w.E_one⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.mesh_val_unit (hF : 0 ≤ F ∧ F ≤ 1) (X : ℕ) (n : ℤ) :
    0 ≤ F.val X n ∧ F.val X n ≤ 1 := ⟨hF.1 X n,hF.2 X n⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.SuperProjection.word_unit (hF : w.SuperProjection d u H F) :
    E396UnitBound (E396Site.word H F (w.E (w.Y u))) :=
  fun x n => mesh_abs_unit (mesh_val_unit hF.unit _ _) (w.mesh_mean_unit u)
end
end

               
section
open Finset Filter Function Topology MeasureTheory
open scoped BigOperators Classical
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Site.synth (H : ℕ → ℕ) (z : E396Site → ℕ → ℝ) (X n : ℕ) : ℝ :=
  ∑ x ∈ E396Site.box H X, if n ∈ Ico (x.start H) (x.stop H) then
    x.pitch H / x.T H * z x (n-x.start H) else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_synth_clip (t : ℝ) : |max (-10) (min 10 t)| ≤ 10 :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Window.synthesize (w : E396Window) (H : ℕ → ℕ) (z : E396Site → ℕ → ℝ) : w.A :=
  ⟨fun X n => max (-10) (min 10 (E396Site.synth H z X n.toNat)),
    w.bdd (f:=fun X n => max (-10) (min 10 (E396Site.synth H z X n.toNat)))
      10 (fun _ _ => e396_synth_clip _)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.synthesize_bound (w : E396Window) (H : ℕ → ℕ) (z : E396Site → ℕ → ℝ)
    (X : ℕ) (n : ℤ) : |(w.synthesize H z).val X n| ≤ 10 :=
  e396_synth_clip (E396Site.synth H z X n.toNat)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.coeff_nonneg (x : E396Site) (H : ℕ → ℕ) : 0 ≤ x.pitch H / x.T H := by
  unfold pitch T e396_grid_pitch
  exact div_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) (by positivity)) (by positivity)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_left_pitch_bound {A H : ℕ} (hH : 64 ≤ H) (hA : H^3 ≤ A) :
    e396_grid_pitch A H / ((H:ℝ)^2 / (2 * A)) ≤ 2/(H:ℝ) := by
  have hp : 0 < H := by omega
  have ha := (Nat.le_self_pow (by decide : 3 ≠ 0) H).trans hA
  have hm := (e396_grid_num hp ha).1
  have hn : H^2 ≤ A/H := (Nat.le_div_iff_mul_le hp).mpr (by rwa [← pow_succ])
  have ht := Nat.lt_mul_div_succ A hp
  have hx : (A:ℝ) ≤ H * (((A/H:ℕ):ℝ)+1) := by exact_mod_cast ht.le
  have hy : (3:ℝ) ≤ ((A/H:ℕ):ℝ) := by
    exact_mod_cast (show 3 ≤ A/H by
      have := (Nat.le_self_pow (by decide : 2 ≠ 0) H).trans hn
      omega)
  have hlo : Real.log 2 ≤ 3/4 := by linarith [Real.log_two_lt_d9]
  have hb : (A:ℝ)*Real.log 2 ≤ ((A/H:ℕ):ℝ)*H := by
    apply (mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α:=ℝ) A)).trans
    linarith only [hx,mul_le_mul_of_nonneg_right hy (Nat.cast_nonneg (α:=ℝ) H)]
  unfold e396_grid_pitch
  have hA' := hp.trans_le ha
  field_simp
  linarith only [hb]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.coeff_bounds (x : E396Site) {H : ℕ → ℕ}
    (hH : 64 ≤ H x.X) (hA : (H x.X)^3 ≤ x.A) :
    0 ≤ x.pitch H / x.T H ∧ x.pitch H / x.T H ≤ 2/(H x.X:ℝ) :=
  ⟨x.coeff_nonneg H,e396_left_pitch_bound hH hA⟩
end
end

                 
section
open Filter Finset Topology
open scoped BigOperators
noncomputable section

variable {α : Type*} {U : Ultrafilter α} {D N : α → ℕ}
    {F H J K : α → ℕ → C(E396Unit,ℝ)}

                                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396MixedClose (U : Ultrafilter α) (F H : α → ℕ → C(E396Unit,ℝ)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X in (U : Filter α), ∀ i t, |F X i t - H X i t| ≤ ε

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396MixedClose.refl : E396MixedClose U F F :=
  fun _ h => Eventually.of_forall fun _ _ _ => by simpa using h.le

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396MixedClose.symm (h : E396MixedClose U F H) : E396MixedClose U H F :=
  fun ε hε => (h ε hε).mono fun _ he i t => by rw [abs_sub_comm]; exact he i t

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396MixedClose.trans (h : E396MixedClose U F H) (h' : E396MixedClose U H J) :
    E396MixedClose U F J := by
  intro ε hε
  filter_upwards [h _ (half_pos hε),h' _ (half_pos hε)] with X he he' i t
  exact (abs_sub_le _ (H X i t) _).trans ((add_le_add (he i t) (he' i t)).trans_eq (add_halves ε))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396MixedClose.sub (h : E396MixedClose U F H) (h' : E396MixedClose U J K) :
    E396MixedClose U (F-J) (H-K) := by
  intro ε hε
  filter_upwards [h _ (half_pos hε),h' _ (half_pos hε)] with X he he' i t
  simp only [Pi.sub_apply,ContinuousMap.sub_apply,sub_sub_sub_comm (F X i t) (J X i t)]
  exact (abs_sub _ _).trans ((add_le_add (he i t) (he' i t)).trans_eq (add_halves ε))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396MixedRead (N : α → ℕ) (F : α → ℕ → C(E396Unit,ℝ)) (X : α) (i : ℕ) :=
  F X i (e396_unitPoint i (N X))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396MixedClose.read (h : E396MixedClose U F H) (N : α → ℕ) :
    E396Close U N (e396MixedRead N F) (e396MixedRead N H) :=
  fun ε hε => (h ε hε).mono fun _ he i _ => he i _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396MixedClose.sq (h : E396MixedClose U F H)
    {B : ℝ} (hb : 0 ≤ B) (hH : ∀ X i t, |H X i t| ≤ B) :
    E396MixedClose U (F*F) (H*H) := by
  intro ε hε
  have hp : 0 < 1+2*B := by positivity
  have hd : 0 < ε/(1+2*B) := div_pos hε hp
  filter_upwards [h _ hd,h 1 zero_lt_one] with X he he' i t
  change |F X i t * F X i t - H X i t * H X i t| ≤ _
  rw [← pow_two,← pow_two,sq_sub_sq,abs_mul]
  have hu : |F X i t + H X i t| ≤ 1+2*B := by
    have hh := (abs_sub_le (F X i t) (H X i t) 0)
    simp only [sub_zero] at hh
    exact (abs_add_le _ _).trans (by linarith only [hh,he' i t,hH X i t])
  calc
    _ ≤ (1+2*B) * (ε/(1+2*B)) := mul_le_mul hu (he i t) (abs_nonneg _) hp.le
    _ = ε := mul_div_cancel₀ _ hp.ne'

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396MixedClose.limit (h : E396MixedClose U F H)
    (hD : ∀ᶠ X in (U : Filter α), 0 < D X) {a : ℝ}
    (ht : Tendsto (fun X => 𝔼 i ∈ range (D X), e396_unitAvg (H X i)) (U : Filter α) (𝓝 a)) :
    Tendsto (fun X => 𝔼 i ∈ range (D X), e396_unitAvg (F X i)) (U : Filter α) (𝓝 a) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hD,h _ (half_pos hε),Metric.tendsto_nhds.mp ht _ (half_pos hε)] with X hd he ha
  refine (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt ?_ ha).trans_eq (add_halves ε))
  rw [Real.dist_eq,← expect_sub_distrib]
  apply (abs_expect_le _ _).trans
  apply expect_le (nonempty_range_iff.mpr hd.ne')
  intro i _
  rw [← map_sub]
  exact e396_unitAvg_bound _ (he i)
end
end
