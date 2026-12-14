import Mathlib.Analysis.CStarAlgebra.Matrix
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle008
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle018
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle019

section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset SmoothPred.D5
open scoped BigOperators Classical
noncomputable section
variable {K J n W P : ℕ}

theorem fibre_product {α β : Type*} (S : Finset α) (key : α → β) (w v : α → ℝ)
    {A B : ℝ} (hB : 0 ≤ B) (hw : ∀ x ∈ S, 0 ≤ w x) (hv : ∀ x ∈ S, 0 ≤ v x)
    (hrow : ∀ T ⊆ S, Set.InjOn key ↑T → ∑ x ∈ T, w x ≤ A)
    (hrest : ∀ T ⊆ S, (∀ x ∈ T, ∀ y ∈ T, key x = key y) → ∑ x ∈ T, v x ≤ B) :
    ∑ x ∈ S, w x * v x ≤ A*B := by
  by_cases he : S.Nonempty
  · obtain ⟨x₀,h₀⟩ := he
    let F := fun i => S.filter (fun x => key x = i)
    have hex : ∀ i, ∃ x, i ∈ S.image key → x ∈ F i ∧ ∀ y ∈ F i, w y ≤ w x := by
      intro i
      by_cases hi : i ∈ S.image key
      · obtain ⟨x,hx,hxi⟩ := mem_image.mp hi
        obtain ⟨y,hy,hm⟩ := exists_max_image (F i) w ⟨x,mem_filter.mpr ⟨hx,hxi⟩⟩
        exact ⟨y,fun _ => ⟨hy,hm⟩⟩
      · exact ⟨x₀,fun h => (hi h).elim⟩
    choose r hr using hex
    have hr' (i) (hi : i ∈ S.image key) := mem_filter.mp (hr i hi).1
    have hin : Set.InjOn r ↑(S.image key) := by
      intro i hi j hj hij
      exact (hr' i hi).2.symm.trans ((congrArg key hij).trans (hr' j hj).2)
    have hm : ∑ i ∈ S.image key, w (r i) ≤ A := by
      rw [← sum_image hin]
      apply hrow
      · intro x hx
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
        exact (hr' i hi).1
      · intro x hx y hy hxy
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
        exact congrArg r ((hr' i hi).2.symm.trans (hxy.trans (hr' j hj).2))
    have hmap : ∀ x ∈ S, key x ∈ S.image key := fun x hx => mem_image_of_mem _ hx
    rw [← sum_fiberwise_of_maps_to hmap]
    apply le_trans _ (mul_le_mul_of_nonneg_right hm hB)
    rw [sum_mul]
    apply sum_le_sum
    intro i hi
    have ht := hrest (F i) (filter_subset _ _) fun x hx y hy =>
      (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    apply le_trans _ (mul_le_mul_of_nonneg_left ht (hw _ (hr' i hi).1))
    rw [mul_sum]
    exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_right ((hr i hi).2 x hx)
      (hv _ (mem_filter.mp hx).1)
  · rw [not_nonempty_iff_eq_empty.mp he,sum_empty]
    exact mul_nonneg (by simpa using hrow ∅ (empty_subset _) (by simp)) hB

def letter (c : Code n W K (J+1) P) (j : ℕ) :=
  if h : j < n then some (c.1 ⟨j,h⟩,c.2.2 ⟨j,h⟩) else none

def samePast (j : ℕ) (c c' : Code n W K (J+1) P) :=
  c.2.1 = c'.2.1 ∧ ∀ k < j, letter c k = letter c' k

theorem samePast.end_eq {c c' : Code n W K (J+1) P} (h : samePast n c c') : c = c' := by
  have he (j : Fin n) : c.1 j = c'.1 j ∧ c.2.2 j = c'.2.2 j := by
    simpa [letter,j.isLt] using h.2 j j.isLt
  exact Prod.ext (funext fun j => (he j).1) (Prod.ext h.1 (funext fun j => (he j).2))

def treeRow (S : Finset (Code n W K (J+1) P)) (w : ℕ → Code n W K (J+1) P → ℝ) (A : ℝ) : Prop :=
  ∀ j < n, ∀ T ⊆ S, (∀ x ∈ T, ∀ y ∈ T, samePast j x y) →
    Set.InjOn (fun c : Code n W K (J+1) P => letter c j) ↑T → ∑ x ∈ T, w j x ≤ A

theorem tree_mass {S : Finset (Code n W K (J+1) P)} {w : ℕ → Code n W K (J+1) P → ℝ}
    {A : ℝ} (ha : 0 ≤ A) (hw : ∀ j, ∀ c ∈ S, 0 ≤ w j c) (hr : treeRow S w A)
    (j : ℕ) (hj : j ≤ n) (T : Finset (Code n W K (J+1) P)) (ht : T ⊆ S)
    (hp : ∀ x ∈ T, ∀ y ∈ T, samePast j x y) :
    ∑ c ∈ T, ∏ k ∈ Ico j n, w k c ≤ A^(n-j) := by
  induction hj using Nat.decreasingInduction generalizing T with
  | self =>
    have hc : T.card ≤ 1 := card_le_one.mpr fun x hx y hy => (hp x hx y hy).end_eq
    simpa using (Nat.cast_le.mpr hc : (T.card:ℝ) ≤ (1:ℕ))
  | of_succ j hj ih =>
    have he (c) : ∏ k ∈ Ico j n, w k c = w j c * ∏ k ∈ Ico (j+1) n, w k c := by
      rw [← insert_Ico_add_one_left_eq_Ico hj,prod_insert (by simp)]
    simp only [he]
    rw [show n-j = n-(j+1)+1 by omega,pow_succ']
    apply fibre_product T (fun c : Code n W K (J+1) P => letter c j) (w j) _ (by positivity)
      (fun c hc => hw _ _ (ht hc)) (fun c hc => prod_nonneg fun k _ => hw k _ (ht hc))
    · intro R hs hin
      exact hr j hj R (hs.trans ht) (fun x hx y hy => hp x (hs hx) y (hs hy)) hin
    · intro R hs hkey
      apply ih R (hs.trans ht)
      intro x hx y hy
      have hh := hp x (hs hx) y (hs hy)
      refine ⟨hh.1,fun k hk => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h | rfl
      · exact hh.2 _ h
      · exact hkey x hx y hy

end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset SmoothPred.D2 SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical
noncomputable section
variable {K J n W P d : ℕ} {m : MarkBox K} {c : Code n W K (J+1) P} {a b : Point}

def pastTags (c : Code n W K (J+1) P) (j : ℕ) := D6.seen (active c) j
def newTags (c : Code n W K (J+1) P) (j : ℕ) := active c (j+1) \ pastTags c j

def draw (V : Fin K → ℝ) (j : ℕ) (c : Code n W K (J+1) P) :=
  (((J+1:ℕ):ℝ)^K)⁻¹ * (∏ i, (V i)⁻¹) / labelProd (newTags c j)

theorem pastTags_succ (c : Code n W K (J+1) P) (j : ℕ) :
    pastTags c (j+1) = pastTags c j ∪ newTags c j := by
  unfold newTags pastTags D6.seen
  rw [range_add_one,biUnion_insert]
  ext p
  simp only [mem_union,mem_sdiff]
  tauto

theorem pastTags_prod (c : Code n W K (J+1) P) (j : ℕ) :
    labelProd (pastTags c j) = G c 0 * ∏ k ∈ range j, labelProd (newTags c k) := by
  induction j with
  | zero => simp [pastTags,D6.seen,G]
  | succ j ih =>
    rw [pastTags_succ,labelProd,prod_union (by exact disjoint_sdiff_self_right),
      ← show labelProd (pastTags c j) = ∏ p ∈ pastTags c j, p from rfl,ih,
      prod_range_succ,mul_assoc]
    rfl

theorem Realized.initial (h : Realized m d c a b) (hd : m.disjoint) (hn : 0 < n)
    (μ : Fin K → ℕ → ℝ) (V : Fin K → ℝ)
    (hc : ∀ i p, p ∈ m.s i → (p:ℝ) * μ i p = (V i)⁻¹) :
    padW μ (listAt c 0) = (∏ i, (V i)⁻¹)^(J+1)/(G c 0:ℝ) := by
  have hm : listAt c 0 ∈ allPads m.s (J+1) := Fintype.mem_piFinset.mpr fun i =>
    Fintype.mem_piFinset.mpr fun j => h.label 0 (Nat.zero_le _) i j
  have hp := pad_pos (fun i p he => (m.hp i p he).pos) hm
  have hg : G c 0 = padD (listAt c 0) := by
    let k : Fin n := ⟨0,hn⟩
    have hh := (codeOp_denoms c k (B := m.bands) hd (h.ops k).1).1
    rw [SlotOp.srcProd,codeOp_src] at hh
    exact hh
  rw [hg,eq_div_iff (by positivity),mul_comm,pad_density m.s μ V hc hm,prod_pow]

theorem Realized.factor (h : Realized m d c a b) (hd : m.disjoint) (hn : 0 < n)
    (μ : Fin K → ℕ → ℝ) (V : Fin K → ℝ)
    (hc : ∀ i p, p ∈ m.s i → (p:ℝ) * μ i p = (V i)⁻¹) :
    codeMass c V = padW μ (listAt c 0) * ∏ j ∈ range n, draw V j c := by
  rw [h.initial hd hn μ V hc]
  unfold draw codeMass
  rw [prod_div_distrib,prod_const,card_range,div_mul_div_comm]
  have hh : labelProd (tags c) = _ := pastTags_prod c n
  rw [hh,Nat.cast_mul,Nat.cast_prod]

theorem start_mass (S : Finset (Code n W K (J+1) P))
    (s : Fin K → Finset ℕ) (μ : Fin K → ℕ → ℝ)
    (hw : ∀ i p, 0 ≤ μ i p) (hn : ∀ i, ∑ p ∈ s i, μ i p = 1)
    (hmem : ∀ c ∈ S, ∀ i j, listAt c 0 i j ∈ s i)
    (hi : Set.InjOn (fun c : Code n W K (J+1) P => c.2.1) ↑S) :
    ∑ c ∈ S, padW μ (listAt c 0) ≤ 1 := by
  have hsub : S.image (fun c => listAt c 0) ⊆ allPads s (J+1) := by
    intro r hr
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hr
    exact Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mpr fun j => hmem c hc i j
  have hi' : Set.InjOn (fun c : Code n W K (J+1) P => listAt c 0) ↑S := by
    intro x hx y hy he
    apply hi hx hy
    funext i j
    exact Fin.ext (Nat.succ.inj (congrFun (congrFun he i) j))
  rw [← sum_image hi']
  apply le_trans (sum_le_sum_of_subset_of_nonneg hsub
    (fun x _ _ => prod_nonneg fun i _ => prod_nonneg fun j _ => hw i (x i j)))
  apply le_of_eq
  unfold allPads
  rw [← prod_univ_sum (κ := fun _ : Fin K => Fin (J+1) → ℕ)
    (fun i => Fintype.piFinset (fun _ : Fin (J+1) => s i)) (fun i r => ∏ j, μ i (r j))]
  apply Finset.prod_eq_one
  intro i _
  rw [← prod_univ_sum (κ := fun _ : Fin (J+1) => ℕ) (fun _ => s i) (fun _ u => μ i u)]
  exact Finset.prod_eq_one fun _ _ => hn i

end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset SmoothPred.D2 SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical
noncomputable section
variable {K J n W P d Q : ℕ} {m : MarkBox K} {good : PhysicalState K J → Prop}

def tilted (V : Fin K → ℝ) (f l : Fin K) (B : ℝ) (j : ℕ) (c : Code n W K (J+1) P) :=
  draw V j c * (if j ∈ chargeSet c f l then B else 1)

theorem tilted_prod (V : Fin K → ℝ) (f l : Fin K) (B : ℝ) (c : Code n W K (J+1) P) :
    (∏ j ∈ range n, tilted V f l B j c) =
      (∏ j ∈ range n, draw V j c) * B^(chargeSet c f l).card := by
  have hs : chargeSet c f l ⊆ range n := union_subset (filter_subset _ _) (filter_subset _ _)
  unfold tilted
  rw [prod_mul_distrib,← prod_filter,filter_mem_eq_inter,inter_eq_right.mpr hs,prod_const]

theorem draw_nn (V : Fin K → ℝ) (hv : ∀ i, 0 < V i) (j : ℕ) (c : Code n W K (J+1) P) :
    0 ≤ draw V j c := by
  have hh : 0 < ∏ i, (V i)⁻¹ := prod_pos fun i _ => inv_pos.mpr (hv i)
  unfold draw
  positivity

variable {T : Finset (PhysicalPath.Index n (coordRadius n (m.H d)) K (J+1) P)}

theorem exactIndices.tree_bound (ht : m.exactIndices J d n P good T) (hd : m.disjoint)
    (hn : 0 < n) (i Q : ℕ) (f l : Fin K) (μ : Fin K → ℕ → ℝ) (V : Fin K → ℝ)
    (hv : ∀ i, 0 < V i) (hw : ∀ i p, 0 ≤ μ i p) (hs : ∀ i, ∑ p ∈ m.s i, μ i p = 1)
    (hc : ∀ i p, p ∈ m.s i → (p:ℝ) * μ i p = (V i)⁻¹)
    {A B : ℝ} (ha : 0 ≤ A) (hb : 1 ≤ B)
    (hr : treeRow (cellCodes T Q i f l) (tilted V f l B) A) :
    ∑ c ∈ cellCodes T Q i f l, codeMass c V ≤ A^n / B^((n+3)/4) := by
  let S := cellCodes T Q i f l
  let w := fun c : Code n (coordRadius n (m.H d)) K (J+1) P => padW μ (listAt c 0)
  let v := fun c : Code n (coordRadius n (m.H d)) K (J+1) P =>
    ∏ j ∈ range n, tilted V f l B j c
  have hwt : ∀ c ∈ S, 0 ≤ w c := fun c _ => prod_nonneg fun i _ => prod_nonneg fun j _ => hw _ _
  have ht' : ∀ j, ∀ c ∈ S, 0 ≤ tilted V f l B j c := by
    intro j c _
    exact mul_nonneg (draw_nn V hv _ _) (by split <;> linarith)
  have hv' : ∀ c ∈ S, 0 ≤ v c := fun c h => prod_nonneg fun j _ => ht' j c h
  have hle : ∑ c ∈ S, w c * v c ≤ 1*A^n := by
    apply fibre_product S (fun c => c.2.1) w v (by positivity) hwt hv'
    · intro R hR hin
      apply start_mass R m.s μ hw hs _ hin
      intro c hc'
      obtain ⟨a,b,he⟩ := ht.code_realized hd (mem_filter.mp (hR hc')).1
      exact he.label 0 (Nat.zero_le n)
    · intro R hR he
      have hh := tree_mass ha ht' hr 0 (Nat.zero_le n) R hR
        (fun x hx y hy => ⟨he x hx y hy,fun k hk => (Nat.not_lt_zero k hk).elim⟩)
      simpa only [Nat.sub_zero,Nat.Ico_zero_eq_range] using hh
  rw [one_mul] at hle
  rw [le_div_iff₀ (pow_pos (by linarith : 0 < B) _),sum_mul]
  apply le_trans _ hle
  apply sum_le_sum
  intro c h'
  obtain ⟨a,b,he⟩ := ht.code_realized hd (mem_filter.mp h').1
  have hcnt := (mem_filter.mp h').2.2
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb hcnt) (codeMass_nn c V hv))
  unfold w v
  rw [he.factor hd hn μ V hc,tilted_prod,mul_assoc]

theorem exactIndices.zero_of_rows (ht : m.exactIndices J d n P good T) (hd : m.disjoint)
    (h₀ : 0 < d) (hUV : m.U d ≤ (m.N+1)/2) (hn : 4*(J+1) ≤ n)
    (hQ : 0 < Q) (hQU : Q*P^(K*(J+1+n)) ≤ m.U d)
    (V : Fin K → ℝ) (α : ℝ) (ξ : ℕ → ℂ)
    (hv : ∀ i, 0 < V i) (hx : ∀ i, ‖ξ i‖ ≤ 1) (f l : Fin K)
    (μ : Fin K → ℕ → ℝ) (hw : ∀ i p, 0 ≤ μ i p) (hs : ∀ i, ∑ p ∈ m.s i, μ i p = 1)
    (hc : ∀ i p, p ∈ m.s i → (p:ℝ) * μ i p = (V i)⁻¹)
    {A B : ℝ} (ha : 0 ≤ A) (hb : 1 ≤ B)
    (hr : ∀ i ∈ range Q, treeRow (cellCodes T Q i f l) (tilted V f l B) A) :
    ‖zeroSum T V d α ξ‖ / ((m.U d:ℝ)*(((m.N+1)/2:ℕ):ℝ)) ≤
      4896 * (A^n / B^((n+3)/4)) := by
  apply (ht.charged_average hd h₀ hUV hn hQ hQU V α ξ hv hx f l).trans
  apply le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i hi =>
    ht.tree_bound hd (by omega) i Q f l μ V hv hw hs hc ha hb (hr i hi)) (by positivity))
  rw [sum_const,card_range,nsmul_eq_mul,← mul_assoc,div_mul_cancel₀ _ (by positivity)]

end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset SmoothPred.D2 SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical
noncomputable section
variable {K J n W P d Q : ℕ} {m : MarkBox K} {good : PhysicalState K J → Prop}
    {c c' : Code n W K (J+1) P}

def tau (r : ℝ) (z : Point) := (z.1:ℝ)+r*z.2

theorem samePast.vertex_eq {j : ℕ} (h : samePast j c c') (hj : j ≤ n) :
    vertex c j = vertex c' j := by
  cases j with
  | zero => rfl
  | succ k =>
    have h' : k < n := hj
    have he := h.2 k (by omega)
    simp only [letter,dite_eq_left h',Option.some.injEq,Prod.mk.injEq] at he
    simp [vertex,h',he.1]

theorem samePast.list_eq {j : ℕ} (h : samePast j c c') (hj : j ≤ n)
    (k : ℕ) (hk : k ≤ j) : listAt c k = listAt c' k := by
  induction k with
  | zero => simp [listAt,h.1]
  | succ k ih =>
    have h' : k < n := by omega
    have he := h.2 k hk
    simp only [letter,dite_eq_left h',Option.some.injEq,Prod.mk.injEq] at he
    simp [listAt,h',he.2,ih (by omega)]

theorem tau_near {z : Point} {a b : Point} {U i : ℕ}
    (hU : 0 < U) (hQ : 0 < Q) (hw : 32*z.2.natAbs ≤ Q)
    (ha : 0 ≤ a.1) (hc : 0 ≤ a.2) (hu : U ≤ a.1.natAbs) (hv : a.1.natAbs ≤ 16*U)
    (hx : (U:ℤ) ≤ a.1*z.1+a.2*z.2) (hy : a.1*z.1+a.2*z.2 ≤ 16*(U:ℤ))
    (hr : rootRatio (rootId a b) ∈ Set.Icc ((i:ℝ)/Q) (((i:ℝ)+1)/Q)) :
    1/32 ≤ tau ((i:ℝ)/Q) z ∧ tau ((i:ℝ)/Q) z ≤ 17 := by
  have he : (U:ℤ) ≤ a.1 := by omega
  have he' : a.1 ≤ 16*(U:ℤ) := by omega
  have hu' : (U:ℝ) ≤ a.1 := by exact_mod_cast he
  have hv' : (a.1:ℝ) ≤ 16*U := by exact_mod_cast he'
  have ha' : 0 < (a.1:ℝ) := lt_of_lt_of_le (by positivity) hu'
  have hx' : (U:ℝ) ≤ (a.1:ℝ)*z.1+(a.2:ℝ)*z.2 := by exact_mod_cast hx
  have hy' : (a.1:ℝ)*z.1+(a.2:ℝ)*z.2 ≤ 16*U := by exact_mod_cast hy
  have ht : tau (rootRatio (rootId a b)) z =
      ((a.1:ℝ)*z.1+(a.2:ℝ)*z.2)/a.1 := by
    have eh : (a.1.natAbs:ℝ) = a.1 := by rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg ha]
    have ec : (a.2.natAbs:ℝ) = a.2 := by rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg hc]
    simp only [tau,rootRatio,rootId,eh,ec]
    field_simp
  have hlo : 1/16 ≤ tau (rootRatio (rootId a b)) z := by
    rw [ht,le_div_iff₀ ha']
    linarith
  have hhi : tau (rootRatio (rootId a b)) z ≤ 16 := by
    rw [ht,div_le_iff₀ ha']
    linarith
  have hq : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have hdelta : |rootRatio (rootId a b) - (i:ℝ)/Q| ≤ 1/(Q:ℝ) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hr.1)]
    linarith [show ((i:ℝ)+1)/Q = i/Q+1/(Q:ℝ) from add_div _ _ _,hr.2]
  have hmul : |tau (rootRatio (rootId a b)) z - tau ((i:ℝ)/Q) z| ≤ 1/32 := by
    simp only [tau,add_sub_add_left_eq_sub,← sub_mul,abs_mul]
    apply le_trans (mul_le_mul_of_nonneg_right hdelta (abs_nonneg _))
    have hw' : 32*|(z.2:ℝ)| ≤ Q := by
      rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
      exact_mod_cast hw
    rw [div_mul_eq_mul_div,div_le_div_iff₀ hq (by norm_num)]
    linarith
  obtain ⟨h1,h2⟩ := abs_le.mp hmul
  constructor <;> linarith

variable {T : Finset (PhysicalPath.Index n (coordRadius n (m.H d)) K (J+1) P)}

theorem exactIndices.cell_tau (ht : m.exactIndices J d n P good T) (h₀ : 0 < d)
    (hQ : 0 < Q) (hw : 32*coordRadius n (m.H d) ≤ Q)
    {c : Code n (coordRadius n (m.H d)) K (J+1) P} {i : ℕ} (hi : i ∈ rootCells T c Q)
    (k : ℕ) (hk : k ≤ n) :
    1/32 ≤ tau ((i:ℝ)/Q) (vertex c k) ∧ tau ((i:ℝ)/Q) (vertex c k) ≤ 17 := by
  obtain ⟨a,b,h,hr⟩ := (mem_filter.mp hi).2
  obtain ⟨⟨ha,hc,_⟩,⟨hu,hv⟩,_⟩ := ht.root_range h
  have hup : PhysicalWalk.RespectsLists (m.fullChoices J d P) :=
    PhysicalWalk.admissibleChoices_respectsLists P m.bands m.markGate (padGate d)
  have hs := (PhysicalWalk.mem_paths_iff hup _).mp ((ht _).mp h).2
  have hh := m.geometry (mem_filter.mp (hs.2.1 k hk)).1
  unfold PhysicalWalk.stateAt at hh
  rw [PhysicalPath.pos_fromIndex _ hk] at hh
  let z := vertex c k
  have hm : 0 ≤ a.1*z.1 + a.2*z.2 := hh.1.1
  have hl : m.U d ≤ (a.1*z.1 + a.2*z.2).natAbs := hh.2.1.1
  have hu' : (a.1*z.1 + a.2*z.2).natAbs ≤ 16*m.U d := hh.2.1.2
  apply tau_near (m.hU h₀) hQ _ ha hc hu hv _ _ hr
  rotate_left
  · change (m.U d:ℤ) ≤ a.1*z.1+a.2*z.2
    omega
  · change a.1*z.1+a.2*z.2 ≤ 16*(m.U d:ℤ)
    omega
  · apply le_trans _ hw
    apply Nat.mul_le_mul_left
    cases k with
    | zero => simp [vertex]
    | succ k =>
      rw [vertex,dite_eq_left (show k < n from hk)]
      exact signedCoord_bound _

end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset SmoothPred.D2 SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical
noncomputable section
variable {K J n W P d Q : ℕ} {m : MarkBox K} {good : PhysicalState K J → Prop}
    {c c' : Code n W K (J+1) P}

def companion (z : Point) : Point :=
  if h : ∃ w, unitRow z w then h.choose else (0,0)

theorem companion_unit {z : Point} (hp : IsCoprime z.1 z.2) : unitRow z (companion z) := by
  have he : ∃ w, unitRow z w := by
    obtain ⟨r,s,hh⟩ := hp
    refine ⟨(-s,r),?_⟩
    simp only [unitRow]
    linear_combination hh
  rw [companion,dite_eq_left he]
  exact he.choose_spec

def moveH (z z' : Point) : ℤ := (extract z (companion z) z').1
def rhoStar (r : ℝ) (z : Point) := tau r (companion z) / tau r z

theorem ratio_eq {r : ℝ} {z : Point} (hp : IsCoprime z.1 z.2) (ht : 0 < tau r z)
    (z' : Point) :
    tau r z' / tau r z = (moveH z z':ℝ) + (crossV z z':ℝ) * rhoStar r z := by
  have he : tau r z' = tau r z * (moveH z z':ℝ) +
      tau r (companion z) * (crossV z z':ℝ) := by
    conv_lhs => rw [← place_extract (companion_unit hp) z']
    simp only [tau,moveH,place,extract,crossV,Int.cast_add,Int.cast_mul,Int.cast_sub]
    ring
  rw [he,rhoStar]
  field_simp

def coordClass (r : ℝ) (c : Code n W K (J+1) P) (j : Fin n) :=
  ⌊tau r (vertex c (j.val+1)) / tau r (vertex c j.val)⌋₊

def choiceOf (c : Code n W K (J+1) P) (j : Fin n) :=
  ((codeOp c j).pick,(codeOp c j).new)

def nextKey (r : ℝ) (j : Fin n) (c : Code n W K (J+1) P) :=
  (choiceOf c j,coordClass r c j)

def fits (r : ℝ) (c : Code n W K (J+1) P) :=
  ∀ k ≤ n, 1/32 ≤ tau r (vertex c k) ∧ tau r (vertex c k) ≤ 17

theorem fits.ratio {r : ℝ} (h : fits r c) (j : Fin n) :
    0 ≤ tau r (vertex c (j.val+1)) / tau r (vertex c j.val) ∧
    tau r (vertex c (j.val+1)) / tau r (vertex c j.val) ≤ 544 := by
  obtain ⟨h1,h2⟩ := h j j.isLt.le
  obtain ⟨h3,h4⟩ := h _ j.isLt
  have hp : 0 < tau r (vertex c j.val) := by linarith
  exact ⟨div_nonneg (by linarith) hp.le,(div_le_iff₀ hp).mpr (by linarith)⟩

theorem fits.coord_le {r : ℝ} (h : fits r c) (j : Fin n) : coordClass r c j ∈ range 545 := by
  apply mem_range.mpr
  apply Nat.lt_succ_of_le
  rw [← Nat.cast_le (α := ℝ)]
  exact (Nat.floor_le (h.ratio j).1).trans (by norm_num; exact (h.ratio j).2)

theorem samePast.op_eq {j : Fin n} (h : samePast j.val c c') (he : choiceOf c j = choiceOf c' j) :
    codeOp c j = codeOp c' j := by
  have hh := congrArg Prod.fst he
  have hn := congrArg Prod.snd he
  change (fun i => (c.2.2 j i).1) = (fun i => (c'.2.2 j i).1) at hh
  change (fun i => (c.2.2 j i).2.val+1) = (fun i => (c'.2.2 j i).2.val+1) at hn
  unfold codeOp
  rw [hh,hn,h.list_eq j.isLt.le _ le_rfl]

theorem samePast.next_eq {j : Fin n} (h : samePast j.val c c') (he : choiceOf c j = choiceOf c' j)
    (hv : vertex c (j.val+1) = vertex c' (j.val+1)) : letter c j = letter c' j := by
  have hn : c.2.2 j = c'.2.2 j := by
    funext i
    exact Prod.ext (congrFun (congrArg Prod.fst he) i)
      (Fin.ext (Nat.succ.inj (congrFun (congrArg Prod.snd he) i)))
  have hc : c.1 j = c'.1 j := by
    simp [vertex,j.isLt,signedCoord] at hv
    exact Prod.ext (Fin.ext hv.1) (Fin.ext hv.2)
  simp [letter,j.isLt,hc,hn]

theorem key_determines {r : ℝ} {j : Fin n} {a b a' b' : Point} (hd : m.disjoint)
    (hr : Realized m d c a b) (hr' : Realized m d c' a' b')
    (hf : fits r c) (hf' : fits r c') (h : samePast j.val c c')
    (he : nextKey r j c = nextKey r j c') : letter c j = letter c' j := by
  have ht : choiceOf c j = choiceOf c' j := congrArg Prod.fst he
  have hc : coordClass r c j = coordClass r c' j := congrArg Prod.snd he
  have hv := h.vertex_eq j.isLt.le
  have hop := h.op_eq ht
  let z := vertex c j
  let x := vertex c (j.val+1)
  let y := vertex c' (j.val+1)
  have hx : crossV z x = crossV z y := by
    have ee := hr.edge j j.isLt
    have ee' := hr'.edge j j.isLt
    obtain ⟨h₁,h₂⟩ := codeOp_denoms c j (B := m.bands) hd (hr.ops j).1
    obtain ⟨h₃,h₄⟩ := codeOp_denoms c' j (B := m.bands) hd (hr'.ops j).1
    unfold G at ee ee'
    rw [h₁,h₂,hop] at ee
    rw [h₃,h₄,← hv] at ee'
    exact ee.trans ee'.symm
  have hp := hr.prim j j.isLt.le
  have hpos : 0 < tau r z := lt_of_lt_of_le (by norm_num) (hf j j.isLt.le).1
  have ha := Nat.floor_le (hf.ratio j).1
  have hb := Nat.floor_le (hf'.ratio j).1
  have hu := Nat.lt_floor_add_one (tau r x / tau r z)
  have hw := Nat.lt_floor_add_one (tau r y / tau r (vertex c' j))
  change (coordClass r c j:ℝ) ≤ tau r x / tau r z at ha
  change (coordClass r c' j:ℝ) ≤ tau r y / tau r (vertex c' j) at hb
  change tau r x / tau r z < (coordClass r c j:ℝ)+1 at hu
  change tau r y / tau r (vertex c' j) < (coordClass r c' j:ℝ)+1 at hw
  rw [← hv,← hc] at hb hw
  have hh : moveH z x = moveH z y := by
    have hh' : tau r x / tau r z - tau r y / tau r z =
        ((moveH z x - moveH z y : ℤ):ℝ) := by
      rw [ratio_eq hp hpos,ratio_eq hp hpos,hx,Int.cast_sub]
      ring
    have h₁ : (-1:ℝ) < ((moveH z x - moveH z y : ℤ):ℝ) := by rw [← hh']; linarith
    have h₂ : ((moveH z x - moveH z y : ℤ):ℝ) < 1 := by rw [← hh']; linarith
    have h₃ : -1 < moveH z x - moveH z y := by exact_mod_cast h₁
    have h₄ : moveH z x - moveH z y < 1 := by exact_mod_cast h₂
    omega
  apply h.next_eq ht
  have ee : extract z (companion z) x = extract z (companion z) y := Prod.ext hh hx
  exact (place_extract (companion_unit hp) x).symm.trans ((congrArg (place z (companion z)) ee).trans
    (place_extract (companion_unit hp) y))

end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset SmoothPred.D2 SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical
noncomputable section
variable {K J n W P d : ℕ} {m : MarkBox K}
    {c c' : Code n W K (J+1) P} {a b : Point}

def reuseBands (c : Code n W K (J+1) P) (j : Fin n) :=
  univ.filter fun i => (codeOp c j).new i ∈ retired (rows c i) j.val

def arr (j : Fin n) (I : Finset (Fin K)) (c : Code n W K (J+1) P) (i : ↥I) :=
  (codeOp c j).new i.val

def arrW (μ : Fin K → ℕ → ℝ) {I : Finset (Fin K)} (f : ↥I → ℕ) :=
  ∏ i, μ i.val (f i)

theorem reuse_iff (c : Code n W K (J+1) P) (j : Fin n) :
    j.val ∈ reuseSet c ↔ reuseBands c j ≠ ∅ := by
  rw [reuseSet,mem_filter,mem_range,and_iff_right j.isLt]
  simp [enter,reuseBands,j.isLt]

theorem samePast.retired_eq {j : Fin n} (h : samePast j.val c c') (i : Fin K) :
    retired (rows c i) j.val = retired (rows c' i) j.val := by
  unfold retired seen rows
  rw [h.list_eq j.isLt.le _ le_rfl]
  congr 1
  exact biUnion_congr rfl fun k hk =>
    by rw [h.list_eq j.isLt.le k (Nat.le_of_lt_succ (mem_range.mp hk))]

theorem Realized.new_mem (h : Realized m d c a b) (j : Fin n) (i : Fin K) :
    (codeOp c j).new i ∈ m.s i := ((h.ops j).1 i).2.2.2.1

theorem Realized.fresh_iff (h : Realized m d c a b) (hd : m.disjoint) (j : Fin n) (i : Fin K) :
    (codeOp c j).new i ∈ pastTags c j.val ↔ i ∈ reuseBands c j := by
  have hn := (h.valid_rows i j.val j.isLt).2.1
  rw [enter,dite_eq_left j.isLt] at hn
  simp only [pastTags,D6.seen,mem_biUnion,reuseBands,mem_filter,mem_univ,true_and,
    retired,mem_sdiff,hn,not_false_eq_true,and_true]
  constructor
  · rintro ⟨k,hk,hp⟩
    exact ⟨k,hk,(h.band_iff hd (Nat.le_of_lt_succ (mem_range.mp hk) |>.trans j.isLt.le)
      (h.new_mem j i)).mp hp⟩
  · rintro ⟨k,hk,hp⟩
    exact ⟨k,hk,(h.band_iff hd (Nat.le_of_lt_succ (mem_range.mp hk) |>.trans j.isLt.le)
      (h.new_mem j i)).mpr hp⟩

theorem Realized.fresh_tags (h : Realized m d c a b) (hd : m.disjoint) (j : Fin n) :
    newTags c j.val = ((reuseBands c j)ᶜ).image (codeOp c j).new := by
  ext p
  rw [newTags,mem_sdiff,mem_image]
  constructor
  · rintro ⟨hp,hne⟩
    obtain ⟨⟨i,t⟩,_,rfl⟩ := mem_image.mp hp
    have he : listAt c (j.val+1) i t = (codeOp c j).new i := by
      rw [← codeOp_dst c j,SlotOp.dst_eq_update,codeOp_src]
      by_cases ht : t = (codeOp c j).pick i
      · rw [ht,Function.update_self]
      · rw [Function.update_of_ne ht]
        apply False.elim
        apply hne
        refine mem_biUnion.mpr ⟨j.val,mem_range.mpr (by omega),?_⟩
        change listAt c (j.val+1) i t ∈ active c j.val
        rw [← codeOp_dst c j,SlotOp.dst_eq_update,codeOp_src,Function.update_of_ne ht]
        exact mem_image.mpr ⟨(i,t),mem_univ _,rfl⟩
    exact ⟨i,mem_compl.mpr (fun hi => hne (he.symm ▸ (h.fresh_iff hd j i).mpr hi)),he.symm⟩
  · rintro ⟨i,hi,rfl⟩
    refine ⟨mem_image.mpr ⟨(i,(codeOp c j).pick i),mem_univ _,?_⟩,
      fun hp => mem_compl.mp hi ((h.fresh_iff hd j i).mp hp)⟩
    change listAt c (j.val+1) i _ = _
    rw [← codeOp_dst c j,SlotOp.dst_eq_update,Function.update_self]

theorem Realized.draw_eq (h : Realized m d c a b) (hd : m.disjoint) (j : Fin n)
    (μ : Fin K → ℕ → ℝ) (V : Fin K → ℝ)
    (hc : ∀ i p, p ∈ m.s i → (p:ℝ) * μ i p = (V i)⁻¹) :
    draw V j.val c = (((J+1:ℕ):ℝ)^K)⁻¹ * (∏ i ∈ reuseBands c j, (V i)⁻¹) *
      arrW μ (arr j (reuseBands c j)ᶜ c) := by
  let I := reuseBands c j
  have hi : Function.Injective (codeOp c j).new := by
    intro i k he
    exact hd i k _ (h.new_mem j i) (he.symm ▸ h.new_mem j k)
  have he : (labelProd (newTags c j.val):ℝ) * arrW μ (arr j Iᶜ c) = ∏ i ∈ Iᶜ, (V i)⁻¹ := by
    rw [h.fresh_tags hd j,labelProd,prod_image hi.injOn,Nat.cast_prod]
    have he : arrW μ (arr j Iᶜ c) = ∏ i ∈ Iᶜ, μ i ((codeOp c j).new i) :=
      Finset.prod_attach _ (fun i => μ i ((codeOp c j).new i))
    rw [he,← prod_mul_distrib]
    exact prod_congr rfl fun i _ => hc i _ (h.new_mem j i)
  have hp : 0 < labelProd (newTags c j.val) := by
    rw [h.fresh_tags hd j,labelProd,prod_image hi.injOn]
    exact prod_pos fun i _ => (m.hp _ _ (h.new_mem j i)).pos
  unfold draw
  rw [div_eq_iff (by positivity),← prod_mul_prod_compl I (fun i => (V i)⁻¹),← he]
  unfold I
  ring

end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset SmoothPred.D2 SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical
noncomputable section
variable {K J n W P d : ℕ} {m : MarkBox K} {r : ℝ} {j : Fin n}
    {S R : Finset (Code n W K (J+1) P)}

structure Row (m : MarkBox K) (d : ℕ) (r : ℝ) (j : Fin n)
    (S : Finset (Code n W K (J+1) P)) : Prop where
  disj : m.disjoint
  real : ∀ c ∈ S, ∃ a b, Realized m d c a b
  grid : ∀ c ∈ S, fits r c
  past : ∀ c ∈ S, ∀ c' ∈ S, samePast j.val c c'
  inj : Set.InjOn (fun c : Code n W K (J+1) P => letter c j.val) ↑S

theorem Row.sub (h : Row m d r j S) (hs : R ⊆ S) : Row m d r j R :=
  ⟨h.disj, fun c hc => h.real c (hs hc), fun c hc => h.grid c (hs hc),
   fun x hx y hy => h.past x (hs hx) y (hs hy), h.inj.mono hs⟩

theorem Row.key (h : Row m d r j S) :
    Set.InjOn (nextKey (W := W) (P := P) (J := J) (K := K) r j) ↑S := by
  intro x hx y hy he
  obtain ⟨a,b,hr⟩ := h.real x hx
  obtain ⟨a',b',hr'⟩ := h.real y hy
  exact h.inj hx hy (key_determines h.disj hr hr' (h.grid x hx) (h.grid y hy)
    (h.past x hx y hy) he)

structure Law (m : MarkBox K) (μ : Fin K → ℕ → ℝ) (V : Fin K → ℝ) : Prop where
  positive : ∀ i, 0 < V i
  nn : ∀ i p, 0 ≤ μ i p
  prob : ∀ i, ∑ p ∈ m.s i, μ i p = 1
  density : ∀ i p, p ∈ m.s i → (p:ℝ) * μ i p = (V i)⁻¹

variable {μ : Fin K → ℕ → ℝ} {V : Fin K → ℝ}

theorem Law.arr_nn (hl : Law m μ V) {I : Finset (Fin K)} (u : ↥I → ℕ) :
    0 ≤ arrW μ u := prod_nonneg fun i _ => hl.nn _ _

theorem Row.arr_mass (h : Row m d r j S) (hl : Law m μ V) (I : Finset (Fin K))
    (hi : Set.InjOn (arr (W := W) (P := P) (J := J) j I) ↑S) :
    ∑ c ∈ S, arrW μ (arr j I c) ≤ 1 := by
  let T := Fintype.piFinset (fun i : ↥I => m.s i.val)
  have hs : S.image (arr j I) ⊆ T := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨a,b,hr⟩ := h.real x hx
    exact Fintype.mem_piFinset.mpr fun i => hr.new_mem j i
  rw [← sum_image hi]
  have hh : ∑ t ∈ T, arrW μ t = 1 := by
    unfold T arrW
    rw [← prod_univ_sum (κ := fun _ : ↥I => ℕ) (fun i => m.s i.val)
      (fun i p => μ i.val p)]
    exact prod_eq_one fun i _ => hl.prob i.val
  exact (sum_le_sum_of_subset_of_nonneg hs (fun t _ _ => hl.arr_nn t)).trans hh.le

def pickKey (r : ℝ) (j : Fin n) (c : Code n W K (J+1) P) :=
  ((codeOp c j).pick,coordClass r c j)

theorem Row.pick_mass (h : Row m d r j S)
    (hi : Set.InjOn (pickKey (W := W) (P := P) (J := J) (K := K) r j) ↑S) :
    ∑ _c ∈ S, (((J+1:ℕ):ℝ)^K)⁻¹ ≤ 545 := by
  have hs : S.image (pickKey r j) ⊆ (univ : Finset (Fin K → Fin (J+1))) ×ˢ range 545 := by
    intro t ht
    obtain ⟨c,hc,rfl⟩ := mem_image.mp ht
    exact mem_product.mpr ⟨mem_univ _,(h.grid c hc).coord_le j⟩
  have hh := card_le_card hs
  rw [card_image_of_injOn hi,card_product,card_univ,card_range,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_fin] at hh
  rw [sum_const,nsmul_eq_mul,← div_eq_mul_inv,div_le_iff₀ (by positivity),mul_comm]
  exact_mod_cast hh

theorem Row.condition_pick (h : Row m d r j S) (v : Code n W K (J+1) P → ℝ)
    {A : ℝ} (ha : 0 ≤ A) (hv : ∀ c ∈ S, 0 ≤ v c)
    (hcond : ∀ R ⊆ S, (∀ c ∈ R, ∀ c' ∈ R, pickKey r j c = pickKey r j c') →
      ∑ c ∈ R, v c ≤ A) :
    ∑ c ∈ S, (((J+1:ℕ):ℝ)^K)⁻¹ * v c ≤ 545*A :=
  fibre_product S (pickKey r j) _ v ha (fun _ _ => by positivity) hv
    (fun _ hs => (h.sub hs).pick_mass) hcond

theorem Row.new_inj (h : Row m d r j S)
    (hfix : ∀ c ∈ S, ∀ c' ∈ S, pickKey r j c = pickKey r j c') :
    Set.InjOn (fun c : Code n W K (J+1) P => (codeOp c j).new) ↑S := by
  intro x hx y hy he
  have hp := hfix x hx y hy
  have h₁ := congrArg Prod.fst hp
  have h₂ := congrArg Prod.snd hp
  exact h.key hx hy (Prod.ext (Prod.ext h₁ he) h₂)

theorem Row.free_draw (h : Row m d r j S) (hl : Law m μ V)
    (hfree : ∀ c ∈ S, reuseBands c j = ∅) :
    ∑ c ∈ S, draw V j.val c ≤ 545 := by
  have he : ∀ c ∈ S, draw V j.val c =
      (((J+1:ℕ):ℝ)^K)⁻¹ * arrW μ (arr j univ c) := by
    intro c hc
    obtain ⟨a,b,hr⟩ := h.real c hc
    rw [hr.draw_eq h.disj j μ V hl.density,hfree c hc,prod_empty,mul_one,compl_empty]
  rw [sum_congr rfl he]
  apply le_trans (h.condition_pick (fun c => arrW μ (arr j univ c)) (A := 1)
    (by norm_num) (fun c _ => hl.arr_nn _) _) (by norm_num)
  intro R hs hfix
  apply (h.sub hs).arr_mass hl univ
  intro x hx y hy he'
  apply (h.sub hs).new_inj hfix hx hy
  funext i
  exact congrFun he' ⟨i,mem_univ _⟩

end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset SmoothPred.D2 SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical
noncomputable section
variable {K J n W P d : ℕ} {m : MarkBox K} {r : ℝ} {j : Fin n}
    {S R : Finset (Code n W K (J+1) P)} {c c' : Code n W K (J+1) P}
    {μ : Fin K → ℕ → ℝ} {V : Fin K → ℝ}

def targetN (p u v w t : ℕ) :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    ((u:ZMod p)*(v:ZMod p)/((w:ZMod p)*(t:ZMod p))).val
  else 0

def target (c : Code n W K (J+1) P) (f l : Fin K) (j : Fin n) (i : ℕ) :=
  let p := leave c f j.val
  targetN p (G c (i-1)) (Gwithout c p j.val) (Gwithout c p i) (otherFactor c j l)

theorem forced_mod {f l : Fin K} (h : forcedTest c f l j.val) :
    ∃ i ∈ range n, i ≤ j.val ∧
      (codeOp c j).new l ≡ target c f l j i [MOD leave c f j.val] := by
  obtain ⟨hj,i,_,hi,hp,he⟩ := h
  refine ⟨i,mem_range.mpr (hi.trans_lt hj),hi,?_⟩
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  let p := leave c f j.val
  have hp' : p.Prime := hp.out
  letI : Fact p.Prime := hp
  rw [enter,dite_eq_left hj] at he
  unfold target targetN
  dsimp only
  rw [dite_eq_left hp',ZMod.natCast_zmod_val]
  exact he

theorem samePast.retained_eq (h : samePast j.val c c') (he : (codeOp c j).pick = (codeOp c' j).pick) :
    (codeOp c j).old = (codeOp c' j).old ∧
    (codeOp c j).sharedProd = (codeOp c' j).sharedProd := by
  change (fun i => (c.2.2 j i).1) = (fun i => (c'.2.2 j i).1) at he
  unfold codeOp
  rw [he,h.list_eq j.isLt.le _ le_rfl]
  exact ⟨rfl,rfl⟩

theorem samePast.target_eq (h : samePast j.val c c') (he : (codeOp c j).pick = (codeOp c' j).pick)
    (f l : Fin K) (ha : arr j (univ.erase l) c = arr j (univ.erase l) c')
    {i : ℕ} (hi : i ≤ j.val) :
    leave c f j.val = leave c' f j.val ∧ target c f l j i = target c' f l j i := by
  have hp : leave c f j.val = leave c' f j.val := by
    rw [leave,leave,dite_eq_left j.isLt,dite_eq_left j.isLt,(h.retained_eq he).1]
  have ht : otherFactor c j l = otherFactor c' j l := by
    unfold otherFactor
    rw [(h.retained_eq he).2]
    exact congrArg _ (prod_congr rfl fun k hk => congrFun ha ⟨k,hk⟩)
  have hk : ∀ u ≤ j.val, active c u = active c' u := by
    intro u hu
    unfold active
    rw [h.list_eq j.isLt.le _ hu]
  refine ⟨hp,?_⟩
  unfold target G Gwithout
  rw [hp,ht,hk i hi,hk j.val le_rfl,hk (i-1) (by omega)]

def narrow (m : MarkBox K) (V : Fin K → ℝ) (f l : Fin K) (δ : ℝ) : Prop :=
  ∃ B bins : ℕ, 0 < B ∧ (∀ a ∈ m.s l, B ≤ a ∧ a < B*2^bins) ∧
    ∀ p ∈ m.s f, (2/(B:ℝ)+(bins:ℝ)/(p:ℝ))/V l ≤ δ

theorem Law.residue_bound (hl : Law m μ V) {f l : Fin K} {δ : ℝ} (hs : narrow m V f l δ)
    {p : ℕ} (hp : p ∈ m.s f) (a : ℕ) :
    ∑ q ∈ (m.s l).filter (fun q => q ≡ a [MOD p]), μ l q ≤ δ := by
  obtain ⟨B,bins,hB,hbox,hh⟩ := hs
  let D := (m.s l).filter (fun q => q ≡ a [MOD p])
  have he : ∀ q ∈ D, μ l q = ((q:ℝ)*V l)⁻¹ := by
    intro q hq
    have hm := (mem_filter.mp hq).1
    have hq' : 0 < (q:ℝ) := Nat.cast_pos.mpr (m.hp l q hm).pos
    rw [mul_inv_rev,← hl.density l q hm,mul_comm _ (μ l q),mul_assoc,mul_inv_cancel₀ hq'.ne',mul_one]
  rw [sum_congr rfl he]
  exact (band_residue_normalized_weight (s := D) (r := a) hB (m.hp _ p hp).pos
    (hl.positive l) (fun q hq => hbox q (mem_filter.mp hq).1)
    (fun q hq => (mem_filter.mp hq).2)).trans (hh p hp)

end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset SmoothPred.D2 SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical
noncomputable section
variable {K J n W P d : ℕ} {m : MarkBox K} {r : ℝ} {j : Fin n}
    {S : Finset (Code n W K (J+1) P)} {f l : Fin K}
    {μ : Fin K → ℕ → ℝ} {V : Fin K → ℝ} {δ : ℝ}

theorem Row.one_slot (h : Row m d r j S) (hl : Law m μ V) (hδ : 0 ≤ δ) (hn : narrow m V f l δ)
    (hf : ∀ c ∈ S, forcedTest c f l j.val)
    (hfix : ∀ c ∈ S, ∀ c' ∈ S, pickKey r j c = pickKey r j c')
    (hother : ∀ c ∈ S, ∀ c' ∈ S, arr j (univ.erase l) c = arr j (univ.erase l) c') :
    ∑ c ∈ S, μ l ((codeOp c j).new l) ≤ n*δ := by
  by_cases he : S.Nonempty
  · obtain ⟨x,hx⟩ := he
    obtain ⟨a,b,hr⟩ := h.real x hx
    let p := leave x f j.val
    have hp : p ∈ m.s f := by
      unfold p leave
      rw [dite_eq_left j.isLt]
      exact ((hr.ops j).1 f).2.2.1
    let D := fun i => (m.s l).filter fun q => q ≡ target x f l j i [MOD p]
    let key := fun y : Code n W K (J+1) P => (codeOp y j).new l
    have hi : Set.InjOn key ↑S := by
      intro y hy z hz he'
      apply h.new_inj hfix hy hz
      funext t
      by_cases ht : t = l
      · subst t; exact he'
      · exact congrFun (hother y hy z hz) ⟨t,mem_erase.mpr ⟨ht,mem_univ _⟩⟩
    have hcover (q) (hq : q ∈ S.image key) : ∃ i ∈ range n, q ∈ D i := by
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
      obtain ⟨i,hi',hij,hmod⟩ := forced_mod (hf y hy)
      obtain ⟨u,v,hy'⟩ := h.real y hy
      have he' := congrArg Prod.fst (hfix y hy x hx)
      obtain ⟨hp',ht'⟩ := (h.past y hy x hx).target_eq (j := j) he' f l (hother y hy x hx) hij
      rw [hp',ht'] at hmod
      exact ⟨i,hi',mem_filter.mpr ⟨hy'.new_mem j l,hmod⟩⟩
    have hn' (i q) : 0 ≤ if q ∈ D i then μ l q else 0 := by split; exact hl.nn _ _; exact le_rfl
    change ∑ c ∈ S, μ l (key c) ≤ _
    rw [← sum_image hi]
    calc
      _ ≤ ∑ q ∈ S.image key, ∑ i ∈ range n, if q ∈ D i then μ l q else 0 := by
        apply sum_le_sum
        intro q hq
        obtain ⟨i,hi',hd⟩ := hcover q hq
        simpa only [if_pos hd] using single_le_sum (f := fun t => if q ∈ D t then μ l q else 0)
          (fun t _ => hn' t q) hi'
      _ ≤ ∑ _i ∈ range n, δ := by
        rw [sum_comm]
        apply sum_le_sum
        intro i _
        rw [← sum_filter]
        apply le_trans _ (hl.residue_bound hn hp (target x f l j i))
        exact sum_le_sum_of_subset_of_nonneg (fun q hq => (mem_filter.mp hq).2)
          (fun q _ _ => hl.nn l q)
      _ = _ := by simp
  · rw [not_nonempty_iff_eq_empty.mp he,sum_empty]
    positivity

theorem arrW_split (μ : Fin K → ℕ → ℝ) (c : Code n W K (J+1) P) (j : Fin n) (l : Fin K) :
    arrW μ (arr j univ c) = arrW μ (arr j (univ.erase l) c)*μ l ((codeOp c j).new l) := by
  have he (I : Finset (Fin K)) : arrW μ (arr j I c) = ∏ i ∈ I, μ i ((codeOp c j).new i) :=
    prod_attach _ (fun i => μ i ((codeOp c j).new i))
  rw [he,he,prod_erase_mul _ _ (mem_univ l)]

theorem Row.forced_draw (h : Row m d r j S) (hl : Law m μ V) (hδ : 0 ≤ δ) (hn : narrow m V f l δ)
    (hfree : ∀ c ∈ S, reuseBands c j = ∅) (hf : ∀ c ∈ S, forcedTest c f l j.val) :
    ∑ c ∈ S, draw V j.val c ≤ 545*(n*δ) := by
  have he : ∀ c ∈ S, draw V j.val c =
      (((J+1:ℕ):ℝ)^K)⁻¹ * arrW μ (arr j univ c) := by
    intro c hc
    obtain ⟨a,b,hr⟩ := h.real c hc
    rw [hr.draw_eq h.disj j μ V hl.density,hfree c hc,prod_empty,mul_one,compl_empty]
  rw [sum_congr rfl he]
  apply h.condition_pick (fun c => arrW μ (arr j univ c)) (by positivity) (fun c _ => hl.arr_nn _)
  intro R hs hfix
  simp only [arrW_split μ _ j l]
  apply le_trans (fibre_product R (arr j (univ.erase l)) (fun c => arrW μ (arr j (univ.erase l) c))
    (fun c => μ l ((codeOp c j).new l)) (A := 1) (B := n*δ) (by positivity)
    (fun c _ => hl.arr_nn _) (fun c _ => hl.nn _ _)
    (fun U hu hi => (h.sub (hu.trans hs)).arr_mass hl _ hi) _) (by rw [one_mul])
  intro U hu hother
  exact (h.sub (hu.trans hs)).one_slot hl hδ hn (fun c hc => hf _ (hs (hu hc)))
    (fun x hx y hy => hfix x (hu hx) y (hu hy)) hother

end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset SmoothPred.D2 SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical
noncomputable section
variable {K J n W P d : ℕ} {m : MarkBox K} {r : ℝ} {j : Fin n}
    {S : Finset (Code n W K (J+1) P)} {c c' : Code n W K (J+1) P}
    {a b a' b' : Point}

theorem Realized.tag_iff (h : Realized m d c a b) {k p : ℕ} (hk : k ≤ n)
    (hp : p.Prime) : p ∈ active c k ↔ p ∣ G c k := by
  constructor
  · exact fun hm => dvd_prod_of_mem (fun i => i) hm
  · intro hd
    obtain ⟨q,hq,he⟩ := (hp.prime.dvd_finsetProd_iff (fun i => i)).mp hd
    exact ((Nat.prime_dvd_prime_iff_eq hp (h.prime hk hq)).mp he).symm ▸ hq

theorem Realized.row_eq (h : Realized m d c a b) (h' : Realized m d c' a' b')
    (hd : m.disjoint) {k : ℕ} (hk : k ≤ n) (he : G c k = G c' k) (i : Fin K) :
    rows c i k = rows c' i k := by
  ext p
  by_cases hp : p ∈ m.s i
  · rw [← h.band_iff hd hk hp,← h'.band_iff hd hk hp,h.tag_iff hk (m.hp i p hp),
      h'.tag_iff hk (m.hp i p hp),he]
  · constructor <;> intro hm <;> obtain ⟨t,_,rfl⟩ := mem_image.mp hm
    · exact (hp (h.label k hk i t)).elim
    · exact (hp (h'.label k hk i t)).elim

theorem Realized.update (h : Realized m d c a b) (j : Fin n) (i : Fin K) :
    (codeOp c j).old i ∈ rows c i j.val ∧ (codeOp c j).new i ∉ rows c i j.val ∧
    rows c i (j.val+1) = insert ((codeOp c j).new i) ((rows c i j.val).erase ((codeOp c j).old i)) := by
  simpa only [leave,enter,dite_eq_left j.isLt] using h.valid_rows i j.val j.isLt

theorem update_unique {T : Finset ℕ} {x y x' y' : ℕ}
    (hx : x ∈ T) (hy : y ∉ T) (hx' : x' ∈ T) (hy' : y' ∉ T)
    (he : insert y (T.erase x) = insert y' (T.erase x')) : x = x' ∧ y = y' := by
  have hy₁ : y ∈ insert y' (T.erase x') := he ▸ mem_insert_self _ _
  have hy₂ := (mem_insert.mp hy₁).resolve_right (fun h => hy (mem_erase.mp h).2)
  refine ⟨?_,hy₂⟩
  by_contra hn
  have hx₁ : x ∈ insert y (T.erase x) := by rw [he]; exact mem_insert_of_mem (mem_erase.mpr ⟨hn,hx⟩)
  exact hy (((mem_insert.mp hx₁).resolve_right (by simp)) ▸ hx)

theorem Realized.choice_eq (h : Realized m d c a b) (h' : Realized m d c' a' b')
    (hd : m.disjoint) (hp : samePast j.val c c') (he : G c (j.val+1) = G c' (j.val+1)) :
    choiceOf c j = choiceOf c' j := by
  have hi (i) : (codeOp c j).old i = (codeOp c' j).old i ∧
      (codeOp c j).new i = (codeOp c' j).new i := by
    obtain ⟨hx,hy,ht⟩ := h.update j i
    obtain ⟨hx',hy',ht'⟩ := h'.update j i
    have hs : rows c i j.val = rows c' i j.val := by
      unfold rows
      rw [hp.list_eq j.isLt.le _ le_rfl]
    rw [hs] at hx hy ht
    exact update_unique hx hy hx' hy' (ht.symm.trans ((h.row_eq h' hd j.isLt he i).trans ht'))
  apply Prod.ext _ (funext fun i => (hi i).2)
  funext i
  apply (((codeOp c j).valid_iff_src m.bands).mp (h.ops j).1 i).1
  have hs : (codeOp c j).src = (codeOp c' j).src := by
    rw [codeOp_src,codeOp_src,hp.list_eq j.isLt.le _ le_rfl]
  exact (show (codeOp c j).src i ((codeOp c j).pick i) = (codeOp c j).old i from
    Fin.insertNth_apply_same _ _ _).trans ((hi i).1.trans (by rw [hs]; symm; exact Fin.insertNth_apply_same _ _ _))

end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset SmoothPred.D2 SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical
noncomputable section
variable {K J n W P d : ℕ} {m : MarkBox K} {r : ℝ} {j : Fin n}
    {c c' : Code n W K (J+1) P} {a b a' b' : Point}

theorem Realized.det_dvd (h : Realized m d c a b) {k l p : ℕ} (hk : k ≤ n) (hl : l ≤ n)
    (h₁ : p ∈ active c k) (h₂ : p ∈ active c l) :
    (p:ℤ) ∣ crossV (vertex c k) (vertex c l) := by
  have hh : unitRow (a.1,b.1) (a.2,b.2) := by
    have he := h.unit
    simp only [unitRow] at he ⊢
    linear_combination he
  rw [← place_cross hh]
  exact dvd_sub (dvd_mul_of_dvd_left (h.divides k hk p h₁) _)
    (dvd_mul_of_dvd_right (h.divides l hl p h₂) _)

theorem cross_trans {p : ℕ} {z x y : Point} (hp : IsCoprime z.1 z.2)
    (hx : (p:ℤ) ∣ crossV z x) (hy : (p:ℤ) ∣ crossV z y) :
    (p:ℤ) ∣ crossV x y := by
  have he : crossV x y =
      crossV z x * crossV (companion z) y - crossV z y * crossV (companion z) x := by
    have hu := companion_unit hp
    unfold unitRow at hu
    unfold crossV
    linear_combination -(x.1*y.2-x.2*y.1)*hu
  rw [he]
  exact dvd_sub (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_left hy _)

theorem move_congr {p A : ℕ} [Fact p.Prime] {z x y : Point} (hp : IsCoprime z.1 z.2)
    (ha : (A:ZMod p) ≠ 0) (hx : (crossV z x:ZMod p) = A)
    (hy : (crossV z y:ZMod p) = A) (hd : (p:ℤ) ∣ crossV x y) :
    (moveH z x:ZMod p) = (moveH z y:ZMod p) := by
  have he : crossV x y = moveH z x * crossV z y - moveH z y * crossV z x := by
    have hu := companion_unit hp
    unfold unitRow at hu
    simp only [moveH,extract,crossV]
    linear_combination -(x.1*y.2-x.2*y.1)*hu
  have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  rw [he,Int.cast_sub,Int.cast_mul,Int.cast_mul,hx,hy] at hh
  exact mul_right_cancel₀ ha (sub_eq_zero.mp hh)

theorem Realized.cross_arrive (h : Realized m d c a b) {i : Fin K} {p : ℕ}
    (he : (codeOp c j).new i = p) :
    (crossV (vertex c j.val) (vertex c (j.val+1)):ZMod p) = G c j.val := by
  have hm : p ∈ active c (j.val+1) := by
    have hv : p ∈ rows c i (j.val+1) := by rw [(h.update j i).2.2,he]; exact mem_insert_self _ _
    obtain ⟨t,_,rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨(i,t),mem_univ _,rfl⟩
  have hz := (ZMod.natCast_eq_zero_iff (G c (j.val+1)) p).mpr
    ((h.tag_iff j.isLt (h.prime j.isLt hm)).mp hm)
  rw [h.edge j j.isLt,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,hz,sub_zero]

theorem Realized.pivot_congr (h : Realized m d c a b) (h' : Realized m d c' a' b')
    (hd : m.disjoint) (hp : samePast j.val c c') {i : Fin K}
    (hi : i ∈ reuseBands c j) (he : (codeOp c j).new i = (codeOp c' j).new i) :
    ∃ q : ℤ, moveH (vertex c j.val) (vertex c (j.val+1)) =
      moveH (vertex c' j.val) (vertex c' (j.val+1)) + ((codeOp c j).new i:ℤ)*q := by
  let p := (codeOp c j).new i
  have hm := h.new_mem j i
  have hpr := m.hp i _ hm
  letI : Fact p.Prime := ⟨hpr⟩
  obtain ⟨hs,hout⟩ := mem_sdiff.mp (mem_filter.mp hi).2
  obtain ⟨k,hk,hk'⟩ := mem_biUnion.mp hs
  have hkj := Nat.le_of_lt_succ (mem_range.mp hk)
  have hkn := hkj.trans j.isLt.le
  have hb : p ∈ active c k := (h.band_iff hd hkn hm).mpr hk'
  have ha : p ∉ active c j.val := fun hn => hout ((h.band_iff hd j.isLt.le hm).mp hn)
  have h0 : (G c j.val:ZMod p) ≠ 0 :=
    fun hh => ha ((h.tag_iff j.isLt.le hpr).mpr ((ZMod.natCast_eq_zero_iff _ _).mp hh))
  have hbee : p ∈ active c' k := by
    unfold active
    rw [← hp.list_eq j.isLt.le _ hkj]
    exact hb
  have hvt : vertex c k = vertex c' k :=
    samePast.vertex_eq (show samePast k c c' from ⟨hp.1,fun l hl => hp.2 l (hl.trans_le hkj)⟩) hkn
  have hne : p ∈ active c (j.val+1) := (h.band_iff hd j.isLt hm).mpr (by
    rw [(h.update j i).2.2]; exact mem_insert_self _ _)
  have hne' : p ∈ active c' (j.val+1) := (h'.band_iff hd j.isLt hm).mpr (by
    rw [(h'.update j i).2.2,← he]; exact mem_insert_self _ _)
  have hdd := h'.det_dvd hkn j.isLt hbee hne'
  rw [← hvt] at hdd
  have hdvd := cross_trans (h.prim k hkn) (h.det_dvd hkn j.isLt hb hne) hdd
  have hv := hp.vertex_eq j.isLt.le
  have hx : (crossV (vertex c j.val) (vertex c (j.val+1)):ZMod p) = G c j.val :=
    h.cross_arrive (i := i) rfl
  have hy := h'.cross_arrive he.symm
  rw [← hv,G] at hy
  apply pivot_lift
  rw [← hv]
  apply move_congr (h.prim j j.isLt.le) h0 hx _ hdvd
  · unfold G active
    rw [hp.list_eq j.isLt.le _ le_rfl]
    exact hy

end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset SmoothPred.D2 SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical
noncomputable section
variable {K J n W P d : ℕ} {m : MarkBox K}

def arrSpace (m : MarkBox K) (I : Finset (Fin K)) :=
  Fintype.piFinset (fun i : ↥I => m.s i.val)

def sharedKey (L : Fin K → Fin (J+1) → ℕ) (u : Fin K → Fin (J+1)) :=
  (SlotOp.ofSrc u L (fun _ => 1)).sharedProd

def keySet (L : Fin K → Fin (J+1) → ℕ) (Z : ℕ) :=
  ((univ : Finset (Fin K → Fin (J+1))) ×ˢ Icc 1 Z).image (fun t => sharedKey L t.1*t.2)

def spaced (A : Finset ℕ) (T : ℕ) (ρ Δ : ℝ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∀ k : ℤ,
    Δ ≤ |(a:ℝ)*T*ρ-(b:ℝ)*T*ρ-(k:ℝ)|

def badMass (m : MarkBox K) (μ : Fin K → ℕ → ℝ)
    (L : Fin K → Fin (J+1) → ℕ) (I : Finset (Fin K)) (Z : ℕ) (ρ Δ : ℝ) :=
  ∑ t ∈ (m.arrSpace Iᶜ).filter (fun t => ¬ spaced (keySet L Z) (∏ i, t i) ρ Δ), arrW μ t

def spacingGate (m : MarkBox K) (μ : Fin K → ℕ → ℝ) (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ)
    (x : PhysicalState K J) : Prop :=
  ∀ w : Point, unitRow x.1 w → ∀ I : Finset (Fin K), ∀ hi : I.Nonempty,
    m.badMass μ x.2 I (Z (I.max' hi)) ((w.1:ℝ)/x.1.1) (Δ (I.max' hi)) ≤ ε (I.max' hi)

theorem spacing_shear (m : MarkBox K) (μ : Fin K → ℕ → ℝ) (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ)
    (k : ℤ) (x : PhysicalState K J) :
    m.spacingGate μ Z Δ ε (PhysicalWalk.shearState k x) ↔ m.spacingGate μ Z Δ ε x := by
  constructor
  · intro h w hw
    apply h (PhysicalWalk.shearPoint k w)
    simp only [PhysicalWalk.shearState,PhysicalWalk.shearPoint,unitRow] at *
    linear_combination hw
  · intro h w hw
    apply h (PhysicalWalk.shearPoint (-k) w)
    simp only [PhysicalWalk.shearState,PhysicalWalk.shearPoint,unitRow] at *
    linear_combination hw

theorem keySet_card (L : Fin K → Fin (J+1) → ℕ) (Z : ℕ) :
    (keySet L Z).card ≤ (J+1)^K * Z := by
  apply card_image_le.trans
  simp [Fintype.card_fun]

theorem spaced_translate (A : Finset ℕ) (T : ℕ) (ρ Δ : ℝ) (s : ℤ) :
    spaced A T (ρ+s) Δ ↔ spaced A T ρ Δ := by
  constructor
  · intro h a ha b hb hn k
    have hh := h a ha b hb hn (k + ((a:ℤ)-b)*T*s)
    push_cast at hh
    convert hh using 2
    ring
  · intro h a ha b hb hn k
    have hh := h a ha b hb hn (k - ((a:ℤ)-b)*T*s)
    push_cast at hh
    convert hh using 2
    ring

theorem badMass_translate (m : MarkBox K) (μ : Fin K → ℕ → ℝ)
    (L : Fin K → Fin (J+1) → ℕ) (I : Finset (Fin K)) (Z : ℕ) (ρ Δ : ℝ) (s : ℤ) :
    m.badMass μ L I Z (ρ+s) Δ = m.badMass μ L I Z ρ Δ := by
  simp only [badMass,spaced_translate]

end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset SmoothPred.D2 SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical
noncomputable section
variable {K J n W P d Q : ℕ} {m : MarkBox K} {good : PhysicalState K J → Prop}
    {c c' : Code n W K (J+1) P}

theorem tau_anchored {z : Point} {a b : Point} {U i : ℕ}
    (hU : 0 < U) (hQ : 0 < Q) (hw : 32*z.2.natAbs ≤ Q)
    (ha : 0 ≤ a.1) (hc : 0 ≤ a.2) (hu : U ≤ a.1.natAbs) (hv : a.1.natAbs ≤ 16*U)
    (hx : (U:ℤ) ≤ a.1*z.1+a.2*z.2) (hy : a.1*z.1+a.2*z.2 ≤ 16*(U:ℤ))
    (hr : rootRatio (rootId a b) ∈ Set.Icc ((i:ℝ)/Q) (((i:ℝ)+1)/Q))
    {r : ℝ} (hr' : r ∈ Set.Icc ((i:ℝ)/Q) (((i:ℝ)+1)/Q)) : 1/32 ≤ tau r z ∧ tau r z ≤ 17 := by
  have he : (U:ℤ) ≤ a.1 := by omega
  have he' : a.1 ≤ 16*(U:ℤ) := by omega
  have hu' : (U:ℝ) ≤ a.1 := by exact_mod_cast he
  have hv' : (a.1:ℝ) ≤ 16*U := by exact_mod_cast he'
  have ha' : 0 < (a.1:ℝ) := lt_of_lt_of_le (by positivity) hu'
  have hx' : (U:ℝ) ≤ (a.1:ℝ)*z.1+(a.2:ℝ)*z.2 := by exact_mod_cast hx
  have hy' : (a.1:ℝ)*z.1+(a.2:ℝ)*z.2 ≤ 16*U := by exact_mod_cast hy
  have ht : tau (rootRatio (rootId a b)) z =
      ((a.1:ℝ)*z.1+(a.2:ℝ)*z.2)/a.1 := by
    have eh : (a.1.natAbs:ℝ) = a.1 := by rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg ha]
    have ec : (a.2.natAbs:ℝ) = a.2 := by rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg hc]
    simp only [tau,rootRatio,rootId,eh,ec]
    field_simp
  have hlo : 1/16 ≤ tau (rootRatio (rootId a b)) z := by
    rw [ht,le_div_iff₀ ha']
    linarith
  have hhi : tau (rootRatio (rootId a b)) z ≤ 16 := by
    rw [ht,div_le_iff₀ ha']
    linarith
  have hq : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have hdelta : |rootRatio (rootId a b) - r| ≤ 1/(Q:ℝ) := by
    have he : ((i:ℝ)+1)/Q = i/Q+1/(Q:ℝ) := add_div _ _ _
    rw [abs_le]
    constructor <;> linarith [hr.1,hr.2,hr'.1,hr'.2]
  have hmul : |tau (rootRatio (rootId a b)) z - tau r z| ≤ 1/32 := by
    simp only [tau,add_sub_add_left_eq_sub,← sub_mul,abs_mul]
    apply le_trans (mul_le_mul_of_nonneg_right hdelta (abs_nonneg _))
    have hw' : 32*|(z.2:ℝ)| ≤ Q := by
      rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
      exact_mod_cast hw
    rw [div_mul_eq_mul_div,div_le_div_iff₀ hq (by norm_num)]
    linarith
  obtain ⟨h1,h2⟩ := abs_le.mp hmul
  constructor <;> linarith

variable {T : Finset (PhysicalPath.Index n (coordRadius n (m.H d)) K (J+1) P)}

theorem exactIndices.cell_anchored (ht : m.exactIndices J d n P good T) (h₀ : 0 < d)
    (hQ : 0 < Q) (hw : 32*coordRadius n (m.H d) ≤ Q)
    {c : Code n (coordRadius n (m.H d)) K (J+1) P} {i : ℕ} (hi : i ∈ rootCells T c Q)
    {r : ℝ} (hrr : r ∈ Set.Icc ((i:ℝ)/Q) (((i:ℝ)+1)/Q)) (k : ℕ) (hk : k ≤ n) :
    1/32 ≤ tau r (vertex c k) ∧ tau r (vertex c k) ≤ 17 := by
  obtain ⟨a,b,h,hr⟩ := (mem_filter.mp hi).2
  obtain ⟨⟨ha,hc,_⟩,⟨hu,hv⟩,_⟩ := ht.root_range h
  have hup : PhysicalWalk.RespectsLists (m.fullChoices J d P) :=
    PhysicalWalk.admissibleChoices_respectsLists P m.bands m.markGate (padGate d)
  have hs := (PhysicalWalk.mem_paths_iff hup _).mp ((ht _).mp h).2
  have hh := m.geometry (mem_filter.mp (hs.2.1 k hk)).1
  unfold PhysicalWalk.stateAt at hh
  rw [PhysicalPath.pos_fromIndex _ hk] at hh
  let z := vertex c k
  have hm : 0 ≤ a.1*z.1 + a.2*z.2 := hh.1.1
  have hl : m.U d ≤ (a.1*z.1 + a.2*z.2).natAbs := hh.2.1.1
  have hu' : (a.1*z.1 + a.2*z.2).natAbs ≤ 16*m.U d := hh.2.1.2
  apply tau_anchored (m.hU h₀) hQ _ ha hc hu hv _ _ hr hrr
  rotate_left
  · change (m.U d:ℤ) ≤ a.1*z.1+a.2*z.2
    omega
  · change a.1*z.1+a.2*z.2 ≤ 16*(m.U d:ℤ)
    omega
  · apply le_trans _ hw
    apply Nat.mul_le_mul_left
    cases k with
    | zero => simp [vertex]
    | succ k =>
      rw [vertex,dite_eq_left (show k < n from hk)]
      exact signedCoord_bound _

def rowGood (m : MarkBox K) (μ : Fin K → ℕ → ℝ) (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ)
    (r : ℝ) (j : Fin n) (c : Code n W K (J+1) P) : Prop :=
  ∀ I : Finset (Fin K), ∀ hi : I.Nonempty,
    m.badMass μ (listAt c j.val) I (Z (I.max' hi)) (rhoStar r (vertex c j.val))
      (Δ (I.max' hi)) ≤ ε (I.max' hi)

theorem exactIndices.anchor_good {μ : Fin K → ℕ → ℝ} {Z : Fin K → ℕ} {Δ ε : Fin K → ℝ}
    (ht : m.exactIndices J d n P (m.spacingGate μ Z Δ ε) T) (hd : m.disjoint)
    {c : Code n (coordRadius n (m.H d)) K (J+1) P} {a b : Point}
    (h : (c,a,b) ∈ T) (j : Fin n) :
    m.rowGood μ Z Δ ε (rootRatio (rootId a b)) j c := by
  let p := PhysicalPath.startOf a b
  let s := PhysicalPath.complementOf a b
  let z := vertex c j.val
  let w := companion z
  have hp : unitRow p s := ((ht _).mp h).1.1
  have hw : unitRow z w := companion_unit ((ht.realize hd h).prim j j.isLt.le)
  have hh : unitRow (place p s z) (place p s w) := by
    change crossV _ _ = 1
    rw [place_cross hp]
    exact hw
  have hup : PhysicalWalk.RespectsLists (m.fullChoices J d P) :=
    PhysicalWalk.admissibleChoices_respectsLists P m.bands m.markGate (padGate d)
  have hs := (PhysicalWalk.mem_paths_iff hup _).mp ((ht _).mp h).2
  have hg := (mem_filter.mp (hs.2.1 j.val j.isLt.le)).2
  unfold PhysicalWalk.stateAt at hg
  rw [PhysicalPath.pos_fromIndex _ j.isLt.le,PhysicalPath.labels_fromIndex] at hg
  have hg' : m.spacingGate μ Z Δ ε (place p s z,listAt c j.val) := hg
  obtain ⟨⟨ha,hc,_⟩,_,_⟩ := ht.root_range h
  have hpos : 0 < a.1 := hc.trans_lt ((ht _).mp h).1.2.2
  have hp' : (a.1:ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  have he (v : Point) : tau (rootRatio (rootId a b)) v = ((place p s v).1:ℝ)/(a.1:ℝ) := by
    have e₁ : (a.1.natAbs:ℝ) = a.1 := by rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg ha]
    have e₂ : (a.2.natAbs:ℝ) = a.2 := by rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg hc]
    simp only [tau,rootRatio,rootId,e₁,e₂,p,s,PhysicalPath.startOf,PhysicalPath.complementOf,
      place,Int.cast_add,Int.cast_mul]
    field_simp
  intro I hi
  rw [rhoStar,he,he,div_div_div_cancel_right₀ hp']
  exact hg' _ hh I hi

end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset SmoothPred.D2 SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical
noncomputable section
variable {K J n W P d : ℕ} {m : MarkBox K} {r : ℝ} {j : Fin n}
    {S : Finset (Code n W K (J+1) P)} {c c' : Code n W K (J+1) P}
    {a b a' b' : Point} {I : Finset (Fin K)} {Z : Fin K → ℕ} {Δ : Fin K → ℝ}

def lowerCap (m : MarkBox K) (Z : Fin K → ℕ) : Prop :=
  ∀ I : Finset (Fin K), ∀ hi : I.Nonempty, ∀ t : Fin K → ℕ, (∀ i, t i ∈ m.s i) →
    (∏ i ∈ I.erase (I.max' hi), t i) ≤ Z (I.max' hi)

def margin (m : MarkBox K) (Δ : Fin K → ℝ) : Prop :=
  ∀ i p, p ∈ m.s i → 2*(544/(p:ℝ)) < Δ i

def pivotKey (c : Code n W K (J+1) P) (j : Fin n) (I : Finset (Fin K)) (i : Fin K) :=
  (codeOp c j).sharedProd * ∏ k ∈ I.erase i, (codeOp c j).new k

theorem Realized.key_mem (h : Realized m d c a b) (j : Fin n) (hc : m.lowerCap Z)
    (hi : I.Nonempty) : pivotKey c j I (I.max' hi) ∈ keySet (listAt c j.val) (Z (I.max' hi)) := by
  refine mem_image.mpr ⟨((codeOp c j).pick,∏ k ∈ I.erase (I.max' hi), (codeOp c j).new k),
    mem_product.mpr ⟨mem_univ _,mem_Icc.mpr ⟨?_,hc I hi _ (h.new_mem j)⟩⟩,rfl⟩
  exact prod_pos fun i _ => (m.hp _ _ (h.new_mem j i)).pos

theorem Realized.dest_factor (h : Realized m d c a b) (hd : m.disjoint) (j : Fin n)
    {i : Fin K} (hi : i ∈ I) :
    G c (j.val+1) = (codeOp c j).new i * pivotKey c j I i * ∏ k, arr j Iᶜ c k := by
  have hh := (codeOp_denoms c j (B := m.bands) hd (h.ops j).1).2
  have hh' : (∏ k, arr j Iᶜ c k) = ∏ k ∈ Iᶜ, (codeOp c j).new k :=
    prod_attach _ (codeOp c j).new
  unfold G pivotKey
  rw [hh,SlotOp.dstProd_eq,SlotOp.newProd,← prod_mul_prod_compl I,hh',
    ← mul_prod_erase I _ hi]
  ring

theorem Realized.step_abs (h : Realized m d c a b) (hd : m.disjoint) (hf : fits r c)
    (j : Fin n) {i : Fin K} (hi : i ∈ I) :
    |(moveH (vertex c j.val) (vertex c (j.val+1)):ℝ) +
      ((G c j.val:ℝ)-((codeOp c j).new i:ℝ)*(pivotKey c j I i:ℝ)*(↑(∏ k, arr j Iᶜ c k:ℕ):ℝ)) *
      rhoStar r (vertex c j.val)| ≤ 544 := by
  have hh := ratio_eq (h.prim j j.isLt.le)
    (lt_of_lt_of_le (by norm_num) (hf j j.isLt.le).1) (vertex c (j.val+1))
  rw [h.edge j j.isLt,h.dest_factor hd j hi,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,
    Nat.cast_mul,Nat.cast_mul] at hh
  rw [← hh,abs_of_nonneg (hf.ratio j).1]
  exact (hf.ratio j).2

theorem Realized.pivot_unique (h : Realized m d c a b) (h' : Realized m d c' a' b')
    (hd : m.disjoint) (hf : fits r c) (hf' : fits r c') (hp : samePast j.val c c')
    (hz : m.lowerCap Z) (hm : m.margin Δ) (hi : I.Nonempty) (hre : reuseBands c j = I)
    (he : (codeOp c j).new (I.max' hi) = (codeOp c' j).new (I.max' hi))
    (ha : arr j Iᶜ c = arr j Iᶜ c')
    (hs : spaced (keySet (listAt c j.val) (Z (I.max' hi))) (∏ k,arr j Iᶜ c k)
      (rhoStar r (vertex c j.val)) (Δ (I.max' hi))) :
    choiceOf c j = choiceOf c' j := by
  let i := I.max' hi
  have hi' : i ∈ I := I.max'_mem hi
  have hu : i ∈ reuseBands c j := by rw [hre]; exact hi'
  have h₁ := h.step_abs hd hf j hi'
  have h₂ := h'.step_abs hd hf' j hi'
  have hv := hp.vertex_eq j.isLt.le
  have hg : G c j.val = G c' j.val := by
    unfold G active
    rw [hp.list_eq j.isLt.le _ le_rfl]
  change (codeOp c j).new i = (codeOp c' j).new i at he
  rw [← he,← hg,← ha] at h₂
  have hρ := congrArg (rhoStar r) hv
  rw [← hρ] at h₂
  obtain ⟨q,hq⟩ := h.pivot_congr h' hd hp hu he
  have ht := h'.key_mem j hz hi
  rw [← hp.list_eq j.isLt.le _ le_rfl] at ht
  have heq := good_spacing_unique_key
    (m.hp _ _ (h.new_mem j i)).pos (hm _ _ (h.new_mem j i))
    (hs _ (h.key_mem j hz hi) _ ht) hq
    (show moveH (vertex c' j.val) (vertex c' (j.val+1)) =
      moveH (vertex c' j.val) (vertex c' (j.val+1))+((codeOp c j).new i:ℤ)*0 by ring) h₁ h₂
  apply h.choice_eq h' hd hp
  rw [h.dest_factor hd j hi',h'.dest_factor hd j hi',he,ha,heq]

end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.V4.Actual
open Finset Real SmoothPred.D2 SmoothPred.D5 SmoothPred.V5 SmoothPred.V2.Intrinsic
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox
open scoped BigOperators Classical
noncomputable section
variable {K J P d : ℕ} {m : MarkBox K}


abbrev Step (K J : ℕ) := PhysicalState K J × PhysicalChoice K J
variable {x : PhysicalState K J} {u : Step K J} {S : Finset (Fin K)} {E : Finset ℕ}
    {a : Draw P} {s t : ℝ}

def incoming (u : Step K J) (i : Fin K) := (u.2 i).2
def reused (u : Step K J) (E : Finset ℕ) :=
  univ.filter fun i => incoming u i ∈ E
def fresh (S : Finset (Fin K)) (u : Step K J) : FreshArray S := fun i => incoming u i.1
def config (S : Finset (Fin K)) (u : Step K J) : Config S (J+1) :=
  (fun i => (u.2 i).1,fun i => incoming u i.1)

structure RowTerm (m : MarkBox K) (d : ℕ) (x : PhysicalState K J) (E : Finset ℕ) (a : Draw P)
    (s t : ℝ) (S : Finset (Fin K)) (u : Step K J) : Prop where
  choice : u.2 ∈ m.fullChoices J d P x u.1
  prim : IsCoprime u.1.1.1 u.1.1.2
  lo : 0 ≤ rootCoord s t u.1.1
  hi : rootCoord s t u.1.1 ≤ 16
  class_eq : reused u E = S
  hits : ∀ i ∈ S, Hit a (incoming u i) u.1.1

theorem labels_eq (S : Finset (Fin K)) (u : Step K J) :
    fullLabels S (fresh S u) (config S u).2 = incoming u := by
  funext i
  unfold fullLabels
  split <;> rfl

theorem slot_eq {v : Step K J} (hf : fresh S u = fresh S v) (hc : config S u = config S v) :
    u.2 = v.2 := by
  have hh : incoming u = incoming v := by rw [← labels_eq S u, hf, hc, labels_eq]
  funext i
  exact Prod.ext (congrFun (congrArg Prod.fst hc) i) (congrFun hh i)

theorem reused_prod (star : S) (u : Step K J) :
    otherReuse star (config S u).2 = ∏ i ∈ S.erase star.1, incoming u i := by
  unfold otherReuse
  refine prod_bij (fun i _ => i.1) ?_ ?_ ?_ (fun i _ => rfl)
  · intro i hi
    exact mem_erase.mpr ⟨fun he => (mem_erase.mp hi).1 (Subtype.ext he),i.2⟩
  · exact fun _ _ _ _ he => Subtype.ext he
  · intro i hi
    obtain ⟨hne,hm⟩ := mem_erase.mp hi
    exact ⟨⟨i,hm⟩,mem_erase.mpr ⟨fun he => hne (congrArg Subtype.val he),mem_univ _⟩,rfl⟩

theorem total_prod (star : S) (u : Step K J) :
    (∏ i, incoming u i) = incoming u star * otherReuse star (config S u).2 *
      ∏ i, fresh S u i := by
  have hf : (∏ i, fresh S u i) = ∏ i ∈ univ \ S, incoming u i := prod_attach _ (incoming u)
  rw [reused_prod,hf,mul_prod_erase S _ star.2,← prod_union disjoint_sdiff,
    union_sdiff_of_subset S.subset_univ]

namespace RowTerm
variable (h : RowTerm m d x E a s t S u)
include h

theorem active (i : S) : incoming u i ∈ E := by
  have hh : i.1 ∈ reused u E := h.class_eq.symm ▸ i.2
  exact (mem_filter.mp hh).2

theorem mem (i : Fin K) : incoming u i ∈ m.s i :=
  ((PhysicalWalk.mem_admissibleChoices.mp h.choice).2.1 i).2.2.2.1

theorem no_rep (i : Fin K) (j : Fin (J+1)) : incoming u i ≠ x.2 i j := by
  let op := decodeSlot (x,u.1,u.2)
  have hh : op.Valid m.bands := (PhysicalWalk.mem_admissibleChoices.mp h.choice).2.1
  have he := (op.valid_iff_src m.bands).mp hh i
  have hs : op.src = x.2 := decoded_src _ _ _
  rw [hs] at he
  exact fun heq => he.2.2.2 ⟨j,heq.symm⟩

theorem det_eq :
    det x.1 u.1.1 = (fixedProduct x.2:ℤ) -
      ((∏ i, incoming u i) * retained x.2 (config S u).1 : ℕ) := by
  let op := decodeSlot (x,u.1,u.2)
  have hh : crossV x.1 u.1.1 = (op.srcProd:ℤ) - (op.dstProd:ℤ) :=
    (PhysicalWalk.mem_admissibleChoices.mp h.choice).2.2.2.2.2.2
  have hs : op.src = x.2 := decoded_src _ _ _
  rw [SlotOp.srcProd,hs,SlotOp.dstProd_eq] at hh
  rw [det,mul_comm u.1.1.1 x.1.2]
  exact hh

theorem det_star (star : S) :
    det x.1 u.1.1 = (fixedProduct x.2:ℤ) - (incoming u star:ℤ) *
      ((profile x.2 star (config S u)*(∏ i, fresh S u i):ℕ):ℤ) := by
  rw [h.det_eq,total_prod star]
  unfold profile
  push_cast
  ring

theorem key {Z : Fin K → ℕ} (hz : m.lowerCap Z) (hi : S.Nonempty) :
    profile x.2 (⟨S.max' hi,S.max'_mem hi⟩ : S) (config S u) ∈
      keySet x.2 (Z (S.max' hi)) := by
  unfold profile
  rw [reused_prod]
  exact mem_image.mpr ⟨((config S u).1,∏ i ∈ S.erase (S.max' hi),incoming u i),
    mem_product.mpr ⟨mem_univ _,mem_Icc.mpr ⟨prod_pos fun i _ =>
      (m.hp i _ (h.mem i)).pos,hz S hi _ h.mem⟩⟩,rfl⟩
end RowTerm


end
end SmoothPred.V4.Actual

end


section
namespace SmoothPred.V4.Actual
open Finset Real SmoothPred.D2 SmoothPred.D5 SmoothPred.V5 SmoothPred.V2.Intrinsic
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox
open scoped BigOperators Classical
noncomputable section
variable {K J P d : ℕ} {m : MarkBox K}

variable {x : PhysicalState K J} {u : Step K J} {S : Finset (Fin K)} {E : Finset ℕ}
    {a : Draw P} {s t : ℝ} {w : Point} {W : Finset (Step K J)}
    {f : FreshArray S} {c : Config S (J+1)} {Z : Fin K → ℕ}

def subrow (S : Finset (Fin K)) (W : Finset (Step K J)) (f : FreshArray S) :=
  W.filter fun u => fresh S u = f
def configs (S : Finset (Fin K)) (W : Finset (Step K J)) (f : FreshArray S) :=
  (subrow S W f).image (config S)
def targets (S : Finset (Fin K)) (W : Finset (Step K J)) (f : FreshArray S)
    (c : Config S (J+1)) :=
  (subrow S W f).filter fun u => config S u = c
theorem target_iff :
    u ∈ targets S W f c ↔ u ∈ W ∧ fresh S u = f ∧ config S u = c := by
  simp only [targets,subrow,mem_filter,and_assoc]
theorem config_iff :
    c ∈ configs S W f ↔ ∃ u ∈ W, fresh S u = f ∧ config S u = c := by
  simp only [configs,subrow,mem_image,mem_filter,and_assoc]

def Legal (m : MarkBox K) (d : ℕ) (x : PhysicalState K J) (E : Finset ℕ) (a : Draw P)
    (s t : ℝ) (S : Finset (Fin K)) (W : Finset (Step K J)) : Prop :=
  ∀ u ∈ W, RowTerm m d x E a s t S u

namespace Legal
variable (h : Legal m d x E a s t S W)
include h

theorem position_inj :
    Set.InjOn (fun u : Step K J => u.1.1) ↑(targets S W f c) := by
  intro u hu v hv he
  obtain ⟨hu,hfu,hcu⟩ := target_iff.mp hu
  obtain ⟨hv,hfv,hcv⟩ := target_iff.mp hv
  have hk := slot_eq (hfu.trans hfv.symm) (hcu.trans hcv.symm)
  have h1 := (PhysicalWalk.mem_admissibleChoices.mp (h u hu).choice).2.2.1
  have h2 := (PhysicalWalk.mem_admissibleChoices.mp (h v hv).choice).2.2.1
  rw [hk] at h1
  exact Prod.ext (Prod.ext he (h1.symm.trans h2)) hk

theorem target_bound (hw : det x.1 w = 1) (hx : 1/16 ≤ rootCoord s t x.1)
    (f : FreshArray S) (c : Config S (J+1)) : (targets S W f c).card ≤ 257 := by
  let D : ℤ := (fixedProduct x.2:ℤ) - ((∏ i, fullLabels S f c.2 i) * retained x.2 c.1 : ℕ)
  rw [← card_image_of_injOn h.position_inj]
  apply fixed_det_positions_card_le _ x.1 w D s t 0 16 256 hw (by linarith)
    (by norm_num; linarith)
  intro v hv
  obtain ⟨u,ht,rfl⟩ := mem_image.mp hv
  obtain ⟨hu,rfl,rfl⟩ := target_iff.mp ht
  refine ⟨?_,(h u hu).lo,(h u hu).hi⟩
  unfold D
  rw [labels_eq]
  exact (h u hu).det_eq

theorem fresh_mem (u : Step K J) (hu : u ∈ W) : fresh S u ∈ freshSpace S m.s :=
  Fintype.mem_piFinset.mpr fun i => (h u hu).mem i.1

theorem decomp (cost : Step K J → ℝ) :
    (∑ u ∈ W, cost u) =
      ∑ f ∈ freshSpace S m.s, ∑ c ∈ configs S W f, ∑ u ∈ targets S W f c, cost u := by
  rw [← sum_fiberwise_of_maps_to h.fresh_mem]
  apply sum_congr rfl
  intro f _
  exact (sum_fiberwise_of_maps_to (fun u (hu : u ∈ subrow S W f) =>
    (mem_image_of_mem (config S) hu : config S u ∈ configs S W f)) cost).symm

theorem active (hc : c ∈ configs S W f) (i : S) : c.2 i ∈ E := by
  obtain ⟨u,hu,_,rfl⟩ := config_iff.mp hc
  exact (h u hu).active i

theorem mem (hc : c ∈ configs S W f) (i : S) : c.2 i ∈ m.s i.1 := by
  obtain ⟨u,hu,_,rfl⟩ := config_iff.mp hc
  exact (h u hu).mem i.1

theorem new (hc : c ∈ configs S W f) (i : S) (j : Fin (J+1)) : c.2 i ≠ x.2 i.1 j := by
  obtain ⟨u,hu,_,rfl⟩ := config_iff.mp hc
  exact (h u hu).no_rep i.1 j

theorem key (hc : c ∈ configs S W f) (hz : m.lowerCap Z) (hi : S.Nonempty) :
    profile x.2 (⟨S.max' hi,S.max'_mem hi⟩ : S) c ∈ keySet x.2 (Z (S.max' hi)) := by
  obtain ⟨u,hu,_,rfl⟩ := config_iff.mp hc
  exact (h u hu).key hz hi

theorem near (hw : det x.1 w = 1) (hc : c ∈ configs S W f) (star : S)
    (hg : ¬ c.2 star ∣ fixedProduct x.2) :
    Nonempty (NearWitness (c.2 star) (fixedProduct x.2)
      (profile x.2 star c * ∏ i, f i : ℕ)
      (rootCoord s t x.1) (rootCoord s t w) (recordedLine a x.1 w (c.2 star))) := by
  obtain ⟨u,hu,rfl,rfl⟩ := config_iff.mp hc
  have r := h u hu
  exact actual_near (m.hp _ _ (r.mem star.1)) hg hw r.prim
    (r.hits star.1 star.2) (r.det_star star) r.lo r.hi
end Legal


end
end SmoothPred.V4.Actual

end


section
namespace SmoothPred.V4.Actual
open Finset Real SmoothPred.D2 SmoothPred.D5 SmoothPred.V5 SmoothPred.V2.Intrinsic
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox
open scoped BigOperators Classical
noncomputable section
variable {K J P d : ℕ} {m : MarkBox K}

variable {x : PhysicalState K J} {u : Step K J} {S : Finset (Fin K)} {E : Finset ℕ}
    {a : Draw P} {s t : ℝ} {w : Point} {W : Finset (Step K J)}
    {f : FreshArray S} {c : Config S (J+1)} {Z : Fin K → ℕ}

def owner (m : MarkBox K) (i : Fin K) (p : ℕ) :=
  if h : ∃ j, p ∈ m.s j then Classical.choose h else i

theorem owner_eq (hd : m.disjoint) (i : Fin K) {j : Fin K} {p : ℕ} (hp : p ∈ m.s j) :
    owner m i p = j := by
  have he : ∃ j, p ∈ m.s j := ⟨j,hp⟩
  rw [owner,dite_eq_left he]
  exact hd _ _ p (Classical.choose_spec he) hp

def pivot (hi : S.Nonempty) : S := ⟨S.max' hi,S.max'_mem hi⟩

theorem spacing_dist {T a b : ℕ} {L : Finset ℕ} {ρ Δ : ℝ}
    (hs : spaced L T ρ Δ) (ha : a ∈ L) (hb : b ∈ L) (hne : a ≠ b) :
    Δ ≤ dist (point T a ρ) (point T b ρ) := by
  rw [dist_eq_norm,point,point,← AddCircle.coe_sub,UnitAddCircle.norm_eq]
  push_cast
  exact hs _ ha _ hb hne _

set_option maxHeartbeats 800000 in
theorem Legal.pivot_inj {Δ : Fin K → ℝ} (h : Legal m d x E a s t S W)
    (hd : m.disjoint) (hl : slotListOK m.bands x.2)
    (hw : det x.1 w = 1) (hx : 1/16 ≤ rootCoord s t x.1)
    (hi : S.Nonempty) (hz : m.lowerCap Z) (hm : m.margin Δ)
    (hs : spaced (keySet x.2 (Z (S.max' hi))) (∏ i, f i)
      (rootCoord s t w/rootCoord s t x.1) (Δ (S.max' hi))) :
    Set.InjOn (fun c : Config S (J+1) => c.2 (pivot hi)) ↑(configs S W f) := by
  let star := pivot hi
  let v := owner m star
  let C := configs S W f
  let r := recordedLine a x.1 w
  let ρ := rootCoord s t w/rootCoord s t x.1
  have hprime : ∀ i j, (x.2 i j).Prime := fun i j => m.hp i _ ((hl i).2 j)
  have hown : ∀ i j, v (x.2 i j) = i := fun i j => owner_eq hd _ ((hl i).2 j)
  have hp : ∀ c ∈ C, ∀ i, (c.2 i).Prime := fun c hc i => m.hp _ _ (h.mem hc i)
  have ho : ∀ c ∈ C, ∀ i, v (c.2 i) = i.1 := fun c hc i => owner_eq hd _ (h.mem hc i)
  have hn : ∀ c ∈ C, ∀ (i : S) j, c.2 i ≠ x.2 i.1 j := fun _ hc => h.new hc
  apply pivot_inj_of_good_separation C (fun c => c.2 star) (profile x.2 star)
    (fun b => point (∏ i, f i) b ρ) (lineAnchor (fixedProduct x.2) ρ r)
    (fun p => (256:ℝ)/p) (Δ star/2)
  · intro c hc
    have hnd := original_reuse_not_dvd x.2 v hprime hown c.2 (hp c hc) (ho c hc) (hn c hc) star
    obtain ⟨n⟩ := h.near hw hc star hnd
    let : Fact (c.2 star).Prime := ⟨hp c hc star⟩
    have H := good_row_anchor_of_nondvd (fixedProduct x.2) (profile x.2 star c * ∏ i, f i : ℕ)
      n.h n.j (r (c.2 star)).1 (r (c.2 star)).2 (rootCoord s t x.1) (rootCoord s t w) n.tq
      n.det_eq (fun H => hnd (Int.natCast_dvd_natCast.mp H)) n.point_on_line
      hx n.t_nonneg n.t_le n.linear_height
    simpa only [point,lineAnchor,dite_eq_left (hp c hc star),Int.cast_natCast] using H
  · intro c hc c' hc' hne
    have h0 : 0 < (c.2 star:ℝ) := by exact_mod_cast (hp c hc star).pos
    have hδ : 0 < Δ star := lt_trans (by positivity) (hm star _ (h.mem hc star))
    exact (half_lt_self hδ).trans_le (spacing_dist hs (h.key hc hz hi) (h.key hc' hz hi) hne)
  · intro c hc
    have hh := hm star _ (h.mem hc star)
    have h0 : 0 < (c.2 star:ℝ) := by exact_mod_cast (hp c hc star).pos
    simp only [div_eq_mul_inv] at hh ⊢
    linarith [inv_pos.mpr h0]
  · exact original_profile_pivot_injective star x.2 v hprime hown (fun i => (hl i).1) C hp ho hn


end
end SmoothPred.V4.Actual

end


section
namespace SmoothPred.V4.Actual
open Finset Real SmoothPred.D2 SmoothPred.D5 SmoothPred.V5 SmoothPred.V2.Intrinsic
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox
open scoped BigOperators Classical
noncomputable section
variable {K J P d : ℕ} {m : MarkBox K}

variable {x : PhysicalState K J} {u : Step K J} {S : Finset (Fin K)} {E : Finset ℕ}
    {a : Draw P} {s t : ℝ} {w : Point} {W : Finset (Step K J)}
    {f : FreshArray S} {c : Config S (J+1)} {Z : Fin K → ℕ}

variable {μ : Fin K → ℕ → ℝ} {V Δ ε : Fin K → ℝ}

def rowFactor (V : Fin K → ℝ) (S : Finset (Fin K)) (u : Step K J) :=
  ((∏ i, (V i)⁻¹) * ∏ i ∈ univ \ S, ((incoming u i:ℝ)+1)⁻¹) / (((J+1)^K : ℕ):ℝ)

def classBound (J : ℕ) (V : Fin K → ℝ) (S : Finset (Fin K)) (R : ℕ) (δ : ℝ) :=
  (257:ℝ) * (∏ i ∈ S, (V i)⁻¹) *
    ((R:ℝ) / (((J+1)^K:ℕ):ℝ) + (R:ℝ)^S.card * δ)

theorem law_mass (hv : m.Law μ V) (i : Fin K) (p : ℕ) (hp : p ∈ m.s i) :
    ((p:ℝ)*V i)⁻¹ = μ i p := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast (m.hp i p hp).pos
  rw [mul_inv,← hv.density i p hp,inv_mul_cancel_left₀ hp'.ne']

theorem law_one (hv : m.Law μ V) (i : Fin K) :
    ∑ p ∈ m.s i, ((p:ℝ)*V i)⁻¹ = 1 :=
  (sum_congr rfl (fun p hp => law_mass hv i p hp)).trans (hv.prob i)

def fails (x : PhysicalState K J) (S : Finset (Fin K)) (Z : ℕ) (ρ Δ : ℝ)
    (f : FreshArray S) := ¬ spaced (keySet x.2 Z) (∏ i, f i) ρ Δ

theorem fails_eq (hv : m.Law μ V) (x : PhysicalState K J) (S : Finset (Fin K))
    (Z : ℕ) (ρ Δ : ℝ) :
    (∑ f ∈ (freshSpace S m.s).filter (fails x S Z ρ Δ), freshWeight S V f)
      = m.badMass μ x.2 S Z ρ Δ := by
  unfold badMass
  rw [show Sᶜ = univ \ S from rfl]
  refine sum_congr ?_ ?_
  · ext f
    simp only [mem_filter,fails,arrSpace,freshSpace]
  intro f hf
  exact prod_congr rfl fun i _ =>
    law_mass hv i.1 _ (Fintype.mem_piFinset.mp (mem_filter.mp hf).1 i)

set_option maxHeartbeats 1000000 in
theorem Legal.class_budget (h : Legal m d x E a s t S W)
    (hd : m.disjoint) (hl : slotListOK m.bands x.2)
    (hw : det x.1 w = 1) (hx : 1/16 ≤ rootCoord s t x.1)
    (hi : S.Nonempty) (hz : m.lowerCap Z) (hm : m.margin Δ)
    (hv : m.Law μ V)
    (hgood : m.badMass μ x.2 S (Z (S.max' hi)) (rootCoord s t w/rootCoord s t x.1)
      (Δ (S.max' hi)) ≤ ε (S.max' hi))
    (cost : Step K J → ℝ) (hcost : ∀ u ∈ W, cost u ≤ rowFactor V S u) :
    (∑ u ∈ W, cost u) ≤ classBound J V S E.card (ε (S.max' hi)) := by
  let star := S.max' hi
  let bad := fails x S (Z star) (rootCoord s t w/rootCoord s t x.1) (Δ star)
  rw [h.decomp cost]
  unfold classBound
  have hM := nonempty_class_product_budget S (pivot hi) (J+1) 257 (Nat.succ_pos _)
    m.s V hv.positive m.positive (law_one hv) E bad (ε star) (configs S W)
    (targets S W) (fun _ _ u => cost u) (fun _ _ _ hc i => h.active hc i)
    ((fails_eq hv x S (Z star) (rootCoord s t w/rootCoord s t x.1) (Δ star)).trans_le hgood)
    (fun f _ hn => h.pivot_inj hd hl hw hx hi hz hm (not_not.mp hn))
    (fun f _ c _ => h.target_bound hw hx f c)
    (by
      intro f _ c _ u hu
      obtain ⟨hu',rfl,rfl⟩ := target_iff.mp hu
      rw [labels_eq,Fintype.card_fin]
      exact hcost u hu')
  simpa only [Fintype.card_fin,Nat.cast_ofNat] using hM


end
end SmoothPred.V4.Actual

end


section
namespace SmoothPred.V4.Actual
open Finset Real SmoothPred.D2 SmoothPred.D5 SmoothPred.V5 SmoothPred.V2.Intrinsic
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox
open scoped BigOperators Classical
noncomputable section
variable {K J P d : ℕ} {m : MarkBox K}

variable {x : PhysicalState K J} {u : Step K J} {S : Finset (Fin K)} {E : Finset ℕ}
    {a : Draw P} {s t : ℝ} {w : Point} {W : Finset (Step K J)}
    {f : FreshArray S} {c : Config S (J+1)} {Z : Fin K → ℕ}

variable {μ : Fin K → ℕ → ℝ} {V : Fin K → ℝ}

def crudeBound (V : Fin K → ℝ) (S : Finset (Fin K)) (R : ℕ) :=
  (257:ℝ) * (∏ i ∈ S, (V i)⁻¹) * (R:ℝ)^S.card

set_option maxHeartbeats 800000 in
theorem Legal.crude_budget (h : Legal m d x E a s t S W)
    (hw : det x.1 w = 1) (hx : 1/16 ≤ rootCoord s t x.1)
    (hv : m.Law μ V)
    (cost : Step K J → ℝ) (hcost : ∀ u ∈ W, cost u ≤ rowFactor V S u) :
    (∑ u ∈ W, cost u) ≤ crudeBound V S E.card := by
  let M := (J+1)^K
  let B := ∏ i ∈ S, (V i)⁻¹
  have hM : 0 < (M:ℝ) := by unfold M; positivity
  have hB : 0 ≤ B := prod_nonneg fun i _ => inv_nonneg.mpr (hv.positive i).le
  have hn : ∑ f ∈ freshSpace S m.s, freshWeight S V f = 1 :=
    fresh_mass_normalized S m.s (fun i p => ((p:ℝ)*V i)⁻¹) (law_one hv)
  rw [h.decomp cost]
  calc
    _ ≤ ∑ f ∈ freshSpace S m.s, crudeBound V S E.card * freshWeight S V f := by
      apply sum_le_sum
      intro f hf
      let F := freshWeight S V f
      have hF : 0 ≤ F := prod_nonneg fun i _ => inv_nonneg.mpr
        (mul_nonneg (Nat.cast_nonneg _) (hv.positive i.1).le)
      have hc : (configs S W f).card ≤ M*E.card^S.card := by
        simpa only [Fintype.card_fin] using config_card_le S E (J+1) (configs S W f)
          (fun _ hc i => h.active hc i)
      calc
        _ ≤ ∑ _c ∈ configs S W f, 257 * (B/M * F) := by
          apply sum_le_sum
          intro c _
          calc
            _ ≤ ∑ _u ∈ targets S W f c, B/M * F := by
              apply sum_le_sum
              intro u hu
              obtain ⟨hu',h1,h2⟩ := target_iff.mp hu
              apply (hcost u hu').trans
              have hh := v1_factor_le_fresh_mass S V hv.positive f c.2 M (by unfold M; positivity)
                (fun i => m.positive i.1 _ (Fintype.mem_piFinset.mp hf i))
              rw [← h1,← h2,labels_eq] at hh
              unfold F
              rw [← h1]
              exact hh
            _ ≤ _ := by
              rw [sum_const,nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.target_bound hw hx f c)
                (by positivity)
        _ ≤ (M*E.card^S.card:ℕ) * (257 * (B/M * F)) := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)
        _ = _ := by
          push_cast
          change _ = 257 * B * (E.card:ℝ)^S.card * F
          field_simp
    _ = _ := by rw [← mul_sum,hn,mul_one]

theorem Legal.empty_budget (h : Legal m d x E a s t ∅ W)
    (hw : det x.1 w = 1) (hx : 1/16 ≤ rootCoord s t x.1)
    (hv : m.Law μ V)
    (cost : Step K J → ℝ) (hcost : ∀ u ∈ W, cost u ≤ rowFactor V ∅ u) :
    (∑ u ∈ W, cost u) ≤ 257 := by
  simpa [crudeBound] using h.crude_budget hw hx hv cost hcost


end
end SmoothPred.V4.Actual

end


section
namespace SmoothPred.V4.Actual
open Finset Real SmoothPred.D2 SmoothPred.D5 SmoothPred.V5 SmoothPred.V2.Intrinsic
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox
open scoped BigOperators Classical
noncomputable section
variable {K J P d : ℕ} {m : MarkBox K}

variable {x : PhysicalState K J} {u : Step K J} {S : Finset (Fin K)} {E : Finset ℕ}
    {a : Draw P} {s t : ℝ} {w : Point} {W : Finset (Step K J)}
    {f : FreshArray S} {c : Config S (J+1)} {Z : Fin K → ℕ}

open SmoothPred.V2.Count
variable {V : Fin K → ℝ} {q : ℕ} [NeZero q]

def entryScale (V : Fin K → ℝ) (J : ℕ) :=
  (∏ i, (V i)⁻¹) / (((J+1)^K:ℕ):ℝ)

omit [NeZero q] in
theorem entryScale_nn (hv : ∀ i, 0 < V i) (J : ℕ) : 0 ≤ entryScale V J :=
  div_nonneg (prod_nonneg fun i _ => inv_nonneg.mpr (hv i).le) (by positivity)

theorem model_atom (hv : ∀ i, 0 < V i) (hd : 0 < d)
    (hk : u.2 ∈ m.fullChoices J d P x u.1)
    (β U H s t ρ : ℝ) (b : ℤ) (ξ : ℕ → ℂ) (hξ : ∀ i, ‖ξ i‖ ≤ 1)
    (γ : DetOneRows (ZMod q)) :
    ‖modelEdgeValue V d β U H s t ρ b ξ γ x u.1 u.2‖ ≤ entryScale V J := by
  let op := decodeSlot (x,u.1,u.2)
  let D := op.sharedProd
  have hD : d ≤ D := (PhysicalWalk.mem_admissibleChoices.mp hk).2.2.2.2.2.1.1
  have hD' : 0 < (D:ℝ) := by exact_mod_cast hd.trans_le hD
  have hr : (d:ℝ)/D ≤ 1 := (div_le_one hD').mpr (Nat.cast_le.mpr hD)
  have hs : slotPrefactor V ((d:ℝ)/D) J = entryScale V J * ((d:ℝ)/D) := by
    unfold slotPrefactor entryScale
    rw [Fintype.card_fin,Nat.cast_pow,div_eq_mul_inv (∏ i, (V i)⁻¹),mul_comm _ (∏ i, (V i)⁻¹)]
  have hp := entryScale_nn hv J
  have hsp : 0 ≤ slotPrefactor V ((d:ℝ)/D) J := hs.symm ▸ mul_nonneg hp (by positivity)
  simp only [modelEdgeValue,SlotOp.edgeWeight,norm_mul,modularChar_norm,e_norm,norm_star,mul_one,
    Complex.norm_real,Real.norm_eq_abs]
  change |slotPrefactor V ((d:ℝ)/D) J| * ‖ξ op.newProd‖ * ‖ξ op.oldProd‖ ≤ _
  rw [abs_of_nonneg hsp,hs]
  exact (mul_le_of_le_one_right (by positivity) (hξ _)).trans
    ((mul_le_of_le_one_right (by positivity) (hξ _)).trans (mul_le_of_le_one_right hp hr))

omit [NeZero q] in
theorem scaled_cost (hv : ∀ i, 0 < V i) {r a : ℝ} (hr : 0 ≤ r)
    (ha : a ≤ entryScale V J)
    (hc : r ≤ ∏ i ∈ univ \ S, ((incoming u i:ℝ)+1)⁻¹) :
    a*r ≤ rowFactor V S u := by
  apply (mul_le_mul ha hc hr (entryScale_nn hv J)).trans
  unfold entryScale rowFactor
  rw [div_mul_eq_mul_div]


end
end SmoothPred.V4.Actual

end


section
open Finset
open scoped BigOperators Classical Matrix Matrix.Norms.L2Operator
noncomputable section

namespace SmoothPred.V4.Register
open SmoothPred.V3 SmoothPred.V5

variable {n : ℕ}
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def unitEntry (i j : Fin n) (w : ℂ) : Mat n := fun a b =>
  if a=i ∧ b=j then w else 0



def constLift (a : Fin n) : Mat n := fun i j =>
  if j=a then constantCoordinate n i else 0

theorem unitEntry_fixed (a : Fin n) : unitEntry a a 1 = fixedCoordinate a := rfl

theorem constantCoordinate_norm (i : Fin n) :
    ‖constantCoordinate n i‖=(Real.sqrt (n:ℝ))⁻¹ := by
  unfold constantCoordinate
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]

theorem constantCoordinate_star (i : Fin n) : star (constantCoordinate n i)=constantCoordinate n i := by
  simp [constantCoordinate]

theorem constantCoordinate_self (hn : 0<n) (i : Fin n) :
    constantCoordinate n i * star (constantCoordinate n i)=(n:ℂ)⁻¹ :=
  (meanProjector_eq_outer n i i).symm

theorem constLift_output (a : Fin n) :
    constLift a * (constLift a)ᴴ = meanProjector n := by
  ext i j
  rw [meanProjector_eq_outer]
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,constLift]
  rw [sum_eq_single a]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

theorem constLift_input (a b : Fin n) :
    (constLift a)ᴴ * constLift b = unitEntry a b 1 := by
  have hn : 0<n := Nat.zero_lt_of_lt a.isLt
  ext i j
  by_cases hi:i=a <;> by_cases hj:j=b
  · subst i
    subst j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,constLift,ite_true,
      unitEntry,true_and,constantCoordinate_star]
    have hp (k : Fin n) : constantCoordinate n k*constantCoordinate n k=(n:ℂ)⁻¹ := by
      simpa only [constantCoordinate_star] using constantCoordinate_self hn k
    simp only [hp, sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')
  · simp [hi,hj,Matrix.mul_apply,Matrix.conjTranspose_apply,constLift,unitEntry]
  · simp [hi,hj,Matrix.mul_apply,Matrix.conjTranspose_apply,constLift,unitEntry]
  · simp [hi,hj,Matrix.mul_apply,Matrix.conjTranspose_apply,constLift,unitEntry]

theorem fixed_idempotent (a : Fin n) : fixedCoordinate a*fixedCoordinate a=fixedCoordinate a := by
  ext i j
  by_cases hi:i=a <;> by_cases hj:j=a
  · subst i
    subst j
    simp [Matrix.mul_apply,fixedCoordinate,Finset.sum_ite_eq]
  · simp [Matrix.mul_apply,fixedCoordinate,hj]
  · simp [Matrix.mul_apply,fixedCoordinate,hi]
  · simp [Matrix.mul_apply,fixedCoordinate,hi]

theorem fixed_hermitian (a : Fin n) : (fixedCoordinate a)ᴴ=fixedCoordinate a := by
  ext i j
  simp [Matrix.conjTranspose_apply,fixedCoordinate,and_comm]


theorem held_constant_overlap (a b : Fin n) :
    (fixedCoordinate a)ᴴ * constLift b = unitEntry a b (constantCoordinate n a) := by
  rw [fixed_hermitian]
  ext i j
  by_cases hi:i=a <;> by_cases hj:j=b
  · subst i
    subst j
    simp [Matrix.mul_apply,fixedCoordinate,constLift,unitEntry]
  · simp [Matrix.mul_apply,fixedCoordinate,constLift,unitEntry,hj]
  · simp [Matrix.mul_apply,fixedCoordinate,constLift,unitEntry,hi]
  · simp [Matrix.mul_apply,fixedCoordinate,constLift,unitEntry,hi]

theorem centered_constant_orthogonal (a : Fin n) :
    centeredProjector n * constLift a=0 := by
  have hn : 0<n := Nat.zero_lt_of_lt a.isLt
  have hp : meanProjector n * constLift a=constLift a := by
    rw [←constLift_output a,mul_assoc,constLift_input,unitEntry_fixed]
    ext i j
    by_cases hj : j=a
    · subst j
      simp [Matrix.mul_apply,constLift,fixedCoordinate]
    · simp [Matrix.mul_apply,constLift,fixedCoordinate,hj]
  rw [centeredProjector,sub_mul,one_mul,hp,sub_self]

theorem projection_contracts {Q : Mat n}
    (hH : Qᴴ=Q) (hI : Q*Q=Q) : ‖Q‖≤1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self Q
  rw [hH,hI] at h
  nlinarith [norm_nonneg Q]

theorem constLift_contracts (a : Fin n) : ‖constLift a‖≤1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (constLift a)
  rw [constLift_input,unitEntry_fixed] at h
  have hp := projection_contracts (fixed_hermitian a) (fixed_idempotent a)
  nlinarith [norm_nonneg (constLift a)]



inductive FrameMode (n : ℕ)
  | held (p : Fin n)
  | constant (representative : Fin n)
  | centered

def frameLift (n : ℕ) (m : FrameMode n) : Mat n :=
  match m with
  | .held p => fixedCoordinate p
  | .constant a => constLift a
  | .centered => centeredProjector n

theorem frameLift_contracts (hn : 0<n) (m : FrameMode n) :
    ‖frameLift n m‖≤1 := by
  cases m with
  | held a => exact projection_contracts (fixed_hermitian a) (fixed_idempotent a)
  | constant a => exact constLift_contracts a
  | centered => exact projection_contracts (centeredProjector_conjTranspose n) (centeredProjector_mul_centered n hn)





end SmoothPred.V4.Register
end

end


section
open Finset
open scoped BigOperators Classical Matrix Matrix.Norms.L2Operator
noncomputable section

namespace SmoothPred.V4.Register
open SmoothPred.V3 SmoothPred.V5

variable {n : ℕ}

def frameSupport (n : ℕ) (m : FrameMode n) : Mat n :=
  match m with
  | .held p => fixedCoordinate p
  | .constant a => fixedCoordinate a
  | .centered => centeredProjector n

theorem frameSupport_input (hn : 0<n) (m : FrameMode n) :
    (frameLift n m)ᴴ * frameLift n m=frameSupport n m := by
  cases m with
  | held p => simpa only [frameLift,frameSupport,fixed_hermitian] using fixed_idempotent p
  | constant a => simpa only [frameLift,frameSupport,unitEntry_fixed] using constLift_input a a
  | centered => simpa only [frameLift,frameSupport,centeredProjector_conjTranspose] using
      centeredProjector_mul_centered n hn

theorem frameSupport_hermitian (m : FrameMode n) : (frameSupport n m)ᴴ=frameSupport n m := by
  cases m
  · exact fixed_hermitian _
  · exact fixed_hermitian _
  · exact centeredProjector_conjTranspose n

theorem frameSupport_idempotent (hn : 0<n) (m : FrameMode n) :
    frameSupport n m*frameSupport n m=frameSupport n m := by
  cases m
  · exact fixed_idempotent _
  · exact fixed_idempotent _
  · exact centeredProjector_mul_centered n hn

theorem frameSupport_contracts (hn : 0<n) (m : FrameMode n) : ‖frameSupport n m‖≤1 :=
  projection_contracts (frameSupport_hermitian m) (frameSupport_idempotent hn m)



def frameMiddle (n : ℕ) (m l : FrameMode n) : Mat n :=
  match m,l with
  | .held a,.held b => if a=b then fixedCoordinate a else 0
  | .held a,.constant b => unitEntry a b (constantCoordinate n a)
  | .constant a,.held b => unitEntry a b (constantCoordinate n b)
  | .constant a,.constant b => unitEntry a b 1
  | .held a,.centered => fixedCoordinate a
  | .centered,.held a => fixedCoordinate a
  | .centered,.centered => 1
  | .constant _,.centered => 0
  | .centered,.constant _ => 0

theorem unitEntry_adjoint (a b : Fin n) (w : ℂ) :
    (unitEntry a b w)ᴴ=unitEntry b a (star w) := by
  ext i j
  simp [Matrix.conjTranspose_apply,unitEntry,and_comm,apply_ite star]

theorem fixed_mul_unitEntry (a b : Fin n) (w : ℂ) :
    fixedCoordinate a*unitEntry a b w=unitEntry a b w := by
  ext i j
  by_cases hi:i=a <;> by_cases hj:j=b
  · subst i
    subst j
    simp [Matrix.mul_apply,fixedCoordinate,unitEntry]
  · simp [Matrix.mul_apply,unitEntry,hj]
  · simp [Matrix.mul_apply,fixedCoordinate,unitEntry,hi]
  · simp [Matrix.mul_apply,fixedCoordinate,unitEntry,hi]

theorem unitEntry_mul_fixed (a b : Fin n) (w : ℂ) :
    unitEntry a b w*fixedCoordinate b=unitEntry a b w := by
  have h := congrArg Matrix.conjTranspose (fixed_mul_unitEntry b a (star w))
  simpa only [Matrix.conjTranspose_mul,fixed_hermitian,unitEntry_adjoint,star_star] using h

theorem constant_held_overlap (a b : Fin n) :
    (constLift a)ᴴ * fixedCoordinate b=unitEntry a b (constantCoordinate n b) := by
  have h := congrArg Matrix.conjTranspose (held_constant_overlap b a)
  simpa only [fixed_hermitian,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    unitEntry_adjoint,constantCoordinate_star] using h

theorem constant_centered_orthogonal (a : Fin n) :
    (constLift a)ᴴ*centeredProjector n=0 := by
  have h := congrArg Matrix.conjTranspose (centered_constant_orthogonal a)
  simpa only [Matrix.conjTranspose_mul,centeredProjector_conjTranspose,Matrix.conjTranspose_zero] using h

theorem fixed_const_mul (a b : Fin n) :
    fixedCoordinate a * constLift b = unitEntry a b (constantCoordinate n a) := by
  simpa only [fixed_hermitian] using held_constant_overlap a b

theorem fixed_overlap (a b : Fin n) :
    fixedCoordinate a*fixedCoordinate b =
      fixedCoordinate a*(if a=b then fixedCoordinate a else 0)*fixedCoordinate b := by
  by_cases h:a=b
  · subst b
    simp [fixed_idempotent]
  · rw [ite_eq_right h,mul_zero,zero_mul]
    ext i j
    simp only [Matrix.mul_apply,Matrix.zero_apply]
    apply sum_eq_zero
    intro k _
    by_cases ha:k=a
    · have hb : k≠b := by simpa [ha] using h
      simp [fixedCoordinate,hb]
    · simp [fixedCoordinate,ha]

theorem frame_overlap (m l : FrameMode n) :
    (frameLift n m)ᴴ * frameLift n l =
      frameSupport n m * frameMiddle n m l * frameSupport n l := by
  cases m <;> cases l
  all_goals simp only [frameLift,frameMiddle,frameSupport,fixed_hermitian,
    fixed_const_mul,constant_held_overlap,constLift_input,centeredProjector_conjTranspose,
    centered_constant_orthogonal,constant_centered_orthogonal,fixed_idempotent,
    fixed_mul_unitEntry,unitEntry_mul_fixed,mul_zero,zero_mul,mul_one]
  · apply fixed_overlap
  · rw [mul_assoc,fixed_idempotent]

def middleAmplitude (n : ℕ) (m l : FrameMode n) : ℝ :=
  match m,l with
  | .held _,.constant _ => (Real.sqrt (n:ℝ))⁻¹
  | .constant _,.held _ => (Real.sqrt (n:ℝ))⁻¹
  | _,_ => 1

theorem norm_middle_entry (m l : FrameMode n) (i j : Fin n) :
    ‖frameMiddle n m l i j‖ ≤ middleAmplitude n m l := by
  have hA : 0≤(Real.sqrt (n:ℝ))⁻¹ := by positivity
  cases m <;> cases l <;>
    simp only [frameMiddle,middleAmplitude,Matrix.one_apply,Matrix.zero_apply,
      fixedCoordinate,unitEntry] <;>
    (try split) <;> (try split) <;> simp [fixedCoordinate,hA,constantCoordinate_norm,norm_one,norm_zero]
  split <;> simp



def middleTarget (m l : FrameMode n) (i : Fin n) : Fin n :=
  match l with
  | .held b => b
  | .constant b => b
  | .centered => match m with
    | .held a => a
    | _ => i

theorem middle_target_of_nonzero (m l : FrameMode n) (i j : Fin n)
    (h : frameMiddle n m l i j ≠ 0) : j=middleTarget m l i := by
  cases m <;> cases l <;>
    simp only [frameMiddle,middleTarget,Matrix.one_apply,Matrix.zero_apply,
      fixedCoordinate,unitEntry] at * <;>
    (try split_ifs at h) <;> simp_all [fixedCoordinate]




end SmoothPred.V4.Register
end

end
