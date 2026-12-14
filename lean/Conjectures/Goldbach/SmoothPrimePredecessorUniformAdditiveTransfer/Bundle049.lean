import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle021
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle047
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle048

section
namespace SmoothPred.L5Box.Branch
open Finset Filter Real SmoothPred.D2 SmoothPred.D3 SmoothPred.D5 SmoothPred.D6
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox
open SmoothPred.CResidual.C4
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {K J : ℕ} (m : Branch K)
theorem edgeCode_height {d P : ℕ} {good : PhysicalState K J → Prop}
    {c : EdgeCode K J} (hc : c ∈ m.badEdgeCodes J d P good) :
    |(c.2.2:ℝ)| ≤ (m.b.H d:ℝ) := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp hc
  have h := (mem_choices.mp (mem_filter.mp (m.mem_badEdges.mp he).2.2.2).1).2
  have hh := h.2.2.2.2
  have ht := hh.2.2.trans (Nat.mul_le_mul_right _ hh.1.2.le)
  change |((crossV e.1.1 e.2.1.1:ℤ):ℝ)| ≤ _
  rw [← Int.cast_abs,← Int.natCast_natAbs]
  exact_mod_cast ht.trans_eq (by unfold SignedBox.H;ring)

theorem edgeCover_grid {d P Q : ℕ} (hd : 0 < d) (hQ : 0 < Q)
    (hQH : 32*m.b.H d ≤ Q) {good : PhysicalState K J → Prop}
    (cells : SourceList K J → Finset ℕ)
    (hcover : ∀ e ∈ m.badEdges J d P good, ∃ i ∈ cells e.1.2,
      angleOf (edgeRoot e) ∈ Set.Icc ((i:ℝ)/Q) (((i:ℝ)+1)/Q))
    {c : EdgeCode K J} (hc : c ∈ m.badEdgeCodes J d P good) :
    ∀ e ∈ m.badEdgeFibre J d P good c, ∃ i ∈ edgeCells Q cells c,
      angleOf (edgeRoot e) ∈ Set.Icc ((i:ℝ)/Q) (((i:ℝ)+1)/Q) := by
  intro e he
  obtain ⟨he',hcode⟩ := mem_filter.mp he
  obtain ⟨i,hi,hangle⟩ := hcover e he'
  have hi' : i ∈ cells c.1.src := by rw [← hcode,code_src]; exact hi
  have hQ0 : (0:ℝ) < Q := by exact_mod_cast hQ
  have hQH' : 32*(m.b.H d:ℝ) ≤ Q := by exact_mod_cast hQH
  have hdiff : |(i:ℝ)/Q-angleOf (edgeRoot e)| ≤ 1/(Q:ℝ) := by
    rw [abs_of_nonpos (sub_nonpos.mpr hangle.1),neg_sub]
    have hh := hangle.2
    change angleOf (edgeRoot e) ≤ ((i:ℝ)+1)/(Q:ℝ) at hh
    rw [add_div] at hh
    linarith
  have ht : |edgeTau ((i:ℝ)/Q) c.2 - edgeTau (angleOf (edgeRoot e)) c.2| ≤ (1:ℝ)/32 := by
    unfold edgeTau
    rw [show ((c.2.1:ℝ)+(i:ℝ)/Q*(c.2.2:ℝ)) -
        ((c.2.1:ℝ)+angleOf (edgeRoot e)*(c.2.2:ℝ)) =
        ((i:ℝ)/Q-angleOf (edgeRoot e))*(c.2.2:ℝ) by ring, abs_mul]
    refine (mul_le_mul hdiff (m.edgeCode_height hc) (abs_nonneg _) (by positivity)).trans ?_
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 32)).2
    rw [one_div_mul_eq_div,mul_comm _ (32:ℝ), ← mul_div_assoc,div_le_iff₀ hQ0,one_mul]
    exact hQH'
  have hτ := m.edge_tau_range hd he
  change (1:ℝ)/16 ≤ edgeTau (angleOf (edgeRoot e)) c.2 ∧
    edgeTau (angleOf (edgeRoot e)) c.2 ≤ 16 at hτ
  exact ⟨i,mem_filter.mpr ⟨hi',by constructor <;> linarith
    [(abs_le.mp ht).1,(abs_le.mp ht).2,hτ.1,hτ.2]⟩,hangle⟩

theorem edge_grid_wedge {d P Q : ℕ} (hd : 0 < d) (hQ : 0 < Q)
    (hQH : 32*m.b.H d ≤ Q) (hUV : m.car.U d ≤ (m.car.N+1)/2)
    {good : PhysicalState K J → Prop} (cells : SourceList K J → Finset ℕ)
    (hcells : ∀ l, cells l ⊆ range Q)
    (hcover : ∀ e ∈ m.badEdges J d P good, ∃ i ∈ cells e.1.2,
      angleOf (edgeRoot e) ∈ Set.Icc ((i:ℝ)/Q) (((i:ℝ)+1)/Q))
    {c : EdgeCode K J} (hc : c ∈ m.badEdgeCodes J d P good) :
    let S : ℝ := (∏ p ∈ edgeTags c.1, p : ℕ)
    ((m.badEdgeFibre J d P good c).card:ℝ)/((m.car.U d:ℝ)*(((m.car.N+1)/2:ℕ):ℝ)) ≤
      16*(16^2*((edgeCells Q cells c).card:ℝ)/(Q:ℝ)/S +
        ((edgeCells Q cells c).card:ℝ)*(3*16/(m.car.U d:ℝ)+2*S/(m.car.U d:ℝ)^2)) := by
  have hQ0 : (0:ℝ) < Q := by exact_mod_cast hQ
  let I := edgeCells Q cells c
  let lo (i:ℕ) : ℝ := (i:ℝ)/Q
  let hi (i:ℕ) : ℝ := ((i:ℝ)+1)/Q
  have hab (i : ℕ) (hi' : i ∈ I) : 0 ≤ lo i ∧ lo i ≤ hi i ∧ hi i ≤ 1 := by
    have h : i < Q := mem_range.mp (hcells c.1.src (mem_filter.mp hi').1)
    unfold lo hi
    refine ⟨by positivity,div_le_div_of_nonneg_right (by linarith) hQ0.le,?_⟩
    apply (div_le_iff₀ hQ0).2
    rw [one_mul]
    exact_mod_cast Nat.succ_le_of_lt h
  have hw := m.bad_edge_fibre_wedge hd hUV hc I lo hi hab
    (m.edgeCover_grid hd hQ hQH cells hcover hc)
  have he : (∑ i ∈ I, (hi i-lo i)) = (I.card:ℝ)/Q := by
    have hh (i:ℕ) : hi i-lo i = (1:ℝ)/Q := by unfold hi lo; ring
    simp_rw [hh,sum_const,nsmul_eq_mul]
    ring
  dsimp only at hw ⊢
  rw [he] at hw
  convert hw using 1 <;> ring

theorem edge_grid_column_card {d P Q : ℕ} (hd : 0 < d)
    {good : PhysicalState K J → Prop} (cells : SourceList K J → Finset ℕ)
    (op : SlotOp (Fin K) J ℕ) (i : ℕ) :
    ((edgeCodesAt (m.badEdgeCodes J d P good) op).filter
      (fun c => i ∈ edgeCells Q cells c)).card ≤ 18 := by
  let S := (edgeCodesAt (m.badEdgeCodes J d P good) op).filter
    (fun c => i ∈ edgeCells Q cells c)
  let δ : ℤ := detMode m.mode op
  let q : ℝ := (i:ℝ)/Q
  let a : ℤ := ⌈(1:ℝ)/32-q*(δ:ℝ)⌉
  have hdata (c : EdgeCode K J) (hc : c ∈ S) :
      c.1 = op ∧ c.2.2 = δ ∧ (1:ℝ)/32 ≤ (c.2.1:ℝ)+q*(δ:ℝ) ∧
        (c.2.1:ℝ)+q*(δ:ℝ) ≤ 17 := by
    obtain ⟨hc,hi⟩ := mem_filter.mp hc
    obtain ⟨hc,hop⟩ := mem_filter.mp hc
    have hτ := (mem_filter.mp hi).2
    obtain ⟨e,he,hcode⟩ := mem_image.mp hc
    have hδ : c.2.2 = δ := by
      rw [← hcode] at hop ⊢
      rw [m.code_second_coord hd he, hop]
    change (1:ℝ)/32 ≤ (c.2.1:ℝ)+q*(c.2.2:ℝ) ∧
      (c.2.1:ℝ)+q*(c.2.2:ℝ) ≤ 17 at hτ
    rw [hδ] at hτ
    exact ⟨hop,hδ,hτ⟩
  have hm : Set.MapsTo (fun c : EdgeCode K J => c.2.1) ↑S ↑(Icc a (a+17)) := by
    intro c hc
    obtain ⟨_,_,hl,hh⟩ := hdata c hc
    have ha : ((1:ℝ)/32-q*(δ:ℝ)) ≤ (a:ℝ) := Int.le_ceil _
    apply mem_Icc.mpr
    refine ⟨Int.ceil_le.mpr (by linarith),?_⟩
    have hh' : (c.2.1:ℝ) ≤ (a:ℝ)+17 := by linarith
    exact_mod_cast hh'
  have hinj : Set.InjOn (fun c : EdgeCode K J => c.2.1) ↑S := by
    intro c hc c' hc' h
    obtain ⟨h1,h2,_,_⟩ := hdata c hc
    obtain ⟨h1',h2',_,_⟩ := hdata c' hc'
    exact Prod.ext (h1.trans h1'.symm) (Prod.ext h (h2.trans h2'.symm))
  change S.card ≤ 18
  exact (card_le_card_of_injOn _ hm hinj).trans (by rw [Int.card_Icc]; omega)

theorem edge_grid_sum_cards {d P Q : ℕ} (hd : 0 < d)
    {good : PhysicalState K J → Prop} (cells : SourceList K J → Finset ℕ)
    (op : SlotOp (Fin K) J ℕ) :
    (∑ c ∈ edgeCodesAt (m.badEdgeCodes J d P good) op, (edgeCells Q cells c).card) ≤
      18*(cells op.src).card := by
  let T := edgeCodesAt (m.badEdgeCodes J d P good) op
  have he (c : EdgeCode K J) (hc : c ∈ T) :
      (edgeCells Q cells c).card =
        ∑ i ∈ cells op.src, if i ∈ edgeCells Q cells c then 1 else 0 := by
    have h : edgeCells Q cells c ⊆ cells op.src := by
      have hop : c.1 = op := (mem_filter.mp hc).2
      rw [edgeCells,hop]
      exact filter_subset _ _
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr h]
    simp
  change (∑ c ∈ T, _) ≤ _
  conv_lhs => apply sum_congr rfl he
  rw [sum_comm]
  calc
    _ ≤ ∑ _i ∈ cells op.src, (18:ℕ) := by
      refine sum_le_sum fun i _ => ?_
      rw [← sum_filter]
      simpa using m.edge_grid_column_card hd (P:=P) (good:=good) cells op i
    _ = _ := by simp [nsmul_eq_mul, mul_comm]


end
end SmoothPred.L5Box.Branch

end


section
namespace SmoothPred.L5Box.Branch
open Finset Filter Real SmoothPred.D2 SmoothPred.D3 SmoothPred.D5 SmoothPred.D6
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox
open SmoothPred.CResidual.C4
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {K J : ℕ} (m : Branch K)
theorem edgeTagProd_le_pow {d P : ℕ} (hP : ∀ i p, p ∈ m.car.s i → p ≤ P)
    {good : PhysicalState K J → Prop} (hdis : m.car.disjoint)
    {c : EdgeCode K J} (hc : c ∈ m.badEdgeCodes J d P good) :
    edgeTagProd c.1 ≤ (P+1)^(K*(J+2)) := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp hc
  let op := (edgeCode e).1
  have hv := m.edgeValid he
  have h := (op.valid_iff_src m.car.bands).mp hv
  change edgeTagProd op ≤ _
  rw [m.car.edgeTagProd_eq_mul hdis hv]
  have hp (i : Fin K) (j : Fin (J+1)) : op.src i j ≤ P+1 := (hP i _ ((h i).2.1 j)).trans (Nat.le_succ P)
  have hn (i : Fin K) : op.new i ≤ P+1 := (hP i _ ((h i).2.2.1)).trans (Nat.le_succ P)
  have h1 : op.srcProd ≤ (P+1)^(K*(J+1)) := by
    unfold SlotOp.srcProd
    calc
      _ ≤ ∏ _i : Fin K, ∏ _j : Fin (J+1), (P+1) :=
        prod_le_prod (fun i _ => prod_le_prod (fun j _ => hp i j))
      _ = _ := by
        simp only [prod_const,card_univ,Fintype.card_fin,← pow_mul]
        rw [mul_comm (J+1) K]
  have h2 : op.newProd ≤ (P+1)^K := by
    unfold SlotOp.newProd
    calc
      _ ≤ ∏ _i : Fin K, (P+1) := prod_le_prod (fun i _ => hn i)
      _ = _ := by simp
  exact (Nat.mul_le_mul h1 h2).trans_eq (by rw [← pow_add]; congr 1)

theorem edgeCode_first_bound {d P : ℕ} (hd : 0 < d) {good : PhysicalState K J → Prop}
    {c : EdgeCode K J} (hc : c ∈ m.badEdgeCodes J d P good) :
    |c.2.1| ≤ (m.b.H d:ℤ)+16 := by
  obtain ⟨e,he,hcode⟩ := mem_image.mp hc
  have hf : e ∈ m.badEdgeFibre J d P good c := mem_filter.mpr ⟨he,hcode⟩
  have hτ := m.edge_tau_range hd hf
  have ha : 0 ≤ angleOf (edgeRoot e) ∧ angleOf (edgeRoot e) ≤ 1 := m.first_fraction_bounds hd he
  have hH := m.edgeCode_height hc
  have hm :
      |angleOf (edgeRoot e)*(c.2.2:ℝ)| ≤ (m.b.H d:ℝ) := by
    rw [abs_mul,abs_of_nonneg ha.1]
    exact (mul_le_mul ha.2 hH (abs_nonneg _) (by positivity)).trans_eq (one_mul _)
  have hreal : |(c.2.1:ℝ)| ≤ (m.b.H d:ℝ)+16 := by
    rw [abs_le]
    constructor <;> linarith only [hτ.1,hτ.2,(abs_le.mp hm).1,(abs_le.mp hm).2]
  rw [← Int.cast_abs] at hreal
  exact_mod_cast hreal

theorem edgeCode_count_cap {d P : ℕ} (hd : 0 < d) (hP : ∀ i p, p ∈ m.car.s i → p ≤ P)
    {good : PhysicalState K J → Prop} :
    (m.badEdgeCodes J d P good).card ≤
      (J+1)^K * (P+1)^(K*(J+2)) * (2*m.b.H d+33) := by
  let S := m.badEdgeCodes J d P good
  let s (_ : Fin K) := range (P+1)
  let L := Icc (-(m.b.H d:ℤ)-16) ((m.b.H d:ℤ)+16)
  let T := (univ : Finset (Fin K → Fin (J+1))) ×ˢ
    (allPads s (J+1) ×ˢ (Fintype.piFinset s ×ˢ L))
  let f (c : EdgeCode K J) :=
    (c.1.pick,c.1.src,c.1.new,c.2.1)
  have hdata (c : EdgeCode K J) (hc : c ∈ S) :
      (∀ i j, c.1.src i j ≤ P) ∧ (∀ i, c.1.new i ≤ P) ∧
        c.2.2 = detMode m.mode c.1 := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp hc
    have h := ((edgeCode e).1.valid_iff_src m.car.bands).mp (m.edgeValid he)
    exact ⟨fun i j => hP i _ ((h i).2.1 j), fun i => hP i _ ((h i).2.2.1),
      m.code_second_coord hd he⟩
  have hm : Set.MapsTo f ↑S ↑T := by
    intro c hc
    obtain ⟨hs,hn,_⟩ := hdata c hc
    refine mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨?_,mem_product.mpr ⟨?_,?_⟩⟩⟩
    · exact Fintype.mem_piFinset.mpr (fun i => Fintype.mem_piFinset.mpr
        (fun j => mem_range.mpr (Nat.lt_succ_of_le (hs i j))))
    · exact Fintype.mem_piFinset.mpr (fun i => mem_range.mpr (Nat.lt_succ_of_le (hn i)))
    · have hp := abs_le.mp (m.edgeCode_first_bound hd hc)
      exact mem_Icc.mpr ⟨by linarith [hp.1],hp.2⟩
  have hi : Set.InjOn f ↑S := by
    intro c hc e he hf
    obtain ⟨_,_,hc2⟩ := hdata c hc
    obtain ⟨_,_,he2⟩ := hdata e he
    have h1 : SlotOp.srcEquiv c.1 = SlotOp.srcEquiv e.1 := by
      change (c.1.pick,c.1.src,c.1.new) = (e.1.pick,e.1.src,e.1.new)
      exact congrArg (fun t => (t.1,t.2.1,t.2.2.1)) hf
    have hop := SlotOp.srcEquiv.injective h1
    exact Prod.ext hop (Prod.ext (congrArg (fun t => t.2.2.2) hf) (by rw [hc2,he2,hop]))
  have hL : L.card = 2*m.b.H d+33 := by
    unfold L
    rw [Int.card_Icc]
    omega
  have hT : T.card = (J+1)^K*(P+1)^(K*(J+2))*(2*m.b.H d+33) := by
    unfold T
    simp only [card_product,card_univ,Fintype.card_fun,Fintype.card_fin,hL]
    unfold allPads s
    simp only [Fintype.card_piFinset,card_range,prod_const,card_univ,Fintype.card_fin]
    rw [← pow_mul]
    have hx : (J+1)*K+K = K*(J+2) := by ring
    have he : (P+1)^((J+1)*K)*(P+1)^K = (P+1)^(K*(J+2)) := by rw [← pow_add,hx]
    rw [← mul_assoc ((P+1)^((J+1)*K)),he]
    ring
  exact (card_le_card_of_injOn f hm hi).trans_eq hT

theorem firstMultiplier_actual_cap {d P W : ℕ} (hP : ∀ i p, p ∈ m.car.s i → p ≤ P)
    {u : PhysicalState K J} (hu : u ∈ m.complete J d) :
    ∀ a ∈ firstMultipliers u.2 W, a ≤ W*(P+1)^(K*J) := by
  intro a ha
  obtain ⟨⟨l,pick⟩,ha',rfl⟩ := mem_image.mp (mem_filter.mp ha).1
  have hl := (mem_Icc.mp (mem_product.mp ha').1).2
  have h := (m.geometry hu).2.2.2.1
  have hk : sharedKey u.2 pick ≤ (P+1)^(K*J) := by
    unfold sharedKey SlotOp.sharedProd SlotOp.ofSrc
    calc
      _ ≤ ∏ _i : Fin K, ∏ _j : Fin J, (P+1) :=
        prod_le_prod (fun i _ => prod_le_prod (fun j _ =>
          (hP i _ (h i ((pick i).succAbove j))).trans (Nat.le_succ P)))
      _ = _ := by simp only [prod_const,card_univ,Fintype.card_fin,← pow_mul]; rw [mul_comm J K]
  exact Nat.mul_le_mul hl hk

private theorem actual_edge_grid_point {d P Q : ℕ} (hd : 0 < d) (hQ : 0 < Q)
    {good : PhysicalState K J → Prop} {e : Directed K J} (he : e ∈ m.badEdges J d P good) :
    ∃ i ∈ range Q, angleOf (edgeRoot e) ∈ gridCell Q i ∧
      ((edgeComplement e.1.1).1:ℝ)/(e.1.1.1:ℝ) ∈ gridCell Q i := by
  have hcan := m.source_canonical hd he
  have hρ0 := (m.first_fraction_bounds hd he).1
  let ρ := angleOf (edgeRoot e)
  let i := ⌊(Q:ℝ)*ρ⌋₊
  have hn := (m.root_range hd he).1
  have hcast {z : ℤ} (hz : 0 ≤ z) : (z.natAbs:ℝ) = (z:ℝ) := by
    simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z:ℝ)) (Int.natAbs_of_nonneg hz)
  have hρ : ρ = ((edgeComplement e.1.1).1:ℝ)/(e.1.1.1:ℝ) := by
    change ((edgeComplement e.1.1).1.natAbs:ℝ)/(e.1.1.1.natAbs:ℝ) = _
    rw [hcast hn.1,hcast hn.2.1]
  have hp : 0 < e.1.1.1 := hcan.2.1.trans_lt hcan.2.2
  have hp' : (0:ℝ) < e.1.1.1 := by exact_mod_cast hp
  have hρ1 : ρ < 1 := by
    rw [hρ,div_lt_one hp']
    exact_mod_cast hcan.2.2
  have hQ0 : (0:ℝ) < Q := by exact_mod_cast hQ
  have hQρ : 0 ≤ (Q:ℝ)*ρ := mul_nonneg hQ0.le hρ0
  have hi : i ∈ range Q := mem_range.mpr ((Nat.floor_lt hQρ).2
    (by simpa only [mul_one] using mul_lt_mul_of_pos_left hρ1 hQ0))
  have hmem : ρ ∈ gridCell Q i := by
    change (i:ℝ)/Q ≤ ρ ∧ ρ ≤ ((i:ℝ)+1)/Q
    exact ⟨(div_le_iff₀ hQ0).2 (by simpa only [mul_comm ρ] using Nat.floor_le hQρ),
      (le_div_iff₀ hQ0).2 (by simpa only [mul_comm ρ] using (Nat.lt_floor_add_one ((Q:ℝ)*ρ)).le)⟩
  exact ⟨i,hi,hmem,hρ ▸ hmem⟩

theorem actual_v1_grid_cover {d P Q : ℕ} (hd : 0 < d) (hQ : 0 < Q)
    (hP : ∀ i p, p ∈ m.car.s i → p ≤ P)
    (μ : Fin K → ℕ → ℝ) (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ) :
    ∀ e ∈ m.badEdges J d P (m.car.v1LocalGate μ Z Δ ε),
      ∃ i ∈ m.car.v1Cells P Q μ Z Δ ε e.1.2,
        angleOf (edgeRoot e) ∈ Set.Icc ((i:ℝ)/Q) (((i:ℝ)+1)/Q) := by
  intro e he
  obtain ⟨i,hi,hρ,hρ'⟩ := m.actual_edge_grid_point hd hQ he
  have hcan := m.source_canonical hd he
  have hp : 0 < e.1.1.1 := hcan.2.1.trans_lt hcan.2.2
  have hu := (m.mem_badEdges.mp he).1
  have hz i j := hP i _ ((m.geometry hu).2.2.2.1 i j)
  refine ⟨i,?_ ,hρ⟩
  unfold v1Cells
  rw [ite_eq_left hz,mem_union]
  have hh := (m.mem_badEdges.mp he).2.1
  unfold v1LocalGate at hh
  rcases not_and_or.mp hh with hbad|hbad
  · exact Or.inl (firstGrid_mem m.car.v1Width_pos hbad hcan.1 hp (m.firstMultiplier_actual_cap hP hu) hi hρ')
  · exact Or.inr (badGrid_mem hbad hcan.1 hp hi hρ')


end
end SmoothPred.L5Box.Branch

end


section
namespace SmoothPred.L5Box.Branch
open Finset Filter Real SmoothPred.D2 SmoothPred.D3 SmoothPred.D5 SmoothPred.D6
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox
open SmoothPred.CResidual.C4
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {K J : ℕ} (m : Branch K)
theorem normalized_edge_grid_mass {d P Q : ℕ} (hd : 0 < d) (hQ : 0 < Q)
    {good : PhysicalState K J → Prop} (hdis : m.car.disjoint)
    (cells : SourceList K J → Finset ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (hsmall : ∀ l, ((cells l).card:ℝ)/(Q:ℝ) ≤ ε)
    (V : Fin K → ℝ) (hV : ∀ i, 0 ≤ V i)
    (hn : ∀ i, ∑ p ∈ m.car.s i, (V i)⁻¹ / (p:ℝ) = 1) :
    (∑ c ∈ m.badEdgeCodes J d P good,
      (edgeRawMass J V/(edgeTagProd c.1:ℝ))*((edgeCells Q cells c).card:ℝ)/(Q:ℝ)) ≤ 18*ε := by
  let S := m.badEdgeCodes J d P good
  let T := S.image Prod.fst
  let f (op : SlotOp (Fin K) J ℕ) := edgeRawMass J V/(edgeTagProd op:ℝ)
  let W (c : EdgeCode K J) := ((edgeCells Q cells c).card:ℝ)/(Q:ℝ)
  have hf (op) : 0 ≤ f op := by unfold f edgeRawMass; positivity
  have hQ0 : (0:ℝ) < Q := by exact_mod_cast hQ
  have hg (c : EdgeCode K J) (hc : c ∈ S) : c.1 ∈ T := mem_image.mpr ⟨c,hc,rfl⟩
  have hv (op : SlotOp (Fin K) J ℕ) (ho : op ∈ T) : op.Valid m.car.bands := by
    obtain ⟨c,hc,rfl⟩ := mem_image.mp ho
    obtain ⟨e,he,rfl⟩ := mem_image.mp hc
    exact m.edgeValid he
  have hterm (op : SlotOp (Fin K) J ℕ) :
      (∑ c ∈ edgeCodesAt S op, f c.1 * W c) ≤ (18*ε)*f op := by
    have he : (∑ c ∈ edgeCodesAt S op, f c.1 * W c) =
        f op * (∑ c ∈ edgeCodesAt S op, W c) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro c hc
      rw [(mem_filter.mp hc).2]
    rw [he,mul_comm (18*ε)]
    apply mul_le_mul_of_nonneg_left _ (hf op)
    unfold W
    rw [← sum_div]
    have h := m.edge_grid_sum_cards hd (P:=P) (good:=good) (Q:=Q) cells op
    have h' : (∑ c ∈ edgeCodesAt S op, ((edgeCells Q cells c).card:ℝ)) ≤
        18*((cells op.src).card:ℝ) := by exact_mod_cast h
    exact (div_le_div_of_nonneg_right h' hQ0.le).trans
      (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (hsmall _) (by norm_num))
  have he : (∑ c ∈ S, f c.1 * ((edgeCells Q cells c).card:ℝ)/(Q:ℝ)) =
      ∑ c ∈ S, f c.1 * W c := by
    exact sum_congr rfl fun c _ => (mul_div_assoc _ _ _)
  change (∑ c ∈ S, f c.1 * ((edgeCells Q cells c).card:ℝ)/(Q:ℝ)) ≤ _
  rw [he,← sum_fiberwise_of_maps_to hg]
  refine (sum_le_sum (fun op _ => hterm op)).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (m.car.normalized_ops_mass T hdis hv V hV hn) (by positivity)).trans_eq
    (mul_one _)

theorem fullPair_trimmed_grid_budget {d P Q Smax : ℕ} (hd : 0 < d) (hQ : 0 < Q)
    (hP : ∀ i p, p ∈ m.car.s i → p ≤ P)
    (hQH : 32*m.b.H d ≤ Q) (hUV : m.car.U d ≤ (m.car.N+1)/2)
    {good : PhysicalState K J → Prop} (hdis : m.car.disjoint)
    (cells : SourceList K J → Finset ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (hcells : ∀ l, cells l ⊆ range Q) (hsmall : ∀ l, ((cells l).card:ℝ)/(Q:ℝ) ≤ ε)
    (hcover : ∀ e ∈ m.badEdges J d P good, ∃ i ∈ cells e.1.2,
      angleOf (edgeRoot e) ∈ Set.Icc ((i:ℝ)/Q) (((i:ℝ)+1)/Q))
    (hmax : ∀ c ∈ m.badEdgeCodes J d P good, edgeTagProd c.1 ≤ Smax)
    (V : Fin K → ℝ) (hV : ∀ i, 0 ≤ V i)
    (hn : ∀ i, ∑ p ∈ m.car.s i, (V i)⁻¹ / (p:ℝ) = 1)
    : edgeRawMass J V * ((m.badEdges J d P good).card:ℝ) ≤
      ((m.car.U d:ℝ)*(((m.car.N+1)/2:ℕ):ℝ)) * 16 *
        (4608*ε + badEdgeGridError J V (m.badEdgeCodes J d P good).card Q (m.car.U d) Smax) := by
  let U := m.car.U d
  let W : ℝ := ((U:ℕ):ℝ)*(((m.car.N+1)/2:ℕ):ℝ)
  let C := m.badEdgeCodes J d P good
  let r := edgeRawMass J V
  let E : ℝ := 48/(U:ℝ)+2*(Smax:ℝ)/(U:ℝ)^2
  have hU : (0:ℝ) < U := by exact_mod_cast m.car.hU hd
  have hN : 0 < ((m.car.N+1)/2:ℕ) := by have := m.car.hN; omega
  have hW : 0 < W := by unfold W; positivity
  have hQ0 : (0:ℝ) < Q := by exact_mod_cast hQ
  have hr : 0 ≤ r := by unfold r edgeRawMass; positivity
  have hE : 0 ≤ E := by unfold E; positivity
  have hcount (c : EdgeCode K J) (hc : c ∈ C) :
      (m.badEdgeFibre J d P good c).card ≤ W*16*(
        16^2*((edgeCells Q cells c).card:ℝ)/(Q:ℝ)/(edgeTagProd c.1:ℝ) +
        ((Q:ℝ)*E)) := by
    have h := m.edge_grid_wedge hd hQ hQH hUV cells hcells hcover hc
    change ((m.badEdgeFibre J d P good c).card:ℝ)/W ≤
      16*(16^2*((edgeCells Q cells c).card:ℝ)/(Q:ℝ)/(edgeTagProd c.1:ℝ) +
        ((edgeCells Q cells c).card:ℝ)*(3*16/(U:ℝ)+2*(edgeTagProd c.1:ℝ)/(U:ℝ)^2)) at h
    have hcell : ((edgeCells Q cells c).card:ℝ) ≤ Q := by
      exact_mod_cast (card_le_card ((filter_subset _ _).trans (hcells c.1.src))).trans_eq
        (card_range Q)
    have hpos : 0 ≤ 3*16/(U:ℝ)+2*(edgeTagProd c.1:ℝ)/(U:ℝ)^2 := by positivity
    have hE' : 3*16/(U:ℝ)+2*(edgeTagProd c.1:ℝ)/(U:ℝ)^2 ≤ E := by
      unfold E
      refine add_le_add (by norm_num) (div_le_div_of_nonneg_right ?_ (by positivity))
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hmax c hc) (by norm_num)
    have h' := h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul hcell hE' hpos hQ0.le)) (by norm_num : (0:ℝ) ≤ 16))
    exact ((div_le_iff₀ hW).1 h').trans_eq (by ring)
  have hsum : r*(∑ c ∈ C, ((m.badEdgeFibre J d P good c).card:ℝ)) ≤
      W*16*(4608*ε+badEdgeGridError J V C.card Q U Smax) := by
    rw [mul_sum]
    have heq : (∑ c ∈ C, r*(W*16*(16^2*((edgeCells Q cells c).card:ℝ)/(Q:ℝ)/
        (edgeTagProd c.1:ℝ)+(Q:ℝ)*E))) =
        W*16*(256*(∑ c ∈ C, (r/(edgeTagProd c.1:ℝ))*((edgeCells Q cells c).card:ℝ)/(Q:ℝ))+
          badEdgeGridError J V C.card Q U Smax) := by
      change _ = W*16*(256*(∑ c ∈ C, (r/(edgeTagProd c.1:ℝ))*((edgeCells Q cells c).card:ℝ)/(Q:ℝ))+
        r*(C.card:ℝ)*(Q:ℝ)*E)
      have hconst : r*(C.card:ℝ)*(Q:ℝ)*E = ∑ _c ∈ C, r*(Q:ℝ)*E := by
        rw [sum_const,nsmul_eq_mul]
        ring
      rw [hconst,mul_sum,← sum_add_distrib,mul_sum]
      apply sum_congr rfl
      intro c hc
      ring
    have hmain := m.normalized_edge_grid_mass (P:=P) (good:=good) hd hQ hdis cells hε hsmall V hV hn
    refine (sum_le_sum (fun c hc => mul_le_mul_of_nonneg_left (hcount c hc) hr)).trans ?_
    rw [heq]
    apply mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by positivity)
    exact (mul_le_mul_of_nonneg_left hmain (show (0:ℝ) ≤ 256 by norm_num)).trans_eq (by ring)

  have hc : ∑ c ∈ C, (m.badEdgeFibre J d P good c).card = (m.badEdges J d P good).card := by
    let T := m.badEdges J d P good
    have hS (e : Directed K J) (he : e ∈ T) : edgeCode e ∈ C := mem_image.mpr ⟨e,he,rfl⟩
    simpa [badEdgeFibre,T] using
      (sum_fiberwise_of_maps_to hS (fun _ => (1:ℕ)))
  rw [← hc,Nat.cast_sum]
  exact hsum

end
end SmoothPred.L5Box.Branch

end


section
namespace SmoothPred.L5Box.Branch
open Finset Filter Real SmoothPred.D2 SmoothPred.D3 SmoothPred.D5 SmoothPred.D6
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox
open SmoothPred.CResidual.C4
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {K J : ℕ} (m : Branch K)
theorem v1LocalGate_pair_bound {d P Q : ℕ} (hd : 0 < d) (hQ : 0 < Q)
    (hP : ∀ i p, p ∈ m.car.s i → p ≤ P)
    (hQH : 32*m.b.H d ≤ Q) (hUV : m.car.U d ≤ (m.car.N+1)/2) (hdis : m.car.disjoint)
    (hB : 32 ≤ m.car.B) (hcap : (m.car.v1Cap J P:ℝ) ≤ 2*m.car.v1Width*Q)
    (μ : Fin K → ℕ → ℝ) (V : Fin K → ℝ) (hl : Law m.car μ V)
    (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ)
    (hΔ : ∀ i, 0 < Δ i) (hΔsmall : ∀ i, Δ i ≤ 1/4) (hε : ∀ i, 0 < ε i)
    (hm : ∀ (l : SourceList K J), (∀ i j, l i j ≤ P) →
      ∀ (I : Finset (Fin K)), ∀ hi : I.Nonempty,
      ∀ a ∈ keySet l (Z (I.max' hi)), ∀ t ∈ m.car.arrSpace Iᶜ,
        (a:ℝ)*(↑(∏ i, t i : ℕ):ℝ) ≤ Δ (I.max' hi)*Q)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hcost : ∀ i, (↑((J+1)^K*Z i:ℕ):ℝ)^2*(10*Δ i*Q)/ε i ≤ B)
    : edgeRawMass J V * ((m.badEdges J d P (m.car.v1LocalGate μ Z Δ ε)).card:ℝ) ≤
      ((m.car.U d:ℝ)*(((m.car.N+1)/2:ℕ):ℝ)) * 16 *
        (4608*(20*(J+1:ℝ)^K*(m.car.B:ℝ)^(-(1:ℝ)/2)+(2:ℝ)^K*B/Q) +
          badEdgeGridError J V (edgeCodeCap K J P (m.b.H d)) Q (m.car.U d) ((P+1)^(K*(J+2)))) := by
  let good : PhysicalState K J → Prop := m.car.v1LocalGate μ Z Δ ε
  let cells (l : SourceList K J) := m.car.v1Cells P Q μ Z Δ ε l
  have hsmall := Law.v1Cells_small m.car hQ hB hcap hl Z Δ ε hΔ hΔsmall hε hm hB0 hcost
  have hV := fun i => (hl.positive i).le
  have hn := Law.actual_density_sum m.car hl
  refine (m.fullPair_trimmed_grid_budget hd hQ hP hQH hUV (good:=good) hdis cells
    (by positivity) (fun l => m.car.v1Cells_subset P Q μ Z Δ ε l) hsmall
    (m.actual_v1_grid_cover hd hQ hP μ Z Δ ε) (fun _ hc => m.edgeTagProd_le_pow hP hdis hc)
    V hV hn).trans ?_
  apply mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
  have h := m.edgeCode_count_cap (good:=good) hd hP
  unfold badEdgeGridError edgeCodeCap
  have h1 : 0 ≤ edgeRawMass J V := by unfold edgeRawMass; positivity
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast h) h1) (by positivity))
    (by positivity)


end
end SmoothPred.L5Box.Branch

end


section
namespace SmoothPred.L5Box.Branch
open Finset Filter Real SmoothPred.D2 SmoothPred.D3 SmoothPred.D5 SmoothPred.D6
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox
open SmoothPred.CResidual.C4
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {K J : ℕ} (m : Branch K)
variable {K : ℕ} {C c E δ : ℝ}




theorem eventually_v1_actual_delete (hC : 0 ≤ C) (hc : 0 < c) (hδ : 0 < δ)
    (hE : 0 ≤ E) (K : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (m : Branch K) (d P : ℕ)
      (μ : Fin K → ℕ → ℝ) (V : Fin K → ℝ) (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ),
      0 < d → m.car.disjoint → (∀ i p, p ∈ m.car.s i → p ≤ P) →
      (P:ℝ) ≤ exp (L^((1:ℝ)/5)) →
      (m.b.H d:ℝ) ≤ exp (C*L^((21:ℝ)/100)) →
      exp (c*L^((1:ℝ)/10)) ≤ (m.car.B:ℝ) →
      exp (δ*L) ≤ (m.car.U d:ℝ) → m.car.U d ≤ (m.car.N+1)/2 →
      Law m.car μ V → (∏ i,(V i)⁻¹) ≤ exp C → SpacingData 1 L Z Δ ε →
      edgeRawMass (marks 1 L) V * ((m.badEdges (marks 1 L) d P (m.car.v1LocalGate μ Z Δ ε)).card:ℝ)
        ≤ m.car.volume d * L^(-E) := by
  have hE' : 0 ≤ E+3 := by linarith
  filter_upwards [eventually_edge_sizes (θ:=1) (by norm_num) hC K,
    eventually_v1_grid_cap hC K, eventually_bad_ratio (θ:=1) (by norm_num) hE' K,
    eventually_v1_first_budget hc hE' K,
    exp_absorb (by norm_num : (0:ℝ)<1) (by positivity : 0<δ/2)
      (by norm_num : (0:ℝ)≤0) hE' 100,
    shrink_power (C := 5) (show (1:ℝ)/2 < 1 by norm_num) (show 0 < δ/2 by positivity),
    (tendsto_rpow_atTop (show (0:ℝ)<1/10 by norm_num)).eventually_ge_atTop (log 40000),
    eventually_ge_atTop (1536:ℝ)] with L hs hcap hsecond hfirst herr hsmall hs' hL
  intro m d P μ V Z Δ ε hd hdis hBand hP hH hB hU hUV hLaw hTotal hSpace
  let J := marks 1 L
  let Q := gridSize 1 L
  have hLp : 0 < L := by linarith
  obtain ⟨hq,hq',hq''⟩ := grid_size 1 L hLp
  obtain ⟨hh,hh',hj,hr,hp',ht'⟩ := hs P (m.b.H d) V hP (by simpa only [mul_one] using hH)
    hLaw.positive hTotal
  have hCapa := hcap m.car d P hd ((show (m.car.H d:ℝ) ≤ (m.b.H d:ℝ) by
    exact_mod_cast (show 2*d*m.b.B ≤ 16*d*m.b.B from Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (by decide)))).trans hH) hp'
  obtain ⟨s,hsc⟩ := hSpace.scales
  have hΔ (i) : 0 < Δ i := by rw [(hsc i).2.2.2.1]; positivity
  have hε (i) : 0 < ε i := by rw [(hsc i).2.2.2.2]; positivity
  have hΔ' (i) : Δ i ≤ 1/4 := by
    rw [(hsc i).2.2.2.1,exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num)]
    have he : (40000:ℝ) ≤ exp (s i) :=
      (log_le_iff_le_exp (by norm_num)).mp (hs'.trans (hsc i).1)
    linarith
  have hr' : 0 ≤ badRatio K J 1 L := by unfold badRatio; positivity
  obtain ⟨h32,hfirst'⟩ := hfirst m.car.B hB
  have hPair := m.v1LocalGate_pair_bound (J := J) hd hq hBand hh hUV hdis h32 hCapa
    μ V hLaw Z Δ ε hΔ hΔ' hε (hSpace.key_cap hBand hLp ht' hq' hp')
    (mul_nonneg hr' (Nat.cast_nonneg Q)) (hSpace.cost hLp J Q)
  rw [rpow_one] at hsmall
  rw [rpow_one,rpow_zero,mul_one] at herr
  have hErr := (edge_error_bound (by positivity) hU hh' hj hr hp' hq'' hsmall).trans herr
  have hz : (0:ℝ) < Q := Nat.cast_pos.mpr hq
  have hSec : 4608*((2:ℝ)^K*(badRatio K J 1 L*Q)/Q) ≤ L^(-(E+3)) := by
    rw [← mul_assoc,mul_div_cancel_right₀ _ hz.ne']
    exact hsecond
  have hCut : 4608*(20*(J+1:ℝ)^K*(m.car.B:ℝ)^(-(1:ℝ)/2)+
      (2:ℝ)^K*(badRatio K J 1 L*Q)/Q) ≤ 2*L^(-(E+3)) := by
    dsimp only [J] at *
    linarith only [hSec,hfirst']
  apply hPair.trans
  apply (mul_le_mul_of_nonneg_left (add_le_add hCut hErr) (by positivity)).trans
  change m.car.volume d * _ * _ ≤ _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by unfold MarkBox.volume; positivity)
  calc
    _ = 48*L^(-(E+3)) := by ring
    _ ≤ L^3*L^(-(E+3)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact le_trans (by linarith : 48 ≤ L) (le_self_pow₀ (by linarith) (by decide))
    _ = _ := by
      rw [← rpow_natCast,← rpow_add hLp]
      push_cast
      ring_nf

end
end SmoothPred.L5Box.Branch

end


section
namespace SmoothPred.L5Box.Branch
open Finset Real Filter L5 CResidual CResidual.C5 L5Kernel C4Cyclic TransitionMarkFibre D2 D5 D6
open SmoothPred.CResidual.C4 SmoothPred.TransitionMarkFibre.MarkBox SmoothPred.V4.Actual
open scoped Classical ComplexConjugate Topology
noncomputable section
variable {K J Y d P R : ℕ} {m : Branch K} {L E F C A Q G : ℝ}
def shifts (b : SignedBox K) := Icc (-(8*(b.B:ℤ))) (8*(b.B:ℤ))
def modes (b : SignedBox K) := insert (none : Option ℤ) ((shifts b).image some)
def rate (b : SignedBox K) (a : Option ℤ) := if a=none then (1:ℝ) else 4*b.D^3/b.B
def swap (m : Branch K) (a : Option ℤ) : Branch K := ⟨m.b,m.hb,m.hn,a⟩

theorem rate_nn {b : SignedBox K} (hD : 0 ≤ b.D) (a : Option ℤ) : 0 ≤ rate b a := by
  unfold rate;split <;> positivity

theorem rate_total {b : SignedBox K} (hD : 0 ≤ b.D) :
    (∑ a ∈ modes b, rate b a) ≤ 1 + 68*b.D^3 := by
  have hB := b.hB
  have h : (none : Option ℤ) ∉ (shifts b).image some := by simp
  rw [modes,sum_insert h,sum_image ((Option.some_injective ℤ).injOn)]
  simp only [rate,reduceCtorEq,if_true,if_false,sum_const,nsmul_eq_mul]
  have hcard : ((shifts b).card:ℝ) ≤ 17*b.B := by
    have : (shifts b).card ≤ 17*b.B := by unfold shifts;rw [Int.card_Icc];omega
    exact_mod_cast this
  apply add_le_add le_rfl
  apply (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 4*b.D^3/b.B)).trans
  have hp : 0 < (b.B:ℝ) := by positivity
  exact le_of_eq (by field_simp;ring)

theorem mode_eq {b : SignedBox K} {x y : PhysicalState K J} {k : PhysicalChoice K J}
    (hd : 0 < d) (hk : k ∈ choices b J d P x y) :
    let e := decodeSlot (x,y,k)
    let r := crossV x.1 y.1 / (e.sharedProd:ℤ)
    r ∈ shifts b ∧ crossV x.1 y.1 = (e.sharedProd:ℤ)*r := by
  intro e r
  have h := (mem_choices.mp hk).2.2.2.2.2
  have hd' : 0 < e.sharedProd := hd.trans_le h.1.1
  have he : crossV x.1 y.1 = (e.sharedProd:ℤ)*r := (Int.mul_ediv_cancel' h.2.1).symm
  have hs : (crossV x.1 y.1).natAbs ≤ e.sharedProd * (8*b.B) := h.2.2
  rw [he,Int.natAbs_mul,Int.natAbs_natCast] at hs
  have hr := Nat.le_of_mul_le_mul_left hs hd'
  exact ⟨mem_Icc.mpr (by omega),he⟩

def inc (a : Option ℤ) (x y : PhysicalState K J) (k : PhysicalChoice K J) : ℝ :=
  if crossV x.1 y.1 = detMode a (decodeSlot (x,y,k)) then 1 else 0

theorem inc_nn (a : Option ℤ) (x y : PhysicalState K J) (k : PhysicalChoice K J) :
    0 ≤ inc a x y k := by unfold inc;split <;> norm_num

theorem mode_bound {b : SignedBox K} {x y : PhysicalState K J} {k : PhysicalChoice K J}
    (hv : ∀ i, 1/4 ≤ bandV b.s i) (hD : 0 ≤ b.D)
    (hd : 0 < d) (hk : k ∈ choices b J d P x y) :
    ‖edgeFactor (bandV b.s) b.B b.D d (x,y,k)‖ ≤
      |slotPrefactor (bandV b.s) (1:ℝ) J| *
        ∑ a ∈ modes b, rate b a * inc a x y k := by
  let e := decodeSlot (x,y,k)
  let r := crossV x.1 y.1 / (e.sharedProd:ℤ)
  obtain ⟨hr,he⟩ := mode_eq hd hk
  have hcommon : ‖commonFactor b d x y k‖ ≤ |slotPrefactor (bandV b.s) (1:ℝ) J| := by
    refine (common_bound hv hd hk).trans ?_
    apply le_trans _ (le_abs_self _)
    unfold slotPrefactor entryScale
    rw [Fintype.card_fin,Nat.cast_pow,mul_one,div_eq_mul_inv,mul_comm]
  have hp : 0 < (b.B:ℝ) := by exact_mod_cast b.hB
  have h : (none : Option ℤ) ∉ (shifts b).image some := by simp
  rw [actual_split,modes,sum_insert h,mul_add]
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · unfold exactWeight
    dsimp only
    split
    · rename_i hyes
      have hm : inc none x y k = 1 := by
        apply ite_eq_left
        change crossV x.1 y.1 = (e.sharedProd:ℤ)*((e.oldProd:ℤ)-e.newProd)
        rw [← show r = (e.oldProd:ℤ)-e.newProd from hyes]
        exact he
      simpa [hm,rate] using hcommon
    · rw [mul_zero,norm_zero]
      exact mul_nonneg (abs_nonneg _) (mul_nonneg (rate_nn hD _) (inc_nn _ _ _ _))
  · have hm : inc (some r) x y k = 1 := ite_eq_left he
    have hs := single_le_sum (f:=fun a => rate b a * inc a x y k)
      (fun a _ => mul_nonneg (rate_nn hD a) (inc_nn _ _ _ _))
      (mem_image_of_mem some (show r ∈ shifts b from hr))
    rw [hm,mul_one] at hs
    unfold compWeight
    rw [norm_mul]
    exact mul_le_mul hcommon ((comparison_bound hp hD _ _ _).trans hs)
      (norm_nonneg _) (abs_nonneg _)

end
end SmoothPred.L5Box.Branch

end


section
namespace SmoothPred.L5Box.Branch
open Finset Real Filter L5 CResidual CResidual.C5 L5Kernel C4Cyclic TransitionMarkFibre D2 D5 D6
open SmoothPred.CResidual.C4 SmoothPred.TransitionMarkFibre.MarkBox SmoothPred.V4.Actual
open scoped Classical ComplexConjugate Topology
noncomputable section
variable {K J Y d P R : ℕ} {m : Branch K} {L E F C A Q G : ℝ}
theorem card_mode (m : Branch K) (d P : ℕ) (good : PhysicalState K J → Prop)
    (a : Option ℤ) :
    (∑ x ∈ m.badSource J d good, ∑ y ∈ m.complete J d,
      ∑ k ∈ choices m.b J d P x y, inc a x y k) =
      (((m.swap a).badEdges J d P good).card:ℝ) := by
  rw [badEdges,card_sigma,Nat.cast_sum]
  apply sum_congr rfl
  intro x hx
  rw [card_sigma,Nat.cast_sum]
  apply sum_congr rfl
  intro y hy
  unfold inc
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rfl

theorem mat_charge (m : Branch K) {d P : ℕ}
    (hd : 0 < d) (hD : 0 ≤ m.b.D)
    (hP : ∀ i p, p ∈ m.b.s i → p ≤ P) (hv : ∀ i, 1/4 ≤ bandV m.b.s i)
    (good : PhysicalState K J → Prop) :
    ∑ x ∈ m.badSource J d good, ∑ y ∈ m.complete J d, ‖m.b.mat J d x y‖ ≤
      |slotPrefactor (bandV m.b.s) (1:ℝ) J| *
      ∑ a ∈ modes m.b, rate m.b a * (((m.swap a).badEdges J d P good).card:ℝ) := by
  let f := fun x y (k : PhysicalChoice K J) => ∑ a ∈ modes m.b, rate m.b a*inc a x y k
  let A := |slotPrefactor (bandV m.b.s) (1:ℝ) J|
  have hxy (x y : PhysicalState K J) :
      ‖m.b.mat J d x y‖ ≤ A * ∑ k ∈ choices m.b J d P x y, f x y k := by
    apply (norm_sum_le _ _).trans
    rw [mul_sum]
    have hh := options_subset m.b hP x y (J:=J) (d:=d)
    refine (sum_le_sum_of_subset_of_nonneg hh (fun _ _ _ => norm_nonneg
      (edgeFactor (bandV m.b.s) m.b.B m.b.D d (x,y,_)))).trans ?_
    exact sum_le_sum fun k hk => mode_bound hv hD hd hk
  refine (sum_le_sum (fun x _ => sum_le_sum (fun y _ => hxy x y))).trans_eq ?_
  simp_rw [← mul_sum]
  apply congrArg (fun z : ℝ => A*z)
  unfold f
  simp_rw [show ∀ a : Option ℤ, (((m.swap a).badEdges J d P good).card:ℝ) =
    ∑ x ∈ m.badSource J d good, ∑ y ∈ m.complete J d,
      ∑ k ∈ choices m.b J d P x y, inc a x y k from fun a => (card_mode m d P good a).symm]
  simp_rw [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]

theorem mat_charge_final (m : Branch K) {d P : ℕ}
    (hd : 0 < d) (hD : 0 ≤ m.b.D)
    (hP : ∀ i p, p ∈ m.b.s i → p ≤ P) (hv : ∀ i, 1/4 ≤ bandV m.b.s i)
    (good : PhysicalState K J → Prop) {X : ℝ} (hX : 0 ≤ X)
    (hbound : ∀ a, edgeRawMass J (bandV m.b.s) * (((m.swap a).badEdges J d P good).card:ℝ) ≤ X) :
    |statePrefactor (bandV m.b.s) J| *
      (∑ x ∈ m.badSource J d good, ∑ y ∈ m.complete J d, ‖m.b.mat J d x y‖) ≤
      (1+68*m.b.D^3)*X := by
  apply (mul_le_mul_of_nonneg_left (mat_charge m hd hD hP hv good) (abs_nonneg _)).trans
  rw [← mul_assoc]
  change edgeRawMass J (bandV m.b.s)*_ ≤ _
  rw [mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (rate_total hD) hX)
  rw [sum_mul]
  refine sum_le_sum fun a _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hbound a) (rate_nn hD a)

end
end SmoothPred.L5Box.Branch

end


section
namespace SmoothPred.L5Box.Branch
open Finset Filter Real SmoothPred.D2 SmoothPred.D3 SmoothPred.D5 SmoothPred.D6
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox
open SmoothPred.CResidual.C4
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {K J : ℕ} (m : Branch K)
private theorem union_sum_nonneg {α : Type*} [DecidableEq α] (S T : Finset α)
    (f : α → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i ∈ S ∪ T, f i) ≤ (∑ i ∈ S, f i)+(∑ i ∈ T, f i) := by
  have he : S ∪ T = S ∪ (T \ S) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  rw [he, sum_union disjoint_sdiff]
  exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg sdiff_subset fun i _ _ => hf i)





def cutPair (b : SignedBox K) (d : ℕ) (c r : ℕ → ℂ) (good : PhysicalState K J → Prop) :=
  let S := (b.states J d).filter good
  D7.wpair S (fun _ => statePrefactor (bandV b.s) J) (fun u => b.endpoint J d c r u.1)
    (D7.applyKernel S (b.mat J d) (fun u => b.endpoint J d c r u.1))

theorem cut_pair (m : Branch K) (d : ℕ) (c r : ℕ → ℂ) (good : PhysicalState K J → Prop)
    {F : ℝ} (hf : ∀ p, ‖m.b.endpoint J d c r p‖ ≤ F) :
    ‖m.b.slicePair J d c r - cutPair m.b d c r good‖ ≤
      2*F^2*(|statePrefactor (bandV m.b.s) J| *
      (∑ x ∈ m.badSource J d good, ∑ y ∈ m.complete J d, ‖m.b.mat J d x y‖)) := by
  let V := bandV m.b.s
  let g := fun u : PhysicalState K J => m.b.endpoint J d c r u.1
  let S := m.complete J d
  let T := S.filter good
  let B := m.badSource J d good
  let z (u v : PhysicalState K J) :=
    ((statePrefactor V J:ℝ):ℂ)*star (g u)*
      (m.b.mat J d u v*g v)
  let f (q : PhysicalState K J × PhysicalState K J) := ‖z q.1 q.2‖
  have hsym (u v) : ‖z u v‖ = ‖z v u‖ := by
    unfold z
    simp only [norm_mul,norm_star,Complex.norm_real]
    rw [m.b.mat_star J d u v, norm_star]
    ring
  have hsub : T ×ˢ T ⊆ S ×ˢ S := product_subset_product (filter_subset _ _) (filter_subset _ _)
  have hcover : (S×ˢS) \ (T×ˢT) ⊆ (B×ˢS) ∪ (S×ˢB) := by
    intro p hp
    obtain ⟨⟨hu,hv⟩,hn⟩ := And.imp_left mem_product.mp (mem_sdiff.mp hp)
    have hh : ¬ (good p.1 ∧ good p.2) := by
      rintro ⟨h1,h2⟩
      exact hn (mem_product.mpr ⟨mem_filter.mpr ⟨hu,h1⟩,mem_filter.mpr ⟨hv,h2⟩⟩)
    rcases not_and_or.mp hh with hh|hh
    · exact mem_union.mpr (Or.inl (mem_product.mpr ⟨mem_filter.mpr ⟨hu,hh⟩,hv⟩))
    · exact mem_union.mpr (Or.inr (mem_product.mpr ⟨hu,mem_filter.mpr ⟨hv,hh⟩⟩))
  have hswap : (∑ q ∈ S×ˢB, f q) = ∑ q ∈ B×ˢS, f q := by
    rw [sum_product,sum_product,sum_comm]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => hsym v u
  rw [m.b.position_pair,cutPair]
  unfold D7.wpair D7.applyKernel
  conv_lhs => simp only [mul_sum]
  rw [← sum_product',← sum_product']
  change ‖(∑ q ∈ S×ˢS, z q.1 q.2)-(∑ q ∈ T×ˢT, z q.1 q.2)‖ ≤ _
  rw [← sum_sdiff_eq_sub hsub]
  refine (norm_sum_le _ _).trans ?_
  change (∑ q ∈ (S×ˢS) \ (T×ˢT), f q) ≤ _
  refine (sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => norm_nonneg _)).trans ?_
  refine (union_sum_nonneg _ _ f (fun _ => norm_nonneg _)).trans ?_

  rw [hswap, ← two_mul, mul_assoc (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [sum_product]
  simp only [mul_sum]
  refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
  unfold f z
  simp only [norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs]
  calc
    _ = ‖g u‖*‖g v‖*(|statePrefactor V J| * ‖m.b.mat J d u v‖) := by ring
    _ ≤ F^2*(|statePrefactor V J| * ‖m.b.mat J d u v‖) := by
      rw [sq];exact mul_le_mul_of_nonneg_right (mul_le_mul (hf _) (hf _) (norm_nonneg _)
        ((norm_nonneg _).trans (hf u.1))) (by positivity)

end
end SmoothPred.L5Box.Branch

end


section
namespace SmoothPred.L5Box.Branch
open Finset Real Filter L5 CResidual CResidual.C5 L5Kernel C4Cyclic TransitionMarkFibre D2 D5 D6
open SmoothPred.CResidual.C4 SmoothPred.TransitionMarkFibre.MarkBox SmoothPred.V4.Actual
open scoped Classical ComplexConjugate Topology
noncomputable section
variable {K J Y d P R : ℕ} {m : Branch K} {L E F C A Q G : ℝ}
open SignedBox
def cost (G H F : ℝ) := max 0 (2*(1+F)+3*H+G+3)
def capC (K : ℕ) : ℝ := growth K + 4^K

theorem scalar {L G H F V W : ℝ} (hL : 276 ≤ L) (hH : 0 ≤ H)
    (hV : 0 ≤ V) (hW : 0 ≤ W) (hWV : W ≤ V) :
    2*(L*L^F)^2*((1+68*(L^H)^3)*(W*L^(-cost G H F))) ≤ V*L^(-(G+2))/2 := by
  have hl : 1 ≤ L := by linarith
  have hp := zero_lt_one.trans_le hl
  have h1 : 1 ≤ (L^H)^3 := one_le_pow₀ (Real.one_le_rpow hl hH)
  have h2 : 1+68*(L^H)^3 ≤ 69*(L^H)^3 := by linarith
  have h3 : (L*L^F)^2 = L^(2*(1+F)) := by
    rw [mul_comm (2:ℝ),Real.rpow_mul hp.le,Real.rpow_two,Real.rpow_add hp,Real.rpow_one]
  have h4 : (L^H)^3 = L^(3*H) := by
    rw [mul_comm (3:ℝ),Real.rpow_mul hp.le,show (3:ℝ)=((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  have h5 : 2*(1+F)+3*H+ -cost G H F ≤ -(G+3) := by
    unfold cost;linarith [le_max_right (0:ℝ) (2*(1+F)+3*H+G+3)]
  rw [h3]
  calc
    _ ≤ 2*L^(2*(1+F))*(69*(L^H)^3*(V*L^(-cost G H F))) := by gcongr
    _ = 138*V*L^(2*(1+F)+3*H+ -cost G H F) := by
      rw [h4,Real.rpow_add hp,Real.rpow_add hp];ring
    _ ≤ (L/2)*V*L^(-(G+3)) := by gcongr;linarith
    _ = V*L^(-(G+2))/2 := by
      rw [show -(G+2) = (1:ℝ)+ -(G+3) by ring,Real.rpow_add hp,Real.rpow_one];ring

theorem car_volume (m : Branch K) {d : ℕ} (hd : 0 < d) :
    m.car.volume d ≤ m.b.signedVol d := by
  have hn : (m.car.N+1)/2 ≤ m.car.N := by have := m.car.hN; omega
  have hh : m.car.U d*((m.car.N+1)/2) ≤ d*m.car.B*(m.car.M*m.car.N) := by
    rw [← mul_assoc];exact Nat.mul_le_mul (m.car.geomU hd).2.2 hn
  change _ ≤ (d:ℝ)*m.car.B*((m.car.M*m.car.N:ℕ):ℝ)
  unfold volume
  exact_mod_cast hh

theorem car_law (m : Branch K) (hv : ∀ i, 1/4 ≤ bandV m.b.s i) :
    m.car.Law (bandMu m.b.s) (bandV m.b.s) ∧
    (∏ i, (bandV m.b.s i)⁻¹) ≤ exp (capC K) := by
  have hpos (i) : 0 < bandV m.b.s i := by linarith [hv i]
  refine ⟨⟨hpos,bandMu_nn m.b.s,bandMu_one hv,bandMu_eq m.b.positive⟩,?_⟩
  calc
    _ ≤ ∏ _i : Fin K, (4:ℝ) := Finset.prod_le_prod₀ (fun i _ => (inv_pos.mpr (hpos i)).le)
      (fun i _ => by rw [← one_div,div_le_iff₀ (hpos i)];linarith [hv i])
    _ ≤ exp (capC K) := by
      rw [prod_const,card_univ,Fintype.card_fin]
      exact le_trans (by unfold capC;linarith [growth_pos K]) (add_one_le_exp _)

end
end SmoothPred.L5Box.Branch

end


section
namespace SmoothPred.L5Box.Offset
open Finset Real Filter L5 CResidual CResidual.C5 L5Kernel C4Cyclic TransitionMarkFibre D2 D5 D6
open scoped Classical ComplexConjugate Topology
noncomputable section
variable {K J Y d P R : ℕ} {L E F C A Q G : ℝ}
open SignedBox MarkBox.VZone

theorem eventually_witness_cut (hA : 1 ≤ A) (H : ℝ) (K : ℕ) :
    ∀ᶠ Y : ℕ in atTop, ∀ (b : SignedBox K) (j : ℕ) (c r : ℕ → ℂ)
      (hw : Witness b Y j A 3 H c r)
      (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ),
      MarkBox.SpacingData 1 (log Y) Z Δ ε →
      let m := carrier b hw.geom.hB hw.geom.hN
      let good : PhysicalState K (marks 1 (log Y)) → Prop := m.v1LocalGate (bandMu b.s) Z Δ ε
      ‖b.slicePair (marks 1 (log Y)) (2^j) c r - Branch.cutPair b (2^j) c r good‖ ≤
        signedVol b (2^j)*(log Y)^(-(gapPower A 3+2))/2 →
      EBound b m (2^j) (log Y) (gapPower A 3) (bandMu b.s) Z Δ ε →
      CutBound b Y j A 3 H c r := by
  have hG : 0 ≤ gapPower A 3 + 8 := by unfold gapPower fibreCost rectCost; linarith
  have hC : 0 ≤ Branch.capC K := add_nonneg (growth_pos K).le (by positivity)
  have ht : Tendsto (fun Y : ℕ => log Y) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventual_decay hC hG K),ht.eventually_ge_atTop 15,
    ht.eventually ((tendsto_rpow_atTop (show (0:ℝ)<1/10 by norm_num)).eventually_ge_atTop
      (log 10000))] with Y hdec hL h10000 b j c r hw Z Δ ε hsp m good herr hmid
  let L := log Y
  let J := marks 1 L
  let d := (2:ℕ)^j
  let P := limitPV L
  let S := m.enlargedTrimmed J d good
  have hS : S ⊆ m.enlarged J d := filter_subset _ _
  have hl : 0 < L := by unfold L; linarith
  have hstep : ((8*m.H d:ℕ):ℝ) ≤ exp (Branch.capC K*L^(21/100:ℝ)) := by
    have he : 8*m.H d = b.H d := by
      change 8*(2*d*b.B) = 16*d*b.B
      ring
    rw [he]
    exact hw.geom.step.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ 4^K)) (by positivity)))
  have hgap : exp (L^(76/100:ℝ)/2)*(m.U d:ℝ) ≤ m.height :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hw.geom.floor.2) (exp_pos _).le).trans hw.geom.gap
  have hht : m.height ≤ exp (2*L) :=
    (show (b.N:ℝ)/2 ≤ b.N by linarith [Nat.cast_nonneg (α:=ℝ) b.N]).trans
      (hw.geom.up.trans (exp_le_exp.mpr (by change L ≤ _; linarith)))
  obtain ⟨s,hs⟩ := hsp.scales
  have hZ (i) : (Z i:ℝ) ≤ exp (L^(1/5:ℝ)) :=
    (hs i).2.2.1.trans (exp_le_exp.mpr (by
      have hi : s i ≤ L^(1/5:ℝ) := (hs i).2.1
      linarith [show 0 ≤ L^(1/5:ℝ) by positivity]))
  have hΔ (i) : 0 ≤ Δ i ∧ Δ i ≤ 1 := by
    rw [(hs i).2.2.2.1,exp_neg,←div_eq_mul_inv]
    exact ⟨by positivity,(div_le_one (exp_pos _)).mpr
      ((log_le_iff_le_exp (by norm_num : (0:ℝ)<10000)).mp (h10000.trans (hs i).1))⟩
  let n : Branch K := ⟨b,hw.geom.hB,hw.geom.hN,none⟩
  have hT := hdec b m d rfl rfl rfl rfl hw.geom.hd hw.disjoint hw.cap hw.geom.broad hgap hht
    hstep hw.sharp hw.pad.low (Branch.car_law n hw.pad.low).2 (bandMu b.s) Z Δ ε hZ hΔ hmid
  have hW := weight_bound b m rfl hS hl.le hw.pad.low hw.short hw.norm
  rw [show (8*(d:ℝ)*b.B)*(((b.M*b.N:ℕ):ℝ)*L^4) = 8*signedVol b d*L^4 by
    unfold signedVol;ring] at hW
  refine ⟨Branch.cutPair b d c r good, weightOn b d c r S, moment b d P (depth L) S,
    D7.energy_nonneg _ _ _ (fun _ _ => MarkBox.weight_nonneg _ b.band_nonneg), hW,
    sum_nonneg (fun _ _ => D7.energy_nonneg _ _ _ (fun _ _ => MarkBox.weight_nonneg _ b.band_nonneg)),
    herr,?_,hT⟩
  have he : Branch.cutPair b d c r good = pairOn b d c r S (matrix b d P (bandV b.s)) :=
    pair_equal b m rfl rfl rfl rfl hw.disjoint hw.cap good c r
  rw [he]
  exact pair_moment b m hw.cap hS hw.geom.hd hw.starts hl.le (by positivity) hw.short hw.long

end
end SmoothPred.L5Box.Offset

end


section
namespace SmoothPred.CResidual.C4
open Finset Real Filter D2 D5 SmoothPred.V5 TransitionMarkFibre
open SmoothPred.L5Box (SignedBox bandV bandMu bandMu_one)
open SmoothPred.V2.Intrinsic SmoothPred.V4 SmoothPred.V4.Actual
open SmoothPred.TransitionMarkFibre.MarkBox
open scoped BigOperators ComplexConjugate Classical
noncomputable section
variable {K J d P : ℕ}
variable {m : SignedBox K} {x : PhysicalState K J} {u : Step K J} {E : Finset ℕ}
    {S : Finset (Fin K)} {a : Draw P} {s : ℝ} {w : Point} {Z : Fin K → ℕ} {W : Finset (Step K J)}
    {f : FreshArray S} {c : Config S (J+1)}





def carrier (m : SignedBox K) : MarkBox K :=
  have hz : 8 ≤ m.Z := by have := m.hcut; have := m.hB; omega
  have cut : roughCut 0 m.Z = m.Z := by
    have hp : 0 < (m.Z:ℝ) := by exact_mod_cast (by omega : 0 < m.Z)
    rw [roughCut,sub_zero,rpow_one,Real.exp_log hp,Nat.floor_natCast]
  { κ := 0, x := m.Z, M := m.M, N := max 2 m.N, B := 2, s := m.s, r := m.f, A := ∅
    hx := by omega
    hM := m.hM
    hN := le_max_left _ _
    hB := by decide
    hcut := by rw [cut]; omega
    hp := m.hp
    hsmall := fun i p hp => (m.hsmall i p hp).trans_eq cut.symm
    hA := by simp
    hr := by simp }


def eqBranch (x : PhysicalState K J) (u : Step K J) : Prop :=
  let op := decodeSlot (x,u.1,u.2)
  crossV x.1 u.1.1 / (op.sharedProd:ℤ) = (op.oldProd:ℤ)-op.newProd

structure EqSwing (m : SignedBox K) (d : ℕ) (x : PhysicalState K J)
    (E : Finset ℕ) (a : Draw P) (s : ℝ) (S : Finset (Fin K)) (u : Step K J) : Prop
    extends Swing m d x E a s S u where
  branch : eqBranch x u

def EqSwings (m : SignedBox K) (d : ℕ) (x : PhysicalState K J)
    (E : Finset ℕ) (a : Draw P) (s : ℝ) (S : Finset (Fin K)) (W : Finset (Step K J)) :=
  ∀ y ∈ W, EqSwing m d x E a s S y

namespace EqSwing
variable (h : EqSwing m d x E a s S u)
include h

theorem lo : 0 ≤ rootCoord 1 s u.1.1 := by
  simpa only [rootCoord,one_mul,tau] using
    (show (0:ℝ)≤1/16 by norm_num).trans h.hor.1

theorem hi : rootCoord 1 s u.1.1 ≤ 16 := by
  simpa only [rootCoord,one_mul,tau] using h.hor.2

theorem no_rep (i : Fin K) (j : Fin (J+1)) : incoming u i ≠ x.2 i j := by
  let op := decodeSlot (x,u.1,u.2)
  have hh : op.Valid (carrier m).bands := (mem_choices.mp h.choice).2.1
  have he := (op.valid_iff_src (carrier m).bands).mp hh i
  have hs : op.src = x.2 := decoded_src _ _ _
  rw [hs] at he
  exact fun heq => he.2.2.2 ⟨j,heq.symm⟩

theorem det_eq :
    det x.1 u.1.1 = (fixedProduct x.2:ℤ) -
      ((∏ i, incoming u i) * retained x.2 (config S u).1 : ℕ) := by
  let op := decodeSlot (x,u.1,u.2)
  have hh : crossV x.1 u.1.1 = (op.srcProd:ℤ) - (op.dstProd:ℤ) :=
    by
      have hd : (op.sharedProd:ℤ) ∣ crossV x.1 u.1.1 :=
        (mem_choices.mp h.choice).2.2.2.2.2.2.1
      have hb : crossV x.1 u.1.1 / (op.sharedProd:ℤ) =
          (op.oldProd:ℤ)-op.newProd := h.branch
      rw [← Int.ediv_mul_cancel hd,hb,SlotOp.srcProd_eq,SlotOp.dstProd_eq]
      push_cast
      ring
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

theorem key {Z : Fin K → ℕ} (hz : (carrier m).lowerCap Z) (hi : S.Nonempty) :
    profile x.2 (⟨S.max' hi,S.max'_mem hi⟩ : S) (config S u) ∈
      keySet x.2 (Z (S.max' hi)) := by
  unfold profile
  rw [reused_prod]
  exact mem_image.mpr ⟨((config S u).1,∏ i ∈ S.erase (S.max' hi),incoming u i),
    mem_product.mpr ⟨mem_univ _,mem_Icc.mpr ⟨prod_pos fun i _ =>
      (m.hp i _ (h.mem i)).pos,hz S hi _ h.mem⟩⟩,rfl⟩
end EqSwing

namespace EqSwings
variable (h : EqSwings m d x E a s S W)
include h

theorem swings : Swings m d x E a s S W := fun y hy => (h y hy).toSwing

theorem target_bound (hw : det x.1 w = 1) (hx : 1/16 ≤ rootCoord 1 s x.1)
    (f : FreshArray S) (c : Config S (J+1)) : (targets S W f c).card ≤ 257 := by
  let D : ℤ := (fixedProduct x.2:ℤ) - ((∏ i, fullLabels S f c.2 i) * retained x.2 c.1 : ℕ)
  rw [← card_image_of_injOn h.swings.pos_inj]
  apply fixed_det_positions_card_le _ x.1 w D 1 s 0 16 256 hw (by linarith)
    (by norm_num; linarith)
  intro v hv
  obtain ⟨u,ht,rfl⟩ := mem_image.mp hv
  obtain ⟨hu,rfl,rfl⟩ := target_iff.mp ht
  refine ⟨?_,(h u hu).lo,(h u hu).hi⟩
  unfold D
  rw [labels_eq]
  exact (h u hu).det_eq

theorem new (hc : c ∈ configs S W f) (i : S) (j : Fin (J+1)) : c.2 i ≠ x.2 i.1 j := by
  obtain ⟨u,hu,_,rfl⟩ := config_iff.mp hc
  exact (h u hu).no_rep i.1 j

theorem key (hc : c ∈ configs S W f) (hz : (carrier m).lowerCap Z) (hi : S.Nonempty) :
    profile x.2 (⟨S.max' hi,S.max'_mem hi⟩ : S) c ∈ keySet x.2 (Z (S.max' hi)) := by
  obtain ⟨u,hu,_,rfl⟩ := config_iff.mp hc
  exact (h u hu).key hz hi

theorem near (hw : det x.1 w = 1) (hc : c ∈ configs S W f) (star : S)
    (hg : ¬ c.2 star ∣ fixedProduct x.2) :
    Nonempty (NearWitness (c.2 star) (fixedProduct x.2)
      (profile x.2 star c * ∏ i, f i : ℕ)
      (rootCoord 1 s x.1) (rootCoord 1 s w) (recordedLine a x.1 w (c.2 star))) := by
  obtain ⟨u,hu,rfl,rfl⟩ := config_iff.mp hc
  have r := h u hu
  exact actual_near (m.hp _ _ (r.mem star.1)) hg hw r.prim
    (r.hits star.1 star.2) (r.det_star star) r.lo r.hi
end EqSwings

set_option maxHeartbeats 800000 in
theorem EqSwings.pivot_inj {Δ : Fin K → ℝ} (h : EqSwings m d x E a s S W)
    (hd : (carrier m).disjoint) (hl : slotListOK (carrier m).bands x.2)
    (hw : det x.1 w = 1) (hx : 1/16 ≤ rootCoord 1 s x.1)
    (hi : S.Nonempty) (hz : (carrier m).lowerCap Z) (hm : (carrier m).margin Δ)
    (hs : spaced (keySet x.2 (Z (S.max' hi))) (∏ i, f i)
      (rootCoord 1 s w/rootCoord 1 s x.1) (Δ (S.max' hi))) :
    Set.InjOn (fun c : Config S (J+1) => c.2 (pivot hi)) ↑(configs S W f) := by
  let star := pivot hi
  let v := owner (carrier m) star
  let C := configs S W f
  let r := recordedLine a x.1 w
  let ρ := rootCoord 1 s w/rootCoord 1 s x.1
  have hprime : ∀ i j, (x.2 i j).Prime := fun i j => m.hp i _ ((hl i).2 j)
  have hown : ∀ i j, v (x.2 i j) = i := fun i j => owner_eq hd _ ((hl i).2 j)
  have hp : ∀ c ∈ C, ∀ i, (c.2 i).Prime := fun c hc i => m.hp _ _ (h.swings.mem hc i)
  have ho : ∀ c ∈ C, ∀ i, v (c.2 i) = i.1 := fun c hc i => owner_eq hd _ (h.swings.mem hc i)
  have hn : ∀ c ∈ C, ∀ (i : S) j, c.2 i ≠ x.2 i.1 j := fun _ hc => h.new hc
  apply pivot_inj_of_good_separation C (fun c => c.2 star) (profile x.2 star)
    (fun b => point (∏ i, f i) b ρ) (lineAnchor (fixedProduct x.2) ρ r)
    (fun p => (256:ℝ)/p) (Δ star/2)
  · intro c hc
    have hnd := original_reuse_not_dvd x.2 v hprime hown c.2 (hp c hc) (ho c hc) (hn c hc) star
    obtain ⟨n⟩ := h.near hw hc star hnd
    let : Fact (c.2 star).Prime := ⟨hp c hc star⟩
    have H := good_row_anchor_of_nondvd (fixedProduct x.2) (profile x.2 star c * ∏ i, f i : ℕ)
      n.h n.j (r (c.2 star)).1 (r (c.2 star)).2 (rootCoord 1 s x.1) (rootCoord 1 s w) n.tq
      n.det_eq (fun H => hnd (Int.natCast_dvd_natCast.mp H)) n.point_on_line
      hx n.t_nonneg n.t_le n.linear_height
    simpa only [point,lineAnchor,dite_eq_left (hp c hc star),Int.cast_natCast] using H
  · intro c hc c' hc' hne
    have h0 : 0 < (c.2 star:ℝ) := by exact_mod_cast (hp c hc star).pos
    have hδ : 0 < Δ star := lt_trans (by positivity) (hm star _ (h.swings.mem hc star))
    exact (half_lt_self hδ).trans_le (spacing_dist hs (h.key hc hz hi) (h.key hc' hz hi) hne)
  · intro c hc
    have hh := hm star _ (h.swings.mem hc star)
    have h0 : 0 < (c.2 star:ℝ) := by exact_mod_cast (hp c hc star).pos
    simp only [div_eq_mul_inv] at hh ⊢
    linarith [inv_pos.mpr h0]
  · exact original_profile_pivot_injective star x.2 v hprime hown (fun i => (hl i).1) C hp ho hn


end
end SmoothPred.CResidual.C4

end


section
namespace SmoothPred.CResidual.C4
open Finset Real Filter D2 D5 SmoothPred.V5 TransitionMarkFibre
open SmoothPred.L5Box (SignedBox bandV bandMu bandMu_one)
open SmoothPred.V2.Intrinsic SmoothPred.V4 SmoothPred.V4.Actual
open SmoothPred.TransitionMarkFibre.MarkBox
open scoped BigOperators ComplexConjugate Classical
noncomputable section
variable {K J d P : ℕ}
variable {m : SignedBox K} {x : PhysicalState K J} {u : Step K J} {E : Finset ℕ}
    {S : Finset (Fin K)} {a : Draw P} {s : ℝ} {w : Point} {Z : Fin K → ℕ} {W : Finset (Step K J)}
    {f : FreshArray S} {c : Config S (J+1)}


variable {μ : Fin K → ℕ → ℝ} {V Δ ε : Fin K → ℝ}

set_option maxHeartbeats 1000000 in
theorem EqSwings.class_budget (h : EqSwings m d x E a s S W)
    (hd : (carrier m).disjoint) (hl : slotListOK (carrier m).bands x.2)
    (hw : det x.1 w = 1) (hx : 1/16 ≤ rootCoord 1 s x.1)
    (hi : S.Nonempty) (hz : (carrier m).lowerCap Z) (hm : (carrier m).margin Δ)
    (hv : (carrier m).Law μ V)
    (hgood : (carrier m).badMass μ x.2 S (Z (S.max' hi)) (rootCoord 1 s w/rootCoord 1 s x.1)
      (Δ (S.max' hi)) ≤ ε (S.max' hi))
    (cost : Step K J → ℝ) (hcost : ∀ u ∈ W, cost u ≤ rowFactor V S u) :
    (∑ u ∈ W, cost u) ≤ classBound J V S E.card (ε (S.max' hi)) := by
  let star := S.max' hi
  let bad := fails x S (Z star) (rootCoord 1 s w/rootCoord 1 s x.1) (Δ star)
  rw [h.swings.decomp cost]
  unfold classBound
  have hM := nonempty_class_product_budget S (pivot hi) (J+1) 257 (Nat.succ_pos _)
    m.s V hv.positive m.positive (law_one hv) E bad (ε star) (configs S W)
    (targets S W) (fun _ _ u => cost u) (fun _ _ _ hc i => h.swings.active hc i)
    ((fails_eq hv x S (Z star) (rootCoord 1 s w/rootCoord 1 s x.1) (Δ star)).trans_le hgood)
    (fun f _ hn => h.pivot_inj hd hl hw hx hi hz hm (not_not.mp hn))
    (fun f _ c _ => h.target_bound hw hx f c)
    (by
      intro f _ c _ u hu
      obtain ⟨hu',rfl,rfl⟩ := target_iff.mp hu
      rw [labels_eq,Fintype.card_fin]
      exact hcost u hu')
  simpa only [Fintype.card_fin,Nat.cast_ofNat] using hM


set_option maxHeartbeats 800000 in
theorem EqSwings.crude_budget (h : EqSwings m d x E a s S W)
    (hw : det x.1 w = 1) (hx : 1/16 ≤ rootCoord 1 s x.1)
    (hv : (carrier m).Law μ V)
    (cost : Step K J → ℝ) (hcost : ∀ u ∈ W, cost u ≤ rowFactor V S u) :
    (∑ u ∈ W, cost u) ≤ crudeBound V S E.card := by
  let M := (J+1)^K
  let B := ∏ i ∈ S, (V i)⁻¹
  have hM : 0 < (M:ℝ) := by unfold M; positivity
  have hB : 0 ≤ B := prod_nonneg fun i _ => inv_nonneg.mpr (hv.positive i).le
  have hn : ∑ f ∈ freshSpace S m.s, freshWeight S V f = 1 :=
    fresh_mass_normalized S m.s (fun i p => ((p:ℝ)*V i)⁻¹) (law_one hv)
  rw [h.swings.decomp cost]
  calc
    _ ≤ ∑ f ∈ freshSpace S m.s, crudeBound V S E.card * freshWeight S V f := by
      apply sum_le_sum
      intro f hf
      let F := freshWeight S V f
      have hF : 0 ≤ F := prod_nonneg fun i _ => inv_nonneg.mpr
        (mul_nonneg (Nat.cast_nonneg _) (hv.positive i.1).le)
      have hc : (configs S W f).card ≤ M*E.card^S.card := by
        simpa only [Fintype.card_fin] using config_card_le S E (J+1) (configs S W f)
          (fun _ hc i => h.swings.active hc i)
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

theorem EqSwings.empty_budget (h : EqSwings m d x E a s ∅ W)
    (hw : det x.1 w = 1) (hx : 1/16 ≤ rootCoord 1 s x.1)
    (hv : (carrier m).Law μ V)
    (cost : Step K J → ℝ) (hcost : ∀ u ∈ W, cost u ≤ rowFactor V ∅ u) :
    (∑ u ∈ W, cost u) ≤ 257 := by
  simpa [crudeBound] using h.crude_budget hw hx hv cost hcost


end
end SmoothPred.CResidual.C4

end


section
namespace SmoothPred.CResidual.C4
open Finset Real Filter D2 D5 SmoothPred.V5 TransitionMarkFibre
open SmoothPred.L5Box (SignedBox bandV bandMu bandMu_one bandMu_nn bandMu_eq)
open SmoothPred.V2.Intrinsic SmoothPred.V4 SmoothPred.V4.Actual SmoothPred.V4.Register
open SmoothPred.TransitionMarkFibre.MarkBox
open scoped BigOperators ComplexConjugate Classical
noncomputable section
variable {K J d P : ℕ} {m : SignedBox K}
variable {B : Type*} {pos : B → PhysicalState K J} {mask : B → Finset (PrimeTag P)}
    {x : Draw P × B} {S I : Finset (Fin K)} {s : ℝ}
    {Z : Fin K → ℕ} {Δ : Fin K → ℝ} {δ : ℝ} {R : ℕ}

def EqBound (m : SignedBox K) (d P : ℕ) (c : Weight K J) :=
  ∀ x y, ∀ k ∈ choices m J d P x y,
    ‖c x y k‖ ≤ entryScale (bandV m.s) J ∧ (c x y k ≠ 0 → eqBranch x (y,k))

theorem exact_bound (hv : ∀ i, 1/4 ≤ bandV m.s i) (hd : 0 < d) (P J : ℕ) :
    EqBound m d P (exactWeight (J:=J) m d) := by
  intro x y k hk
  unfold exactWeight eqBranch
  dsimp only
  split
  · rename_i ht
    rw [mul_one]
    exact ⟨common_bound hv hd hk,fun _ => ht⟩
  · rw [mul_zero,norm_zero]
    exact ⟨entryScale_nn (fun i => lt_of_lt_of_le (by norm_num) (hv i)) J,fun h => (h rfl).elim⟩

theorem EqBound.rev_bound {c : Weight K J} (hc : EqBound m d P c)
    (hp : ∀ i p, p ∈ m.s i → p ≤ P) : EqBound m d P (rev c) := by
  intro u v k hk
  rw [rev,norm_star]
  have hr := hc _ _ _ (flip_choices hp hk).1
  refine ⟨hr.1,fun hn => ?_⟩
  have he := hr.2 (star_ne_zero.mp hn)
  have hd : ((decodeSlot (u,v,k)).sharedProd:ℤ) ∣ crossV u.1 v.1 :=
    (mem_choices.mp hk).2.2.2.2.2.2.1
  unfold eqBranch at he ⊢
  dsimp only at he ⊢
  rw [(flip_choices hp hk).2.2,SlotOp.sharedProd_reverse,SlotOp.oldProd_reverse,
    SlotOp.newProd_reverse,show crossV v.1 u.1 = -crossV u.1 v.1 by unfold crossV; ring,
    Int.neg_ediv_of_dvd hd] at he
  omega

structure EWindow (m : SignedBox K) (pos : B → PhysicalState K J)
    (mask : B → Finset (PrimeTag P)) (s : ℝ) (Z : Fin K → ℕ) (Δ : Fin K → ℝ)
    (R : ℕ) (δ : ℝ) : Prop extends CFrame m pos mask s where
  labels_le : ∀ i p, p ∈ m.s i → p ≤ P
  labels : ∀ b, slotListOK (carrier m).bands (pos b).2
  cap : (carrier m).lowerCap Z
  margin : (carrier m).margin Δ
  rank : ∀ b, (mask b).card ≤ R
  nonneg : 0 ≤ δ
  gate : ∀ b, ∃ w, det (pos b).1 w = 1 ∧ ∀ S : Finset (Fin K), ∀ hi : S.Nonempty,
    (carrier m).badMass (bandMu m.s) (pos b).2 S (Z (S.max' hi))
      (tau s w/tau s (pos b).1) (Δ (S.max' hi)) ≤ δ

namespace EWindow
variable (h : EWindow m pos mask s Z Δ R δ)
include h

theorem law : (carrier m).Law (bandMu m.s) (bandV m.s) :=
  ⟨fun i => lt_of_lt_of_le (by norm_num) (h.harmonic i),
   bandMu_nn _,bandMu_one h.harmonic,bandMu_eq m.positive⟩

theorem step_cost {u : Edge B K J P} (hk : u.2 ∈ choices m J d P (pos x.2) (pos u.1.2))
    (hn : amp pos mask x u.1 ≠ 0) (hs : kind pos mask x u = (S,I))
    {c : ℂ} (hc : ‖c‖ ≤ entryScale (bandV m.s) J) :
    ‖c*amp pos mask x u.1‖ * wt pos mask u.1 ≤ wt pos mask x * rowFactor (bandV m.s) S (forget pos u) := by
  have hh := middle_weighted_row_exact (pos x.2) (pos u.1.2) (mask x.2) (mask u.1.2) x.1 u.1.1
  rw [C4.fresh_product h.disj hk hn] at hh
  have hs' : reused (pos u.1.2,u.2) ((mask x.2).image tagValue) = S := congrArg Prod.fst hs
  rw [hs'] at hh
  rw [norm_mul,mul_assoc]
  apply (mul_le_mul hc hh (mul_nonneg (norm_nonneg _) (frameWeight_pos _ _).le)
    (entryScale_nn h.law.positive J)).trans
  unfold wt rowFactor entryScale forget
  rw [mul_left_comm,div_mul_eq_mul_div]

theorem estimate {W : Finset (Edge B K J P)} (hs : frameRow m d pos mask x S I W)
    (heq : ∀ u ∈ W, eqBranch (pos x.2) (forget pos u))
    (cost : Edge B K J P → ℝ)
    (hc : ∀ u ∈ W, cost u ≤ wt pos mask x * rowFactor (bandV m.s) S (forget pos u)) :
    ∑ u ∈ W, cost u ≤ budget J (bandV m.s) R δ S * wt pos mask x := by
  rw [mul_comm]
  refine (sum_le_sum hc).trans ?_
  rw [← mul_sum,← sum_image (h.toCFrame.forget_inj hs)]
  apply mul_le_mul_of_nonneg_left _ (frameWeight_pos _ _).le
  obtain ⟨w,hw,hg⟩ := h.gate x.2
  have hx : 1/16 ≤ rootCoord 1 s (pos x.2).1 := by
    simpa only [rootCoord,one_mul,tau] using (h.source x.2).lo
  have hl : EqSwings m d (pos x.2) ((mask x.2).image tagValue) x.1 s S (W.image (forget pos)) := by
    intro u hu
    refine ⟨h.toCFrame.swings hs _ hu,?_⟩
    obtain ⟨u,huW,rfl⟩ := mem_image.mp hu
    exact heq u huW
  unfold budget
  split
  · rename_i he
    subst S
    exact hl.empty_budget hw hx h.law _ (fun _ _ => le_rfl)
  · rename_i he
    have hne := nonempty_iff_ne_empty.mpr he
    apply le_trans _ (classBound_mono h.law.positive h.nonneg (card_image_le.trans (h.rank x.2) :
      ((mask x.2).image tagValue).card ≤ R))
    have hgood := hg S hne
    exact hl.class_budget (ε:=fun _ => δ) h.disj (h.labels _) hw hx hne h.cap h.margin h.law
      (by simpa only [rootCoord,one_mul,tau] using hgood) _ (fun _ _ => le_rfl)

end EWindow



end
end SmoothPred.CResidual.C4

end


section
namespace SmoothPred.CResidual.C4
open Finset Real Filter D2 D5 SmoothPred.V5 TransitionMarkFibre
open SmoothPred.L5Box (SignedBox bandV)
open SmoothPred.V2.Intrinsic SmoothPred.V4 SmoothPred.V4.Actual SmoothPred.V4.Register
open SmoothPred.TransitionMarkFibre.MarkBox
open scoped BigOperators ComplexConjugate Classical Matrix Matrix.Norms.L2Operator
noncomputable section
variable {K J d P : ℕ} {m : SignedBox K}
variable {B : Type*} {pos : B → PhysicalState K J} {mask : B → Finset (PrimeTag P)}
    {x : Draw P × B} {S I : Finset (Fin K)} {s : ℝ}
    {Z : Fin K → ℕ} {Δ : Fin K → ℝ} {δ : ℝ} {R : ℕ}

namespace EWindow
variable (h : EWindow m pos mask s Z Δ R δ)
include h

set_option maxHeartbeats 1000000 in
theorem slice_row {c : Weight K J} (hc : EqBound m d P c)
    (S I : Finset (Fin K)) (x : Draw P × B) (T : Finset (Draw P × B)) :
    ∑ y ∈ T, ‖cMatrix m d pos mask c S I x y‖ * wt pos mask y ≤
      budget J (bandV m.s) R δ S * wt pos mask x := by
  let f : Edge B K J P → ℝ := fun u =>
    ‖c (pos x.2) (pos u.1.2) u.2 * amp pos mask x u.1‖ * wt pos mask u.1
  let W := (cRows m d pos mask S I x T).filter (fun u => c (pos x.2) (pos u.1.2) u.2 ≠ 0)
  have heq : ∑ u ∈ W, f u = ∑ u ∈ cRows m d pos mask S I x T, f u := by
    apply sum_subset (filter_subset _ _)
    intro u hu hn
    have hz : c (pos x.2) (pos u.1.2) u.2 = 0 := by
      by_contra hn'
      exact hn (mem_filter.mpr ⟨hu,hn'⟩)
    simp [f,hz]
  have hs : frameRow m d pos mask x S I W :=
    fun _ hu => mem_filter.mp (cRows_iff.mp (mem_filter.mp hu).1).2
  have hb (u) (hu : u ∈ W) : eqBranch (pos x.2) (forget pos u) :=
    (hc _ _ _ (hs u hu).1).2 (mem_filter.mp hu).2
  have hh := h.estimate hs hb f (fun u hu => h.step_cost (hs _ hu).1
    (hs _ hu).2.1 (hs _ hu).2.2 (hc _ _ _ (hs _ hu).1).1)
  rw [heq,cRows_sum] at hh
  apply le_trans _ hh
  apply sum_le_sum
  intro y _
  unfold f
  simp only [← sum_mul]
  exact mul_le_mul_of_nonneg_right (norm_sum_le _ _) (frameWeight_pos _ _).le

theorem slice_col {c : Weight K J} (hc : EqBound m d P c) (S I : Finset (Fin K))
    (y : Draw P × B) (T : Finset (Draw P × B)) :
    ∑ x ∈ T, ‖cMatrix m d pos mask c S I x y‖ * wt pos mask x ≤
      budget J (bandV m.s) R δ I * wt pos mask y := by
  refine le_trans (le_of_eq ?_) (h.slice_row (hc.rev_bound h.labels_le) I S y T)
  apply sum_congr rfl
  intro x _
  rw [← cMatrix_star h.labels_le,norm_star]

variable [Fintype B]
theorem slice_op {c : Weight K J} (hc : EqBound m d P c) (S I : Finset (Fin K)) :
    ‖cMatrix m d pos mask c S I‖ ≤
      Real.sqrt (budget J (bandV m.s) R δ S * budget J (bandV m.s) R δ I) := by
  apply matrix_schur _ (wt pos mask) (fun i => frameWeight_pos _ _)
    _ _ (budget_nn h.law.positive h.nonneg S) (budget_nn h.law.positive h.nonneg I)
  · exact fun i => h.slice_row hc S I i univ
  · exact fun i => h.slice_col hc S I i univ

set_option maxHeartbeats 1800000 in
theorem change_norm {c : Weight K J} (hc : EqBound m d P c)
    (hd : decay K J R δ ≤ 1) :
    ‖gainPart m d pos mask c‖ ≤ totalC K (1/4) * Real.sqrt (decay K J R δ) := by
  rw [gainPart,c_compressed_split,add_sub_cancel_left]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun u hu => (h.slice_op hc u.1 u.2).trans
    (budget_pair hu (by norm_num : (0:ℝ)<1/4) h.harmonic h.nonneg hd))).trans
  rw [sum_const,nsmul_eq_mul,totalC,mul_assoc]
  have h₀ : 0 ≤ scaleC K (1/4) := (by norm_num : (0:ℝ) ≤ 257).trans (scaleC_le _ _)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast changes_count K) (by positivity)

end EWindow

end
end SmoothPred.CResidual.C4

end


section
namespace SmoothPred.CResidual.C4
open Finset Real Filter D2 D5 D6 TransitionMarkFibre L5Box
open SmoothPred.V2.Intrinsic SmoothPred.V4 SmoothPred.V4.Actual SmoothPred.V4.Register
open scoped BigOperators ComplexConjugate Classical Matrix Matrix.Norms.L2Operator
noncomputable section
universe u

set_option maxHeartbeats 1800000 in



theorem eventual_actual_changes {σ E A : ℝ} (hσ : 0 < σ) (he : 0 ≤ E)
    (ha : 0 ≤ A) (K : ℕ) (hk : 2*E < d6ReuseExponent 1 K) :
    ∀ᶠ l : ℝ in atTop, ∀ (B : Type u) [Fintype B] (P d : ℕ) (m : SignedBox K)
      (pos : B → PhysicalState K (marks 1 l)) (mask : B → Finset (PrimeTag P))
      (s : ℝ) (Z : Fin K → ℕ) (Δ : Fin K → ℝ),
      EWindow m pos mask s Z Δ (rankCap K l) (smallMass l) →
      0 < d → m.D = l^A → exp (l^σ) ≤ m.B →
      (∀ i p, p ∈ m.s i → exp (l^σ) ≤ (p:ℝ)) →
      ‖represented pos mask (cKernel m d P pos (fullWeight m d))‖ ≤
        ‖cMatrix m d pos mask (fullWeight m d) ∅ ∅‖ + 2*l^(-E) := by
  filter_upwards [eventual_split_saving.{u} hσ he ha K,
    V4.Actual.eventually_scale he hk (1/4)] with
    l h hscale B f P d m pos mask s Z Δ hf hd hm hlo hp
  have hh := h B (marks 1 l) P d m pos mask s hf.toCFrame hd hm hlo hf.labels_le hp hf.rank
  have hh' := (hf.change_norm (exact_bound hf.harmonic hd P (marks 1 l)) hscale.1).trans hscale.2
  exact hh.trans ((add_le_add_left (add_le_add_right hh' _) _).trans_eq (by ring))

end
end SmoothPred.CResidual.C4

end


section
namespace SmoothPred.CResidual.C4
open Finset Real Filter D2 D5 D6 TransitionMarkFibre L5Box V2.PhaseBV
open SmoothPred.V2.Intrinsic SmoothPred.V4 SmoothPred.V4.Actual SmoothPred.V4.Register
open SmoothPred.TransitionMarkFibre.MarkBox
open scoped BigOperators ComplexConjugate Classical Matrix Matrix.Norms.L2Operator
noncomputable section
variable {K J P W d H : ℕ}

def gatedStates (b : SignedBox K) (m : MarkBox K) (J d P W : ℕ) (Z : Fin K → ℕ)
    (Δ ε : Fin K → ℝ) (s t ρ : ℝ) :=
  baseModelStates (P:=P) W (supportedGate (fun i => ↑(b.s i))
    (realV1Gate (J:=J) m (bandMu b.s) Z Δ ε (m.U d) m.height) s t ρ)

set_option maxHeartbeats 1200000 in
theorem real_window (b : SignedBox K) (m : MarkBox K) (hs : b.s=m.s)
    (hb : b.B=m.B) (hB : 32 ≤ b.B) (hD : 0 ≤ b.D)
    (hdis : m.disjoint) (hP : ∀ i p, p ∈ b.s i → p ≤ P)
    (hv : ∀ i, 1/4 ≤ bandV b.s i) (J d W H : ℕ)
    (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ) (hc : m.lowerCap Z) (hm : m.margin Δ)
    (s t ρ l : ℝ) (htiny : ∀ i, ε i ≤ smallMass l) :
    EWindow b (goodPosition (S:=gatedStates b m J d P W Z Δ ε s t ρ) (P:=P) (H:=H))
      goodMask ρ Z Δ H (smallMass l) := by
  let S := gatedStates b m J d P W Z Δ ε s t ρ
  have hz (x : GoodStateMask S P H) := (mem_filter.mp x.val.1.property).2
  refine ⟨⟨?_,fun x => x.property.2,?_,fun x => (hz x).2.1.1.2.2.2,?_,hv,hD⟩,
    hP,fun x => (hz x).2.2,?_,?_,fun x => x.property.1,(exp_pos _).le,?_⟩
  · intro x y h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Subtype.ext (Prod.ext (Subtype.ext h1) h2)
  · intro x
    refine ⟨hB,(hz x).1,(hz x).2.1.1.2.2.1,?_⟩
    intro pick hpick
    rw [hb]
    exact V5.goodSlope_of_first_family m (goodPosition x).2 pick _ hpick (hz x).2.1.2.1
  · unfold distinctBands
    rw [hs]
    exact hdis
  · change ∀ I : Finset (Fin K), ∀ hi : I.Nonempty, ∀ a : Fin K → ℕ,
      (∀ i, a i ∈ b.s i) → ∏ i ∈ I.erase (I.max' hi), a i ≤ Z (I.max' hi)
    rw [hs]
    exact hc
  · change ∀ i, ∀ p ∈ b.s i, 2*((544:ℝ)/p) < Δ i
    rw [hs]
    exact hm
  · intro x
    let z := (goodPosition x).1
    have hu : unitRow z (smallCompanion z) := (smallCompanion_spec (hz x).1).1
    refine ⟨smallCompanion z,?_,?_⟩
    · change V5.det z (smallCompanion z) = 1
      rw [V5.det,mul_comm (smallCompanion z).1]
      exact hu
    · intro I hi
      have hf := ((hz x).2.1.2.2 ⟨I,hi⟩).trans (htiny _)
      have harr : (carrier b).arrSpace Iᶜ = m.arrSpace Iᶜ := by
        simp only [arrSpace,carrier,hs]
      unfold badMass
      rw [harr]
      exact hf

end
end SmoothPred.CResidual.C4

end


section
namespace SmoothPred.L5Box.Branch
open Finset Real Filter L5 CResidual CResidual.C5 L5Kernel C4Cyclic TransitionMarkFibre D2 D5 D6
open SmoothPred.CResidual.C4 SmoothPred.TransitionMarkFibre.MarkBox SmoothPred.V4.Actual
open scoped Classical ComplexConjugate Topology
noncomputable section
variable {K J Y d P R : ℕ} {m : Branch K} {L E F C A Q G : ℝ}
open SignedBox MarkBox.VZone
theorem eventually_cut_delete {H : ℝ} (hH : 0 ≤ H) (A Q : ℝ) (K : ℕ) :
    ∀ᶠ Y : ℕ in atTop, ∀ (b : SignedBox K) (j : ℕ) (c r : ℕ → ℂ)
      (hw : Witness b Y j A Q H c r)
      (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ),
      SpacingData 1 (log Y) Z Δ ε →
      let m := Offset.carrier b hw.geom.hB hw.geom.hN
      let good : PhysicalState K (marks 1 (log Y)) → Prop := m.v1LocalGate (bandMu b.s) Z Δ ε
      ‖b.slicePair (marks 1 (log Y)) (2^j) c r - cutPair b (2^j) c r good‖ ≤
        signedVol b (2^j)*(log Y)^(-(gapPower A Q+2))/2 := by
  let E := cost (gapPower A Q) H (longPower A Q H)
  have hE : 0 ≤ E := le_max_left _ _
  have hC : 0 ≤ capC K := add_nonneg (growth_pos K).le (by positivity)
  have ht : Tendsto (fun Y : ℕ => log Y) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop 276,ht.eventually
    (eventually_v1_actual_delete hC (by norm_num : (0:ℝ)<1/4)
      (by norm_num : (0:ℝ)<1/10) hE K)] with Y hL hg b j c r hw Z Δ ε hs m good
  let n : Branch K := ⟨b,hw.geom.hB,hw.geom.hN,none⟩
  let d := (2:ℕ)^j
  let J := marks 1 (log Y)
  let L := log Y
  let P := limitPV L
  have hl : 0 < L := by unfold L;linarith
  have hD : 0 ≤ b.D := by rw [hw.power]; exact Real.rpow_nonneg hl.le _
  have hd := hw.geom.hd
  have hstep : (b.H d:ℝ) ≤ exp (capC K*L^(21/100:ℝ)) :=
    hw.geom.step.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ 4^K)) (by positivity)))
  have hU : m.U d ≤ (m.N+1)/2 := by
    have hu : b.lowerU d ≤ b.U d := hw.geom.floor.2
    have h1 : (b.U d:ℝ) ≤ (b.N:ℝ)/2 :=
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_exp (by positivity))).trans hw.geom.gap
    have h2 : b.U d*2 ≤ b.N := by exact_mod_cast (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mp h1
    change b.lowerU d ≤ (b.N+1)/2
    omega
  have hLaw := car_law n hw.pad.low
  have hbound (a : Option ℤ) :
      edgeRawMass J (bandV b.s) * (((n.swap a).badEdges J d P good).card:ℝ) ≤
        m.volume d * L^(-E) :=
    hg (n.swap a) d P (bandMu b.s) (bandV b.s) Z Δ ε hd hw.disjoint hw.cap hw.sharp
      hstep (by rw [one_div,inv_mul_eq_div];exact hw.geom.low) hw.geom.broad hU
      hLaw.1 hLaw.2 hs
  have hcharge := mat_charge_final n hd hD hw.cap hw.pad.low good
    (by unfold volume;positivity) hbound
  have hp := cut_pair n d c r good
    (b.endpoint_bound (J:=J) (d:=d) hl.le (by positivity) hw.short hw.long)
  apply hp.trans
  apply (mul_le_mul_of_nonneg_left hcharge (by positivity)).trans
  change 2*(L*L^(longPower A Q H))^2*((1+68*b.D^3)*(m.volume d*L^(-E))) ≤ _
  rw [hw.power]
  exact scalar hL hH (by unfold signedVol;positivity) (by unfold volume;positivity)
    (car_volume n hd)

end
end SmoothPred.L5Box.Branch

end


section
namespace SmoothPred.L5Box.SignedBox
open Finset Real Filter L5 CResidual CResidual.C5 L5Kernel C4Cyclic TransitionMarkFibre D2 D5 D6
open scoped Classical ComplexConjugate Topology
noncomputable section
variable {K J Y d P R : ℕ} {m : SignedBox K} {L E F C A Q G : ℝ}
open MarkBox MarkBox.VZone

theorem local_shift {X : ℝ} (hX : 1 ≤ X) (hL : X ≤ L)
    (hrel : L ≤ 2*X) (hshort : L-X ≤ 2*log L)
    (hs : log L ≤ 1/4*L^(9/10:ℝ)) :
    L^(1/10:ℝ) ≤ X^(1/10:ℝ)+1 := by
  have hx := zero_lt_one.trans_le hX
  have hl := hx.trans_le hL
  have hratio := Real.rpow_le_self_of_one_le ((one_le_div hx).mpr hL)
    (by norm_num : (1:ℝ)/10 ≤ 1)
  rw [Real.div_rpow hl.le hx.le,div_le_div_iff₀ (by positivity) hx] at hratio
  have hh : (L-X)*X^((1:ℝ)/10) ≤ X := by
    calc
      _ ≤ ((1/2)*L^(9/10:ℝ))*L^(1/10:ℝ) := by gcongr;linarith
      _ = L/2 := by rw [mul_assoc,← rpow_add hl,show (9:ℝ)/10+1/10=1 by norm_num,rpow_one];ring
      _ ≤ X := by linarith
  exact le_of_mul_le_mul_right (by linarith) hx

theorem eventual_local_shift :
    ∀ᶠ Y : ℕ in atTop, ∀ x X, BlockRange x X Y →
      (log Y)^(1/10:ℝ) ≤ (log x)^(1/10:ℝ)+1 := by
  have ht : Tendsto (fun Y : ℕ => log Y) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [tendsto_natCast_atTop_atTop.eventually eventually_local_log_bounds,
    ht.eventually ((isLittleO_log_rpow_atTop (show (0:ℝ)<9/10 by norm_num)).bound
      (show (0:ℝ)<1/4 by norm_num)),eventually_gt_atTop (0:ℕ)] with Y hloc hs hy x X hx
  obtain ⟨hx',h1,h2,h3,h4⟩ := hloc x hx.lower (by exact_mod_cast hx.le.trans hx.end_le)
  have hl := h1.trans h2
  have hp := zero_lt_one.trans_le hl
  have h := log_le_log (div_pos (by positivity) hx') h4
  rw [Real.log_div (by positivity) hx'.ne',Real.log_pow,Nat.cast_ofNat] at h
  change ‖log (log Y)‖ ≤ (1:ℝ)/4 * ‖(log Y)^(9/10:ℝ)‖ at hs
  rw [Real.norm_of_nonneg (log_nonneg hl),Real.norm_of_nonneg (by positivity)] at hs
  exact local_shift h1 h2 h3 h hs

def shiftS (x : ℕ) (e : Fin K → ℕ) (i : Fin K) :=
  scaleSV (log x) e i + 1
def shiftZ (x : ℕ) (e : Fin K → ℕ) (i : Fin K) := ⌊exp (2*shiftS x e i/15)⌋₊
def shiftΔ (x : ℕ) (e : Fin K → ℕ) (i : Fin K) := 10000*exp (-(shiftS x e i))
def shiftε (x : ℕ) (e : Fin K → ℕ) (i : Fin K) := exp (-(shiftS x e i/4))

theorem shift_margin {x : ℕ} {e : Fin K → ℕ} {n : MarkBox K}
    (hs : ∀ i, n.s i = localBands (1/10) x (e i)) : n.margin (shiftΔ x e) := by
  intro i p hp
  rw [hs] at hp
  have h : exp (scaleSV (log x) e i) < (p:ℝ) := (mem_canonicalBand.mp hp).2.1
  have hp' := (exp_pos _).trans h
  unfold shiftΔ shiftS
  rw [exp_neg,← div_eq_mul_inv,← mul_div_assoc,div_lt_div_iff₀ hp' (exp_pos _),exp_add]
  have hh := mul_lt_mul_of_pos_left Real.exp_one_lt_three (exp_pos (scaleSV (log x) e i))
  linarith

theorem shift_cap {x : ℕ} {e : Fin K → ℕ} {n : MarkBox K}
    (hx : 0 < log x) (he : StrictMono e)
    (hs : ∀ i, n.s i = localBands (1/10) x (e i)) : n.lowerCap (shiftZ x e) := by
  have h := scale_capV (m:=n) (e:=e) he hx hs
  intro I hi t ht
  apply (h I hi t ht).trans
  unfold levelZV shiftZ shiftS
  apply Nat.floor_mono
  exact exp_le_exp.mpr (by linarith)

end
end SmoothPred.L5Box.SignedBox

end


section
namespace SmoothPred.L5Box.SignedBox
open Finset Real Filter L5 CResidual CResidual.C5 L5Kernel C4Cyclic TransitionMarkFibre D2 D5 D6
open scoped Classical ComplexConjugate Topology
noncomputable section
variable {K J Y d P R : ℕ} {m : SignedBox K} {L E F C A Q G : ℝ}
open MarkBox MarkBox.VZone SmoothPred.V4.Actual
theorem eventual_physical_gate (K Nbands : ℕ) :
    ∀ᶠ Y : ℕ in atTop, ∀ x X, BlockRange x X Y →
      ∀ T ⊆ range Nbands, ∀ hcard : T.card = K, ∀ n : MarkBox K,
      n.s=(fun i => localBands (1/10) x (T.orderIsoOfFin hcard i)) →
      ∃ (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ),
        SpacingData 1 (log Y) Z Δ ε ∧ n.lowerCap Z ∧ n.margin Δ ∧
        (∀ i, ε i ≤ smallMass (log Y)) := by
  have ht : Tendsto (fun Y : ℕ => log Y) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventual_local_shift,
    tendsto_natCast_atTop_atTop.eventually eventually_local_log_bounds,
    ht.eventually (shrink_power (C:=2*(16:ℝ)^Nbands)
      (show (1:ℝ)/10 < 1/5 by norm_num) (by norm_num : (0:ℝ)<1))]
    with Y hshift hloc hcap x X hx T hT hcard n hn
  let e : Fin K → ℕ := fun i => T.orderIsoOfFin hcard i
  have he : StrictMono e := fun _ _ h => (T.orderIsoOfFin hcard).strictMono h
  obtain ⟨_,h1,h2,_,_⟩ := hloc x hx.lower (by exact_mod_cast hx.le.trans hx.end_le)
  have hp := zero_lt_one.trans_le h1
  have hs (i : Fin K) : n.s i = localBands (1/10) x (e i) := congrFun hn i
  have upper (i) : shiftS x e i ≤ (log Y)^(1/5:ℝ) := by
    have hi : e i ≤ Nbands := (mem_range.mp (hT (T.orderIsoOfFin hcard i).property)).le
    have h3 : (1:ℝ) ≤ scaleSV (log x) e i :=
      (one_le_rpow h1 (by norm_num : (0:ℝ)≤1/10)).trans
        (le_canonicalBandScale (by positivity) _)
    apply le_trans (show shiftS x e i ≤ 2*scaleSV (log x) e i by unfold shiftS;linarith)
    rw [one_mul] at hcap
    apply le_trans _ hcap
    unfold scaleSV canonicalBandScale kappaDV
    rw [← mul_assoc]
    gcongr;norm_num
  have lower (i) : (log Y)^(1/10:ℝ) ≤ shiftS x e i :=
    (hshift x X hx).trans (add_le_add_left (le_canonicalBandScale (by positivity) _) _)
  refine ⟨shiftZ x e,shiftΔ x e,shiftε x e,⟨shiftS x e,fun i =>
    ⟨lower i,upper i,Nat.floor_le (exp_pos _).le,rfl,rfl⟩⟩,shift_cap hp he hs,
    shift_margin hs,fun i => exp_le_exp.mpr ?_⟩
  linarith [lower i]

end
end SmoothPred.L5Box.SignedBox

end


section
namespace SmoothPred.L5Box.Offset
open Finset Real Filter L5 CResidual CResidual.C5 L5Kernel C4Cyclic TransitionMarkFibre D2 D5 D6
open CResidual.C4 V2.Intrinsic V4 V4.Actual V4.Register
open scoped Classical ComplexConjugate Topology Matrix Matrix.Norms.L2Operator
noncomputable section
variable {K Y j : ℕ} {L E F C A Q G H : ℝ}
open SignedBox MarkBox MarkBox.VZone

def EmptyEstimate (E H : ℝ) (K : ℕ) :=
  ∀ᶠ l : ℝ in atTop, ∀ (B : Type) [Fintype B] (P d : ℕ) (m : SignedBox K)
    (pos : B → PhysicalState K (marks 1 l)) (mask : B → Finset (PrimeTag P)) (s : ℝ),
    CFrame m pos mask s → 0 < d → m.D = l^H → exp (l^((1:ℝ)/20)) ≤ m.B →
    log m.B ≤ l → (∀ i p, p ∈ m.s i → p ≤ P) →
    (∀ i p, p ∈ m.s i → exp (l^((1:ℝ)/20)) ≤ (p:ℝ)) →
    (∀ b, slotListOK (CResidual.C4.carrier m).bands (pos b).2) →
    ‖cMatrix m d pos mask (fullWeight m d) ∅ ∅‖ ≤ l^(-E)

theorem log_cap {b : SignedBox K} {c r : ℕ → ℂ} (hw : Witness b Y j A Q H c r)
    (hl : 0 < log Y) : log b.B ≤ log Y := by
  have hd : 1 ≤ (2:ℕ)^j := hw.geom.hd
  have hb : b.B ≤ b.U (2^j) := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul hd (le_refl b.B)) b.hM
    rw [one_mul] at h
    unfold SignedBox.U
    omega
  have hU : (b.U (2^j):ℝ) ≤ (b.N:ℝ)/2 :=
    (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_exp (by positivity))).trans hw.geom.gap
  have hN : b.B ≤ b.N := by
    exact_mod_cast ((Nat.cast_le (α:=ℝ)).mpr hb).trans
      (hU.trans (show (b.N:ℝ)/2 ≤ b.N by linarith [Nat.cast_nonneg (α:=ℝ) b.N]))
  exact Real.log_le_log (by exact_mod_cast b.hB) (Nat.cast_le.mpr (hN.trans hw.size))

theorem absorb_three (hL : 3 ≤ L) (G : ℝ) :
    L^(-(G+10)) + 2*L^(-(G+10)) ≤ L^(-(G+9)) := by
  have hl : 0 < L := by linarith
  rw [show -(G+9) = -(G+10)+1 by ring,Real.rpow_add hl,Real.rpow_one]
  linarith only [mul_le_mul_of_nonneg_left hL (show 0 ≤ L^(-(G+10)) by positivity)]

set_option maxHeartbeats 900000 in
theorem eventual_middle (hA : 1 ≤ A) (hH : 0 ≤ H)
    (hk : 2*(gapPower A 3+10) < d6ReuseExponent 1 K)
    (he : EmptyEstimate (gapPower A 3+10) H K) :
    ∀ᶠ Y : ℕ in atTop, ∀ (b : SignedBox K) (j : ℕ) (c r : ℕ → ℂ)
      (hw : Witness b Y j A 3 H c r)
      (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ),
      let m := Offset.carrier b hw.geom.hB hw.geom.hN
      m.lowerCap Z → m.margin Δ → (∀ i, ε i ≤ smallMass (log Y)) →
      EBound b m (2^j) (log Y) (gapPower A 3) (bandMu b.s) Z Δ ε := by
  have hE : 0 ≤ gapPower A 3 + 10 := by unfold gapPower fibreCost rectCost; linarith
  have ht : Tendsto (fun Y : ℕ => log Y) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually he,ht.eventually
    (eventual_actual_changes.{0} (by norm_num : (0:ℝ)<1/20) hE hH K hk),
    ht.eventually_ge_atTop 3,ht.eventually (shrink_power (C:=4)
      (by norm_num : (1:ℝ)/20 < 1/10) (by norm_num : (0:ℝ)<1)),
    ht.eventually ((tendsto_rpow_atTop (show (0:ℝ)<1/20 by norm_num)).eventually_ge_atTop (log 32))]
    with Y he' hch hL hpow h32 b j c r hw Z Δ ε m hc hm htiny s _ t _ ρ _
  let L := log Y
  let J := marks 1 L
  let d := (2:ℕ)^j
  let P := limitPV L
  let W := radius m d L
  let S := gatedStates b m J d P W Z Δ ε s t ρ
  have hl : 0 < L := by unfold L; linarith
  have hlow : exp (L^((1:ℝ)/20)) ≤ b.B :=
    (exp_le_exp.mpr (show L^((1:ℝ)/20) ≤ L^(1/10:ℝ)/4 by linarith only [hpow])).trans hw.geom.low
  have hB : 32 ≤ b.B := by
    exact_mod_cast ((log_le_iff_le_exp (by norm_num : (0:ℝ)<32)).mp h32).trans hlow
  have hp (i p) (h : p ∈ b.s i) : exp (L^((1:ℝ)/20)) ≤ (p:ℝ) := by
    apply (le_log_iff_exp_le (by exact_mod_cast (b.hp i p h).pos)).mp
    exact le_trans (by linarith only [hpow,show 0 ≤ L^(1/10:ℝ) by positivity]) (hw.labels i p h).2.1
  have hD : 0 ≤ b.D := by rw [hw.power]; exact Real.rpow_nonneg hl.le _
  have win := real_window b m rfl rfl hB hD hw.disjoint hw.cap hw.pad.low J d W
    (rankCap K L) Z Δ ε hc hm s t ρ L htiny
  have hem := he' _ P d b _ _ ρ win.toCFrame hw.geom.hd hw.power hlow (log_cap hw hl) hw.cap hp win.labels
  have hfull := hch _ P d b _ _ ρ Z Δ win hw.geom.hd hw.power hlow hp
  have hRank : rankCap K L = depth L*K := Nat.mul_comm _ _
  change ‖middle b d S P (depth L*K)‖ ≤ _
  rw [← hRank]
  exact hfull.trans ((add_le_add_left hem _).trans (absorb_three hL _))

end
end SmoothPred.L5Box.Offset

end


section
namespace SmoothPred.L5Box.Offset
open Finset Real Filter L5 CResidual CResidual.C5 L5Kernel C4Cyclic TransitionMarkFibre D2 D5 D6
open scoped Classical ComplexConjugate Topology
noncomputable section
variable {K : ℕ} {A H η : ℝ}
open SignedBox MarkBox MarkBox.VZone

theorem cut_of_empty (hA : 1 ≤ A) (hH : 0 ≤ H)
    (hk : 2*(gapPower A 3+10) < d6ReuseExponent 1 K)
    (he : EmptyEstimate (gapPower A 3+10) H K) : CutProducer K A H := by
  intro Nbands _
  filter_upwards [eventual_physical_gate K Nbands, Branch.eventually_cut_delete hH A 3 K,
    eventually_witness_cut hA H K, eventual_middle hA hH hk he]
    with Y hg hdel hcut hmid x X hx T hT hcard b j c r _ hs _ _ hw
  let m := Offset.carrier b hw.geom.hB hw.geom.hN
  obtain ⟨Z,Δ,ε,hsp,hc,hm,htiny⟩ := hg x X hx T hT hcard m hs
  exact hcut b j c r hw Z Δ ε hsp (hdel b j c r hw Z Δ ε hsp)
    (hmid b j c r hw Z Δ ε hc hm htiny)

theorem long_of_empty (hη : 0 < η) (hη₁ : η < 1/4)
    (hA : 1 ≤ A) (hk' : 1 ≤ K) (hH : 0 ≤ H)
    (hk : 2*(gapPower A 3+10) < d6ReuseExponent 1 K)
    (he : EmptyEstimate (gapPower A 3+10) H K) :
    MarkedSmall η (1/10) K (MajorZone A) roughVaughanLong :=
  major_long_of_cut hη hη₁ hA hk' hH (cut_of_empty hA hH hk he)


end
end SmoothPred.L5Box.Offset

end


section
namespace SmoothPred.L5Box.Offset
open Finset Real Filter L5 TransitionMarkFibre D6
open scoped Classical Topology
noncomputable section



theorem select_major
    (hem : ∀ {E H : ℝ}, 0 ≤ E → 0 ≤ H → 2+E < H → ∀ K : ℕ, EmptyEstimate E H K)
    (η : ℝ) (hη : η ∈ Set.Ioo (0:ℝ) (1/4)) (A : ℝ) (hA : 1 ≤ A) :
    ∃ K : ℕ, 1≤K ∧ MarkedSmall η (1/10) K (MajorZone A) roughVaughanLong := by
  let E := gapPower A 3+10
  let H := E+3
  have he : 0 ≤ E := by unfold E gapPower fibreCost rectCost;linarith
  have hh : 0 ≤ H := by unfold H;linarith
  obtain ⟨K,hk,hr⟩ := d6_fixed_K_exists (E:=E) (by norm_num : (0:ℝ)<1)
  exact ⟨K,hk,long_of_empty hη.1 hη.2 hA hk hh
    (show 2*E < d6ReuseExponent 1 K by linarith) (hem he hh (by unfold H;linarith) K)⟩

end
end SmoothPred.L5Box.Offset

end
