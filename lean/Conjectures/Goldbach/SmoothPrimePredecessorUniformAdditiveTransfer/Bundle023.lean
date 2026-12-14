import Mathlib
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle022

section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset SmoothPred.D2 SmoothPred.D3 SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical
noncomputable section
variable {K J : ℕ} (m : MarkBox K)

def v1Level : ℕ := ⌊(m.B:ℝ)^((1:ℝ)/5)⌋₊
def v1Width : ℝ := (m.B:ℝ)^(-(7:ℝ)/10)
def v1Cap (J P : ℕ) : ℕ := m.v1Level*(P+1)^(K*J)

def v1LocalGate (μ : Fin K → ℕ → ℝ) (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ)
    (x : PhysicalState K J) : Prop :=
  firstGate m.v1Level m.v1Width x ∧ m.spacingGate μ Z Δ ε x

theorem v1LocalGate_shear (μ : Fin K → ℕ → ℝ) (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ)
    (k : ℤ) (x : PhysicalState K J) :
    m.v1LocalGate μ Z Δ ε (PhysicalWalk.shearState k x) ↔ m.v1LocalGate μ Z Δ ε x :=
  and_congr (firstGate_shear _ _ k x) (m.spacing_shear μ Z Δ ε k x)

theorem v1Width_pos : 0 < m.v1Width := by
  unfold v1Width
  have : (0:ℝ) < m.B := by exact_mod_cast (zero_lt_one.trans m.hB)
  positivity

theorem v1Width_small (hB : 32 ≤ m.B) : 2*m.v1Width ≤ 1/4 := by
  have h0 : (0:ℝ) < m.B := by exact_mod_cast (zero_lt_one.trans m.hB)
  have hB' : (32:ℝ) ≤ m.B := by exact_mod_cast hB
  have hpow : 8 ≤ (m.B:ℝ)^((7:ℝ)/10) := by
    calc
      (8:ℝ) = (2:ℝ)^((3:ℝ)) := by norm_num [Real.rpow_natCast]
      _ ≤ (2:ℝ)^((5:ℝ)*((7:ℝ)/10)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = (32:ℝ)^((7:ℝ)/10) := by
        rw [Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
        norm_num [Real.rpow_natCast]
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) hB' (by norm_num)
  unfold v1Width
  rw [neg_div,Real.rpow_neg h0.le]
  have h := (inv_le_inv₀ (by positivity : (0:ℝ) < (m.B:ℝ)^((7:ℝ)/10))
    (by norm_num : (0:ℝ) < 8)).2 hpow
  linarith

theorem v1FirstGrid_small {P Q : ℕ} (hQ : 0 < Q) (hB : 32 ≤ m.B)
    (hcap : (m.v1Cap J P:ℝ) ≤ 2*m.v1Width*Q) (l : SourceList K J) :
    ((firstGrid m.v1Level (m.v1Cap J P) Q m.v1Width l).card:ℝ)/(Q:ℝ) ≤
      20*(J+1:ℝ)^K*(m.B:ℝ)^(-(1:ℝ)/2) := by
  have h := firstGrid_card (W:=m.v1Level) hQ m.v1Width_pos (m.v1Width_small hB) hcap l
  have hW : (m.v1Level:ℝ) ≤ (m.B:ℝ)^((1:ℝ)/5) := by
    unfold v1Level
    exact Nat.floor_le (by positivity)
  have hB0 : (0:ℝ) < m.B := by exact_mod_cast (zero_lt_one.trans m.hB)
  refine h.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hW (by have hpos := m.v1Width_pos; positivity)) (by positivity)).trans_eq ?_)
  unfold v1Width
  calc
    _ = 20*(J+1:ℝ)^K*((m.B:ℝ)^(-(7:ℝ)/10)*(m.B:ℝ)^((1:ℝ)/5)) := by ring
    _ = _ := by rw [← Real.rpow_add hB0]; congr 2; norm_num

def v1Cells (P Q : ℕ) (μ : Fin K → ℕ → ℝ) (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ)
    (l : SourceList K J) : Finset ℕ :=
  if ∀ i j, l i j ≤ P then
    firstGrid m.v1Level (m.v1Cap J P) Q m.v1Width l ∪ m.badGrid μ Z Δ ε l Q
  else ∅

theorem v1Cells_subset (P Q : ℕ) (μ : Fin K → ℕ → ℝ) (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ)
    (l : SourceList K J) : m.v1Cells P Q μ Z Δ ε l ⊆ range Q := by
  unfold v1Cells
  split
  · exact union_subset (firstGrid_subset _ _ _ _ _) (m.badGrid_subset μ Z Δ ε l Q)
  · exact empty_subset _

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
    (hP : ∀ i p, p ∈ m.s i → p ≤ P)
    (μ : Fin K → ℕ → ℝ) (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ) :
    ∀ e ∈ m.badEdges J d P (m.v1LocalGate μ Z Δ ε),
      ∃ i ∈ m.v1Cells P Q μ Z Δ ε e.1.2,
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
  · exact Or.inl (firstGrid_mem m.v1Width_pos hbad hcan.1 hp (m.firstMultiplier_actual_cap hP hu) hi hρ')
  · exact Or.inr (badGrid_mem hbad hcan.1 hp hi hρ')

theorem Law.v1Cells_small {P Q : ℕ} (hQ : 0 < Q) (hB : 32 ≤ m.B)
    (hcap : (m.v1Cap J P:ℝ) ≤ 2*m.v1Width*Q)
    {μ : Fin K → ℕ → ℝ} {V : Fin K → ℝ} (hl : Law m μ V)
    (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ)
    (hΔ : ∀ i, 0 < Δ i) (hΔsmall : ∀ i, Δ i ≤ 1/4) (hε : ∀ i, 0 < ε i)
    (hm : ∀ (l : SourceList K J), (∀ i j, l i j ≤ P) →
      ∀ (I : Finset (Fin K)), ∀ hi : I.Nonempty,
      ∀ a ∈ keySet l (Z (I.max' hi)), ∀ t ∈ m.arrSpace Iᶜ,
        (a:ℝ)*(↑(∏ i, t i : ℕ):ℝ) ≤ Δ (I.max' hi)*Q)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hcost : ∀ i, (↑((J+1)^K*Z i:ℕ):ℝ)^2*(10*Δ i*Q)/ε i ≤ B)
    (l : SourceList K J) :
    ((m.v1Cells P Q μ Z Δ ε l).card:ℝ)/(Q:ℝ) ≤
      20*(J+1:ℝ)^K*(m.B:ℝ)^(-(1:ℝ)/2)+(2:ℝ)^K*B/Q := by
  unfold v1Cells
  split
  · rename_i hlist
    have hQ0 : (0:ℝ) < Q := by exact_mod_cast hQ
    have hc := card_union_le (firstGrid m.v1Level (m.v1Cap J P) Q m.v1Width l) (m.badGrid μ Z Δ ε l Q)
    have hc' : ((firstGrid m.v1Level (m.v1Cap J P) Q m.v1Width l ∪
        m.badGrid μ Z Δ ε l Q).card:ℝ) ≤
        ((firstGrid m.v1Level (m.v1Cap J P) Q m.v1Width l).card:ℝ) +
          ((m.badGrid μ Z Δ ε l Q).card:ℝ) := by exact_mod_cast hc
    refine (div_le_div_of_nonneg_right hc' hQ0.le).trans ?_
    rw [add_div]
    exact add_le_add (m.v1FirstGrid_small hQ hB hcap l)
      (div_le_div_of_nonneg_right (hl.badGrid_card l hQ hΔ hΔsmall hε (hm l hlist) hB0 hcost) hQ0.le)
  · simp only [card_empty,Nat.cast_zero,zero_div]
    positivity




end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset SmoothPred.D2 SmoothPred.D3 SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical
noncomputable section
variable {K J : ℕ} (m : MarkBox K)



theorem firstGate_eval (W : ℕ) (δ : ℝ) {x : PhysicalState K J} {w : Point}
    (hs : unitRow x.1 w) (hp : 0 < x.1.1) :
    firstGate W δ x ↔
      ∀ a ∈ firstMultipliers x.2 W, ∀ k : ℤ,
        δ < |(a:ℝ)*((w.1:ℝ)/x.1.1)-(k:ℝ)| := by
  constructor
  · exact fun h => h w hs
  · intro h w' hw' a ha k
    obtain ⟨z,rfl⟩ := (slide_iff hs).mp hw'
    have he : ((slide x.1 w z).1:ℝ)/x.1.1 = (w.1:ℝ)/x.1.1+(z:ℝ) := by
      have h : (x.1.1:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
      simp only [slide,Int.cast_add,Int.cast_mul]
      field_simp
    rw [he]
    have h' := h a ha (k-(a:ℤ)*z)
    have hd : (a:ℝ)*((w.1:ℝ)/x.1.1+(z:ℝ))-(k:ℝ) =
        (a:ℝ)*((w.1:ℝ)/x.1.1)-((k-(a:ℤ)*z:ℤ):ℝ) := by push_cast; ring
    rw [hd]
    exact h'



theorem v1LocalGate_pair_bound {d P Q : ℕ} (hd : 0 < d) (hQ : 0 < Q)
    (hP : ∀ i p, p ∈ m.s i → p ≤ P)
    (hQH : 32*m.H d ≤ Q) (hUV : m.U d ≤ (m.N+1)/2) (hdis : m.disjoint)
    (hB : 32 ≤ m.B) (hcap : (m.v1Cap J P:ℝ) ≤ 2*m.v1Width*Q)
    (μ : Fin K → ℕ → ℝ) (V : Fin K → ℝ) (hl : Law m μ V)
    (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ)
    (hΔ : ∀ i, 0 < Δ i) (hΔsmall : ∀ i, Δ i ≤ 1/4) (hε : ∀ i, 0 < ε i)
    (hm : ∀ (l : SourceList K J), (∀ i j, l i j ≤ P) →
      ∀ (I : Finset (Fin K)), ∀ hi : I.Nonempty,
      ∀ a ∈ keySet l (Z (I.max' hi)), ∀ t ∈ m.arrSpace Iᶜ,
        (a:ℝ)*(↑(∏ i, t i : ℕ):ℝ) ≤ Δ (I.max' hi)*Q)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hcost : ∀ i, (↑((J+1)^K*Z i:ℕ):ℝ)^2*(10*Δ i*Q)/ε i ≤ B)
    (t : ℝ) (a b ξ : ℕ → ℂ) {A F : ℝ} (hA0 : 0 ≤ A) (hF0 : 0 ≤ F)
    (hξ : ∀ n ∈ m.A, ‖ξ n‖ ≤ A)
    (hF : ∀ u ∈ m.complete J d, ‖m.onStates J d a b u‖ ≤ F) :
    ‖m.fullPair J d P V t a b ξ (m.complete J d) -
      m.fullPair J d P V t a b ξ (m.trimmed J d (m.v1LocalGate μ Z Δ ε))‖ ≤
      ((m.U d:ℝ)*(((m.N+1)/2:ℕ):ℝ)) * (32*F^2*A^2) *
        (4608*(20*(J+1:ℝ)^K*(m.B:ℝ)^(-(1:ℝ)/2)+(2:ℝ)^K*B/Q) +
          badEdgeGridError J V (edgeCodeCap K J P (m.H d)) Q (m.U d) ((P+1)^(K*(J+2)))) := by
  let good : PhysicalState K J → Prop := m.v1LocalGate μ Z Δ ε
  let cells (l : SourceList K J) := m.v1Cells P Q μ Z Δ ε l
  have hsmall := Law.v1Cells_small m hQ hB hcap hl Z Δ ε hΔ hΔsmall hε hm hB0 hcost
  have hV := fun i => (hl.positive i).le
  have hn := Law.actual_density_sum m hl
  refine (m.fullPair_trimmed_grid_budget hd hQ hP hQH hUV (good:=good) hdis cells
    (by positivity) (fun l => m.v1Cells_subset P Q μ Z Δ ε l) hsmall
    (m.actual_v1_grid_cover hd hQ hP μ Z Δ ε) (fun _ hc => m.edgeTagProd_le_pow hP hdis hc)
    V hV hn t a b ξ hA0 hF0 hξ hF).trans ?_
  apply mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
  have h := m.edgeCode_count_cap (good:=good) hd hP
  unfold badEdgeGridError edgeCodeCap
  have h1 : 0 ≤ edgeRawMass J V := by unfold edgeRawMass; positivity
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast h) h1) (by positivity))
    (by positivity)



end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.V5
open Real SmoothPred.D2 SmoothPred.D5
noncomputable section

def latX (σ : ℝ) (z : Point) : ℝ := (z.1:ℝ)+(z.2:ℝ)*σ
def latY (B : ℝ) (z : Point) : ℝ := (z.2:ℝ)/B
def latSize (σ B : ℝ) (z : Point) : ℝ := max |latX σ z| |latY B z|



def GoodSlope (σ B : ℝ) : Prop :=
  ∀ (q : ℕ), 0 < q → (q:ℝ) ≤ B^((1:ℝ)/5) → ∀ p : ℤ,
    B^(-(7:ℝ)/10) < |(q:ℝ)*σ-(p:ℝ)|

theorem short_primitive (σ B : ℝ) (hB : 1 ≤ B) (hgood : GoodSlope σ B) :
    ∃ a : Point, IsCoprime a.1 a.2 ∧
      B^(-(4:ℝ)/5) ≤ latSize σ B a ∧
      latSize σ B a ≤ 2 / sqrt B := by
  have hB0 : 0 < B := by linarith
  have hS : 0 < sqrt B := sqrt_pos.2 hB0
  have hS1 : 1 ≤ sqrt B := by rw [sqrt_eq_rpow]; exact one_le_rpow hB (by norm_num)
  let Q := ⌈sqrt B⌉₊
  have hQ : 0 < Q := Nat.ceil_pos.mpr hS
  have hQlo : sqrt B ≤ (Q:ℝ) := Nat.le_ceil _
  have hQhi : (Q:ℝ) ≤ 2*sqrt B := by
    have hh := Nat.ceil_lt_add_one hS.le
    change (Q:ℝ)<sqrt B+1 at hh
    linarith only [hh,hS1]
  obtain ⟨u,hu,hud⟩ := Real.exists_rat_abs_sub_le_and_den_le σ hQ
  let a : Point := (-u.num,(u.den:ℤ))
  have hd : (0:ℝ) < u.den := Nat.cast_pos.mpr u.pos
  have hax : |latX σ a| = |(u.den:ℝ)*σ-(u.num:ℝ)| := by
    unfold latX a
    push_cast
    congr 1
    ring
  have hay : |latY B a| = (u.den:ℝ)/B := by
    unfold latY a
    push_cast
    exact abs_of_nonneg (by positivity)
  have hsmallx : |latX σ a| ≤ 1/sqrt B := by
    rw [hax]
    have hd' : 0 < ((Q:ℝ)+1)*(u.den:ℝ) := by positivity
    rw [Rat.cast_def] at hu
    have h₀ := mul_le_mul_of_nonneg_left hu hd.le
    have heq : (u.den:ℝ)*|σ-(u.num:ℝ)/(u.den:ℝ)| =
        |(u.den:ℝ)*σ-(u.num:ℝ)| := by
      conv_lhs => lhs; rw [← abs_of_pos hd]
      rw [← abs_mul]
      congr 1
      rw [mul_sub,mul_comm (u.den:ℝ) ((u.num:ℝ)/(u.den:ℝ)),div_mul_cancel₀ _ hd.ne']
    have heq' : (u.den:ℝ)*(1/(((Q:ℝ)+1)*(u.den:ℝ))) = 1/((Q:ℝ)+1) := by
      have hq : (Q:ℝ)+1 ≠ 0 := by positivity
      field_simp [hq,hd.ne']
    rw [heq,heq'] at h₀
    exact h₀.trans (one_div_le_one_div_of_le hS (by linarith only [hQlo]))
  have hsmally : |latY B a| ≤ 2/sqrt B := by
    rw [hay]
    have h₀ : (u.den:ℝ) ≤ 2*sqrt B := (Nat.cast_le.mpr hud).trans hQhi
    refine (div_le_div_of_nonneg_right h₀ hB0.le).trans_eq ?_
    calc
      2*sqrt B/B = 2*sqrt B/(sqrt B)^2 := by rw [sq_sqrt hB0.le]
      _ = 2/sqrt B := by field_simp
  refine ⟨a,(IsCoprime.neg_left_iff _ _).2 u.isCoprime_num_den,?_,?_⟩
  · unfold latSize
    by_cases hq : (u.den:ℝ) ≤ B^((1:ℝ)/5)
    · refine (rpow_le_rpow_of_exponent_le hB (show -(4:ℝ)/5 ≤ -(7:ℝ)/10 by norm_num)).trans
        ((?_ : B^(-(7:ℝ)/10) ≤ |latX σ a|).trans (le_max_left _ _))
      rw [hax]
      exact (hgood u.den u.pos hq u.num).le
    · refine le_trans ?_ (le_max_right _ _)
      rw [hay,show -(4:ℝ)/5=(1:ℝ)/5-1 by norm_num,rpow_sub hB0,rpow_one]
      exact div_le_div_of_nonneg_right (le_of_not_ge hq) hB0.le
  · unfold latSize
    exact max_le (hsmallx.trans (div_le_div_of_nonneg_right (by norm_num) hS.le)) hsmally


end
end SmoothPred.V5

end


section
namespace SmoothPred.V5
open Real SmoothPred.D2 SmoothPred.D5
noncomputable section

private theorem nearest_integer (x : ℝ) :
    ∃ k : ℤ, |x-(k:ℝ)| ≤ 1/2 := by
  let k := ⌊x+1/2⌋
  have h1 : (k:ℝ) ≤ x+1/2 := Int.floor_le _
  have h2 : x+1/2 < (k:ℝ)+1 := Int.lt_floor_add_one _
  exact ⟨k,abs_le.mpr ⟨by linarith,by linarith⟩⟩

private theorem reduce_large (x y c d : ℝ) (hx : 0 < |x|) (hxy : |y| ≤ |x|) :
    ∃ k : ℤ, |c-(k:ℝ)*x| ≤ |x| /2 ∧
      |d-(k:ℝ)*y| ≤ |x*d-y*c| /|x|+|x| /2 := by
  obtain ⟨k,hk⟩ := nearest_integer (c/x)
  have hx0 : x ≠ 0 := by exact abs_pos.mp hx
  have hfirst : |c-(k:ℝ)*x| ≤ |x| /2 := by
    have heq : c-(k:ℝ)*x = (c/x-(k:ℝ))*x := by
      rw [sub_mul,div_mul_cancel₀ _ hx0]
    rw [heq,abs_mul]
    calc
      _ ≤ (1/2)*|x| := mul_le_mul_of_nonneg_right hk hx.le
      _ = _ := by ring
  refine ⟨k,hfirst,?_⟩
  have heq : x*(d-(k:ℝ)*y) = (x*d-y*c)+y*(c-(k:ℝ)*x) := by ring
  have hsecond : |d-(k:ℝ)*y| *|x| ≤ |x*d-y*c|+|x| *(|x| /2) := by
    calc
      _ = |x*(d-(k:ℝ)*y)| := by rw [abs_mul,mul_comm]
      _ ≤ |x*d-y*c|+|y*(c-(k:ℝ)*x)| := by rw [heq]; exact abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul]
        gcongr
  have h := (le_div_iff₀ hx).2 hsecond
  rw [add_div,mul_comm |x| (|x| /2),mul_div_cancel_right₀ _ hx.ne'] at h
  exact h


theorem reduced_pair (x y c d : ℝ) (h : 0 < max |x| |y|) :
    ∃ k : ℤ, max |c-(k:ℝ)*x| |d-(k:ℝ)*y| ≤
      |x*d-y*c| /(max |x| |y|)+(max |x| |y|)/2 := by
  by_cases hxy : |y| ≤ |x|
  · rw [max_eq_left hxy] at h ⊢
    obtain ⟨k,hk,hl⟩ := reduce_large x y c d h hxy
    exact ⟨k,max_le (hk.trans (le_add_of_nonneg_left (by positivity))) hl⟩
  · have hyx := le_of_not_ge hxy
    rw [max_eq_right hyx] at h ⊢
    obtain ⟨k,hk,hl⟩ := reduce_large y x d c h hyx
    rw [show y*c-x*d = -(x*d-y*c) by ring,abs_neg] at hl
    exact ⟨k,max_le hl (hk.trans (le_add_of_nonneg_left (by positivity)))⟩

theorem lat_covolume {a b : Point} (h : unitRow a b) (σ B : ℝ) (hB : 0 < B) :
    latX σ a*latY B b-latY B a*latX σ b = 1/B := by
  have h' : (a.1:ℝ)*(b.2:ℝ)-(a.2:ℝ)*(b.1:ℝ) = 1 := by
    unfold unitRow at h
    exact_mod_cast h
  unfold latX latY
  field_simp
  linear_combination h'



theorem integral_reduce (σ B : ℝ) (hB : 0 < B) (a : Point)
    (ha : IsCoprime a.1 a.2) (hlen : 0 < latSize σ B a) :
    ∃ b : Point, unitRow a b ∧
      latSize σ B b ≤ 1/(B*latSize σ B a) + latSize σ B a/2 := by
  let b := SmoothPred.TransitionMarkFibre.MarkBox.companion a
  have hb := SmoothPred.TransitionMarkFibre.MarkBox.companion_unit ha
  have hc := lat_covolume (show unitRow a b from hb) σ B hB
  obtain ⟨k,hk⟩ := reduced_pair (latX σ a) (latY B a) (latX σ b) (latY B b) hlen
  let u : Point := (b.1-k*a.1,b.2-k*a.2)
  have hu : unitRow a u := by
    unfold unitRow u
    unfold unitRow at hb
    change a.1*b.2-a.2*b.1=1 at hb
    dsimp only
    linear_combination hb
  have hx : latX σ u = latX σ b-(k:ℝ)*latX σ a := by
    simp only [latX,u,Int.cast_sub,Int.cast_mul]
    ring
  have hy : latY B u = latY B b-(k:ℝ)*latY B a := by
    simp only [latY,u,Int.cast_sub,Int.cast_mul]
    ring
  refine ⟨u,hu,?_⟩
  unfold latSize
  rw [← hx,← hy,hc,abs_of_nonneg (by positivity : 0≤1/B),div_div] at hk
  exact hk


end
end SmoothPred.V5

end


section
namespace SmoothPred.V5
open Real SmoothPred.D2 SmoothPred.D5
noncomputable section

structure RectBasis (σ B : ℝ) where
  a : Point
  b : Point
  A1 : ℝ
  A2 : ℝ
  unit : unitRow a b
  area : A1*A2=B
  lo1 : B^((1:ℝ)/10) ≤ A1
  lo2 : B^((1:ℝ)/10) ≤ A2
  hi1 : A1 ≤ B^((4:ℝ)/5)
  hi2 : A2 ≤ 2*sqrt B
  aSmall : latSize σ B a ≤ 1/A1
  bSmall : latSize σ B b ≤ 3/A2

set_option maxHeartbeats 1000000 in
theorem exists_rectBasis (σ B : ℝ) (hB : 32 ≤ B) (hgood : GoodSlope σ B) :
    Nonempty (RectBasis σ B) := by
  have hB1 : 1 ≤ B := by linarith
  have hB0 : 0 < B := by linarith
  have hS : 0 < sqrt B := sqrt_pos.2 hB0
  obtain ⟨a,ha,hlo,hhi⟩ := short_primitive σ B hB1 hgood
  let len := latSize σ B a
  have hlen : 0 < len := (rpow_pos_of_pos hB0 _).trans_le hlo
  obtain ⟨b,hab,hb⟩ := integral_reduce σ B hB0 a ha hlen
  have hlen2 : len^2 ≤ 4/B := by
    have h := pow_le_pow_left₀ hlen.le hhi 2
    have h' : (2/sqrt B)^2 = 4/B := by rw [div_pow,sq_sqrt hB0.le]; norm_num
    change len^2 ≤ _ at h
    rwa [h'] at h
  have hb' : latSize σ B b ≤ 3/(B*len) := by
    refine hb.trans ?_
    have hp : 0 < B*len := mul_pos hB0 hlen
    apply (le_div_iff₀ hp).2
    have h₂ := (le_div_iff₀ hB0).1 hlen2
    rw [add_mul,div_mul_cancel₀ _ hp.ne']
    nlinarith only [h₂]
  have h2 : 2 ≤ B^((1:ℝ)/5) := by
    have h := rpow_le_rpow (by norm_num : (0:ℝ)≤32) hB (by norm_num : (0:ℝ)≤1/5)
    rwa [show (32:ℝ)=(2:ℝ)^(5:ℝ) by norm_num,← rpow_mul (by norm_num : (0:ℝ)≤2),
      show (5:ℝ)*(1/5)=1 by norm_num,rpow_one] at h
  refine ⟨⟨a,b,1/len,B*len,hab,?_,?_,?_,?_,?_,?_,hb'⟩⟩
  · field_simp
  · apply (le_div_iff₀ hlen).2
    have hy : 2 ≤ B^((2:ℝ)/5) := h2.trans (rpow_le_rpow_of_exponent_le hB1 (by norm_num))
    have hz : 2*B^((1:ℝ)/10) ≤ sqrt B := by
      have h := mul_le_mul_of_nonneg_right hy (show 0≤B^((1:ℝ)/10) by positivity)
      rwa [← rpow_add hB0,show (2:ℝ)/5+1/10=1/2 by norm_num,← sqrt_eq_rpow] at h
    calc
      _ ≤ B^((1:ℝ)/10)*(2/sqrt B) :=
        mul_le_mul_of_nonneg_left hhi (by positivity)
      _ = (2*B^((1:ℝ)/10))/sqrt B := by ring
      _ ≤ 1 := (div_le_one hS).2 hz
  · calc
      _ ≤ B^((1:ℝ)/5) := rpow_le_rpow_of_exponent_le hB1 (by norm_num)
      _ = B*B^(-(4:ℝ)/5) := by
        nth_rw 2 [← rpow_one B]
        rw [← rpow_add hB0,show (1:ℝ)+ -(4:ℝ)/5=1/5 by norm_num]
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo hB0.le
  · calc
      _ ≤ 1/B^(-(4:ℝ)/5) := one_div_le_one_div_of_le (by positivity) hlo
      _ = _ := by rw [show -(4:ℝ)/5= -(4/5) by ring,rpow_neg hB0.le,one_div,inv_inv]
  · have hh := mul_le_mul_of_nonneg_left hhi hB0.le
    refine hh.trans_eq ?_
    calc
      B*(2/sqrt B) = (sqrt B)^2*(2/sqrt B) := by rw [sq_sqrt hB0.le]
      _ = _ := by field_simp
  · exact le_of_eq (by simp [len])



set_option maxHeartbeats 1000000 in
theorem lat_det (σ B : ℝ) (a b : Point) (_hB : 0 < B) :
    latX σ a*latY B b-latY B a*latX σ b = (crossV a b:ℝ)/B := by
  unfold latX latY crossV
  push_cast
  ring

set_option maxHeartbeats 1000000 in
private theorem lat_det_bound (σ B : ℝ) (a b : Point) (hB : 0 < B)
    {A D : ℝ} (ha : latSize σ B a ≤ A) (hb : latSize σ B b ≤ D) :
    |(crossV a b:ℝ)| ≤ 2*B*A*D := by
  have hxA : |latX σ a| ≤ A := (le_max_left _ _).trans ha
  have hyA : |latY B a| ≤ A := (le_max_right _ _).trans ha
  have hxD : |latX σ b| ≤ D := (le_max_left _ _).trans hb
  have hyD : |latY B b| ≤ D := (le_max_right _ _).trans hb
  have h : |(crossV a b:ℝ)/B| ≤ 2*A*D := by
    rw [← lat_det σ B a b hB]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul]
    have h₁ := mul_le_mul hxA hyD (abs_nonneg _) ((abs_nonneg _).trans hxA)
    have h₂ := mul_le_mul hyA hxD (abs_nonneg _) ((abs_nonneg _).trans hyA)
    nlinarith only [h₁,h₂]
  rw [abs_div,abs_of_pos hB] at h
  have hh := (div_le_iff₀ hB).1 h
  exact hh.trans_eq (by ring)

set_option maxHeartbeats 1000000 in
theorem RectBasis.coordinates {σ B : ℝ} (H : RectBasis σ B) (hB : 0 < B)
    {Z : ℝ} (p : Point) (hp : latSize σ B p ≤ Z) :
    ∃ h : Point, p = place H.a H.b h ∧
      |(h.1:ℝ)| ≤ 6*Z*H.A1 ∧ |(h.2:ℝ)| ≤ 2*Z*H.A2 := by
  let h := extract H.a H.b p
  have ha : 0 < H.A1 := (rpow_pos_of_pos hB _).trans_le H.lo1
  have hb : 0 < H.A2 := (rpow_pos_of_pos hB _).trans_le H.lo2
  refine ⟨h,(place_extract H.unit _).symm, ?_,?_⟩
  · have he : h.1 = crossV p H.b := by unfold h extract crossV; ring
    rw [he]
    refine (lat_det_bound σ B p H.b hB hp H.bSmall).trans_eq ?_
    field_simp [ha.ne',hb.ne']
    nlinarith only [congrArg (fun t : ℝ => t*Z) H.area]
  · have he : h.2 = crossV H.a p := rfl
    rw [he]
    refine (lat_det_bound σ B H.a p hB H.aSmall hp).trans_eq ?_
    field_simp [ha.ne',hb.ne']
    nlinarith only [congrArg (fun t : ℝ => t*Z) H.area]

set_option maxHeartbeats 1000000 in
theorem RectBasis.linear_form {σ B : ℝ} (H : RectBasis σ B) (hB : 0 < B) :
    ∃ u v : ℝ, |u| ≤ 1 ∧ |v| ≤ 3 ∧ ∀ h : Point,
      latX σ (place H.a H.b h) = u*((h.1:ℝ)/H.A1)+v*((h.2:ℝ)/H.A2) := by
  have ha : 0 < H.A1 := (rpow_pos_of_pos hB _).trans_le H.lo1
  have hb : 0 < H.A2 := (rpow_pos_of_pos hB _).trans_le H.lo2
  refine ⟨H.A1*latX σ H.a,H.A2*latX σ H.b,?_,?_,?_⟩
  · rw [abs_mul,abs_of_pos ha,mul_comm]
    exact (le_div_iff₀ ha).mp ((le_max_left _ _).trans H.aSmall)
  · rw [abs_mul,abs_of_pos hb,mul_comm]
    exact (le_div_iff₀ hb).mp ((le_max_left _ _).trans H.bSmall)
  · intro h
    simp only [latX,place,Int.cast_add,Int.cast_mul]
    field_simp
    <;> ring




end
end SmoothPred.V5

end


section
section
open Finset
open scoped BigOperators

namespace SmoothPred.L5


def residueCount (L R m a : ℕ) : ℕ :=
  ((Ioc L R).filter (fun h => h ≡ a [MOD m])).card


theorem residueCount_discrepancy {L R m a : ℕ} (hLR : L ≤ R) (hm : 0 < m) :
    |(residueCount L R m a : ℝ) - ((R : ℝ) - L) / m| ≤ 1 := by
  let x : ℚ := ((L : ℚ) - a) / m
  let y : ℚ := ((R : ℚ) - a) / m
  have hxy : x ≤ y := by
    dsimp [x,y]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact sub_le_sub_right (by exact_mod_cast hLR) _
  have hf : (residueCount L R m a : ℤ) = ⌊y⌋ - ⌊x⌋ := by
    unfold residueCount
    rw [Nat.Ioc_filter_modEq_card L R hm a]
    exact max_eq_left (sub_nonneg.mpr (Int.floor_mono hxy))
  have hf' : (residueCount L R m a : ℝ) = (⌊y⌋ : ℤ) - ((⌊x⌋ : ℤ) : ℝ) := by
    exact_mod_cast hf
  have hx1 : ((⌊x⌋ : ℤ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast Int.floor_le x
  have hx2 : (x : ℝ) < ((⌊x⌋ : ℤ) : ℝ) + 1 := by exact_mod_cast Int.lt_floor_add_one x
  have hy1 : ((⌊y⌋ : ℤ) : ℝ) ≤ (y : ℝ) := by exact_mod_cast Int.floor_le y
  have hy2 : (y : ℝ) < ((⌊y⌋ : ℤ) : ℝ) + 1 := by exact_mod_cast Int.lt_floor_add_one y
  have he : ((R : ℝ) - L) / m = (y : ℝ) - (x : ℝ) := by
    simp only [x,y,Rat.cast_div,Rat.cast_sub,Rat.cast_natCast]
    rw [← sub_div]; ring
  rw [hf', he, abs_le]
  constructor <;> linarith



theorem divisible_residue_crt {m q a h : ℕ} (hc : m.Coprime q) :
    (h ≡ a [MOD m] ∧ q ∣ h) ↔ h ≡ (Nat.chineseRemainder hc a 0) [MOD m*q] := by
  let r := Nat.chineseRemainder hc a 0
  constructor
  · rintro ⟨hm,hq⟩
    exact Nat.chineseRemainder_modEq_unique hc hm (Nat.modEq_zero_iff_dvd.mpr hq)
  · intro hh
    exact ⟨(hh.of_dvd (dvd_mul_right m q)).trans r.prop.1,
      Nat.modEq_zero_iff_dvd.mp ((hh.of_dvd (dvd_mul_left q m)).trans r.prop.2)⟩

def jointCount (L R m a q : ℕ) : ℕ :=
  ((Ioc L R).filter (fun h => h ≡ a [MOD m] ∧ q ∣ h)).card

private theorem jointCount_eq {L R m a q : ℕ} (hc : m.Coprime q) :
    jointCount L R m a q = residueCount L R (m*q) (Nat.chineseRemainder hc a 0) := by
  unfold jointCount residueCount
  congr 1
  ext h
  simp only [mem_filter, divisible_residue_crt hc]


theorem divisible_residue_centered_discrepancy {L R m a q : ℕ}
    (hLR : L ≤ R) (hm : 0 < m) (hq : 0 < q) (hc : m.Coprime q) :
    |(jointCount L R m a q : ℝ) - (residueCount L R m a : ℝ) / q| ≤
      1 + 1 / (q : ℝ) := by
  have h := residueCount_discrepancy (a := a) hLR hm
  have hg := residueCount_discrepancy (a := (Nat.chineseRemainder hc a 0 : ℕ)) hLR (Nat.mul_pos hm hq)
  rw [← jointCount_eq hc] at hg
  have hpos : (0 : ℝ) < q := by exact_mod_cast hq
  let x : ℝ := ((R : ℝ) - L) / m
  have hx : ((R : ℝ) - L) / ((m*q : ℕ) : ℝ) = x / q := by
    rw [Nat.cast_mul, div_mul_eq_div_div]
  rw [hx] at hg
  have hsub : (jointCount L R m a q : ℝ) - (residueCount L R m a : ℝ) / q =
      ((jointCount L R m a q : ℝ) - x / q) +
        (x - (residueCount L R m a : ℝ))/q := by rw [sub_div]; ring
  rw [hsub]
  refine (abs_add_le ..).trans (add_le_add hg ?_)
  rw [abs_div, abs_of_pos hpos, abs_sub_comm]
  exact div_le_div_of_nonneg_right h hpos.le



noncomputable def centeredOnResidue (I : Finset ℕ) (m a h : ℕ) : ℝ :=
  if h ≡ a [MOD m] then ∑ q ∈ I, ((if q ∣ h then (1 : ℝ) else 0) - 1 / q)
  else 0

private theorem count_eq_indicator_sum (S : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (∑ h ∈ S, if p h then (1 : ℝ) else 0) = (S.filter p).card := by
  rw [← sum_filter]
  simp

private theorem sum_centeredOnResidue_eq {I : Finset ℕ} {L R m a : ℕ} :
    (∑ h ∈ Ioc L R, centeredOnResidue I m a h) =
      ∑ q ∈ I, ((jointCount L R m a q : ℝ) - (residueCount L R m a : ℝ) / q) := by
  unfold centeredOnResidue
  calc
    _ = ∑ h ∈ Ioc L R, ∑ q ∈ I,
        if h ≡ a [MOD m] then ((if q ∣ h then (1 : ℝ) else 0) - 1 / q) else 0 := by
      exact sum_congr rfl fun h _ => by by_cases hh : h ≡ a [MOD m] <;> simp [hh]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun q _ => ?_
      have hexp (h : ℕ) : (if h ≡ a [MOD m] then ((if q ∣ h then (1 : ℝ) else 0) - 1 / q) else 0)
        = (if h ≡ a [MOD m] ∧ q ∣ h then (1 : ℝ) else 0) -
          (if h ≡ a [MOD m] then (1 : ℝ) else 0) / q := by
        by_cases hh : h ≡ a [MOD m] <;> simp [hh]
      simp_rw [hexp, sum_sub_distrib, div_eq_mul_inv, ← sum_mul, count_eq_indicator_sum]
      rfl



theorem centered_progression_partial_sum (I : Finset ℕ) {L R m a : ℕ}
    (hLR : L ≤ R) (hm : 0 < m)
    (hI : ∀ q ∈ I, 0 < q ∧ m.Coprime q) :
    |∑ h ∈ Ioc L R, centeredOnResidue I m a h| ≤ (I.card : ℝ) + ∑ q ∈ I, (1 : ℝ) / q := by
  rw [sum_centeredOnResidue_eq]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ q ∈ I, (1 + 1 / (q : ℝ)) := sum_le_sum fun q hq =>
      divisible_residue_centered_discrepancy hLR hm (hI q hq).1 (hI q hq).2
    _ = _ := by simp [sum_add_distrib]



theorem discrete_abel_bound {L R : ℕ} (hLR : L < R) (u : ℕ → ℝ) (W : ℕ → ℂ)
    (C : ℝ) (hp : ∀ t, L ≤ t → t ≤ R → |∑ h ∈ Ioc L t, u h| ≤ C) :
    ‖∑ h ∈ Ioc L R, W h * (u h : ℂ)‖ ≤
      C * (‖W R‖ + ∑ h ∈ Ioc L (R-1), ‖W (h+1) - W h‖) := by
  let pre (t : ℕ) : ℂ := ((∑ h ∈ Ioc L t, u h : ℝ) : ℂ)
  let g (h : ℕ) : ℂ := if L < h then (u h : ℂ) else 0
  have hg (t : ℕ) : (∑ h ∈ range (t+1), g h) = pre t := by
    have hset : ((range (t+1)).filter fun h => L < h) = Ioc L t := by
      ext h
      simp only [mem_filter, mem_range, mem_Ioc, Nat.lt_succ_iff, and_comm]
    change (∑ h ∈ range (t+1), if L < h then (u h : ℂ) else 0) = _
    rw [← sum_filter, hset]
    exact (Complex.ofReal_sum _ _).symm
  have hg' : (∑ h ∈ Ioc L R, W h * g h) = ∑ h ∈ Ioc L R, W h * (u h : ℂ) :=
    sum_congr rfl fun h hh => by simp [g, (mem_Ioc.mp hh).1]
  have hpre (t : ℕ) (ht : L ≤ t) (htR : t ≤ R) : ‖pre t‖ ≤ C := by
    change ‖((∑ h ∈ Ioc L t, u h : ℝ) : ℂ)‖ ≤ C
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hp t ht htR
  have hz : pre L = 0 := by simp [pre]
  have ha := sum_Ioc_by_parts (R := ℂ) W g hLR
  simp only [smul_eq_mul, hg, hg', hz, mul_zero, sub_zero] at ha
  rw [ha]
  refine (norm_sub_le ..).trans ?_
  calc
    _ ≤ ‖W R‖ * C + ∑ h ∈ Ioc L (R-1), ‖W (h+1)-W h‖ * C := by
      rw [Complex.norm_mul]
      refine add_le_add (mul_le_mul_of_nonneg_left (hpre R hLR.le le_rfl) (norm_nonneg _))
        ((norm_sum_le _ _).trans ?_)
      exact sum_le_sum fun h hh => by
        rw [Complex.norm_mul]
        have hs := (mem_Ioc.mp hh)
        exact mul_le_mul_of_nonneg_left (hpre h hs.1.le (hs.2.trans (Nat.sub_le ..))) (norm_nonneg _)
    _ = _ := by rw [← sum_mul]; ring

theorem centered_progression_abel (I : Finset ℕ) {L R m a : ℕ}
    (hLR : L < R) (hm : 0 < m) (hI : ∀ q ∈ I, 0 < q ∧ m.Coprime q)
    (W : ℕ → ℂ) :
    ‖∑ h ∈ Ioc L R, W h * (centeredOnResidue I m a h : ℂ)‖ ≤
      ((I.card : ℝ) + ∑ q ∈ I, (1 : ℝ) / q) *
        (‖W R‖ + ∑ h ∈ Ioc L (R-1), ‖W (h+1) - W h‖) :=
  discrete_abel_bound hLR _ W _ fun _ ht _ => centered_progression_partial_sum I ht hm hI


noncomputable def mellinPhase (v : ℝ) (h : ℕ) : ℂ :=
  Complex.exp (((v * Real.log h : ℝ) : ℂ) * Complex.I)

theorem mellinPhase_norm (v : ℝ) (h : ℕ) : ‖mellinPhase v h‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem exp_I_lipschitz_two (x y : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I)‖ ≤ 2 * |x-y| := by
  by_cases h : |x-y| ≤ 1
  · have he :
        Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I) =
          Complex.exp ((y : ℂ) * Complex.I) *
            (Complex.exp (((x-y : ℝ) : ℂ) * Complex.I) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    have hn : ‖(((x-y : ℝ) : ℂ) * Complex.I)‖ = |x-y| := by
      rw [Complex.norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [he, Complex.norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, ← hn]
    exact Complex.norm_exp_sub_one_le (hn.symm ▸ h)
  · refine (norm_sub_le ..).trans ?_
    rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
    linarith

private theorem mellinPhase_step (v : ℝ) {h : ℕ} (hh : 0 < h) :
    ‖mellinPhase v (h+1) - mellinPhase v h‖ ≤
      2 * |v| * (Real.log (h+1 : ℕ) - Real.log h) := by
  unfold mellinPhase
  have hl : Real.log h ≤ Real.log (h+1 : ℕ) :=
    Real.strictMonoOn_log.monotoneOn (by exact_mod_cast hh : (0:ℝ) < h)
      (by positivity : (0:ℝ) < ((h+1:ℕ):ℝ))
      (by exact_mod_cast Nat.le_succ h)
  refine (exp_I_lipschitz_two _ _).trans_eq ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr hl), mul_assoc]



theorem mellinPhase_variation (v : ℝ) {L R : ℕ} (hLR : L < R) :
    (∑ h ∈ Ioc L (R-1), ‖mellinPhase v (h+1) - mellinPhase v h‖) ≤
      2 * |v| * Real.log ((R:ℝ) / (L+1)) := by
  have he : Ioc L (R-1) = Ico (L+1) R := by
    ext n
    simp only [mem_Ioc, mem_Ico]
    omega
  rw [he]
  calc
    _ ≤ ∑ h ∈ Ico (L+1) R, 2 * |v| * (Real.log (h+1:ℕ) - Real.log h) :=
      sum_le_sum fun h hh => mellinPhase_step v (by have := (mem_Ico.mp hh).1; omega)
    _ = _ := by
      rw [← mul_sum, sum_Ico_sub (fun h : ℕ => Real.log h) hLR,
        Real.log_div (by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt hLR))) (by positivity)]
      simp only [Nat.cast_succ]



theorem centered_progression_mellin (I : Finset ℕ) {L R m a : ℕ}
    (hLR : L < R) (hm : 0 < m) (hI : ∀ q ∈ I, 0 < q ∧ m.Coprime q) (v : ℝ) :
    ‖∑ h ∈ Ioc L R, mellinPhase v h * (centeredOnResidue I m a h : ℂ)‖ ≤
      ((I.card : ℝ) + ∑ q ∈ I, (1 : ℝ) / q) *
        (1 + 2 * |v| * Real.log ((R:ℝ) / (L+1))) := by
  refine (centered_progression_abel I hLR hm hI (mellinPhase v)).trans ?_
  rw [mellinPhase_norm]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mellinPhase_variation v hLR))
    (add_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity))



theorem periodic_sieve_progression_iff {m a f w h : ℕ}
    (hwa : w ≡ a [MOD m]) (hwf : f ∣ w) :
    (h ≡ a [MOD m] ∧ f ∣ h) ↔ h ≡ w [MOD m.lcm f] := by
  rw [← Nat.modEq_and_modEq_iff_modEq_lcm]
  constructor
  · rintro ⟨ha,hf⟩
    exact ⟨ha.trans hwa.symm, (Nat.modEq_zero_iff_dvd.mpr hf).trans
      (Nat.modEq_zero_iff_dvd.mpr hwf).symm⟩
  · rintro ⟨ha,hf⟩
    exact ⟨ha.trans hwa, Nat.modEq_zero_iff_dvd.mp
      (hf.trans (Nat.modEq_zero_iff_dvd.mpr hwf))⟩




theorem centered_progression_mellin_family {J : Type*} (progressions : Finset J)
    (I : Finset ℕ) {L R : ℕ} (hLR : L < R) (m a : J → ℕ) (coeff : J → ℂ)
    (hm : ∀ j ∈ progressions, 0 < m j)
    (hI : ∀ j ∈ progressions, ∀ q ∈ I, 0 < q ∧ (m j).Coprime q) (v : ℝ) :
    ‖∑ j ∈ progressions, coeff j *
      (∑ h ∈ Ioc L R, mellinPhase v h * (centeredOnResidue I (m j) (a j) h : ℂ))‖ ≤
      (∑ j ∈ progressions, ‖coeff j‖) * (((I.card : ℝ) + ∑ q ∈ I, (1 : ℝ) / q) *
        (1 + 2 * |v| * Real.log ((R:ℝ) / (L+1)))) := by
  refine (norm_sum_le ..).trans ?_
  rw [sum_mul]
  exact sum_le_sum fun j hj => by
    rw [Complex.norm_mul]
    exact mul_le_mul_of_nonneg_left (centered_progression_mellin I hLR (hm j hj) (hI j hj) v)
      (norm_nonneg _)

end SmoothPred.L5
end


section
open Finset
open scoped BigOperators

namespace SmoothPred.Bonferroni

noncomputable def elementary {α : Type*} (S : Finset α) (x : α → ℝ) (j : ℕ) : ℝ :=
  ∑ T ∈ S.powersetCard j, ∏ p ∈ T, x p

noncomputable def trunc {α : Type*} (S : Finset α) (x : α → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ range (k+1), (-1:ℝ)^j * elementary S x j

private theorem elementary_zero {α : Type*} (S : Finset α) (x : α → ℝ) :
    elementary S x 0 = 1 := by simp [elementary,powersetCard_zero]

private theorem elementary_empty_succ {α : Type*} (x : α → ℝ) (j : ℕ) :
    elementary (∅ : Finset α) x (j+1) = 0 := by
  rw [elementary, powersetCard_eq_empty.mpr (by simp), sum_empty]

private theorem elementary_nonnegative {α : Type*} {S : Finset α} {x : α → ℝ}
    (hx : ∀ a ∈ S, 0 ≤ x a) (j : ℕ) : 0 ≤ elementary S x j := by
  exact sum_nonneg fun T hT => prod_nonneg fun a ha => hx a ((mem_powersetCard.mp hT).1 ha)

private theorem elementary_insert_succ {α : Type*} [DecidableEq α] {S : Finset α}
    {a : α} (ha : a ∉ S) (x : α → ℝ) (j : ℕ) :
    elementary (insert a S) x (j+1) = elementary S x (j+1) + x a * elementary S x j := by
  have hdisj : Disjoint (S.powersetCard (j+1)) ((S.powersetCard j).image (insert a)) := by
    refine disjoint_left.mpr fun U hU hV => ?_
    obtain ⟨V,hV,rfl⟩ := mem_image.mp hV
    exact ha ((mem_powersetCard.mp hU).1 (mem_insert_self _ _))
  have hnot (T : Finset α) (hT : T ∈ S.powersetCard j) : a ∉ T :=
    fun ht => ha ((mem_powersetCard.mp hT).1 ht)
  have hinj : Set.InjOn (fun T : Finset α => insert a T) ↑(S.powersetCard j) := by
    intro T hT U hU he
    have h := congrArg (fun V : Finset α => V.erase a) he
    simpa [erase_insert,hnot T hT,hnot U hU] using h
  unfold elementary
  rw [powersetCard_succ_insert ha, sum_union hdisj, sum_image hinj, mul_sum]
  exact congrArg (fun z : ℝ => (∑ U ∈ S.powersetCard (j+1), ∏ p ∈ U, x p) + z)
    (sum_congr rfl fun T hT => prod_insert (hnot T hT))

private theorem trunc_zero {α : Type*} (S : Finset α) (x : α → ℝ) :
    trunc S x 0 = 1 := by simp [trunc,elementary_zero]

private theorem trunc_empty {α : Type*} (x : α → ℝ) (k : ℕ) :
    trunc (∅ : Finset α) x k = 1 := by
  unfold trunc
  rw [sum_range_succ']
  simp only [elementary_empty_succ, mul_zero, sum_const_zero, pow_zero, one_mul,elementary_zero, zero_add]

private theorem trunc_insert_succ {α : Type*} [DecidableEq α] {S : Finset α}
    {a : α} (ha : a ∉ S) (x : α → ℝ) (k : ℕ) :
    trunc (insert a S) x (k+1) = trunc S x (k+1) - x a * trunc S x k := by
  unfold trunc
  rw [sum_range_succ' (f := fun j => (-1:ℝ)^j*elementary (insert a S) x j),
    sum_range_succ' (f := fun j => (-1:ℝ)^j*elementary S x j)]
  simp only [pow_zero, elementary_zero, mul_one]
  simp_rw [elementary_insert_succ ha, mul_add, sum_add_distrib]
  have h : (∑ j ∈ range (k+1), (-1:ℝ)^(j+1)*(x a*elementary S x j)) =
      -(x a * ∑ j ∈ range (k+1), (-1:ℝ)^j*elementary S x j) := by
    rw [mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun j _ => by rw [pow_succ]; ring
  rw [h]
  ring



theorem signed_trunc_error {α : Type*} (S : Finset α) (x : α → ℝ)
    (hx : ∀ a ∈ S, 0 ≤ x a ∧ x a ≤ 1) (k : ℕ) :
    0 ≤ (-1:ℝ)^(k+1) * ((∏ a ∈ S, (1-x a)) - trunc S x k) ∧
      (-1:ℝ)^(k+1) * ((∏ a ∈ S, (1-x a)) - trunc S x k) ≤ elementary S x (k+1) := by
  classical
  induction S using Finset.induction_on generalizing k with
  | empty => simp [trunc_empty, elementary_empty_succ]
  | @insert a S ha ih =>
    have hxS (b : α) (hb : b ∈ S) := hx b (mem_insert_of_mem hb)
    have hxa := hx a (mem_insert_self _ _)
    cases k with
    | zero =>
      rw [trunc_zero, pow_one, prod_insert ha, elementary_insert_succ ha, elementary_zero, mul_one]
      have hp : 0 ≤ ∏ b ∈ S, (1-x b) := prod_nonneg fun b hb => sub_nonneg.mpr (hxS b hb).2
      have hp' : (∏ b ∈ S, (1-x b)) ≤ 1 :=
        prod_le_one₀ (fun b hb => sub_nonneg.mpr (hxS b hb).2)
          (fun b hb => by linarith [(hxS b hb).1])
      have hprev := (ih hxS 0).2
      rw [trunc_zero, pow_one] at hprev
      constructor
      · nlinarith [mul_nonneg hxa.1 hp, mul_nonneg (sub_nonneg.mpr hxa.2) (sub_nonneg.mpr hp')]
      · nlinarith [mul_nonneg hxa.1 (sub_nonneg.mpr hp')]
    | succ k =>
      rw [trunc_insert_succ ha, prod_insert ha, elementary_insert_succ ha]
      have heq :
          (-1:ℝ)^(k+1+1)*((1-x a)*(∏ b ∈ S, (1-x b))-(trunc S x (k+1)-x a*trunc S x k)) =
            (-1:ℝ)^(k+1+1)*((∏ b ∈ S, (1-x b))-trunc S x (k+1)) +
            x a*((-1:ℝ)^(k+1)*((∏ b ∈ S, (1-x b))-trunc S x k)) := by
        rw [pow_succ (-1:ℝ) (k+1)]
        ring
      rw [heq]
      exact ⟨add_nonneg (ih hxS (k+1)).1 (mul_nonneg hxa.1 (ih hxS k).1),
        (add_le_add) (ih hxS (k+1)).2 (mul_le_mul_of_nonneg_left (ih hxS k).2 hxa.1)⟩

theorem trunc_abs_error {α : Type*} (S : Finset α) (x : α → ℝ)
    (hx : ∀ a ∈ S, 0 ≤ x a ∧ x a ≤ 1) (k : ℕ) :
    |(∏ a ∈ S, (1-x a)) - trunc S x k| ≤ elementary S x (k+1) := by
  obtain ⟨hf,hg⟩ := signed_trunc_error S x hx k
  have hh := abs_of_nonneg hf
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at hh
  rw [hh]
  exact hg

private theorem elementary_mono {α : Type*} {S T : Finset α} {x : α → ℝ}
    (hST : S ⊆ T) (hx : ∀ a ∈ T, 0 ≤ x a) (j : ℕ) :
    elementary S x j ≤ elementary T x j := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro U hU
    obtain ⟨hUs,hUc⟩ := mem_powersetCard.mp hU
    exact mem_powersetCard.mpr ⟨hUs.trans hST,hUc⟩
  · intro U hU _
    exact prod_nonneg (fun a ha => hx a ((mem_powersetCard.mp hU).1 ha))

private theorem elementary_marked {α : Type*} [DecidableEq α] (S : Finset α) (x : α → ℝ) (j : ℕ) :
    ((j+1:ℕ):ℝ) * elementary S x (j+1) =
      ∑ a ∈ S, x a * elementary (S.erase a) x j := by
  let U : Finset (Σ _ : Finset α, α) := (S.powersetCard (j+1)).sigma id
  let V : Finset (Σ _ : α, Finset α) := S.sigma fun a => (S.erase a).powersetCard j
  have hsum : (∑ z ∈ U, ∏ p ∈ z.1, x p) = ∑ z ∈ V, x z.1 * ∏ p ∈ z.2, x p := by
    refine sum_bij (fun z _ => ⟨z.2,z.1.erase z.2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨T,a⟩ h
      obtain ⟨hT,ha⟩ := mem_sigma.mp h
      change T ∈ S.powersetCard (j+1) at hT
      change a ∈ T at ha
      have hs := (mem_powersetCard.mp hT).1
      have hc := (mem_powersetCard.mp hT).2
      refine mem_sigma.mpr ⟨hs ha, mem_powersetCard.mpr ⟨erase_subset_erase _ hs, ?_⟩⟩
      change (T.erase a).card = j
      have hcard := card_erase_add_one ha
      omega
    · rintro ⟨T,a⟩ hTa ⟨K,b⟩ hKb he
      have ha := (mem_sigma.mp hTa).2
      have hb := (mem_sigma.mp hKb).2
      change a ∈ T at ha
      change b ∈ K at hb
      have hab : a=b := congrArg Sigma.fst he
      subst b
      have hTK : T.erase a = K.erase a :=
        congrArg (fun q : Σ _ : α, Finset α => q.2) he
      have hh : T = K := by rw [← insert_erase ha, ← insert_erase hb, hTK]
      rw [hh]
    · rintro ⟨a,T⟩ h
      obtain ⟨ha,hT⟩ := mem_sigma.mp h
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp hT
      have hnat : a ∉ T := fun ht => (mem_erase.mp (hs ht)).1 rfl
      have hsub : insert a T ⊆ S := insert_subset_iff.mpr ⟨ha,hs.trans (erase_subset _ _)⟩
      refine ⟨⟨insert a T,a⟩,mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨hsub,by rw [card_insert_of_notMem hnat,hc]⟩,
        mem_insert_self _ _⟩,?_⟩
      change (⟨a,(insert a T).erase a⟩ : Σ _ : α, Finset α) = ⟨a,T⟩
      congr 1
      simp [hnat]
    · rintro ⟨T,a⟩ h
      have ha := (mem_sigma.mp h).2
      change a ∈ T at ha
      change (∏ p ∈ T, x p) = x a * ∏ p ∈ T.erase a, x p
      conv_lhs => rw [← insert_erase ha, prod_insert (notMem_erase _ _)]
  simp only [U,V,sum_sigma] at hsum
  unfold elementary
  simp_rw [mul_sum]
  rw [← hsum]
  refine sum_congr rfl fun T hT => ?_
  simp [(mem_powersetCard.mp hT).2,nsmul_eq_mul]



theorem elementary_factorial_bound {α : Type*} (S : Finset α) (x : α → ℝ)
    (hx : ∀ a ∈ S, 0 ≤ x a) (j : ℕ) :
    (j.factorial:ℝ)*elementary S x j ≤ (∑ a ∈ S, x a)^j := by
  classical
  induction j with
  | zero => simp [elementary_zero]
  | succ j ih =>
    have hmarked : ((j+1:ℕ):ℝ)*elementary S x (j+1) ≤
        (∑ a ∈ S, x a) * elementary S x j := by
      rw [elementary_marked, sum_mul]
      exact sum_le_sum fun a ha => mul_le_mul_of_nonneg_left
        (elementary_mono (erase_subset _ _) hx j) (hx a ha)
    have H : 0 ≤ ∑ a ∈ S, x a := sum_nonneg hx
    rw [Nat.factorial_succ, Nat.cast_mul]
    calc
      _ = (j.factorial:ℝ)*(((j+1:ℕ):ℝ)*elementary S x (j+1)) := by ring
      _ ≤ (j.factorial:ℝ)*((∑ a ∈ S, x a)*elementary S x j) :=
        mul_le_mul_of_nonneg_left hmarked (by positivity)
      _ = (∑ a ∈ S, x a)*((j.factorial:ℝ)*elementary S x j) := by ring
      _ ≤ (∑ a ∈ S, x a)*(∑ a ∈ S, x a)^j := mul_le_mul_of_nonneg_left ih H
      _ = _ := by rw [pow_succ']



theorem trunc_abs_error_factorial {α : Type*} (S : Finset α) (x : α → ℝ)
    (hx : ∀ a ∈ S, 0 ≤ x a ∧ x a ≤ 1) (k : ℕ) :
    |(∏ a ∈ S, (1-x a)) - trunc S x k| ≤ (∑ a ∈ S, x a)^(k+1)/(Nat.factorial (k+1):ℝ) := by
  refine (trunc_abs_error S x hx k).trans ?_
  apply (le_div_iff₀ (by exact_mod_cast Nat.factorial_pos (k+1))).mpr
  rw [mul_comm]
  exact elementary_factorial_bound S x (fun a ha => (hx a ha).1) (k+1)


noncomputable def divisibilityWeights (x : ℕ → ℝ) (h q : ℕ) :=
  if q ∣ h then x q else 0

private theorem product_dvd_iff_each {S : Finset ℕ}
    (hpair : (S : Set ℕ).Pairwise Nat.Coprime) (h : ℕ) :
    (∏ q ∈ S, q) ∣ h ↔ ∀ q ∈ S, q ∣ h := by
  constructor
  · intro hh q hq
    exact (dvd_prod_of_mem (fun b : ℕ => b) hq).trans hh
  · intro hh
    have hi : (S : Set ℕ).Pairwise (fun a b : ℕ => IsCoprime (a:ℤ) (b:ℤ)) :=
      fun _ ha _ hb hne => (hpair ha hb hne).isCoprime
    have hd : (∏ q ∈ S, (q:ℤ)) ∣ (h:ℤ) := Finset.prod_dvd_of_coprime hi
      (fun q hq => by exact_mod_cast hh q hq)
    have hd' : ((∏ q ∈ S, q : ℕ):ℤ) ∣ (h:ℤ) := by simpa only [Nat.cast_prod] using hd
    exact_mod_cast hd'



theorem elementary_divisor_sum (S : Finset ℕ) (x : ℕ → ℝ) (j h : ℕ)
    (hpair : (S : Set ℕ).Pairwise Nat.Coprime) :
    elementary S (divisibilityWeights x h) j =
      ∑ T ∈ S.powersetCard j, if (∏ q ∈ T, q) ∣ h then ∏ q ∈ T, x q else 0 := by
  unfold elementary
  refine sum_congr rfl fun T hT => ?_
  have hTS := (mem_powersetCard.mp hT).1
  simp only [divisibilityWeights, prod_ite_zero,
    product_dvd_iff_each (fun _ ha _ hb hne => hpair (hTS ha) (hTS hb) hne) h]



theorem sieve_trunc_exact (S : Finset ℕ) (x : ℕ → ℝ) (k h : ℕ)
    (hpair : (S : Set ℕ).Pairwise Nat.Coprime) :
    trunc S (divisibilityWeights x h) k =
      ∑ j ∈ range (k+1), (-1:ℝ)^j * ∑ T ∈ S.powersetCard j,
        if (∏ q ∈ T, q) ∣ h then ∏ q ∈ T, x q else 0 := by
  unfold trunc
  exact sum_congr rfl fun j _ => by rw [elementary_divisor_sum S x j h hpair]

private theorem interval_count_dvd_real {L R m : ℕ} (hLR : L ≤ R) (hm : 0 < m) :
    (((Ioc L R).filter (fun h => m ∣ h)).card:ℝ) ≤ ((R:ℝ)-L)/m + 1 := by
  have h := L5.residueCount_discrepancy (a := 0) hLR hm
  have hu := (abs_le.mp h).2
  unfold L5.residueCount at hu
  simp_rw [Nat.modEq_zero_iff_dvd] at hu
  linarith



theorem elementary_divisor_interval (S : Finset ℕ) (x : ℕ → ℝ) (j L R : ℕ)
    (hLR : L ≤ R) (hpair : (S : Set ℕ).Pairwise Nat.Coprime)
    (hpos : ∀ q ∈ S, 0 < q) (hx : ∀ q ∈ S, 0 ≤ x q) :
    (∑ h ∈ Ioc L R, elementary S (divisibilityWeights x h) j) ≤
      ((R:ℝ)-L) * elementary S (fun q => x q/(q:ℝ)) j + elementary S x j := by
  simp_rw [elementary_divisor_sum S x j _ hpair]
  rw [sum_comm]
  unfold elementary
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun T hT => ?_
  have hTS := (mem_powersetCard.mp hT).1
  have ht : 0 ≤ ∏ q ∈ T, x q := prod_nonneg fun q hq => hx q (hTS hq)
  have hm : 0 < ∏ q ∈ T, q := prod_pos fun q hq => hpos q (hTS hq)
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  calc
    _ ≤ (((R:ℝ)-L)/(∏ q ∈ T, q : ℕ) + 1) * (∏ q ∈ T, x q) :=
      mul_le_mul_of_nonneg_right (interval_count_dvd_real hLR hm) ht
    _ = _ := by
      rw [prod_div_distrib, Nat.cast_prod]
      ring



theorem sieve_trunc_interval_error (S : Finset ℕ) (x : ℕ → ℝ) (k L R : ℕ)
    (hLR : L ≤ R) (hpair : (S : Set ℕ).Pairwise Nat.Coprime)
    (hpos : ∀ q ∈ S, 0 < q) (hx : ∀ q ∈ S, 0 ≤ x q ∧ x q ≤ 1) :
    (∑ h ∈ Ioc L R,
      |(∏ q ∈ S, (1-divisibilityWeights x h q)) - trunc S (divisibilityWeights x h) k|)
      ≤ ((R:ℝ)-L) * ((∑ q ∈ S, x q/(q:ℝ))^(k+1)/(Nat.factorial (k+1):ℝ)) +
        ((∑ q ∈ S, x q)^(k+1)/(Nat.factorial (k+1):ℝ)) := by
  have hsum : (∑ h ∈ Ioc L R, elementary S (divisibilityWeights x h) (k+1)) ≤
      ((R:ℝ)-L)*elementary S (fun q => x q/(q:ℝ)) (k+1) + elementary S x (k+1) :=
    elementary_divisor_interval S x (k+1) L R hLR hpair hpos (fun q hq => (hx q hq).1)
  have hf : (0:ℝ) < (k+1).factorial := by exact_mod_cast Nat.factorial_pos (k+1)
  have hB (w : ℕ → ℝ) (hw : ∀ q ∈ S, 0 ≤ w q) :
      elementary S w (k+1) ≤ ((∑ q ∈ S, w q)^(k+1))/(Nat.factorial (k+1):ℝ) := by
    apply (le_div_iff₀ hf).mpr
    rw [mul_comm]
    exact elementary_factorial_bound S w hw (k+1)
  refine (sum_le_sum fun h _ => trunc_abs_error S (divisibilityWeights x h) ?_ k).trans (hsum.trans ?_)
  · intro q hq
    by_cases hd : q ∣ h
    · simpa [divisibilityWeights,hd] using hx q hq
    · simp [divisibilityWeights,hd]
  · have hnonneg : 0 ≤ (R:ℝ)-L := sub_nonneg.mpr (by exact_mod_cast hLR)
    exact add_le_add (mul_le_mul_of_nonneg_left
      (hB (fun q => x q/(q:ℝ)) (fun q hq => div_nonneg (hx q hq).1 (by positivity))) hnonneg)
      (hB x fun q hq => (hx q hq).1)




theorem single_band_product (S : Finset ℕ) (h : ℕ) (z : ℝ) :
    (∏ q ∈ S, (1-divisibilityWeights (fun _ => 1-z) h q)) =
      z ^ (S.filter fun q => q ∣ h).card := by
  have he (q : ℕ) : 1-divisibilityWeights (fun _ => 1-z) h q = if q ∣ h then z else 1 := by
    by_cases hh : q ∣ h <;> simp [divisibilityWeights,hh]
  simp_rw [he, prod_ite, prod_const, one_pow, mul_one]


theorem divisor_term_bounds (S T : Finset ℕ) (j B : ℕ) (x : ℕ → ℝ)
    (hT : T ∈ S.powersetCard j) (hB : ∀ q ∈ S, q ≤ B)
    (hx : ∀ q ∈ S, 0 ≤ x q ∧ x q ≤ 1) :
    (∏ q ∈ T, q) ≤ B^j ∧ 0 ≤ (∏ q ∈ T, x q) ∧ (∏ q ∈ T, x q) ≤ 1 := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hT
  constructor
  · calc
      _ ≤ ∏ _q ∈ T, B := prod_le_prod fun q hq => hB q (hs hq)
      _ = _ := by simp [hc]
  · exact ⟨prod_nonneg fun q hq => (hx q (hs hq)).1,
      prod_le_one₀ (fun q hq => (hx q (hs hq)).1) (fun q hq => (hx q (hs hq)).2)⟩

end SmoothPred.Bonferroni
end


section
open Finset
open scoped BigOperators ComplexConjugate

namespace SmoothPred.L5Coeff

private theorem congr_of_inverse_eq {d a b : ℕ} {u v : ZMod d}
    (ha : (a : ZMod d) * u = 1) (hb : (b : ZMod d) * v = 1)
    (h : u = v) : a ≡ b [MOD d] := by
  apply (ZMod.natCast_eq_natCast_iff a b d).mp
  calc
    _ = (a : ZMod d) * ((b:ZMod d)*v) := by rw [hb, mul_one]
    _ = (b : ZMod d) * ((a:ZMod d)*u) := by rw [h]; ring
    _ = _ := by rw [ha, mul_one]




theorem inverse_fiber_card {d L A : ℕ} (s : Finset ℕ) (r : ℕ → ZMod d)
    (hs : s ⊆ Ico L (L+A))
    (hinv : ∀ a ∈ s, (a : ZMod d) * r a = 1) (v : ZMod d) :
    (s.filter fun a => r a = v).card ≤ A/d+1 := by
  let f (a : ℕ) := (a-L)/d
  have h := card_le_card_of_injOn (s := s.filter fun a => r a = v) (t := range (A/d+1)) f ?_ ?_
  · simpa only [card_range] using h
  · intro a ha
    have hA := (mem_Ico.mp (hs (mem_filter.mp ha).1))
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  · intro a ha b hb hab
    obtain ⟨haS,haV⟩ := mem_filter.mp ha
    obtain ⟨hbS,hbV⟩ := mem_filter.mp hb
    have la := (mem_Ico.mp (hs haS)).1
    have lb := (mem_Ico.mp (hs hbS)).1
    have h := (congr_of_inverse_eq (hinv a haS) (hinv b hbS) (haV.trans hbV.symm)).sub
      la lb (Nat.ModEq.refl L)
    change (a-L) % d = (b-L) % d at h
    have hquot : (a-L)/d = (b-L)/d := hab
    have he : a-L = b-L := by
      calc
        _ = d * ((a-L)/d) + (a-L) % d := (Nat.div_add_mod _ _).symm
        _ = d * ((b-L)/d) + (b-L) % d := by rw [hquot,h]
        _ = _ := Nat.div_add_mod _ _
    omega


noncomputable def regroupedWeight (Q d a : ℕ) (W : ℕ → ℂ) : ℂ :=
  ∑ y ∈ Icc 1 Q with d ∣ y ∧ a.Coprime y, W y / (y : ℂ)



theorem weighted_denominator_regroup (Q a : ℕ) (W V : ℕ → ℂ) :
    (∑ y ∈ Icc 1 Q with a.Coprime y,
      (W y / (y:ℂ)) * (∑ d ∈ Icc 1 Q with d ∣ y, V d)) =
      ∑ d ∈ Icc 1 Q, regroupedWeight Q d a W * V d := by
  calc
    _ = ∑ y ∈ Icc 1 Q, ∑ d ∈ Icc 1 Q,
        if d ∣ y ∧ a.Coprime y then (W y / (y:ℂ)) * V d else 0 := by
      rw [sum_filter]
      refine sum_congr rfl fun y _ => ?_
      by_cases hc : a.Coprime y
      · rw [ite_eq_left hc, sum_filter, mul_sum]
        exact sum_congr rfl fun d _ => by by_cases h : d ∣ y <;> simp [h,hc]
      · simp [hc]
    _ = _ := by
      rw [sum_comm]
      simp only [regroupedWeight, sum_mul, sum_filter]
      exact sum_congr rfl fun d _ => sum_congr rfl fun y _ => by
        by_cases h : d ∣ y ∧ a.Coprime y <;> simp [h]



theorem regroupedWeight_change_variables {Q d a : ℕ} (hd : 0 < d) (W : ℕ → ℂ) :
    regroupedWeight Q d a W =
      ∑ j ∈ Icc 1 (Q/d) with a.Coprime (d*j), W (d*j) / ((d*j : ℕ):ℂ) := by
  unfold regroupedWeight
  refine sum_bij (fun y _ => y/d) ?_ ?_ ?_ ?_
  · intro y hy
    obtain ⟨hyI,hyD,hyC⟩ := mem_filter.mp hy
    have hpos : 0 < y := (mem_Icc.mp hyI).1
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hpos hyD) hd,
      Nat.div_le_div_right (mem_Icc.mp hyI).2⟩, by rwa [Nat.mul_div_cancel' hyD]⟩
  · intro y hy x hx h
    have hyD := (mem_filter.mp hy).2.1
    have hxD := (mem_filter.mp hx).2.1
    rw [← Nat.mul_div_cancel' hyD, h, Nat.mul_div_cancel' hxD]
  · intro j hj
    obtain ⟨hjI,hjC⟩ := mem_filter.mp hj
    obtain ⟨hj1,hjQ⟩ := mem_Icc.mp hjI
    have hjq : d*j ≤ Q := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hd).mp hjQ
    refine ⟨d*j, mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd hj1,hjq⟩,
      dvd_mul_right _ _, hjC⟩, ?_⟩
    rw [Nat.mul_div_cancel_left _ hd]
  · intro y hy
    rw [Nat.mul_div_cancel' (mem_filter.mp hy).2.1]



theorem regroupedWeight_envelope {Q d a : ℕ} (hd : 0 < d) (W : ℕ → ℂ)
    (T : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (hT : ∀ n, 0 ≤ T n)
    (hW : ∀ y ∈ Icc 1 Q, ‖W y‖ ≤ C*T y)
    (hsub : ∀ d j, T (d*j) ≤ T d * T j) :
    ‖regroupedWeight Q d a W‖ ≤ C*T d/d * (∑ j ∈ Icc 1 (Q/d), T j/j) := by
  rw [regroupedWeight_change_variables hd]
  let s := (Icc 1 (Q/d)).filter fun j => a.Coprime (d*j)
  let g (j : ℕ) := C*T d/d * (T j/j)
  calc
    _ ≤ ∑ j ∈ s, ‖W (d*j) / ((d*j:ℕ):ℂ)‖ := norm_sum_le ..
    _ ≤ ∑ j ∈ s, g j := by
      refine sum_le_sum fun j hj => ?_
      obtain ⟨hjI,_⟩ := mem_filter.mp hj
      obtain ⟨hj1,hjQ⟩ := mem_Icc.mp hjI
      have hjq : d*j ≤ Q := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp hjQ
      have hy : d*j ∈ Icc 1 Q := mem_Icc.mpr ⟨Nat.mul_pos hd hj1,hjq⟩
      have hd' : (0:ℝ) < d := by exact_mod_cast hd
      have hj' : (0:ℝ) < j := by exact_mod_cast hj1
      rw [norm_div, Complex.norm_natCast, Nat.cast_mul]
      calc
        _ ≤ (C*T (d*j)) / ((d:ℝ)*j) := div_le_div_of_nonneg_right (hW _ hy) (by positivity)
        _ ≤ (C*(T d*T j)) / ((d:ℝ)*j) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hsub d j) hC) (by positivity)
        _ = _ := by dsimp [g]; field_simp
    _ ≤ ∑ j ∈ Icc 1 (Q/d), g j := by
      refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ => ?_
      exact mul_nonneg (div_nonneg (mul_nonneg hC (hT d)) (Nat.cast_nonneg _))
        (div_nonneg (hT j) (Nat.cast_nonneg _))
    _ = _ := by simp [g, mul_sum]

private theorem char_conj {d : ℕ} [NeZero d] (v : ZMod d) :
    conj (ZMod.stdAddChar v) = ZMod.stdAddChar (-v) := by
  rw [AddChar.map_neg_eq_inv, ZMod.stdAddChar_apply, ← Circle.coe_inv, Circle.coe_inv_eq_conj]

private theorem char_orthogonal {d : ℕ} [NeZero d] (u v : ZMod d) :
    (∑ k : ZMod d, ZMod.stdAddChar (k*u) * conj (ZMod.stdAddChar (k*v))) =
      if u = v then (d:ℂ) else 0 := by
  simp_rw [char_conj, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← mul_sub, mul_comm _ (u-v)]
  by_cases h : u = v
  · simp [h, ZMod.card, nsmul_eq_mul]
  · rw [ite_eq_right h]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar d (sub_ne_zero.mpr h))


noncomputable def cyclicTransform {d : ℕ} [NeZero d] (b : ZMod d → ℂ) (k : ZMod d) : ℂ :=
  ∑ v : ZMod d, b v * ZMod.stdAddChar (k*v)

private theorem cast_norm_sq (z : ℂ) : (↑(‖z‖^2 : ℝ) : ℂ) = z * conj z := by
  rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]


theorem cyclic_parseval {d : ℕ} [NeZero d] (b : ZMod d → ℂ) :
    (∑ k : ZMod d, ‖cyclicTransform b k‖^2) = (d:ℝ) * ∑ v : ZMod d, ‖b v‖^2 := by
  have hEq : ((∑ k : ZMod d, ‖cyclicTransform b k‖^2 : ℝ) : ℂ) =
      (d:ℂ) * ∑ v : ZMod d, ((‖b v‖^2:ℝ):ℂ) := by
    rw [Complex.ofReal_sum]
    have hloc (k : ZMod d) :
        ((‖cyclicTransform b k‖^2:ℝ):ℂ) =
          ∑ u : ZMod d, ∑ v : ZMod d, b u * conj (b v) *
            (ZMod.stdAddChar (k*u) * conj (ZMod.stdAddChar (k*v))) := by
      rw [cast_norm_sq, cyclicTransform]
      simp only [map_sum,map_mul,sum_mul]
      simp only [mul_sum]
      exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
    simp_rw [hloc]
    rw [sum_comm]
    conv_lhs => enter [2,u]; rw [sum_comm]
    rw [mul_sum]
    refine sum_congr rfl fun u _ => ?_
    calc
      _ = ∑ v : ZMod d, b u * conj (b v) * (if u = v then (d:ℂ) else 0) := by
        exact sum_congr rfl fun v _ => by rw [← mul_sum, char_orthogonal]
      _ = ∑ v : ZMod d, if v=u then b u * conj (b u) * (d:ℂ) else 0 := by
        refine sum_congr rfl fun v _ => ?_
        by_cases h : v=u
        · subst v; simp
        · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero]
      _ = _ := by
        simp only [sum_ite_eq', mem_univ, ite_true]
        rw [cast_norm_sq]
        ring
  exact_mod_cast hEq


noncomputable def residueCoefficient {d : ℕ} [NeZero d] (s : Finset ℕ)
    (r : ℕ → ZMod d) (c : ℕ → ℂ) (k : ZMod d) : ℂ :=
  ∑ a ∈ s, c a * ZMod.stdAddChar (k * r a)

private theorem residueCoefficient_transform {d : ℕ} [NeZero d] (s : Finset ℕ)
    (r : ℕ → ZMod d) (c : ℕ → ℂ) (k : ZMod d) :
    residueCoefficient s r c k =
      cyclicTransform (fun v => ∑ a ∈ s with r a = v, c a) k := by
  unfold residueCoefficient cyclicTransform
  rw [← sum_fiberwise s r (fun a => c a * ZMod.stdAddChar (k*r a))]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun a ha => by rw [(mem_filter.mp ha).2]

private theorem fiber_cs (s : Finset ℕ) (c : ℕ → ℂ) :
    ‖∑ a ∈ s, c a‖^2 ≤ (s.card:ℝ) * ∑ a ∈ s, ‖c a‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s c) 2).trans ?_
  simpa [nsmul_eq_mul] using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun a => ‖c a‖)



theorem inverse_coefficient_energy {d L A : ℕ} [NeZero d] (s : Finset ℕ)
    (r : ℕ → ZMod d) (c : ℕ → ℂ) (K : Finset (ZMod d))
    (hs : s ⊆ Ico L (L+A)) (hinv : ∀ a ∈ s, (a : ZMod d) * r a = 1) :
    (∑ k ∈ K, ‖residueCoefficient s r c k‖^2) ≤
      (d:ℝ) * ((A/d+1 : ℕ):ℝ) * ∑ a ∈ s, ‖c a‖^2 := by
  let b (v : ZMod d) := ∑ a ∈ s with r a = v, c a
  have hf : ∀ v, ‖b v‖^2 ≤ ((A/d+1 : ℕ):ℝ) * ∑ a ∈ s with r a=v, ‖c a‖^2 := by
    intro v
    apply (fiber_cs (s.filter fun a => r a = v) c).trans
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast inverse_fiber_card s r hs hinv v)
      (sum_nonneg fun _ _ => sq_nonneg _)
  have hsum : (∑ v : ZMod d, ‖b v‖^2) ≤ ((A/d+1 : ℕ):ℝ) * ∑ a ∈ s, ‖c a‖^2 := by
    calc
      _ ≤ ∑ v : ZMod d, ((A/d+1 : ℕ):ℝ) * ∑ a ∈ s with r a=v, ‖c a‖^2 :=
        sum_le_sum fun v _ => hf v
      _ = _ := by rw [← mul_sum, sum_fiberwise]
  calc
    _ ≤ ∑ k : ZMod d, ‖residueCoefficient s r c k‖^2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ = (d:ℝ) * ∑ v : ZMod d, ‖b v‖^2 := by
      simp only [residueCoefficient_transform]; exact cyclic_parseval b
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hsum (by positivity)



theorem inverse_coefficient_energy_pointwise {d L A : ℕ} [NeZero d] (s : Finset ℕ)
    (r : ℕ → ZMod d) (c : ℕ → ℂ) (K : Finset (ZMod d))
    (hs : s ⊆ Ico L (L+A)) (hinv : ∀ a ∈ s, (a : ZMod d) * r a = 1)
    (C T : ℝ) (hc : ∀ a ∈ s, ‖c a‖ ≤ C*T/d) :
    (∑ k ∈ K, ‖residueCoefficient s r c k‖^2) ≤
      C^2*T^2 * ((A:ℝ)/d + (A:ℝ)^2/(d:ℝ)^2) := by
  have hd : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have ha : (0:ℝ) ≤ A := by positivity
  have hCard : (s.card:ℝ) ≤ A := by
    exact_mod_cast (card_le_card hs).trans_eq (by simp only [Nat.card_Ico, Nat.add_sub_cancel_left])
  have hDiv : ((A/d : ℕ):ℝ) ≤ (A:ℝ)/d := by
    exact (le_div_iff₀ hd).mpr (by exact_mod_cast Nat.div_mul_le_self A d)
  have hEn : (∑ a ∈ s, ‖c a‖^2) ≤ (A:ℝ) * (C*T/d)^2 := by
    calc
      _ ≤ ∑ _a ∈ s, (C*T/d)^2 :=
        sum_le_sum fun a ha => pow_le_pow_left₀ (norm_nonneg _) (hc a ha) _
      _ = (s.card:ℝ)*(C*T/d)^2 := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hCard (sq_nonneg _)
  apply (inverse_coefficient_energy s r c K hs hinv).trans
  calc
    _ ≤ (d:ℝ) * ((A/d+1 : ℕ):ℝ) * ((A:ℝ)*(C*T/d)^2) :=
      mul_le_mul_of_nonneg_left hEn (by positivity)
    _ ≤ d * ((A:ℝ)/d+1) * ((A:ℝ)*(C*T/d)^2) := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hd.le) (by positivity)
      simpa only [Nat.cast_add, Nat.cast_one] using add_le_add hDiv (le_refl (1:ℝ))
    _ = _ := by field_simp; ring



theorem regroupedCoefficient_envelope {Q d a : ℕ} (hd : 0 < d)
    (W : ℕ → ℂ) (ξ : ℂ) (hξ : ‖ξ‖ ≤ 1) (T : ℕ → ℝ) (C M : ℝ)
    (hC : 0 ≤ C) (hT : ∀ n, 0 ≤ T n) (hW : ∀ y ∈ Icc 1 Q, ‖W y‖ ≤ C*T y)
    (hsub : ∀ e j, T (e*j) ≤ T e * T j)
    (hM : (∑ j ∈ Icc 1 (Q/d), T j/j) ≤ M) :
    ‖ξ * regroupedWeight Q d a W‖ ≤ (C*M)*T d/d := by
  rw [Complex.norm_mul]
  calc
    _ ≤ 1 * ‖regroupedWeight Q d a W‖ := mul_le_mul_of_nonneg_right hξ (norm_nonneg _)
    _ ≤ (C*T d/d) * (∑ j ∈ Icc 1 (Q/d), T j/j) := by
      rw [one_mul]; exact regroupedWeight_envelope hd W T C hC hT hW hsub
    _ ≤ (C*T d/d)*M := mul_le_mul_of_nonneg_left hM
      (div_nonneg (mul_nonneg hC (hT d)) (Nat.cast_nonneg _))
    _ = _ := by ring



theorem coefficient_energy_tail (S : Finset ℕ) (R : ℕ) (hR : 0 < R)
    (hS : ∀ d ∈ S, R < d) (A C : ℝ) (hA : 0 ≤ A) (T E : ℕ → ℝ)
    (hE : ∀ d ∈ S, E d ≤ C^2*(T d)^2 * (A/d + A^2/(d:ℝ)^2)) :
    (∑ d ∈ S, E d) ≤ C^2*(A + A^2/R) * ∑ d ∈ S, (T d)^2/d := by
  rw [mul_sum]
  refine sum_le_sum fun d hd => (hE d hd).trans ?_
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have hrd : (R:ℝ) ≤ d := by exact_mod_cast (hS d hd).le
  have hd' : (0:ℝ) < d := hR'.trans_le hrd
  have hpow : A^2/(d:ℝ)^2 ≤ A^2/((R:ℝ)*d) := by
    refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right hrd hd'.le
  calc
    _ ≤ C^2*(T d)^2 * (A/d + A^2/((R:ℝ)*d)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hpow) (by positivity)
    _ = _ := by field_simp


theorem residueCoefficient_eq_exp {d : ℕ} [NeZero d] (s : Finset ℕ)
    (r : ℕ → ZMod d) (c : ℕ → ℂ) (k : ℕ) :
    residueCoefficient s r c k =
      ∑ a ∈ s, c a * Complex.exp (2 * (Real.pi:ℂ) * Complex.I * (k:ℂ) *
        ((r a).val:ℂ) / (d:ℂ)) := by
  unfold residueCoefficient
  refine sum_congr rfl fun a _ => ?_
  have he : (k:ZMod d) * r a = ((((k*(r a).val):ℕ):ℤ):ZMod d) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [he, ZMod.stdAddChar_coe]
  push_cast
  ring_nf



theorem regrouped_inverse_coefficient_energy {Q d L A : ℕ} [NeZero d]
    (s : Finset ℕ) (K : Finset (ZMod d)) (hs : s ⊆ Ico L (L+A))
    (ha : ∀ a ∈ s, a.Coprime d) (ξ W : ℕ → ℂ) (hξ : ∀ a ∈ s, ‖ξ a‖ ≤ 1)
    (T : ℕ → ℝ) (C M : ℝ) (hC : 0 ≤ C) (hT : ∀ n, 0 ≤ T n)
    (hW : ∀ y ∈ Icc 1 Q, ‖W y‖ ≤ C*T y) (hsub : ∀ e j, T (e*j) ≤ T e * T j)
    (hM : (∑ j ∈ Icc 1 (Q/d), T j/j) ≤ M) :
    (∑ k ∈ K, ‖residueCoefficient s (fun a => (a:ZMod d)⁻¹)
      (fun a => ξ a * regroupedWeight Q d a W) k‖^2) ≤
      (C*M)^2*(T d)^2 * ((A:ℝ)/d + (A:ℝ)^2/(d:ℝ)^2) := by
  exact inverse_coefficient_energy_pointwise s _ _ K hs
    (fun a has => ZMod.coe_mul_inv_eq_one a (ha a has)) (C*M) (T d)
    (fun a has => regroupedCoefficient_envelope (Nat.pos_of_ne_zero (NeZero.ne d))
      W (ξ a) (hξ a has) T C M hC hT hW hsub hM)

end SmoothPred.L5Coeff
end


section






open Finset MeasureTheory AddCircle
open scoped ComplexConjugate

namespace SmoothPred.L5Kernel

abbrev Torus := AddCircle (1 : ℝ)
noncomputable abbrev μT : Measure Torus := haarAddCircle

private theorem cint {E : Type*} [NormedAddCommGroup E] {f : Torus → E}
    (hf : Continuous f) : Integrable f μT :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem ortho (n : ℤ) :
    (∫ θ : Torus, fourier n θ ∂μT) = if n=0 then 1 else 0 := by
  have h := congrFun (fourierCoeff_fourier (T:=1) n) 0
  simpa only [fourierCoeff,neg_zero,fourier_zero,one_smul,Pi.single_apply,eq_comm] using h

noncomputable def arc (S : Set Torus) (t b a : ℤ) : ℂ :=
  ∫ θ in S, fourier (t-b+a) θ ∂μT

theorem signed_arc {M : Set Torus} (hm : MeasurableSet M) (t b a : ℤ)
    (ψ : ℂ) (hψ : t=b-a → ψ=1) :
    (if t=b-a then (1:ℂ) else 0) - ψ*arc M t b a = ψ*arc Mᶜ t b a := by
  unfold arc
  rw [setIntegral_compl hm (cint (fourier _).continuous),ortho,mul_sub]
  have he : t-b+a=0 ↔ t=b-a := by omega
  simp only [he]
  split <;> simp_all

theorem arc_flip (S : Set Torus) (t b a : ℤ) :
    arc S (-t) a b = conj (arc S t b a) := by
  unfold arc
  rw [← integral_conj,show -t-a+b=-(t-b+a) by ring]
  simp_rw [fourier_neg]

noncomputable def poly (J : Finset ℤ) (f : ℤ → ℂ) (θ : Torus) : ℂ :=
  ∑ a ∈ J, f a * fourier a θ

theorem poly_cont (J : Finset ℤ) (f : ℤ → ℂ) : Continuous (poly J f) := by
  unfold poly; fun_prop

theorem fibre_expansion (S : Set Torus) (J K : Finset ℤ) (f g : ℤ → ℂ) (t : ℤ) :
    (∫ θ in S, fourier t θ * conj (poly J f θ) * poly K g θ ∂μT) =
      ∑ b ∈ J, ∑ a ∈ K, conj (f b)*g a*arc S t b a := by
  have hp (θ : Torus) :
      fourier t θ * conj (poly J f θ) * poly K g θ =
        ∑ b ∈ J, ∑ a ∈ K, conj (f b)*g a*fourier (t-b+a) θ := by
    unfold poly
    rw [map_sum,Finset.mul_sum (s:=J),Finset.sum_mul]
    apply sum_congr rfl
    intro b _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro a _
    rw [map_mul,sub_eq_add_neg,fourier_add,fourier_add,fourier_neg]
    ring
  simp_rw [hp]
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro b _
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul,arc]
    · intro a _
      exact (cint (by (try unfold poly); fun_prop)).restrict
  · intro b _
    exact (cint (by (try unfold poly); fun_prop)).restrict

theorem parseval (J : Finset ℤ) (f : ℤ → ℂ) :
    (∫ θ, ‖poly J f θ‖^2 ∂μT) = ∑ b ∈ J, ‖f b‖^2 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,Complex.ofReal_sum]
  have he (z : ℂ) : ((‖z‖^2:ℝ):ℂ) = conj z*z := by
    rw [Complex.sq_norm,← Complex.mul_conj,mul_comm]
  have h := fibre_expansion Set.univ J J f f 0
  simp only [Measure.restrict_univ,fourier_zero,one_mul] at h
  simp_rw [he]
  rw [h]
  apply sum_congr rfl
  intro b hb
  rw [sum_eq_single_of_mem b hb]
  · simp only [arc,Measure.restrict_univ,ortho,show (0:ℤ)-b+b=0 by omega,ite_true,mul_one]
  · intro a _ hab
    simp only [arc,Measure.restrict_univ,ortho,ite_eq_right (show (0:ℤ)-b+a ≠ 0 by omega),mul_zero]

variable {ι κ : Type*}

noncomputable def fibre (H : Finset ι) (L : Finset κ) (D : ι → κ → ℤ)
    (W : ι → κ → ℂ) (θ : Torus) (u : ι → ℂ) (v : κ → ℂ) : ℂ :=
  ∑ i ∈ H, ∑ j ∈ L, W i j * (fourier (D i j) θ * conj (u i) * v j)

noncomputable def pairing (S : Set Torus) (H : Finset ι) (L : Finset κ)
    (D : ι → κ → ℤ) (W : ι → κ → ℂ) (J K : Finset ℤ) (f : ι → ℤ → ℂ) (g : κ → ℤ → ℂ) : ℂ :=
  ∑ i ∈ H, ∑ j ∈ L, W i j *
    ∑ b ∈ J, ∑ a ∈ K, conj (f i b)*g j a*arc S (D i j) b a

theorem pairing_eq (S : Set Torus) (H : Finset ι) (L : Finset κ)
    (D : ι → κ → ℤ) (W : ι → κ → ℂ) (J K : Finset ℤ) (f : ι → ℤ → ℂ) (g : κ → ℤ → ℂ) :
    pairing S H L D W J K f g =
      ∫ θ in S, fibre H L D W θ (fun i => poly J (f i) θ) (fun j => poly K (g j) θ) ∂μT := by
  unfold pairing fibre
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro i _
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul,fibre_expansion]
    · intro j _
      exact (cint (by (try unfold poly); fun_prop)).restrict
  · intro i _
    exact (cint (by (try unfold poly); fun_prop)).restrict

noncomputable def energy (H : Finset ι) (J : Finset ℤ) (f : ι → ℤ → ℂ) (θ : Torus) : ℝ :=
  ∑ i ∈ H, ‖poly J (f i) θ‖^2

theorem energy_cont (H : Finset ι) (J : Finset ℤ) (f : ι → ℤ → ℂ) :
    Continuous (energy H J f) := by unfold energy poly; fun_prop

theorem energy_integral (H : Finset ι) (J : Finset ℤ) (f : ι → ℤ → ℂ) :
    (∫ θ, energy H J f θ ∂μT) = ∑ i ∈ H, ∑ b ∈ J, ‖f i b‖^2 := by
  unfold energy
  rw [integral_finsetSum]
  · simp_rw [parseval]
  · intro i _; exact cint (by (try unfold poly); fun_prop)



theorem fibre_transfer {S : Set Torus} (hs : MeasurableSet S) (H : Finset ι) (L : Finset κ)
    (D : ι → κ → ℤ) (W : ι → κ → ℂ) (J K : Finset ℤ) (f : ι → ℤ → ℂ) (g : κ → ℤ → ℂ)
    {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ θ ∈ S, ∀ u v, ‖fibre H L D W θ u v‖ ≤
      c*((∑ i ∈ H, ‖u i‖^2)+(∑ j ∈ L, ‖v j‖^2))) :
    ‖pairing S H L D W J K f g‖ ≤
      c*((∑ i ∈ H, ∑ b ∈ J, ‖f i b‖^2)+(∑ j ∈ L, ∑ a ∈ K, ‖g j a‖^2)) := by
  rw [pairing_eq]
  have hi := cint ((energy_cont H J f).add (energy_cont L K g))
  have hh := hi.const_mul c
  apply (norm_integral_le_of_norm_le hh.restrict
    ((ae_restrict_iff' hs).mpr (Filter.Eventually.of_forall fun θ hθ => h θ hθ _ _))).trans
  apply (setIntegral_le_integral hh (Filter.Eventually.of_forall (fun θ =>
    mul_nonneg hc (add_nonneg (sum_nonneg fun _ _ => sq_nonneg _)
      (sum_nonneg fun _ _ => sq_nonneg _))))).trans
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add (cint (energy_cont H J f)) (cint (energy_cont L K g)),
    energy_integral,energy_integral]


noncomputable def entry (M : Set Torus) (ψ : ℤ → ℝ) (t b a : ℤ) : ℂ :=
  (if t=b-a then 1 else 0) - (ψ t:ℂ)*arc M t b a

theorem entry_flip (M : Set Torus) (ψ : ℤ → ℝ) (he : ∀ t, ψ (-t)=ψ t) (t b a : ℤ) :
    entry M ψ (-t) a b = conj (entry M ψ t b a) := by
  unfold entry
  rw [he,arc_flip,map_sub,map_mul,Complex.conj_ofReal]
  have hh : -t=a-b ↔ t=b-a := by omega
  simp only [hh]
  split <;> simp



theorem comparison_transfer {M : Set Torus} (hm : MeasurableSet M)
    (H : Finset ι) (L : Finset κ) (D : ι → κ → ℤ) (ψ : ℤ → ℝ)
    (J K : Finset ℤ) (f : ι → ℤ → ℂ) (g : κ → ℤ → ℂ)
    (hψ : ∀ b ∈ J, ∀ a ∈ K, ψ (b-a)=1)
    {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ θ ∈ Mᶜ, ∀ u v, ‖fibre H L D (fun i j => (ψ (D i j):ℂ)) θ u v‖ ≤
      c*((∑ i ∈ H, ‖u i‖^2)+(∑ j ∈ L, ‖v j‖^2))) :
    ‖∑ i ∈ H, ∑ j ∈ L, ∑ b ∈ J, ∑ a ∈ K, conj (f i b)*g j a*entry M ψ (D i j) b a‖ ≤
      c*((∑ i ∈ H, ∑ b ∈ J, ‖f i b‖^2)+(∑ j ∈ L, ∑ a ∈ K, ‖g j a‖^2)) := by
  apply le_trans _ (fibre_transfer hm.compl H L D (fun i j => (ψ (D i j):ℂ)) J K f g hc h)
  apply le_of_eq
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro b hb
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro a ha
  unfold entry
  rw [signed_arc hm _ _ _ _ (fun e => by rw [e,hψ _ hb _ ha,Complex.ofReal_one])]
  ring

private theorem schur_quadratic {J : Type*} (S : Finset J) (G : J → J → ℝ)
    (c : J → ℝ) (B : ℝ) (hG : ∀ p ∈ S, ∀ q ∈ S, 0 ≤ G p q)
    (hsymm : ∀ p ∈ S, ∀ q ∈ S, G p q = G q p)
    (hrow : ∀ p ∈ S, (∑ q ∈ S, G p q) ≤ B) :
    (∑ p ∈ S, ∑ q ∈ S, c p * c q * G p q) ≤ B * ∑ p ∈ S, (c p)^2 := by
  have hlocal :
      (∑ p ∈ S, ∑ q ∈ S, 2 * (c p * c q * G p q)) ≤
        ∑ p ∈ S, ∑ q ∈ S, ((c p)^2 + (c q)^2) * G p q :=
    sum_le_sum (fun p hp => sum_le_sum fun q hq => by
      have hloc : 2 * c p * c q ≤ (c p)^2 + (c q)^2 := by nlinarith [sq_nonneg (c p-c q)]
      rw [show 2 * (c p * c q * G p q) = (2 * c p * c q) * G p q by ring]
      exact mul_le_mul_of_nonneg_right hloc (hG p hp q hq))
  have hswap :
      (∑ p ∈ S, ∑ q ∈ S, (c q)^2 * G p q) = ∑ p ∈ S, ∑ q ∈ S, (c p)^2 * G p q := by
    rw [sum_comm]
    exact sum_congr rfl fun p hp => sum_congr rfl fun q hq => by rw [hsymm p hp q hq]
  simp_rw [← mul_sum, add_mul, sum_add_distrib, hswap] at hlocal
  have h : (∑ p ∈ S, ∑ q ∈ S, c p*c q*G p q) ≤
      ∑ p ∈ S, ∑ q ∈ S, (c p)^2*G p q := by linarith
  refine h.trans ?_
  simp only [← mul_sum]
  conv_rhs => rw [mul_sum]
  exact sum_le_sum fun p hp => by
    rw [mul_comm B]
    exact mul_le_mul_of_nonneg_left (hrow p hp) (sq_nonneg _)

private theorem norm_sum_mul_sq {J : Type*} (S : Finset J) (a b : J → ℂ) :
    ‖∑ j ∈ S, a j * b j‖^2 ≤ (∑ j ∈ S, ‖a j‖^2) * (∑ j ∈ S, ‖b j‖^2) := by
  have h := norm_sum_le S (fun j => a j * b j)
  simp only [Complex.norm_mul] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (sum_mul_sq_le_sq_mul_sq S (fun j => ‖a j‖) (fun j => ‖b j‖))

private theorem norm_sq_to_complex (z : ℂ) : ((‖z‖^2 : ℝ) : ℂ) = z * conj z := by
  rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]

noncomputable def gram (L : Finset κ) (A : ι → κ → ℂ) (p q : ι) : ℂ :=
  ∑ j ∈ L, A p j * conj (A q j)

theorem gram_energy (H : Finset ι) (L : Finset κ) (A : ι → κ → ℂ) (c : ι → ℂ)
    {B : ℝ} (hr : ∀ p ∈ H, (∑ q ∈ H, ‖gram L A p q‖) ≤ B) :
    (∑ j ∈ L, ‖∑ i ∈ H, c i*A i j‖^2) ≤ B*∑ i ∈ H, ‖c i‖^2 := by
  have hsymm (p q : ι) : ‖gram L A p q‖ = ‖gram L A q p‖ := by
    have he : gram L A p q = conj (gram L A q p) := by
      unfold gram
      rw [map_sum]
      exact sum_congr rfl fun j _ => by rw [map_mul,starRingEnd_self_apply,mul_comm]
    rw [he,Complex.norm_conj]
  have hex : ((∑ j ∈ L, ‖∑ i ∈ H, c i*A i j‖^2 : ℝ):ℂ) =
      ∑ p ∈ H, ∑ q ∈ H, (c p*conj (c q))*gram L A p q := by
    rw [Complex.ofReal_sum]
    have hlocal (j : κ) :
        ((‖∑ i ∈ H, c i*A i j‖^2 : ℝ):ℂ) =
          ∑ p ∈ H, ∑ q ∈ H, (c p*conj (c q))*(A p j*conj (A q j)) := by
      rw [norm_sq_to_complex]
      simp only [map_sum,map_mul,sum_mul]
      simp only [mul_sum]
      exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring
    simp only [hlocal,gram,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun p _ => sum_comm
  have hz := congrArg Complex.re hex
  simp only [Complex.ofReal_re,Complex.re_sum] at hz
  rw [hz]
  refine le_trans ?_ (schur_quadratic H (fun p q => ‖gram L A p q‖)
    (fun p => ‖c p‖) _ (fun _ _ _ _ => norm_nonneg _) (fun p _ q _ => hsymm p q) hr)
  exact sum_le_sum fun p _ => sum_le_sum fun q _ => by
    simpa only [Complex.norm_mul,Complex.norm_conj] using
      (Complex.re_le_norm ((c p*conj (c q))*gram L A p q))

noncomputable def matrix (D : ι → κ → ℤ) (W : ι → κ → ℂ) (θ : Torus) (i : ι) (j : κ) : ℂ :=
  W i j * fourier (D i j) θ

theorem fibre_gram (H : Finset ι) (L : Finset κ) (D : ι → κ → ℤ) (W : ι → κ → ℂ)
    (θ : Torus) (u : ι → ℂ) (v : κ → ℂ) {B : ℝ} (hb : 0 ≤ B)
    (hr : ∀ i ∈ H, (∑ k ∈ H, ‖gram L (matrix D W θ) i k‖) ≤ B^2) :
    ‖fibre H L D W θ u v‖ ≤ B/2*((∑ i ∈ H, ‖u i‖^2)+(∑ j ∈ L, ‖v j‖^2)) := by
  let a (j : κ) := ∑ i ∈ H, conj (u i)*matrix D W θ i j
  have he : fibre H L D W θ u v = ∑ j ∈ L, a j*v j := by
    unfold fibre
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    unfold a matrix
    rw [sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  have he' := gram_energy H L (matrix D W θ) (fun i => conj (u i)) hr
  simp only [Complex.norm_conj] at he'
  let U := ∑ i ∈ H, ‖u i‖^2
  let V := ∑ j ∈ L, ‖v j‖^2
  have hu : 0 ≤ U := sum_nonneg fun _ _ => sq_nonneg _
  have hv : 0 ≤ V := sum_nonneg fun _ _ => sq_nonneg _
  rw [he]
  have h₂ : ‖∑ j ∈ L, a j*v j‖^2 ≤ B^2*U*V :=
    (norm_sum_mul_sq L a v).trans (mul_le_mul_of_nonneg_right he' hv)
  change ‖_‖ ≤ B/2*(U+V)
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [h₂,sq_nonneg (B*(U-V))]

theorem comparison_gram {M : Set Torus} (hm : MeasurableSet M)
    (H : Finset ι) (L : Finset κ) (D : ι → κ → ℤ) (ψ : ℤ → ℝ)
    (J K : Finset ℤ) (f : ι → ℤ → ℂ) (g : κ → ℤ → ℂ)
    (hψ : ∀ b ∈ J, ∀ a ∈ K, ψ (b-a)=1)
    {B : ℝ} (hb : 0 ≤ B)
    (hr : ∀ θ ∈ Mᶜ, ∀ i ∈ H,
      (∑ k ∈ H, ‖gram L (matrix D (fun i j => (ψ (D i j):ℂ)) θ) i k‖) ≤ B^2) :
    ‖∑ i ∈ H, ∑ j ∈ L, ∑ b ∈ J, ∑ a ∈ K, conj (f i b)*g j a*entry M ψ (D i j) b a‖ ≤
      B/2*((∑ i ∈ H, ∑ b ∈ J, ‖f i b‖^2)+(∑ j ∈ L, ∑ a ∈ K, ‖g j a‖^2)) :=
  comparison_transfer hm H L D ψ J K f g hψ (by positivity)
    (fun θ hθ u v => fibre_gram H L D _ θ u v hb (hr θ hθ))




theorem sparse_mellin {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {S : Set X} (hs : MeasurableSet S) (P m n : X → ℂ) {δ ε K : ℝ}
    (hp : ∀ᵐ t ∂μ, ‖P t‖ ≤ K) (hn : ∀ᵐ t ∂μ, ‖n t‖ ≤ ε)
    (hδ : ∀ᵐ t ∂μ, t ∉ S → ‖P t‖ ≤ δ)
    (hprod : Integrable (fun t => ‖m t*n t‖^2) μ)
    (hm : IntegrableOn (fun t => ‖m t‖^2) S μ)
    (hi : Integrable (fun t => ‖P t*m t*n t‖^2) μ) :
    (∫ t, ‖P t*m t*n t‖^2 ∂μ) ≤
      δ^2*(∫ t, ‖m t*n t‖^2 ∂μ) + (K^2*ε^2)*(∫ t in S, ‖m t‖^2 ∂μ) := by
  have hj := hm.integrable_indicator hs
  rw [← integral_indicator hs,← integral_const_mul,← integral_const_mul,
    ← integral_add (hprod.const_mul _) (hj.const_mul _)]
  apply integral_mono_ae hi ((hprod.const_mul _).add (hj.const_mul _))
  filter_upwards [hp,hn,hδ] with t ht ht' hd
  simp only [Pi.add_apply]
  by_cases h : t ∈ S
  · rw [Set.indicator_of_mem h]
    apply le_add_of_nonneg_of_le (by positivity)
    rw [norm_mul,norm_mul,mul_pow,mul_pow]
    calc
      _ = (‖P t‖^2*‖n t‖^2)*‖m t‖^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ht 2)
          (pow_le_pow_left₀ (norm_nonneg _) ht' 2) (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  · rw [Set.indicator_of_notMem h,mul_zero,add_zero,mul_assoc,norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hd h) 2) (sq_nonneg _)

theorem shift_char (n : ℤ) (θ η : Torus) :
    fourier n (θ+η) = fourier n θ * fourier n η := by
  simp only [fourier_apply,smul_add,toCircle_add,Circle.coe_mul]





theorem shifted_gram_transfer {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (H : Finset ι) (L : Finset κ) (D : ι → κ → ℤ) (W : ι → κ → ℂ)
    (θ : Torus) (u : ι → ℂ) (v : κ → ℂ) (η : X → Torus) (w : X → ℂ) (B : X → ℝ)
    (hi : ∀ i ∈ H, ∀ j ∈ L, Integrable (fun t => w t * fourier (D i j) (η t)) μ)
    (hw : ∀ i ∈ H, ∀ j ∈ L, W i j = ∫ t, w t * fourier (D i j) (η t) ∂μ)
    (hb : ∀ᵐ t ∂μ, 0 ≤ B t)
    (hint : Integrable (fun t => ‖w t‖ * B t) μ)
    (hr : ∀ᵐ t ∂μ, ∀ i ∈ H,
      (∑ k ∈ H, ‖gram L (matrix D (fun _ _ => 1) (θ+η t)) i k‖) ≤ B t^2) :
    ‖fibre H L D W θ u v‖ ≤
      (∫ t, ‖w t‖ * B t ∂μ)/2*((∑ i ∈ H, ‖u i‖^2)+(∑ j ∈ L, ‖v j‖^2)) := by
  let F (i : ι) (j : κ) (t : X) :=
    w t * fourier (D i j) (η t) * (fourier (D i j) θ * conj (u i) * v j)
  have hF (i) (hi' : i ∈ H) (j) (hj : j ∈ L) : Integrable (F i j) μ :=
    (hi i hi' j hj).mul_const _
  have he : fibre H L D W θ u v = ∫ t, ∑ i ∈ H, ∑ j ∈ L, F i j t ∂μ := by
    rw [integral_finsetSum]
    · apply sum_congr rfl
      intro i hi'
      rw [integral_finsetSum _ (hF i hi')]
      apply sum_congr rfl
      intro j hj
      unfold F
      rw [integral_mul_const,hw i hi' j hj]
    · intro i hi'
      exact integrable_finsetSum _ (hF i hi')
  let E := (∑ i ∈ H, ‖u i‖^2)+(∑ j ∈ L, ‖v j‖^2)
  rw [he]
  apply le_trans _ (le_of_eq (show (∫ t, (‖w t‖ * B t)*(E/2) ∂μ) =
      (∫ t, ‖w t‖ * B t ∂μ)/2*E by rw [integral_mul_const]; ring))
  apply norm_integral_le_of_norm_le (hint.mul_const _)
  filter_upwards [hb,hr] with t ht ht'
  have hid : (∑ i ∈ H, ∑ j ∈ L, F i j t) =
      w t * fibre H L D (fun _ _ => 1) (θ+η t) u v := by
    unfold F fibre
    simp only [Finset.mul_sum,shift_char,one_mul]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [hid,norm_mul]
  exact (mul_le_mul_of_nonneg_left (fibre_gram H L D _ _ u v ht ht') (norm_nonneg _)).trans
    (le_of_eq (by unfold E; ring))

noncomputable def det (i j : ℤ × ℤ) : ℤ := i.1*j.2-i.2*j.1

noncomputable def geom (S : Finset ℤ) (θ : Torus) (k : ℤ) : ℂ :=
  ∑ j ∈ S, fourier (k*j) θ

theorem det_gram (A B : Finset ℤ) (θ : Torus) (i k : ℤ × ℤ) :
    gram (A ×ˢ B) (matrix det (fun _ _ => 1) θ) i k =
    geom A θ (k.2-i.2) * geom B θ (i.1-k.1) := by
  unfold gram matrix geom
  rw [sum_product,sum_mul]
  apply sum_congr rfl
  intro a _
  rw [mul_sum]
  apply sum_congr rfl
  intro b _
  rw [one_mul,one_mul,← fourier_neg,← fourier_add,← fourier_add]
  congr 2
  unfold det
  dsimp
  ring



theorem det_gram_row (A B : Finset ℤ) (θ : Torus) (i : ℤ × ℤ) :
    (∑ k ∈ A ×ˢ B, ‖gram (A ×ˢ B) (matrix det (fun _ _ => 1) θ) i k‖) =
    (∑ a ∈ A, ‖geom B θ (i.1-a)‖) * (∑ b ∈ B, ‖geom A θ (b-i.2)‖) := by
  rw [sum_product,sum_mul]
  apply sum_congr rfl
  intro a _
  rw [mul_sum]
  apply sum_congr rfl
  intro b _
  rw [det_gram,norm_mul,mul_comm]

end SmoothPred.L5Kernel
end

end


section
namespace SmoothPred.C4Cyclic
open Finset
open scoped BigOperators Real

variable {J : ℕ} [NeZero J]

noncomputable def normalized (w : ZMod J → ℂ) (k : ZMod J) : ℂ :=
  (∑ n : ZMod J, w n * ZMod.stdAddChar (-(k*n))) / (J : ℂ)

def diff (w : ZMod J → ℂ) (n : ZMod J) : ℂ := w (n+1) - w n

private theorem char_norm (k : ZMod J) : ‖ZMod.stdAddChar k‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

theorem normalized_bound {w : ZMod J → ℂ} {A : ℝ} (hA : ∀ n, ‖w n‖ ≤ A)
    (k : ZMod J) : ‖normalized w k‖ ≤ A := by
  have hJ : (0 : ℝ) < J := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne J)
  rw [normalized, norm_div, Complex.norm_natCast, div_le_iff₀ hJ]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, char_norm, mul_one]
  calc
    _ ≤ ∑ _n : ZMod J, A := sum_le_sum fun n _ => hA n
    _ = _ := by simp [ZMod.card, nsmul_eq_mul, mul_comm]

theorem normalized_diff (w : ZMod J → ℂ) (k : ZMod J) :
    normalized (diff w) k = (ZMod.stdAddChar k-1) * normalized w k := by
  have hre (n : ZMod J) : -(k*n) = k + -(k*(n+1)) := by ring
  have hs :
      (∑ n : ZMod J, w (n+1) * ZMod.stdAddChar (-(k*n))) =
      ZMod.stdAddChar k * (∑ n : ZMod J, w n * ZMod.stdAddChar (-(k*n))) := by
    have hx : (∑ n : ZMod J, w (n+1) * ZMod.stdAddChar (-(k*(n+1)))) =
        ∑ n : ZMod J, w n * ZMod.stdAddChar (-(k*n)) :=
      Equiv.sum_comp (Equiv.addRight (1 : ZMod J)) (fun n => w n * ZMod.stdAddChar (-(k*n)))
    rw [← hx, mul_sum]
    exact sum_congr rfl fun n _ => by rw [hre n, AddChar.map_add_eq_mul]; ring
  unfold normalized diff
  simp_rw [sub_mul, sum_sub_distrib]
  rw [hs]
  ring

theorem normalized_second_diff (w : ZMod J → ℂ) (k : ZMod J) :
    normalized (diff (diff w)) k = (ZMod.stdAddChar k-1)^2 * normalized w k := by
  rw [normalized_diff, normalized_diff]
  ring


theorem char_sub_one_lower (k : ZMod J) :
    4*(k.valMinAbs.natAbs : ℝ)/(J : ℝ) ≤ ‖ZMod.stdAddChar k-1‖ := by
  have hJ : (0 : ℝ) < J := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne J)
  have hm : (k.valMinAbs.natAbs : ℝ) ≤ (J : ℝ)/2 := by
    have hi : 2*k.valMinAbs.natAbs ≤ J := by
      have := ZMod.natAbs_valMinAbs_le k
      omega
    have hi' : (2 : ℝ)*(k.valMinAbs.natAbs : ℝ) ≤ J := by exact_mod_cast hi
    linarith
  let x : ℝ := (2*π*(k.valMinAbs : ℝ))/(J : ℝ)
  have hx : |x/2| = π*(k.valMinAbs.natAbs : ℝ)/(J : ℝ) := by
    have hx' : x/2 = π*(k.valMinAbs : ℝ)/(J : ℝ) := by dsimp [x]; ring
    rw [hx', abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hJ]
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hxmax : |x/2| ≤ π/2 := by
    rw [hx, div_le_iff₀ hJ]
    nlinarith only [mul_le_mul_of_nonneg_left hm Real.pi_pos.le]
  have he : ZMod.stdAddChar k = Complex.exp (Complex.I * (x : ℂ)) := by
    nth_rw 1 [← ZMod.coe_valMinAbs k]
    rw [ZMod.stdAddChar_coe]
    push_cast
    dsimp [x]
    push_cast
    congr 1
    ring
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have u := mul_le_mul_of_nonneg_left (Real.mul_abs_le_abs_sin hxmax) (by norm_num : (0:ℝ) ≤ 2)
  rw [hx] at u
  refine le_trans (le_of_eq ?_) u
  field_simp [Real.pi_ne_zero, hJ.ne']
  ring


theorem normalized_nonzero_bound {w : ZMod J → ℂ} {E : ℝ}
    (hE : ∀ n, ‖diff (diff w) n‖ ≤ E) {k : ZMod J} (hk : k ≠ 0) :
    ‖normalized w k‖ ≤ E * (J : ℝ)^2 / (16*(k.valMinAbs.natAbs : ℝ)^2) := by
  have hk' : 0 < (k.valMinAbs.natAbs : ℝ) := by
    exact_mod_cast (Nat.pos_of_ne_zero (by
      intro h
      exact hk ((ZMod.valMinAbs_eq_zero _).1 (Int.natAbs_eq_zero.1 h))))
  have hJ : (0 : ℝ) < J := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne J)
  have hm := normalized_bound hE k
  rw [normalized_second_diff,norm_mul,norm_pow] at hm
  have hn := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (by positivity : 0 ≤ 4*(k.valMinAbs.natAbs : ℝ)/(J : ℝ)) (char_sub_one_lower k) 2)
    (norm_nonneg (normalized w k))).trans hm
  apply (le_div_iff₀ (by positivity)).2
  have he : (J : ℝ)^2 *
      ((4 * (k.valMinAbs.natAbs : ℝ) / (J : ℝ))^2 * ‖normalized w k‖) =
      ‖normalized w k‖ * (16*(k.valMinAbs.natAbs : ℝ)^2) := by
    field_simp [hJ.ne']
    ring
  rw [← he, mul_comm E]
  exact mul_le_mul_of_nonneg_left hn (sq_nonneg _)


end SmoothPred.C4Cyclic

end


section
namespace SmoothPred.C4Cyclic
open Finset
open scoped BigOperators

variable {J : ℕ} [NeZero J]

private theorem sum_Ioc_inv_sq_le {K : ℕ} (hK : 0 < K) (H : ℕ) :
    (∑ k ∈ Ioc K H, (1 : ℝ)/(k : ℝ)^2) ≤ 1/(K : ℝ) := by
  by_cases hKH : K ≤ H
  · have hs : Ioc K H = Ico (K+1) (H+1) := by
      ext k
      simp only [mem_Ioc, mem_Ico]
      omega
    let f (k : ℕ) : ℝ := -(1:(ℝ))/((k-1:ℕ):ℝ)
    rw [hs]
    calc
      _ ≤ ∑ k ∈ Ico (K+1) (H+1), (f (k+1) - f k) := by
        apply sum_le_sum
        intro k hk
        have hk0 : 1 < k := by have := (mem_Ico.mp hk).1; omega
        have hk' : 0 < (k : ℝ) := by positivity
        have hk1 : (1 : ℝ) < k := by exact_mod_cast hk0
        simp only [f, Nat.add_sub_cancel]
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
        field_simp [hk'.ne', (sub_pos.mpr hk1).ne']
        nlinarith only [sq_nonneg (k:ℝ), hk1]
      _ = f (H+1) - f (K+1) := sum_Ico_sub f (Nat.succ_le_succ hKH)
      _ ≤ _ := by
        simp only [f, Nat.add_sub_cancel, neg_div]
        linarith only [div_nonneg (zero_le_one : (0:ℝ) ≤ 1) (Nat.cast_nonneg H)]
  · have hz : Ioc K H = ∅ := eq_empty_iff_forall_notMem.mpr fun k hk =>
      hKH ((mem_Ioc.mp hk).1.le.trans (mem_Ioc.mp hk).2)
    rw [hz, sum_empty]
    positivity

omit [NeZero J] in
private theorem centered_abs_fiber_card (s : Finset (ZMod J)) (v : ℕ) :
    (s.filter fun k => k.valMinAbs.natAbs = v).card ≤ 2 := by
  let t := s.filter fun k => k.valMinAbs.natAbs = v
  change t.card ≤ 2
  by_cases hn : t.Nonempty
  · obtain ⟨k,hk⟩ := hn
    have hsub : t ⊆ {k,-k} := by
      intro l hl
      have hl' : l.valMinAbs.natAbs = v := (mem_filter.mp hl).2
      have hk' : k.valMinAbs.natAbs = v := (mem_filter.mp hk).2
      exact mem_insert.mpr (Or.imp id mem_singleton.mpr
        (ZMod.natAbs_valMinAbs_eq_natAbs_valMinAbs.mp (hl'.trans hk'.symm)))
    exact (card_le_card hsub).trans (by simpa using card_insert_le k ({-k} : Finset (ZMod J)))
  · rw [not_nonempty_iff_eq_empty.mp hn, card_empty]
    norm_num

private theorem centered_inv_sq_tail {K : ℕ} (hK : 0 < K) :
    (∑ k ∈ univ.filter (fun k : ZMod J => K < k.valMinAbs.natAbs),
      (1 : ℝ)/(k.valMinAbs.natAbs : ℝ)^2) ≤ 2/(K : ℝ) := by
  let s := (univ : Finset (ZMod J)).filter (fun k => K < k.valMinAbs.natAbs)
  have hs : ∀ k ∈ s, k.valMinAbs.natAbs ∈ Ioc K (J/2) :=
    fun k hk => mem_Ioc.mpr ⟨(mem_filter.mp hk).2, ZMod.natAbs_valMinAbs_le k⟩
  change (∑ k ∈ s, (1 : ℝ)/(k.valMinAbs.natAbs : ℝ)^2) ≤ _
  rw [← sum_fiberwise_of_maps_to' hs (fun n => (1 : ℝ)/(n : ℝ)^2)]
  calc
    _ ≤ ∑ v ∈ Ioc K (J/2), 2*((1 : ℝ)/(v : ℝ)^2) := by
      apply sum_le_sum
      intro v _
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast centered_abs_fiber_card s v)
        (by positivity)
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left
        (sum_Ioc_inv_sq_le hK (J/2)) (show (0:ℝ) ≤ 2 by norm_num)).trans_eq (by ring)

theorem normalized_tail_bound {w : ZMod J → ℂ} {E : ℝ} (hE0 : 0 ≤ E)
    (hE : ∀ n, ‖diff (diff w) n‖ ≤ E) {K : ℕ} (hK : 0 < K) :
    (∑ k ∈ univ.filter (fun k : ZMod J => K < k.valMinAbs.natAbs),
      ‖normalized w k‖) ≤ E*(J : ℝ)^2/(8*(K : ℝ)) := by
  let s := (univ : Finset (ZMod J)).filter (fun k => K < k.valMinAbs.natAbs)
  change (∑ k ∈ s, ‖normalized w k‖) ≤ _
  calc
    _ ≤ ∑ k ∈ s, (E*(J:ℝ)^2 / 16)*((1:ℝ)/(k.valMinAbs.natAbs : ℝ)^2) := by
      apply sum_le_sum
      intro k hk
      have hkK : K < k.valMinAbs.natAbs := (mem_filter.mp hk).2
      have hk' : k ≠ 0 := by intro he; subst k; simp at hkK
      have ha : (k.valMinAbs.natAbs : ℝ) ≠ 0 := by
        have : 0 < k.valMinAbs.natAbs := hK.trans hkK
        positivity
      refine (normalized_nonzero_bound hE hk').trans_eq ?_
      field_simp
    _ = (E*(J:ℝ)^2 / 16) * ∑ k ∈ s, (1:ℝ)/(k.valMinAbs.natAbs:ℝ)^2 := by rw [mul_sum]
    _ ≤ (E*(J:ℝ)^2 / 16) * (2/(K:ℝ)) :=
      mul_le_mul_of_nonneg_left (centered_inv_sq_tail hK) (by positivity)
    _ = _ := by
      have hK' : (0:ℝ) < K := by exact_mod_cast hK
      field_simp [hK'.ne']; ring

theorem normalized_sum_bound {w : ZMod J → ℂ} {E A : ℝ} (hE0 : 0 ≤ E) (hA0 : 0 ≤ A)
    (hE : ∀ n, ‖diff (diff w) n‖ ≤ E) (hA : ∀ n, ‖w n‖ ≤ A) :
    (∑ k : ZMod J, ‖normalized w k‖) ≤ 3*A + E*(J : ℝ)^2/8 := by
  have hcard : ((univ : Finset (ZMod J)).filter fun k => k.valMinAbs.natAbs ≤ 1).card ≤ 3 := by
    have h := card_le_card_of_injOn (s := (univ : Finset (ZMod J)).filter
        (fun k => k.valMinAbs.natAbs ≤ 1)) (t := Icc (-1 : ℤ) 1) ZMod.valMinAbs
      (fun k hk => by
        have he : |k.valMinAbs| ≤ 1 := by
          rw [Int.abs_eq_natAbs]
          exact_mod_cast (mem_filter.mp hk).2
        exact mem_Icc.mpr (abs_le.mp he))
      (ZMod.injective_valMinAbs.injOn)
    exact h.trans (by simp)
  rw [← sum_filter_add_sum_filter_not (p := fun k : ZMod J => k.valMinAbs.natAbs ≤ 1)]
  simp only [not_le]
  apply add_le_add _ (by simpa using normalized_tail_bound hE0 hE (K := 1) (by decide))
  calc
    _ ≤ ∑ _k ∈ (univ : Finset (ZMod J)).filter (fun k => k.valMinAbs.natAbs ≤ 1), A :=
      sum_le_sum fun k _ => normalized_bound hA k
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hA0



end SmoothPred.C4Cyclic

end
