import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.WindowFailures
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.StageSupport
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.StripPayment
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.PriceEngine
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.JointPayment
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.StageDefinition
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.BoxMeasure

section PartAnglePadBoundary

namespace Tri.Price

open Finset Angle LayerBox LayerPolicy TripleSwitch

noncomputable section

private theorem layer_closed (L p z : ℝ) : IsClosed {t | LayerT L p z t} := by
  simp only [LayerT,LayerQ,Set.ofPred_or,Set.ofPred_and]
  repeat' first | apply IsClosed.union | apply IsClosed.inter |
    exact isClosed_le (by fun_prop) (by fun_prop)

private theorem fourth_closed (L p z w : ℝ) : IsClosed {t | FourthT L p z w t} := by
  simp only [FourthT,LayerQ,Set.ofPred_or,Set.ofPred_and]
  repeat' first | apply IsClosed.union | apply IsClosed.inter |
    exact isClosed_le (by fun_prop) (by fun_prop)

/-- The tests are closed in the source coordinate, so their simultaneous
failure persists at points just inside the half-open angular window. -/
private theorem move_source {L p z w x ε : ℝ} {late : Bool}
    (hx : x ∈ sourceBand) (h₃ : ¬ LayerT L p z x)
    (h₄ : late = true → ¬ FourthT L p z w x) (hε : 0 < ε) :
    ∃ y ∈ Set.Ico (2/7:ℝ) (3/7), |x-y| ≤ ε ∧
      ¬ LayerT L p z y ∧ (late = true → ¬ FourthT L p z w y) := by
  have hop : IsOpen {t | ¬ LayerT L p z t ∧ (late = true → ¬ FourthT L p z w t)} := by
    rw [Set.ofPred_and]
    apply (layer_closed L p z).isOpen_compl.inter
    cases late
    · simp
    simp only [true_implies]
    exact (fourth_closed L p z w).isOpen_compl
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp hop x ⟨h₃,h₄⟩
  rcases hx.2.eq_or_lt with he|he
  · let d := min (1/7 : ℝ) (min ε (r/2))
    have hd : 0 < d := by unfold d; positivity
    have hd₁ : d ≤ 1/7 := min_le_left _ _
    have hd₂ : d ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
    have hd₃ : d ≤ r/2 := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨x-d,⟨by linarith,by linarith⟩,by rw [sub_sub_cancel,abs_of_pos hd]; exact hd₂,hb ?_⟩
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith
  exact ⟨x,⟨hx.1,he⟩,by simpa using hε.le,h₃,h₄⟩

variable {b : Box} {high : Values} {D T : List Span} {s : Point} {d θ : ℝ} {n : ℕ}

/-- Angular facets allow an arbitrarily small perturbation. The two
exceptional strip endpoints are independent of the grid index. -/
theorem ClosedWitness.toWitness {p : PrimeTriple} {ε : ℝ}
    (hw : ClosedWitness b s d θ n p) (hb : Valid b) (hs : UnitPoint s)
    (hx : d ≠ 5/24-(b.atPoint s).p/2)
    (hz : d ≠ (b.atPoint s).p/2-third (b.atPoint s)) (hε : 0 < ε) :
    Witness b s d (θ+ε) n p := by
  obtain ⟨a₁,a₂,a₃,e₁,e₂,e₃,h₀,hu,hv,h₁,h₂,h₃,hrest⟩ := hw
  have htest := level_failure (hb.bound_L hs) |>.mp hrest
  obtain ⟨hl,h₃',h₄'⟩ := htest
  obtain ⟨hX,h₁',h₂',h₃''⟩ := LayerRect.fail_iff.mp h₃'
  have h₄ := fun h => FourthTest.fail_iff.mp (h₄' h)
  obtain ⟨y₁,hy₁,d₁,u₁,v₁⟩ := move_source h₁ h₁' (fun h => (h₄ h).2.1) hε
  obtain ⟨y₂,hy₂,d₂,u₂,v₂⟩ := move_source h₂ h₂' (fun h => (h₄ h).2.2.1) hε
  obtain ⟨y₃,hy₃,d₃,u₃,v₃⟩ := move_source h₃ h₃'' (fun h => (h₄ h).2.2.2) hε
  exact ⟨y₁,y₂,y₃,(abs_sub_le _ a₁ _).trans (add_le_add e₁ d₁),
    (abs_sub_le _ a₂ _).trans (add_le_add e₂ d₂),(abs_sub_le _ a₃ _).trans (add_le_add e₃ d₃),
    h₀,hu.lt_of_ne (fun he => hx (by linarith)),hv.lt_of_ne (fun he => hz (by linarith)),
    hy₁,hy₂,hy₃,(level_failure (hb.bound_L hs)).mpr
      ⟨hl,LayerRect.fail_iff.mpr ⟨hX,u₁,u₂,u₃⟩,
        fun h => FourthTest.fail_iff.mpr ⟨(h₄ h).1,v₁ h,v₂ h,v₃ h⟩⟩⟩

theorem Geometric.grid_closed_le (g : Geometric b high D T) (hb : Valid b)
    (hs : UnitPoint s) (hn : 0 < n) (ht : 0 ≤ θ) (hu : θ+1/(n:ℝ)+1/(n:ℝ) ≤ 1)
    (hx : d ≠ 5/24-(b.atPoint s).p/2)
    (hz : d ≠ (b.atPoint s).p/2-third (b.atPoint s))
    (f : PrimeTriple → ℝ) (hmax : ∀ p ∈ allTriangleIndices n, f p ≤ 1)
    (hsupp : ∀ p ∈ allTriangleIndices n, 0 < f p → ClosedWitness b s d θ n p) :
    gridMass n f ≤ (evaluated D s).indicator
      (fun _ => bandAngle (evaluated T s) + meshError n T.length (θ+1/(n:ℝ))) d :=
  g.grid_le hs hn (by positivity) hu f hmax fun p hp hfp =>
    (hsupp p hp hfp).toWitness hb hs hx hz (by positivity)

open scoped Classical

def Representatives (n : ℕ) (θ : ℝ) (α : PrimeTriple → Fin 3 → ℝ) : Prop :=
  ∀ p ∈ allTriangleIndices n,
    |nodeExponent n p.1 - α p 0| ≤ θ ∧ |nodeExponent n p.2.1 - α p 1| ≤ θ ∧
      |nodeExponent n p.2.2 - α p 2| ≤ θ

theorem Geometric.representative_grid_le (g : Geometric b high D T) (hb : Valid b)
    (hs : UnitPoint s) (hn : 0 < n) (ht : 0 ≤ θ) (hu : θ+1/(n:ℝ)+1/(n:ℝ) ≤ 1)
    (hx : d ≠ 5/24-(b.atPoint s).p/2)
    (hz : d ≠ (b.atPoint s).p/2-third (b.atPoint s))
    {α : PrimeTriple → Fin 3 → ℝ} (hα : Representatives n θ α) :
    gridMass n (fun p => if ClosedCharge b s d (α p 0) (α p 1) (α p 2) then 1 else 0) ≤
      (evaluated D s).indicator
        (fun _ => bandAngle (evaluated T s) + meshError n T.length (θ+1/(n:ℝ))) d := by
  refine g.grid_closed_le hb hs hn ht hu hx hz _ (fun _ _ => by split <;> norm_num) ?_
  intro p hp hf
  obtain ⟨e₁,e₂,e₃⟩ := hα p hp
  exact ⟨α p 0,α p 1,α p 2,e₁,e₂,e₃,by by_contra h; simp [h] at hf⟩

end
end Tri.Price

end PartAnglePadBoundary

section PartAnglePadCount

namespace Tri.Price

open Finset Angle LayerBox TripleSwitch

namespace Win

private theorem put_length (a : Item) (xs : List Item) :
    (put a xs).length = xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    rw [put]
    split <;> simp only [List.length_cons,ih]

private theorem offer_size {xs : List Item} {n : ℕ} (F : Frame) (low high a b off : ℕ)
    (h : xs.length ≤ n) : (offer F low high a b off xs).length ≤ n+1 := by
  unfold offer
  dsimp only
  split
  · rw [put_length]
    exact Nat.add_le_add_right h 1
  exact Nat.le_succ_of_le h

private theorem retain_size (head left : ℕ) (xs : List Item) :
    (retain head left xs).length ≤ xs.length := by
  induction xs generalizing head left with
  | nil => exact le_rfl
  | cons a as ih =>
    rw [retain,List.length_cons]
    split
    · rw [List.length_cons]
      exact Nat.succ_le_succ (ih _ _)
    exact Nat.le_succ_of_le (ih _ _)

private theorem suffix_size (high : ℕ) (xs : Bands) :
    (suffix high xs).2.length = xs.length := by
  induction xs <;> simp_all only [suffix,List.length_cons]

private theorem forward_size (low high : ℕ) (xs : Bands) :
    (forward low high xs).length ≤ xs.length+1 := by
  induction xs generalizing low with
  | nil => simp only [forward,keepGap]; split <;> simp
  | cons a as ih =>
    rw [forward,keepGap,List.length_cons]
    split
    · exact Nat.le_succ_of_le (ih _)
    rw [List.length_cons]
    exact Nat.succ_le_succ (ih _)

private theorem collect_size {xs : List Item} {n : ℕ} (low high : ℕ)
    (h : xs.length ≤ n) : (collect low high xs).length ≤ n+1 := by
  unfold collect
  refine (forward_size _ _ _).trans ?_
  rw [suffix_size]
  exact Nat.succ_le_succ ((retain_size _ _ _).trans h)

theorem tBands_size (f : Frame) : (tBands f).length ≤ 7 := by
  refine collect_size _ _ (n := 6) ?_
  unfold tWindows sourcePair
  dsimp only
  split
  · repeat' apply offer_size
    decide
  · repeat' apply offer_size
    decide

theorem dBands_size (f : Frame) : (dBands f).2.length ≤ 7 := by
  refine collect_size _ _ (n := 6) ?_
  unfold dWindows reflectPair
  dsimp only
  split
  · repeat' apply offer_size
    decide
  · repeat' apply offer_size
    decide

end Win

variable {b : Box} {high : Values} {D T : List Span} {s : Point} {d : ℝ} {n : ℕ}

theorem Geometric.t_length (g : Geometric b high D T) : T.length ≤ 7 :=
  g.tRead.length_eq ▸ Win.tBands_size (frame b)

theorem Geometric.d_length (g : Geometric b high D T) : D.length ≤ 7 :=
  g.dRead.length_eq ▸ Win.dBands_size (frame b)

noncomputable section
open scoped Classical

/-- A uniform error for the actual grid representatives, independent of
the box, the strip and the shape of the angular windows. -/
theorem Geometric.grid_exact_le (g : Geometric b high D T) (hb : Valid b)
    (hs : UnitPoint s) (hn : 2 ≤ n)
    (hx : d ≠ 5/24-(b.atPoint s).p/2)
    (hz : d ≠ (b.atPoint s).p/2-third (b.atPoint s)) :
    gridMass n (fun p => if ClosedCharge b s d (nodeExponent n p.1)
      (nodeExponent n p.2.1) (nodeExponent n p.2.2) then 1 else 0) ≤
    (evaluated D s).indicator
      (fun _ => bandAngle (evaluated T s) + meshError n 7 (1/(n:ℝ))) d := by
  have hn₂ : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn₁ : 0 < (n:ℝ) := by linarith
  have hu : 0+1/(n:ℝ)+1/n ≤ 1 := by
    rw [zero_add,← add_div,div_le_iff₀ hn₁]
    linarith
  refine (g.grid_closed_le hb hs (by omega) le_rfl hu hx hz _
    (fun _ _ => by split <;> norm_num) ?_).trans ?_
  · intro p hp h
    refine ⟨nodeExponent n p.1,nodeExponent n p.2.1,nodeExponent n p.2.2,
      by simp,by simp,by simp,?_⟩
    by_contra hc
    simp [hc] at h
  by_cases hd : d ∈ evaluated D s
  · rw [Set.indicator_of_mem hd,Set.indicator_of_mem hd,zero_add]
    have hT : (T.length:ℝ) ≤ (7:ℕ) := by exact_mod_cast g.t_length
    unfold meshError
    gcongr
  simp [Set.indicator_of_notMem hd]

end
end Tri.Price

end PartAnglePadCount

section PartPricePaidGeometry

namespace Tri.Price
open LayerBox Angle MeasureTheory TripleSwitch
open scoped Classical

noncomputable section

variable {b : Box} {s : Point} {d : ℝ} {n : ℕ} {D T : List Span} {high : Values}

private theorem axis_inside {t a c : ℝ} (ht : t ∈ Set.Icc 0 1) (ha : a ≤ c) :
    edge t a c ∈ Set.Icc a c := by
  unfold edge
  exact ⟨by linarith [mul_le_mul_of_nonneg_left ha ht.1],
    by linarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht.2)]⟩

theorem Valid.k_bound (hb : Valid b) (hs : UnitPoint s) : (b.atPoint s).k ≤ 1/8 := by
  have hk : b.lo.k ≤ b.hi.k :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hb.ordK) (Nat.cast_nonneg _)
  have h₀ : b.hi.k ≤ 1/8 := by
    change (b.k₁:ℝ)/scale ≤ 1/8
    have h₁ : (8:ℝ)*b.k₁ ≤ scale := by exact_mod_cast hb.k
    exact (div_le_iff₀ (by norm_num [scale] : (0:ℝ)<scale)).mpr (by linarith)
  exact (axis_inside hs.1 hk).2.trans h₀

theorem Valid.u_inside (hb : Valid b) (hs : UnitPoint s) :
    (b.atPoint s).u ∈ Set.Icc b.lo.u b.hi.u :=
  axis_inside hs.2.2.1
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hb.ordU) (Nat.cast_nonneg _))

theorem Valid.stageW_eq (hb : Valid b) (hs : UnitPoint s)
    (hcut : b.row.stage=2 → 5*b.row.hi ≤ b.row.den ∨ b.row.den ≤ 5*b.row.lo)
    (hp : (b.atPoint s).p ≤ 5/12) :
    stageW b.row.stage (b.atPoint s) = b.W (b.atPoint s) := by
  let r := b.atPoint s
  have hδ : 0 ≤ level r-r.p := by
    dsimp [r,level]
    linarith [hb.k_bound hs]
  have hd : 0 < (b.row.den:ℝ) := Nat.cast_pos.mpr hb.den
  by_cases h : b.row.stage = 2
  · have he :
        min (third r) ((level r-r.p-third r)/4) =
          if 5*b.row.hi ≤ b.row.den then third r else (level r-r.p-third r)/4 := by
      split
      · rename_i hh
        have hhi : (5:ℝ)*b.row.hi ≤ b.row.den := by exact_mod_cast hh
        have ht : r.u ≤ 1/5 := (hb.u_inside hs).2.trans
          ((div_le_iff₀ hd).mpr (by linarith))
        exact min_eq_left (by unfold third; linarith [mul_le_mul_of_nonneg_right ht hδ])
      rename_i hh
      have hlo : (b.row.den:ℝ) ≤ 5*b.row.lo := by exact_mod_cast (hcut h).resolve_left hh
      have ht : 1/5 ≤ r.u := le_trans ((le_div_iff₀ hd).mpr (by linarith)) (hb.u_inside hs).1
      exact min_eq_right (by unfold third; linarith [mul_le_mul_of_nonneg_right ht hδ])
    change stageW b.row.stage r = b.W r
    simp only [stageW,Box.W,h,show ¬(2:ℕ)=1 by decide,ite_false,ite_true,he]
  simp only [stageW,Box.W,h,ite_false]

theorem Valid.stage_closed (hb : Valid b) (hs : UnitPoint s)
    (hcut : b.row.stage=2 → 5*b.row.hi ≤ b.row.den ∨ b.row.den ≤ 5*b.row.lo)
    (d a c e : ℝ) :
    stageEvent b.row.stage (b.atPoint s) d a c e ↔ ClosedCharge b s d a c e := by
  by_cases hp : (b.atPoint s).p ≤ 5/12
  · simp only [stageEvent,ClosedCharge,hb.stageW_eq hs hcut hp]
    rfl
  constructor <;> rintro ⟨h₀,hx,_⟩ <;> exfalso <;> linarith

theorem Geometric.stage_grid_le (g : Geometric b high D T) (hn : 2 ≤ n)
    (hb : Valid b) (hs : UnitPoint s)
    (hcut : b.row.stage=2 → 5*b.row.hi ≤ b.row.den ∨ b.row.den ≤ 5*b.row.lo)
    (hx : d ≠ 5/24-(b.atPoint s).p/2)
    (hz : d ≠ (b.atPoint s).p/2-third (b.atPoint s)) :
    gridMass n (eventFlag n b.row.stage (b.atPoint s) d) ≤
    (evaluated D s).indicator
      (fun _ => bandAngle (evaluated T s) + meshError n 7 (1/(n:ℝ))) d := by
  have he : eventFlag n b.row.stage (b.atPoint s) d =
      fun i => if ClosedCharge b s d (nodeExponent n i.1) (nodeExponent n i.2.1)
        (nodeExponent n i.2.2) then (1:ℝ) else 0 := by
    funext i
    simp only [eventFlag,hb.stage_closed hs hcut]
  rw [he]
  exact g.grid_exact_le hb hs hn hx hz

theorem Valid.grid_kernel {n : ℕ} (hb : Valid b) (hs : UnitPoint s)
    (hu : 1/14 ≤ (b.atPoint s).u)
    (h : gridMass n (eventFlag n b.row.stage (b.atPoint s) d) ≠ 0) :
    0 ≤ stripKernel (b.atPoint s).p d ∧ stripKernel (b.atPoint s).p d ≤ 30000 := by
  obtain ⟨hd,hx,hy⟩ := eventFlag_support h
  have hδ : 1/12 ≤ level (b.atPoint s)-(b.atPoint s).p := by
    unfold level
    linarith [hb.k_bound hs]
  have hz : 1/168 ≤ third (b.atPoint s) := by
    unfold third
    have hh := mul_le_mul hu hδ (by norm_num) (by linarith)
    linarith
  have hp := stripKernel_bound (by norm_num) hd (hz.trans hy)
  exact ⟨hp.1,hp.2.trans (by norm_num)⟩

end
end Tri.Price

end PartPricePaidGeometry

section PartPriceStripCover

namespace Tri.Price

open Finset Filter MeasureTheory Bary LayerBox Angle

noncomputable section

private theorem strip_union {ι : Type*} [LinearOrder ι]
    (I : Finset ι) {l r : ι → ℝ} {p U : ℝ}
    (h : ∀ i ∈ I, 0 ≤ l i ∧ l i ≤ r i ∧ r i ≤ U)
    (hord : ∀ i ∈ I, ∀ j ∈ I, i < j → r i ≤ l j) (hU : U < p/2) :
    let f := (realBands I l r).indicator (stripKernel p)
    Integrable f ∧ (∫ d, f d) =
      ∑ i ∈ I, (harmonicStrip p (r i)-harmonicStrip p (l i)) ∧ 0 ≤ f := by
  intro f
  have hB : realBands I l r ⊆ Set.Icc 0 U := by
    intro d hd
    obtain ⟨i,hi,hl,hr⟩ := mem_realBands.mp hd
    exact ⟨(h i hi).1.trans hl,hr.le.trans (h i hi).2.2⟩
  have hI : IntegrableOn (stripKernel p) (Set.Icc 0 U) :=
    (stripKernel_continuousOn le_rfl hU).integrableOn_Icc
  have hm := realBands_measurable I l r
  refine ⟨(hI.mono_set hB).integrable_indicator hm,?_,?_⟩
  · have hdis : (↑I : Set ι).PairwiseDisjoint (fun i => Set.Ico (l i) (r i)) := by
      intro i hi j hj hij
      apply Set.disjoint_left.mpr
      intro d hdi hdj
      rcases lt_or_gt_of_ne hij with hlt|hgt
      · exact hdi.2.not_ge ((hord i hi j hj hlt).trans hdj.1)
      exact hdj.2.not_ge ((hord j hj i hi hgt).trans hdi.1)
    have hi : ∀ i ∈ I, IntegrableOn (stripKernel p) (Set.Ico (l i) (r i)) := by
      intro i hi
      exact hI.mono_set (fun _ hd => hB (mem_realBands.mpr ⟨i,hi,hd⟩))
    unfold f
    rw [integral_indicator hm,realBands,
      integral_biUnion_finset I (fun _ _ => measurableSet_Ico) hdis hi]
    refine sum_congr rfl fun i hm => ?_
    obtain ⟨hl,hlr,hr⟩ := h i hm
    rw [integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le hlr,
      harmonicStrip_integral hl hlr (hr.trans_lt hU)]
  intro d
  change 0 ≤ (realBands I l r).indicator (stripKernel p) d
  by_cases hd : d ∈ realBands I l r
  · rw [Set.indicator_of_mem hd,stripKernel]
    obtain ⟨hd₀,hd₁⟩ := hB hd
    rw [show (p/2)^2-d^2 = (p/2-d)*(p/2+d) by ring]
    exact div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))
  simp [hd]

variable {b : Box} {high : Values} {D T : List Span} {x : EndpointCoordinate}

theorem Geometric.strip_integral (g : Geometric b high D T) (hb : Valid b)
    (hs : UnitPoint (pointOfCoordinate x)) (hR : b.dTop < b.lo.p/2) :
    let f := (evaluated D (pointOfCoordinate x)).indicator (stripKernel b.lo.p)
    Integrable f ∧ (∫ d, f d) = stripWindow b D x ∧ 0 ≤ f := by
  intro f
  have he : 2*((b.rNumer:ℝ)/b.full) = b.lo.p := by rw [hb.radius]; ring
  rw [stripWindow,he]
  refine strip_union univ (l := fun i => endpointFn (D.get i).a x)
    (r := fun i => endpointFn (D.get i).b x) (U := b.dTop) ?_ ?_ hR
  · intro i _
    have h := g.d_bound hb (D.get i) (List.get_mem _ i)
    unfold endpointFn
    refine ⟨?_,interp_mono hs (fun j => (h j).2.1),?_⟩
    · rw [← interp_const 0 (pointOfCoordinate x)]
      exact interp_mono hs (fun j => (h j).1)
    rw [← interp_const b.dTop (pointOfCoordinate x)]
    exact interp_mono hs (fun j => (h j).2.2)
  intro i _ j _ hij
  exact interp_mono hs (List.Pairwise.rel_getElem_of_lt i.isLt j.isLt g.dChain hij)

/-- Restricting the nonnegative strip integral to the physical d-domain
is bounded by the full endpoint expression used in the certificate. -/
theorem Geometric.strip_cover (g : Geometric b high D T) (hb : Valid b)
    (hs : UnitPoint (pointOfCoordinate x)) (hR : b.dTop < b.lo.p/2) :
    Integrable ((evaluated D (pointOfCoordinate x)).indicator (stripKernel b.lo.p))
      (volume.restrict (Set.Icc (0:ℝ) (5/24))) ∧
    (∫ d in Set.Icc (0:ℝ) (5/24),
      (evaluated D (pointOfCoordinate x)).indicator (stripKernel b.lo.p) d) ≤
      stripWindow b D x ∧ 0 ≤ stripWindow b D x := by
  obtain ⟨hI,he,h₀⟩ := g.strip_integral hb hs hR
  rw [← he]
  exact ⟨hI.mono_measure Measure.restrict_le_self,
    setIntegral_le_integral hI (Eventually.of_forall h₀),integral_nonneg h₀⟩

end
end Tri.Price

end PartPriceStripCover

section PartPricePaid

namespace Tri.Price
open Bary LayerBox Angle MeasureTheory TripleSwitch
open scoped Classical

noncomputable section

variable {b : Box} {x : EndpointCoordinate} {s : Point} {n : ℕ} {D T : List Span} {high : Values}

private theorem Geometric.paid_major (g : Geometric b high D T) (hn : 2 ≤ n)
    (hb : Valid b) (hs : UnitPoint s)
    (hu : 1/14 ≤ (b.atPoint s).u)
    (hcut : b.row.stage=2 → 5*b.row.hi ≤ b.row.den ∨ b.row.den ≤ 5*b.row.lo)
    (M : ℝ → ℝ) (hM : 0 ≤ M)
    (hi : Integrable M (volume.restrict (Set.Icc (0:ℝ) (5/24))))
    (hcover : ∀ d ∈ evaluated D s,
      stripKernel (b.atPoint s).p d * bandAngle (evaluated T s) ≤ M d) :
    paid n b.row.stage (b.atPoint s) ≤ ∫ d in Set.Icc (0:ℝ) (5/24), M d := by
  let r := b.atPoint s
  let μ := volume.restrict (Set.Icc (0:ℝ) (5/24))
  let f := fun d => stripKernel r.p d * gridMass n (eventFlag n b.row.stage r d)
  let E := meshError n 7 (1/(n:ℝ))
  have hE : 0 ≤ E := by unfold E meshError; positivity
  have hf : 0 ≤ᵐ[μ] f := by
    filter_upwards with d
    change 0 ≤ stripKernel r.p d * gridMass n (eventFlag n b.row.stage r d)
    by_cases hz : gridMass n (eventFlag n b.row.stage r d) = 0
    · rw [hz,mul_zero]
    exact mul_nonneg (hb.grid_kernel hs hu hz).1 (eventFlag_mass_nonneg _ _ _ _)
  have hupper : f ≤ᵐ[μ] fun d => M d + 30000*E := by
    filter_upwards [μ.ae_ne (5/24-r.p/2), μ.ae_ne (r.p/2-third r)] with d h₁ h₂
    change stripKernel r.p d * gridMass n (eventFlag n b.row.stage r d) ≤ M d + 30000*E
    by_cases hz : gridMass n (eventFlag n b.row.stage r d) = 0
    · rw [hz,mul_zero]
      exact add_nonneg (hM d) (by positivity)
    obtain ⟨hk,hk'⟩ := hb.grid_kernel hs hu hz
    have h₃ := g.stage_grid_le hn hb hs hcut h₁ h₂
    have hd : d ∈ evaluated D s := by
      by_contra hd
      rw [Set.indicator_of_notMem hd] at h₃
      exact hz (le_antisymm h₃ (eventFlag_mass_nonneg _ _ _ _))
    rw [Set.indicator_of_mem hd] at h₃
    refine (mul_le_mul_of_nonneg_left h₃ hk).trans ?_
    rw [mul_add]
    exact add_le_add (hcover d hd) (mul_le_mul_of_nonneg_right hk' hE)
  have hc : Integrable (fun _ : ℝ => 30000*E) μ := integrable_const _
  have hle := integral_mono_of_nonneg hf (hi.add hc) hupper
  change Integrable M μ at hi
  change (∫ d, f d ∂μ) ≤ ∫ d, M d + 30000*E ∂μ at hle
  rw [integral_add hi hc,integral_const,smul_eq_mul] at hle
  have hmass : μ.real Set.univ = 5/24 := by
    simp [μ,Measure.real]
    norm_num
  rw [hmass] at hle
  apply max_le (integral_nonneg hM)
  change (∫ d, f d ∂μ) - 10000*E ≤ ∫ d, M d ∂μ
  linarith

theorem Geometric.paid_eq_zero (g : Geometric b high D T) (hn : 2 ≤ n)
    (hb : Valid b) (hs : UnitPoint (pointOfCoordinate x))
    (hu : 1/14 ≤ (b.atPoint (pointOfCoordinate x)).u)
    (hcut : b.row.stage=2 → 5*b.row.hi ≤ b.row.den ∨ b.row.den ≤ 5*b.row.lo)
    (he : D=[] ∨ T=[]) :
    paid n b.row.stage (b.atPoint (pointOfCoordinate x)) = 0 := by
  refine le_antisymm ?_ (paid_nonneg _ _ _)
  refine (g.paid_major hn hb hs hu hcut (fun _ => 0) (fun _ => le_rfl)
    (integrable_const _) ?_).trans (by simp)
  intro d hd
  rcases he with h|h
  · simp [mem_evaluated,h] at hd
  have ha : evaluated T (pointOfCoordinate x) = ∅ := by ext z; simp [mem_evaluated,h]
  simp [ha,bandAngle,angularForm,jointWeight,bandFlag]

private theorem Geometric.strip_mono (g : Geometric b high D T) (hb : Valid b)
    (hs : UnitPoint s) (hR : b.dTop < b.lo.p/2)
    {d : ℝ} (hd : d ∈ evaluated D s) :
    stripKernel (b.atPoint s).p d ≤ stripKernel b.lo.p d := by
  obtain ⟨I,hI,ha,hb'⟩ := mem_evaluated.mp hd
  have h₁ : 0 ≤ d := by
    refine le_trans ?_ ha
    rw [← interp_const 0 s]
    exact interp_mono hs (fun i => (g.d_bound hb I hI i).1)
  have h₂ : d < b.lo.p/2 := by
    refine hb'.trans_le (le_trans ?_ hR.le)
    rw [← interp_const b.dTop s]
    exact interp_mono hs (fun i => (g.d_bound hb I hI i).2.2)
  have hp := hb.lo_le hs
  rw [stripKernel_mul,stripKernel_mul]
  apply one_div_le_one_div_of_le (mul_pos (by linarith) (by linarith))
  exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)

theorem Geometric.paid_le (g : Geometric b high D T) (hn : 2 ≤ n)
    (hb : Valid b) (hs : UnitPoint (pointOfCoordinate x))
    (hu : 1/14 ≤ (b.atPoint (pointOfCoordinate x)).u)
    (hcut : b.row.stage=2 → 5*b.row.hi ≤ b.row.den ∨ b.row.den ≤ 5*b.row.lo)
    (hR : b.dTop < b.lo.p/2) :
    paid n b.row.stage (b.atPoint (pointOfCoordinate x)) ≤
      stripWindow b D x * angleWindow T x := by
  let f := (evaluated D (pointOfCoordinate x)).indicator (stripKernel b.lo.p)
  have ha : 0 ≤ angleWindow T x := bandAngle_nonneg _
  obtain ⟨hi,hf,_⟩ := g.strip_cover hb hs hR
  have hf₀ : 0 ≤ f := (g.strip_integral hb hs hR).2.2
  refine (g.paid_major hn hb hs hu hcut (fun d => f d * angleWindow T x)
    (fun d => mul_nonneg (hf₀ d) ha) (hi.mul_const _) ?_).trans ?_
  · intro d hd
    unfold f
    rw [Set.indicator_of_mem hd]
    exact mul_le_mul_of_nonneg_right (g.strip_mono hb hs hR hd) ha
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right hf ha

end
end Tri.Price

end PartPricePaid

section PartPricePaidCell

namespace Tri.Price

open MeasureTheory Filter Tri.Bary LayerBox
open scoped ENNReal

noncomputable section

theorem Box.measurable_paid_at (b : Box) (n : ℕ) :
    Measurable (fun x : EndpointCoordinate => paid n b.row.stage (b.atPoint (pointOfCoordinate x))) := by
  have hk : Measurable (fun x : EndpointCoordinate => x.1) := measurable_id.fst
  have hp : Measurable (fun x : EndpointCoordinate => x.2.1) := measurable_id.snd.fst
  have hu : Measurable (fun x : EndpointCoordinate => x.2.2.1) := measurable_id.snd.snd.fst
  have hv : Measurable (fun x : EndpointCoordinate => x.2.2.2.1) := measurable_id.snd.snd.snd.fst
  have he {f : EndpointCoordinate → ℝ} (hf : Measurable f) (a c : ℝ) :
      Measurable (fun x => edge (f x) a c) :=
    (hf.mul_const c).add ((measurable_const.sub hf).mul_const a)
  exact measurable_paid n b.row.stage (he hk b.lo.k b.hi.k) (he hp b.lo.p b.hi.p)
    (he hu b.lo.u b.hi.u) (he hv b.lo.v b.hi.v)

set_option maxHeartbeats 1000000 in
theorem Geometric.checkedCell_paid {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {b : Box} {high : Values} {D T : List Span} (g : Geometric b high D T) (hb : Valid b)
    (hδ : 0 < b.delta) (hcheck : checkedCell b < whole) (hc : b.row.center ≤ 65536)
    (law : VarianceBox) (hcenter : law.center = b.mean) (hfactor : law.factor = (b.variance:ℝ)/1000)
    {n : ℕ} (hn : 2 ≤ n)
    (hcut : b.row.stage = 2 → 5*b.row.hi ≤ b.row.den ∨ b.row.den ≤ 5*b.row.lo)
    {transport : X → EndpointCoordinate} (hmap : AEMeasurable transport ν)
    (hν : Measure.map transport ν ≤ ENNReal.ofReal b.paymentMass • law.law.measure)
    (hlo : ∀ᵐ x ∂ν, 1/14 ≤ (b.atPoint (pointOfCoordinate (transport x))).u) :
    let f := fun x => paid n b.row.stage (b.atPoint (pointOfCoordinate (transport x)))
    Integrable f ν ∧ (whole:ℝ≥0∞)*(∫⁻ x, ENNReal.ofReal (f x) ∂ν) ≤ (checkedCell b:ℝ≥0∞) := by
  intro f
  have hunit := normalized_unit_of_map_le law hmap hν
  have hfm : AEStronglyMeasurable f ν := ((b.measurable_paid_at n).comp_aemeasurable hmap).aestronglyMeasurable
  have hf₀ : 0 ≤ᵐ[ν] f := Eventually.of_forall (fun x => paid_nonneg n b.row.stage (b.atPoint (pointOfCoordinate (transport x))))
  refine g.checkedCell_of_dominates hb hδ hcheck hc law hcenter hfactor hmap hν hfm hf₀ ?_ ?_
  · intro he
    filter_upwards [hunit,hlo] with x hx hu
    exact g.paid_eq_zero hn hb hx hu hcut he
  · intro hR
    filter_upwards [hunit,hlo] with x hx hu
    rw [mul_comm]
    exact g.paid_le hn hb hx hu hcut hR

end
end Tri.Price

end PartPricePaidCell

section PartPricePhysicalCell

namespace Tri.Price

open Set Filter MeasureTheory Tri.LayerBox
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 1000000 in
theorem cell_stage_le {n : ℕ} (hn : 2 ≤ n) (b : Box) (hr : b.row ∈ uRows)
    (hu : uRowBounds b.row) (hv : Valid b) (hk : b.k₀ < b.k₁) (hp : b.p₀ < b.p₁)
    (hkp : b.k₁+b.p₁ < budget) (hcheck : checkedCell b < whole) :
    (whole:ℝ≥0∞)*(∫⁻ x in priceCell b.k₀ b.k₁ b.p₀ b.p₁,
      ∫⁻ u in Icc (uRowLo b.row:ℝ) (uRowHi b.row:ℝ),
      ∫⁻ v in Icc b.lo.v b.hi.v, stageDensity n b.row.stage ⟨x.1,x.2,u,v⟩) ≤ (checkedCell b:ℝ≥0∞) := by
  let ν := b.physicalMeasure b.rowMeasure
  obtain ⟨L,hMass,hMean,hVar⟩ := uAxisLaw_of_bounds b.row hu
  have hRow := uRows_checks hr
  have hδ : 0 < b.delta := Nat.sub_pos_of_lt (Nat.lt_sub_iff_add_lt'.mpr hkp)
  have hVarNat : b.variance ≤ 1000 := max_le hRow.ratio_le (by decide)
  have hfactor : (b.variance:ℝ)/1000 ≤ 1 :=
    (div_le_one (by norm_num)).mpr (Nat.cast_le.mpr hVarNat)
  let law := b.varianceLaw L hfactor (b.rowVariance L hVar)
  have hcenter : law.center = b.mean := b.rowVarianceLaw_center L hfactor hVar hMean
  have hν : Measure.map b.normalize ν ≤ ENNReal.ofReal b.paymentMass • law.law.measure :=
    b.map_rowPhysicalMeasure_le L hv.npos hk hp hkp hfactor hVar hMass
  have hnorm (x : EndpointCoordinate) : b.atPoint (pointOfCoordinate (b.normalize x)) = pointOfCoordinate x :=
    b.row_normalize_inv x hv.npos hk hp hu
  have hlo : ∀ᵐ x ∂ν, 1/14 ≤ (b.atPoint (pointOfCoordinate (b.normalize x))).u := by
    filter_upwards [b.physicalMeasure_u_in hv.npos hu] with x hx
    rw [hnorm]
    exact (uRows_ratio_bounds hr).1.trans hx.1
  obtain ⟨high,D,T,g⟩ := hv.geometric_windows
  have hbound := (g.checkedCell_paid hv hδ hcheck hRow.center_le law hcenter rfl hn hRow.stage2_cut
    b.normalize_measurable.aemeasurable hν hlo).2
  rw [b.stageDensity_integral_eq n hv.npos hu]
  change (whole:ℝ≥0∞)*(∫⁻ x, ENNReal.ofReal
    (paid n b.row.stage (b.atPoint (pointOfCoordinate (b.normalize x)))) ∂ν) ≤
      (checkedCell b:ℝ≥0∞) at hbound
  simpa only [hnorm] using hbound

end
end Tri.Price

end PartPricePhysicalCell
