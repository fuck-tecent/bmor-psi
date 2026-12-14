import Conjectures.NoThreeInLine.Density1505AllLargeN.Mass
import Conjectures.NoThreeInLine.Density1505AllLargeN.Groups

/- Adapted and reorganized from cptdavijones, DensityGain, Apache 2.0,
Goldbach proofs revision 3f9c8ada1527e3ae6819831fde38412dd94bef5d.
Thomas Prellberg, arXiv 2612.12629v1. This variant uses a sharper angular
certificate, a different scale, adjusted point bounds and new extraction. -/

/- PencilLabels -/
namespace Radial1505
/-! Old witness labels on either orientation of a join give at most twice
their number of exceptional primitive directions. -/
namespace Wavefront.JointScan.Paper.Pencils

open Finset
open scoped Classical

def reverseDir (u : ℤ × ℤ) : ℤ × ℤ := (-u.1,-u.2)
def oldDirs (v : Point) (A : Finset Point) : Finset (ℤ × ℤ) :=
  A.image (prim v) ∪ A.image (fun a => reverseDir (prim v a))

theorem oldDirs_card (v : Point) (A : Finset Point) : (oldDirs v A).card ≤ 2*A.card := by
  have h := card_union_le (A.image (prim v)) (A.image (fun a => reverseDir (prim v a)))
  exact h.trans ((Nat.add_le_add card_image_le card_image_le).trans (by omega))

private theorem coprime_prim {v x : Point} (hn : v ≠ x) :
    Int.gcd (prim v x).1 (prim v x).2 = 1 :=
  Int.gcd_ediv_gcd_ediv_gcd (stretch_pos hn)

theorem prim_col_or_reverse {v a x : Point} (ha : v ≠ a) (hx : v ≠ x) (h : col v a x) :
    prim v x = prim v a ∨ prim v x = reverseDir (prim v a) := by
  let u := prim v a
  let w := prim v x
  have hh : (delta v a).1*(delta v x).2 = (delta v a).2*(delta v x).1 := by
    unfold col at h
    dsimp [delta]
    linear_combination h
  rw [←expand_x v a,←expand_y v a,←expand_x v x,←expand_y v x] at hh
  have ha' : (stretch v a : ℤ) ≠ 0 := by exact_mod_cast (stretch_pos ha).ne'
  have hx' : (stretch v x : ℤ) ≠ 0 := by exact_mod_cast (stretch_pos hx).ne'
  have det : u.1*w.2 = u.2*w.1 := by
    apply mul_right_cancel₀ (mul_ne_zero ha' hx')
    dsimp only [u,w]
    linear_combination hh
  obtain ⟨r,s,hrs⟩ := Int.isCoprime_iff_gcd_eq_one.mpr (coprime_prim ha)
  change r*u.1+s*u.2=1 at hrs
  let d := r*w.1+s*w.2
  have ex : d*u.1 = w.1 := by dsimp [d]; linear_combination w.1*hrs+s*det
  have ey : d*u.2 = w.2 := by dsimp [d]; linear_combination w.2*hrs-r*det
  have hw : Int.gcd w.1 w.2 = 1 := coprime_prim hx
  rw [←ex,←ey,Int.gcd_mul_left,show Int.gcd u.1 u.2 = 1 from coprime_prim ha,mul_one] at hw
  have hs : d = 1 ∨ d = -1 := by omega
  rcases hs with e|e
  · rw [e,one_mul] at ex ey
    exact Or.inl (Prod.ext ex.symm ey.symm)
  · rw [e,neg_one_mul] at ex ey
    exact Or.inr (Prod.ext ex.symm ey.symm)

theorem oldDirs_of_col {v a x : Point} {A : Finset Point} (hx : v ≠ x) (ha : v ≠ a)
    (haA : a ∈ A) (hc : col v x a) : prim v x ∈ oldDirs v A := by
  rcases prim_col_or_reverse ha hx (col_swap hc) with h|h
  · exact mem_union_left _ (h ▸ mem_image_of_mem (prim v) haA)
  · exact mem_union_right _ (h ▸ mem_image_of_mem (fun a => reverseDir (prim v a)) haA)

def oldJoin (v x : Point) (A : Finset Point) : Prop :=
  ∃ a ∈ A, v ≠ a ∧ col v x a

theorem hit_charge {v x : Point} {A : Finset Point} (hx : v ≠ x) (h : oldJoin v x A) :
    charge (oldDirs v A) v x = 1 := by
  obtain ⟨a,ha,hn,hc⟩ := h
  exact ite_eq_left (oldDirs_of_col hx hn ha hc)

theorem invHeight_le_charge (v x : Point) (V : Finset (ℤ × ℤ)) :
    invHeight v x ≤ charge V v x := by
  unfold charge
  split
  · simpa [charge] using (charge_bounds ∅ v x).2
  · rfl

theorem line_price (k : ℕ) (hk : 0 < k) (v x : Point) (hv : v ∈ board (6*k)) (hx : x ∈ board (6*k))
    (hn : v ≠ x) (A : Finset Point) :
    (if oldJoin v x A then (1:ℝ) else lineMass (6*k) (SweepApplication.weight k) v x)
      ≤ (311/50)*charge (oldDirs v A) v x := by
  by_cases ho : oldJoin v x A
  · rw [ite_eq_left ho,hit_charge hn ho]
    norm_num
  · rw [ite_eq_right ho]
    apply (SweepApplication.line_mass_height k hk v x hv hx hn).trans
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (invHeight_le_charge v x _) (by norm_num)

end Wavefront.JointScan.Paper.Pencils
end Radial1505

/- PencilPrices -/
namespace Radial1505
/-! Within one witness group the two optional marked sites differ from
the trial site and from each other. Each optional sum therefore has the
same set of previous labels throughout its expansion. -/
namespace Wavefront.JointScan.Mixed.Groups
open Finset
open Paper.Pencils
open scoped Classical

noncomputable def markPrice (m : Point → ℝ) (old : Finset Point) : Option Point → ℝ
  | none => 1
  | some j => if j ∈ old then 1 else m j

private theorem sites_of_some {n H : ℕ} {u w i j : Point} (h : some j ∈ choices n H u w i) :
    j ∈ witnessSites n u w i := by
  by_cases hh : Paper.lineHeight u i ≤ H
  · simp [choices,hh] at h
  · simpa [choices,hh] using h

theorem expand_extension {n H : ℕ} {u w : Point} (m : Point → ℝ) (β : ℝ)
    (old : Finset Point) :
    ∑ g ∈ atoms n H u w, extension (cap β) m old (labels g) =
      ∑ i ∈ Mixed.offLine n u w, (if i ∈ old then β else m i) *
        ((∑ j ∈ choices n H u w i, markPrice m old j) *
          (∑ j ∈ choices n H w u i, markPrice m old j)) := by
  classical
  rw [atoms,sum_sigma]
  apply sum_congr rfl
  intro i hi
  have hnc : ¬ Paper.col u w i := (mem_filter.mp hi).2
  rw [sum_product,sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro q hq
  cases j with
  | none =>
    cases q with
    | none => simp [labels,mark,extension,cap,markPrice]
    | some q =>
      have hqi := (mem_filter.mp (sites_of_some hq)).2.2.2.1
      simp [labels,mark,extension,cap,markPrice,hqi]
  | some j =>
    obtain ⟨_,_,_,hji,huj⟩ := mem_filter.mp (sites_of_some hj)
    cases q with
    | none => simp [labels,mark,extension,cap,markPrice,hji]
    | some q =>
      obtain ⟨_,_,_,hqi,hwq⟩ := mem_filter.mp (sites_of_some hq)
      have hqj : q ≠ j := by
        rintro rfl
        exact hnc (Paper.col_of_same hqi.symm (Paper.col_cycle huj) (Paper.col_cycle hwq)
          (by simp [Paper.col]))
      simp [labels,mark,extension,cap,markPrice,hji,hqi,hqj]

private theorem markPrice_nonneg (m : Point → ℝ) (hm : ∀ i, 0 ≤ m i) (old : Finset Point)
    (j : Option Point) : 0 ≤ markPrice m old j := by
  cases j <;> simp only [markPrice]
  · norm_num
  · split <;> first | exact zero_le_one | exact hm _

theorem choice_cost (k : ℕ) (hk : 0 < k) (u w i : Point) (hu : u ∈ board (6*k))
    (hi : i ∈ board (6*k)) (hui : u ≠ i) (old : Finset Point) :
    ∑ j ∈ choices (6*k) 3 u w i, markPrice (SweepApplication.weight k) old j ≤
      (old.card+7:ℝ) * charge (oldDirs u old) u i := by
  classical
  let m := SweepApplication.weight k
  let E := oldDirs u old
  let W := witnessSites (6*k) u w i
  have h₀ := (charge_bounds E u i).1
  have hmass := (SweepApplication.line_mass_height k hk u i hu hi hui)
  have markLine : (∑ j ∈ W, m j) ≤ Paper.lineMass (6*k) m u i := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro j hj
      obtain ⟨hb,_,_,_,hc⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨hb,hc⟩
    · exact fun j _ _ => SweepApplication.weight_nonneg k j
  have hline : (∑ j ∈ W, m j) ≤ (311/50)*charge E u i := by
    apply markLine.trans (hmass.trans _)
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (invHeight_le_charge _ _ _) (by norm_num)
  by_cases hh : Paper.lineHeight u i ≤ 3
  · simp only [choices,ite_eq_left hh,sum_singleton,markPrice]
    have hpos : (0:ℝ) < Paper.lineHeight u i := by exact_mod_cast Paper.height_positive hui
    have hhi : (Paper.lineHeight u i:ℝ) ≤ 3 := by exact_mod_cast hh
    have hsmall : 1 ≤ 3*invHeight u i := by
      rw [invHeight,←div_eq_mul_inv]
      exact (le_div_iff₀ hpos).2 (by linarith)
    exact hsmall.trans (mul_le_mul (by have := (Nat.cast_nonneg old.card : 0 ≤ (old.card:ℝ)); linarith : (3:ℝ) ≤ old.card+7)
      (invHeight_le_charge _ _ _) (by unfold invHeight; positivity) (by positivity))
  · simp only [choices,ite_eq_right hh]
    rw [sum_image (by intro a _ b _ he; exact Option.some.inj he)]
    change (∑ j ∈ W, if j ∈ old then (1:ℝ) else m j) ≤ _
    by_cases hold : oldJoin u i old
    · have hcharge : charge E u i = 1 := hit_charge hui hold
      rw [hcharge,mul_one] at hline ⊢
      have hpoint (j : Point) : (if j ∈ old then (1:ℝ) else m j) ≤ (if j ∈ old then 1 else 0)+m j := by
        split_ifs <;> linarith [SweepApplication.weight_nonneg k j]
      apply (sum_le_sum (fun j _ => hpoint j)).trans
      rw [sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
      have hc : (W.filter (· ∈ old)).card ≤ old.card :=
        card_le_card (fun j hj => (mem_filter.mp hj).2)
      have hc' : ((W.filter (· ∈ old)).card:ℝ) ≤ old.card := by exact_mod_cast hc
      linarith
    · have no (j : Point) (hj : j ∈ W) : j ∉ old := by
        obtain ⟨_,hju,_,_,hc⟩ := mem_filter.mp hj
        exact fun ho => hold ⟨j,ho,hju.symm,hc⟩
      have hplain : (∑ j ∈ W, if j ∈ old then (1:ℝ) else m j) = ∑ j ∈ W, m j :=
        sum_congr rfl (fun j hj => ite_eq_right (no j hj))
      rw [hplain]
      exact hline.trans (mul_le_mul_of_nonneg_right (by have := (Nat.cast_nonneg old.card : 0 ≤ (old.card:ℝ)); linarith) h₀)

theorem extension_cost {k : ℕ} (hk : 0 < k) (u w : Point) (hu : u ∈ board (6*k))
    (hw : w ∈ board (6*k)) (β : ℝ) (hβ : 0 ≤ β) (old : Finset Point) :
    ∑ g ∈ atoms (6*k) 3 u w, extension (cap β) (SweepApplication.weight k) old (labels g) ≤
      (old.card+7:ℝ)^2 * (β*old.card + ((311/100)/(6*(k:ℝ)))*
        ∑ i ∈ Paper.Pencils.offLine (6*k) u w,
          charge (oldDirs u old) u i * charge (oldDirs w old) w i) := by
  classical
  let M := SweepApplication.weight k
  let S := Mixed.offLine (6*k) u w
  let z (p i : Point) := charge (oldDirs p old) p i
  let c : ℝ := old.card+7
  let bound : ℝ := (311/100)/(6*(k:ℝ))
  have hm := SweepApplication.weight_nonneg k
  have gc : 0 ≤ c := by dsimp [c]; positivity
  have gb : 0 ≤ bound := by dsimp [bound]; positivity
  rw [expand_extension]
  have point (i : Point) (hi : i ∈ S) :
      (if i ∈ old then β else M i) *
        ((∑ j ∈ choices (6*k) 3 u w i, markPrice M old j) *
          (∑ j ∈ choices (6*k) 3 w u i, markPrice M old j)) ≤
      c^2*((if i ∈ old then β else 0) + bound*(z u i*z w i)) := by
    obtain ⟨hib,hc⟩ := mem_filter.mp hi
    have hui : u ≠ i := by rintro rfl; exact hc (by simp [Paper.col])
    have hwi : w ≠ i := by rintro rfl; exact hc (by simp [Paper.col,mul_comm])
    have h₁ := choice_cost k hk u w i hu hib hui old
    have h₂ := choice_cost k hk w u i hw hib hwi old
    have hpair := mul_le_mul h₁ h₂ (sum_nonneg (fun j _ => markPrice_nonneg M hm old j))
      (mul_nonneg gc (charge_bounds _ _ _).1)
    change _ ≤ (c*z u i)*(c*z w i) at hpair
    by_cases ho : i ∈ old
    · simp only [ite_eq_left ho]
      have zu := charge_bounds (oldDirs u old) u i
      have zw := charge_bounds (oldDirs w old) w i
      change 0 ≤ z u i ∧ z u i ≤ 1 at zu
      change 0 ≤ z w i ∧ z w i ≤ 1 at zw
      apply (mul_le_mul_of_nonneg_left hpair hβ).trans
      have prod := mul_le_mul zu.2 zw.2 zw.1 (zero_le_one' ℝ)
      have hcap : z u i*z w i ≤ 1 := by simpa using prod
      have hn := mul_nonneg gb (mul_nonneg zu.1 zw.1)
      nlinarith [mul_le_mul_of_nonneg_left hcap (mul_nonneg hβ (sq_nonneg c)),
        mul_nonneg (sq_nonneg c) hn]
    · simp only [ite_eq_right ho,zero_add]
      apply (mul_le_mul_of_nonneg_left hpair (hm i)).trans
      have hcap := SweepApplication.sharp_weight_cap k i
      change M i ≤ bound at hcap
      have hzu : 0 ≤ z u i := (charge_bounds (oldDirs u old) u i).1
      have hzw : 0 ≤ z w i := (charge_bounds (oldDirs w old) w i).1
      nlinarith [mul_le_mul_of_nonneg_right hcap (mul_nonneg (sq_nonneg c) (mul_nonneg hzu hzw))]
  apply (sum_le_sum point).trans
  rw [←mul_sum,sum_add_distrib,←mul_sum,←sum_filter,sum_const,nsmul_eq_mul]
  change c^2*(_+bound*_) ≤ c^2*(_+bound*_)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg c)
  have hS : S = Paper.Pencils.offLine (6*k) u w := by ext i; simp [S,Mixed.offLine,Paper.Pencils.offLine]
  rw [←hS]
  apply add_le_add _ (le_refl _)
  have hc : (S.filter (· ∈ old)).card ≤ old.card := card_le_card (fun i hi => (mem_filter.mp hi).2)
  simpa only [mul_comm β] using mul_le_mul_of_nonneg_right (by exact_mod_cast hc :
    ((S.filter (· ∈ old)).card:ℝ) ≤ old.card) hβ

end Wavefront.JointScan.Mixed.Groups
end Radial1505

/- PencilBudget -/
namespace Radial1505
namespace Wavefront.JointScan.Mixed.Groups
open Finset Paper.Pencils

noncomputable def extensionBudget (K : ℕ) (β : ℝ) (n : ℕ) : ℝ :=
  ((K:ℝ)+7)^2 * (β*K + (311/100)*overlapConstant (2*K)*(n:ℝ)^(-(1/10:ℝ)))

theorem extension_cost_power {k : ℕ} (hk : 0 < k) (u w : Point) (hu : u ∈ board (6*k))
    (hw : w ∈ board (6*k)) (β : ℝ) (hβ : 0 ≤ β) (K : ℕ) (old : Finset Point)
    (hK : old.card ≤ K) :
    ∑ g ∈ atoms (6*k) 3 u w, extension (cap β) (SweepApplication.weight k) old (labels g) ≤
      extensionBudget K β (6*k) := by
  have hr : (old.card:ℝ) ≤ K := by exact_mod_cast hK
  have hdirs (p : Point) : (oldDirs p old).card ≤ 2*K := (oldDirs_card p old).trans (by omega)
  have h := overlap_power (6*k) (2*K) (by omega) u w hu hw _ _ (hdirs u) (hdirs w)
  push_cast at h ⊢
  let Z := ∑ i ∈ Paper.Pencils.offLine (6*k) u w,
    charge (oldDirs u old) u i * charge (oldDirs w old) w i
  have hz : 0 ≤ Z := sum_nonneg (fun i _ =>
    mul_nonneg (charge_bounds (oldDirs u old) u i).1 (charge_bounds (oldDirs w old) w i).1)
  have hp : (311/100)/(6*(k:ℝ))*Z ≤ (311/100)*overlapConstant (2*K)*(6*(k:ℝ))^(-(1/10:ℝ)) := by
    change Z/(6*(k:ℝ)) ≤ _ at h
    calc
      _ = (311/100)*(Z/(6*(k:ℝ))) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤311/100)).trans_eq (by ring)
  apply (extension_cost hk u w hu hw β hβ old).trans
  change ((old.card:ℝ)+7)^2 * (β*old.card + (311/100)/(6*(k:ℝ))*Z) ≤ _
  unfold extensionBudget
  push_cast
  apply mul_le_mul
  · exact pow_le_pow_left₀ (by positivity) (by linarith) _
  · exact add_le_add (mul_le_mul_of_nonneg_left hr hβ) hp
  · positivity
  · positivity

end Wavefront.JointScan.Mixed.Groups
end Radial1505

/- JointScanPairTail -/
namespace Radial1505
namespace Wavefront.JointScan.Mixed.Groups

open Finset Filter Topology
open scoped Classical

noncomputable def paperBeta (ε : ℝ) (n : ℕ) : ℝ := (311/100)*(n:ℝ)^(-ε)

noncomputable def extensionConstant (K : ℕ) : ℝ :=
  ((K:ℝ)+7)^2*((311/100)*K+(311/100)*Paper.Pencils.overlapConstant (2*K))

theorem extensionConstant_nonneg (K : ℕ) : 0 ≤ extensionConstant K := by
  unfold extensionConstant Paper.Pencils.overlapConstant
  positivity

theorem extensionBudget_le {ε : ℝ} (he : ε ≤ 1/10) (K n : ℕ) (hn : 0 < n) :
    extensionBudget K (paperBeta ε n) n ≤ extensionConstant K * (n:ℝ)^(-ε) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h := Real.rpow_le_rpow_of_exponent_le hn' (show -(1/10:ℝ) ≤ -ε by linarith)
  have hc : 0 ≤ (311/100:ℝ)*Paper.Pencils.overlapConstant (2*K) := by
    unfold Paper.Pencils.overlapConstant; positivity
  unfold extensionBudget paperBeta extensionConstant
  calc
    _ ≤ ((K:ℝ)+7)^2 * ((311/100)*(n:ℝ)^(-ε)*K +
        (311/100)*Paper.Pencils.overlapConstant (2*K)*(n:ℝ)^(-ε)) :=
      mul_le_mul_of_nonneg_left (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left h hc)) (by positivity)
    _ = _ := by ring

/-- All deterministic capacity and probability hypotheses of the
mixed-moment estimate on the actual 6k board, for every sufficiently
large k. The limit controls normalized Bernoulli chances. -/
structure Parameters (ε : ℝ) (j : ℕ) : Prop where
  ten : 10 ≤ j
  small : Paper.Small (Paper.criterion (6*j) ε (SweepApplication.weight j)) (SweepApplication.weight j) (6*j)
  half : 0 ≤ paperBeta ε (6*j) ∧ paperBeta ε (6*j) ≤ 1/2
  cap : ∀ i ∈ board (6*j), SweepApplication.weight j i *
    (Paper.criterion (6*j) ε (SweepApplication.weight j)).limit ≤ paperBeta ε (6*j)
  tol : ((6*j:ℕ):ℝ)^(-ε/2) ≤ 1
  line0 : ∀ v w : Point, 0 ≤ Paper.lineMass (6*j) (SweepApplication.weight j) v w + 1/Real.log (6*j:ℕ)
  short : ∀ v w : Point, v ≠ w → Paper.lineHeight v w ≤ 3 →
    Paper.lineMass (6*j) (SweepApplication.weight j) v w + 1/Real.log (6*j:ℕ) ≤ 2-1/200
  long : ∀ v w : Point, v ≠ w → 3 < Paper.lineHeight v w →
    Paper.lineMass (6*j) (SweepApplication.weight j) v w + 1/Real.log (6*j:ℕ) ≤ 1-1/200

theorem big_parameters {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    ∀ᶠ j : ℕ in atTop, Parameters ε j := by
  have hn : Tendsto (fun j : ℕ => ((6*j:ℕ):ℝ)) atTop atTop := by
    simpa using (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num : (0:ℝ)<6)
  have hlim := (tendsto_rpow_neg_atTop he).comp hn
  have hlim' := (tendsto_rpow_atTop (show 0 < 1-ε by linarith)).comp hn
  have hb := (hlim.const_mul (311/100:ℝ)).eventually_lt_const (show (311/100:ℝ)*0 < 1/2 by norm_num)
  filter_upwards [eventually_ge_atTop (10:ℕ),hb,hlim'.eventually_gt_atTop 1,
    (Real.tendsto_log_atTop.comp hn).eventually_ge_atTop 200] with j hj hβ hK hlog
  let n := 6*j
  let m := SweepApplication.weight j
  let P := Paper.criterion n ε m
  have hj0 : 0 < j := by omega
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by dsimp [n]; omega)
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1≤n by dsimp [n]; omega)
  change 1 < (n:ℝ)^(1-ε) at hK
  change 200 ≤ Real.log (n:ℝ) at hlog
  change paperBeta ε n < 1/2 at hβ
  have pK : P.limit = (n:ℝ)^(1-ε) := rfl
  have scaled (x : Point) : m x * P.limit ≤ paperBeta ε n := by
    have hc : m x ≤ (311/100)/(n:ℝ) := by
      simpa [n,m] using SweepApplication.sharp_weight_cap j x
    apply (mul_le_mul_of_nonneg_right hc (by rw [pK]; positivity)).trans_eq
    have hc' : (n:ℝ)^(1-ε) = (n:ℝ)*(n:ℝ)^(-ε) := by
      rw [sub_eq_add_neg,Real.rpow_add hn0,Real.rpow_one]
    rw [pK,hc',paperBeta]
    field_simp
  have hln : 0 ≤ 1/Real.log (n:ℝ) ∧ 1/Real.log (n:ℝ) ≤ 1/200 := by
    have := div_le_div_of_nonneg_left (show 0 ≤ (1:ℝ) by norm_num) (by norm_num : (0:ℝ)<200) hlog
    exact ⟨div_nonneg zero_le_one (by linarith),this⟩
  refine ⟨hj,⟨hK,fun x _ => ⟨SweepApplication.weight_nonneg j x,(scaled x).trans_lt (by linarith)⟩⟩,
    ⟨by unfold paperBeta; positivity,hβ.le⟩,fun i _ => scaled i,?_,?_,?_,?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
  · intro v w
    exact add_nonneg (sum_nonneg fun i _ => SweepApplication.weight_nonneg j i) hln.1
  · intro v w h _
    have hmass := SweepApplication.all_line_mass j hj0 v w h
    change Paper.lineMass (6*j) _ v w + 1/Real.log (n:ℝ) ≤ _
    linarith [hln.2]
  · intro v w h hl
    have hmass := SweepApplication.long_line_mass j hj v w h hl
    change Paper.lineMass (6*j) _ v w + 1/Real.log (n:ℝ) ≤ _
    linarith [hln.2]

noncomputable def pairTailConstant (r : ℕ) : ℝ :=
  Real.exp (4*((3*r).choose 2:ℝ)*(2+6/(1/200))) * (extensionConstant (3*r))^r

/-- Cancellation-test bound at any fixed moment order, uniform in the
two roots and in the sweep order, on the concrete density-gain profile. -/
theorem concrete_pair_tail {ε : ℝ} (he : ε ≤ 1/10) (j : ℕ) (h : Parameters ε j)
    (u w : Point) (hu : u ∈ board (6*j)) (hw : w ∈ board (6*j))
    (order : List Point) (hb : ∀ x ∈ order, x ∈ board (6*j)) (r : ℕ) :
    let n := 6*j
    let m := SweepApplication.weight j
    let P := Paper.criterion n ε m
    (scan (Paper.paperRule P m) order (initial n)).expect
      (fun o => if (n:ℝ)^(-ε/2) < Paper.pairTrace P u w o.history then (1:ℝ) else 0) ≤
      pairTailConstant r * (n:ℝ)^(-ε*r/2) := by
  classical
  let n := 6*j
  let m := SweepApplication.weight j
  let P := Paper.criterion n ε m
  let β := paperBeta ε n
  let T := scan (Paper.paperRule P m) order (initial n)
  let d := (n:ℝ)^(-ε/2)
  have hn : 0 < n := by have := h.ten; dsimp [n]; omega
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hd : 0 < d := Real.rpow_pos_of_pos hn' _
  have g : 0 ≤ extensionConstant (3*r)*(n:ℝ)^(-ε) := mul_nonneg (extensionConstant_nonneg _) (by positivity)
  have high := pair_moment ε m h.small (SweepApplication.weight_nonneg j) order hb β (1/200) h.half
    (by norm_num) h.cap h.tol (fun v _ w _ _ => h.line0 v w) (fun v _ w _ => h.short v w)
    (fun v _ w _ => h.long v w) u w r g (fun old _ hcard =>
      (extension_cost_power (by have := h.ten; omega) u w hu hw β h.half.1 (3*r) old hcard).trans
        (extensionBudget_le he (3*r) n hn))
  have prob := probability_le T (fun o => d < Paper.pairTrace P u w o.history)
    (fun o => (Paper.pairTrace P u w o.history)^r) (pow_pos hd r)
    (fun o ho => pow_nonneg (trace_nonneg P u w o.history (Paper.path_half h.small.1
      (fun x hx => ⟨SweepApplication.weight_nonneg j x,(h.cap x hx).trans h.half.2⟩)
      (path_of_support (Paper.paperRule P m) order (initial n) o ho) hb (by simp [initial,Paper.Half]))) _)
    (fun _ _ hh => pow_le_pow_left₀ hd.le hh.le _) high
  refine prob.trans_eq ?_
  unfold pairTailConstant
  dsimp only [d]
  rw [mul_pow,←Real.rpow_natCast ((n:ℝ)^(-ε)),←Real.rpow_natCast ((n:ℝ)^(-ε/2)),
    ←Real.rpow_mul hn'.le,←Real.rpow_mul hn'.le]
  have hdiv : (n:ℝ)^(-ε*(r:ℝ))/(n:ℝ)^(-ε/2*(r:ℝ)) = (n:ℝ)^(-ε*(r:ℝ)/2) := by
    rw [←Real.rpow_sub hn']; congr 1; ring
  change _ = _ * (n:ℝ)^(-ε*(r:ℝ)/2)
  rw [←hdiv]
  ring



/-- Uniform superpolynomial failure probability for the off-line
pair test of the actual wavefront process. -/
theorem pair_failure_superpoly {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/10) (A : ℝ) :
    ∀ᶠ j : ℕ in atTop, ∀ u ∈ board (6*j), ∀ w ∈ board (6*j),
      ∀ order : List Point, (∀ x ∈ order, x ∈ board (6*j)) →
      let n := 6*j
      let m := SweepApplication.weight j
      let P := Paper.criterion n ε m
      (scan (Paper.paperRule P m) order (initial n)).expect
        (fun o => if (n:ℝ)^(-ε/2) < Paper.pairTrace P u w o.history then (1:ℝ) else 0) ≤
          (n:ℝ)^(-A) := by
  obtain ⟨r,hr⟩ := exists_nat_ge ((2*(A+1))/ε)
  have heA : 1 + (-ε*r/2) ≤ -A := by
    have := (div_le_iff₀ he).mp hr
    linarith
  have hn : Tendsto (fun j : ℕ => ((6*j:ℕ):ℝ)) atTop atTop := by
    simpa using (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num : (0:ℝ)<6)
  filter_upwards [big_parameters he (by linarith),hn.eventually_ge_atTop (pairTailConstant r)] with j h hC
  intro u hu w hw order hb
  let n := 6*j
  have hn1 : 1 ≤ (n:ℝ) := by have := h.ten; exact_mod_cast (show 1≤n by dsimp [n]; omega)
  apply (concrete_pair_tail he' j h u w hu hw order hb r).trans
  calc
    _ ≤ (n:ℝ)*(n:ℝ)^(-ε*r/2) := mul_le_mul_of_nonneg_right hC (by positivity)
    _ = (n:ℝ)^(1+(-ε*r/2)) := by rw [Real.rpow_add (by linarith : 0 < (n:ℝ)),Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 heA

end Wavefront.JointScan.Mixed.Groups
end Radial1505

/- JointScanCancellation -/
namespace Radial1505
namespace Wavefront.JointScan.Mixed.Groups

open Finset Filter Topology
open scoped Classical

private theorem quiet_afterwards {n : ℕ} (ε : ℝ) (m : Point → ℝ)
    (x : Point) (h : List Visit) :
    Paper.breaches n ε m (Paper.criterion n ε m) (⟨x,0,.skipped⟩::h) ↔
      Paper.breaches n ε m (Paper.criterion n ε m) h := by
  classical
  simp [Paper.breaches,Paper.lineTrace,Paper.pairTrace,Paper.pairIncrement]

theorem terminal_breach {n : ℕ} (ε : ℝ) (m : Point → ℝ) (order : List Point) (o : State n)
    (path : Path (Paper.paperRule (Paper.criterion n ε m) m) order (initial n) o)
    (hc : Paper.occurred (Paper.criterion n ε m) o.history) :
    Paper.breaches n ε m (Paper.criterion n ε m) o.history := by
  let P := Paper.criterion n ε m
  let I := fun s : State n => Paper.occurred P s.history → Paper.breaches n ε m P s.history
  have init : I (initial n) := by simp [I,initial,Paper.occurred]
  apply path.invariant init ?_ hc
  intro x s s' he hs
  by_cases earlier : Paper.occurred P s.history
  · have stop := Paper.every_later_trial_skipped P m s earlier x
    cases he with
    | skip => exact fun _ => (quiet_afterwards ε m x _).mpr (hs earlier)
    | failure p hp | success p hp _ =>
      change Paper.paperRule P m s x = some p at hp
      rw [stop] at hp
      contradiction
  · have child (e : Visit) (hit : Paper.occurred P (e::s.history)) :
        Paper.breaches n ε m P (e::s.history) := by
      exact (Paper.criterion_test n ε m e s.history earlier).mp (hit.resolve_right earlier)
    cases he <;> exact child _

/-- Union bound on the actual stopping event, allowing the witnessing
ordered pair or line to depend on the terminal history. -/
theorem cancel_union {n : ℕ} [DecidableEq (State n)] (ε : ℝ) (m : Point → ℝ)
    (order : List Point) (B : ℝ) (hB : 0 ≤ B)
    (line : ∀ a ∈ board n, ∀ b ∈ board n, a ≠ b →
      (scan (Paper.paperRule (Paper.criterion n ε m) m) order (initial n)).expect
        (fun o => if Paper.lineMass n m a b+1/Real.log n <
          (Paper.lineTrace (Paper.criterion n ε m).H a b o.history).S then (1:ℝ) else 0) ≤ B)
    (pair : ∀ a ∈ board n, ∀ b ∈ board n, a ≠ b →
      (scan (Paper.paperRule (Paper.criterion n ε m) m) order (initial n)).expect
        (fun o => if (n:ℝ)^(-ε/2) < Paper.pairTrace (Paper.criterion n ε m) a b o.history then (1:ℝ) else 0) ≤ B) :
    (scan (Paper.paperRule (Paper.criterion n ε m) m) order (initial n)).expect
      (fun o => Paper.cancelIndicator (Paper.criterion n ε m) o.history) ≤ 2*(n:ℝ)^4*B := by
  classical
  let P := Paper.criterion n ε m
  let T := scan (Paper.paperRule P m) order (initial n)
  let D := ((board n) ×ˢ (board n)).filter (fun z => z.1 ≠ z.2)
  let f := fun (o : State n) (p : Point × Point) => if Paper.lineMass n m p.1 p.2+1/Real.log n <
      (Paper.lineTrace P.H p.1 p.2 o.history).S then (1:ℝ) else 0
  let g := fun (o : State n) (p : Point × Point) => if (n:ℝ)^(-ε/2) <
      Paper.pairTrace P p.1 p.2 o.history then (1:ℝ) else 0
  have nonneg (o : State n) (p : Point × Point) : 0 ≤ f o p+g o p := by
    dsimp [f,g]; split_ifs <;> norm_num
  have hpoint (o : State n) (ho : o ∈ T.support id) :
      Paper.cancelIndicator P o.history ≤ ∑ p ∈ D, (f o p + g o p) := by
    by_cases hc : Paper.occurred P o.history
    · obtain ⟨a,ha,b,hb,hne,hit⟩ := terminal_breach ε m order o (path_of_support _ _ _ _ ho) hc
      have hp : (a,b) ∈ D := mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,hne⟩
      apply le_trans _ (single_le_sum (s:=D) (fun i _ => nonneg o i) hp)
      rw [Paper.cancelIndicator,ite_eq_left hc]
      rcases hit with h|h
      · simp only [f,g,P,ite_eq_left h]; split <;> norm_num
      · simp only [f,g,P,ite_eq_left h]; split <;> norm_num
    · simp [Paper.cancelIndicator,hc,sum_nonneg fun p _ => nonneg o p]
  calc
    _ ≤ T.expect (fun o => ∑ p ∈ D, (f o p+g o p)) := expect_mono_support T hpoint
    _ = ∑ p ∈ D, (T.expect (fun o => f o p) + T.expect (fun o => g o p)) := by
      rw [Tree.expect_sum]; apply sum_congr rfl; intro p _; exact T.expect_add _ _
    _ ≤ ∑ _p ∈ D, (B+B) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨h1,h2⟩ := mem_filter.mp hp
      have hx := mem_product.mp h1
      exact add_le_add (line _ hx.1 _ hx.2 h2) (pair _ hx.1 _ hx.2 h2)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have hcard : D.card ≤ n^4 := by
        apply (card_le_card (filter_subset _ _)).trans
        simp [board,pow_succ,mul_assoc]
      have hh := mul_le_mul_of_nonneg_right (show (D.card:ℝ) ≤ (n:ℝ)^4 by exact_mod_cast hcard)
        (add_nonneg hB hB)
      linarith



/-- Prellberg's Lemma 4 for the concrete profile. For every requested
power, the actual probability of global cancellation is eventually
at most that inverse power of the side, uniformly in the sweep order. -/
theorem cancellation_superpoly {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/10) (A : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ j : ℕ in atTop, ∀ order : List Point, (∀ x ∈ order, x ∈ board (6*j)) →
      let n := 6*j
      let m := SweepApplication.weight j
      let P := Paper.criterion n ε m
      (scan (Paper.paperRule P m) order (initial n)).expect
        (fun o => Paper.cancelIndicator P o.history) ≤ (n:ℝ)^(-A) := by
  classical
  have hn : Tendsto (fun j : ℕ => 6*j) atTop atTop := by
    refine tendsto_atTop.2 (fun b => ?_)
    filter_upwards [eventually_ge_atTop b] with j hj
    omega
  have L := hn.eventually (line_failure_superpoly ε (311/100) (A+5) he (by norm_num) (by linarith))
  filter_upwards [L,pair_failure_superpoly he he' (A+5),big_parameters he (by linarith)]
    with j hL hQ hp
  intro order hb
  let n := 6*j
  let m := SweepApplication.weight j
  let β := paperBeta ε n
  let B := (n:ℝ)^(-(A+5))
  have hn' : 2 ≤ (n:ℝ) := by have := hp.ten; exact_mod_cast (show 2≤n by dsimp [n]; omega)
  have hn0 : 0 < (n:ℝ) := by linarith
  have hB : 0 ≤ B := Real.rpow_nonneg hn0.le _
  have bound := cancel_union ε m order B hB (fun a _ b _ hab =>
    hL m hp.small (SweepApplication.weight_nonneg j) a b hab
      (by have := SweepApplication.all_line_mass j (by have := hp.ten; omega) a b hab; linarith)
      order hb β hp.half.1 hp.half.2 le_rfl hp.cap) (fun u hu w hw _ => hQ u hu w hw order hb)
  refine bound.trans ?_
  have hscale : 2*(n:ℝ)^4 ≤ (n:ℝ)^5 := by
    calc
      _ ≤ (n:ℝ)*(n:ℝ)^4 := mul_le_mul_of_nonneg_right hn' (by positivity)
      _ = _ := by ring
  apply (mul_le_mul_of_nonneg_right hscale hB).trans_eq
  dsimp only [B]
  rw [←Real.rpow_natCast (n:ℝ) 5,←Real.rpow_add hn0]
  congr 1
  push_cast
  ring

end Wavefront.JointScan.Mixed.Groups
end Radial1505

/- JointScanCancellationLimit -/
namespace Radial1505
namespace Wavefront.SweepApplication

open JointScan JointScan.Paper JointScan.Mixed.Groups Finset Filter
open scoped Topology

/-- The probability of actual cancellation, even after multiplication
by the maximum pre-retirement scale, vanishes on the 6k sequence. -/
theorem cancelled_times_limit :
    Tendsto (fun k : ℕ => cancelled k*(policy k).limit) atTop (𝓝 0) := by
  classical
  have ht := cancellation_superpoly (ε := margin) (by norm_num [margin]) (by norm_num [margin]) 2 (by norm_num)
  have hn : Tendsto (fun k : ℕ => 6*(k:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ)<6)
  have high := (tendsto_rpow_neg_atTop (by norm_num [margin] : 0 < 1+margin)).comp hn
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds high
  · filter_upwards with k
    apply mul_nonneg
    · exact (tree k).expect_nonneg (fun o => by unfold cancelIndicator; split <;> norm_num)
    · rw [limit_value]; positivity
  · filter_upwards [ht,eventually_gt_atTop 0] with k hk hk0
    have hc := hk (radialOrder (6*k)) (fun x hx => by simpa [board] using (mem_radialOrder _ _).mp hx)
    have hside : 0 < 6*(k:ℝ) := by positivity
    change cancelled k ≤ ((6*k:ℕ):ℝ)^(-(2:ℝ)) at hc
    push_cast at hc
    rw [limit_value]
    apply (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hside.le _)).trans_eq
    change (6*(k:ℝ))^(-(2:ℝ))*(6*(k:ℝ))^(1-margin)=(6*(k:ℝ))^(-(1+margin))
    rw [←Real.rpow_add hside]; congr 1; ring

end Wavefront.SweepApplication
end Radial1505
