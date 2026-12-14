import Mathlib
noncomputable section
namespace Lens
open MeasureTheory Metric Set
open scoped RealInnerProductSpace
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
variable {d : ℕ}

lemma eqn (v w : E d) (hw : ‖w‖ = 1) (t : ℝ) :
    ‖v+t • w‖^2 = ‖v‖^2+2*t*⟪v,w⟫+t^2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, hw,Real.norm_eq_abs,mul_one,sq_abs]
  ring
lemma edge {x y z : E d} {r : ℝ} (h : dist x y = 1)
    (hz : z ∈ closedBall x r \ closedBall y r) :
    ‖z-x‖^2 ≤ r^2 ∧ 2*⟪z-x,y-x⟫ < 1 ∧ r^2 < ‖z-x‖^2 - 2*⟪z-x,y-x⟫ + 1 := by
  have hx := mem_closedBall.mp hz.1
  have hy := lt_of_not_ge (mt mem_closedBall.mpr hz.2)
  rw [dist_eq_norm] at hx hy
  have hw : ‖y-x‖ = 1 := by rw [← dist_eq_norm,dist_comm,h]
  have hn := (norm_nonneg _).trans hx
  have h1 := pow_le_pow_left₀ (norm_nonneg _) hx 2
  have h2 := pow_lt_pow_left₀ hy hn (by decide : (2:ℕ)≠0)
  rw [show z-y=z-x-(y-x) by abel, norm_sub_sq_real, hw] at h2
  exact ⟨h1,by linarith,by linarith⟩
def piece (x y : E d) (r : ℝ) (i : ℕ) : Set (E d) :=
  (fun z => z + (-((i:ℝ) • (y-x)))) ⁻¹' (closedBall x r \ closedBall y r)
lemma apart {x y : E d} (h : dist x y = 1) (r : ℝ) {i j : ℕ} (hij : i < j) :
    Disjoint (piece x y r i) (piece x y r j) := by
  apply Set.disjoint_left.mpr
  intro z h1 h2
  let u := z + (-((i:ℝ) • (y-x)))
  let v := z + (-((j:ℝ) • (y-x)))
  obtain ⟨_,hi,hu⟩ := edge (z:=u) h h1
  have hv := (edge (z:=v) h h2).1
  let t : ℝ := (j:ℝ)-i
  have ht : 1 ≤ t := by unfold t;rw [le_sub_iff_add_le,add_comm];exact_mod_cast (show i+1 ≤ j by omega)
  have hw : ‖y-x‖ = 1 := by rw [← dist_eq_norm,dist_comm,h]
  rw [show v-x = (u-x) + (-t) • (y-x) by unfold u v t;rw [neg_sub,sub_smul];abel,
    eqn _ _ hw] at hv
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hi.le)]
lemma bound {x y : E d} (h : dist x y = 1) (r : ℝ) (k i : ℕ) (hi : i < k) :
    piece x y r i ⊆ closedBall x (Real.sqrt (r^2+k*((k:ℝ)-1))) := by
  intro z hz
  let u := z + (-((i:ℝ) • (y-x)))
  obtain ⟨ha,hb,_⟩ := edge (z:=u) h hz
  have hw : ‖y-x‖ = 1 := by rw [← dist_eq_norm,dist_comm,h]
  have hi' : (i:ℝ)+1 ≤ k := by exact_mod_cast hi
  apply mem_closedBall.mpr
  apply Real.le_sqrt_of_sq_le
  rw [dist_eq_norm,show z-x = (u-x) + (i:ℝ) • (y-x) by unfold u; abel,eqn _ _ hw]
  nlinarith [mul_le_mul_of_nonneg_left hb.le (Nat.cast_nonneg (α := ℝ) i),
    Nat.cast_nonneg (α := ℝ) i]


lemma packing {x y : E d} (h : dist x y = 1) (r : ℝ) (k : ℕ) :
    (k : ℝ) * volume.real (closedBall x r \ closedBall y r) ≤
      volume.real (closedBall x (Real.sqrt (r^2+k*((k:ℝ)-1)))) := by
  let D := closedBall x r \ closedBall y r
  let P := piece x y r
  have hp (i : ℕ) : volume (P i) = volume D :=
    measure_preimage_add_right volume _ _
  have hd : (↑(Finset.range k) : Set ℕ).PairwiseDisjoint P := by
    intro i _ j _ hne
    rcases lt_or_gt_of_ne hne with hij|hji
    · exact apart h _ hij
    · exact (apart h _ hji).symm
  have hm (i : ℕ) (_ : i ∈ Finset.range k) : MeasurableSet (P i) :=
    (MeasurableSet.diff measurableSet_closedBall measurableSet_closedBall).preimage (measurable_id.add_const _)
  have hf (i : ℕ) (_ : i ∈ Finset.range k) : volume (P i) ≠ ⊤ := by
    rw [hp]
    exact measure_ne_top_of_subset sdiff_subset (measure_closedBall_lt_top.ne)
  have hs : (⋃ i ∈ Finset.range k, P i) ⊆ closedBall x (Real.sqrt (r^2+k*((k:ℝ)-1))) :=
    iUnion₂_subset fun i hi => bound h r k i (Finset.mem_range.mp hi)
  have hu := measureReal_mono (μ:=volume) hs measure_closedBall_lt_top.ne
  rw [measureReal_biUnion_finset hd hm hf] at hu
  simpa [measureReal_def,hp,D] using hu

lemma exp_aux (x : ℝ) (hx : 2/3 ≤ x) (hx' : x ≤ 1) :
    Real.exp (x^2/2) ≤ 2*x := by
  have h : 1 ≤ 2*x*(1-x^2/2) := by
    have ht : 0 ≤ (1-x)*(x^2+x-1) := mul_nonneg (by linarith) (by nlinarith)
    linarith
  have he := Real.add_one_le_exp (-(x^2/2))
  rw [Real.exp_neg] at he
  rw [← one_mul (Real.exp _), ← le_div_iff₀ (Real.exp_pos _), div_eq_mul_inv]
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))

lemma radius (d : ℕ) (s u k : ℝ) (hs : 1 ≤ s) (hsd : s^2 = d)
    (hu : 2 ≤ u) (hk : 2 ≤ k) (hi : k ≤ u) (hf : u ≤ k+1) :
    let r := s*u - 1/2
    (Real.sqrt (r^2+k*(k-1)))^d ≤ (2*k/u)*r^d := by
  intro r
  have hr : 0 < r := by unfold r;nlinarith
  have hu0 : 0 < u := by linarith
  let x := k/u
  have hx : 2/3 ≤ x := (le_div_iff₀ hu0).mpr (by linarith)
  have hx' : x ≤ 1 := (div_le_iff₀ hu0).mpr (by linarith)
  have hxr : s * (k-1/2) ≤ x*r := by
    have h : x*u = k := div_mul_cancel₀ k hu0.ne'
    unfold r
    nlinarith [congrArg (s*·) h]
  have hb : (d:ℝ)*(k*(k-1)) ≤ x^2*r^2 := by
    have ha := pow_le_pow_left₀ (show 0 ≤ s*(k-1/2) by nlinarith) hxr 2
    rw [mul_pow,hsd,mul_pow] at ha
    exact (mul_le_mul_of_nonneg_left (show k*(k-1) ≤ (k-1/2)^2 by nlinarith)
      (Nat.cast_nonneg (α := ℝ) d)).trans ha
  let v := k*(k-1)/r^2
  have hvx : (d:ℝ)*v ≤ x^2 := by
    unfold v
    rwa [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < r^2)]
  have ha : Real.sqrt (r^2+k*(k-1)) ≤ Real.exp (v/2)*r := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow, sq (Real.exp _),← Real.exp_add,add_halves]
    have ht := mul_le_mul_of_nonneg_right (Real.add_one_le_exp v) (sq_nonneg r)
    rw [add_mul,one_mul,show v*r^2 = k*(k-1) from div_mul_cancel₀ _ (by positivity)] at ht
    linarith
  refine (pow_le_pow_left₀ (Real.sqrt_nonneg _) ha d).trans ?_
  rw [mul_pow,← Real.exp_nat_mul,show 2*k/u = 2*x by unfold x;ring]
  exact mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr (by linarith : (d:ℝ)*(v/2) ≤ x^2/2)).trans
    (exp_aux x hx hx')) (by positivity)

lemma lens {x y : E d} (h : dist x y = 1) (hd : 2 ≤ d) (T : ℝ) (hT : 0 < T) :
    (1 - 4*Real.sqrt d / T) * volume.real (closedBall x ((T-1)/2)) ≤
      volume.real (closedBall x ((T-1)/2) ∩ closedBall y ((T-1)/2)) := by
  let s := Real.sqrt d
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hs : 1 ≤ s := Real.one_le_sqrt.mpr hd'
  have hsp : 0 < s := by linarith
  by_cases ht : T ≤ 4*s
  · exact (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr ((le_div_iff₀ hT).mpr (by change 1*T ≤ 4*s;linarith)))
      measureReal_nonneg).trans measureReal_nonneg
  let u := T/(2*s)
  have hu : 2 ≤ u := (le_div_iff₀ (by positivity : 0 < 2*s)).mpr (by linarith)
  let k := ⌊u⌋₊
  have hk : 2 ≤ k := Nat.le_floor hu
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  let r := (T-1)/2
  have hr : 0 < r := by unfold r;linarith
  have hsu : s*u-1/2=r := by unfold r u;field_simp
  have hb := radius d s u k hs (Real.sq_sqrt (Nat.cast_nonneg d)) hu hk'
    (Nat.floor_le (by linarith)) (Nat.lt_floor_add_one u).le
  dsimp only at hb
  rw [hsu] at hb
  have hpack := packing h r k
  have hv (t : ℝ) (ht' : 0 ≤ t) :
      volume.real (closedBall x t) = t^d * volume.real (closedBall (0:E d) 1) := by
    rw [Measure.addHaar_real_closedBall' volume x ht',finrank_euclideanSpace_fin]
  rw [hv _ (Real.sqrt_nonneg _)] at hpack
  have h1 := hpack.trans (mul_le_mul_of_nonneg_right hb measureReal_nonneg)
  rw [mul_assoc,← hv r hr.le,show 2*(k:ℝ)/u = (k:ℝ)*(4*s/T) by unfold u;field_simp;ring,
    mul_assoc] at h1
  have h2 := le_of_mul_le_mul_left h1 (show 0 < (k:ℝ) by linarith)
  have he := measureReal_sdiff_add_inter (μ:=volume) (s:=closedBall x r)
    (t:=closedBall y r) measurableSet_closedBall measure_closedBall_lt_top.ne
  change (1-4*s/T)*volume.real (closedBall x r) ≤ _
  rw [sub_mul,one_mul,sub_le_iff_le_add]
  exact he.ge.trans (by rw [add_comm];exact add_le_add le_rfl h2)


end Lens
end



theorem Conjectures.Erdos.Cn1084Lens : (by
  classical
  exact
    ∀ d : ℕ, 2 ≤ d →
    let E := EuclideanSpace ℝ (Fin d)
    let R := fun m : ℕ => ((m : ℝ)^(1/(d : ℝ)) - 1)/2
    let δ := fun m : ℕ => 4 * Real.sqrt d * (m : ℝ)^(-1/(d : ℝ))
    ∀ m : ℕ, 2 ≤ m → ∀ x y : E, dist x y = 1 →
      let B := fun z : E => Metric.closedBall z (R m)
      (1 - δ m) * MeasureTheory.volume.real (B x) ≤
        MeasureTheory.volume.real (B x ∩ B y)) := by
  classical
  intro d hd
  dsimp only
  intro m hm x y h
  have hm' : 0 < m := by omega
  rw [neg_div, Real.rpow_neg (by positivity), ← div_eq_mul_inv]
  exact Lens.lens h hd _ (by positivity)
