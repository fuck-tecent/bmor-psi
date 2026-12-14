import Conjectures.TwinPrimes.RefinedChenCount1715218.CostPack050

namespace Chen1715.Cost

open Finset Set Real Filter ChenCore BuchstabSwitching
open scoped Classical Topology

noncomputable section

def cellKernel (i : Fin 48) (e : ℝ) : ℝ :=
  let l := edge i
  let r := edge (i.val+1)
  let a := logCap i + e
  let H := capSlack r
  let m := markFloor r
  r*(H/r)^3/(6*m)*(stripeBound l+3*e) +
      2*e*(H^2/(2*m)+H*a)*a/l^2 +
      oddTail a*((H/r)^2/(2*Base.z)+e*H/l^2)

theorem envelope_eq (i : Fin 48) (e : ℝ) :
    envelope i e = ((edge (i.val+1)-edge i)/edge i+e)*cellKernel i e := rfl

def HasStripeMass (X : ℕ) (i : Fin 48) (e : ℝ) (far : Bool) : Prop :=
  ∀ T : Finset ℕ, LargeOdd T →
    (∀ y ∈ T, Base.size X y ∈ Icc (edge i) (stripeUpper far (edge i))) →
    (∑ y ∈ T, chenG y / Base.size X y) ≤ 1/(edge i)-1/stripeUpper far (edge i)+e

theorem eventually_stripeMass (e : ℝ) (he : 0 < e) :
    ∀ᶠ X : ℕ in atTop, ∀ i : Fin 48, HasStripeMass X i e false ∧ HasStripeMass X i e true := by
  have hf : ∀ i ∈ (Finset.univ : Finset (Fin 48)), ∀ᶠ X : ℕ in atTop,
      HasStripeMass X i e false ∧ HasStripeMass X i e true := by
    intro i _
    have h1 : edge i ≤ stripeUpper false (edge i) := by
      unfold stripeUpper
      exact edge_le_top i i.isLt.le
    have h2 : edge i ≤ stripeUpper true (edge i) := le_max_left _ _
    exact (eventually_weighted_cheng (edge_pos i) h1 he).and (eventually_weighted_cheng (edge_pos i) h2 he)
  filter_upwards [(eventually_all_finset _).mpr hf] with X hx i
  exact hx i (Finset.mem_univ i)

private theorem slack_ratio_mono {w r : ℝ} (hw : 0 < w) (h : w ≤ r) :
    capSlack w / w ≤ capSlack r / r := by
  have hr := hw.trans_le h
  have hE := eps_pos
  have hR := one_div_le_one_div_of_le hw h
  have he := mul_le_mul_of_nonneg_left hR hE.le
  have hEq (x : ℝ) (hx : x ≠ 0) :
      capSlack x / x = (1-Base.epsCost*(1/x))/3 := by
    unfold capSlack
    field_simp [hx]
  rw [hEq _ hw.ne',hEq _ hr.ne']
  linarith only [he]

set_option maxHeartbeats 4000000 in
theorem modelTerm_le {X p : ℕ} {u e : ℝ} {i : Fin 48} (hX : 1 < (X:ℝ))
    (hp : p ∈ livePrimes X u) (hw : Base.size X p ∈ Icc (edge i) (edge (i.val+1)))
    (hI : PrimeIntervals X Base.epsCost e) (he : 0 ≤ e) (he' : e ≤ 1/2)
    (hW : HasStripeMass X i e false ∧ HasStripeMass X i e true) :
    modelTerm X u p ≤ cellKernel i e := by
  let l := edge i
  let r := edge (i.val+1)
  let a := logCap i + e
  let w := Base.size X p
  let H := capSlack w
  let Hr := capSlack r
  let m := markFloor r
  have hl : 0 < l := edge_pos _
  have hlz : l ≤ Base.z := edge_le_top i i.isLt.le
  have hr : 0 < r := edge_pos _
  have hE : Base.epsCost ≤ l := edge_zero ▸ edge_mono (Nat.zero_le (i:ℕ))
  have hwe : Base.epsCost ≤ w := (mem_filter.mp hp).2
  have hQp : p ∈ Base.large X u := (mem_filter.mp hp).1
  have hw' : 0 < w := eps_pos.trans_le hwe
  have hwz : w ≤ Base.z := (large_size_lt hX hQp).le
  have hz := eps_pos.trans eps_lt_z
  have hm : 0 < m := hz.trans_le (le_max_left _ _)
  have hH : 0 ≤ H := div_nonneg (sub_nonneg.mpr hwe) (by norm_num)
  have hH' : H ≤ Hr := div_le_div_of_nonneg_right (sub_le_sub_right hw.2 _) (by norm_num)
  have hHr : 0 ≤ Hr := hH.trans hH'
  have ha : 0 ≤ a := add_nonneg (logCap_bounds i).1 he
  have ha' : a ≤ 2 := by dsimp [a]; linarith only [(logCap_bounds i).2,he']
  have hMass : (∑ q ∈ above (Base.large X u) p, chenG q) ≤ a := by
    have hwq := hI _ w Base.z above_odd hwe hwz (fun _ hq => above_coord hX hQp hq)
    have hratio : Base.z/w ≤ Base.z/l := div_le_div_of_nonneg_left hz.le hl hw.1
    have hlog := log_le_log (div_pos hz hw') hratio
    exact hwq.trans (by dsimp [a]; linarith only [hlog,logCap_spec i])
  have hS₁ := stripeWeight_le hX hQp hI he hE hw.1 hw.2 hMass hW.1
  have hS₂ := stripeWeight_le hX hQp hI he hE hw.1 hw.2 hMass hW.2
  change stripeWeight X p (above (Base.large X u) p) false ≤
    stripeWidth false * H^3/(6*m) * (1/l-1/stripeUpper false l+e) +
      e*(H^2/(2*m)+H*a)*a at hS₁
  change stripeWeight X p (above (Base.large X u) p) true ≤
    stripeWidth true * H^3/(6*m) * (1/l-1/stripeUpper true l+e) +
      e*(H^2/(2*m)+H*a)*a at hS₂
  have hPair := (pairWeight_le_stripes (p := p) hX above_odd).trans (add_le_add hS₁ hS₂)
  have hPair' : pairWeight X p (above (Base.large X u) p) ≤
      H^3/(6*m)*(stripeBound l+3*e)+2*e*(H^2/(2*m)+H*a)*a := by
    refine hPair.trans_eq ?_
    rw [stripeBound_eq hl hlz]
    simp only [stripeWidth,stripeUpper, Bool.false_eq_true, ite_false, ite_true]
    ring
  have hTail := tailWeight_le hX hI he hwe hQp ha ha' hMass
  have hTpos : 0 ≤ oddTail a := by
    unfold oddTail
    have hs : a^2 ≤ (2:ℝ)^2 := pow_le_pow_left₀ ha ha' 2
    exact div_nonneg (pow_nonneg ha _) (by linarith only [hs])
  have hEdge : H/w ≤ Hr/r := slack_ratio_mono hw' hw.2
  have hH₂ : H^2/w^2 ≤ (Hr/r)^2 := by rw [← div_pow]; exact pow_le_pow_left₀ (by positivity) hEdge _
  have hH₃ : H^3/w^2 ≤ r*(Hr/r)^3 := by
    rw [show H^3/w^2 = w*(H/w)^3 by field_simp [hw'.ne']]
    exact mul_le_mul hw.2 (pow_le_pow_left₀ (by positivity) hEdge _) (by positivity) hr.le
  have hwDiv : 1/w^2 ≤ 1/l^2 :=
    div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hl) (pow_le_pow_left₀ hl.le hw.1 _)
  have hBPos := add_nonneg (stripeBound_nonneg hl hlz) (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) he)
  have h₁ : H^3/(6*m)*(stripeBound l+3*e)/w^2 ≤ r*(Hr/r)^3/(6*m)*(stripeBound l+3*e) := by
    rw [show H^3/(6*m)*(stripeBound l+3*e)/w^2 = (H^3/w^2)/(6*m)*(stripeBound l+3*e) by ring]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hH₃ (by positivity)) hBPos
  have hIn : H^2/(2*m)+H*a ≤ Hr^2/(2*m)+Hr*a :=
    (add_le_add) (div_le_div_of_nonneg_right (pow_le_pow_left₀ hH hH' _) (by positivity))
      (mul_le_mul_of_nonneg_right hH' ha)
  have h₂ : 2*e*(H^2/(2*m)+H*a)*a/w^2 ≤ 2*e*(Hr^2/(2*m)+Hr*a)*a/l^2 := by
    let A := 2*e*(Hr^2/(2*m)+Hr*a)*a
    have h : 2*e*(H^2/(2*m)+H*a)*a ≤ A :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hIn (show 0≤2*e by positivity)) ha
    calc
      _ ≤ A/w^2 := div_le_div_of_nonneg_right h (sq_nonneg _)
      _ ≤ A/l^2 := by
        rw [div_eq_mul_one_div A (w^2),div_eq_mul_one_div A (l^2)]
        exact mul_le_mul_of_nonneg_left hwDiv (by dsimp [A]; positivity)
  have hEH : e*H/w^2 ≤ e*Hr/l^2 := by
    calc
      _ ≤ e*Hr/w^2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hH' he) (sq_nonneg _)
      _ ≤ _ := by
        rw [div_eq_mul_one_div (e*Hr) (w^2),div_eq_mul_one_div (e*Hr) (l^2)]
        exact mul_le_mul_of_nonneg_left hwDiv (mul_nonneg he hHr)
  have h₃ : oddTail a*(H^2/(2*Base.z)+e*H)/w^2 ≤
      oddTail a*((Hr/r)^2/(2*Base.z)+e*Hr/l^2) := by
    rw [show oddTail a*(H^2/(2*Base.z)+e*H)/w^2 =
      oddTail a*((H^2/w^2)/(2*Base.z)+e*H/w^2) by ring]
    exact mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right hH₂ (by positivity)) hEH) hTpos
  unfold modelTerm
  refine (div_le_div_of_nonneg_right (add_le_add hPair' hTail) (sq_nonneg w)).trans ?_
  change (_+_)/w^2 ≤ _
  rw [add_div,add_div]
  exact add_le_add (add_le_add h₁ h₂) h₃

set_option maxHeartbeats 2500000 in
theorem costModel_le {X : ℕ} {u e : ℝ} (hX : 1 < (X:ℝ))
    (hI : PrimeIntervals X Base.epsCost e) (he : 0 ≤ e) (he' : e ≤ 1/2)
    (hW : ∀ i : Fin 48, HasStripeMass X i e false ∧ HasStripeMass X i e true) :
    costModel X u ≤ ∑ i : Fin 48, envelope i e := by
  let P := livePrimes X u
  have hcell (p : ℕ) (hp : p ∈ P) :=
    cell_bounds (mem_filter.mp hp).2 (large_size_lt hX (mem_filter.mp hp).1)
  let bin (p : ℕ) : Fin 48 := ⟨min (cell (Base.size X p)) 47, by omega⟩
  have hbin (p : ℕ) (hp : p ∈ P) : (bin p : ℕ) = cell (Base.size X p) :=
    min_eq_left (by have h := (hcell p hp).1; omega)
  unfold costModel
  rw [← sum_fiberwise_of_maps_to (t := Finset.univ) (g := bin) (fun p _ => Finset.mem_univ (bin p))]
  apply sum_le_sum
  intro i _
  let Q := P.filter (fun p => bin p = i)
  have hQ : LargeOdd Q := fun p hp => large_odd X u p (mem_filter.mp (mem_filter.mp hp).1).1
  have hcoords (p : ℕ) (hp : p ∈ Q) :
      Base.size X p ∈ Icc (edge i) (edge (i.val+1)) := by
    obtain ⟨hpP,hi⟩ := mem_filter.mp hp
    have heq : cell (Base.size X p) = i := (hbin p hpP).symm.trans (congrArg Fin.val hi)
    exact heq ▸ (hcell p hpP).2
  have hmass := hI.mass_le eps_pos hQ (edge_zero ▸ edge_mono (Nat.zero_le _))
    (edge_mono (Nat.le_succ _)) hcoords
  calc
    _ ≤ ∑ p ∈ Q, chenG p * cellKernel i e := by
      apply sum_le_sum
      intro p hp
      exact mul_le_mul_of_nonneg_left
        (modelTerm_le hX (mem_filter.mp hp).1 (hcoords p hp) hI he he' (hW i))
        (hQ.weight_nonneg p hp)
    _ = (∑ p ∈ Q, chenG p) * cellKernel i e := by rw [sum_mul]
    _ ≤ _ := by
      rw [envelope_eq]
      by_cases hQ' : Q.Nonempty
      · obtain ⟨p,hp⟩ := hQ'
        have hK := modelTerm_nonneg (X := X) (p := p) (u := u) |>.trans
          (modelTerm_le hX (mem_filter.mp hp).1 (hcoords p hp) hI he he' (hW i))
        exact mul_le_mul_of_nonneg_right hmass hK
      · rw [Finset.not_nonempty_iff_eq_empty.mp hQ',sum_empty,zero_mul]
        have hB : 0 ≤ (edge (i.val+1)-edge i)/edge i+e :=
          (add_nonneg) (div_nonneg (sub_nonneg.mpr (edge_mono (Nat.le_succ _))) (edge_pos _).le) he
        have hK : 0 ≤ cellKernel i e := by
          unfold cellKernel
          have h := logCap_bounds i
          have hl : 0 ≤ stripeBound (edge i) := stripeBound_nonneg (edge_pos i) (edge_le_top i i.isLt.le)
          have hH : 0 ≤ capSlack (edge (i.val+1)) :=
            div_nonneg (sub_nonneg.mpr (edge_zero ▸ edge_mono (Nat.zero_le _))) (by norm_num)
          have hm : 0 ≤ markFloor (edge (i.val+1)) :=
            (eps_pos.trans eps_lt_z).le.trans (le_max_left _ _)
          have hr := (edge_pos (i.val+1)).le
          have hl₀ := (edge_pos i).le
          have hz := (eps_pos.trans eps_lt_z).le
          have hs : 0 ≤ logCap i + e := add_nonneg h.1 he
          have htail : 0 ≤ oddTail (logCap i + e) := by
            unfold oddTail
            have hs' : logCap i + e ≤ 2 := by linarith only [h.2,he']
            have hb := pow_le_pow_left₀ hs hs' 2
            exact div_nonneg (by positivity) (by linarith only [hb])
          dsimp only
          exact add_nonneg (add_nonneg (by positivity) (by positivity))
            (mul_nonneg htail (by positivity))
        exact mul_nonneg hB hK

 
theorem totalCost_bound :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∀ u ∈ Set.Ioo (0:ℝ) u₀, ∀ᶠ X : ℕ in atTop,
      Base.totalCost X u ≤ (2*Base.z*exp eulerMascheroniConstant*(312/100000)) *
        sieveV chenG (Base.large X u) := by
  obtain ⟨e,he,he',hSmall⟩ := choose_precision
  obtain ⟨u₀,hu₀,hB⟩ := eventually_branch_kernel he
  refine ⟨u₀,hu₀,fun u hu => ?_⟩
  filter_upwards [eventually_gt_atTop (1:ℕ), eventually_primeIntervals eps_pos he,
    eventually_stripeMass e he, hB u hu] with X hX hI hW hB
  have hX' : 1 < (X:ℝ) := by exact_mod_cast hX
  have hRaw := normalize_totalCost hX' hI he.le he' hB
  have hModel := costModel_le (u := u) hX' hI he.le he' hW
  have hV := sieveV_nonneg (g := chenG) (P := Base.large X u)
    (fun _ hp => (chen_density_range (large_mem_iff.mp hp).2.1).2.le)
  have hz := eps_pos.trans eps_lt_z
  refine hRaw.trans ?_
  calc
    _ ≤ (Base.z*exp eulerMascheroniConstant) * (2*(312/100000)) * sieveV chenG (Base.large X u) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith only [hModel,hSmall]) (by positivity)) hV
    _ = _ := by ring

end
end Chen1715.Cost
