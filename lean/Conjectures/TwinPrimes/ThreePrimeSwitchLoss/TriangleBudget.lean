import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.TriangleSymmetry
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.OuterFinish
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.OuterCertified
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.SievePlan
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.SieveLayer
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.LayerEvents
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.StageSupport

section PartOuterTriangleAccounting

open Filter Finset Real
open scoped Topology

namespace TripleSwitch

noncomputable section

def triangleOwner (n : ℕ) (ρ : ℝ) (X Y : ℕ) (i : PrimeTriple) : PrimeTriple :=
  @dite _ (∃ j ∈ triangleIndices n, ∃ z ∈ coreTriples X Y, tripleKey ρ z = i ∧
    triangleContains n j (exponent X z.1) (exponent X z.2.1)) (Classical.propDecidable _)
    (fun h => h.choose) (fun _ => (0,0,0))

theorem triangleOwner_spec {m : ℕ} (hm : 0 < m) {ρ : ℝ} {X Y : ℕ} (hX : 1 < X)
    {i : PrimeTriple} (hi : i ∈ activeKeys ρ X Y) :
    triangleOwner (21*m) ρ X Y i ∈ triangleIndices (21*m) ∧
    ∃ z ∈ coreTriples X Y, tripleKey ρ z = i ∧
      triangleContains (21*m) (triangleOwner (21*m) ρ X Y i) (exponent X z.1) (exponent X z.2.1) := by
  obtain ⟨_,_,_,z,hz,he⟩ := mem_activeKeys.mp hi
  obtain ⟨j,hj,hAngle⟩ := coreTriples_triangle_cover hm hX hz
  have h : ∃ j ∈ triangleIndices (21*m), ∃ z ∈ coreTriples X Y,
      tripleKey ρ z = i ∧ triangleContains (21*m) j (exponent X z.1) (exponent X z.2.1) :=
    ⟨j,hj,z,hz,he,hAngle⟩
  unfold triangleOwner
  rw [dite_eq_left h]
  exact h.choose_spec

theorem triangle_weighted {m : ℕ} (hm : 0 < m) (w : PrimeTriple → ℝ)
    (hw : ∀ j ∈ triangleIndices (21*m), 0 ≤ w j) {ρ d : ℝ} (hρ : 1 < ρ) (hd : 0 < d)
    (hcell : ∀ i ∈ triangleIndices (21*m),
      0 < triangleLow (21*m) i.1 d ∧ 0 < triangleLow (21*m) i.2.1 d ∧ 0 < triangleLastLow (21*m) i.2.2 d) :
    ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, Y ≤ X →
      (∑ i ∈ activeKeys ρ X Y, w (triangleOwner (21*m) ρ X Y i)*((geoBox ρ i).card:ℝ)) ≤
        ((windowUpper ρ X-windowLower ρ Y+d*windowUpper ρ X)/log (X:ℝ))*
          ∑ j ∈ triangleIndices (21*m), w j*triangleMass (21*m) j d := by
  let n := 21*m
  have hn : 0 < n := Nat.mul_pos (by decide) hm
  have h := (eventually_all_finset (triangleIndices n)).mpr (fun i hi =>
    triangleTriples_upper hn (mem_triangleIndices.mp hi) hd (hcell i hi).1 (hcell i hi).2.1 (hcell i hi).2.2)
  filter_upwards [h,geo_triangle_mass_subset hρ hd,eventually_gt_atTop (1:ℕ)] with X hMass hSub hX
  intro Y hYX
  let A := windowLower ρ Y
  let B := windowUpper ρ X
  let keys := activeKeys ρ X Y
  let owner := triangleOwner n ρ X Y
  have hp : 1 ≤ ρ^3 := one_le_pow₀ hρ.le
  have hYX' : (Y:ℝ) ≤ X := by exact_mod_cast hYX
  have hXA : (X:ℝ)+2 ≤ B := le_mul_of_one_le_left (by positivity) hp
  have hYA : A ≤ (Y:ℝ)+2 := div_le_self (by positivity) hp
  have hYY : (Y:ℝ)+2 ≤ (X:ℝ)+2 := by linarith only [hYX']
  have hAB : 0 ≤ A ∧ A ≤ B ∧ (X:ℝ) ≤ B :=
    ⟨by unfold A windowLower; positivity,hYA.trans (hYY.trans hXA),
      (by linarith : (X:ℝ) ≤ (X:ℝ)+2).trans hXA⟩
  have hMap (i : PrimeTriple) (hi : i ∈ keys) : owner i ∈ triangleIndices n :=
    (triangleOwner_spec hm hX hi).1
  have cell_card (j : PrimeTriple) (hj : j ∈ triangleIndices n) :
      (∑ i ∈ keys.filter (fun i => owner i = j), ((geoBox ρ i).card:ℝ)) ≤
        ((B-A+d*B)/log (X:ℝ))*triangleMass n j d := by
    let T := keys.filter (fun i => owner i = j)
    have hD : (T : Set PrimeTriple).PairwiseDisjoint (geoBox ρ) := by
      intro i _ i' _ hne
      exact geoBox_disjoint ρ hρ hne
    have he : (T.biUnion (geoBox ρ)).card ≤ (triangleTriples n j d X A B).card := by
      apply card_le_card
      intro z hz
      obtain ⟨i,hi,hzi⟩ := mem_biUnion.mp hz
      obtain ⟨hi',he⟩ := mem_filter.mp hi
      obtain ⟨p,hp,hKey,hAngle⟩ := (triangleOwner_spec hm hX hi').2
      change triangleOwner n ρ X Y i = j at he
      rw [he] at hAngle
      obtain ⟨hr,hs,ht,_,_,_,_,_,hWin⟩ := coreTriples_spec hp
      exact hSub Y n i j p hn (mem_triangleIndices.mp hj) ((mem_geoBox hρ).mpr ⟨hr,hs,ht,hKey⟩)
        hWin hAngle hzi
    calc
      _ = ((T.biUnion (geoBox ρ)).card:ℝ) := by rw [card_biUnion hD,Nat.cast_sum]
      _ ≤ (triangleTriples n j d X A B).card := Nat.cast_le.mpr he
      _ ≤ _ := hMass j hj A B hAB.1 hAB.2.1 hAB.2.2
  calc
    _ = ∑ j ∈ triangleIndices n, w j*(∑ i ∈ keys.filter (fun i => owner i = j), ((geoBox ρ i).card:ℝ)) := by
      rw [← Finset.sum_fiberwise_of_maps_to hMap]
      apply sum_congr rfl
      intro j _
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      have he : triangleOwner n ρ X Y i = j := (mem_filter.mp hi).2
      rw [he]
    _ ≤ ∑ j ∈ triangleIndices n, w j*(((B-A+d*B)/log (X:ℝ))*triangleMass n j d) :=
      sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (cell_card j hj) (hw j hj)
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro _ _
      ring

end
end TripleSwitch

end PartOuterTriangleAccounting

section PartOuterTriangleScale

open Filter Finset Real ChenCore
open scoped Topology

namespace TripleSwitch

noncomputable section

def trianglePrice (m : ℕ) (mesh : AngleCover) (K : ℝ) (S : PrimeTriple → ℝ) (d : ℝ) : ℝ :=
  (K+d)*(∑ j : Fin mesh.n, (mesh.cell j).paddedMass d) +
    ∑ j ∈ triangleIndices (21*m), S j*triangleMass (21*m) j d

theorem trianglePrice_zero (m : ℕ) (mesh : AngleCover) (K : ℝ) (S : PrimeTriple → ℝ) :
    trianglePrice m mesh K S 0 = K*(∑ j : Fin mesh.n, (mesh.cell j).mass) +
      ∑ j ∈ triangleIndices (21*m), S j*triangleMass (21*m) j 0 := by
  simp only [trianglePrice,add_zero,AngleCell.paddedMass_zero]

theorem trianglePrice_continuous {m : ℕ} (hm : 28 ≤ 21*m) (mesh : AngleCover) (K : ℝ)
    (S : PrimeTriple → ℝ) : ContinuousAt (trianglePrice m mesh K S) 0 := by
  have h₀ : ContinuousAt (fun d : ℝ => ∑ j : Fin mesh.n, (mesh.cell j).paddedMass d) 0 :=
    tendsto_finsetSum univ fun j _ => (mesh.cell j).paddedMass_continuous
  have hS : ContinuousAt (fun d : ℝ => ∑ j ∈ triangleIndices (21*m), S j*triangleMass (21*m) j d) 0 :=
    tendsto_finsetSum (triangleIndices (21*m)) fun j hj =>
      (show ContinuousAt (fun d : ℝ => S j*triangleMass (21*m) j d) 0 from
        continuousAt_const.mul (triangleMass_continuous hm (mem_triangleIndices.mp hj)))
  exact ((continuousAt_const.add continuousAt_id).mul h₀).add hS

theorem triangle_fixed_bound {m : ℕ} (hm : 0 < m) (mesh : AngleCover) {K : ℝ} (hK : 0 ≤ K)
    (S : PrimeTriple → ℝ) (hS : ∀ j ∈ triangleIndices (21*m), 0 ≤ S j)
    (hSieve : ∀ j ∈ triangleIndices (21*m), TriangleSieveUpper (21*m) j (K+S j))
    {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/100)
    (hcell : ∀ j : Fin mesh.n,
      0 < (mesh.cell j).aLower d ∧ 0 < (mesh.cell j).bMin d ∧ 0 < (mesh.cell j).cMin d)
    (htri : ∀ j ∈ triangleIndices (21*m),
      0 < triangleLow (21*m) j.1 d ∧ 0 < triangleLow (21*m) j.2.1 d ∧ 0 < triangleLastLow (21*m) j.2.2 d) :
    ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, Y ≤ X →
      ((switchPrimes X Y).card:ℝ) ≤
        ((2*twinConst)*trianglePrice m mesh K S d*((X:ℝ)-Y+12*d*X)+1274*(d+d*(1+d))*X)/
          (log X)^2 + cutoff X + (2/log (1+d)+1)^3*(X:ℝ)/(log X)^4 := by
  let n := 21*m
  let ρ := 1+d
  let C := (2/log ρ+1)^3
  have hρ : 1 < ρ := by unfold ρ; linarith
  have hρ' : ρ ≤ 101/100 := by unfold ρ; linarith
  have hs := (eventually_all_finset (triangleIndices n)).mpr (fun j hj => hSieve j hj ρ d hρ hρ' hd)
  have hXd := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hd
  filter_upwards [hs,triangle_weighted hm S hS hρ hd htri,
    raw_weighted mesh (fun _ => 1) (fun _ => zero_le_one) hρ hd hcell,
    core_count_boxes hρ hd,eventually_ge_atTop (3:ℕ),
    hXd.eventually (eventually_ge_atTop (4:ℝ))] with X hSieve' hW hBase hBoxes hX hDX
  intro Y hYX
  have hX₁ : 1 < X := by omega
  have hL : 0 < log (X:ℝ) := log_pos (by exact_mod_cast hX₁)
  let key := activeKeys ρ X Y
  let R₀ := ∑ i ∈ key, ((geoBox ρ i).card:ℝ)
  let RS := ∑ i ∈ key, S (triangleOwner n ρ X Y i)*((geoBox ρ i).card:ℝ)
  let length := windowUpper ρ X-windowLower ρ Y+d*windowUpper ρ X
  let V := trianglePrice m mesh K S d
  let e := (X:ℝ)/(log X)^7
  have he : 0 ≤ e := by unfold e; positivity
  have hT : 0 ≤ 2*twinConst := by linarith [twinConst_pos]
  have hKD : 0 ≤ K+d := add_nonneg hK hd.le
  have hV : 0 ≤ V := by
    unfold V trianglePrice
    refine add_nonneg (mul_nonneg hKD (sum_nonneg fun j _ =>
      AngleCell.paddedMass_nonneg hd.le (hcell j))) (sum_nonneg fun j hj => ?_)
    have h₁ := (htri j hj).1
    have h₂ := (htri j hj).2.1
    have h₃ := (htri j hj).2.2
    have h₄ := hS j hj
    unfold triangleMass
    positivity
  have hsieve : (∑ i ∈ key, ((geoSelected ρ i).card:ℝ)) ≤
      (2*twinConst/log (X:ℝ))*((K+d)*R₀+RS) + key.card*e := by
    calc
      _ ≤ ∑ i ∈ key, (((geoBox ρ i).card:ℝ)*
          ((K+S (triangleOwner n ρ X Y i)+d)*(2*twinConst)/log (X:ℝ))+e) := by
        apply sum_le_sum
        intro i hi
        obtain ⟨_,hi₁,hi₂,_⟩ := mem_activeKeys.mp hi
        obtain ⟨hown,z,hz,hkey,hangle⟩ := triangleOwner_spec hm hX₁ hi
        obtain ⟨hr,hs,ht,_,_,_,_,_,hyw,hw,hl⟩ := coreTriples_spec hz
        have hWin : InWindow X 0 z := ⟨(Nat.add_le_add_right (Nat.zero_le Y) 2).trans_lt hyw,hw,hl⟩
        exact hSieve' (triangleOwner n ρ X Y i) hown i hi₁ hi₂
          ⟨z,(mem_geoBox hρ).mpr ⟨hr,hs,ht,hkey⟩,hWin,hangle⟩
      _ = (∑ i ∈ key, (2*twinConst/log (X:ℝ))*
          ((K+d)*((geoBox ρ i).card:ℝ)+S (triangleOwner n ρ X Y i)*((geoBox ρ i).card:ℝ)))+
            key.card*e := by
        simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_add]
        congr 1
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro _ _
        ring
      _ = _ := by simp only [mul_add,mul_sum,sum_add_distrib,R₀,RS]
  have hR : (K+d)*R₀+RS ≤ (length/log (X:ℝ))*V := by
    have h₀ : R₀ ≤ (length/log (X:ℝ))*(∑ j : Fin mesh.n, (mesh.cell j).paddedMass d) := by
      simpa only [one_mul,R₀,key,length] using hBase Y hYX
    have h₁ : RS ≤ (length/log (X:ℝ))*(∑ j ∈ triangleIndices n, S j*triangleMass n j d) := hW Y hYX
    calc
      _ ≤ (K+d)*((length/log (X:ℝ))*(∑ j : Fin mesh.n, (mesh.cell j).paddedMass d)) +
          (length/log (X:ℝ))*(∑ j ∈ triangleIndices n, S j*triangleMass n j d) :=
        by exact add_le_add (mul_le_mul_of_nonneg_left h₀ hKD) h₁
      _ = _ := by unfold V trianglePrice n; ring
  have he' : (key.card:ℝ)*e ≤ C*(X:ℝ)/(log X)^4 := by
    calc
      _ ≤ (C*(log X)^3)*e := mul_le_mul_of_nonneg_right (activeKeys_card_bound hρ hX) he
      _ = _ := by unfold e; field_simp
  have hlen : length ≤ (X:ℝ)-Y+12*d*X := window_width_bound hd hd' hYX hDX
  have hmain : (2*twinConst/log (X:ℝ))*((K+d)*R₀+RS) ≤
      (2*twinConst)*V*((X:ℝ)-Y+12*d*X)/(log X)^2 := by
    calc
      _ ≤ (2*twinConst/log (X:ℝ))*((length/log (X:ℝ))*V) :=
        mul_le_mul_of_nonneg_left hR (div_nonneg hT hL.le)
      _ = (2*twinConst)*V*length/(log X)^2 := by rw [pow_two]; field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlen (mul_nonneg hT hV))
        (sq_nonneg (log (X:ℝ)))
  have hDiag : 1274*((ρ-1)+d*ρ)*(X:ℝ)/(log X)^2 =
      1274*(d+d*(1+d))*(X:ℝ)/(log X)^2 := by unfold ρ; ring
  have hB := hBoxes Y
  rw [hDiag] at hB
  have hCount := switch_count_split (X := X) (Y := Y) hX₁
  rw [add_div]
  change _ ≤ _ + cutoff X + C*(X:ℝ)/(log X)^4
  linarith only [hCount,hB,hsieve,hmain,he']

end
end TripleSwitch

end PartOuterTriangleScale

section PartOuterTriangleFinish

open Finset Filter Real ChenCore
open scoped Topology

namespace TripleSwitch

noncomputable section

def TriangleBudget (K M : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ (m : ℕ) (S : PrimeTriple → ℝ), 28 ≤ 21*m ∧
    (∀ j ∈ triangleIndices (21*m), 0 ≤ S j ∧ TriangleSieveUpper (21*m) j (K+S j)) ∧
    K*M + (∑ j ∈ triangleIndices (21*m), S j*triangleMass (21*m) j 0) ≤ 3/20+η

def TriangleCenteredBudget (K M : ℝ) : Prop :=
  ∀ (η : ℝ), 0 < η → ∀ m₀ : ℕ, ∃ (m : ℕ) (S : PrimeTriple → ℝ), m₀ ≤ m ∧
    (∀ j ∈ triangleIndices (21*m), 0 ≤ S j ∧ TriangleSieveUpper (21*m) j (K+S j)) ∧
    K*M + (∑ j ∈ triangleIndices (21*m), S j*triangleCenteredMass (21*m) j) ≤ 3/20+η

theorem TriangleCenteredBudget.toBudget {K M : ℝ} (hKM : 0 ≤ K*M) (h : TriangleCenteredBudget K M) :
    TriangleBudget K M := by
  intro η hη
  let t := min (η/2) (1/2:ℝ)
  have ht : 0 < t := lt_min (by positivity) (by norm_num)
  have htη : t ≤ η/2 := min_le_left _ _
  have ht₁ : t ≤ 1/2 := min_le_right _ _
  obtain ⟨r, hr⟩ := exists_nat_gt (14/t)
  obtain ⟨m,S,hm,hS,hNum⟩ := h t ht (max 2 r)
  have hm' : 28 ≤ 21*m := by omega
  have hmr : (r:ℝ) ≤ m := by exact_mod_cast ((le_max_right 2 r).trans hm)
  have hm₀ : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have h21 : (0:ℝ) < ((21*m:ℕ):ℝ) := by push_cast; positivity
  have hεm : 14/((21*m:ℕ):ℝ) ≤ t := by
    apply (div_le_iff₀ h21).mpr
    have hr' := (div_lt_iff₀ ht).mp hr
    have h' := mul_le_mul_of_nonneg_right hmr ht.le
    have h'' := mul_nonneg ht.le hm₀.le
    push_cast
    nlinarith only [hr',h',h'']
  let A := ∑ j ∈ triangleIndices (21*m), S j*triangleCenteredMass (21*m) j
  have hA : A ≤ 1 := by change K*M+A ≤ _ at hNum; linarith only [hKM,hNum,ht₁]
  have hA' : (14/((21*m:ℕ):ℝ))*A ≤ t :=
    (mul_le_of_le_one_right (by positivity) hA).trans hεm
  refine ⟨m,S,hm',hS,?_⟩
  have hsum : (∑ j ∈ triangleIndices (21*m), S j*triangleMass (21*m) j 0) ≤
      (1+14/((21*m:ℕ):ℝ))*A := by
    unfold A
    rw [mul_sum]
    refine sum_le_sum (fun j hj => ?_)
    have h := mul_le_mul_of_nonneg_left (triangleMass_zero_le hm' (mem_triangleIndices.mp hj)) (hS j hj).1
    exact h.trans_eq (by ring)
  have he : (1+14/((21*m:ℕ):ℝ))*A = A+(14/((21*m:ℕ):ℝ))*A := by ring
  linarith only [hNum,hA',hsum,he,htη]

private theorem finish_small_d {τ ε d V : ℝ} (hε : 0 < ε) (hτ : 0 < τ)
    (hτ₁ : τ ≤ 1/100) (hτε : τ ≤ ε/10000) (hd : 0 < d) (hdτ : d ≤ τ)
    (hV : V ≤ 3/20+3*τ)
    (hMain : ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, Y ≤ X →
      ((switchPrimes X Y).card:ℝ) ≤
        ((2*twinConst)*V*((X:ℝ)-Y+12*d*X)+1274*(d+d*(1+d))*X)/
          (log X)^2+cutoff X+(2/log (1+d)+1)^3*(X:ℝ)/(log X)^4) :
    ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, Y ≤ X →
      ((switchPrimes X Y).card:ℝ) ≤
        (((3:ℝ)/20*(2*twinConst))*((X-Y:ℕ):ℝ)+ε*(X:ℝ))/(log X)^2 := by
  let C := (2/log (1+d)+1)^3
  have hV₁ : V ≤ 1 := by linarith only [hV,hτ₁]
  filter_upwards [hMain,cutoff_and_mesh_error C (show 0 < ε/2 by positivity)] with X hMain hErr
  intro Y hYX
  let U : ℝ := X
  let Δ : ℝ := (X:ℝ)-Y
  let T := 2*twinConst
  have hU : 0 ≤ U := by positivity
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr (Nat.cast_le.mpr hYX)
  have hΔU : Δ ≤ U := sub_le_self _ (Nat.cast_nonneg Y)
  have hT : 0 ≤ T := by unfold T; linarith [twinConst_pos]
  have hT₁ : T ≤ 2 := by unfold T; linarith [twinConst_le_one]
  have hTPrice : T*V ≤ T*(3/20)+6*τ := by
    have ht := mul_le_mul_of_nonneg_left hV hT
    have ht' := mul_le_mul_of_nonneg_right hT₁ hτ.le
    nlinarith only [ht,ht']
  have hTPrice₁ : T*V ≤ 2 := by
    simpa only [mul_one] using (mul_le_mul_of_nonneg_left hV₁ hT).trans
      (show T*1 ≤ 2 by simpa only [mul_one] using hT₁)
  have hβ : 1274*(d+d*(1+d)) ≤ 3822*τ := by
    have hh := mul_le_mul_of_nonneg_left (show d ≤ 1 by linarith only [hdτ,hτ₁]) hd.le
    nlinarith only [hh,hdτ]
  have hP : T*V*(Δ+12*d*U)+1274*(d+d*(1+d))*U ≤ (3/20)*T*Δ+(ε/2)*U := by
    have h₁ := mul_le_mul_of_nonneg_right hTPrice hΔ
    have h₂ := mul_le_mul_of_nonneg_right hΔU hτ.le
    have h₃ := mul_le_mul_of_nonneg_right hTPrice₁ (show 0 ≤ 12*d*U by positivity)
    have h₄ := mul_le_mul_of_nonneg_right hdτ hU
    have h₅ := mul_le_mul_of_nonneg_right hβ hU
    have h₆ := mul_le_mul_of_nonneg_right hτε hU
    nlinarith only [h₁,h₂,h₃,h₄,h₅,h₆,mul_nonneg hε.le hU]
  have hBound := div_le_div_of_nonneg_right hP (sq_nonneg (log (X:ℝ)))
  have hX' : ((X-Y:ℕ):ℝ) = Δ := Nat.cast_sub hYX
  rw [hX']
  calc
    _ ≤ (T*V*(Δ+12*d*U)+1274*(d+d*(1+d))*U)/(log X)^2+cutoff X+C*(X:ℝ)/(log X)^4 := hMain Y hYX
    _ ≤ ((3/20)*T*Δ+(ε/2)*U)/(log X)^2+(ε/2)*U/(log X)^2 := by
      rw [add_assoc]
      exact add_le_add hBound hErr
    _ = _ := by unfold T U; ring

theorem eventual_switch_upper_triangle {K M : ℝ} (hK : 0 ≤ K) (hMass : GlobalMassUpper M)
    (hBudget : TriangleBudget K M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, Y ≤ X →
      ((switchPrimes X Y).card:ℝ) ≤
        (((3:ℝ)/20*(2*twinConst))*((X-Y:ℕ):ℝ)+ε*(X:ℝ))/(log X)^2 := by
  let τ := min (ε/10000) (1/100:ℝ)
  have hτ : 0 < τ := lt_min (by positivity) (by norm_num)
  have hτ₁ : τ ≤ (1:ℝ)/100 := min_le_right _ _
  have hτε : τ ≤ ε/10000 := min_le_left _ _
  let η := τ/(K+1)
  have hη : 0 < η := div_pos hτ (by positivity)
  obtain ⟨mesh,hRef⟩ := hMass η hη
  obtain ⟨m,S,hm,hCells,hSum⟩ := hBudget τ hτ
  let V := trianglePrice m mesh K S
  have hη' : K*η ≤ τ := by
    unfold η
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < K+1)).mpr
    nlinarith only [hτ]
  have hV₀ : V 0 ≤ 3/20+2*τ := by
    have hmul := mul_le_mul_of_nonneg_left hRef hK
    change trianglePrice m mesh K S 0 ≤ _
    rw [trianglePrice_zero]
    nlinarith only [hmul,hSum,hη']
  have hCont : ContinuousAt V 0 := trianglePrice_continuous hm mesh K S
  have hDom : ∀ᶠ d : ℝ in 𝓝 0,
      V d < V 0+τ ∧ (∀ j : Fin mesh.n,
        0 < (mesh.cell j).aLower d ∧ 0 < (mesh.cell j).bMin d ∧ 0 < (mesh.cell j).cMin d) ∧
      (∀ j ∈ triangleIndices (21*m),
        0 < triangleLow (21*m) j.1 d ∧ 0 < triangleLow (21*m) j.2.1 d ∧ 0 < triangleLastLow (21*m) j.2.2 d) := by
    filter_upwards [hCont.eventually (gt_mem_nhds (lt_add_of_pos_right _ hτ)),
      mesh.domains_eventually,triangleDomains_eventually hm] with d hv hd hd'
    exact ⟨hv,hd,hd'⟩
  obtain ⟨δ,hδ,hSm⟩ := Metric.eventually_nhds_iff.mp hDom
  let d := min (δ/2) (τ/2)
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  have hdτ : d ≤ τ := (min_le_right _ _).trans (by linarith only [hτ])
  have hdl : dist d (0:ℝ) < δ := by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hd.le]
    exact (min_le_left _ _).trans_lt (by linarith only [hδ])
  obtain ⟨hV,hD,hD'⟩ := hSm hdl
  have hV' : V d ≤ 3/20+3*τ := by linarith only [hV,hV₀]
  have hMain := triangle_fixed_bound (by omega : 0 < m) mesh hK S
    (fun j hj => (hCells j hj).1) (fun j hj => (hCells j hj).2) hd (hdτ.trans hτ₁) hD hD'
  exact finish_small_d hε hτ hτ₁ hτε hd hdτ hV' hMain

theorem finish_triangle {K : ℝ} (hK : 0 ≤ K)
    (hBudget : TriangleCenteredBudget K ((46611:ℝ)/1000000)) :
    (let triple := fun (U p : ℕ) => p.Prime ∧ ∃ r s t : ℕ,
      r.Prime ∧ s.Prime ∧ t.Prime ∧ r < s ∧ s < t ∧ p+2 = r*s*t ∧ U^2 ≤ r^7 ∧ r*s^2 < U;
    let count := fun (U Y : ℕ) => (@Finset.filter ℕ (fun p => Y < p ∧ triple U p)
      (fun _ => Classical.propDecidable _) (Finset.range (U+1))).card;
    let twinC := ∏' q : ℕ, if q.Prime ∧ 2 < q then 1-1/((q:ℝ)-1)^2 else 1;
    ∀ ε : ℝ, 0 < ε → ∃ U₀ : ℕ, 2 ≤ U₀ ∧ ∀ U Y : ℕ, U₀ ≤ U → Y ≤ U →
      (count U Y : ℝ) ≤ ((3:ℝ)/20*(2*twinC)*((U-Y:ℕ):ℝ)+ε*(U:ℝ))/(Real.log (U:ℝ))^2) := by
  dsimp only
  intro ε hε
  have h := eventual_switch_upper_triangle hK globalMassUpper_num ((hBudget.toBudget (by positivity))) hε
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.mp h
  refine ⟨max 2 X₀,le_max_left _ _,?_⟩
  intro X Y hX hY
  change ((switchPrimes X Y).card:ℝ) ≤ _
  rw [← twinConst_nat]
  exact hX₀ X ((le_max_right _ _).trans hX) Y hY

end
end TripleSwitch

end PartOuterTriangleFinish

section PartOuterTriangleCertified

open Finset Filter

namespace TripleSwitch

noncomputable section

def TriangleSymmetricBudget (K M B : ℝ) : Prop :=
  ∀ (η : ℝ), 0 < η → ∀ m₀ : ℕ, ∃ (m : ℕ) (S f : PrimeTriple → ℝ), m₀ ≤ m ∧
    (∀ j ∈ triangleIndices (21*m), 0 ≤ S j ∧ TriangleSieveUpper (21*m) j (K+S j)) ∧
    TriangleSymmetric f ∧ (∀ j ∈ allTriangleIndices (21*m), 0 ≤ f j) ∧
    (∀ j ∈ triangleStrict (21*m), S j ≤ f j) ∧ (∀ j ∈ triangleTies (21*m), S j ≤ B) ∧
    K*M + (∑ j ∈ allTriangleIndices (21*m), f j*trianglePolyMass (21*m) j)/6 ≤ 3/20+η

theorem TriangleSymmetricBudget.toCenteredBudget {K M B : ℝ} (hB : 0 ≤ B)
    (h : TriangleSymmetricBudget K M B) : TriangleCenteredBudget K M := by
  intro η hη m₀
  obtain ⟨r,hr⟩ := exists_nat_gt (512*B/η)
  obtain ⟨m,S,f,hm,hCells,hf,hf₀,hStrict,hTies,hCost⟩ := h (η/2) (by positivity) (max (max m₀ 1) r)
  have hm₀ : m₀ ≤ m := by omega
  have hn : 0 < 21*m := by omega
  let n := 21*m
  have hN : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hN₀ : (0:ℝ) < n := zero_lt_one.trans_le hN
  have hr' : (r:ℝ) ≤ n := by exact_mod_cast (show r ≤ n by unfold n; omega)
  have he : (((2*(n+1)):ℕ):ℝ)*(B*(64/(n:ℝ)^2)) ≤ η/2 := by
    have hg : 256*B/(n:ℝ) ≤ η/2 := by
      apply (div_le_iff₀ hN₀).mpr
      have hh := (div_lt_iff₀ hη).mp hr
      have hh' := mul_le_mul_of_nonneg_right hr' hη.le
      nlinarith only [hh,hh']
    calc
      _ ≤ (4*(n:ℝ))*(B*(64/(n:ℝ)^2)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        push_cast
        linarith only [hN]
      _ = 256*B/(n:ℝ) := by field_simp; ring
      _ ≤ _ := hg
  have hsum := triangle_budget_symmetrize hn S f (fun j hj => (hCells j hj).1) hB hf hf₀ hStrict hTies
  exact ⟨m,S,hm₀,hCells,by linarith only [hsum,hCost,he]⟩

theorem eventual_switch_upper_symmetric {K B : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hBudget : TriangleSymmetricBudget K ((46611:ℝ)/1000000) B) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, Y ≤ X →
      ((switchPrimes X Y).card:ℝ) ≤
        (((3:ℝ)/20*(2*ChenCore.twinConst))*((X-Y:ℕ):ℝ)+ε*(X:ℝ))/(Real.log X)^2 :=
  eventual_switch_upper_triangle hK globalMassUpper_num ((hBudget.toCenteredBudget hB).toBudget (by positivity)) hε

theorem finish_triangle_symmetric {K B : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hBudget : TriangleSymmetricBudget K ((46611:ℝ)/1000000) B) :
    (let triple := fun (U p : ℕ) => p.Prime ∧ ∃ r s t : ℕ,
      r.Prime ∧ s.Prime ∧ t.Prime ∧ r < s ∧ s < t ∧ p+2 = r*s*t ∧ U^2 ≤ r^7 ∧ r*s^2 < U;
    let count := fun (U Y : ℕ) => (@Finset.filter ℕ (fun p => Y < p ∧ triple U p)
      (fun _ => Classical.propDecidable _) (Finset.range (U+1))).card;
    let twinC := ∏' q : ℕ, if q.Prime ∧ 2 < q then 1-1/((q:ℝ)-1)^2 else 1;
    ∀ ε : ℝ, 0 < ε → ∃ U₀ : ℕ, 2 ≤ U₀ ∧ ∀ U Y : ℕ, U₀ ≤ U → Y ≤ U →
      (count U Y : ℝ) ≤ ((3:ℝ)/20*(2*twinC)*((U-Y:ℕ):ℝ)+ε*(U:ℝ))/(Real.log (U:ℝ))^2) :=
  finish_triangle hK (hBudget.toCenteredBudget hB)

end
end TripleSwitch

end PartOuterTriangleCertified

section PartSieveMeshRectangle

open Finset Real Filter TripleSwitch
open scoped Classical

namespace Tri.LayerPolicy

noncomputable section

def nodePolicy (A : ℕ) (j : PrimeTriple) :=
  rectPolicy (nodeExponent A j.1) (nodeExponent A j.2.1) (nodeExponent A j.2.2)

theorem nodePolicy_valid {A : ℕ} (hA : 0 < A) {j : PrimeTriple} (hj : j ∈ triangleIndices A) :
    (nodePolicy A j).Valid (nodeExponent A j.1) (nodeExponent A j.2.1) (nodeExponent A j.2.2) := by
  have h := mem_triangleIndices.mp hj
  obtain ⟨ha,hb,hc,_⟩ := h.node_bounds hA
  exact rectPolicy_valid ha hb hc (h.node_sum hA)

private theorem node_angles (A : ℕ) (σ : Fin 6) (j : PrimeTriple) (t : ℝ) :
    (t = nodeExponent A (anglePerm σ j).1 ∨ t = nodeExponent A (anglePerm σ j).2.1 ∨
      t = nodeExponent A (anglePerm σ j).2.2) ↔
    (t = nodeExponent A j.1 ∨ t = nodeExponent A j.2.1 ∨ t = nodeExponent A j.2.2) := by
  rcases j with ⟨a,b,c⟩
  fin_cases σ <;> simp only [anglePerm] <;> tauto

theorem nodePolicy_symm (A : ℕ) (σ : Fin 6) (j : PrimeTriple) :
    nodePolicy A (anglePerm σ j) = nodePolicy A j := by
  have h₃ (x y z : ℝ) :
      (fun L => LayerRect L x y z (nodeExponent A (anglePerm σ j).1)
        (nodeExponent A (anglePerm σ j).2.1) (nodeExponent A (anglePerm σ j).2.2)) =
      (fun L => LayerRect L x y z (nodeExponent A j.1)
        (nodeExponent A j.2.1) (nodeExponent A j.2.2)) := by
    funext L
    simp only [LayerRect,node_angles]
  have h₄ (x y z w : ℝ) :
      (fun L => FourthTest L x y z w (nodeExponent A (anglePerm σ j).1)
        (nodeExponent A (anglePerm σ j).2.1) (nodeExponent A (anglePerm σ j).2.2)) =
      (fun L => FourthTest L x y z w (nodeExponent A j.1)
        (nodeExponent A j.2.1) (nodeExponent A j.2.2)) := by
    funext L
    simp only [FourthTest,node_angles]
  unfold nodePolicy rectPolicy
  congr 1
  · funext x y z
    rw [rectThird,rectThird,h₃]
  · funext x y z w
    simp only [rectFourth,rectThird,h₃,h₄]

def nodeCharge (N lo hi A : ℕ) (j : PrimeTriple) :=
  max 0 ((nodePolicy A j).gridSurcharge N lo hi)

theorem nodeCharge_symmetric (N lo hi A : ℕ) :
    TriangleSymmetric (nodeCharge N lo hi A) := by
  intro σ j
  rw [nodeCharge,nodeCharge,nodePolicy_symm]

theorem Mesh.grid_bound {N lo hi : ℕ} {a : ℝ} (m : Mesh N lo hi a)
    {C : LayerPolicy} {a₁ a₂ a₃ : ℝ} (hc : C.Valid a₁ a₂ a₃) :
    |C.gridSurcharge N lo hi| ≤ (1/a)*((1/a)*((1/a)*meshBound a)) := by
  have ha := m.apos
  have hB : 0 ≤ meshBound a := by unfold meshBound; positivity
  rw [gridSurcharge]
  refine m.sum_le Subset.rfl _ (by positivity) ?_
  intro i hi'
  refine m.sum_le (Ico_subset_Ico_right (mem_Ico.mp hi').2.le) _ (by positivity) ?_
  intro j hj
  have hj' : j < hi := (mem_Ico.mp hj).2.trans (mem_Ico.mp hi').2
  refine m.sum_le (Ico_subset_Ico_right hj'.le) _ hB ?_
  exact fun k hk => m.grid_loss_bound hc (Ico_subset_Ico_right hj'.le hk) _ _

theorem Mesh.nodeCharge_bound {N lo hi A : ℕ} {a : ℝ} (m : Mesh N lo hi a)
    (hA : 0 < A) {j : PrimeTriple} (hj : j ∈ triangleIndices A) :
    nodeCharge N lo hi A j ≤ (1/a)*((1/a)*((1/a)*meshBound a)) :=
  max_le (by have ha := m.apos; unfold meshBound; positivity)
    ((le_abs_self _).trans (m.grid_bound (nodePolicy_valid hA hj)))

def chargeSum (N lo hi A : ℕ) :=
  (∑ j ∈ allTriangleIndices A, nodeCharge N lo hi A j*trianglePolyMass A j)/6

end
end Tri.LayerPolicy

end PartSieveMeshRectangle

section PartSieveMeshBudget

open Finset Real Filter TripleSwitch
open scoped Classical

namespace Tri.LayerPolicy

noncomputable section

/-- The remaining analytic and arithmetic certificate. Both meshes can
be refined together. All scale and prime parameters have been removed. -/
def GridChargeBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ m₀ : ℕ, ∃ m N lo hi : ℕ,
    m₀ ≤ m ∧ m₀ ≤ N ∧ Mesh N lo hi (1/1000) ∧
      chargeSum N lo hi (21*m) ≤ 84/100000 + ε

private theorem fixed_seed : seedCost 30 (1/1000) ≤ 1/10^9 := by
  norm_num [seedCost,seedBound,Nat.factorial]

private theorem fixed_margin {m N : ℕ} (hm : 10^10 ≤ m) (hN : 10^10 ≤ N) :
    (2:ℝ)/10^8 + 4/((21*m:ℕ):ℝ) + 20/N < (1/10^6)/7 := by
  have hm' : (10:ℝ)^10 ≤ ((21*m:ℕ):ℝ) := by exact_mod_cast (show 10^10 ≤ 21*m by omega)
  have hN' : (10:ℝ)^10 ≤ N := by exact_mod_cast hN
  have h₁ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4) (by norm_num) hm'
  have h₂ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 20) (by norm_num) hN'
  linarith only [h₁,h₂]

private theorem scale_chargeSum (N lo hi A : ℕ) (ρ : ℝ) :
    (∑ j ∈ allTriangleIndices A,
      (nodeCharge N lo hi A j / (1-ρ))*trianglePolyMass A j)/6 =
        chargeSum N lo hi A / (1-ρ) := by
  simp_rw [div_mul_eq_mul_div]
  rw [← sum_div,chargeSum]
  ring

theorem GridChargeBound.budget (h : GridChargeBound) :
    TriangleSymmetricBudget (3200004/10^6) (46611/1000000) (10^17) := by
  have hlim := eventually_triangle_upper (a:=1/1000) (ρ:=1/10^6) (ε:=1/10^9)
    (n:=30) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨k,hk⟩ := eventually_atTop.mp hlim
  intro η hη m₀
  obtain ⟨m,N,lo,hi,hm,hN,hmesh,hsum⟩ := h (1/10^6) (by norm_num)
    (max (10^10) (max m₀ k))
  have hA : 0 < 21*m := by omega
  have hm' := fixed_margin (m:=m) (N:=N) (by omega) (by omega)
  let f : PrimeTriple → ℝ := fun j => nodeCharge N lo hi (21*m) j/(1-1/10^6)
  have hf (j : PrimeTriple) : 0 ≤ f j :=
    div_nonneg (le_max_left _ _) (by norm_num)
  have hs : TriangleSymmetric f := fun σ j => by
    dsimp [f]
    rw [nodeCharge_symmetric N lo hi (21*m) σ j]
  refine ⟨m,f,f,by omega,?_,hs,fun j _ => hf j,fun _ _ => le_rfl,?_,?_⟩
  · intro j hj
    refine ⟨hf j,hk N (by omega) lo hi hmesh _ hA j hj hm' _
      (nodePolicy_valid hA hj) _ (add_nonneg (by norm_num) (hf j)) ?_⟩
    have hm₁ : (nodePolicy (21*m) j).gridSurcharge N lo hi ≤ nodeCharge N lo hi (21*m) j :=
      le_max_right _ _
    have he : (1-1/10^6)*f j = nodeCharge N lo hi (21*m) j := mul_div_cancel₀ _ (by norm_num)
    linarith only [hm₁,fixed_seed,he]
  · intro j hj
    have h₁ := hmesh.nodeCharge_bound hA (mem_filter.mp hj).1
    norm_num [meshBound] at h₁
    dsimp only [f]
    exact (div_le_div_of_nonneg_right h₁ (by norm_num : (0:ℝ) ≤ 1-1/10^6)).trans (by norm_num)
  · dsimp only [f]
    rw [scale_chargeSum]
    have h₁ := div_le_div_of_nonneg_right hsum (by norm_num : (0:ℝ) ≤ 1-1/10^6)
    linarith only [h₁,hη]

theorem GridChargeBound.finish (h : GridChargeBound) :
    (let triple := fun (U p : ℕ) => p.Prime ∧ ∃ r s t : ℕ,
      r.Prime ∧ s.Prime ∧ t.Prime ∧ r < s ∧ s < t ∧ p+2 = r*s*t ∧ U^2 ≤ r^7 ∧ r*s^2 < U;
    let count := fun (U Y : ℕ) => (@Finset.filter ℕ (fun p => Y < p ∧ triple U p)
      (fun _ => Classical.propDecidable _) (Finset.range (U+1))).card;
    let twinC := ∏' q : ℕ, if q.Prime ∧ 2 < q then 1-1/((q:ℝ)-1)^2 else 1;
    ∀ ε : ℝ, 0 < ε → ∃ U₀ : ℕ, 2 ≤ U₀ ∧ ∀ U Y : ℕ, U₀ ≤ U → Y ≤ U →
      (count U Y : ℝ) ≤ ((3:ℝ)/20*(2*twinC)*((U-Y:ℕ):ℝ)+ε*(U:ℝ))/(Real.log (U:ℝ))^2) :=
  finish_triangle_symmetric (by norm_num) (by norm_num) h.budget

end
end Tri.LayerPolicy

end PartSieveMeshBudget

section PartSieveMeshContinuousBudget

open Filter Finset TripleSwitch
open scoped Topology Classical

namespace Tri.LayerPolicy

noncomputable section

theorem fixedCutMesh (n : ℕ) (hn : 0 < n) :
    Mesh (3000*n) (3*n) (625*n) (1/1000) := by
  have hn' : (n:ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  refine ⟨by omega,by omega,?_,?_,by norm_num⟩
  · push_cast
    field_simp
    ring
  · push_cast
    field_simp
    ring

def continuousNodeSurcharge (A : ℕ) (j : PrimeTriple) : ℝ :=
  continuousSurcharge (1/1000) (nodeExponent A j.1) (nodeExponent A j.2.1) (nodeExponent A j.2.2)

def continuousChargeSum (A : ℕ) : ℝ :=
  (∑ j ∈ allTriangleIndices A, max 0 (continuousNodeSurcharge A j)*trianglePolyMass A j)/6

def MeshLevelLimit (A : ℕ) (j : PrimeTriple) : Prop :=
  Tendsto (fun n : ℕ => (nodePolicy A j).gridSurcharge (3000*n) (3*n) (625*n)) atTop
    (𝓝 (continuousNodeSurcharge A j))

theorem continuousChargeSum_tendsto {A : ℕ}
    (hnodes : ∀ j ∈ allTriangleIndices A, MeshLevelLimit A j) :
    Tendsto (fun n : ℕ => chargeSum (3000*n) (3*n) (625*n) A) atTop
      (𝓝 (continuousChargeSum A)) := by
  unfold chargeSum continuousChargeSum
  apply Tendsto.div_const
  apply tendsto_finsetSum
  intro j hj
  unfold nodeCharge
  exact Tendsto.mul_const _ ((tendsto_const_nhds (x:=(0:ℝ))).max (hnodes j hj))

theorem GridChargeBound.of_continuous
    (hnodes : ∀ A : ℕ, ∀ j ∈ allTriangleIndices A, MeshLevelLimit A j)
    (hcont : ∀ ε : ℝ, 0 < ε → ∀ m₀ : ℕ, ∃ m : ℕ,
      m₀ ≤ m ∧ continuousChargeSum (21*m) ≤ 84/100000+ε) : GridChargeBound := by
  intro ε hε m₀
  obtain ⟨m,hm,hc⟩ := hcont (ε/2) (by linarith) m₀
  have hlim := continuousChargeSum_tendsto (hnodes (21*m))
  have hq : continuousChargeSum (21*m) < 84/100000+ε := by linarith
  have he := (tendsto_order.mp hlim).2 _ hq
  obtain ⟨n,hb⟩ := eventually_atTop.mp he
  let N := max (max m₀ n) 1
  have hN : 0 < N := zero_lt_one.trans_le (le_max_right _ _)
  have hm₀ : m₀ ≤ N := (le_max_left _ _).trans (le_max_left _ _)
  have hnN : n ≤ N := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨m,3000*N,3*N,625*N,hm,?_,fixedCutMesh N hN,(hb N hnN).le⟩
  omega

end

end Tri.LayerPolicy

end PartSieveMeshContinuousBudget

section PartPriceGridBound

open Filter Finset TripleSwitch
open scoped ENNReal Topology

namespace Tri.Price

noncomputable section

theorem stageTotal_payment {cost : ℕ} (hcost : cost ≤ 835000000000000) {n : ℕ}
    (h : (whole:ℝ≥0∞)*(∑ j ∈ range 4, stageTotal n j) ≤ (cost:ℝ≥0∞)) :
    (∑ j ∈ range 4, stageTotal n j) ≤ ENNReal.ofReal (835/1000000) := by
  have hd : (whole:ℝ≥0∞) ≠ 0 := by norm_num [whole]
  have htop : (whole:ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hb : (cost:ℝ≥0∞) ≤ (835000000000000:ℕ) := by exact_mod_cast hcost
  have h' : (∑ j ∈ range 4, stageTotal n j) ≤ (835000000000000:ℕ)/(whole:ℝ≥0∞) := by
    apply (ENNReal.le_div_iff_mul_le (.inl hd) (.inl htop)).mpr
    rw [mul_comm]
    exact h.trans hb
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_natCast whole,
    ← ENNReal.ofReal_div_of_pos (by norm_num [whole] : (0:ℝ) < whole)] at h'
  convert h' using 2; norm_num [whole]

theorem eventually_continuousChargeSum_le {cost : ℕ} (hcost : cost ≤ 835000000000000)
    (hPaid : ∀ n : ℕ, 2 ≤ n →
      (whole:ℝ≥0∞)*(∑ j ∈ range 4, stageTotal n j) ≤ (cost:ℝ≥0∞))
    {C : ℝ}
    (hStage : ∀ n : ℕ, 2 ≤ n →
      ENNReal.ofReal (Tri.LayerPolicy.continuousChargeSum n) ≤
        ENNReal.ofReal (gridMass n (fun _ => 1)) * smallTail (1/1000) +
          (∑ j ∈ range 4, stageTotal n j) + ENNReal.ofReal (C * uniformError n)) :
    ∀ᶠ n : ℕ in atTop, Tri.LayerPolicy.continuousChargeSum n ≤ 84/100000 := by
  have ht : Tendsto (fun n => C * uniformError n) atTop (𝓝 (0:ℝ)) := by
    simpa only [mul_zero] using uniformError_tendsto.const_mul C
  have he : ∀ᶠ n : ℕ in atTop, C * uniformError n ≤ 1/1000000 :=
    ht.eventually (ge_mem_nhds (by norm_num))
  filter_upwards [eventually_ge_atTop (2:ℕ),gridMass_eventually_le,he] with n hn hg he
  apply (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 84/100000)).mp
  calc
    _ ≤ ENNReal.ofReal (gridMass n (fun _ => 1)) * smallTail (1/1000) +
        (∑ j ∈ range 4, stageTotal n j) + ENNReal.ofReal (C * uniformError n) :=
      hStage n hn
    _ ≤ ENNReal.ofReal (1/8) * ENNReal.ofReal (30/1000000) +
        ENNReal.ofReal (835/1000000) + ENNReal.ofReal (1/1000000) := add_le_add (add_le_add
        (mul_le_mul' (ENNReal.ofReal_le_ofReal hg) smallTail_le) (stageTotal_payment hcost (hPaid n hn)))
        (ENNReal.ofReal_le_ofReal he)
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)

theorem gridChargeBound_of_stagePayments {cost : ℕ} (hcost : cost ≤ 835000000000000)
    (hPaid : ∀ n : ℕ, 2 ≤ n →
      (whole:ℝ≥0∞)*(∑ j ∈ range 4, stageTotal n j) ≤ (cost:ℝ≥0∞))
    {C : ℝ}
    (hStage : ∀ n : ℕ, 2 ≤ n →
      ENNReal.ofReal (Tri.LayerPolicy.continuousChargeSum n) ≤
        ENNReal.ofReal (gridMass n (fun _ => 1)) * smallTail (1/1000) +
          (∑ j ∈ range 4, stageTotal n j) + ENNReal.ofReal (C * uniformError n))
    (hnodes : ∀ n : ℕ, 0 < n → ∀ j ∈ allTriangleIndices n, Tri.LayerPolicy.MeshLevelLimit n j) :
    Tri.LayerPolicy.GridChargeBound := by
  intro ε hε m₀
  obtain ⟨n₀,h⟩ := eventually_atTop.mp (eventually_continuousChargeSum_le hcost hPaid hStage)
  let m := max m₀ (max n₀ 1)
  have hm : 0 < m := by dsimp [m]; omega
  have hm₀ : m₀ ≤ m := le_max_left _ _
  have hn₀ : n₀ ≤ 21*m := by dsimp [m]; omega
  have hlim := Tri.LayerPolicy.continuousChargeSum_tendsto (hnodes (21*m) (by omega))
  have hc : Tri.LayerPolicy.continuousChargeSum (21*m) < 84/100000 + ε :=
    (h _ hn₀).trans_lt (lt_add_of_pos_right _ hε)
  obtain ⟨a,ha⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 _ hc)
  let N := max m₀ (max a 1)
  have hN : 0 < N := by dsimp [N]; omega
  have hNN : a ≤ N := by dsimp [N]; omega
  exact ⟨m,3000*N,3*N,625*N,hm₀,by dsimp [N]; omega,
    Tri.LayerPolicy.fixedCutMesh N hN,(ha _ hNN).le⟩

theorem stageTotal_of_slabs {cost : ℕ} (hInvoice : Invoice uRows cost) (hcost : cost < whole)
    (n : ℕ) (hSlabs : ∀ r ∈ uRows, ∀ m : Mesh, 0 < m.count → 0 < m.density →
      totalCost r m < whole → SlabBounds r m (rowDensity n r)) :
    (whole:ℝ≥0∞)*(∑ j ∈ range 4, stageTotal n j) ≤ (cost:ℝ≥0∞) :=
  stageTotal_invoice hInvoice hcost n (fun _ hr => rowDensity_active n hr) hSlabs

theorem gridChargeBound_of_invoice {cost : ℕ} (hInvoice : Invoice uRows cost) (hcost : cost ≤ 835000000000000)
    (hSlabs : ∀ n : ℕ, 2 ≤ n → ∀ r ∈ uRows, ∀ m : Mesh, 0 < m.count → 0 < m.density →
      totalCost r m < whole → SlabBounds r m (rowDensity n r))
    {C : ℝ}
    (hStage : ∀ n : ℕ, 2 ≤ n →
      ENNReal.ofReal (Tri.LayerPolicy.continuousChargeSum n) ≤
        ENNReal.ofReal (gridMass n (fun _ => 1)) * smallTail (1/1000) +
          (∑ j ∈ range 4, stageTotal n j) + ENNReal.ofReal (C * uniformError n))
    (hnodes : ∀ n : ℕ, 0 < n → ∀ j ∈ allTriangleIndices n, Tri.LayerPolicy.MeshLevelLimit n j) :
    Tri.LayerPolicy.GridChargeBound := by
  have hlt : cost < whole := by unfold whole; omega
  exact gridChargeBound_of_stagePayments hcost
    (fun n hn => stageTotal_of_slabs hInvoice hlt n (hSlabs n hn)) hStage hnodes

end

end Tri.Price

end PartPriceGridBound
