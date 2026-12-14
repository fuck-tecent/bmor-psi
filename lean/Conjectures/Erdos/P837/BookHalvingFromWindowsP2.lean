import Mathlib
import Conjectures.Erdos.P837.BookHalvingFromWindowsP1

namespace ProofMesh.Node_p837_book_halving_from_windows_v1
section ProofMeshHelpers
section PMCombined0
open scoped BigOperators Topology
namespace P837BookStationarity

def leafFeasible {ι : Type*} [Fintype ι] (z : ℝ) (w : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∑ i, w i = z

noncomputable def leafOne (A B r : ℝ) : ℝ := -A*r^2+B*r^3

noncomputable def leafValue {ι : Type*} [Fintype ι] (A B : ℝ) (w : ι → ℝ) : ℝ :=
  ∑ i, leafOne A B (w i)

theorem leafCompact {ι : Type*} [Fintype ι] (z : ℝ) :
    IsCompact {w : ι → ℝ | leafFeasible z w} := by
  have hc : IsClosed {w : ι → ℝ | leafFeasible z w} := by
    have h1 : IsClosed {w : ι → ℝ | ∀ i, 0 ≤ w i} := by
      have he : {w : ι → ℝ | ∀ i, 0 ≤ w i} = ⋂ i, {w : ι → ℝ | 0 ≤ w i} := by
        ext w
        simp
      rw [he]
      exact isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))
    have h2 : IsClosed {w : ι → ℝ | ∑ i, w i = z} := isClosed_eq (by fun_prop) continuous_const
    exact h1.inter h2
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : ι → ℝ)) (b := fun _ => z)) hc ?_
  intro w hw
  change leafFeasible z w at hw
  refine ⟨hw.1,?_⟩
  intro i
  change w i ≤ z
  rw [← hw.2]
  exact Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)

theorem leafMax {ι : Type*} [Fintype ι] (A B z : ℝ) {w : ι → ℝ} (hw : leafFeasible z w) :
    ∃ u : ι → ℝ, leafFeasible z u ∧ ∀ v : ι → ℝ, leafFeasible z v → leafValue A B v ≤ leafValue A B u := by
  have hc : Continuous (fun u : ι → ℝ => leafValue A B u) := by
    unfold leafValue leafOne
    fun_prop
  obtain ⟨u,hu,hm⟩ := (leafCompact (ι:=ι) z).exists_isMaxOn ⟨w,hw⟩ hc.continuousOn
  exact ⟨u,hu,fun v hv => hm (show v ∈ {v : ι → ℝ | leafFeasible z v} from hv)⟩

theorem sum_one_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (i : ι) (r : ℝ) :
    (∑ j, Function.update w i r j) = (∑ j,w j)-w i+r := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ i),Finset.sdiff_singleton_eq_erase]
  have hh := Finset.sum_erase_add Finset.univ w (Finset.mem_univ i)
  linarith

theorem leaf_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : ℝ) (w : ι → ℝ) (i : ι) (r : ℝ) :
    leafValue A B (Function.update w i r) =
      leafValue A B w-leafOne A B (w i)+leafOne A B r := by
  unfold leafValue
  have h : (fun j => leafOne A B (Function.update w i r j)) =
      Function.update (fun j => leafOne A B (w j)) i (leafOne A B r) := by
    funext j
    by_cases hj : j=i <;> simp [hj,Function.update_of_ne]
  rw [h,sum_one_update]

noncomputable def leafSupport {ι : Type*} [Fintype ι] (w : ι → ℝ) : Finset ι :=
  Finset.univ.filter (fun i => 0 < w i)

theorem pair_conserve {ι : Type*} [Fintype ι] [DecidableEq ι] {z : ℝ}
    {w : ι → ℝ} (hw : leafFeasible z w) {i j : ι} (hij : i≠j)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r+s=w i+w j) :
    leafFeasible z (Function.update (Function.update w i r) j s) := by
  constructor
  · intro x
    by_cases hxj : x=j
    · simpa [hxj] using hs
    · by_cases hxi : x=i
      · subst x
        simpa [Function.update_of_ne,hij] using hr
      · simpa [Function.update_of_ne,hxj,hxi] using hw.1 x
  · rw [sum_one_update,sum_one_update,Function.update_of_ne hij.symm,hw.2]
    linarith

theorem pair_value {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : ℝ)
    (w : ι → ℝ) {i j : ι} (hij : i ≠ j) {r s : ℝ}
    (hrs : r+s=w i+w j) :
    leafValue A B (Function.update (Function.update w i r) j s) - leafValue A B w =
      (2*A-3*B*(w i+w j))*(r*s-w i*w j) := by
  rw [leaf_update,leaf_update,Function.update_of_ne hij.symm]
  unfold leafOne
  have hs : s = w i+w j-r := by linarith
  rw [hs]
  ring

theorem merge_support {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℝ)
    {i j : ι} (hij : i≠j) (hi : 0 < w i) (hj : 0 < w j) :
    leafSupport (Function.update (Function.update w i (w i+w j)) j 0) =
      (leafSupport w).erase j := by
  ext x
  by_cases hxj : x=j
  · simp [leafSupport,hxj]
  · by_cases hxi : x=i
    · subst x
      simp [leafSupport,Function.update_of_ne,hij,hi,add_pos hi hj]
    · simp [leafSupport,Function.update_of_ne,hxj,hxi]

theorem leaf_has_uniform_support_max {ι : Type*} [Fintype ι]
    (A B z : ℝ) {w : ι → ℝ} (hw : leafFeasible z w) :
    ∃ u : ι → ℝ, leafFeasible z u ∧ (∀ v : ι → ℝ, leafFeasible z v → leafValue A B v ≤ leafValue A B u) ∧
      ∀ i j, 0 < u i → 0 < u j → u i = u j := by
  classical
  obtain ⟨v,hv,hmax⟩ := leafMax A B z hw
  let F (n : ℕ) := ∃ u : ι → ℝ, leafFeasible z u ∧ leafValue A B u = leafValue A B v ∧ (leafSupport u).card=n
  have hF : ∃ n,F n := ⟨_,v,hv,rfl,rfl⟩
  obtain ⟨u,hu,huv,hcard⟩ := Nat.find_spec hF
  have hmaxu (y : ι → ℝ) (hy : leafFeasible z y) : leafValue A B y ≤ leafValue A B u :=
    (hmax y hy).trans_eq huv.symm
  refine ⟨u,hu,hmaxu,?_⟩
  intro i j hi hj
  by_contra! hne
  have hij : i ≠ j := fun h => hne (congrArg u h)
  let b := (u i+u j)/2
  let c := 2*A-3*B*(u i+u j)
  have hpos : 0 < b := by dsimp [b]; positivity
  have hb : b+b=u i+u j := by dsimp [b]; ring
  have hprod : u i*u j < b*b := by
    dsimp [b]
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
  have hc0 : c ≤ 0 := by
    by_contra! hc
    have hh := pair_value A B u hij hb
    have hm := hmaxu _ (pair_conserve hu hij hpos.le hpos.le hb)
    exact not_lt_of_ge (sub_nonpos.mpr hm) (hh.symm ▸ mul_pos hc (sub_pos.mpr hprod))
  let m := Function.update (Function.update u i (u i+u j)) j 0
  have hmass : u i+u j+0=u i+u j := by simp
  have hmf : leafFeasible z m := pair_conserve hu hij (by positivity) le_rfl hmass
  have hmv : leafValue A B m = leafValue A B u := by
    have hh := pair_value A B u hij hmass
    have hm := hmaxu m hmf
    have hp : c*((u i+u j)*0-u i*u j) ≥ 0 := by
      apply mul_nonneg_of_nonpos_of_nonpos hc0
      simpa using neg_nonpos.mpr (mul_nonneg hi.le hj.le)
    exact le_antisymm hm (sub_nonneg.mp (hh.symm ▸ hp))
  have hfind : Nat.find hF ≤ (leafSupport m).card :=
    Nat.find_min' hF ⟨m,hmf,hmv.trans huv,rfl⟩
  have hlt : (leafSupport m).card < (leafSupport u).card := by
    rw [merge_support u hij hi hj]
    exact Finset.card_erase_lt_of_mem (by simp [leafSupport,hj])
  omega

end P837BookStationarity
open scoped BigOperators
namespace P837BookStationarity

theorem leaf_endpoint_scalar {A B z l t : ℝ} (hB : 0 ≤ B) (hz : 0 ≤ z)
    (hlt : l ≤ t) (ht1 : t ≤ 1) :
    -A*z^2*t+B*z^3*t^2 ≤ max (-A*z^2+B*z^3) (-A*z^2*l+B*z^3*l^2) := by
  let C := B*z^3
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let D := C*(1+l)-A*z^2
  have hsec : -A*z^2*t+B*z^3*t^2 ≤ D*t-C*l := by
    have hh := mul_nonneg (sub_nonneg.mpr hlt) (sub_nonneg.mpr ht1)
    have hm := mul_nonneg hC hh
    dsimp [C,D] at *
    nlinarith
  by_cases hD : 0 ≤ D
  · have h := mul_le_mul_of_nonneg_left ht1 hD
    apply le_max_of_le_left
    dsimp [D,C] at hsec h
    linarith
  · have h := mul_le_mul_of_nonpos_left hlt (le_of_not_ge hD)
    apply le_max_of_le_right
    dsimp [D,C] at hsec h
    linarith

theorem leaf_bound_endpoints {ι : Type*} [Fintype ι] (A B z : ℝ)
    (hB : 0 ≤ B) (hz : 0 < z) {w : ι → ℝ} (hw : leafFeasible z w) :
    leafValue A B w ≤ max (-A*z^2+B*z^3)
      (-A*z^2*(Fintype.card ι : ℝ)⁻¹+B*z^3*((Fintype.card ι : ℝ)⁻¹)^2) := by
  classical
  obtain ⟨u,hu,hm,he⟩ := leaf_has_uniform_support_max A B z hw
  let S := leafSupport u
  have hp (i : ι) (hi : i ∈ S) : 0 < u i := (Finset.mem_filter.mp hi).2
  have hz0 (i : ι) (hi : i ∉ S) : u i = 0 :=
    le_antisymm (le_of_not_gt (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩))) (hu.1 i)
  have hS : S.Nonempty := by
    by_contra h
    have hzero : ∀ i, u i = 0 := fun i => hz0 i (fun hi => h ⟨i,hi⟩)
    have hh := hu.2
    simp [hzero] at hh
    linarith
  have hcS : 0 < S.card := Finset.card_pos.mpr hS
  obtain ⟨i,hi⟩ := hS
  have hpos (j : ι) (hj : j ∈ S) : u j = u i := he j i (hp j hj) (hp i hi)
  have hs : (∑ j ∈ S,u j) = z := by
    rw [Finset.sum_subset (Finset.subset_univ S) (fun j _ hj => hz0 j hj)]
    exact hu.2
  rw [Finset.sum_congr rfl hpos,Finset.sum_const,nsmul_eq_mul] at hs
  have hSz : (0:ℝ) < S.card := by exact_mod_cast hcS
  have hval : u i = z/(S.card:ℝ) := by
    apply (eq_div_iff hSz.ne').2
    linarith [mul_comm (u i) (S.card:ℝ)]
  have hSform : leafValue A B u = -A*z^2*(S.card:ℝ)⁻¹+B*z^3*((S.card:ℝ)⁻¹)^2 := by
    unfold leafValue
    have hsum : (∑ j ∈ S, leafOne A B (u j)) = ∑ j, leafOne A B (u j) :=
       Finset.sum_subset (Finset.subset_univ S) (fun j _ hj => by simp [hz0 j hj,leafOne])
    rw [← hsum]
    rw [Finset.sum_congr rfl (fun j hj => by rw [hpos j hj,hval]),
      Finset.sum_const,nsmul_eq_mul]
    unfold leafOne
    simp only [div_eq_mul_inv]
    rw [← mul_one (-A*z^2*(S.card:ℝ)⁻¹+B*z^3*((S.card:ℝ)⁻¹)^2), ← mul_inv_cancel₀ hSz.ne']
    ring
  have hSle : (S.card : ℝ) ≤ Fintype.card ι := by exact_mod_cast Finset.card_le_univ S
  have hS1 : (1:ℝ) ≤ S.card := by exact_mod_cast (show 1 ≤ S.card by exact hcS)
  have hleft : ((Fintype.card ι:ℝ)⁻¹) ≤ (S.card:ℝ)⁻¹ := inv_anti₀ hSz hSle
  have hright : (S.card:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hS1
  calc
    leafValue A B w ≤ leafValue A B u := hm w hw
    _ = _ := hSform
    _ ≤ _ := leaf_endpoint_scalar hB hz.le hleft hright

end P837BookStationarity

namespace P837BookStationarity

theorem mass_relative_to_max {ι : Type*} [Fintype ι]
    {w β : ι → ℝ} {z H B : ℝ} {m : ι}
    (hw : leafFeasible z w) (hz : 0 < z) (hH : 0 < H)
    (hβ : ∀ i, 0 ≤ β i ∧ β i ≤ B) (hsmall : B*z < H)
    (hmax : ∀ i, w i ≤ w m)
    (hstat : ∀ i, H*w i-β i*(w i)^2 = H*w m-β m*(w m)^2)
    (hD : 2 ≤ Fintype.card ι) :
    0 < w m ∧ w m < z/((Fintype.card ι : ℝ)-1) ∧
    ∀ i, w m*(1-(B/H)*w m) ≤ w i := by
  classical
  let Y := w m
  let K := B/H
  let D : ℝ := Fintype.card ι
  have hD' : 2 ≤ D := by dsimp [D]; exact_mod_cast hD
  have hDm : 0 < D-1 := by linarith
  have hYz : Y ≤ z := by
    rw [← hw.2]
    exact Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ m)
  have hY : 0 < Y := by
    by_contra! hh
    have hz' : z ≤ 0 := by
      rw [← hw.2]
      exact Finset.sum_nonpos (fun i _ => (hmax i).trans hh)
    linarith
  have hlow (i : ι) : Y*(1-K*Y) ≤ w i := by
    have hm := mul_le_mul_of_nonneg_right (hβ m).2 (sq_nonneg Y)
    have hi := mul_nonneg (hβ i).1 (sq_nonneg (w i))
    have hx := hstat i
    change H*w i-β i*(w i)^2 = H*Y-β m*Y^2 at hx
    have hk : K*H = B := div_mul_cancel₀ B hH.ne'
    apply (mul_le_mul_iff_right₀ hH).mp
    calc
      H*(Y*(1-K*Y)) = H*Y-(K*H)*Y^2 := by ring
      _ ≤ H*w i := by rw [hk]; linarith
  have hmass : Y+(D-1)*(Y*(1-K*Y)) ≤ z := by
    have hsum := Finset.sum_le_sum (s := Finset.univ.erase m)
      (fun i _ => hlow i)
    have hpart := Finset.sum_erase_add Finset.univ w (Finset.mem_univ m)
    rw [hw.2] at hpart
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ m),
      Finset.card_univ,Nat.cast_sub (by omega : 1 ≤ Fintype.card ι), Nat.cast_one] at hsum
    change (D-1)*(Y*(1-K*Y)) ≤ _ at hsum
    change _ + Y = z at hpart
    linarith
  have hkz : K*z < 1 := by
    dsimp [K]
    rw [div_mul_eq_mul_div]
    exact (div_lt_one hH).mpr hsmall
  refine ⟨hY, ?_, hlow⟩
  by_contra! hnot
  have hYlow : z ≤ Y*(D-1) := (div_le_iff₀ hDm).mp hnot
  have hinv : z⁻¹*z = 1 := inv_mul_cancel₀ hz.ne'
  have hk' : K < z⁻¹ := by
    apply (mul_lt_mul_iff_right₀ hz).mp
    simpa only [mul_comm z K,mul_comm z (z⁻¹),hinv] using hkz
  have hprod := mul_nonneg (sub_nonneg.mpr hYz) (sub_nonneg.mpr hYlow)
  have hfac := mul_nonneg (inv_nonneg.mpr hz.le) hprod
  have hf : z⁻¹*((z-Y)*(Y*(D-1)-z)) = D*Y-(D-1)*z⁻¹*Y^2-z := by
    calc
      _ = (z⁻¹*z)*Y*(D-1)-(z⁻¹*z)*z+(z⁻¹*z)*Y-(D-1)*z⁻¹*Y^2 := by ring
      _ = _ := by rw [hinv]; ring
  have hsec : z ≤ D*Y-(D-1)*z⁻¹*Y^2 := by rw [hf] at hfac; linarith
  have hlt := mul_lt_mul_of_pos_right hk' (mul_pos hDm (sq_pos_of_pos hY))
  have hstrict : D*Y-(D-1)*z⁻¹*Y^2 < Y+(D-1)*(Y*(1-K*Y)) := by nlinarith
  exact (not_lt_of_ge hmass) (hsec.trans_lt hstrict)

end P837BookStationarity

open scoped BigOperators
namespace P837BookStationarity

theorem star37_testOutside {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (h : a ≤ 1/4 ∨ 1/2 ≤ a) :
    (8/27:ℝ)*a^3+(108/37)*a*(1-a)^2+4/(9*37^2)*(1-a)^3 ≤ 4/9 := by
  have hfcone : (108/37:ℝ)*a*(1-a)^2 ≤ 3*a*(1-a)^2 := by
    have hh := mul_nonneg ha (sq_nonneg (1-a))
    nlinarith only [hh]
  have hfleaf : (4/(9*37^2):ℝ)*(1-a)^3 ≤ 4/(9*37^2) := by
    have hh := pow_le_pow_left₀ (sub_nonneg.mpr ha1) (show 1-a ≤ 1 by linarith) (3:ℕ)
    have := mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 4/(9*37^2))
    simpa using this
  rcases h with h|h
  · have hfa : (8/27:ℝ)*a^3 ≤ 1/216 := by
      have hh := pow_le_pow_left₀ ha h (3:ℕ)
      norm_num at hh
      linarith
    have hcone : 3*a*(1-a)^2 ≤ (27/64:ℝ) := by
      have hh := mul_nonneg (sub_nonneg.mpr h)
        (show 0 ≤ 3*a^2-(21/4)*a+27/16 by nlinarith only [h,sq_nonneg a])
      nlinarith only [hh]
    linarith
  · have hc : 0 ≤ -356*a^2+470*a-89 := by
      have hh := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ha1)
      nlinarith only [hh,ha1]
    have hh := mul_nonneg (show 0 ≤ 2*a-1 by linarith) hc
    have hcone : (8/27:ℝ)*a^3+3*a*(1-a)^2 ≤ 89/216 := by nlinarith only [hh]
    linarith

end P837BookStationarity

namespace P837BookStationarity
open P837BookTaylor

theorem book_a_small_scalar {a x : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/5) (hx : 0 ≤ x) :
    3*a*(1-a)^2+6*(1-2*a)*x^2-(100/9)*x^3 < (4/9:ℝ) := by
  let g (t : ℝ) := 3*t*(1-t)^2+(162/625)*(1-2*t)^3
  have hgap : 0 ≤ g a - (3*a*(1-a)^2+6*(1-2*a)*x^2-(100/9)*x^3) := by
    have hh : (100/9:ℝ)*(x-(9/25)*(1-2*a))^2*(x+(9/50)*(1-2*a)) ≥ 0 := by
      apply mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      linarith
    convert hh using 1
    dsimp [g]
    ring
  have hg : g a ≤ g (1/5) := by
    have hh := mul_nonneg (sub_nonneg.mpr ha')
      (show 0 ≤ 579*(a^2+a/5+1/25)-1806*(a+1/5)+903 by
        nlinarith only [sq_nonneg a,ha,ha'])
    have hid : 625*(g (1/5)-g a) =
        (1/5-a)*(579*(a^2+a/5+1/25)-1806*(a+1/5)+903) := by
      dsimp [g]
      ring
    linarith
  have hf : g (1/5) < 4/9 := by norm_num [g]
  linarith

end P837BookStationarity

open Filter
open scoped BigOperators Topology
namespace P837BookStationarity

noncomputable def leafVarValue {ι : Type*} [Fintype ι] (A : ℝ) (β w : ι → ℝ) : ℝ :=
  ∑ i, leafOne A (β i) (w i)

theorem leafVar_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℝ) (β w : ι → ℝ) (i : ι) (r : ℝ) :
    leafVarValue A β (Function.update w i r) =
      leafVarValue A β w-leafOne A (β i) (w i)+leafOne A (β i) r := by
  unfold leafVarValue
  have h : (fun j => leafOne A (β j) (Function.update w i r j)) =
      Function.update (fun j => leafOne A (β j) (w j)) i (leafOne A (β i) r) := by
    funext j
    by_cases hj : j=i <;> simp [hj,Function.update_of_ne]
  rw [h,sum_one_update]

theorem pairSlope_nonpos {ι : Type*} [Fintype ι]
    {z A : ℝ} {β w : ι → ℝ} (hw : leafFeasible z w)
    (hmax : ∀ v, leafFeasible z v → leafVarValue A β v ≤ leafVarValue A β w)
    {i j : ι} (hij : i ≠ j) (hj : 0 < w j) :
    -2*A*w i+3*β i*(w i)^2 - (-2*A*w j+3*β j*(w j)^2) ≤ 0 := by
  classical
  let f (t : ℝ) := leafOne A (β i) (w i+t) + leafOne A (β j) (w j-t)
  have hm : IsLocalMaxOn f (Set.Ici (0:ℝ)) 0 := by
    have hsmall : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), t < w j := Iio_mem_nhds hj
    filter_upwards [hsmall.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin (s:=Set.Ici (0:ℝ)) (a:=0)]
      with t ht h0
    have h0' : 0 ≤ t := h0
    have h := hmax _
      (pair_conserve hw hij (show 0 ≤ w i+t by linarith [hw.1 i])
        (sub_nonneg.mpr ht.le) (by ring : (w i+t)+(w j-t)=w i+w j))
    rw [leafVar_update,leafVar_update,Function.update_of_ne hij.symm] at h
    change leafOne A (β i) (w i+t)+leafOne A (β j) (w j-t) ≤
      leafOne A (β i) (w i+0)+leafOne A (β j) (w j-0)
    simp only [add_zero,sub_zero]
    linarith
  have h1 : HasDerivAt (fun t : ℝ => w i+t) 1 0 := (hasDerivAt_id 0).const_add _
  have h2 : HasDerivAt (fun t : ℝ => w j-t) (-1) 0 := (hasDerivAt_id 0).const_sub _
  have hf : HasDerivAt f
      (-2*A*w i+3*β i*(w i)^2 - (-2*A*w j+3*β j*(w j)^2)) 0 := by
    unfold f leafOne
    convert (((h1.fun_pow 2).const_mul (-A)).add ((h1.fun_pow 3).const_mul (β i))).add
      (((h2.fun_pow 2).const_mul (-A)).add ((h2.fun_pow 3).const_mul (β j))) using 1
    simp only [add_zero,sub_zero,Nat.cast_ofNat]
    ring
  have hc : (1 : ℝ) ∈ posTangentConeAt (Set.Ici (0 : ℝ)) 0 := by
    rw [one_mem_posTangentConeAt_iff_frequently]
    have he : ∀ᶠ t : ℝ in 𝓝[Set.Ioi (0:ℝ)] 0, t ∈ Set.Ioi (0:ℝ) := self_mem_nhdsWithin
    exact he.frequently.mono (fun t ht => Set.mem_Ici.mpr (Set.mem_Ioi.mp ht).le)
  simpa using hm.hasFDerivWithinAt_nonpos hf.hasFDerivAt.hasFDerivWithinAt hc

theorem leaf_positive_stationary {ι : Type*} [Fintype ι]
    {z A B : ℝ} {β w : ι → ℝ} (hw : leafFeasible z w) (hz : 0 < z)
    (hβ : ∀ i, 0 ≤ β i ∧ β i ≤ B) (hsmall : 3*B*z < 2*A)
    (hmax : ∀ v, leafFeasible z v → leafVarValue A β v ≤ leafVarValue A β w) :
    (∀ i, 0 < w i) ∧
    ∀ i j, 2*A*w i-3*β i*(w i)^2 = 2*A*w j-3*β j*(w j)^2 := by
  classical
  have hpos : ∀ i, 0 < w i := by
    intro i
    by_contra! hh
    have hi : w i = 0 := le_antisymm hh (hw.1 i)
    obtain ⟨j,hj⟩ : ∃ j, 0 < w j := by
      by_contra! hn
      have hz' : z ≤ 0 := by rw [← hw.2]; exact Finset.sum_nonpos (fun i _ => hn i)
      linarith
    have hij : i ≠ j := fun h => by subst j; linarith
    have h := pairSlope_nonpos hw hmax hij hj
    rw [hi] at h
    ring_nf at h
    have hle : w j ≤ z := by
      rw [← hw.2]
      exact Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ j)
    have hB : 0 ≤ B := (hβ j).1.trans (hβ j).2
    have h' : 3 * β j * w j < 2*A := by
      calc
        _ ≤ 3*B*w j := by gcongr; exact (hβ j).2
        _ ≤ 3*B*z := by gcongr
        _ < _ := hsmall
    have hbad := mul_lt_mul_of_pos_right h' hj
    nlinarith only [h,hbad]
  refine ⟨hpos,?_⟩
  intro i j
  by_cases h : i=j
  · simpa [h]
  · have h1 := pairSlope_nonpos hw hmax h (hpos j)
    have h2 := pairSlope_nonpos hw hmax (Ne.symm h) (hpos i)
    linarith

end P837BookStationarity
open scoped BigOperators
namespace P837BookStationarity
open P837BookTaylor

noncomputable def fullBook {ι : Type*} [Fintype ι]
    (q₁ q₂ a u v z : ℝ) (y : ι → ℝ) : ℝ :=
  3*a*((1-a)^2-u^2-v^2)+6*u*v*z+q₁*u^3+q₂*v^3+leafValue (3*a) (4/9) y

theorem fullBook_le_max_reduced {ι : Type*} [Fintype ι]
    {q₁ q₂ a u v z : ℝ} {y : ι → ℝ} (hy : leafFeasible z y) (hz : 0 ≤ z) :
    fullBook q₁ q₂ a u v z y ≤
      max (body 1 q₁ q₂ a u v z) (body (Fintype.card ι : ℝ)⁻¹ q₁ q₂ a u v z) := by
  rcases hz.eq_or_lt with hz0|hzpos
  · have hy0 (i : ι) : y i = 0 := by
      refine le_antisymm ((Finset.single_le_sum (fun j _ => hy.1 j) (Finset.mem_univ i)).trans_eq
        (hy.2.trans hz0.symm)) (hy.1 i)
    apply le_max_of_le_left
    simp [fullBook,body,leafValue,leafOne,hy0,←hz0]
  · have hh := leaf_bound_endpoints (3*a) (4/9) z (by norm_num) hzpos hy
    rcases le_total (- (3*a)*z^2+(4/9)*z^3)
      (-(3*a)*z^2*(Fintype.card ι:ℝ)⁻¹+(4/9)*z^3*((Fintype.card ι:ℝ)⁻¹)^2) with h|h
    · rw [max_eq_right h] at hh
      apply le_max_of_le_right
      unfold fullBook body
      linarith
    · rw [max_eq_left h] at hh
      apply le_max_of_le_left
      unfold fullBook body
      linarith

theorem fullBook_le_of_chart_bound {ι : Type*} [Fintype ι]
    {q₁ q₂ a u v z M : ℝ} {y : ι → ℝ}
    (hq₁ : q₁ ≤ 4/9) (hq₂ : q₂ ≤ 4/9) (ha : 0 ≤ a) (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : 0 ≤ z)
    (hm : a+u+v+z=1) (hy : leafFeasible z y) (hM : (4/9:ℝ) ≤ M)
    (H : ∀ a s d, feasible a s d → P (Fintype.card ι:ℝ)⁻¹ q₁ q₂ a s d ≤ M) :
    fullBook q₁ q₂ a u v z y ≤ M := by
  refine (fullBook_le_max_reduced hy hz).trans (max_le (le_trans
    (body_concentrated_bound hq₁ hq₂ ha hu hv hz hm) hM) ?_)
  have hh := H a (u+v) (u-v) ⟨ha,by linarith,by linarith,by linarith⟩
  rw [p_eq_body] at hh
  have hu' : ((u+v)+(u-v))/2=u := by ring
  have hv' : ((u+v)-(u-v))/2=v := by ring
  have hz' : 1-a-(u+v)=z := by linarith
  simpa only [hu',hv',hz'] using hh

end P837BookStationarity
namespace P837BookStationarity
open P837BookTaylor

theorem certified_full_book_upper {ι : Type*} [Fintype ι] [Nonempty ι]
    {q₁ q₂ a₀ s₀ d₀ : ℝ}
    (hq₁ : q₁ ≤ 4/9) (hq₂ : q₂ ≤ 4/9)
    (hf : feasible a₀ s₀ d₀)
    (hval : (4/9:ℝ) < P (Fintype.card ι:ℝ)⁻¹ q₁ q₂ a₀ s₀ d₀)
    (hH : ∀ u v w, quad (Fintype.card ι:ℝ)⁻¹ q₁ q₂ a₀ s₀ d₀ u v w ≤
      -(u^2+v^2+w^2)/3) :
    ∀ a u v z : ℝ, ∀ y : ι → ℝ, 0 ≤ a → 0 ≤ u → 0 ≤ v → 0 ≤ z →
      a+u+v+z=1 → leafFeasible z y →
      fullBook q₁ q₂ a u v z y ≤
        (let g := grad (Fintype.card ι:ℝ)⁻¹ q₁ q₂ a₀ s₀ d₀
         P (Fintype.card ι:ℝ)⁻¹ q₁ q₂ a₀ s₀ d₀+g.1^2+g.2.1^2+g.2.2^2) := by
  have hcard : (1:ℝ) ≤ Fintype.card ι := by
    exact_mod_cast (show 1 ≤ Fintype.card ι from Fintype.card_pos)
  have hρ0 : 0 ≤ (Fintype.card ι:ℝ)⁻¹ := by positivity
  have hρ1 : (Fintype.card ι:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hcard
  obtain ⟨X,hL,hU,hchart⟩ := chart_certified_bounds _ _ _ _ _ _ hρ0 hρ1 hq₁ hq₂ hf hval hH
  intro a u v z y ha hu hv hz hm hy
  exact (fullBook_le_of_chart_bound hq₁ hq₂ ha hu hv hz hm hy (hval.le.trans hL) hchart).trans hU

end P837BookStationarity

namespace P837BookStationarity

theorem leaf_bounded_ratio {ι : Type*} [Fintype ι]
    {z A B : ℝ} {β w : ι → ℝ} (hw : leafFeasible z w) (hz : 0 < z) (hB : 0 < B)
    (hβ : ∀ i, 0 ≤ β i ∧ β i ≤ B) (hsmall : 3*B*z < 2*A)
    (hmax : ∀ v, leafFeasible z v → leafVarValue A β v ≤ leafVarValue A β w)
    (hD : 2 ≤ Fintype.card ι) :
    ∃ m : ι, let D := (Fintype.card ι:ℝ); let K := B/(2*A/3)
      w m < z/(D-1) ∧ ∀ i, w i ≤ w m ∧
      w m*(1-K*(z/(D-1))) < w i ∧
      (z/D)*(1-K*(z/(D-1))) < w i := by
  classical
  have hne : Finset.Nonempty (Finset.univ : Finset ι) :=
    Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
  obtain ⟨m,hm,hmm⟩ := Finset.exists_max_image Finset.univ w hne
  have hdom (i : ι) : w i ≤ w m := hmm i (Finset.mem_univ i)
  have hD' : 0 < (Fintype.card ι:ℝ)-1 := by
    have h₂ : (2:ℝ) ≤ Fintype.card ι := by exact_mod_cast hD
    linarith
  have hD0 : 0 < (Fintype.card ι:ℝ) := by linarith
  have hA : 0 < 2*A/3 := by nlinarith only [mul_pos hB hz,hsmall]
  have hs := (leaf_positive_stationary hw hz hβ hsmall hmax).2
  have hstat (i : ι) : (2*A/3)*w i-β i*(w i)^2 = (2*A/3)*w m-β m*(w m)^2 := by
    linarith only [hs i m]
  obtain ⟨hpos,hupper,hlower⟩ := mass_relative_to_max hw hz hA hβ
    (by linarith only [hsmall]) hdom hstat hD
  have hmean : z/(Fintype.card ι:ℝ) ≤ w m := by
    apply (div_le_iff₀ hD0).2
    rw [← hw.2]
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hdom i)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm] at h
    exact h
  let K := B/(2*A/3)
  have hK : 0 < K := div_pos hB hA
  have hkz : K*z < 1 := by
    dsimp [K]
    rw [div_mul_eq_mul_div]
    exact (div_lt_one hA).mpr (by linarith only [hsmall])
  have hD1 : (1:ℝ) ≤ (Fintype.card ι:ℝ)-1 := by
    have h₂ : (2:ℝ) ≤ Fintype.card ι := by exact_mod_cast hD
    linarith
  have hdiv : z/((Fintype.card ι:ℝ)-1) ≤ z := div_le_self hz.le hD1
  have hcoef : 0 ≤ 1-K*(z/((Fintype.card ι:ℝ)-1)) := by
    have h := mul_le_mul_of_nonneg_left hdiv hK.le
    linarith
  have hg : 1-K*(z/((Fintype.card ι:ℝ)-1)) < 1-K*w m := by
    have h := mul_lt_mul_of_pos_left hupper hK
    linarith
  refine ⟨m,hupper,?_⟩
  intro i
  have hh : w m*(1-K*(z/((Fintype.card ι:ℝ)-1))) < w i :=
    (mul_lt_mul_of_pos_left hg hpos).trans_le (hlower i)
  exact ⟨hdom i,hh,(mul_le_mul_of_nonneg_right hmean hcoef).trans_lt hh⟩

end P837BookStationarity

namespace P837BookStationarity

theorem body_endpoints_in_rho {ρ a u v z q₁ q₂ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hz : 0 ≤ z) :
    body ρ q₁ q₂ a u v z ≤ max (body 1 q₁ q₂ a u v z) (body 0 q₁ q₂ a u v z) := by
  have h := leaf_endpoint_scalar (A:=3*a) (B:=(4/9:ℝ)) (z:=z) (l:=0) (t:=ρ)
    (by norm_num) hz hρ0 hρ1
  rcases le_total (-(3*a)*z^2+(4/9)*z^3)
      (-(3*a)*z^2*0+(4/9)*z^3*0^2) with h'|h'
  · rw [max_eq_right h'] at h
    apply le_max_of_le_right
    unfold body
    linarith
  · rw [max_eq_left h'] at h
    apply le_max_of_le_left
    unfold body
    linarith

theorem body_zero_small_apex {a u v z : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1/5) (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : 0 ≤ z)
    (hm : a+u+v+z=1) : body 0 (4/9) (4/9) a u v z ≤ 4/9 := by
  let s := u+v
  let C := 6*(a+z)-(4/3)*s
  have hh (t w : ℝ) (hs : t+w = s) :
      body 0 (4/9) (4/9) a t w z = body 0 (4/9) (4/9) a s 0 z + C*t*w := by
    have ht : w=s-t := by linarith
    rw [ht]
    unfold C body
    ring
  have hno : body 0 (4/9) (4/9) a s 0 z ≤ 4/9 := by
    have hs : 0 ≤ s := add_nonneg hu hv
    have h₁ : s^2 ≤ (1-a)^2 := by
      apply pow_le_pow_left₀ hs
      dsimp [s]; linarith
    have h₂ : s ≤ 1-a := by dsimp [s]; linarith
    have hmix : s^3 ≤ (1-a)*s^2 := by
      have h := mul_le_mul_of_nonneg_right h₂ (sq_nonneg s)
      nlinarith only [h]
    have ht : 3*a*((1-a)^2-s^2)+(4/9)*((1-a)*s^2) ≤
        max (3*a*(1-a)^2) ((4/9)*(1-a)^3) := by
      let d := (4/9)*(1-a)-3*a
      have he : 3*a*((1-a)^2-s^2)+(4/9)*((1-a)*s^2) =
          3*a*(1-a)^2+d*s^2 := by dsimp [d]; ring
      rw [he]
      by_cases hd : 0 ≤ d
      · have h := mul_le_mul_of_nonneg_left h₁ hd
        apply le_max_of_le_right
        dsimp [d] at h ⊢
        linarith
      · have h := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hd) (sq_nonneg s)
        apply le_max_of_le_left
        linarith
    have hmax : max (3*a*(1-a)^2) ((4/9)*(1-a)^3) ≤ 4/9 := by
      apply max_le
      · have h := mul_nonneg (sub_nonneg.mpr (show a ≤ 4/3 by linarith)) (sq_nonneg (1-a))
        have hgap := mul_nonneg ha (sq_nonneg (a-1/3))
        have hroot : (4/9:ℝ)-3*a*(1-a)^2 = (4/3-a)*(3*(a-1/3)^2) := by ring
        have h := mul_nonneg (sub_nonneg.mpr (show a ≤ 4/3 by linarith))
          (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (sq_nonneg (a-1/3)))
        linarith
      · have h := pow_le_pow_left₀ (show 0 ≤ 1-a by linarith) (show 1-a ≤ 1 by linarith) (3:ℕ)
        norm_num at h
        linarith
    unfold body
    have hlast := ht.trans hmax
    linarith
  by_cases hC : 0 ≤ C
  · have hprod : u*v ≤ (s/2)*(s/2) := by dsimp [s]; nlinarith only [sq_nonneg (u-v)]
    have hmul := mul_le_mul_of_nonneg_right hprod hC
    have hEq : body 0 (4/9) (4/9) a (s/2) (s/2) z =
        3*a*(1-a)^2+6*(1-2*a)*(s/2)^2-(100/9)*(s/2)^3 := by
      have hz' : z=1-a-s := by dsimp [s]; linarith
      rw [hz']
      unfold body
      ring
    have htest := book_a_small_scalar ha ha' (show 0 ≤ s/2 by dsimp [s]; linarith)
    have hUpper : body 0 (4/9) (4/9) a u v z ≤
        body 0 (4/9) (4/9) a (s/2) (s/2) z := by
      rw [hh u v rfl, hh (s/2) (s/2) (by ring)]
      nlinarith only [hmul]
    exact hUpper.trans ((hEq.symm ▸ htest).le)
  · have h := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hC) (mul_nonneg hu hv)
    rw [hh u v rfl]
    nlinarith only [h,hno]

theorem fullBook_small_apex {ι : Type*} [Fintype ι] [Nonempty ι]
    {q₁ q₂ a u v z : ℝ} {y : ι → ℝ}
    (hq₁ : q₁ ≤ 4/9) (hq₂ : q₂ ≤ 4/9) (ha : 0 ≤ a) (ha' : a ≤ 1/5)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : 0 ≤ z) (hm : a+u+v+z=1) (hy : leafFeasible z y) :
    fullBook q₁ q₂ a u v z y ≤ 4/9 := by
  have hρ0 : 0 ≤ (Fintype.card ι:ℝ)⁻¹ := by positivity
  have hρ1 : (Fintype.card ι:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀
    (by exact_mod_cast (show 1 ≤ Fintype.card ι from Fintype.card_pos))
  have h1 := body_concentrated_bound hq₁ hq₂ ha hu hv hz hm
  apply (fullBook_le_max_reduced hy hz).trans
  apply max_le h1
  apply (body_endpoints_in_rho hρ0 hρ1 hz).trans
  apply max_le h1
  have h2 := body_zero_small_apex ha ha' hu hv hz hm
  have hq1 := mul_le_mul_of_nonneg_right hq₁ (pow_nonneg hu 3)
  have hq2 := mul_le_mul_of_nonneg_right hq₂ (pow_nonneg hv 3)
  unfold body at h2 ⊢
  linarith

end P837BookStationarity

end PMCombined0

/- Proof module: P837CompensationCore. -/
section PMCombined1
open scoped BigOperators Topology
namespace P837Substitution
open P837Range P837Glue

noncomputable def compensate (q : ℕ → ℝ) (i j : ℕ) (δ t : ℝ) :=
  moveCoeff (moveCoeff q {i} δ) {j} (-t)

theorem compensate_value (R : Finset ℕ) (T : Finset (ℕ×ℕ×ℕ))
    (q z : ℕ → ℝ) {i j : ℕ} (hi : i ∈ R) (hj : j ∈ R) (δ t : ℝ) :
    functional R T (compensate q i j δ t) z =
      functional R T q z + δ*(z i)^3-t*(z j)^3 := by
  unfold compensate
  rw [functional_moveCoeff R T _ z {j} (Finset.singleton_subset_iff.mpr hj) 0 (-t)]
  have hzero (q : ℕ → ℝ) (S : Finset ℕ) : moveCoeff q S 0 = q := by
    funext x
    simp [moveCoeff]
  rw [hzero,functional_moveCoeff R T _ z {i} (Finset.singleton_subset_iff.mpr hi) 0 δ,hzero]
  simp only [Finset.sum_singleton,sub_zero]
  ring

theorem compensation_crossing (R : Finset ℕ) (hR : R.Nonempty)
    (T : Finset (ℕ×ℕ×ℕ)) (hT : Valid R T) (q : ℕ → ℝ)
    {i j : ℕ} (hi : i ∈ R) (hj : j ∈ R) {p B κ δ : ℝ}
    (hp : optimum R hR T hT q = p) (hpB : B < p) (hκ : 0 ≤ κ) (hδ : 0 ≤ δ)
    (hratio : ∀ w, Weights R w →
      functional R T (compensate q i j δ (κ*δ)) w = optimum R hR T hT (compensate q i j δ (κ*δ)) →
      B < optimum R hR T hT (compensate q i j δ (κ*δ)) →
      (w i)^3 ≤ κ*(w j)^3) :
    ∃ t ∈ Set.Icc (0:ℝ) (κ*δ), optimum R hR T hT (compensate q i j δ t) = p := by
  let M (t : ℝ) := optimum R hR T hT (compensate q i j δ t)
  have hM (t : ℝ) : IsOptimum R T (compensate q i j δ t) (M t) :=
    isOptimum_optimum R hR T hT _
  have hc : Continuous M := by
    apply (optimum_param_lipschitz R hR T hT (compensate q i j δ) ?_).continuous
    intro a b n _
    unfold compensate moveCoeff
    by_cases hn : n=j
    · subst n
      simp only [Finset.mem_singleton_self,if_true]
      have h : q j+(if j∈({i}:Finset ℕ) then δ else 0)+ -a -
          (q j+(if j∈({i}:Finset ℕ) then δ else 0)+ -b) = -(a-b) := by ring
      rw [h,abs_neg]
    · simp [Finset.mem_singleton,hn]
  have hL : p ≤ M 0 := by
    obtain ⟨u,hu,huf⟩ := (isOptimum_optimum R hR T hT q).2
    have hh := (hM 0).1 u hu
    rw [compensate_value R T q u hi hj,huf,hp] at hh
    have hu' := mul_nonneg hδ (pow_nonneg (hu.1 i hi) 3)
    linarith
  have hU : M (κ*δ) ≤ p := by
    by_contra! hlt
    obtain ⟨w,hw,hwf⟩ := (hM (κ*δ)).2
    have hh := hratio w hw hwf (hpB.trans hlt)
    have hdy := mul_le_mul_of_nonneg_left hh hδ
    have hqp := (isOptimum_optimum R hR T hT q).1 w hw
    rw [hp] at hqp
    rw [compensate_value R T q w hi hj] at hwf
    nlinarith only [hqp, hdy, hwf, hlt]
  exact intermediate_value_Icc' (mul_nonneg hκ hδ) hc.continuousOn ⟨hU,hL⟩

end P837Substitution

end PMCombined1

/- Proof module: BookCoreSlim. -/
section PMCombined2


namespace P837BookAudit

structure Row where
  D : ℕ
  m : ℕ
  n : ℕ
  a : ℚ
  u : ℚ
  v : ℚ
  z : ℚ

def base : ℚ := 4/9

def beta (m : ℕ) : ℚ :=
  if m = 0 then base else base * (1 - 1/(m:ℚ))

def width (r : Row) : ℚ := 3*((r.D:ℚ)-7)/(250*(r.D:ℚ)^3)

def poly (D : ℕ) (q₁ q₂ a s d : ℚ) : ℚ :=
  let z := 1-a-s
  3*a*((1-a)^2-(s^2+d^2)/2-z^2/(D:ℚ)) +
  (3/2)*(s^2-d^2)*z + q₁*((s+d)/2)^3 + q₂*((s-d)/2)^3 + 4*z^3/(9*(D:ℚ)^2)

def Row.hi (r : Row) : ℚ :=
  poly r.D (beta r.m) (beta r.n) r.a (r.u+r.v) (r.u-r.v)

def Row.grad (r : Row) : ℚ × ℚ × ℚ :=
  let a := r.a
  let s := r.u+r.v
  let d := r.u-r.v
  let z := 1-a-s
  let D : ℚ := r.D
  let q₁ := beta r.m
  let q₂ := beta r.n
  let b := (1-a)^2-(s^2+d^2)/2-z^2/D
  let ca := 4*z^2/(3*D^2)
  (3*b+3*a*(-2*(1-a)+2*z/D)-(3/2)*(s^2-d^2)-ca,
   3*a*(-s+2*z/D)+3*s*z-(3/2)*(s^2-d^2)+(3/2)*(q₁*r.u^2+q₂*r.v^2)-ca,
   -3*a*d-3*d*z+(3/2)*(q₁*r.u^2-q₂*r.v^2))

def Row.negHessShift (r : Row) : ℚ × ℚ × ℚ × ℚ × ℚ × ℚ :=
  let a := r.a
  let s := r.u+r.v
  let d := r.u-r.v
  let z := 1-a-s
  let D : ℚ := r.D
  let q₁ := beta r.m
  let q₂ := beta r.n
  let k := 8*z/(3*D^2)
  let Q := (3/2)*(q₁*r.u+q₂*r.v)
  (-(6*(-2*(1-a)+2*z/D)+3*a*(2-2/D)+k)-2/3,
   -(3*(-s+2*z/D)-6*a/D-3*s+k),
   0,
   -(3*a*(-1-2/D)+3*z-6*s+Q+k)-2/3,
   -(3*d+(3/2)*(q₁*r.u-q₂*r.v)),
   -(-3*a-3*z+Q)-2/3)

def Row.minors (r : Row) : ℚ × ℚ × ℚ :=
  let (a,b,c,d,e,f) := r.negHessShift
  (a, a*d-b^2, a*d*f+2*b*c*e-a*e^2-d*c^2-f*b^2)

def Row.lo (r : Row) : ℚ :=
  let (x,y,z) := r.grad
  r.hi + (x^2+y^2+z^2) - width r

def Row.Good (r : Row) : Prop :=
  8 ≤ r.D ∧ 0 < r.a ∧ 0 < r.u ∧ 0 < r.v ∧ 0 < r.z ∧
  r.a+r.u+r.v+r.z=1 ∧ base < r.hi ∧ r.lo < r.hi ∧
  6 < r.minors.1 ∧ 2 < r.minors.2.1 ∧ 2 < r.minors.2.2

end P837BookAudit

namespace P837BookRow
open P837BookAudit P837BookTaylor P837BookStationarity

noncomputable def rho (r : Row) : ℝ := (r.D:ℝ)⁻¹
noncomputable def q1 (r : Row) : ℝ := (beta r.m:ℝ)
noncomputable def q2 (r : Row) : ℝ := (beta r.n:ℝ)
noncomputable def a (r : Row) : ℝ := r.a
noncomputable def s (r : Row) : ℝ := (r.u:ℝ)+r.v
noncomputable def d (r : Row) : ℝ := (r.u:ℝ)-r.v

theorem hi_cast (r : Row) :
    (r.hi:ℝ) = P (rho r) (q1 r) (q2 r) (a r) (s r) (d r) := by
  unfold Row.hi poly P rho q1 q2 a s d
  push_cast
  ring

theorem grad_cast (r : Row) :
    (((r.grad.1:ℚ):ℝ), ((r.grad.2.1:ℚ):ℝ), ((r.grad.2.2:ℚ):ℝ)) =
      grad (rho r) (q1 r) (q2 r) (a r) (s r) (d r) := by
  unfold Row.grad grad rho q1 q2 a s d
  simp only [Prod.mk.injEq,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,
    Rat.cast_pow,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_neg]
  constructor
  · ring
  · constructor <;> ring

noncomputable def rowShift (r : Row) : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
  let H := hess (rho r) (q1 r) (q2 r) (a r) (s r) (d r)
  (-H.1-2/3,-H.2.1,-H.2.2.1,-H.2.2.2.1-2/3,-H.2.2.2.2.1,-H.2.2.2.2.2-2/3)

theorem shift_cast (r : Row) :
    (((r.negHessShift.1:ℚ):ℝ), ((r.negHessShift.2.1:ℚ):ℝ),
     ((r.negHessShift.2.2.1:ℚ):ℝ), ((r.negHessShift.2.2.2.1:ℚ):ℝ),
     ((r.negHessShift.2.2.2.2.1:ℚ):ℝ), ((r.negHessShift.2.2.2.2.2:ℚ):ℝ)) = rowShift r := by
  unfold rowShift hess Row.negHessShift rho q1 q2 a s d
  simp only [Prod.mk.injEq,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,
    Rat.cast_neg,Rat.cast_zero,Rat.cast_pow,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_neg]
  repeat' (first | constructor | trivial | ring)

theorem bounds (r : Row) (hr : r.Good) (h1 : q1 r ≤ 4/9) (h2 : q2 r ≤ 4/9) :
    ∃ X, (r.hi:ℝ) ≤ X ∧ X ≤ (r.lo:ℝ)+(width r:ℝ) ∧
      (∀ a' s' d', feasible a' s' d' → P (rho r) (q1 r) (q2 r) a' s' d' ≤ X) := by
  have hd : (1:ℝ) ≤ r.D := by exact_mod_cast (show 1 ≤ r.D by have := hr.1; omega)
  have hρ0 : 0 ≤ rho r := inv_nonneg.mpr (by linarith)
  have hρ1 : rho r ≤ 1 := inv_le_one_of_one_le₀ hd
  have ha : (0:ℝ) < r.a := Rat.cast_pos.mpr hr.2.1
  have hu : (0:ℝ) < r.u := Rat.cast_pos.mpr hr.2.2.1
  have hv : (0:ℝ) < r.v := Rat.cast_pos.mpr hr.2.2.2.1
  have hz : (0:ℝ) < r.z := Rat.cast_pos.mpr hr.2.2.2.2.1
  have hs : (r.a:ℝ)+r.u+r.v+r.z=1 := by exact_mod_cast hr.2.2.2.2.2.1
  have hf : feasible (a r) (s r) (d r) := by
    unfold feasible a s d
    exact ⟨ha.le,by linarith,by linarith,by linarith⟩
  have hhi : (4/9:ℝ) < (r.hi:ℝ) := by
    have hq : (4/9:ℚ) < r.hi := hr.2.2.2.2.2.2.1
    have hh : ((4/9:ℚ):ℝ) < (r.hi:ℝ) := Rat.cast_lt.mpr hq
    simpa only [Rat.cast_div,Rat.cast_ofNat] using hh
  have hval : (4/9:ℝ) < P (rho r) (q1 r) (q2 r) (a r) (s r) (d r) :=
    hi_cast r ▸ hhi
  have hm1 : (0:ℝ) < (r.minors.1:ℝ) := by
    have h : (6:ℝ) < (r.minors.1:ℝ) := by exact_mod_cast hr.2.2.2.2.2.2.2.2.1
    linarith
  have hm2 : (0:ℝ) < (r.minors.2.1:ℝ) := by
    have h : (2:ℝ) < (r.minors.2.1:ℝ) := by exact_mod_cast hr.2.2.2.2.2.2.2.2.2.1
    linarith
  have hm3 : (0:ℝ) < (r.minors.2.2:ℝ) := by
    have h : (2:ℝ) < (r.minors.2.2:ℝ) := by exact_mod_cast hr.2.2.2.2.2.2.2.2.2.2
    linarith
  have hcast1 := congrArg Prod.fst (shift_cast r)
  have hcast2 := congrArg (fun x => x.2.1) (shift_cast r)
  have hcast3 := congrArg (fun x => x.2.2.1) (shift_cast r)
  have hcast4 := congrArg (fun x => x.2.2.2.1) (shift_cast r)
  have hcast5 := congrArg (fun x => x.2.2.2.2.1) (shift_cast r)
  have hcast6 := congrArg (fun x => x.2.2.2.2.2) (shift_cast r)
  dsimp only at hcast1 hcast2 hcast3 hcast4 hcast5 hcast6
  have hhess := half_hessian_le_of_minors (rho r) (q1 r) (q2 r) (a r) (s r) (d r)
  have hhess' : ∀ u v w, quad (rho r) (q1 r) (q2 r) (a r) (s r) (d r) u v w ≤
      -(u^2+v^2+w^2)/3 := by
    apply hhess
    change 0 < (rowShift r).1 ∧
      0 < (rowShift r).1*(rowShift r).2.2.2.1-(rowShift r).2.1^2 ∧
      0 < (rowShift r).1*(rowShift r).2.2.2.1*(rowShift r).2.2.2.2.2+
        2*(rowShift r).2.1*(rowShift r).2.2.1*(rowShift r).2.2.2.2.1-
        (rowShift r).1*(rowShift r).2.2.2.2.1^2-
        (rowShift r).2.2.2.1*(rowShift r).2.2.1^2-
        (rowShift r).2.2.2.2.2*(rowShift r).2.1^2
    rw [← hcast1,← hcast2,← hcast3,← hcast4,← hcast5,← hcast6]
    simp only [Row.minors,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_pow] at hm1 hm2 hm3
    exact ⟨hm1,hm2,hm3⟩
  obtain ⟨X,hL,hU,hcharts⟩ :=
    chart_certified_bounds (rho r) (q1 r) (q2 r) (a r) (s r) (d r) hρ0 hρ1 h1 h2 hf hval hhess'
  refine ⟨X,(hi_cast r).trans_le hL,hU.trans_eq ?_,hcharts⟩
  dsimp only
  have g1 := congrArg Prod.fst (grad_cast r)
  have g2 := congrArg (fun x => x.2.1) (grad_cast r)
  have g3 := congrArg (fun x => x.2.2) (grad_cast r)
  dsimp only at g1 g2 g3
  rw [← hi_cast,← g1,← g2,← g3]
  simp only [Row.lo,Rat.cast_add,Rat.cast_sub,Rat.cast_pow]
  ring

end P837BookRow

open scoped BigOperators Topology
namespace P837BookTemplate
open P837Pairs P837Glue P837Range P837Substitution P837BookStationarity

def leaves (D : ℕ) : Finset ℕ := Finset.Icc 3 (D+2)
def bottom (D : ℕ) : Finset ℕ := insert 1 (insert 2 (leaves D))
def verts (D : ℕ) : Finset ℕ := insert 0 (bottom D)
def cone (D : ℕ) : Finset (ℕ×ℕ×ℕ) := ({0} : Finset ℕ) ×ˢ ltPairs (bottom D)
def pages (D : ℕ) : Finset (ℕ×ℕ×ℕ) := ({1} : Finset ℕ) ×ˢ (({2} : Finset ℕ) ×ˢ leaves D)
def book (D : ℕ) : Finset (ℕ×ℕ×ℕ) := cone D ∪ pages D

theorem bottom_pos {D i : ℕ} (hi : i ∈ bottom D) : 0 < i := by
  simp only [bottom,Finset.mem_insert] at hi
  rcases hi with rfl|rfl|hi
  · decide
  · decide
  · exact lt_of_lt_of_le (by decide : 0 < 3) (Finset.mem_Icc.mp hi).1

theorem valid (D : ℕ) : Valid (verts D) (book D) := by
  intro p hp
  rcases Finset.mem_union.mp hp with hc|hp
  · have hh := Finset.mem_product.mp hc
    have h0 : p.1=0 := Finset.mem_singleton.mp hh.1
    obtain ⟨hp,hlt⟩ := Finset.mem_filter.mp hh.2
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hp
    exact ⟨by rw [h0]; exact bottom_pos hi,hlt,by simp [verts,h0],
      Finset.mem_insert_of_mem hi,Finset.mem_insert_of_mem hj⟩
  · obtain ⟨h1,hp⟩ := Finset.mem_product.mp hp
    obtain ⟨h2,h3⟩ := Finset.mem_product.mp hp
    have h1' : p.1=1 := Finset.mem_singleton.mp h1
    have h2' : p.2.1=2 := Finset.mem_singleton.mp h2
    have h3' := (Finset.mem_Icc.mp h3).1
    exact ⟨by omega,by omega,by simp [verts,bottom,h1'],
      by simp [verts,bottom,h2'],by simp [verts,bottom,h3]⟩

theorem cone_pages_disjoint (D : ℕ) : Disjoint (cone D) (pages D) := by
  rw [Finset.disjoint_left]
  intro p hc hp
  have h0 : p.1=0 := Finset.mem_singleton.mp (Finset.mem_product.mp hc).1
  have h1 : p.1=1 := Finset.mem_singleton.mp (Finset.mem_product.mp hp).1
  omega

theorem total_verts (D : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ verts D, f i) = f 0+f 1+f 2+∑ i∈leaves D,f i := by
  have h02 : 0 ∉ bottom D := fun h => by have hpos := bottom_pos h; omega
  have h12 : 1 ∉ insert 2 (leaves D) := by simp [leaves]
  have h2 : 2 ∉ leaves D := by simp [leaves]
  unfold verts
  rw [Finset.sum_insert h02]
  unfold bottom
  rw [Finset.sum_insert h12,Finset.sum_insert h2]
  abel

theorem exact_cubic (D : ℕ) {w : ℕ → ℝ} (hw : Weights (verts D) w) :
    P837Glue.cubic (book D) w =
      3*w 0*((1-w 0)^2-(w 1)^2-(w 2)^2-∑ i∈leaves D,(w i)^2) +
        6*w 1*w 2*(∑ i∈leaves D,w i) := by
  have h0 : 0 ∉ bottom D := fun h => by have hpos := bottom_pos h; omega
  have hm := hw.2
  rw [verts,Finset.sum_insert h0] at hm
  have hs : (∑ i∈bottom D,w i)=1-w 0 := by linarith
  have h12 : 1 ∉ insert 2 (leaves D) := by simp [leaves]
  have h2 : 2 ∉ leaves D := by simp [leaves]
  have hsq : (∑ i∈bottom D,(w i)^2) = (w 1)^2+(w 2)^2+∑ i∈leaves D,(w i)^2 := by
    unfold bottom
    rw [Finset.sum_insert h12,Finset.sum_insert h2]
    ring
  have hp := two_sum_pair (bottom D) w
  rw [hs,hsq] at hp
  have hcone :
      (∑ p ∈ cone D, w p.1*w p.2.1*w p.2.2) =
        w 0*(∑ p ∈ ltPairs (bottom D),w p.1*w p.2) := by
    unfold cone
    rw [Finset.sum_product,Finset.sum_singleton,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    ring
  have hpage :
      (∑ p ∈ pages D,w p.1*w p.2.1*w p.2.2) =
        w 1*w 2*(∑ i∈leaves D,w i) := by
    unfold pages
    rw [Finset.sum_product,Finset.sum_singleton,Finset.sum_product,
      Finset.sum_singleton,Finset.mul_sum]
  unfold P837Glue.cubic book
  rw [Finset.sum_union (cone_pages_disjoint D)]
  simp only [← mul_assoc]
  rw [hcone,hpage]
  linear_combination 3*w 0*hp

noncomputable def leafArray (D : ℕ) (w : ℕ → ℝ) : (i : ↑(leaves D)) → ℝ :=
  fun i => w i.val

theorem sum_leafArray (D : ℕ) (f : ℕ → ℝ) :
    (∑ i : ↑(leaves D), f i.val) = ∑ i ∈ leaves D, f i := by
  simpa only [Finset.univ_eq_attach] using Finset.sum_attach (leaves D) f

theorem full_book_generation (D : ℕ) (q : ℕ→ℝ) {w : ℕ→ℝ} (hw : Weights (verts D) w) :
    functional (verts D) (book D) q w =
      3*w 0*((1-w 0)^2-(w 1)^2-(w 2)^2) +
        6*w 1*w 2*(∑ i∈leaves D,w i) +
        q 0*(w 0)^3 + q 1*(w 1)^3 + q 2*(w 2)^3 +
        leafVarValue (3*w 0) (leafArray D q) (leafArray D w) := by
  unfold functional
  rw [exact_cubic D hw,total_verts D]
  unfold leafVarValue leafOne leafArray
  rw [sum_leafArray D (fun i => -(3 * w 0) * w i^2 + q i * w i^3),
    Finset.sum_add_distrib,← Finset.mul_sum]
  ring

end P837BookTemplate

open scoped BigOperators
namespace P837BookTemplate
open P837Range P837Glue P837Substitution P837BookStationarity P837BookTaylor

theorem leaves_card (D : ℕ) : (leaves D).card = D := by
  unfold leaves
  rw [Nat.card_Icc]
  omega

noncomputable def uniform (D : ℕ) (a u v z : ℝ) (i : ℕ) : ℝ :=
  if i=0 then a else if i=1 then u else if i=2 then v else z/(D:ℝ)

noncomputable def coeff (D : ℕ) (q₁ q₂ : ℝ) (i : ℕ) : ℝ := uniform D 0 q₁ q₂ ((D:ℝ)*(4/9)) i

theorem uniform_leaf {D i : ℕ} (h : i ∈ leaves D) (a u v z : ℝ) :
    uniform D a u v z i = z/(D:ℝ) := by
  have h3 := (Finset.mem_Icc.mp h).1
  simp [uniform,show i≠0 by omega,show i≠1 by omega,show i≠2 by omega]

theorem coeff_leaf {D i : ℕ} (hD : 0 < D) (h : i ∈ leaves D) (q₁ q₂ : ℝ) :
    coeff D q₁ q₂ i = 4/9 := by
  unfold coeff
  rw [uniform_leaf h]
  have hd : (D:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hD)
  field_simp

theorem uniform_weights {D : ℕ} (hD : 0 < D) {a u v z : ℝ}
    (ha : 0 ≤ a) (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : 0 ≤ z) (hm : a+u+v+z=1) :
    Weights (verts D) (uniform D a u v z) := by
  constructor
  · intro i _
    unfold uniform
    split_ifs
    · exact ha
    · exact hu
    · exact hv
    · positivity
  · rw [total_verts]
    have hsum : (∑ i ∈ leaves D, uniform D a u v z i) = z := by
      rw [Finset.sum_congr rfl (fun i hi => uniform_leaf hi a u v z),
        Finset.sum_const,nsmul_eq_mul,leaves_card]
      have hd : (D:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hD)
      field_simp
    rw [hsum]
    simpa [uniform] using hm

theorem concrete_upper {D : ℕ} (hD : 0 < D) {q₁ q₂ : ℝ} {w : ℕ→ℝ}
    (hw : Weights (verts D) w) :
    functional (verts D) (book D) (coeff D q₁ q₂) w =
      fullBook q₁ q₂ (w 0) (w 1) (w 2) (∑ i∈leaves D,w i) (leafArray D w) := by
  have hq : leafArray D (coeff D q₁ q₂) = fun _ => (4/9:ℝ) := by
    funext i
    exact coeff_leaf hD i.property q₁ q₂
  rw [full_book_generation D _ hw,hq]
  simp [coeff,uniform,fullBook,leafVarValue,leafValue]

theorem uniform_value {D : ℕ} (hD : 0 < D) {q₁ q₂ a u v z : ℝ}
    (ha : 0 ≤ a) (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : 0 ≤ z) (hm : a+u+v+z=1) :
    functional (verts D) (book D) (coeff D q₁ q₂) (uniform D a u v z) =
      body (D:ℝ)⁻¹ q₁ q₂ a u v z := by
  have hw := uniform_weights hD ha hu hv hz hm
  let w := uniform D a u v z
  have hsum : (∑ i ∈ leaves D, w i) = z := by
    rw [Finset.sum_congr rfl (fun i hi => uniform_leaf hi a u v z),
      Finset.sum_const,nsmul_eq_mul,leaves_card]
    have hd : (D:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hD)
    field_simp
  have hy : leafArray D w = fun _ => z/(D:ℝ) := by
    funext i
    exact uniform_leaf i.property a u v z
  rw [concrete_upper hD hw,hsum,hy]
  unfold fullBook leafValue leafOne body
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_coe,leaves_card]
  norm_num [uniform]
  have hd : (D:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hD)
  field_simp
  ring

theorem verts_nonempty (D : ℕ) : (verts D).Nonempty :=
  ⟨0,Finset.mem_insert_self _ _⟩

theorem optimum_bounds {D : ℕ} (hD : 0 < D) {q₁ q₂ a s d L U X : ℝ}
    (hq₁ : q₁ ≤ 4/9) (hq₂ : q₂ ≤ 4/9)
    (hf : feasible a s d)
    (hL : (4/9:ℝ) < L) (hval : L=P (D:ℝ)⁻¹ q₁ q₂ a s d)
    (hX : L ≤ X) (hU : X ≤ U)
    (hchart : ∀ a' s' d', feasible a' s' d' → P (D:ℝ)⁻¹ q₁ q₂ a' s' d'≤X) :
    let O := optimum (verts D) (verts_nonempty D) (book D) (valid D) (coeff D q₁ q₂)
    L ≤ O ∧ O ≤ U := by
  dsimp only
  let O := optimum (verts D) (verts_nonempty D) (book D) (valid D) (coeff D q₁ q₂)
  have hO : IsOptimum (verts D) (book D) (coeff D q₁ q₂) O :=
    isOptimum_optimum (verts D) (verts_nonempty D) (book D) (valid D) _
  constructor
  · let u := (s+d)/2
    let v := (s-d)/2
    let z := 1-a-s
    have ha := hf.1
    have hu : 0 ≤ u := div_nonneg hf.2.1 (by norm_num)
    have hv : 0 ≤ v := div_nonneg hf.2.2.1 (by norm_num)
    have hz : 0 ≤ z := hf.2.2.2
    have hm : a+u+v+z=1 := by dsimp [u,v,z]; ring
    have h := hO.1 _ (uniform_weights hD ha hu hv hz hm)
    rw [uniform_value hD ha hu hv hz hm] at h
    rw [hval,p_eq_body]
    exact h
  · obtain ⟨w,hw,h⟩ := hO.2
    change O ≤ U
    rw [← h]
    apply le_trans _ hU
    rw [concrete_upper hD hw]
    let y := leafArray D w
    let z := ∑ i∈leaves D,w i
    have ha := hw.1 0 (by simp [verts])
    have hu := hw.1 1 (by simp [verts,bottom])
    have hv := hw.1 2 (by simp [verts,bottom])
    have hy : leafFeasible z y := by
      refine ⟨fun i => hw.1 i.val (by simp [verts,bottom,i.property]),?_⟩
      exact sum_leafArray D w
    have hz : 0 ≤ z := by rw [← hy.2]; exact Finset.sum_nonneg (fun i _ => hy.1 i)
    have hm := hw.2
    rw [total_verts D] at hm
    have hcard : Fintype.card ↑(leaves D) = D := by rw [Fintype.card_coe,leaves_card]
    apply fullBook_le_of_chart_bound hq₁ hq₂ ha hu hv hz hm hy (hL.le.trans hX)
    simpa only [hcard] using hchart

end P837BookTemplate

open Filter
open scoped BigOperators Topology

namespace P837BookStationarity

theorem apex_identity {b C B : ℝ}
    (hm : IsLocalMax (fun t : ℝ => 3*(1-t*b)*t^2*C+t^3*B) 1) :
    3*(1-b)*C+B = C := by
  have hlin : HasDerivAt (fun t : ℝ => 1-t*b) (-b) 1 :=
    by simpa only [id_eq,one_mul] using ((hasDerivAt_id (1:ℝ)).mul_const b).const_sub 1
  have hd := (((hlin.const_mul 3).fun_mul ((hasDerivAt_id (1:ℝ)).fun_pow 2)).mul_const C).add
    (((hasDerivAt_id (1:ℝ)).fun_pow 3).mul_const B)
  have h := hm.hasDerivAt_eq_zero hd
  simp only [Pi.mul_apply,id_eq,Nat.cast_ofNat,pow_one,one_pow,one_mul,mul_one] at h
  nlinarith only [h]

theorem small_common_discrepancy {a u v z q₁ q₂ : ℝ}
    (ha : 0 ≤ a) (hu : 0 < u) (hv : 0 < v) (hz : 0 ≤ z)
    (hmass : a+u+v+z=1) (hs : u+v < 2/3)
    (hq10 : 0 ≤ q₁) (hq20 : 0 ≤ q₂) (hq1 : q₁ ≤ 4/9) (hq2 : q₂ ≤ 4/9)
    (heq : 2*(a+z)*(u-v)=q₁*u^2-q₂*v^2) :
    |u-v| < 3*(u+v)/20 ∧
    (3/4)*(u+v)^2 < 4*u*v-(q₁*u^2+q₂*v^2) := by
  let s := u+v
  let d := |u-v|
  have hs0 : 0 < s := add_pos hu hv
  have hd0 : 0 ≤ d := abs_nonneg _
  have hds : d < s := abs_lt.mpr ⟨by linarith,by linarith⟩
  have hcoef : 0 ≤ 2*(a+z) := by positivity
  have h1 : 2*(a+z)*d ≤ (1/9)*(s+d)^2 := by
    have he : 2*(a+z)*d = |q₁*u^2-q₂*v^2| := by
      dsimp [d]
      rw [← heq,abs_mul,abs_of_nonneg hcoef]
    have hu' : u ≤ (s+d)/2 := by
      dsimp [s,d]
      linarith [le_abs_self (u-v)]
    have hv' : v ≤ (s+d)/2 := by
      dsimp [s,d]
      linarith [neg_le_abs (u-v)]
    have hu2 := pow_le_pow_left₀ hu.le hu' 2
    have hv2 := pow_le_pow_left₀ hv.le hv' 2
    have hq1' := mul_le_mul_of_nonneg_right hq1 (sq_nonneg u)
    have hq2' := mul_le_mul_of_nonneg_right hq2 (sq_nonneg v)
    have hnon1 := mul_nonneg hq10 (sq_nonneg u)
    have hnon2 := mul_nonneg hq20 (sq_nonneg v)
    rw [he]
    apply abs_le.mpr
    constructor <;> nlinarith only [hu2,hv2,hq1',hq2',hnon1,hnon2]
  have hd : d < 3*s/20 := by
    by_contra! hn
    have h1' : (s+d)^2 < 6*d := by
      have hsg := mul_pos hs0 (show 0 < 2/3-s by linarith only [hs])
      have hds' := mul_pos hs0 (show 0 < s-d by linarith only [hds])
      have hbound : (s+d)^2 < 9*s*d := by
        have hprod := mul_nonneg (show 0 ≤ d-3*s/20 by linarith only [hn])
          (show 0 ≤ 7*s-d-3*s/20 by linarith only [hds,hs0])
        nlinarith only [hprod, sq_pos_of_pos hs0]
      have hbound' := mul_lt_mul_of_pos_right (show 9*s < 6 by linarith only [hs])
        (show 0 < d by linarith only [hn,hs0])
      nlinarith only [hbound,hbound']
    have hpos := mul_pos (show 0 < 2*(a+z)-2/3 by linarith only [hmass,hs])
      (show 0 < d by linarith only [hn,hs0])
    nlinarith only [h1,h1',hpos]
  refine ⟨hd,?_⟩
  have he : d^2 = (u-v)^2 := by simp [d,sq_abs]
  have hsq := pow_lt_pow_left₀ hd hd0 (by decide : 2 ≠ 0)
  have hq1' := mul_le_mul_of_nonneg_right hq1 (sq_nonneg u)
  have hq2' := mul_le_mul_of_nonneg_right hq2 (sq_nonneg v)
  nlinarith only [he,hsq,hq1',hq2',sq_nonneg (u+v), show s=u+v from rfl]

theorem book_leaf_mass_third {a z s D e : ℝ}
    (ha : 1/5 < a) (ha' : a < 1/3) (hz : 0 ≤ z) (hs : 0 < s)
    (hmass : a+s+z=1) (hD : 10 ≤ D) (he : 0 ≤ e)
    (hstation : 2*s*(a-z)+e-(4*a*z)/D=0)
    (he' : (3/4)*s^2 < e) : 1/3 < z := by
  by_contra! hz'
  have hD0 : 0 < D := by linarith only [hD]
  have hzA : 0 ≤ a*z := by positivity
  have hdiv : (4*a*z)/D ≤ (2/5)*a*z := by
    apply (div_le_iff₀ hD0).2
    have hp := mul_nonneg hzA (sub_nonneg.mpr hD)
    nlinarith only [hp]
  let F (a z : ℝ) := (1-a-z)*((3/4)+(5/4)*a-(11/4)*z)-(2/5)*a*z
  have hf : F a z < 0 := by
    have hS : s = 1-a-z := by linarith only [hmass]
    unfold F
    rw [← hS]
    have hh : s*(3/4+(5/4)*a-(11/4)*z) =
        2*s*(a-z)+(3/4)*s^2 := by rw [hS]; ring
    rw [hh]
    linarith only [hstation,he',hdiv]
  have hmon : F a (1/3) ≤ F a z := by
    have heq : F a z-F a (1/3) = (1/3-z)*((7/2)-(11/10)*a-(11/4)*(z+1/3)) := by
      unfold F
      ring
    have hc : 0 ≤ (7/2)-(11/10)*a-(11/4)*(z+1/3) := by linarith only [ha',hz']
    linarith only [heq,mul_nonneg (sub_nonneg.mpr hz') hc]
  have hc : 0 < F a (1/3) := by
    have heq : F a (1/3) =
        (11/900:ℝ)+(1/5)*(a-1/5)+(5/4)*(a-1/5)*(1/3-a) := by
      unfold F
      ring
    have h1 := mul_nonneg (show 0 ≤ a-1/5 by linarith only [ha])
      (show 0 ≤ 1/3-a by linarith only [ha'])
    have h2 := sub_nonneg.mpr ha.le
    linarith only [heq,h1,h2]
  linarith only [hc,hmon,hf]

end P837BookStationarity

namespace P837BookStationarity

theorem common_difference_deriv (a u v z q1 q2 : ℝ) :
    HasDerivAt (fun t : ℝ => 3*a*((1-a)^2-(u+t)^2-(v-t)^2)
      +6*(u+t)*(v-t)*z+q1*(u+t)^3+q2*(v-t)^3)
      ((-6)*(a+z)*(u-v)+3*(q1*u^2-q2*v^2)) 0 := by
  have hu : HasDerivAt (fun t : ℝ => u+t) 1 0 := (hasDerivAt_id 0).const_add _
  have hv : HasDerivAt (fun t : ℝ => v-t) (-1) 0 := (hasDerivAt_id 0).const_sub _
  have h1 := (((hu.fun_pow 2).const_sub ((1-a)^2)).fun_sub (hv.fun_pow 2)).const_mul (3*a)
  have h2 := ((hu.const_mul 6).fun_mul hv).mul_const z
  have h3 := (hu.fun_pow 3).const_mul q1
  have h4 := (hv.fun_pow 3).const_mul q2
  convert (((h1.add h2).add h3).add h4) using 1
  simp only [add_zero,sub_zero,Nat.cast_ofNat]
  ring

theorem common_difference_stationary {a u v z q1 q2 C : ℝ}
    (hm : IsLocalMax (fun t : ℝ =>
      3*a*((1-a)^2-(u+t)^2-(v-t)^2)+6*(u+t)*(v-t)*z+
      q1*(u+t)^3+q2*(v-t)^3+C) 0) :
    2*(a+z)*(u-v)=q1*u^2-q2*v^2 := by
  have h := hm.hasDerivAt_eq_zero ((common_difference_deriv a u v z q1 q2).add_const C)
  linarith only [h]

theorem half_step_leaf_deriv {ι : Type*} [Fintype ι] (A : ℝ) (β y : ι→ℝ) :
    HasDerivAt (fun t : ℝ => leafVarValue A β (fun i => y i-t/(Fintype.card ι : ℝ)))
      ((2*A*(∑ i, y i)-3*∑ i, β i*(y i)^2)/(Fintype.card ι : ℝ)) 0 := by
  have h (i : ι) : HasDerivAt (fun t : ℝ => y i-t/(Fintype.card ι : ℝ))
      (-(Fintype.card ι : ℝ)⁻¹) 0 := by
    simpa only [div_eq_mul_inv,id_eq,one_mul] using
      ((hasDerivAt_id (0:ℝ)).mul_const ((Fintype.card ι : ℝ)⁻¹)).const_sub (y i)
  have H (i : ι) : HasDerivAt (fun t : ℝ =>
      leafOne A (β i) (y i-t/(Fintype.card ι : ℝ)))
      ((2*A*y i-3*β i*(y i)^2)/(Fintype.card ι : ℝ)) 0 := by
    unfold leafOne
    convert (((h i).fun_pow 2).const_mul (-A)).add (((h i).fun_pow 3).const_mul (β i)) using 1
    simp only [div_eq_mul_inv,zero_mul,sub_zero,Nat.cast_ofNat]
    ring
  unfold leafVarValue
  convert (HasDerivAt.fun_sum (u:=Finset.univ) fun i _ => H i) using 1
  have hfold : (∑ i, (2*A*y i-3*β i*(y i)^2)) = 2*A*(∑ i,y i)-3*∑ i,β i*(y i)^2 := by
    rw [Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [← hfold,Finset.sum_div]

theorem average_stationary {ι : Type*} [Fintype ι]
    (a u v z q1 q2 : ℝ) (β y : ι→ℝ) (hz : (∑ i,y i)=z)
    (hm : IsLocalMax (fun t : ℝ =>
      3*a*((1-a)^2-(u+t/2)^2-(v+t/2)^2)
        +6*(u+t/2)*(v+t/2)*(z-t)+q1*(u+t/2)^3+q2*(v+t/2)^3+
          leafVarValue (3*a) β (fun i => y i-t/(Fintype.card ι : ℝ))) 0) :
    2*(u+v)*(a-z)+4*u*v-(q1*u^2+q2*v^2)
        -(4*a*z)/(Fintype.card ι:ℝ)+(2*(∑ i,β i*(y i)^2))/(Fintype.card ι:ℝ)=0 := by
  have ht (b : ℝ) : HasDerivAt (fun t : ℝ => b+t/2) (1/2) 0 :=
    (hasDerivAt_id (0:ℝ)).div_const (2:ℝ) |>.const_add b
  have hz' : HasDerivAt (fun t : ℝ => z-t) (-1) 0 := (hasDerivAt_id 0).const_sub _
  have hu := ht u
  have hv := ht v
  have h1 := (((hu.fun_pow 2).const_sub ((1-a)^2)).fun_sub (hv.fun_pow 2)).const_mul (3*a)
  have h2 := ((hu.const_mul 6).fun_mul hv).fun_mul hz'
  have h3 := (hu.fun_pow 3).const_mul q1
  have h4 := (hv.fun_pow 3).const_mul q2
  have H := hm.hasDerivAt_eq_zero ((((h1.add h2).add h3).add h4).add
    (half_step_leaf_deriv (3*a) β y))
  simp only [zero_div,add_zero,sub_zero,Nat.cast_ofNat,div_eq_mul_inv] at H ⊢
  rw [hz] at H
  nlinarith only [H]

end P837BookStationarity

namespace P837BookTemplate
open P837Glue P837Range P837Substitution P837BookStationarity

noncomputable def parts (D : ℕ) (a u v : ℝ) (y : ↑(leaves D)→ℝ) (i : ℕ) : ℝ :=
  if h : i ∈ leaves D then y ⟨i,h⟩ else if i=0 then a else if i=1 then u else v

@[local simp] theorem parts_zero (D : ℕ) (a u v : ℝ) (y : ↑(leaves D)→ℝ) :
    parts D a u v y 0=a := by simp [parts,leaves]

@[local simp] theorem parts_one (D : ℕ) (a u v : ℝ) (y : ↑(leaves D)→ℝ) :
    parts D a u v y 1=u := by simp [parts,leaves]

@[local simp] theorem parts_two (D : ℕ) (a u v : ℝ) (y : ↑(leaves D)→ℝ) :
    parts D a u v y 2=v := by simp [parts,leaves]

@[local simp] theorem parts_leaf (D : ℕ) (a u v : ℝ) (y : ↑(leaves D)→ℝ) (i : ↑(leaves D)) :
    parts D a u v y i.val = y i := by simp [parts,i.property]

@[local simp] theorem parts_leafArray (D : ℕ) (a u v : ℝ) (y : ↑(leaves D)→ℝ) :
    leafArray D (parts D a u v y) = y := by funext i; exact parts_leaf D a u v y i

theorem sum_parts_leaf (D : ℕ) (a u v : ℝ) (y : ↑(leaves D)→ℝ) :
    (∑ i ∈ leaves D,parts D a u v y i) = ∑ i,y i := by
  rw [← sum_leafArray D]
  exact Finset.sum_congr rfl (fun i _ => parts_leaf D a u v y i)

theorem parts_weights (D : ℕ) {a u v : ℝ} {y : ↑(leaves D)→ℝ}
    (ha : 0 ≤ a) (hu : 0 ≤ u) (hv : 0 ≤ v) (hy : ∀ i, 0 ≤ y i)
    (hm : a+u+v+(∑ i,y i)=1) : Weights (verts D) (parts D a u v y) := by
  refine ⟨fun i _ => ?_, ?_⟩
  · unfold parts
    split_ifs
    · exact hy _
    · exact ha
    · exact hu
    · exact hv
  · rw [total_verts,parts_zero,parts_one,parts_two,sum_parts_leaf]
    exact hm

noncomputable def objective {ι : Type*} [Fintype ι] (q0 q1 q2 : ℝ) (β : ι→ℝ)
    (a u v : ℝ) (y : ι→ℝ) : ℝ :=
  3*a*((1-a)^2-u^2-v^2)+6*u*v*(∑ i,y i)+q0*a^3+q1*u^3+q2*v^3+
    leafVarValue (3*a) β y

theorem parts_functional (D : ℕ) (q : ℕ→ℝ) {a u v : ℝ} {y : ↑(leaves D)→ℝ}
    (hw : Weights (verts D) (parts D a u v y)) :
    functional (verts D) (book D) q (parts D a u v y) =
      objective (q 0) (q 1) (q 2) (leafArray D q) a u v y := by
  rw [full_book_generation D q hw,parts_zero,parts_one,parts_two,
      sum_parts_leaf,parts_leafArray]
  rfl

theorem actual_isOptimum_parts (D : ℕ) (q : ℕ→ℝ) {w : ℕ→ℝ}
    (hw : Weights (verts D) w)
    (hmax : ∀ u, Weights (verts D) u → functional (verts D) (book D) q u ≤
      functional (verts D) (book D) q w) :
    ∀ a u v : ℝ, ∀ y : ↑(leaves D)→ℝ, 0 ≤ a → 0 ≤ u → 0 ≤ v → (∀ i,0 ≤ y i) →
      a+u+v+(∑ i,y i)=1 →
      objective (q 0) (q 1) (q 2) (leafArray D q) a u v y ≤
        objective (q 0) (q 1) (q 2) (leafArray D q) (w 0) (w 1) (w 2) (leafArray D w) := by
  intro a u v y ha hu hv hy hm
  have hel := parts_weights D ha hu hv hy hm
  have H := hmax _ hel
  rw [parts_functional D q hel,full_book_generation D q hw] at H
  unfold objective
  have hs : (∑ i, leafArray D w i) = ∑ i∈leaves D,w i := sum_leafArray D w
  rwa [hs]

end P837BookTemplate

namespace P837BookTemplate
open Filter P837BookStationarity
open scoped BigOperators Topology

theorem replace_leaves_max {ι : Type*} [Fintype ι]
    {q0 q1 q2 a u v z : ℝ} {β y : ι→ℝ}
    (hz : (∑ i,y i)=z) (hm : a+u+v+z=1)
    (ha : 0 ≤ a) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hOpt : ∀ a' u' v' y', 0 ≤ a' → 0 ≤ u' → 0 ≤ v' → (∀ i,0 ≤ y' i) →
      a'+u'+v'+(∑ i,y' i)=1 →
      objective q0 q1 q2 β a' u' v' y' ≤ objective q0 q1 q2 β a u v y) :
    ∀ y', leafFeasible z y' → leafVarValue (3*a) β y' ≤ leafVarValue (3*a) β y := by
  intro y' hy'
  have h := hOpt a u v y' ha hu hv hy'.1 (by rw [hy'.2]; exact hm)
  unfold objective at h
  rw [hz,hy'.2] at h
  linarith only [h]

theorem common_diff_of_opt {ι : Type*} [Fintype ι]
    {q0 q1 q2 a u v z : ℝ} {β y : ι→ℝ}
    (hz : (∑ i,y i)=z) (hm : a+u+v+z=1)
    (ha : 0 ≤ a) (hu : 0 < u) (hv : 0 < v) (hy : ∀ i,0 ≤ y i)
    (hOpt : ∀ a' u' v' y', 0 ≤ a' → 0 ≤ u' → 0 ≤ v' → (∀ i,0 ≤ y' i) →
      a'+u'+v'+(∑ i,y' i)=1 →
      objective q0 q1 q2 β a' u' v' y' ≤ objective q0 q1 q2 β a u v y) :
    2*(a+z)*(u-v)=q1*u^2-q2*v^2 := by
  apply common_difference_stationary (C:=q0*a^3+leafVarValue (3*a) β y)
  have ht₁ : ∀ᶠ t : ℝ in 𝓝 0, -u < t := Ioi_mem_nhds (by linarith only [hu])
  have ht₂ : ∀ᶠ t : ℝ in 𝓝 0, t < v := Iio_mem_nhds hv
  filter_upwards [ht₁,ht₂] with t ht₁ ht₂
  have H := hOpt a (u+t) (v-t) y ha (by linarith only [ht₁])
    (by linarith only [ht₂]) hy (by linarith only [hz,hm])
  unfold objective at H
  rw [hz] at H
  simp only [add_zero,sub_zero]
  linarith only [H]

theorem avg_of_opt {ι : Type*} [Fintype ι] [Nonempty ι]
    {q0 q1 q2 a u v z : ℝ} {β y : ι→ℝ}
    (hz : (∑ i,y i)=z) (hm : a+u+v+z=1)
    (ha : 0 ≤ a) (hu : 0 < u) (hv : 0 < v) (hy : ∀ i,0 < y i)
    (hOpt : ∀ a' u' v' y', 0 ≤ a' → 0 ≤ u' → 0 ≤ v' → (∀ i,0 ≤ y' i) →
      a'+u'+v'+(∑ i,y' i)=1 →
      objective q0 q1 q2 β a' u' v' y' ≤ objective q0 q1 q2 β a u v y) :
    2*(u+v)*(a-z)+4*u*v-(q1*u^2+q2*v^2)
        -(4*a*z)/(Fintype.card ι:ℝ)+(2*(∑ i,β i*(y i)^2))/(Fintype.card ι:ℝ)=0 := by
  apply average_stationary a u v z q1 q2 β y hz
  let D := (Fintype.card ι:ℝ)
  have hD : 0 < D := by dsimp [D]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
  have ht₁ : ∀ᶠ t : ℝ in 𝓝 0, -2*u < t := Ioi_mem_nhds (by linarith only [hu])
  have ht₂ : ∀ᶠ t : ℝ in 𝓝 0, -2*v < t := Ioi_mem_nhds (by linarith only [hv])
  have ht₃ : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, t < y i*D := by
    apply Filter.eventually_all.2
    intro i
    exact Iio_mem_nhds (mul_pos (hy i) hD)
  filter_upwards [ht₁,ht₂,ht₃] with t ht₁ ht₂ ht₃
  let y' (i : ι) := y i-t/D
  have hpos (i : ι) : 0 ≤ y' i := sub_nonneg.mpr ((div_le_iff₀ hD).mpr (ht₃ i).le)
  have hsum : (∑ i,y' i)=z-t := by
    unfold y'
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hz]
    change z-D*(t/D)=z-t
    field_simp
  have H := hOpt a (u+t/2) (v+t/2) y' ha (by linarith only [ht₁])
    (by linarith only [ht₂]) hpos (by linarith only [hsum,hm])
  unfold objective at H
  rw [hz,hsum] at H
  change 3*a*((1-a)^2-(u+t/2)^2-(v+t/2)^2)
        +6*(u+t/2)*(v+t/2)*(z-t)+q1*(u+t/2)^3+q2*(v+t/2)^3+
          leafVarValue (3*a) β (fun i => y i-t/(Fintype.card ι : ℝ)) ≤ _
  simp only [zero_div,sub_zero,add_zero]
  linarith only [H]

end P837BookTemplate

namespace P837BookTemplate
open Filter P837BookStationarity
open scoped BigOperators Topology

theorem apex_of_opt {ι : Type*} [Fintype ι]
    {q1 q2 a u v z : ℝ} {β y : ι→ℝ}
    (hz : (∑ i,y i)=z) (hm : a+u+v+z=1)
    (ha : 0 < a) (hu : 0 ≤ u) (hv : 0 ≤ v) (hy : ∀ i,0 ≤ y i)
    (hOpt : ∀ a' u' v' y', 0 ≤ a' → 0 ≤ u' → 0 ≤ v' → (∀ i,0 ≤ y' i) →
      a'+u'+v'+(∑ i,y' i)=1 →
      objective 0 q1 q2 β a' u' v' y' ≤ objective 0 q1 q2 β a u v y) :
    objective 0 q1 q2 β a u v y = (1-a)^2-u^2-v^2-∑ i,(y i)^2 := by
  let b := 1-a
  let C := b^2-u^2-v^2-∑ i,(y i)^2
  let B := 6*u*v*z+q1*u^3+q2*v^3+∑ i,β i*(y i)^3
  let g (t : ℝ) := 3*(1-t*b)*t^2*C+t^3*B
  have hobj (t : ℝ) : objective 0 q1 q2 β (1-t*b) (t*u) (t*v) (fun i => t*y i) = g t := by
    have hs₂ : (∑ i, (t*y i)^2) = t^2*(∑ i, (y i)^2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    have hs₃ : (∑ i, β i*(t*y i)^3) = t^3*(∑ i, β i*(y i)^3) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    unfold objective leafVarValue leafOne
    rw [← Finset.mul_sum, hz, Finset.sum_add_distrib,← Finset.mul_sum,hs₂,hs₃]
    unfold g C B
    ring
  have h1 : 1-1*b=a := by dsimp [b]; ring
  have hag : objective 0 q1 q2 β a u v y=g 1 := by
    have H := hobj 1
    rw [h1] at H
    simpa only [one_mul] using H
  have hlocal : IsLocalMax g 1 := by
    have hpos : ∀ᶠ t : ℝ in 𝓝 1, 0 < 1-t*b := by
      have hc : Continuous (fun t : ℝ => 1-t*b) := by fun_prop
      apply (hc.continuousAt (x:=1)).eventually_const_lt
      change 0 < 1-1*b
      rwa [h1]
    have htp : ∀ᶠ t : ℝ in 𝓝 1, 0 < t := Ioi_mem_nhds zero_lt_one
    filter_upwards [hpos,htp] with t ht ht₁
    have hh : (1-t*b)+(t*u)+(t*v)+(∑ i,t*y i)=1 := by
      rw [← Finset.mul_sum,hz]
      have hb : b=u+v+z := by dsimp [b]; linarith only [hm]
      rw [hb]
      ring
    have H := hOpt (1-t*b) (t*u) (t*v) (fun i => t*y i) ht.le
      (mul_nonneg ht₁.le hu) (mul_nonneg ht₁.le hv) (fun i => mul_nonneg ht₁.le (hy i))
      hh
    rw [hobj,hag] at H
    exact H
  have H := apex_identity hlocal
  change objective 0 q1 q2 β a u v y = C
  rw [hag]
  unfold g
  simpa using H

end P837BookTemplate

namespace P837BookTemplate
open P837BookStationarity P837BookTaylor
open scoped BigOperators

theorem book_upper_full_of_var {ι : Type*} [Fintype ι]
    {q1 q2 a u v z : ℝ} {β y : ι→ℝ}
    (hq1 : q1 ≤ 4/9) (hq2 : q2 ≤ 4/9)
    (hz : (∑ i,y i)=z) (hβ : ∀ i, β i ≤ 4/9) (hy : ∀ i, 0 ≤ y i) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    objective 0 q1 q2 β a u v y ≤ fullBook (4/9) (4/9) a u v z y := by
  have hs := Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_right (hβ i) (pow_nonneg (hy i) 3))
  have hq1' := mul_le_mul_of_nonneg_right hq1 (pow_nonneg hu 3)
  have hq2' := mul_le_mul_of_nonneg_right hq2 (pow_nonneg hv 3)
  unfold objective fullBook
  rw [hz]
  unfold leafVarValue leafValue leafOne
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  linarith only [hs,hq1',hq2']

theorem book_strict_full {ι : Type*} [Fintype ι] [Nonempty ι]
    {q1 q2 a u v z : ℝ} {β y : ι→ℝ}
    (ha : 0 ≤ a) (hu : 0 ≤ u) (hv : 0 ≤ v) (hy : leafFeasible z y) (hm : a+u+v+z=1)
    (hq1 : q1 ≤ 4/9) (hq2 : q2 ≤ 4/9) (hβ : ∀ i, β i ≤ 4/9)
    (hp : (4/9:ℝ) < objective 0 q1 q2 β a u v y) :
    1/5 < a ∧ 0 < u ∧ 0 < v ∧ 0 < z := by
  have hz : 0 ≤ z := by rw [←hy.2]; exact Finset.sum_nonneg (fun i _ => hy.1 i)
  have h' := hp.trans_le (book_upper_full_of_var hq1 hq2 hy.2 hβ hy.1 hu hv)
  have ha' : 1/5 < a := by
    by_contra! h
    exact (not_lt_of_ge (fullBook_small_apex (by norm_num) (by norm_num) ha h hu hv hz hm hy)) h'
  have hρ0 : 0 ≤ (Fintype.card ι:ℝ)⁻¹ := by positivity
  have hρ1 : (Fintype.card ι:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀
    (by exact_mod_cast (show 1 ≤ Fintype.card ι from Fintype.card_pos))
  have hconc := body_concentrated_bound (q₁:=4/9) (q₂:=4/9) le_rfl le_rfl ha hu hv hz hm
  have H := h'.trans_le (fullBook_le_max_reduced hy hz)
  have H' : (4/9:ℝ) < body (Fintype.card ι:ℝ)⁻¹ (4/9) (4/9) a u v z := by
    by_contra! hb
    exact (not_lt_of_ge (max_le hconc hb)) H
  have hf : feasible a (u+v) (u-v) := ⟨ha,by linarith,by linarith,by linarith⟩
  have H'' : (4/9:ℝ) < P (Fintype.card ι:ℝ)⁻¹ (4/9) (4/9) a (u+v) (u-v) := by
    rw [p_eq_body]
    have hU : (u+v+(u-v))/2=u := by ring
    have hV : (u+v-(u-v))/2=v := by ring
    have hZ : 1-a-(u+v)=z := by linarith only [hm]
    simpa only [hU,hV,hZ] using H'
  have hS := strict_of_book_value hρ0 hρ1 (q₁:=4/9) (q₂:=4/9) le_rfl le_rfl hf H''
  exact ⟨ha',by linarith only [hS.2.1],by linarith only [hS.2.2.1],
    by linarith only [hS.2.2.2,hm]⟩

theorem normalized_basic {ι : Type*} [Fintype ι]
    {a u v p : ℝ} {y : ι→ℝ}
    (ha : 1/5 < a) (ha1 : a ≤ 1) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hp : (4/9:ℝ) < p) (hEq : p=(1-a)^2-u^2-v^2-∑ i,(y i)^2) :
    a < 1/3 ∧ u+v < 2/3 := by
  have hnon : 0 ≤ ∑ i,(y i)^2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  constructor
  · by_contra! ha'
    have hB := pow_le_pow_left₀ (sub_nonneg.mpr ha1) (show 1-a ≤ 2/3 by linarith only [ha']) 2
    nlinarith only [hB,hnon,hEq,hp,sq_nonneg u,sq_nonneg v]
  · by_contra! hs
    have hB := pow_le_pow_left₀ (sub_nonneg.mpr ha1) (show 1-a ≤ 4/5 by linarith only [ha]) 2
    have hS := pow_le_pow_left₀ (show (0:ℝ) ≤ 2/3 by norm_num) hs 2
    nlinarith only [hB,hS,hEq,hp,hnon,sq_nonneg (u-v)]

theorem book_ratio_lemma {ι : Type*} [Fintype ι] [Nonempty ι]
    {q1 q2 a u v z : ℝ} {β y : ι→ℝ}
    (hD : 10 ≤ Fintype.card ι)
    (ha : 0 ≤ a) (hu : 0 ≤ u) (hv : 0 ≤ v) (hy : leafFeasible z y) (hm : a+u+v+z=1)
    (hq1 : 0 ≤ q1 ∧ q1 ≤ 4/9) (hq2 : 0 ≤ q2 ∧ q2 ≤ 4/9)
    (hβ : ∀ i, 0 ≤ β i ∧ β i ≤ 4/9)
    (hp : (4/9:ℝ) < objective 0 q1 q2 β a u v y)
    (hOpt : ∀ a' u' v' y', 0 ≤ a' → 0 ≤ u' → 0 ≤ v' → (∀ i,0 ≤ y' i) →
      a'+u'+v'+(∑ i,y' i)=1 →
      objective 0 q1 q2 β a' u' v' y' ≤ objective 0 q1 q2 β a u v y) :
    (∀ i, (3:ℝ)/(10*(Fintype.card ι:ℝ)) < y i) ∧
    (∀ i j, (y i)^3 < ((10/9:ℝ)^3)*(y j)^3) := by
  let D : ℝ := Fintype.card ι
  have hd : 10 ≤ D := by dsimp [D]; exact_mod_cast hD
  have hd0 : 0 < D := by linarith only [hd]
  have hd1 : 0 < D-1 := by linarith only [hd]
  obtain ⟨ha',hu',hv',hz'⟩ := book_strict_full ha hu hv hy hm hq1.2 hq2.2
    (fun i => (hβ i).2) hp
  have hzU : z < 4/5 := by linarith only [ha',hm,hu,hv]
  have hap := apex_of_opt hy.2 hm ((by norm_num : (0:ℝ) < 1/5).trans ha') hu hv hy.1 hOpt
  obtain ⟨haU,hsU⟩ := normalized_basic ha' (by linarith only [hm,hu,hv,hz']) hu hv hp hap
  have hcommon := common_diff_of_opt hy.2 hm ha hu' hv' hy.1 hOpt
  have hc := (small_common_discrepancy ha hu' hv' hz'.le hm hsU hq1.1 hq2.1 hq1.2 hq2.2 hcommon).2
  have hleaves := replace_leaves_max hy.2 hm ha hu hv hOpt
  have hsmall : 3*(4/9:ℝ)*z < 2*(3*a) := by linarith only [hzU,ha']
  have hy' := (leaf_positive_stationary hy hz' hβ hsmall hleaves).1
  have havg := avg_of_opt hy.2 hm ha hu' hv' hy' hOpt
  let E := 4*u*v-(q1*u^2+q2*v^2)+(2*∑ i,β i*(y i)^2)/D
  have he₀ : 0 ≤ (2*∑ i,β i*(y i)^2)/D := by
    apply div_nonneg (mul_nonneg (by norm_num) _) hd0.le
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hβ i).1 (sq_nonneg _))
  have he : (3/4)*(u+v)^2 < E := by dsimp [E]; linarith only [hc,he₀]
  have hzL : 1/3 < z := by
    apply book_leaf_mass_third ha' haU hz'.le (add_pos hu' hv')
      (by linarith only [hm]) hd (show 0 ≤ E by nlinarith only [he,sq_nonneg (u+v)]) ?_ he
    dsimp [E]
    linarith only [havg]
  obtain ⟨m,hM,hr⟩ := leaf_bounded_ratio (A:=3*a) hy hz' (by norm_num : (0:ℝ) < 4/9)
    hβ hsmall hleaves (by omega)
  let K := (4/9:ℝ)/(2*(3*a)/3)
  have ha0 : 0 < a := by linarith only [ha']
  have hK : 0 < K := by dsimp [K]; positivity
  have hKz : K*z < 8/9 := by
    dsimp [K]
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (by positivity : 0 < 2*(3*a)/3)).2
    linarith only [ha',hzU]
  have hk : K*(z/(D-1)) < 8/81 := by
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hd1).2
    linarith only [hKz,hd]
  have hm0 : 0 < y m := hy' m
  have hlow (i : ι) : (73/81:ℝ)*y m < y i := by
    apply lt_trans _ (hr i).2.1
    have hh := mul_lt_mul_of_pos_right (show (73/81:ℝ) < 1-K*(z/(D-1)) by linarith only [hk]) hm0
    simpa only [mul_comm (y m)] using hh
  constructor
  · intro i
    have hcoeff : (73/81:ℝ) < 1-K*(z/(D-1)) := by linarith only [hk]
    have hdZ : 0 < z/D := div_pos hz' hd0
    have hh := (mul_lt_mul_of_pos_left hcoeff hdZ).trans (hr i).2.2
    apply lt_trans _ hh
    calc
      (3:ℝ)/(10*D) = (3/10)/D := by rw [div_div]
      _ < (z*(73/81))/D := (div_lt_div_iff_of_pos_right hd0).2 (by linarith only [hzL])
      _ = _ := by ring
  · intro i j
    have hpj := hlow j
    have hM' : y m < (10/9:ℝ)*y j := by
      nlinarith only [hpj,hy' j]
    have hi := (hr i).1.trans_lt hM'
    have H := pow_lt_pow_left₀ hi (hy' i).le (by decide : 3≠0)
    rw [mul_pow] at H
    exact H

end P837BookTemplate

namespace P837BookTemplate
open P837Glue P837Range P837Substitution P837BookStationarity
open scoped BigOperators

theorem book_optimum_ratio_actual (D : ℕ) (hD : 10 ≤ D) (q w : ℕ→ℝ)
    (h0 : q 0=0) (h1 : 0 ≤ q 1 ∧ q 1 ≤ 4/9) (h2 : 0 ≤ q 2 ∧ q 2 ≤ 4/9)
    (hβ : ∀ i∈leaves D, 0 ≤ q i ∧ q i ≤ 4/9)
    (hw : Weights (verts D) w)
    (hmax : ∀ v, Weights (verts D) v → functional (verts D) (book D) q v ≤
      functional (verts D) (book D) q w)
    (hp : (4/9:ℝ) < functional (verts D) (book D) q w) :
    (∀ i∈leaves D, 3/(10*(D:ℝ)) < w i) ∧
    ∀ i∈leaves D, ∀ j∈leaves D, (w i)^3 < ((10/9:ℝ)^3)*(w j)^3 := by
  let α := ↑(leaves D)
  let y : α → ℝ := leafArray D w
  let β : α → ℝ := leafArray D q
  let z := ∑ i∈leaves D,w i
  have hcard : Fintype.card α = D := by dsimp [α]; rw [Fintype.card_coe,leaves_card]
  have hA : 0 ≤ w 0 := hw.1 _ (by simp [verts])
  have hU : 0 ≤ w 1 := hw.1 _ (by simp [verts,bottom])
  have hV : 0 ≤ w 2 := hw.1 _ (by simp [verts,bottom])
  have hY : leafFeasible z y := ⟨fun i => hw.1 _ (by simp [verts,bottom,i.property]),sum_leafArray D w⟩
  have hsum := hw.2
  rw [total_verts D] at hsum
  have hq (i : α) : 0 ≤ β i ∧ β i ≤ 4/9 := hβ i.val i.property
  letI : Nonempty α := Fintype.card_pos_iff.mp (by rw [hcard]; omega)
  have hopt := actual_isOptimum_parts D q hw hmax
  rw [h0] at hopt
  rw [full_book_generation D q hw,h0] at hp
  have hP : (4/9:ℝ) < objective 0 (q 1) (q 2) β (w 0) (w 1) (w 2) y := by
    unfold objective
    rw [hY.2]
    exact hp
  have h := book_ratio_lemma (show 10 ≤ Fintype.card α by rwa [hcard]) hA hU hV hY
    hsum h1 h2 hq hP hopt
  rw [hcard] at h
  exact ⟨fun i hi => h.1 ⟨i,hi⟩, fun i hi j hj => h.2 ⟨i,hi⟩ ⟨j,hj⟩⟩

end P837BookTemplate

namespace P837BookRow
open P837BookAudit P837BookTemplate P837Substitution P837BookStationarity P837BookTaylor P837Range P837Star

theorem beta_real_range (m : ℕ) : (0:ℝ) ≤ (beta m:ℝ) ∧ (beta m:ℝ) ≤ 4/9 := by
  by_cases hm : m=0
  · subst m
    norm_num [beta,base]
  · have hm' : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have hm'' : (0:ℝ) < m := by linarith only [hm']
    unfold beta base
    simp only [if_neg hm,Rat.cast_mul,Rat.cast_sub,Rat.cast_div,Rat.cast_one,
      Rat.cast_natCast,Rat.cast_ofNat]
    have hI := inv_le_one_of_one_le₀ hm'
    have hI₀ := inv_nonneg.mpr hm''.le
    simp only [one_div]
    constructor <;> linarith only [hI,hI₀]

theorem beta_in_spectrum (m : ℕ) : (beta m:ℝ) ∈ Spectrum := by
  by_cases hm : m=0
  · subst m
    have h0 : ((beta 0:ℚ):ℝ) = 4/9 := by norm_num [beta,base]
    rw [h0]
    exact four_ninths_mem_spectrum
  · have he : (beta m:ℝ) = P837Star.level m := by
      unfold beta base P837Star.level
      simp only [if_neg hm,Rat.cast_mul,Rat.cast_sub,Rat.cast_div,Rat.cast_natCast,
        Rat.cast_ofNat,Rat.cast_one]
      rw [one_div]
    rw [he]
    exact star_mem_spectrum m (Nat.pos_of_ne_zero hm)

theorem row_actual_window (r : Row) (hr : r.Good) {p : ℝ}
    (hpL : (r.lo:ℝ) ≤ p) (hpR : p ≤ (r.hi:ℝ)) :
    let O := optimum (verts r.D) (verts_nonempty r.D) (book r.D) (P837BookTemplate.valid r.D)
      (coeff r.D (q1 r) (q2 r))
    O-(width r:ℝ) ≤ p ∧ p ≤ O := by
  have hD : 0 < r.D := by have := hr.1; omega
  have hQ1 := (beta_real_range r.m).2
  have hQ2 := (beta_real_range r.n).2
  have ha : (0:ℝ) < r.a := Rat.cast_pos.mpr hr.2.1
  have hu : (0:ℝ) < r.u := Rat.cast_pos.mpr hr.2.2.1
  have hv : (0:ℝ) < r.v := Rat.cast_pos.mpr hr.2.2.2.1
  have hz : (0:ℝ) < r.z := Rat.cast_pos.mpr hr.2.2.2.2.1
  have hs : (r.a:ℝ)+r.u+r.v+r.z=1 := by exact_mod_cast hr.2.2.2.2.2.1
  have hf : feasible (a r) (s r) (d r) := by
    unfold feasible a s d
    exact ⟨ha.le,by linarith,by linarith,by linarith⟩
  have hhi : (4/9:ℝ) < (r.hi:ℝ) := by
    have hq : ((4/9:ℚ):ℝ) < (r.hi:ℝ) := Rat.cast_lt.mpr hr.2.2.2.2.2.2.1
    simpa only [Rat.cast_div,Rat.cast_ofNat] using hq
  obtain ⟨X,hL,hU,hchart⟩ := bounds r hr hQ1 hQ2
  obtain ⟨hOL,hOU⟩ := optimum_bounds hD hQ1 hQ2 hf hhi (hi_cast r) hL hU hchart
  change optimum (verts r.D) (verts_nonempty r.D) (book r.D) (P837BookTemplate.valid r.D)
      (coeff r.D (beta r.m : ℝ) (beta r.n : ℝ))-(width r:ℝ) ≤ p ∧
    p ≤ optimum (verts r.D) (verts_nonempty r.D) (book r.D) (P837BookTemplate.valid r.D)
      (coeff r.D (beta r.m : ℝ) (beta r.n : ℝ))
  exact ⟨by linarith only [hOU,hpL],hpR.trans hOL⟩

end P837BookRow

namespace P837BookCrossing

theorem lower_mass_cost {ι : Type*} (S : Finset ι) (mass : ι → ℝ) (β ell : ℝ)
    (hS : S.Nonempty) (hβ : 0 < β) (hell : 0 ≤ ell)
    (hmass : ∀ i ∈ S, ell < mass i) :
    β*(S.card:ℝ)*ell^3 < β*∑ i ∈ S, (mass i)^3 := by
  have h := Finset.sum_lt_sum_of_nonempty hS
    (f := fun _ : ι => ell^3) (g := fun i : ι => (mass i)^3)
    (fun i hi => pow_lt_pow_left₀ (hmass i hi) hell (by decide : (3:ℕ) ≠ 0))
  have hh : (S.card:ℝ)*ell^3 < ∑ i ∈ S, (mass i)^3 := by simpa using h
  simpa only [mul_assoc] using mul_lt_mul_of_pos_left hh hβ

theorem first_crossing_of_mass_cost {ι W : Type*} (S : Finset ι) (cut : ℕ)
    (F : ℕ → ℝ) (uniformObj : W → ℝ) (leaf : W → ι → ℝ) (ok : W → Prop)
    (β ell baseline p : ℝ)
    (hS : S.Nonempty) (hβ : 0 < β) (hell : 0 ≤ ell)
    (hbase : baseline < p) (hstart : p ≤ F 0)
    (hwidth : F 0-β*(S.card:ℝ)*ell^3 ≤ p)
    (hupper : ∀ w, ok w → uniformObj w ≤ F 0)
    (hopt : baseline < F cut →
      ∃ w, ok w ∧ F cut = uniformObj w - β*∑ i ∈ S, (leaf w i)^3 ∧
        ∀ i ∈ S, ell < leaf w i) :
    p = F 0 ∨ ∃ j < cut, F (j+1) ≤ p ∧ p < F j := by
  classical
  have hEnd : F cut ≤ p := by
    by_contra! h
    obtain ⟨w,hw,he,hm⟩ := hopt (hbase.trans h)
    have hc := lower_mass_cost S (leaf w) β ell hS hβ hell hm
    have hu := hupper w hw
    linarith only [h,hc,hu,he,hwidth]
  by_cases heq : p = F 0
  · exact Or.inl heq
  · right
    have hp0 : p < F 0 := lt_of_le_of_ne hstart heq
    have hex : ∃ j, F j ≤ p := ⟨cut,hEnd⟩
    let m := Nat.find hex
    have hm : F m ≤ p := Nat.find_spec hex
    have hmcut : m ≤ cut := Nat.find_min' hex hEnd
    have hm0 : 0 < m := by
      by_contra! h
      have hz : m=0 := by omega
      rw [hz] at hm
      exact (not_le.mpr hp0) hm
    let j := m-1
    have hj : j < m := by dsimp [j]; omega
    have hsucc : j+1=m := by dsimp [j]; omega
    refine ⟨j,hj.trans_le hmcut,?_,?_⟩
    · simpa only [hsucc] using hm
    · exact lt_of_not_ge (Nat.find_min hex hj)

noncomputable def width (D : ℕ) : ℝ :=
  3*((D-7:ℕ):ℝ)/(250*(D:ℝ)^3)

noncomputable def leafMin (D : ℕ) : ℝ := 3/(10*(D:ℝ))

def topDeleted (D : ℕ) (hD : 10 ≤ D) : Finset (Fin D) :=
  Finset.Iio (⟨D-7,by omega⟩ : Fin D)

def controls (D j : ℕ) (hD : 10 ≤ D) (hj : j < D-7) : Finset (Fin D) :=
  Finset.Ico (⟨j,by omega⟩ : Fin D) (⟨D-1,by omega⟩ : Fin D)

theorem width_eq_cost (D : ℕ) (hD : 10 ≤ D) :
    width D = (4/9)*((topDeleted D hD).card:ℝ)*leafMin D^3 := by
  have hD0 : (D:ℝ) ≠ 0 := by exact_mod_cast (by omega : D≠0)
  have hcard : (topDeleted D hD).card = D-7 := by simp [topDeleted]
  rw [hcard]
  unfold width leafMin
  field_simp [hD0]
  <;> ring

theorem controls_spec (D j : ℕ) (hD : 10 ≤ D) (hj : j < D-7) :
    (controls D j hD hj).card = D-1-j ∧ 7 ≤ (controls D j hD hj).card ∧
    (⟨j,by omega⟩ : Fin D) ∈ controls D j hD hj ∧
    (∀ i ∈ controls D j hD hj, j ≤ i.val ∧ i.val < D-1) ∧
    (⟨D-1,by omega⟩ : Fin D) ∉ controls D j hD hj := by
  have hcard : (controls D j hD hj).card = D-1-j := by simp [controls]
  have hlast : j < D-1 := by omega
  refine ⟨hcard,by rw [hcard]; omega,?_,?_,?_⟩
  · simp [controls, hlast]
  · intro i hi
    simpa only [controls, Finset.mem_Ico, Fin.le_def, Fin.lt_def] using hi
  · simp [controls]

theorem covered_book_crosses {W : Type*} (D : ℕ) (hD : 10 ≤ D) (F : ℕ → ℝ)
    (uniformObj : W → ℝ) (leaf : W → Fin D → ℝ) (ok : W → Prop)
    (lower upper p : ℝ) (hbase : (4/9:ℝ) < p)
    (hrowlo : upper-width D ≤ p) (hrowhi : p ≤ lower)
    (hlo : lower ≤ F 0) (hup : F 0 ≤ upper)
    (hupper : ∀ w, ok w → uniformObj w ≤ F 0)
    (hopt : (4/9:ℝ) < F (D-7) →
      ∃ w, ok w ∧ F (D-7) = uniformObj w -
        (4/9)*∑ i ∈ topDeleted D hD, (leaf w i)^3 ∧
        ∀ i ∈ topDeleted D hD, leafMin D < leaf w i) :
    p = F 0 ∨ ∃ (j : ℕ) (hj : j < D-7),
      F (j+1) ≤ p ∧ p < F j ∧ j ≤ D-8 ∧ 7 ≤ (controls D j hD hj).card ∧
        (∀ i ∈ controls D j hD hj, j ≤ i.val ∧ i.val < D-1) := by
  have hS : (topDeleted D hD).Nonempty := by
    apply Finset.card_pos.mp
    simp [topDeleted]
    omega
  have hell : 0 ≤ leafMin D := by unfold leafMin; positivity
  have hwidth : F 0 - (4/9)*((topDeleted D hD).card:ℝ)*leafMin D^3 ≤ p := by
    rw [← width_eq_cost D hD]
    linarith only [hup,hrowlo]
  rcases first_crossing_of_mass_cost (topDeleted D hD) (D-7) F uniformObj leaf ok
      (4/9) (leafMin D) (4/9) p hS (by norm_num) hell hbase (hrowhi.trans hlo) hwidth hupper hopt
    with h | ⟨j,hj,hnext,hprev⟩
  · exact Or.inl h
  · exact Or.inr ⟨j,hj,hnext,hprev,by omega,(controls_spec D j hD hj).2.1,
      (controls_spec D j hD hj).2.2.2.1⟩

end P837BookCrossing


end PMCombined2

/- Proof module: Round. -/
section PMCombined3

namespace P837Transfer

noncomputable def a : ℝ := 4/9
noncomputable def κ : ℝ := 1000/729
noncomputable def upIndex (x : ℝ) : ℕ := ⌈1/x⌉₊
noncomputable def downIndex (x : ℝ) : ℕ := ⌊1/x⌋₊
noncomputable def upError (x : ℝ) : ℝ := x-1/(upIndex x:ℝ)
noncomputable def downError (x : ℝ) : ℝ := 1/(downIndex x:ℝ)-x
noncomputable def curve (x : ℝ) : ℝ := x^2/(1+x)
noncomputable def beta (m : ℕ) : ℝ := a*(1-1/(m:ℝ))

theorem curve_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : curve x ≤ curve y := by
  have hy := hx.trans h
  unfold curve
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have hh := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ y+x+x*y by positivity)
  nlinarith only [hh]

theorem up_round {x : ℝ} (hx : 0 < x) :
    1 ≤ upIndex x ∧ 0 ≤ upError x ∧ upError x ≤ curve x ∧
    beta (upIndex x) = a*(1-x)+a*upError x := by
  have hi : 0 < 1/x := by positivity
  have hl : 1/x ≤ (upIndex x:ℝ) := Nat.le_ceil _
  have hu : (upIndex x:ℝ) < 1/x+1 := Nat.ceil_lt_add_one hi.le
  have hp : 0 < (upIndex x:ℝ) := hi.trans_le hl
  have hpN : 0 < upIndex x := by exact_mod_cast hp
  have h0 : 0 ≤ upError x := by
    unfold upError
    apply sub_nonneg.mpr
    have h := one_div_le_one_div_of_le hi hl
    simpa using h
  have hC : upError x ≤ curve x := by
    have h := one_div_le_one_div_of_le hp hu.le
    unfold upError curve
    have he : x - 1/(1/x+1) = x^2/(1+x) := by
      field_simp [hx.ne',show 1+x ≠ 0 by positivity] <;> ring
    rw [← he]
    linarith only [h]
  exact ⟨hpN,h0,hC,by unfold beta upError; ring⟩

theorem upError_le_curve {x : ℝ} (hx : 0 ≤ x) : upError x ≤ curve x := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simp [upError,curve]
  · exact (up_round h).2.2.1

theorem upError_first {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) : upError x ≤ 1/2 := by
  exact (upError_le_curve hx).trans ((curve_mono hx h1).trans (by norm_num [curve]))

theorem upError_second {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 11/16) : upError x ≤ 3/16 := by
  by_cases h : x ≤ 1/2
  · exact (upError_le_curve hx).trans ((curve_mono hx h).trans (by norm_num [curve]))
  · have hx0 : 0 < x := by linarith
    have hhi : 1/x ≤ (2:ℝ) := (div_le_iff₀ hx0).2 (by linarith)
    have hlo : (1:ℝ) < 1/x := (lt_div_iff₀ hx0).2 (by linarith)
    have hu : upIndex x ≤ 2 := Nat.ceil_le.mpr (by simpa using hhi)
    have he : 1 < upIndex x := by
      have hcast : (1:ℝ) < (upIndex x:ℝ) := hlo.trans_le (Nat.le_ceil _)
      exact_mod_cast hcast
    have htwo : upIndex x = 2 := by omega
    unfold upError
    rw [htwo]
    norm_num
    linarith

theorem down_round {x : ℝ} (hx : 0 < x) (h1 : x < 1) :
    1 ≤ downIndex x ∧ 0 ≤ downError x ∧ downError x ≤ x^2/(1-x) ∧
    beta (downIndex x) = a*(1-x)-a*downError x := by
  have hi : 0 < 1/x := by positivity
  have hb : 0 < 1/x-1 := by
    have h : (1:ℝ) < 1/x := (lt_div_iff₀ hx).2 (by simpa)
    linarith
  have hl : 1/x < (downIndex x:ℝ)+1 := Nat.lt_floor_add_one _
  have hu : (downIndex x:ℝ) ≤ 1/x := Nat.floor_le hi.le
  have hp : 0 < (downIndex x:ℝ) := by linarith
  have hpN : 0 < downIndex x := by exact_mod_cast hp
  have h0 : 0 ≤ downError x := by
    unfold downError
    apply sub_nonneg.mpr
    have h := one_div_le_one_div_of_le hp hu
    simpa using h
  have hC : downError x ≤ x^2/(1-x) := by
    have hm : 1/x-1 ≤ (downIndex x:ℝ) := by linarith
    have hh := one_div_le_one_div_of_le hb hm
    have he : 1/(1/x-1)-x = x^2/(1-x) := by
      have h1' : 1-x ≠ 0 := sub_ne_zero.mpr h1.ne'
      field_simp [hx.ne',h1'] <;> ring
    rw [← he]
    unfold downError
    linarith only [hh]
  exact ⟨hpN,h0,hC,by unfold beta downError; ring⟩

theorem downError_bound {x : ℝ} (hx : 0 ≤ x) (h1 : x < 1) :
    downError x ≤ x^2/(1-x) := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simp [downError,downIndex]
  · exact (down_round h h1).2.2.1

theorem compensation_cap {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    κ*upError x ≤ 1 := by
  have h := mul_le_mul_of_nonneg_left (upError_first hx hx1) (by norm_num [κ] : 0 ≤ κ)
  exact h.trans (by norm_num [κ])

end P837Transfer
end PMCombined3

/- Proof module: Recur. -/
section PMCombined4

namespace P837Transfer

theorem sequence_domain (x : ℕ → ℝ) (N : ℕ)
    (h0 : x 0 ≤ 1) (hn : ∀ j ≤ N, 0 ≤ x j)
    (hs : ∀ j < N, x (j+1) ≤ κ*upError (x j)) :
    ∀ j ≤ N, x j ≤ 1 := by
  intro j
  induction j with
  | zero => exact fun _ => h0
  | succ j ih =>
      intro hj
      have hj' : j < N := by omega
      exact (hs j hj').trans (compensation_cap (hn j hj'.le) (ih hj'.le))

theorem half_range_quadratic {x : ℝ} (hx : 0 ≤ x) (h : κ*x ≤ 1/10) :
    2*κ*a*downError x ≤ (κ*x)^2 := by
  have hκ : 0 < κ := by norm_num [κ]
  have hx1 : x < 1 := by
    by_contra! hh
    have ht := mul_le_mul_of_nonneg_left hh hκ.le
    norm_num [κ] at h ht
    linarith only [h,ht]
  have hc : 2*a ≤ κ-κ*x := by
    norm_num [a,κ] at h ⊢
    linarith only [h]
  have hden : 0 < κ-κ*x := by
    have hh : 0 < 2*a := by norm_num [a]
    exact hh.trans_le hc
  calc
    _ ≤ 2*κ*a*(x^2/(1-x)) :=
      mul_le_mul_of_nonneg_left (downError_bound hx hx1) (by norm_num [κ,a])
    _ = (2*a/(κ-κ*x))*(κ*x)^2 := by
      field_simp [hκ.ne', sub_ne_zero.mpr hx1.ne', hden.ne'] <;> ring
    _ ≤ 1*(κ*x)^2 := mul_le_mul_of_nonneg_right
      ((div_le_iff₀ hden).2 (by simpa only [one_mul] using hc)) (sq_nonneg _)
    _ = _ := one_mul _

theorem recurrence_decay (x : ℕ → ℝ) (N : ℕ) (hN : 3 ≤ N)
    (h0 : x 0 ≤ 1) (hn : ∀ j ≤ N, 0 ≤ x j)
    (hs : ∀ j < N, x (j+1) ≤ κ*upError (x j)) :
    κ*x N < (1/10:ℝ) ^ (2^(N-3):ℕ) ∧
      2*κ*a*downError (x N) < (1/10:ℝ) ^ (2^(N-2):ℕ) := by
  have hκ : 0 < κ := by norm_num [κ]
  have hdom := sequence_domain x N h0 hn hs
  have h1 : x 1 ≤ κ/2 := by
    have h := mul_le_mul_of_nonneg_left (upError_first (hn 0 (by omega)) h0) hκ.le
    have hh := (hs 0 (by omega)).trans h
    linarith only [hh]
  have h2 : x 2 ≤ (33/128:ℝ) := by
    have h1' : x 1 ≤ (11/16:ℝ) := h1.trans (by norm_num [κ])
    have hh := mul_le_mul_of_nonneg_left (upError_second (hn 1 (by omega)) h1') hκ.le
    exact ((hs 1 (by omega)).trans hh).trans (by norm_num [κ])
  have h3 : κ*x 3 < (1/10:ℝ) := by
    have hh := (hs 2 (by omega)).trans
      (mul_le_mul_of_nonneg_left
        ((upError_le_curve (hn 2 (by omega))).trans (curve_mono (hn 2 (by omega)) h2)) hκ.le)
    exact (mul_le_mul_of_nonneg_left hh hκ.le).trans_lt (by norm_num [κ,curve])
  have hstep (j : ℕ) (hj : j < N) : κ*x (j+1) ≤ (κ*x j)^2 := by
    have hx := hn j hj.le
    have hv : curve (x j) ≤ (x j)^2 := by
      unfold curve
      apply (div_le_iff₀ (by positivity : 0 < 1+x j)).2
      nlinarith only [mul_nonneg (sq_nonneg (x j)) hx]
    have hh := (hs j hj).trans (mul_le_mul_of_nonneg_left ((upError_le_curve hx).trans hv) hκ.le)
    have hmul := mul_le_mul_of_nonneg_left hh hκ.le
    nlinarith only [hmul]
  have hiter (j : ℕ) : 3+j ≤ N → κ*x (3+j) < (1/10:ℝ)^(2^j:ℕ) := by
    induction j with
    | zero =>
      intro _
      simpa using h3
    | succ j ih =>
      intro hj
      have hj' : 3+j < N := by omega
      have hu : 0 ≤ κ*x (3+j) := mul_nonneg hκ.le (hn (3+j) hj'.le)
      have hh := pow_lt_pow_left₀ (ih hj'.le) hu (by decide : (2:ℕ) ≠ 0)
      have he : ((1/10:ℝ)^(2^j:ℕ))^2 = (1/10:ℝ)^(2^(j+1):ℕ) := by
        rw [← pow_mul, pow_succ]
      rw [he] at hh
      exact (hstep (3+j) hj').trans_lt hh
  have hev : 3+(N-3)=N := by omega
  have hlast : κ*x N < (1/10:ℝ)^(2^(N-3):ℕ) := by simpa only [hev] using hiter (N-3) hev.le
  refine ⟨hlast,?_⟩
  have hpos : 0 ≤ κ*x N := mul_nonneg hκ.le (hn N le_rfl)
  have hone : (1:ℕ) ≤ 2^(N-3) := Nat.one_le_pow _ _ (by decide)
  have hpow : (1/10:ℝ)^(2^(N-3):ℕ) ≤ 1/10 := by
    simpa only [pow_one] using (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/10)
      (by norm_num : (1/10:ℝ) ≤ 1) hone)
  refine (half_range_quadratic (hn N le_rfl) (hlast.le.trans hpow)).trans_lt ?_
  have hh := pow_lt_pow_left₀ hlast hpos (by decide : (2:ℕ) ≠ 0)
  have he : N-2 = (N-3)+1 := by omega
  rw [← pow_mul, ← pow_succ, ← he] at hh
  exact hh

theorem seven_controls (x : ℕ → ℝ)
    (h0 : x 0 ≤ 1) (hn : ∀ j ≤ 6, 0 ≤ x j)
    (hs : ∀ j < 6, x (j+1) ≤ κ*upError (x j)) :
    2*κ*a*downError (x 6) < 1/(10:ℝ)^15 := by
  exact (recurrence_decay x 6 (by decide) h0 hn hs).2.trans (by norm_num)

theorem pow_tenth_le_exp_neg (m : ℕ) :
    (1/10:ℝ)^m ≤ Real.exp (-(m:ℝ)) := by
  have hbase : (1/10:ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _)
      (Real.exp_one_lt_three.le.trans (by norm_num))
  calc
    _ ≤ Real.exp (-1)^m := pow_le_pow_left₀ (by norm_num) hbase m
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

theorem recurrence_decay_exp (x : ℕ → ℝ) (N m : ℕ) (hN : 3 ≤ N)
    (hNM : m ≤ 2^(N-2))
    (h0 : x 0 ≤ 1) (hn : ∀ j ≤ N, 0 ≤ x j)
    (hs : ∀ j < N, x (j+1) ≤ κ*upError (x j)) :
    2*κ*a*downError (x N) < Real.exp (-(m:ℝ)) := by
  have h := (recurrence_decay x N hN h0 hn hs).2
  have hh := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/10)
    (by norm_num : (1/10:ℝ) ≤ 1) hNM
  exact h.trans_le (hh.trans (pow_tenth_le_exp_neg m))

theorem thirtyfour_controls (x : ℕ → ℝ)
    (h0 : x 0 ≤ 1) (hn : ∀ j ≤ 33, 0 ≤ x j)
    (hs : ∀ j < 33, x (j+1) ≤ κ*upError (x j)) :
    2*κ*a*downError (x 33) < Real.exp (-1000000000) := by
  have hindex : (1000000000:ℕ) ≤ 2^(33-2) := by decide
  have hh := recurrence_decay_exp x 33 1000000000 (by decide) hindex h0 hn hs
  exact hh

end P837Transfer
end PMCombined4

/- Proof module: Chain. -/
section PMCombined5

namespace P837Transfer

theorem reserve_trade {d ε old reserved : ℝ} (hd : 0 ≤ d)
    (hr : 0 ≤ reserved) (hRatio : old ≤ κ*reserved) (hBudget : 2*κ*d ≤ ε) :
    0 ≤ -d*old+(ε/2)*reserved := by
  have h1 := mul_le_mul_of_nonneg_left hRatio hd
  have h2 := mul_le_mul_of_nonneg_right hBudget hr
  nlinarith only [h1,h2]

theorem finite_transfer {S : Type*} (Active : ℕ → S → ℝ → Prop) (Finished : S → Prop)
    (N : ℕ) (ε : ℝ)
    (hsize : (N = 6 ∧ 1/(10:ℝ)^15 ≤ ε) ∨ (N = 33 ∧ Real.exp (-1000000000) ≤ ε))
    (initial : ∃ s x, Active 0 s x ∧ 0 ≤ x ∧ x ≤ 1)
    (step : ∀ j < N, ∀ s x, Active j s x → 0 ≤ x → x ≤ 1 →
      (∃ s', Finished s') ∨
      (∃ s' y, Active (j+1) s' y ∧ 0 ≤ y ∧ y ≤ κ*upError x))
    (last : ∀ s x, Active N s x → 0 ≤ x → x < 1 →
      2*κ*a*downError x < ε → ∃ s', Finished s') :
    ∃ s, Finished s := by
  classical
  have reach (j : ℕ) : j ≤ N → (∃ s, Finished s) ∨
      (∃ (s : S) (xs : ℕ → ℝ), Active j s (xs j) ∧ xs 0 ≤ 1 ∧
        (∀ i ≤ j, 0 ≤ xs i) ∧ (∀ i < j, xs (i+1) ≤ κ*upError (xs i))) := by
    induction j with
    | zero =>
      intro _
      right
      obtain ⟨s,x,hs,h0,h1⟩ := initial
      refine ⟨s,fun _ => x,hs,h1,fun _ _ => h0,?_⟩
      intro i hi
      omega
    | succ j ih =>
      intro hj
      have hj' : j < N := by omega
      rcases ih hj'.le with hdone | ⟨s,xs,hs,hx0,hxn,hxs⟩
      · exact Or.inl hdone
      have hdom := sequence_domain xs j hx0 hxn hxs j le_rfl
      rcases step j hj' s (xs j) hs (hxn j le_rfl) hdom with hdone | ⟨s',x',hs',hx',hrec⟩
      · exact Or.inl hdone
      · right
        let ys : ℕ → ℝ := fun i => if i = j+1 then x' else xs i
        refine ⟨s',ys,?_,?_,?_,?_⟩
        · simpa [ys,Nat.succ_eq_add_one] using hs'
        · simpa [ys,show 0 ≠ j+1 by omega] using hx0
        · intro i hi
          by_cases he : i = j+1
          · simpa [ys,he] using hx'
          · simpa [ys,he] using hxn i (by omega)
        · intro i hi
          by_cases he : i = j
          · subst i
            simpa [ys,show j ≠ j+1 by omega] using hrec
          · simpa [ys,he,show i ≠ j+1 by omega,show i+1 ≠ j+1 by omega]
              using hxs i (by omega)
  rcases reach N le_rfl with hdone | ⟨s,xs,ha,hx0,hxn,hxs⟩
  · exact hdone
  have hN : 3 ≤ N := by rcases hsize with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
  have hLast : xs N < 1 := by
    have h := (recurrence_decay xs N hN hx0 hxn hxs).1
    have hpow : (1/10:ℝ)^(2^(N-3):ℕ) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hb := h.trans_le hpow
    have hk : (1:ℝ) ≤ κ := by norm_num [κ]
    have ht := mul_le_mul_of_nonneg_right hk (hxn N le_rfl)
    simpa only [one_mul] using ht.trans_lt hb
  have hError : 2*κ*a*downError (xs N) < ε := by
    rcases hsize with ⟨rfl,he⟩ | ⟨rfl,he⟩
    · exact (seven_controls xs hx0 hxn hxs).trans_le he
    · exact (thirtyfour_controls xs hx0 hxn hxs).trans_le he
  exact last s (xs N) ha (hxn N le_rfl) hLast hError

end P837Transfer
end PMCombined5

/- Proof module: Normalize. -/
section PMCombined6

namespace P837Transfer

def Allowed (v : ℝ) : Prop := ∃ m : ℕ, v = beta m

theorem allowed_base : Allowed a := ⟨0, by simp [beta]⟩
theorem allowed_zero : Allowed 0 := ⟨1, by simp [beta]⟩

theorem beta_bounds (m : ℕ) : 0 ≤ beta m ∧ beta m ≤ a := by
  have ha : 0 ≤ a := by norm_num [a]
  refine ⟨?_,?_⟩
  · by_cases hm : m = 0
    · simp [hm,beta,ha]
    · have h1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      have h : (1:ℝ)/(m:ℝ) ≤ 1 := (div_le_iff₀ (by linarith : 0 < (m:ℝ))).2 (by simpa only [one_mul] using h1)
      exact mul_nonneg ha (sub_nonneg.mpr h)
  · unfold beta
    calc
      _ ≤ a*1 := mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) ha
      _ = _ := mul_one _

theorem raw_up_step {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ a*upError x ∧ κ*(a*upError x) ≤ a ∧
    a*(1-x)+a*upError x = beta (upIndex x) := by
  have ha : 0 ≤ a := by norm_num [a]
  have hcap := mul_le_mul_of_nonneg_left (compensation_cap hx hx1) ha
  refine ⟨?_,by linarith only [hcap],?_⟩
  · rcases hx.eq_or_lt with h | h
    · subst x
      simp [upError,upIndex]
    · exact mul_nonneg ha (up_round h).2.1
  · unfold beta upError
    ring

theorem compensation_normalized {x t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ κ*(a*upError x)) :
    0 ≤ t/a ∧ t/a ≤ κ*upError x ∧ a-t = a*(1-t/a) := by
  have ha : 0 < a := by norm_num [a]
  refine ⟨div_nonneg ht ha.le,?_ ,?_⟩
  · apply (div_le_iff₀ ha).2
    nlinarith only [ht']
  · field_simp [ha.ne'] <;> ring

theorem raw_last_step {x ε old reserved : ℝ}
    (hx : 0 ≤ x) (hx1 : x < 1) (hBudget : 2*κ*a*downError x < ε)
    (hRes : 0 ≤ reserved) (hRatio : old ≤ κ*reserved) :
    0 ≤ a*downError x ∧ a*(1-x)-a*downError x = beta (downIndex x) ∧
      0 ≤ -(a*downError x)*old+(ε/2)*reserved := by
  have ha : 0 ≤ a := by norm_num [a]
  have hErr : 0 ≤ a*downError x := by
    rcases hx.eq_or_lt with h | h
    · subst x
      simp [downError,downIndex]
    · exact mul_nonneg ha (down_round h hx1).2.1
  refine ⟨hErr,?_ ,reserve_trade hErr hRes hRatio (by linarith only [hBudget.le])⟩
  unfold beta downError
  ring

end P837Transfer
end PMCombined6

/- Proof module: TemplateChain. -/
section PMCombined7

namespace P837Transfer

noncomputable def move (c : ℕ → ℝ) (i : ℕ) (d : ℝ) : ℕ → ℝ :=
  fun j => c j + (if j = i then d else 0)

theorem move_eq (c : ℕ → ℝ) (i : ℕ) (d : ℝ) : move c i d i = c i + d := by
  simp [move]

theorem move_ne (c : ℕ → ℝ) {i j : ℕ} (h : j ≠ i) (d : ℝ) :
    move c i d j = c j := by simp [move,h]

def ActiveTemplate (Q : (ℕ → ℝ) → ℝ) (idx : ℕ → ℕ) (r N : ℕ)
    (p : ℝ) (j : ℕ) (c : ℕ → ℝ) (x : ℝ) : Prop :=
  Q c = p ∧ c r = a ∧ c (idx j) = a*(1-x) ∧
    (∀ i, j < i → i ≤ N → c (idx i) = a) ∧
    ∀ i, i ≠ idx j → Allowed (c i)

theorem active_coefficients (Q : (ℕ → ℝ) → ℝ) (idx : ℕ → ℕ) (r N : ℕ)
    (p : ℝ) (j : ℕ) (c : ℕ → ℝ) (x : ℝ)
    (hc : ActiveTemplate Q idx r N p j c x) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ i, 0 ≤ c i ∧ c i ≤ a := by
  have ha : 0 ≤ a := by norm_num [a]
  intro i
  by_cases he : i = idx j
  · subst i
    rw [hc.2.2.1]
    exact ⟨mul_nonneg ha (sub_nonneg.mpr hx1),
      by simpa only [mul_one] using mul_le_mul_of_nonneg_left (sub_le_self 1 hx) ha⟩
  · obtain ⟨m,hm⟩ := hc.2.2.2.2 i he
    rw [hm]
    exact beta_bounds m

theorem template_transfer {W : Type*}
    (Q : (ℕ → ℝ) → ℝ) (score : (ℕ → ℝ) → W → ℝ)
    (mass : W → ℕ → ℝ)
    (idx : ℕ → ℕ) (r N : ℕ) (p ε : ℝ)
    (hmax : ∀ c, ∃ w, score c w = Q c)
    (hdom : ∀ c w, score c w ≤ Q c)
    (hmass : ∀ w i, i = r ∨ i = idx N → 0 ≤ mass w i)
    (hmove : ∀ c i d w, i = r ∨ i = idx N →
      score (move c i d) w = score c w+d*mass w i)
    (hinj : ∀ j ≤ N, ∀ i ≤ N, j ≠ i → idx j ≠ idx i)
    (hres : ∀ j ≤ N, idx j ≠ r)
    (hsize : (N = 6 ∧ 1/(10:ℝ)^15 ≤ ε) ∨ (N = 33 ∧ Real.exp (-1000000000) ≤ ε))
    (initial : ∃ c x, ActiveTemplate Q idx r N p 0 c x ∧ 0 ≤ x ∧ x ≤ 1)
    (compensate : ∀ j < N, ∀ c x, ActiveTemplate Q idx r N p j c x →
      0 ≤ x → x ≤ 1 →
      let d := a*upError x
      ∃ t, 0 ≤ t ∧ t ≤ κ*d ∧
        Q (move (move c (idx j) d) (idx (j+1)) (-t)) = p)
    (hRatio : ∀ c x, ActiveTemplate Q idx r N p N c x → 0 ≤ x → x < 1 →
      ∀ w, score c w = p → mass w (idx N) ≤ κ*mass w r) :
    ∃ c, c r = a ∧ (∀ i, i ≠ r → Allowed (c i)) ∧
      Q c ≤ p ∧ p ≤ Q (move c r (ε/2)) := by
  let A := ActiveTemplate Q idx r N p
  let F (c : ℕ → ℝ) := c r = a ∧ (∀ i, i ≠ r → Allowed (c i)) ∧
    Q c ≤ p ∧ p ≤ Q (move c r (ε/2))
  apply finite_transfer A F N ε hsize initial
  · intro j hj c x hc hx hx1
    let d := a*upError x
    have hcoeff := (raw_up_step hx hx1).2.2
    obtain ⟨t,ht,htκ,hM⟩ := compensate j hj c x hc hx hx1
    obtain ⟨hy,hyu,he⟩ := compensation_normalized (x := x) ht htκ
    let c' := move (move c (idx j) d) (idx (j+1)) (-t)
    have hJ : j+1 ≤ N := by omega
    have hne : idx j ≠ idx (j+1) := hinj j hj.le _ hJ (by omega)
    have hcold : c' (idx j) = beta (upIndex x) := by
      dsimp only [c']
      rw [move_ne _ hne,move_eq,hc.2.2.1]
      exact hcoeff
    have hcnew : c' (idx (j+1)) = a*(1-t/a) := by
      dsimp only [c']
      rw [move_eq,move_ne _ hne.symm,hc.2.2.2.1 _ (by omega) hJ]
      linarith only [he]
    have hcres : c' r = a := by
      dsimp only [c']
      rw [move_ne _ (hres _ hJ).symm,move_ne _ (hres _ hj.le).symm]
      exact hc.2.1
    refine Or.inr ⟨c',t/a,⟨hM,hcres,hcnew,?_,?_⟩,hy,hyu⟩
    · intro i hi hiN
      dsimp only [c']
      rw [move_ne _ (hinj i hiN _ hJ (by omega)),
        move_ne _ (hinj i hiN _ hj.le (by omega))]
      exact hc.2.2.2.1 i (by omega) hiN
    · intro i hi
      by_cases hj' : i = idx j
      · subst i
        exact ⟨upIndex x,hcold⟩
      · dsimp only [c']
        rw [move_ne _ hi,move_ne _ hj']
        exact hc.2.2.2.2 _ hj'
  · intro c x hc hx hx1 hB
    obtain ⟨w,hw⟩ := hmax c
    rw [hc.1] at hw
    let d := a*downError x
    let c' := move c (idx N) (-d)
    obtain ⟨hd,hcoeff,hgain⟩ := raw_last_step hx hx1 hB (hmass w r (Or.inl rfl)) (hRatio c x hc hx hx1 w hw)
    refine ⟨c',?_,?_,?_,?_⟩
    · exact (move_ne _ (hres _ le_rfl).symm _).trans hc.2.1
    · intro i _
      by_cases hi : i = idx N
      · subst i
        refine ⟨downIndex x,?_⟩
        dsimp only [c']
        rw [move_eq,hc.2.2.1]
        linarith only [hcoeff]
      · change Allowed (move c (idx N) (-d) i)
        rw [move_ne _ hi]
        exact hc.2.2.2.2 _ hi
    · obtain ⟨w',hw'⟩ := hmax c'
      have h := hdom c w'
      rw [hc.1] at h
      rw [← hw']
      dsimp only [c']
      rw [hmove _ _ _ _ (Or.inr rfl)]
      have h0 := mul_nonneg hd (hmass w' (idx N) (Or.inr rfl))
      nlinarith only [h,h0]
    · have h := hdom (move c' r (ε/2)) w
      dsimp only [c'] at h
      rw [hmove _ _ _ _ (Or.inl rfl),hmove _ _ _ _ (Or.inr rfl),hw] at h
      linarith only [h,hgain]

end P837Transfer
end PMCombined7

/- Proof module: Endpoint. -/
section PMCombined8

namespace P837Transfer

theorem compensation_box (c : ℕ → ℝ) (i j : ℕ) (hij : i ≠ j) (x t : ℝ)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ κ*(a*upError x))
    (hi : c i = a*(1-x)) (hj : c j = a) (hc : ∀ k, 0 ≤ c k ∧ c k ≤ a) :
    ∀ k, 0 ≤ move (move c i (a*upError x)) j (-t) k ∧
      move (move c i (a*upError x)) j (-t) k ≤ a := by
  intro k
  by_cases he : k = i
  · subst k
    rw [move_ne _ hij,move_eq,hi,(raw_up_step hx hx1).2.2]
    exact beta_bounds _
  by_cases hf : k = j
  · subst k
    rw [move_eq,move_ne _ hij.symm,hj]
    have hta := ht'.trans (raw_up_step hx hx1).2.1
    constructor <;> linarith only [ht,hta]
  · rw [move_ne _ hf,move_ne _ he]
    exact hc k

end P837Transfer
end PMCombined8
end ProofMeshHelpers
end ProofMesh.Node_p837_book_halving_from_windows_v1
