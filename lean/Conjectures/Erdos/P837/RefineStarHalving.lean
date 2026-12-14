import Mathlib
import Conjectures.Erdos.P837.RefineStarHalvingP1

section
namespace ProofMesh.Node_p837_refine_star_halving_v1
private abbrev proofMeshFrozenType : Prop :=
  (
    let S : Set ℝ :=
      let weights := fun (R : Finset ℕ) (w : ℕ → ℝ) =>
          (∀ i ∈ R, 0 ≤ w i) ∧ R.sum w = 1
        let cubic := fun (T : Finset (ℕ × ℕ × ℕ)) (w : ℕ → ℝ) =>
          6 * T.sum (fun p => w p.1 * (w p.2.1 * w p.2.2))
        { x | 0 ≤ x ∧ ∀ η > (0 : ℝ),
            ∃ (R : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ)) (w : ℕ → ℝ),
              (∀ p ∈ T, p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧
                p.1 ∈ R ∧ p.2.1 ∈ R ∧ p.2.2 ∈ R) ∧ weights R w ∧
              x - η < cubic T w ∧ ∀ u, weights R u → cubic T u ≤ x }
    ;
    ∀ p : ℝ, 4/9 + Real.exp (-(10:ℝ)^9) < p → p ≤ 4/9 + 2/10^6 →
        ∃ u ∈ Set.Icc (4/9:ℝ) (4/9+(p-4/9)/2), u ∈ S → p ∈ S
  )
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

/- Proof module: BookStarSlim. -/
section PMCombined2

open scoped BigOperators Topology

namespace P837Star37Bridge
open P837Range P837Glue P837Substitution P837Star P837Pairs P837BookStationarity

noncomputable def f (a : ℝ) : ℝ := (8/27:ℝ)*a^3+(108/37)*a*(1-a)^2+4/(9*37^2)*(1-a)^3

noncomputable def q37 (i : ℕ) : ℝ := if i=0 then 8/27 else 4/9

noncomputable def w37 (a : ℝ) (i : ℕ) : ℝ := if i=0 then a else (1-a)/37

theorem exact_value (q w : ℕ→ℝ) (hw : Weights (colors 37) w) :
    functional (colors 37) (star 37) q w =
      q 0*(w 0)^3+3*w 0*(1-w 0)^2+
      ∑ i∈leaves 37, (-(3*w 0)*(w i)^2+q i*(w i)^3) := by
  have h0 : 0 ∉ leaves 37 := by simp [leaves]
  have hm := hw.2
  rw [colors,Finset.sum_insert h0] at hm
  have hs : (∑ i ∈ leaves 37,w i) = 1-w 0 := by linarith
  have hp := two_sum_pair (leaves 37) w
  rw [hs] at hp
  unfold functional
  rw [star_value,colors,Finset.sum_insert h0,
    Finset.sum_add_distrib,← Finset.mul_sum]
  linear_combination 3*w 0*hp

theorem upper_le_max {q w : ℕ→ℝ} (hw : Weights (colors 37) w)
    (h0 : q 0 ≤ 8/27) (h1 : ∀ i∈leaves 37,q i ≤ 4/9) :
    functional (colors 37) (star 37) q w ≤ max (4/9:ℝ) (f (w 0)) := by
  let a := w 0
  let T := leaves 37
  let v : ↑T → ℝ := fun i => w i.val
  have ha : 0 ≤ a := hw.1 _ (by simp [colors])
  have ha1 : a ≤ 1 := by
    rw [← hw.2]
    exact Finset.single_le_sum (fun i hi => hw.1 i hi)
      (show 0 ∈ colors 37 by simp [colors])
  have h0T : 0 ∉ T := by simp [T,leaves]
  have hz : 0 ≤ 1-a := sub_nonneg.mpr ha1
  have hsum : (∑ i : ↑T, v i) = 1-a := by
    have h := hw.2
    rw [colors,Finset.sum_insert h0T] at h
    have ha' : (∑ i : ↑T,v i) = ∑ i ∈ T, w i := by
      simpa only [Finset.univ_eq_attach] using Finset.sum_attach T w
    rw [ha']
    linarith
  have hv : leafFeasible (1-a) v := ⟨fun i => hw.1 _ (Finset.mem_insert_of_mem i.property),hsum⟩
  have hs := Finset.sum_le_sum (s:=T)
    (fun i hi => mul_le_mul_of_nonneg_right (h1 i hi)
      (pow_nonneg (hw.1 i (Finset.mem_insert_of_mem hi)) 3))
  have H0 : functional (colors 37) (star 37) q w ≤
      (8/27)*a^3+3*a*(1-a)^2+leafValue (3*a) (4/9) v := by
    rw [exact_value q w hw]
    unfold leafValue leafOne
    have hs' : (∑ i : ↑T, (-(3*a)*(v i)^2+(4/9)*(v i)^3)) =
        ∑ i∈T, (-(3*a)*(w i)^2+(4/9)*(w i)^3) := by
      simpa only [Finset.univ_eq_attach] using
        Finset.sum_attach T (fun j => -(3*a)*(w j)^2+(4/9)*(w j)^3)
    rw [hs',Finset.sum_add_distrib,Finset.sum_add_distrib]
    have hq0 := mul_le_mul_of_nonneg_right h0 (pow_nonneg ha 3)
    change q 0*a^3 ≤ 8/27*a^3 at hq0
    dsimp only [T] at *
    linarith only [hs,hq0]
  have hc : Fintype.card ↑T = 37 := by rw [Fintype.card_coe]; exact card_leaves 37
  have hsmall : (8/27:ℝ)*a^3+(4/9)*(1-a)^3 ≤ 4/9 := by
    have ha3 := pow_le_pow_left₀ ha ha1 2
    have hb3 := pow_le_pow_left₀ hz (show 1-a ≤ 1 by linarith) 2
    have ha3' := mul_le_mul_of_nonneg_left ha3 ha
    have hb3' := mul_le_mul_of_nonneg_left hb3 hz
    have hcoef : (8/27:ℝ)*a^3 ≤ (4/9)*a^3 := by
      exact mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg ha 3)
    nlinarith only [ha3',hb3',hcoef]
  by_cases hza : 0 < 1-a
  · have h := leaf_bound_endpoints (3*a) (4/9) (1-a) (by norm_num) hza hv
    rw [hc] at h
    rcases le_total (-(3*a)*(1-a)^2+(4/9)*(1-a)^3)
        (-(3*a)*(1-a)^2*(((37:ℕ):ℝ)⁻¹)+(4/9)*(1-a)^3*(((37:ℕ):ℝ)⁻¹)^2) with hp|hp
    · rw [max_eq_right hp] at h
      apply le_max_of_le_right
      unfold f
      norm_num at h ⊢
      linarith only [H0,h]
    · rw [max_eq_left hp] at h
      apply le_max_of_le_left
      linarith only [H0,h,hsmall]
  · have hza' : 1-a=0 := le_antisymm (le_of_not_gt hza) hz
    have hv0 (i : ↑T) : v i=0 := by
      apply le_antisymm _ (hv.1 i)
      have H := Finset.single_le_sum (fun j _ => hv.1 j) (Finset.mem_univ i)
      rwa [hsum,hza'] at H
    have hvv : leafValue (3*a) (4/9) v=0 := by simp [leafValue,leafOne,hv0]
    rw [hvv,hza'] at H0
    apply le_max_of_le_left
    rw [hza'] at hsmall
    linarith only [H0,hsmall]

theorem uniform_eval {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    Weights (colors 37) (w37 a) ∧ functional (colors 37) (star 37) q37 (w37 a) = f a := by
  have h0T : 0 ∉ leaves 37 := by simp [leaves]
  have hn (i : ℕ) (hi : i ∈ leaves 37) : i≠0 := fun h => h0T (h ▸ hi)
  have hw1 (i : ℕ) (hi : i ∈ leaves 37) : w37 a i=(1-a)/37 := if_neg (hn i hi)
  have hq1 (i : ℕ) (hi : i ∈ leaves 37) : q37 i=4/9 := if_neg (hn i hi)
  have hw : Weights (colors 37) (w37 a) := by
    constructor
    · intro i _
      unfold w37
      split_ifs
      · exact ha
      · exact div_nonneg (sub_nonneg.mpr ha1) (by norm_num)
    · rw [colors,Finset.sum_insert h0T,Finset.sum_congr rfl hw1,Finset.sum_const,
        nsmul_eq_mul,card_leaves]
      simp only [w37,ite_true]
      ring
  refine ⟨hw,?_⟩
  rw [exact_value q37 (w37 a) hw]
  have hsum := Finset.sum_congr (s₁:=leaves 37) rfl
    (fun i hi => show -(3*w37 a 0)*(w37 a i)^2+q37 i*(w37 a i)^3 =
      -(3*a)*((1-a)/37)^2+(4/9)*((1-a)/37)^3 by
        rw [hw1 i hi,hq1 i hi]; rfl)
  rw [hsum,Finset.sum_const,nsmul_eq_mul,card_leaves]
  simp only [w37,q37,ite_true]
  unfold f
  ring

end P837Star37Bridge

namespace P837Star37Numerics

noncomputable def a0 : ℝ := 3527805417 / 10^10
noncomputable def ell : ℝ := 73/5550

noncomputable def f (a : ℝ) : ℝ :=
  (8/27)*a^3+(108/37)*a*(1-a)^2+(4/(9*37^2))*(1-a)^3

noncomputable def d : ℝ := 8/27+108/37-4/(9*37^2)
noncomputable def c : ℝ := 3*d*a0-2*(108/37)+3*(4/(9*37^2))
noncomputable def g : ℝ := 3*d*a0^2+2*(-2*(108/37)+3*(4/(9*37^2)))*a0+108/37-3*(4/(9*37^2))

noncomputable def upper : ℝ := f a0+g^2/4
noncomputable def Astar : ℝ := sSup (f '' Set.Icc (0:ℝ) 1)

theorem expansion (a : ℝ) :
    f a = f a0+g*(a-a0)+c*(a-a0)^2+d*(a-a0)^3 := by
  unfold f g c d
  ring

theorem neg_second_coeff_exact :
    -2*c = (6248829722647:ℝ)/1283437500000 ∧ 4 < -2*c := by
  norm_num [c,d,a0]

theorem exact_value_sub :
    f a0-4/9 = (208915215870873322169027313:ℝ)/85562500000000000000000000000000 := by
  norm_num [f,a0]

theorem exact_upper_sub :
    upper-4/9 = (6435110936862607623201324021954481082401:ℝ)/
      2635538906250000000000000000000000000000000000 := by
  norm_num [upper,f,a0,g,d]

theorem stationary_le_upper (a : ℝ)
    (ha : g+2*c*(a-a0)+3*d*(a-a0)^2=0) : f a ≤ upper := by
  let h := a-a0
  change g+2*c*h+3*d*h^2=0 at ha
  have hp : (g+2*c*h+3*d*h^2)*h=0 := by rw [ha,zero_mul]
  have hc : c ≤ -2 := by linarith [neg_second_coeff_exact.2]
  rw [expansion]
  change f a0+g*h+c*h^2+d*h^3 ≤ f a0+g^2/4
  have hc' := mul_le_mul_of_nonneg_right hc (sq_nonneg h)
  nlinarith only [hp,hc',sq_nonneg (g-2*h),sq_nonneg g]

theorem f_le_upper (a : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1) : f a ≤ upper := by
  have hd : 0 ≤ d := by norm_num [d]
  have hneg : g ≤ 0 := by norm_num [g,d,a0]
  let h := a-a0
  rw [expansion]
  change f a0+g*h+c*h^2+d*h^3 ≤ f a0+g^2/4
  by_cases hmid : a ≤ 1/2
  · have hlim : c+d*(1/2-a0) ≤ -1 := by norm_num [c,d,a0]
    have hup : h ≤ 1/2-a0 := by dsimp [h]; linarith
    have hd' := mul_le_mul_of_nonneg_left hup hd
    have hcoef : c+d*h ≤ -1 := by linarith only [hd',hlim]
    have hprod := mul_le_mul_of_nonneg_right hcoef (sq_nonneg h)
    nlinarith only [hprod,sq_nonneg (h-g/2)]
  · have hlim : c+d*(1-a0) ≤ -1/4 := by norm_num [c,d,a0]
    have hup : h ≤ 1-a0 := by dsimp [h]; linarith [ha.2]
    have hpos : 0 ≤ h := by
      dsimp [h]
      have h₀ : a0 ≤ 1/2 := by norm_num [a0]
      linarith [lt_of_not_ge hmid]
    have hd' := mul_le_mul_of_nonneg_left hup hd
    have hcoef : c+d*h ≤ 0 := by linarith only [hd',hlim]
    have hprod := mul_nonpos_of_nonpos_of_nonneg hcoef (sq_nonneg h)
    nlinarith only [hprod,mul_nonpos_of_nonpos_of_nonneg hneg hpos,sq_nonneg g]

theorem test_feasible : a0 ∈ Set.Icc (0:ℝ) 1 := by
  constructor <;> norm_num [a0]

theorem Astar_enclosed : f a0 ≤ Astar ∧ Astar ≤ upper := by
  have hz : f a0 ∈ f '' Set.Icc (0:ℝ) 1 := ⟨a0,test_feasible,rfl⟩
  have hbd : BddAbove (f '' Set.Icc (0:ℝ) 1) := by
    refine ⟨upper,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact f_le_upper x hx
  change f a0 ≤ sSup (f '' Set.Icc (0:ℝ) 1) ∧ sSup (f '' Set.Icc (0:ℝ) 1) ≤ upper
  refine ⟨le_csSup hbd hz,csSup_le ⟨_,hz⟩ ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact f_le_upper x hx

theorem Astar_bounds :
    (4/9 : ℝ)+2/10^6 < Astar ∧ Astar < (4/9 : ℝ)+(5/2)/10^6 ∧
    Astar-4/9 < (4/3 : ℝ)*ell^3 := by
  obtain ⟨hlo,hhi⟩ := Astar_enclosed
  have hlo' : (4/9:ℝ)+2/10^6 < f a0 := by norm_num [f,a0]
  have hhi' : upper < (4/9:ℝ)+(5/2)/10^6 := by norm_num [upper,f,g,a0,d]
  have hcut : upper-4/9 < (4/3:ℝ)*ell^3 := by norm_num [upper,f,g,a0,d,ell]
  exact ⟨hlo'.trans_le hlo,hhi.trans_lt hhi',(sub_le_sub_right hhi _).trans_lt hcut⟩

end P837Star37Numerics

namespace P837Star37Bridge
open P837Range P837Glue P837Substitution P837Star

theorem star_nonempty : (colors 37).Nonempty := ⟨0,Finset.mem_insert_self _ _⟩

theorem optimum_eq_Astar :
    optimum (colors 37) star_nonempty (star 37) (valid 37) q37 =
      P837Star37Numerics.Astar := by
  let O := optimum (colors 37) star_nonempty (star 37) (valid 37) q37
  have hOpt : IsOptimum (colors 37) (star 37) q37 O := isOptimum_optimum _ _ _ _ _
  have hq0 : q37 0 ≤ 8/27 := by simp [q37]
  have hq1 (i : ℕ) (hi : i∈leaves 37) : q37 i ≤ 4/9 := by
    have h0 := (Finset.mem_Icc.mp hi).1
    simp [q37,show i≠0 by omega]
  have hb : BddAbove (P837Star37Numerics.f '' Set.Icc (0:ℝ) 1) := by
    refine ⟨P837Star37Numerics.upper, ?_⟩
    rintro _ ⟨a,ha,rfl⟩
    exact P837Star37Numerics.f_le_upper a ha
  have hA : (4/9:ℝ) < P837Star37Numerics.Astar := by
    linarith [P837Star37Numerics.Astar_bounds.1]
  apply le_antisymm
  · obtain ⟨w,hw,hwv⟩ := hOpt.2
    change O ≤ _
    rw [← hwv]
    apply (upper_le_max hw hq0 hq1).trans
    have h0 : 0∈colors 37 := by simp [colors]
    have hw0 : w 0∈Set.Icc (0:ℝ) 1 :=
      ⟨hw.1 _ h0, by rw [←hw.2]; exact Finset.single_le_sum (fun i hi => hw.1 i hi) h0⟩
    apply max_le hA.le
    exact le_csSup hb ⟨w 0,hw0,rfl⟩
  · change sSup (P837Star37Numerics.f '' Set.Icc (0:ℝ) 1) ≤ O
    have hz : P837Star37Numerics.f 0 ∈ P837Star37Numerics.f '' Set.Icc (0:ℝ) 1 :=
      ⟨(0:ℝ),⟨le_rfl,zero_le_one⟩,rfl⟩
    apply csSup_le ⟨_,hz⟩
    rintro _ ⟨a,ha,rfl⟩
    obtain ⟨hw,hval⟩ := uniform_eval ha.1 ha.2
    exact hval.symm.trans_le (hOpt.1 _ hw)

end P837Star37Bridge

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

end P837BookCrossing
end PMCombined2

/- Proof module: StarOptimizerFlow. -/
section PMCombined3

section StarOptimizerChecks
namespace P837Star37Bridge
open P837Range P837Glue P837Substitution P837Star P837BookStationarity
open scoped BigOperators

abbrev StarLeaf := ↑(leaves 37)

noncomputable def leafWin (w : ℕ→ℝ) (i : StarLeaf) : ℝ := w i.val

noncomputable def leafSub (a : ℝ) (v : StarLeaf→ℝ) (i : ℕ) : ℝ :=
  if h : i∈leaves 37 then v ⟨i,h⟩ else a

@[local simp] theorem leafSub_zero (a : ℝ) (v : StarLeaf→ℝ) : leafSub a v 0=a := by
  simp [leafSub,leaves]

@[local simp] theorem leafSub_inner (a : ℝ) (v : StarLeaf→ℝ) (i : StarLeaf) :
    leafSub a v i.val=v i := by simp [leafSub,i.property]

theorem sum_leafWin (f : ℕ→ℝ) : (∑ i : StarLeaf, leafWin f i)=∑ i∈leaves 37,f i := by
  change (∑ i : ↑(leaves 37), f i.val)=∑ i∈leaves 37,f i
  simpa only [Finset.univ_eq_attach] using Finset.sum_attach (leaves 37) f

theorem leafSub_weights {a : ℝ} {v : StarLeaf→ℝ} (ha : 0 ≤ a) (hv : leafFeasible (1-a) v) :
    Weights (colors 37) (leafSub a v) := by
  constructor
  · intro i _
    unfold leafSub
    split_ifs
    · exact hv.1 _
    · exact ha
  · rw [colors,Finset.sum_insert (show 0∉leaves 37 by simp [leaves]),leafSub_zero]
    have hs : (∑ i∈leaves 37, leafSub a v i) = ∑ i,v i := by
      rw [← sum_leafWin]
      exact Finset.sum_congr rfl (fun i _ => leafSub_inner a v i)
    rw [hs,hv.2]
    ring

theorem exact_value_leafWin (q w : ℕ→ℝ) (hw : Weights (colors 37) w) :
    functional (colors 37) (star 37) q w =
      q 0*(w 0)^3+3*w 0*(1-w 0)^2+leafVarValue (3*w 0) (leafWin q) (leafWin w) := by
  rw [exact_value q w hw]
  unfold leafVarValue leafOne
  simpa only [leafWin,Finset.univ_eq_attach] using
    congrArg (fun x => q 0*(w 0)^3+3*w 0*(1-w 0)^2+x)
      ((Finset.sum_attach (leaves 37) (fun i => -(3*w 0)*(w i)^2+q i*(w i)^3)).symm)

private theorem apex_range_of_scalar (A value : ℝ)
    (hA : 0 ≤ A) (hA1 : A ≤ 1) (h : value ≤ max (4/9:ℝ) (f A))
    (hp : (4/9:ℝ) < value) : 1/4 < A ∧ A < 1/2 := by
  by_contra hh
  have houtside : A ≤ 1/4 ∨ 1/2 ≤ A := by
    by_cases hL : 1/4 < A
    · exact Or.inr (le_of_not_gt (fun hU => hh ⟨hL,hU⟩))
    · exact Or.inl (le_of_not_gt hL)
  have hF : f A ≤ 4/9 := star37_testOutside hA hA1 houtside
  exact (not_lt_of_ge (h.trans (max_le le_rfl hF))) hp

private theorem star_ratio_core (F : (ℕ→ℝ) → (ℕ→ℝ) → ℝ)
    (hFormula : ∀ q w, Weights (colors 37) w → F q w =
       q 0*(w 0)^3+3*w 0*(1-w 0)^2+leafVarValue (3*w 0) (leafWin q) (leafWin w))
    (hUpper : ∀ q w, Weights (colors 37) w → q 0 ≤ 8/27 →
      (∀ i∈leaves 37, q i ≤ 4/9) → F q w ≤ max (4/9:ℝ) (f (w 0)))
    (q w : ℕ→ℝ) (hw : Weights (colors 37) w)
    (hq0 : q 0=8/27) (hqL : ∀ i∈leaves 37, 0 ≤ q i ∧ q i ≤ 4/9)
    (hmax : ∀ v, Weights (colors 37) v → F q v ≤
        F q w)
    (hp : (4/9:ℝ) < F q w) :
    (∀ i∈leaves 37, (73/5550:ℝ) < w i) ∧
    ∀ i∈leaves 37, ∀ j∈leaves 37, (w i)^3 < ((10/9:ℝ)^3)*(w j)^3 := by
  let y := leafWin w
  let β := leafWin q
  let a := w 0
  let z := 1-a
  have h0 : 0∈colors 37 := by simp [colors]
  have ha : 0 ≤ a := hw.1 _ h0
  have ha1 : a ≤ 1 := by rw [←hw.2]; exact Finset.single_le_sum (fun i hi => hw.1 i hi) h0
  have haRange : 1/4 < a ∧ a < 1/2 :=
    apex_range_of_scalar a (F q w) ha ha1
      (hUpper q w hw (le_of_eq hq0) (fun i hi => (hqL i hi).2)) hp
  have hz : 1/2 < z := by dsimp [z]; linarith only [haRange.2]
  have hz' : z < 3/4 := by dsimp [z]; linarith only [haRange.1]
  have h0T : 0∉leaves 37 := by simp [leaves]
  have hmass := hw.2
  rw [colors,Finset.sum_insert h0T] at hmass
  have hy : leafFeasible z y := by
    refine ⟨fun i => hw.1 _ (by rw [colors]; exact Finset.mem_insert_of_mem i.property),?_⟩
    rw [show (∑ i,y i)=∑ i∈leaves 37,w i from sum_leafWin w]
    dsimp [z,a]
    linarith only [hmass]
  have hmaxY : ∀ v, leafFeasible z v → leafVarValue (3*a) β v ≤ leafVarValue (3*a) β y := by
    intro v hv
    have hv' := leafSub_weights ha hv
    have h := hmax _ hv'
    rw [hFormula q _ hv',hFormula q _ hw,leafSub_zero] at h
    have hfun : leafWin (leafSub a v) = v := by funext i; exact leafSub_inner a v i
    rw [hfun] at h
    exact (add_le_add_iff_left _).mp h
  have hcard : Fintype.card StarLeaf=37 := by rw [Fintype.card_coe,card_leaves]
  have hsmall : 3*(4/9:ℝ)*z < 2*(3*a) := by linarith only [hz',haRange.1]
  obtain ⟨m,hm,hr⟩ := leaf_bounded_ratio (A:=3*a) hy (by linarith only [hz])
    (by norm_num : (0:ℝ) < 4/9) (fun i => hqL i.val i.property) hsmall hmaxY (by rw [hcard]; decide)
  simp only [hcard] at hm hr
  let K := (4/9:ℝ)/(2*(3*a)/3)
  have ha0 : 0 < a := by linarith only [haRange.1]
  have hkz : K*z < 2/3 := by
    dsimp [K]
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (by positivity : 0 < 2*(3*a)/3)).2
    linarith only [haRange.1,hz']
  have hK : 0 < K := by dsimp [K]; positivity
  have hcoef : (73/75:ℝ) < 1-K*(z/(((37:ℕ):ℝ)-1)) := by
    rw [← mul_div_assoc]
    norm_num
    linarith only [hkz]
  have hypos (i : StarLeaf) : 0 < y i := by
    have h0' : 0 ≤ y m := hy.1 m
    have h1' : 0 ≤ 1-K*(z/(((37:ℕ):ℝ)-1)) := le_trans (by norm_num) hcoef.le
    exact (mul_nonneg h0' h1').trans_lt (hr i).2.1
  constructor
  · intro i hi
    have hY := (hr ⟨i,hi⟩).2.2
    have h := (mul_lt_mul_of_pos_left hcoef (div_pos (by linarith only [hz]) (by norm_num))).trans hY
    norm_num at h
    change (73/5550:ℝ) < y ⟨i,hi⟩
    linarith only [h,hz]
  · intro i hi j hj
    let i' : StarLeaf := ⟨i,hi⟩
    let j' : StarLeaf := ⟨j,hj⟩
    have h := (mul_lt_mul_of_pos_left hcoef (hypos m)).trans (hr j').2.1
    have h' : y m < (10/9:ℝ)*y j' := by linarith only [h,hypos j']
    have h'' := (hr i').1.trans_lt h'
    have H := pow_lt_pow_left₀ h'' (hypos i').le (by decide : 3≠0)
    rw [mul_pow] at H
    exact H

def RatioProperty (F : (ℕ→ℝ) → (ℕ→ℝ) → ℝ) : Prop :=
  ∀ (q w : ℕ→ℝ), Weights (colors 37) w → q 0=8/27 →
    (∀ i∈leaves 37, 0 ≤ q i ∧ q i ≤ 4/9) →
    (∀ v, Weights (colors 37) v → F q v ≤ F q w) →
    (4/9:ℝ) < F q w →
    (∀ i∈leaves 37, (73/5550:ℝ) < w i) ∧
    ∀ i∈leaves 37, ∀ j∈leaves 37, (w i)^3 < ((10/9:ℝ)^3)*(w j)^3

theorem star_ratio_actual : RatioProperty (functional (colors 37) (star 37)) :=
  star_ratio_core (functional (colors 37) (star 37)) exact_value_leafWin (@upper_le_max)

end P837Star37Bridge

namespace P837Star37Bridge
open P837Glue P837Range P837Star P837Substitution
open scoped BigOperators

noncomputable def starStep (j : ℕ) := moveCoeff q37 (Finset.Icc 1 j) (-(4/9))

noncomputable def stepOpt (j : ℕ) :=
  optimum (colors 37) star_nonempty (star 37) (valid 37) (starStep j)

theorem starStep_zero : starStep 0 = q37 := by
  funext i
  simp [starStep,moveCoeff]

theorem starStep_apex (j : ℕ) : starStep j 0=8/27 := by simp [starStep,q37,moveCoeff]

theorem starStep_leaf (j i : ℕ) (hi : i ∈ leaves 37) :
    starStep j i = if i∈Finset.Icc 1 j then 0 else 4/9 := by
  have hn : i≠0 := by have h := (Finset.mem_Icc.mp hi).1; omega
  unfold starStep moveCoeff q37
  by_cases h : i∈Finset.Icc 1 j <;> simp [hn,h]

theorem starStep_succ (j : ℕ) :
    moveCoeff (starStep j) {j+1} (-(4/9)) = starStep (j+1) := by
  funext i
  by_cases h : i=j+1
  · subst i
    unfold starStep moveCoeff
    simp only [Finset.mem_singleton_self,ite_true,Finset.mem_Icc]
    have hnj : ¬(1 ≤ j+1 ∧ j+1 ≤ j) := by omega
    have hj : 1 ≤ j+1 ∧ j+1 ≤ j+1 := by omega
    simp [hnj,hj]
  · have he : i∈Finset.Icc 1 j ↔ i∈Finset.Icc 1 (j+1) := by
      simp only [Finset.mem_Icc]
      omega
    unfold starStep moveCoeff
    simp only [Finset.mem_singleton,if_neg h,add_zero,he]

private theorem star_first_crossing_core
    (F : (ℕ→ℝ) → (ℕ→ℝ) → ℝ) (M : ℕ → ℝ)
    (hA : M 0=P837Star37Numerics.Astar)
    (hIs : ∀ j, (∀ w, Weights (colors 37) w → F (starStep j) w ≤ M j) ∧
      ∃ w, Weights (colors 37) w ∧ F (starStep j) w = M j)
    (hDrop : ∀ w, F (starStep 3) w =
      F q37 w - (4/9)*∑ i∈Finset.Icc 1 3,(w i)^3)
    (hRatio : ∀ q w, Weights (colors 37) w → q 0=8/27 →
      (∀ i∈leaves 37, 0 ≤ q i ∧ q i ≤ 4/9) →
      (∀ v, Weights (colors 37) v → F q v ≤ F q w) →
      (4/9:ℝ) < F q w →
      (∀ i∈leaves 37, (73/5550:ℝ) < w i) ∧
      ∀ i∈leaves 37, ∀ j∈leaves 37, (w i)^3 < ((10/9:ℝ)^3)*(w j)^3)
    {p : ℝ} (hp : (4/9:ℝ) < p) (hp' : p ≤ P837Star37Numerics.Astar) :
    p=P837Star37Numerics.Astar ∨ ∃ j < 3, M (j+1) ≤ p ∧ p < M j := by
  have h00 := hA
  have hc : (Finset.Icc 1 3 : Finset ℕ).card=3 := by decide
  have hwidth : M 0-(4/9:ℝ)*((Finset.Icc 1 3 : Finset ℕ).card:ℝ)*(73/5550)^3 ≤ p := by
    rw [h00,hc]
    have h := P837Star37Numerics.Astar_bounds.2.2
    unfold P837Star37Numerics.ell at h
    linarith only [h,hp]
  have hupper (w : ℕ→ℝ) (hw : Weights (colors 37) w) :
      F q37 w ≤ M 0 := by
    rw [←starStep_zero]
    exact (hIs 0).1 w hw
  have hopt : (4/9:ℝ) < M 3 →
      ∃ w, Weights (colors 37) w ∧
        M 3=F q37 w-(4/9)*∑ i∈Finset.Icc 1 3,(w i)^3 ∧
        ∀ i∈Finset.Icc 1 3, (73/5550:ℝ) < w i := by
    intro hF
    have hMax := hIs 3
    obtain ⟨v,hv,hval⟩ := hMax.2
    have hpv : (4/9:ℝ) < F (starStep 3) v := by rwa [hval]
    have hratio := (hRatio _ _ hv (starStep_apex 3)
      (fun i hi => by
        rw [starStep_leaf 3 i hi]
        split_ifs <;> norm_num)
      (fun w hw => (hMax.1 w hw).trans_eq hval.symm) hpv).1
    refine ⟨v,hv,?_,?_⟩
    · exact hval.symm.trans (hDrop v)
    · intro i hi
      have hh := Finset.mem_Icc.mp hi
      exact hratio i (Finset.mem_Icc.mpr ⟨hh.1,hh.2.trans (by decide)⟩)
  have h := P837BookCrossing.first_crossing_of_mass_cost (Finset.Icc 1 3) 3 M
    (F q37) (fun w i => w i) (Weights (colors 37))
    (4/9) (73/5550) (4/9) p ⟨1,by decide⟩ (by norm_num) (by norm_num)
    hp (h00.symm ▸ hp') hwidth hupper hopt
  simpa only [h00] using h

theorem star_first_crossing {p : ℝ} (hp : (4/9:ℝ) < p) (hp' : p ≤ P837Star37Numerics.Astar) :
    p=P837Star37Numerics.Astar ∨ ∃ j < 3, stepOpt (j+1) ≤ p ∧ p < stepOpt j := by
  refine star_first_crossing_core (functional (colors 37) (star 37)) stepOpt ?_ ?_ ?_
    star_ratio_actual hp hp'
  · rw [stepOpt,starStep_zero,optimum_eq_Astar]
  · intro j
    exact isOptimum_optimum (colors 37) star_nonempty (star 37) (valid 37) (starStep j)
  · intro w
    have hs : (Finset.Icc 1 3 : Finset ℕ) ⊆ colors 37 := by
      intro i hi
      rw [colors]
      apply Finset.mem_insert_of_mem
      have hh := Finset.mem_Icc.mp hi
      exact Finset.mem_Icc.mpr ⟨hh.1,hh.2.trans (by decide)⟩
    rw [starStep,functional_moveCoeff _ _ _ _ _ hs 0 (-(4/9))]
    have hZ : moveCoeff q37 (Finset.Icc 1 3) 0=q37 := by funext i; simp [moveCoeff]
    rw [hZ]
    ring

private theorem star_initial_control_core (G : (ℕ→ℝ) → ℝ)
    (hCross : ∀ p, 4/9 < p → p ≤ P837Star37Numerics.Astar →
      p=P837Star37Numerics.Astar ∨ ∃ j < 3, G (starStep (j+1)) ≤ p ∧ p < G (starStep j))
    (hCont : ∀ q : ℝ → ℕ → ℝ, (∀ a b, ∀ i ∈ colors 37, |q a i - q b i| ≤ |a-b|) →
      Continuous (fun t => G (q t)))
    {p : ℝ} (hp : (4/9:ℝ) < p) (hp' : p < P837Star37Numerics.Astar) :
    ∃ (q : ℕ→ℝ) (j : ℕ), j < 3 ∧
      G q=p ∧
      q 0=8/27 ∧ q 37=4/9 ∧
      (∀ i∈leaves 37, 0 ≤ q i ∧ q i ≤ 4/9) ∧
      (∀ i∈leaves 37, i≠j+1 → q i=if i ≤ j then 0 else 4/9) ∧
      (Finset.Icc (j+1) 36).card ≥ 34 ∧
      (∀ i, i ∉ colors 37 → q i=4/9) := by
  rcases hCross p hp hp'.le with h|⟨j,hj,hL,hU⟩
  · exact False.elim ((ne_of_lt hp') h)
  let q (t : ℝ) := moveCoeff (starStep j) {j+1} (-t)
  let M (t : ℝ) := G (q t)
  have hq (t : ℝ) (i : ℕ) : q t i = starStep j i + (if i=j+1 then -t else 0) := by
    simp [q,moveCoeff]
  have h0 : M 0=G (starStep j) := by
    have hEq : q 0=starStep j := by funext i; rw [hq]; simp
    unfold M
    rw [hEq]
  have h1 : M (4/9)=G (starStep (j+1)) := by
    unfold M q
    rw [starStep_succ]
  have hc : Continuous M := by
    apply hCont q
    intro a b i _
    rw [hq,hq]
    by_cases hi : i=j+1
    · rw [if_pos hi,if_pos hi,show starStep j i + -a-(starStep j i + -b)=-(a-b) by ring,abs_neg]
    · simp [hi]
  obtain ⟨t,ht,hEq⟩ : ∃ t∈Set.Icc (0:ℝ) (4/9), M t=p :=
    intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 4/9) hc.continuousOn
      ⟨by simpa only [h1] using hL,by simpa only [h0] using hU.le⟩
  refine ⟨q t,j,hj,hEq,?_,?_,?_,?_,?_,?_⟩
  · rw [hq,starStep_apex,if_neg (by omega),add_zero]
  · rw [hq,if_neg (by omega),add_zero,starStep_leaf j 37 (by decide)]
    simp [Finset.mem_Icc,show ¬ 37 ≤ j by omega]
  · intro i hi
    rw [hq,starStep_leaf j i hi]
    have hL' := (Finset.mem_Icc.mp hi).1
    by_cases hh : i=j+1
    · have hn : i ∉ Finset.Icc 1 j := fun h => by have := (Finset.mem_Icc.mp h).2; omega
      rw [if_pos hh,if_neg hn]
      exact ⟨by linarith only [ht.2],by linarith only [ht.1]⟩
    · simp [hh]
      split_ifs <;> norm_num
  · intro i hi hni
    rw [hq,if_neg hni,add_zero,starStep_leaf j i hi]
    simp [Finset.mem_Icc,(Finset.mem_Icc.mp hi).1]
  · rw [Nat.card_Icc]
    omega
  · intro i hi
    have hn : i≠0 := fun h => hi (by simp [colors,h])
    have hle : ¬i ∈ leaves 37 := fun h => hi (by rw [colors]; exact Finset.mem_insert_of_mem h)
    have hgt : 37 < i := by
      by_contra! h
      exact hle (Finset.mem_Icc.mpr ⟨by omega,h⟩)
    have hA : i ≠ j+1 := by omega
    have hB : i ∉ Finset.Icc 1 j := fun h => by have := (Finset.mem_Icc.mp h).2; omega
    rw [hq,if_neg hA,add_zero]
    simp [starStep,moveCoeff,q37,hB,hn]

theorem star_initial_control {p : ℝ} (hp : (4/9:ℝ) < p) (hp' : p < P837Star37Numerics.Astar) :
    ∃ (q : ℕ→ℝ) (j : ℕ), j < 3 ∧
      optimum (colors 37) star_nonempty (star 37) (valid 37) q=p ∧
      q 0=8/27 ∧ q 37=4/9 ∧
      (∀ i∈leaves 37, 0 ≤ q i ∧ q i ≤ 4/9) ∧
      (∀ i∈leaves 37, i≠j+1 → q i=if i ≤ j then 0 else 4/9) ∧
      (Finset.Icc (j+1) 36).card ≥ 34 ∧
      (∀ i, i ∉ colors 37 → q i=4/9) :=
  star_initial_control_core (optimum (colors 37) star_nonempty (star 37) (valid 37))
    (fun _ hp hU => star_first_crossing hp hU)
    (fun q hq => (optimum_param_lipschitz (colors 37) star_nonempty (star 37)
      (valid 37) q hq).continuous) hp hp'

end P837Star37Bridge

end StarOptimizerChecks
end PMCombined3

/- Proof module: Round. -/
section PMCombined4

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
end PMCombined4

/- Proof module: Recur. -/
section PMCombined5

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
end PMCombined5

/- Proof module: Chain. -/
section PMCombined6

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
end PMCombined6

/- Proof module: Normalize. -/
section PMCombined7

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
end PMCombined7

/- Proof module: TemplateChain. -/
section PMCombined8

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
end PMCombined8

/- Proof module: Endpoint. -/
section PMCombined9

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
end PMCombined9

/- Proof module: GraphUtils. -/
section PMCombined10

namespace P837Transfer

open P837Range P837Substitution
open scoped BigOperators Topology

theorem move_eq_moveCoeff (c : ℕ → ℝ) (i : ℕ) (d : ℝ) :
    move c i d = moveCoeff c {i} d := by
  funext j
  simp [move,moveCoeff]

theorem move_zero (c : ℕ → ℝ) (i : ℕ) : move c i 0 = c := by
  funext k
  simp [move]

theorem functional_move (R : Finset ℕ) (T : Finset (ℕ×ℕ×ℕ))
    (c w : ℕ → ℝ) (i : ℕ) (hi : i ∈ R) (d : ℝ) :
    functional R T (move c i d) w = functional R T c w + d*(w i)^3 := by
  rw [move_eq_moveCoeff, functional_moveCoeff R T c w {i}
    (Finset.singleton_subset_iff.mpr hi) 0 d, ← move_eq_moveCoeff, move_zero]
  simp

def Designated (idx : ℕ → ℕ) (r N i : ℕ) : Prop :=
  i = r ∨ ∃ j ≤ N, idx j = i

theorem reserve_ivt (R : Finset ℕ) (hR : R.Nonempty)
    (T : Finset (ℕ×ℕ×ℕ)) (hT : Valid R T)
    (c : ℕ → ℝ) (r : ℕ) (p ε : ℝ) (hε : 0 ≤ ε)
    (hbelow : optimum R hR T hT c ≤ p)
    (habove : p ≤ optimum R hR T hT (move c r (ε/2))) :
    ∃ u ∈ Set.Icc a (a+ε/2), optimum R hR T hT (move c r (u-a)) = p := by
  let φ (u : ℝ) := optimum R hR T hT (move c r (u-a))
  have hcont : Continuous φ := by
    apply (optimum_param_lipschitz R hR T hT (fun u => move c r (u-a)) ?_).continuous
    intro u v i _
    by_cases hi : i = r
    · subst i
      rw [move_eq,move_eq]
      have he : c r+(u-a)-(c r+(v-a)) = u-v := by ring
      rw [he]
    · rw [move_ne _ hi,move_ne _ hi,sub_self,abs_zero]
      exact abs_nonneg _
  have hlow : φ a ≤ p := by
    dsimp only [φ]
    rw [sub_self,move_zero]
    exact hbelow
  have hhi : p ≤ φ (a+ε/2) := by
    dsimp only [φ]
    rw [show a+ε/2-a=ε/2 by ring]
    exact habove
  exact intermediate_value_Icc (by linarith : a ≤ a+ε/2) hcont.continuousOn ⟨hlow,hhi⟩

end P837Transfer
end PMCombined10

/- Proof module: InitialOn. -/
section PMCombined11

namespace P837Transfer
open P837Range P837Substitution

noncomputable def zeroExtend (R : Finset ℕ) (c : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i ∈ R then c i else 0

theorem initial_on (R : Finset ℕ) (hR : R.Nonempty)
    (T : Finset (ℕ×ℕ×ℕ)) (hT : Valid R T) (idx : ℕ → ℕ)
    (r N : ℕ) (p : ℝ) (c : ℕ → ℝ) (x : ℝ)
    (hr : r ∈ R) (hidx : ∀ i ≤ N, idx i ∈ R)
    (hQ : optimum R hR T hT c = p) (hRes : c r = a)
    (hCur : c (idx 0) = a*(1-x))
    (hNext : ∀ i, 0 < i → i ≤ N → c (idx i) = a)
    (hfixed : ∀ i ∈ R, i ≠ idx 0 → Allowed (c i)) :
    ActiveTemplate (optimum R hR T hT) idx r N p 0 (zeroExtend R c) x := by
  have hopt := optimum_lipschitz (show (0:ℝ) ≤ 0 by norm_num)
    (isOptimum_optimum R hR T hT (zeroExtend R c)) (isOptimum_optimum R hR T hT c)
    (by intro i hi; simp [zeroExtend,hi])
  have heq : optimum R hR T hT (zeroExtend R c) = optimum R hR T hT c := by
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hopt (abs_nonneg _)))
  refine ⟨heq.trans hQ,by simpa [zeroExtend,hr] using hRes,
    by simpa [zeroExtend,hidx 0 (Nat.zero_le N)] using hCur,?_,?_⟩
  · intro i h1 h2
    simpa [zeroExtend,hidx i h2] using hNext i h1 h2
  · intro i hi
    by_cases hm : i ∈ R
    · simpa [zeroExtend,hm] using hfixed i hm hi
    · simpa [zeroExtend,hm] using allowed_zero

end P837Transfer
end PMCombined11

/- Proof module: PinnedTemplate. -/
section PMCombined12

namespace P837Transfer

theorem template_transfer_keep {W : Type*}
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
    (Keep : (ℕ → ℝ) → Prop)
    (keepMove : ∀ c i d, (i = r ∨ ∃ j ≤ N, idx j = i) → Keep c → Keep (move c i d))
    (hsize : (N = 6 ∧ 1/(10:ℝ)^15 ≤ ε) ∨ (N = 33 ∧ Real.exp (-1000000000) ≤ ε))
    (initial : ∃ c x, (ActiveTemplate Q idx r N p 0 c x ∧ Keep c) ∧ 0 ≤ x ∧ x ≤ 1)
    (compensate : ∀ j < N, ∀ c x, ActiveTemplate Q idx r N p j c x → Keep c →
      0 ≤ x → x ≤ 1 →
      let d := a*upError x
      ∃ t, 0 ≤ t ∧ t ≤ κ*d ∧
        Q (move (move c (idx j) d) (idx (j+1)) (-t)) = p)
    (hRatio : ∀ c x, ActiveTemplate Q idx r N p N c x → Keep c → 0 ≤ x → x < 1 →
      ∀ w, score c w = p → mass w (idx N) ≤ κ*mass w r) :
    ∃ c, Keep c ∧ c r = a ∧ (∀ i, i ≠ r → Allowed (c i)) ∧
      Q c ≤ p ∧ p ≤ Q (move c r (ε/2)) := by
  let A (j : ℕ) (c : ℕ → ℝ) (x : ℝ) := ActiveTemplate Q idx r N p j c x ∧ Keep c
  let F (c : ℕ → ℝ) := Keep c ∧ c r = a ∧ (∀ i, i ≠ r → Allowed (c i)) ∧
    Q c ≤ p ∧ p ≤ Q (move c r (ε/2))
  apply finite_transfer A F N ε hsize initial
  · intro j hj c x hcK hx hx1
    obtain ⟨hc,hKeep⟩ := hcK
    let d := a*upError x
    have hcoeff := (raw_up_step hx hx1).2.2
    obtain ⟨t,ht,htκ,hM⟩ := compensate j hj c x hc hKeep hx hx1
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
    have hKeep' : Keep c' :=
      keepMove _ _ _ (Or.inr ⟨j+1,hJ,rfl⟩)
        (keepMove _ _ _ (Or.inr ⟨j,hj.le,rfl⟩) hKeep)
    refine Or.inr ⟨c',t/a,⟨⟨hM,hcres,hcnew,?_,?_⟩,hKeep'⟩,hy,hyu⟩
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
  · intro c x hcK hx hx1 hB
    obtain ⟨hc,hKeep⟩ := hcK
    obtain ⟨w,hw⟩ := hmax c
    rw [hc.1] at hw
    let d := a*downError x
    let c' := move c (idx N) (-d)
    obtain ⟨hd,hcoeff,hgain⟩ := raw_last_step hx hx1 hB (hmass w r (Or.inl rfl)) (hRatio c x hc hKeep hx hx1 w hw)
    refine ⟨c',keepMove _ _ _ (Or.inr ⟨N,le_rfl,rfl⟩) hKeep,?_,?_,?_,?_⟩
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
end PMCombined12

/- Proof module: ConcreteTransfer. -/
section PMCombined13


namespace P837Transfer
open P837Range P837Substitution

theorem initial_box (R : Finset ℕ) (hR : R.Nonempty)
    (T : Finset (ℕ×ℕ×ℕ)) (hT : Valid R T) (idx : ℕ → ℕ)
    (r N : ℕ) (p : ℝ) (c : ℕ → ℝ)
    (hmem : ∀ i, Designated idx r N i → i ∈ R)
    (hQ : optimum R hR T hT c = p) (hRes : c r = a)
    (hCur : 0 ≤ c (idx 0) ∧ c (idx 0) ≤ a)
    (hNext : ∀ i, 0 < i → i ≤ N → c (idx i) = a)
    (hfixed : ∀ i ∈ R, i ≠ idx 0 → Allowed (c i)) :
    ∃ c' x, ActiveTemplate (optimum R hR T hT) idx r N p 0 c' x ∧
      0 ≤ x ∧ x ≤ 1 := by
  have ha : 0 < a := by norm_num [a]
  let x := (a-c (idx 0))/a
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr hCur.2) ha.le
  have hx1 : x ≤ 1 := (div_le_iff₀ ha).2 (by linarith only [hCur.1])
  have hCur' : c (idx 0) = a*(1-x) := by
    unfold x
    field_simp [ha.ne'] <;> ring
  exact ⟨zeroExtend R c,x,initial_on R hR T hT idx r N p c x
    (hmem r (Or.inl rfl)) (fun i hi => hmem _ (Or.inr ⟨i,hi,rfl⟩))
    hQ hRes hCur' hNext hfixed,hx,hx1⟩

end P837Transfer

namespace P837Transfer
open P837Range P837Substitution
open scoped Topology

theorem graph_template_transfer_keep (R : Finset ℕ) (hR : R.Nonempty)
    (T : Finset (ℕ×ℕ×ℕ)) (hT : Valid R T)
    (idx : ℕ → ℕ) (r N : ℕ) (p ε : ℝ) (hp : a < p)
    (hmem : ∀ i, Designated idx r N i → i ∈ R)
    (hinj : ∀ j ≤ N, ∀ i ≤ N, j ≠ i → idx j ≠ idx i)
    (hres : ∀ j ≤ N, idx j ≠ r)
    (Keep : (ℕ → ℝ) → Prop)
    (keepMove : ∀ c i d, Designated idx r N i → Keep c → Keep (move c i d))
    (hsize : (N = 6 ∧ 1/(10:ℝ)^15 ≤ ε) ∨ (N = 33 ∧ Real.exp (-1000000000) ≤ ε))
    (hinitial : ∃ c x, (ActiveTemplate (optimum R hR T hT) idx r N p 0 c x ∧ Keep c) ∧
      0 ≤ x ∧ x ≤ 1)
    (hratio : ∀ c, Keep c → (∀ i ∈ R, 0 ≤ c i ∧ c i ≤ a) → a < optimum R hR T hT c →
      ∀ w, Weights R w → functional R T c w = optimum R hR T hT c →
      ∀ i j, Designated idx r N i → Designated idx r N j → (w i)^3 ≤ κ*(w j)^3) :
    ∃ c, Keep c ∧ c r = a ∧ (∀ i, i ≠ r → Allowed (c i)) ∧
      ∃ u ∈ Set.Icc a (a+ε/2), optimum R hR T hT (move c r (u-a)) = p := by
  let Q := optimum R hR T hT
  let W := {w : ℕ → ℝ // Weights R w}
  let score (c : ℕ → ℝ) (w : W) := functional R T c w.1
  let mass (w : W) (j : ℕ) := (w.1 j)^3
  have hdesign (j : ℕ) (hj : j ≤ N) : Designated idx r N (idx j) := Or.inr ⟨j,hj,rfl⟩
  have hRdes : Designated idx r N r := Or.inl rfl
  have hlocal (i : ℕ) (hi : i = r ∨ i = idx N) : Designated idx r N i := by
    rcases hi with rfl | rfl
    · exact hRdes
    · exact hdesign N le_rfl
  have hmax (c : ℕ → ℝ) : ∃ w : W, score c w = Q c := by
    obtain ⟨w,hw,he⟩ := (isOptimum_optimum R hR T hT c).2
    exact ⟨⟨w,hw⟩,he⟩
  have hdom (c : ℕ → ℝ) (w : W) : score c w ≤ Q c :=
    (isOptimum_optimum R hR T hT c).1 w.1 w.2
  have hmass (w : W) (i : ℕ) (hi : i = r ∨ i = idx N) : 0 ≤ mass w i :=
    pow_nonneg (w.2.1 i (hmem i (hlocal i hi))) 3
  have hmove (c : ℕ → ℝ) (i : ℕ) (d : ℝ) (w : W) (hi : i = r ∨ i = idx N) :
      score (move c i d) w = score c w+d*mass w i :=
    functional_move R T c w.1 i (hmem i (hlocal i hi)) d
  have hCross (j : ℕ) (hj : j < N) (c : ℕ → ℝ) (x : ℝ)
      (hA : ActiveTemplate Q idx r N p j c x) (hKeep : Keep c) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
      let d := a*upError x
      ∃ t, 0 ≤ t ∧ t ≤ κ*d ∧
        Q (move (move c (idx j) d) (idx (j+1)) (-t)) = p := by
    dsimp only
    let d := a*upError x
    have hdn : 0 ≤ d := (raw_up_step hx hx1).1
    have hj1 : j+1 ≤ N := by omega
    let cc := compensate c (idx j) (idx (j+1)) d (κ*d)
    have heq : ∀ t, compensate c (idx j) (idx (j+1)) d t =
        move (move c (idx j) d) (idx (j+1)) (-t) := by
      intro t
      simp only [compensate,move_eq_moveCoeff]
    have hB (i : ℕ) (_ : i ∈ R) : 0 ≤ cc i ∧ cc i ≤ a := by
      have hh := compensation_box c (idx j) (idx (j+1))
        (hinj j hj.le _ hj1 (by omega)) x (κ*d) hx hx1
        (mul_nonneg (by norm_num [κ]) hdn) le_rfl
        hA.2.2.1 (hA.2.2.2.1 (j+1) (by omega) hj1)
        (active_coefficients Q idx r N p j c x hA hx hx1) i
      simpa only [cc,heq] using hh
    have hCK : Keep cc := by
      dsimp only [cc]
      rw [heq]
      exact keepMove _ _ _ (hdesign (j+1) hj1)
        (keepMove _ _ _ (hdesign j hj.le) hKeep)
    obtain ⟨t,ht,hot⟩ := compensation_crossing R hR T hT c
      (hmem _ (hdesign j hj.le)) (hmem _ (hdesign (j+1) hj1))
      hA.1 hp (by norm_num [κ]) hdn
      (fun w hw hwopt hgt => hratio cc hCK hB hgt w hw hwopt
        (idx j) (idx (j+1)) (hdesign j hj.le) (hdesign (j+1) hj1))
    exact ⟨t,ht.1,ht.2,by simpa only [heq] using hot⟩
  have hFinal (c : ℕ → ℝ) (x : ℝ)
      (hA : ActiveTemplate Q idx r N p N c x) (hKeep : Keep c) (hx : 0 ≤ x) (hx1 : x < 1)
      (w : W) (hw : score c w = p) :
      mass w (idx N) ≤ κ*mass w r := by
    have hQc : Q c = p := hA.1
    have hp' : a < Q c := by
      rw [hQc]
      exact hp
    have ho : score c w = Q c := hw.trans hQc.symm
    exact hratio c hKeep
      (fun i _ => active_coefficients Q idx r N p N c x hA hx hx1.le i)
      hp' w.1 w.2 ho (idx N) r (hdesign N le_rfl) hRdes
  obtain ⟨c,hKeep,hc,hfixed,hbelow,habove⟩ :=
    template_transfer_keep Q score mass idx r N p ε hmax hdom hmass hmove
      hinj hres Keep keepMove hsize hinitial hCross hFinal
  have hε : 0 ≤ ε := by
    rcases hsize with ⟨_,he⟩ | ⟨_,he⟩
    · exact (by positivity : (0:ℝ) ≤ 1/(10:ℝ)^15).trans he
    · exact (Real.exp_pos _).le.trans he
  exact ⟨c,hKeep,hc,hfixed,reserve_ivt R hR T hT c r p ε hε hbelow habove⟩

end P837Transfer

namespace P837Transfer
open P837Range P837Substitution

theorem graph_template_transfer_fixed0 (R : Finset ℕ) (hR : R.Nonempty)
    (T : Finset (ℕ×ℕ×ℕ)) (hT : Valid R T)
    (idx : ℕ → ℕ) (r N : ℕ) (p ε γ : ℝ) (hp : a < p)
    (hmem : ∀ i, Designated idx r N i → i ∈ R)
    (hno0 : ∀ i, Designated idx r N i → i ≠ 0)
    (hinj : ∀ j ≤ N, ∀ i ≤ N, j ≠ i → idx j ≠ idx i)
    (hres : ∀ j ≤ N, idx j ≠ r)
    (hsize : (N = 6 ∧ 1/(10:ℝ)^15 ≤ ε) ∨ (N = 33 ∧ Real.exp (-1000000000) ≤ ε))
    (hinitial : ∃ c x, (ActiveTemplate (optimum R hR T hT) idx r N p 0 c x ∧ c 0 = γ) ∧
      0 ≤ x ∧ x ≤ 1)
    (hratio : ∀ c, c 0 = γ → (∀ i ∈ R, 0 ≤ c i ∧ c i ≤ a) → a < optimum R hR T hT c →
      ∀ w, Weights R w → functional R T c w = optimum R hR T hT c →
      ∀ i j, Designated idx r N i → Designated idx r N j → (w i)^3 ≤ κ*(w j)^3) :
    ∃ c, c 0 = γ ∧ c r = a ∧ (∀ i, i ≠ r → Allowed (c i)) ∧
      ∃ u ∈ Set.Icc a (a+ε/2), optimum R hR T hT (move c r (u-a)) = p := by
  apply graph_template_transfer_keep R hR T hT idx r N p ε hp hmem hinj hres
    (fun c => c 0 = γ) ?_ hsize hinitial hratio
  intro c i d hi hc
  exact (move_ne c (hno0 i hi).symm d).trans hc

theorem initial_box_fixed0 (R : Finset ℕ) (hR : R.Nonempty)
    (T : Finset (ℕ×ℕ×ℕ)) (hT : Valid R T) (idx : ℕ → ℕ)
    (r N : ℕ) (p γ : ℝ) (c : ℕ → ℝ) (hR0 : 0 ∈ R)
    (hmem : ∀ i, Designated idx r N i → i ∈ R)
    (hQ : optimum R hR T hT c = p) (hRes : c r = a) (hApex : c 0 = γ)
    (hCur : 0 ≤ c (idx 0) ∧ c (idx 0) ≤ a)
    (hNext : ∀ i, 0 < i → i ≤ N → c (idx i) = a)
    (hfixed : ∀ i ∈ R, i ≠ idx 0 → Allowed (c i)) :
    ∃ c' x, (ActiveTemplate (optimum R hR T hT) idx r N p 0 c' x ∧ c' 0 = γ) ∧
      0 ≤ x ∧ x ≤ 1 := by
  have ha : 0 < a := by norm_num [a]
  let x := (a-c (idx 0))/a
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr hCur.2) ha.le
  have hx1 : x ≤ 1 := (div_le_iff₀ ha).2 (by linarith only [hCur.1])
  have hCur' : c (idx 0) = a*(1-x) := by
    unfold x
    field_simp [ha.ne'] <;> ring
  refine ⟨zeroExtend R c,x,⟨initial_on R hR T hT idx r N p c x
    (hmem r (Or.inl rfl)) (fun i hi => hmem _ (Or.inr ⟨i,hi,rfl⟩))
    hQ hRes hCur' hNext hfixed, ?_⟩,hx,hx1⟩
  simpa [zeroExtend,hR0] using hApex

end P837Transfer

namespace P837Transfer
open P837Range P837Substitution

theorem allowed_mem_spectrum {x : ℝ} (h : Allowed x) : x ∈ Spectrum := by
  obtain ⟨m,rfl⟩ := h
  cases m with
  | zero =>
    simpa [beta,a] using P837Star.four_ninths_mem_spectrum
  | succ m =>
    simpa [beta,a,P837Star.level,one_div] using P837Star.star_mem_spectrum (m+1) (by omega)

theorem coefficient_transfer_spectrum (R : Finset ℕ) (hR : R.Nonempty)
    (T : Finset (ℕ×ℕ×ℕ)) (hT : Valid R T)
    (c : ℕ → ℝ) (r : ℕ) (u p : ℝ) (hc : c r = a)
    (hfixed : ∀ i ∈ R, i ≠ r → Allowed (c i))
    (hu : u ∈ Spectrum)
    (he : optimum R hR T hT (move c r (u-a)) = p) :
    p ∈ Spectrum := by
  have hop := isOptimum_optimum R hR T hT (move c r (u-a))
  rw [he] at hop
  apply spectrum_optimum R T _ hT _ hop
  intro i hi
  by_cases hir : i = r
  · subst i
    rw [move_eq,hc,show a+(u-a)=u by ring]
    exact hu
  · rw [move_ne _ hir]
    exact allowed_mem_spectrum (hfixed i hi hir)

end P837Transfer
end PMCombined13

/- Proof module: StarIntervalContract. -/
section PMCombined14


section StarIntervalChecks

namespace P837Star37Bridge
open P837Glue P837Range P837Star P837Substitution
open P837Transfer

private theorem star_interval_core
    (T : Finset (ℕ×ℕ×ℕ)) (hT : Valid (colors 37) T) (p : ℝ)
    (hInitial : ∃ (c : ℕ→ℝ) (j : ℕ), j < 3 ∧
      optimum (colors 37) star_nonempty T hT c=p ∧
      c 0=8/27 ∧ c 37=4/9 ∧
      (∀ i∈leaves 37, 0 ≤ c i ∧ c i ≤ 4/9) ∧
      (∀ i∈leaves 37, i≠j+1 → c i=if i ≤ j then 0 else 4/9) ∧
      (Finset.Icc (j+1) 36).card ≥ 34 ∧
      (∀ i, i ∉ colors 37 → c i=4/9))
    (hRatio : ∀ q w, Weights (colors 37) w → q 0=8/27 →
      (∀ i∈leaves 37, 0 ≤ q i ∧ q i ≤ 4/9) →
      (∀ v, Weights (colors 37) v → functional (colors 37) T q v ≤
        functional (colors 37) T q w) →
      (4/9:ℝ) < functional (colors 37) T q w →
      (∀ i∈leaves 37, (73/5550:ℝ) < w i) ∧
      ∀ i∈leaves 37, ∀ k∈leaves 37, (w i)^3 < ((10/9:ℝ)^3)*(w k)^3)
    (hL : 4/9+Real.exp (-(10:ℝ)^9) < p) :
    ∃ u ∈ Set.Icc (4/9:ℝ) (4/9+(p-4/9)/2), u∈Spectrum → p∈Spectrum := by
  have hp : P837Transfer.a < p := by
    change (4/9:ℝ) < p
    exact (le_add_of_nonneg_right (Real.exp_pos _).le).trans_lt hL
  obtain ⟨c,j,hj,hOpt,hC0,hC37,hbox,hcfixed,_,hout⟩ := hInitial
  let idx (i : ℕ) := j+1+i
  have hdes (i : ℕ) (hi : Designated idx 37 33 i) : i ∈ leaves 37 := by
    rcases hi with rfl|⟨k,hk,rfl⟩
    · exact Finset.mem_Icc.mpr ⟨by decide,by decide⟩
    · apply Finset.mem_Icc.mpr
      dsimp [idx]
      omega
  have hmem (i : ℕ) (hi : Designated idx 37 33 i) : i ∈ colors 37 :=
    Finset.mem_insert_of_mem (hdes i hi)
  have hno (i : ℕ) (hi : Designated idx 37 33 i) : i≠0 := by
    have h := (Finset.mem_Icc.mp (hdes i hi)).1
    omega
  have hinj : ∀ k ≤ 33, ∀ i ≤ 33, k≠i → idx k≠idx i := by
    intro k hk i hi hne hab
    dsimp [idx] at hab
    omega
  have hres : ∀ k ≤ 33, idx k≠37 := by
    intro k hk he
    dsimp [idx] at he
    omega
  have hsize : (33=6 ∧ (1:ℝ)/(10:ℝ)^15 ≤ p-4/9) ∨
      (33=33 ∧ Real.exp (-1000000000) ≤ p-4/9) := by
    apply Or.inr
    refine ⟨rfl,?_⟩
    have h : -(10:ℝ)^9 = -1000000000 := by norm_num
    rw [h] at hL
    linarith only [hL]
  have hbase : 0 ∈ colors 37 := by simp [colors]
  have hcur : 0 ≤ c (idx 0) ∧ c (idx 0) ≤ P837Transfer.a :=
    hbox _ (hdes _ (Or.inr ⟨0,by decide,rfl⟩))
  have hnxt : ∀ k, 0 < k → k ≤ 33 → c (idx k)=P837Transfer.a := by
    intro k hk hk'
    have hx := hcfixed _ (hdes _ (Or.inr ⟨k,hk',rfl⟩)) (by dsimp [idx]; omega)
    have hnx : ¬idx k ≤ j := by dsimp [idx]; omega
    simpa only [if_neg hnx,P837Transfer.a] using hx
  have hf : ∀ i∈colors 37, i≠idx 0 → Allowed (c i) := by
    intro i hi hne
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [hC0]
      exact ⟨3,by norm_num [P837Transfer.beta,P837Transfer.a]⟩
    · have hi' : i≠j+1 := by simpa [idx] using hne
      rw [hcfixed i hi hi']
      split_ifs
      · exact allowed_zero
      · exact allowed_base
  have init := initial_box_fixed0 (colors 37) star_nonempty T hT
    idx 37 33 p (8/27) c hbase hmem hOpt hC37 hC0 hcur hnxt hf
  have hr :
      ∀ c, c 0=(8/27:ℝ) → (∀ i∈colors 37,0 ≤ c i ∧ c i ≤ P837Transfer.a) →
        P837Transfer.a < optimum (colors 37) star_nonempty T hT c →
        ∀ w, Weights (colors 37) w →
          functional (colors 37) T c w =
            optimum (colors 37) star_nonempty T hT c →
          ∀ i k, Designated idx 37 33 i → Designated idx 37 33 k →
            (w i)^3 ≤ P837Transfer.κ*(w k)^3 := by
    intro c hq0 hq hp w hw hv i k hi hk
    have hOptimum : IsOptimum (colors 37) T c
        (optimum (colors 37) star_nonempty T hT c) :=
      isOptimum_optimum _ _ _ _ _
    have hvmax : ∀ v, Weights (colors 37) v →
      functional (colors 37) T c v ≤ functional (colors 37) T c w := by
      intro v hv'
      rw [hv]
      exact hOptimum.1 v hv'
    have hpw : (4/9:ℝ) < functional (colors 37) T c w := by rwa [hv]
    have hρ := (hRatio c w hw hq0
      (fun k hk' => hq k (Finset.mem_insert_of_mem hk')) hvmax hpw).2 i (hdes i hi) k (hdes k hk)
    unfold P837Transfer.κ
    convert hρ.le using 1 <;> norm_num
  obtain ⟨q,hq0,hqr,hfixed,u,hu,hUeq⟩ := graph_template_transfer_fixed0
    (colors 37) star_nonempty T hT idx 37 33 p (p-4/9) (8/27)
    hp hmem hno hinj hres hsize init hr
  refine ⟨u,hu,?_⟩
  intro hSu
  exact coefficient_transfer_spectrum (colors 37) star_nonempty T hT
    q 37 u p hqr (fun i _ hi => hfixed i hi) hSu hUeq

theorem star_interval_reduction (p : ℝ)
    (hL : 4/9+Real.exp (-(10:ℝ)^9) < p) (hU : p ≤ 4/9+2/10^6) :
    ∃ u ∈ Set.Icc (4/9:ℝ) (4/9+(p-4/9)/2), u∈Spectrum → p∈Spectrum :=
  star_interval_core (star 37) (valid 37) p
    (star_initial_control ((le_add_of_nonneg_right (Real.exp_pos _).le).trans_lt hL)
      (hU.trans_lt P837Star37Numerics.Astar_bounds.1))
    star_ratio_actual hL

end P837Star37Bridge

end StarIntervalChecks
end PMCombined14


theorem goal : (
  let S : Set ℝ :=
    let weights := fun (R : Finset ℕ) (w : ℕ → ℝ) =>
        (∀ i ∈ R, 0 ≤ w i) ∧ R.sum w = 1
      let cubic := fun (T : Finset (ℕ × ℕ × ℕ)) (w : ℕ → ℝ) =>
        6 * T.sum (fun p => w p.1 * (w p.2.1 * w p.2.2))
      { x | 0 ≤ x ∧ ∀ η > (0 : ℝ),
          ∃ (R : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ)) (w : ℕ → ℝ),
            (∀ p ∈ T, p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧
              p.1 ∈ R ∧ p.2.1 ∈ R ∧ p.2.2 ∈ R) ∧ weights R w ∧
            x - η < cubic T w ∧ ∀ u, weights R u → cubic T u ≤ x }
  ;
  ∀ p : ℝ, 4/9 + Real.exp (-(10:ℝ)^9) < p → p ≤ 4/9 + 2/10^6 →
      ∃ u ∈ Set.Icc (4/9:ℝ) (4/9+(p-4/9)/2), u ∈ S → p ∈ S
) :=
  by
    dsimp only
    exact P837Star37Bridge.star_interval_reduction

end ProofMeshHelpers
example : proofMeshFrozenType := @goal
end ProofMesh.Node_p837_refine_star_halving_v1
end
