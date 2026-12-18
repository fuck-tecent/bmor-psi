import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Tensor
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Gauge
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Split
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Entries

namespace FullMoment.Germ
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action
open scoped Classical
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {r : Radius}

/- A coefficient formula for each column of the original Dwork connection.
   Only summability uses the radius. Thus restriction of a block works
   between any two radii on which the two connections are defined. -/
def postDown (r : Radius) (i : I) (t : Prop) : Op 3 I r :=
  if t then 1 else down 3 r i

def entryAt (r : Radius) (i : I) (t : Prop) (v u : Index I) : Op 3 I r →L[K] K :=
  (WeightedC0.coordCLM (p := 3) (w := rad 3 r) v).comp ((postDown r i t).comp
    (ContinuousLinearMap.apply K (TSeries 3 I r) (basic 3 r u)))

def lowered (i : I) (t : Prop) (u : Index I) : Index I :=
  if t then u else u - coord i

def entryDelta (i : I) (t : Prop) (v u : Index I) : K :=
  if v = lowered i t u then 1 else 0

lemma postDown_basic (r : Radius) (i : I) (t : Prop) (v u : Index I) :
    postDown r i t (basic 3 r u) v = entryDelta i t v u := by
  by_cases ht : t <;>
    simp only [postDown, ht, ite_true, ite_false, one_apply_eq_self, down_basis, entryDelta,
      lowered] <;> rw [basic, WeightedC0.single_apply]

lemma entryAt_mov (r : Radius) (i : I) (t : Prop) (v u m : Index I) :
    entryAt r i t v u (mov 3 r m) = entryDelta i t v (u + m) := by
  change postDown r i t (mov 3 r m (basic 3 r u)) v = _
  rw [mov_basic, postDown_basic]

lemma entryAt_shift (r : Radius) (i : I) (t : Prop) (v u : Index I) (T : Finset I) :
    entryAt r i t v u (shiftE 3 r T i) =
      ((u i : K) + half 3 T i) * entryDelta i t v u := by
  let f := (WeightedC0.coordCLM (p := 3) (w := rad 3 r) v).comp (postDown r i t)
  change f (shiftE 3 r T i (basic 3 r u)) = _
  rw [shiftE, add_apply, smul_apply, one_apply_eq_self, E_basic, map_add, map_smul,
    map_smul, smul_eq_mul, smul_eq_mul, ← add_mul]
  exact congrArg (fun z => ((u i : K) + half 3 T i) * z) (postDown_basic r i t v u)

def etaEntry (i : I) (t : Prop) (v u : Index I) (a : K) (m : Index I) : K :=
  ∑' l : ℕ, (dworkEtaCoeff 3 l * a^(3^l)) * entryDelta i t v (u + (3^l : ℕ) • m)

lemma entryAt_eta (i : I) (t : Prop) (v u : Index I) (a : K) (m : Index I)
    (ha : ‖a‖ ≤ 1) (hm : good 3 r (total m)) :
    entryAt r i t v u (eta r a m) = etaEntry i t v u a m := by
  let f := entryAt r i t v u
  have hh : HasSum (fun l => f (tailOp r a m (dworkEtaCoeff 3) l)) (f (eta r a m)) :=
    (eta_sum ha hm).hasSum.map f.toLinearMap.toAddMonoidHom f.continuous
  refine Eq.trans hh.tsum_eq.symm (tsum_congr fun l => ?_)
  unfold f
  rw [tailOp, map_smul, smul_eq_mul, entryAt_mov]

def derivEntry (i : I) (t : Prop) (v u : Index I) (T : Finset I) (a : J → K) (W : J → Index I) : K :=
  ((u i : K) + half 3 T i) * entryDelta i t v u +
    ∑ j, (W j i : K) * etaEntry i t v u (a j) (W j)

lemma entryAt_twisted (i : I) (t : Prop) (v u : Index I) (T : Finset I)
    (a : J → K) (W : J → Index I) (h : supported 3 r W univ a) :
    entryAt r i t v u (twistedE r T a W i) = derivEntry i t v u T a W := by
  rw [twistedE, connection, map_add, entryAt_shift, map_sum, derivEntry]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, entryAt_eta i t v u _ _ (h.1 j (mem_univ _)) (h.2 j (mem_univ _))]

theorem deriv_entry (i : I) (v u : Index I) (T : Finset I)
    (a : J → K) (W : J → Index I) (h : supported 3 r W univ a) :
    matrixEntry (Action.deriv r T a W i) v u = derivEntry i (i ∈ T) v u T a W := by
  rw [← entryAt_twisted i _ _ _ _ _ _ h]
  change Action.deriv r T a W i (basic 3 r u) v =
    postDown r i (i ∈ T) (twistedE r T a W i (basic 3 r u)) v
  by_cases hi : i ∈ T
  · rw [Action.deriv, ite_eq_left hi, postDown, ite_eq_left hi, one_apply_eq_self]
  rw [Action.deriv, ite_eq_right hi, postDown, ite_eq_right hi, mul_apply_eq_comp]

theorem etaEntry_zero (i : I) (v u : Index I) (a : K) (m : Index I) (hv : v i = 0)
    (hm : m i ≠ 0) : etaEntry i True v u a m = 0 := by
  unfold etaEntry
  refine Eq.trans (tsum_congr fun l => show _ = (0 : K) from ?_) tsum_zero
  have hne : v ≠ u + (3^l : ℕ) • m := by
    intro he
    have h := congrFun he i
    simp only [hv, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
    have hh : 0 < (3^l : ℕ) * m i := by positivity
    omega
  rw [entryDelta, lowered, ite_eq_left trivial, ite_eq_right hne, mul_zero]

theorem twistedE_entry_zero (i : I) (v u : Index I) (T : Finset I)
    (a : J → K) (W : J → Index I) (h : supported 3 r W univ a)
    (hi : i ∉ T) (hv : v i = 0) :
    matrixEntry (twistedE r T a W i) v u = 0 := by
  have he : matrixEntry (twistedE r T a W i) v u = entryAt r i True v u (twistedE r T a W i) := by
    change twistedE r T a W i (basic 3 r u) v =
      postDown r i True (twistedE r T a W i (basic 3 r u)) v
    rw [postDown, ite_eq_left trivial, one_apply_eq_self]
  rw [he, entryAt_twisted i True _ _ _ _ _ h, derivEntry]
  refine Eq.trans (congrArg₂ (· + ·) (show _ = (0 : K) from ?_)
    (sum_eq_zero fun j _ => ?_)) (zero_add _)
  · by_cases hu : v = u
    · subst u
      simp [half, hi, hv]
    simp [entryDelta, lowered, hu]
  by_cases hj : W j i = 0
  · simp [hj]
  rw [etaEntry_zero i v u _ _ hv hj, mul_zero]


end
end FullMoment.Germ

namespace FullMoment.Germ
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action
open scoped Classical
noncomputable section

variable {k d M : ℕ} {ι : Type} [Fintype ι]

abbrev chainIdx (k : ℕ) := Index (Option (ChainBlock k))

def otherRows (i : Fin k) (v u : chainIdx k) : Prop :=
  u none = 0 ∧ ∀ j : Fin k, j ≠ i → rowOf (rest v) j = rowOf (rest u) j

lemma lowered_chain (i : Fin k) (l : Fin 6) (t : Prop) (v u : chainIdx k)
    (hv : v none = 0) (m : Index (Fin 6)) (a : ℕ) :
    v = lowered (some (i,l)) t (u + a • chainEmbIdx i m) ↔
      otherRows i v u ∧ rowOf (rest v) i = lowered l t (rowOf (rest u) i + a • m) := by
  let y := lowered (some (i,l)) t (u + a • chainEmbIdx i m)
  have hy : y none = u none := by
    by_cases ht : t <;> simp [y, lowered, ht, chainEmbIdx, coord]
  have hrow : rowOf (rest y) i = lowered l t (rowOf (rest u) i + a • m) := by
    funext x
    by_cases ht : t <;> by_cases hx : x = l <;>
      simp [y, lowered, ht, rowOf, rest, chainEmbIdx, coord, hx]
  have hother (j : Fin k) (hj : j ≠ i) : rowOf (rest y) j = rowOf (rest u) j := by
    funext x
    by_cases ht : t <;> simp [y, lowered, ht, rowOf, rest, chainEmbIdx, coord, hj]
  change v = y ↔ _
  constructor
  · intro he
    rw [he] at hv ⊢
    exact ⟨⟨hy.symm.trans hv,hother⟩,hrow⟩
  rintro ⟨⟨hu,ho⟩,hi⟩
  funext x
  rcases x with _ | ⟨j,x⟩
  · exact hv.trans (hy.trans hu).symm
  by_cases hj : j = i
  · subst j
    exact congrFun (hi.trans hrow.symm) x
  exact congrFun ((ho j hj).trans (hother j hj).symm) x

lemma delta_chain (i : Fin k) (l : Fin 6) (t : Prop) (v u : chainIdx k)
    (hv : v none = 0) (m : Index (Fin 6)) (a : ℕ) :
    entryDelta (some (i,l)) t v (u + a • chainEmbIdx i m) =
      if otherRows i v u then entryDelta l t (rowOf (rest v) i) (rowOf (rest u) i + a • m)
        else 0 := by
  simp only [entryDelta, lowered_chain i l t v u hv m a, ite_and]

lemma eta_chain (i : Fin k) (l : Fin 6) (t : Prop) (v u : chainIdx k)
    (hv : v none = 0) (a : K) (m : Index (Fin 6)) :
    etaEntry (some (i,l)) t v u a (chainEmbIdx i m) =
      if otherRows i v u then etaEntry l t (rowOf (rest v) i) (rowOf (rest u) i) a m
        else 0 := by
  by_cases ho : otherRows i v u
  · rw [ite_eq_left ho]
    refine tsum_congr fun n => ?_
    rw [delta_chain i l t v u hv m, ite_eq_left ho]
  rw [ite_eq_right ho]
  refine Eq.trans (tsum_congr fun n => show _ = (0 : K) from ?_) tsum_zero
  rw [delta_chain i l t v u hv m, ite_eq_right ho, mul_zero]

lemma eta_edge_zero (i : Fin k) (l : Fin 6) (t : Prop) (v u : chainIdx k)
    (hv : v none = 0) (a : K) (m : Index (ChainBlock k)) :
    etaEntry (some (i,l)) t v u a (chainHEdge m) = 0 := by
  unfold etaEntry
  refine Eq.trans (tsum_congr fun n => show _ = (0 : K) from ?_) tsum_zero
  have hne : v ≠ lowered (some (i,l)) t (u + (3^n : ℕ) • chainHEdge m) := by
    intro he
    have hx := congrFun he none
    have hp : 0 < (3:ℕ)^n := by positivity
    by_cases ht : t <;> simp [ht, lowered, chainHEdge, coord, hv] at hx <;> omega
  rw [entryDelta, ite_eq_right hne, mul_zero]

variable (c : FF 3 d 1) (k M : ℕ) (b : ι → Poly) (Δ : Poly)

abbrev chainA := fun j => lift 3 d 1 (chainSplitCoeffs c k M b Δ j)
abbrev blockA := fun j => lift 3 1 1 (phaseCoeffs 1 (sixPoly b Δ) j)

lemma derivEntry_chainSum (i : Fin k) (l : Fin 6) (t : Prop) (v u : chainIdx k)
    (hv : v none = 0) :
    (∑ j, (chainSplitIndices k M b Δ j (some (i,l)) : K) *
      etaEntry (some (i,l)) t v u (chainA c k M b Δ j) (chainSplitIndices k M b Δ j)) =
    if otherRows i v u then
      ∑ j, (phaseIndices (sixPoly b Δ) j l : K) *
        etaEntry l t (rowOf (rest v) i) (rowOf (rest u) i) (blockA b Δ j)
          (phaseIndices (sixPoly b Δ) j) else 0 := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hz : (∑ j : Option ↥(chainEdgePoly k M).support,
      (chainSplitIndices k M b Δ (.inr j) (some (i,l)) : K) *
      etaEntry (some (i,l)) t v u (chainA c k M b Δ (.inr j))
        (chainSplitIndices k M b Δ (.inr j))) = 0 := by
    refine sum_eq_zero fun j _ => ?_
    cases j <;> rw [chainSplitIndices, eta_edge_zero i l t v u hv, mul_zero]
  rw [hz, add_zero]
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · by_cases ho : otherRows i v u
    · rw [ite_eq_left ho]
      refine sum_congr rfl fun j _ => ?_
      rw [chainSplitIndices, eta_chain i l t v u hv, ite_eq_left ho]
      simp [chainEmbIdx, chainA, blockA, chainSplitCoeffs, phaseCoeffs_lift]
    rw [ite_eq_right ho]
    refine sum_eq_zero fun j _ => ?_
    rw [chainSplitIndices, eta_chain i l t v u hv, ite_eq_right ho, mul_zero]
  intro j _ hj
  refine sum_eq_zero fun a _ => ?_
  have hz' : chainSplitIndices k M b Δ (.inl (j,a)) (some (i,l)) = 0 := by
    simp [chainSplitIndices, chainEmbIdx, Ne.symm hj]
  rw [hz', Nat.cast_zero, zero_mul]

theorem derivEntry_chain (i : Fin k) (l : Fin 6) (v u : chainIdx k) (hv : v none = 0) :
    derivEntry (some (i,l)) (some (i,l) ∈ chainPlusMask k) v u (chainPlusMask k)
      (chainA c k M b Δ) (chainSplitIndices k M b Δ) =
    if otherRows i v u then
      derivEntry l (l ∈ sixMask) (rowOf (rest v) i) (rowOf (rest u) i) sixMask
        (blockA b Δ) (phaseIndices (sixPoly b Δ)) else 0 := by
  have hm : some (i,l) ∈ chainPlusMask k ↔ l ∈ sixMask := by
    simp [chainPlusMask, chainBodyMask]
  have hh : half 3 (chainPlusMask k) (some (i,l)) = half 3 sixMask l := by
    by_cases hl : l ∈ sixMask <;> simp only [half, hm, hl, ite_true, ite_false]
  have hδ := delta_chain i l (l ∈ sixMask) v u hv 0 0
  simp only [zero_smul, add_zero] at hδ
  rw [propext hm, derivEntry, derivEntry, hh, hδ, derivEntry_chainSum c k M b Δ i l _ v u hv]
  by_cases ho : otherRows i v u
  · simp only [ho, ite_true]
  simp [ho]

variable {c k M b Δ} {hd : 0 < d} {r s : Radius}

theorem deriv_slice
    (R : SplitReal b Δ k M c hd r)
    (B : Realization (by decide : 0 < 1) (phaseCoeffs 1 (sixPoly b Δ))
      (phaseIndices (sixPoly b Δ)) s)
    (i : Fin k) (l : Fin 6) (v u : chainIdx k) (hv : v none = 0) :
    matrixEntry (Action.deriv r (chainPlusMask k) (chainA c k M b Δ)
      (chainSplitIndices k M b Δ) (some (i,l))) v u =
    if u none = 0 ∧ ∀ j : Fin k, j ≠ i → rowOf (rest v) j = rowOf (rest u) j then
      matrixEntry (Action.deriv s sixMask (blockA b Δ) (phaseIndices (sixPoly b Δ)) l)
        (rowOf (rest v) i) (rowOf (rest u) i) else 0 := by
  rw [deriv_entry _ _ _ _ _ _ R.support_lift, deriv_entry _ _ _ _ _ _ B.support_lift]
  exact Eq.trans (derivEntry_chain c k M b Δ i l v u hv) (ite_congr rfl (fun _ => rfl) (fun _ => rfl))

theorem twistedE_slice (R : SplitReal b Δ k M c hd r) (v u : chainIdx k) (hv : v none = 0) :
    matrixEntry (twistedE r (chainPlusMask k) (chainA c k M b Δ)
      (chainSplitIndices k M b Δ) none) v u = 0 :=
  twistedE_entry_zero none v u (chainPlusMask k) _ _ R.support_lift (by simp [chainPlusMask]) hv

theorem logDir_slice_zero (R : SplitReal b Δ k M c hd r) (v u : chainIdx k)
    (hv : v none = 0) :
    matrixEntry (Realization.logDir none none (Action.deriv r (chainPlusMask k) (chainA c k M b Δ)
      (chainSplitIndices k M b Δ) none)) v u = 0 := by
  have hn : none ∉ chainPlusMask k := by simp [chainPlusMask]
  rw [Realization.logDir, ite_eq_left rfl, Action.deriv, ite_eq_right hn, ← mul_assoc,
    keep_twisted R.support_lift hn]
  exact twistedE_slice R v u hv

theorem logDir_slice
    (R : SplitReal b Δ k M c hd r)
    (B : Realization (by decide : 0 < 1) (phaseCoeffs 1 (sixPoly b Δ))
      (phaseIndices (sixPoly b Δ)) s)
    (i : Fin k) (l : Fin 6) (v u : chainIdx k) (hv : v none = 0) :
    matrixEntry (Realization.logDir none (some (i,l)) (Action.deriv r (chainPlusMask k)
      (chainA c k M b Δ) (chainSplitIndices k M b Δ) (some (i,l)))) v u =
    if u none = 0 ∧ ∀ j : Fin k, j ≠ i → rowOf (rest v) j = rowOf (rest u) j then
      matrixEntry (Action.deriv s sixMask (blockA b Δ) (phaseIndices (sixPoly b Δ)) l)
        (rowOf (rest v) i) (rowOf (rest u) i) else 0 := by
  rw [Realization.logDir, ite_eq_right (by simp : some (i,l) ≠ none)]
  exact deriv_slice R B i l v u hv


end
end FullMoment.Germ

namespace FullMoment.Germ
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] {k : ℕ} {r : Radius}
    {l : Dual I r} {L : Dual (Option (Fin k × I)) r}

theorem faceBoundary (h : ∀ u, L (basic 3 r u) = faceValue k l u)
    (F : Op 3 I r) (G : Op 3 (Option (Fin k × I)) r) (i : Fin k)
    (hf : ∀ x, l (F x) = 0)
    (hg : ∀ (v u : Index (Option (Fin k × I))), v none = 0 →
      matrixEntry G v u =
        if u none = 0 ∧ ∀ j : Fin k, j ≠ i → rowOf (rest v) j = rowOf (rest u) j then
          matrixEntry F (rowOf (rest v) i) (rowOf (rest u) i) else 0) :
    ∀ x, L (G x) = 0 := by
  suffices H : L.comp G = 0 by
    exact fun x => DFunLike.congr_fun H x
  apply dual_ext
  intro u
  change L (G (basic 3 r u)) = 0
  by_cases hu : u none = 0
  · let a (j : Fin k) := if j = i then F (basic 3 r (rowOf (rest u) i))
      else basic 3 r (rowOf (rest u) j)
    have ha (v : Fin k → Index I) : G (basic 3 r u) (faceIndex v) = ∏ j, a j (v j) := by
      change matrixEntry G (faceIndex v) u = _
      rw [hg (faceIndex v) u rfl]
      by_cases hv : ∀ j : Fin k, j ≠ i → rowOf (rest (faceIndex v)) j = rowOf (rest u) j
      · rw [ite_eq_left ⟨hu, hv⟩, prod_eq_single_of_mem i (mem_univ _)]
        · rw [show a i = F (basic 3 r (rowOf (rest u) i)) from ite_eq_left rfl]
          rfl
        intro j _ hj
        have hj' : v j = rowOf (rest u) j := hv j hj
        rw [show a j = basic 3 r (rowOf (rest u) j) from ite_eq_right hj,
          basic, WeightedC0.single_apply, ite_eq_left hj']
      rw [ite_eq_right (fun he => hv he.2)]
      obtain ⟨j,hj⟩ := not_forall.mp hv
      obtain ⟨hj,hj'⟩ := not_imp.mp hj
      symm
      apply prod_eq_zero (mem_univ j)
      rw [show a j = basic 3 r (rowOf (rest u) j) from ite_eq_right hj,
          basic, WeightedC0.single_apply, ite_eq_right (show v j ≠ rowOf (rest u) j from hj')]
    rw [faceTensor h _ a ha]
    exact prod_eq_zero (mem_univ i) (by simp [a, hf])
  refine faceZero h _ fun v => ?_
  exact (hg (faceIndex v) u rfl).trans (ite_eq_right (fun he => hu he.1))

theorem faceBoundary_zero (h : ∀ u, L (basic 3 r u) = faceValue k l u)
    (G : Op 3 (Option (Fin k × I)) r)
    (hg : ∀ (v u : Index (Option (Fin k × I))), v none = 0 →
      matrixEntry G v u = 0) : ∀ x, L (G x) = 0 := by
  suffices H : L.comp G = 0 by
    exact fun x => DFunLike.congr_fun H x
  apply dual_ext
  intro u
  exact faceZero h _ fun v => hg (faceIndex v) u rfl

variable {d M : ℕ} {ι : Type} [Fintype ι] {b : ι → Poly} {Δ : Poly} {hd : 0 < d}
    {c : FF 3 d 1} {l : Dual (Fin 6) r} {L : Dual (Option (ChainBlock k)) r}

theorem chain_faceBoundary (h : ∀ u, L (basic 3 r u) = faceValue k l u)
    (R : SplitReal b Δ k M c hd r)
    (B : Realization (by decide : 0 < 1) (phaseCoeffs 1 (sixPoly b Δ))
      (phaseIndices (sixPoly b Δ)) r)
    (hf : ∀ i x, l (Action.deriv r sixMask (blockA b Δ) (phaseIndices (sixPoly b Δ)) i x) = 0)
    (j : Option (ChainBlock k)) :
    ∀ x, L (Realization.logDir none j (Action.deriv r (chainPlusMask k) (chainA c k M b Δ)
      (chainSplitIndices k M b Δ) j) x) = 0 := by
  rcases j with _ | ⟨i,t⟩
  · exact faceBoundary_zero h _ (logDir_slice_zero R)
  exact faceBoundary h _ _ i (hf t) (logDir_slice R B i t)


end
end FullMoment.Germ

namespace FullMoment.Germ
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action
open scoped Classical
noncomputable section

variable {I J A : Type} [Fintype I] [Fintype J] [Fintype A] {d : ℕ} {r : Radius}

def padA (A : Type) (a : J → FF 3 d 1) : J ⊕ A → FF 3 d 1 :=
  Sum.elim a (fun _ => 0)
def padW (W : J → Index I) (V : A → Index I) : J ⊕ A → Index I := Sum.elim W V

variable (a : J → FF 3 d 1) (W : J → Index I) (V : A → Index I)

theorem pad_split (x : I → K) :
    (∏ j, Expansion.split 3 d (lift 3 d 1 (padA A a j) * mon (padW W V j) x)) =
      ∏ j, Expansion.split 3 d (lift 3 d 1 (a j) * mon (W j) x) := by
  rw [Fintype.prod_sum_type]
  simp [padA, padW, split_zero_three]

lemma eta_zero (r : Radius) (m : Index I) : eta r (0 : K) m = 0 := by
  unfold eta
  refine Eq.trans (tsum_congr fun n => show _ = (0 : Op 3 I r) from ?_) tsum_zero
  rw [tailOp, zero_pow (by positivity : (3:ℕ)^n ≠ 0), mul_zero, zero_smul]

theorem pad_twistedE (r : Radius) (T : Finset I) (i : I) :
    twistedE r T (fun j => lift 3 d 1 (padA A a j)) (padW W V) i =
      twistedE r T (fun j => lift 3 d 1 (a j)) W i := by
  rw [twistedE, twistedE, connection, connection, Fintype.sum_sum_type]
  simp [padA, padW, eta_zero]

theorem pad_deriv (r : Radius) (T : Finset I) (i : I) :
    Action.deriv r T (fun j => lift 3 d 1 (padA A a j)) (padW W V) i =
      Action.deriv r T (fun j => lift 3 d 1 (a j)) W i := by
  rw [Action.deriv, Action.deriv, pad_twistedE]

theorem pad_arrow (r : Radius) (T : Finset I) (c : Finset I → I → K) (U S : Finset I) :
    arrow 3 (fun j => lift 3 d 1 (padA A a j)) (padW W V) r T c U S =
      arrow 3 (fun j => lift 3 d 1 (a j)) W r T c U S := by
  simp only [arrow, pad_deriv]

theorem pad_logArrow (r : Radius) (T : Finset I) (h : I) (e : Forms.Order I)
    (U S : Finset I) :
    Realization.logArrow r T h (fun j => lift 3 d 1 (padA A a j)) (padW W V) e U S =
      Realization.logArrow r T h (fun j => lift 3 d 1 (a j)) W e U S := by
  simp only [Realization.logArrow, pad_deriv]

namespace Realization

variable {a W V} {hd : 0 < d}
    (R : Realization hd (padA A a) (padW W V) r)

def trim : Realization hd a W r where
  e := R.e
  goodDeg j := R.goodDeg (.inl j)
  realizes := by
    refine ⟨R.realizes.1, fun x hx => ?_⟩
    rw [R.realizes.2 x hx, pad_split]
  comm := by
    intro T c U S
    simpa only [pad_arrow] using R.comm T c U S

theorem trim_op (T : Finset I) : R.trim.op T = R.op T := rfl
theorem trim_logOp (T : Finset I) (h : I) : R.trim.logOp T h = R.logOp T h := rfl

end Realization


end
end FullMoment.Germ

namespace FullMoment.Germ
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action
open scoped Classical
noncomputable section

variable {I J A : Type} {d : ℕ}

def teichCoeff (d : ℕ) (a : ZMod 3) : K :=
  lift 3 d 1 (algebraMap (ZMod 3) (FF 3 d 1) a)

lemma teichCoeff_zero (d : ℕ) : teichCoeff d 0 = 0 := by simp [teichCoeff]

lemma teichCoeff_one (d : ℕ) : teichCoeff d 1 = 1 := by simp [teichCoeff]

lemma teichCoeff_neg_one (d : ℕ) : teichCoeff d (-1) = -1 := by
  have hsq : teichCoeff d (-1) ^ 2 = 1 := by
    rw [teichCoeff, ← map_pow, ← map_pow, neg_one_sq, map_one, map_one]
  refine (sq_eq_one_iff.mp hsq).resolve_left ?_
  intro he
  have hn := lift_inj (p := 3) (d := d) (n := 1)
    (show lift 3 d 1 (algebraMap (ZMod 3) (FF 3 d 1) (-1)) =
      lift 3 d 1 (algebraMap (ZMod 3) (FF 3 d 1) 1) from he.trans (teichCoeff_one d).symm)
  exact (by decide : (-1 : ZMod 3) ≠ 1) ((algebraMap (ZMod 3) (FF 3 d 1)).injective hn)

lemma teichCoeff_repr (d : ℕ) (a : ZMod 3) :
    ∃ z : ℤ, (z : ZMod 3) = a ∧ (z : K) = teichCoeff d a := by
  rcases (show ∀ y : ZMod 3, y = 0 ∨ y = 1 ∨ y = -1 by decide) a with h | h | h
  · exact ⟨0, by simp [h], by simp [h,teichCoeff_zero]⟩
  · exact ⟨1, by simp [h], by simp [h,teichCoeff_one]⟩
  · exact ⟨-1, by simp [h], by simp [h,teichCoeff_neg_one]⟩

lemma teichCoeff_norm (d : ℕ) (z : ℤ) :
    ‖(z : K) - teichCoeff d z‖ ≤ (3:ℝ)⁻¹ := by
  obtain ⟨w, hw, h⟩ := teichCoeff_repr d z
  have hz : (3:ℤ) ∣ z - w := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
    rw [Int.cast_sub, hw, sub_self]
  obtain ⟨n,hn⟩ := hz
  rw [← h, ← Int.cast_sub, hn, Int.cast_mul, Int.cast_ofNat, norm_mul]
  have h3 : ‖(3:K)‖ = (3:ℝ)⁻¹ := by simpa using (norm_p_padicComplex (p := 3))
  rw [h3]
  exact mul_le_of_le_one_right (by positivity) (norm_intCast_padicComplex_le_one n)

def teichPoly (d : ℕ) (P : MvPolynomial I (ZMod 3)) : MvPolynomial I K :=
  ∑ m ∈ P.support, MvPolynomial.monomial m (teichCoeff d (P.coeff m))

lemma teichPoly_coeff (d : ℕ) (P : MvPolynomial I (ZMod 3)) (m : I →₀ ℕ) :
    (teichPoly d P).coeff m = teichCoeff d (P.coeff m) := by
  rw [teichPoly, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, sum_ite_eq', MvPolynomial.mem_support_iff]
  by_cases hm : P.coeff m = 0
  · simp [hm,teichCoeff_zero]
  simp [hm]

lemma teichPoly_eq (d : ℕ) (P : MvPolynomial I (ZMod 3)) :
    teichPoly d P = ∑ j : ↥P.support, MvPolynomial.monomial j.val (lift 3 d 1 (phaseCoeffs d P j)) := by
  rw [← Finset.attach_eq_univ]
  exact (sum_attach P.support (fun m => MvPolynomial.monomial m (teichCoeff d (P.coeff m)))).symm

def intPoly (P : MvPolynomial I ℤ) : MvPolynomial I K :=
  MvPolynomial.map (Int.castRingHom K) P

def modPoly (P : MvPolynomial I ℤ) : MvPolynomial I (ZMod 3) :=
  MvPolynomial.map (Int.castRingHom (ZMod 3)) P

def closePoly (P Q : MvPolynomial I K) : Prop := ∀ m, ‖(P - Q).coeff m‖ < 1

theorem int_teich_bound (d : ℕ) (P : MvPolynomial I ℤ) (m : I →₀ ℕ) :
    ‖(intPoly P - teichPoly d (modPoly P)).coeff m‖ ≤ (3:ℝ)⁻¹ := by
  rw [MvPolynomial.coeff_sub, intPoly, MvPolynomial.coeff_map, teichPoly_coeff, modPoly,
    MvPolynomial.coeff_map]
  exact teichCoeff_norm d (P.coeff m)

theorem int_teich_close (d : ℕ) (P : MvPolynomial I ℤ) : closePoly (intPoly P) (teichPoly d (modPoly P)) :=
  fun m => (int_teich_bound d P m).trans_lt (by norm_num)

theorem scaled_int_teich_close (d : ℕ) (P : MvPolynomial I ℤ) (a : K) (ha : ‖a - 1‖ < 1) :
    closePoly (a • intPoly P) (teichPoly d (modPoly P)) := by
  intro m
  rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_smul, smul_eq_mul]
  have h1 : ‖(a-1) * (intPoly P).coeff m‖ < 1 := by
    rw [norm_mul, intPoly, MvPolynomial.coeff_map]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_intCast_padicComplex_le_one _)).trans_lt ha
  have h2 := int_teich_close d P m
  rw [MvPolynomial.coeff_sub] at h2
  rw [show a * (intPoly P).coeff m - (teichPoly d (modPoly P)).coeff m =
      (a-1) * (intPoly P).coeff m + ((intPoly P).coeff m - (teichPoly d (modPoly P)).coeff m)
      by ring]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 h2)

variable [Fintype I] [Fintype J]

def phaseForm (a : J → K) (W : J → Index I) : MvPolynomial I K :=
  ∑ j, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (W j)) (a j)

lemma phaseForm_teich (d : ℕ) (P : MvPolynomial I (ZMod 3)) :
    phaseForm (fun j => lift 3 d 1 (phaseCoeffs d P j)) (phaseIndices P) = teichPoly d P := by
  rw [teichPoly_eq, phaseForm]
  exact sum_congr rfl fun j _ => by
    rw [show Finsupp.equivFunOnFinite.symm (phaseIndices P j) = j.val by ext; rfl]

def extraIndices (D : MvPolynomial I K) (j : ↥D.support) : Index I := j.val

def extraCoeffs (a : J → FF 3 d 1) (D : MvPolynomial I K) : J ⊕ ↥D.support → K :=
  Sum.elim (fun j => lift 3 d 1 (a j)) (fun j => D.coeff j.val)

lemma phaseForm_extra (a : J → FF 3 d 1) (W : J → Index I) (D : MvPolynomial I K) :
    phaseForm (extraCoeffs a D) (padW W (extraIndices D)) =
      phaseForm (fun j => lift 3 d 1 (a j)) W + D := by
  rw [phaseForm, Fintype.sum_sum_type]
  congr 1
  have hh : D = ∑ j : ↥D.support, MvPolynomial.monomial j.val (D.coeff j.val) := by
    rw [← Finset.attach_eq_univ, sum_attach (f := fun m => MvPolynomial.monomial m (D.coeff m))]
    exact D.as_sum
  refine Eq.trans ?_ hh.symm
  refine sum_congr rfl fun j _ => ?_
  change MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (extraIndices D j)) _ = _
  rw [show Finsupp.equivFunOnFinite.symm (extraIndices D j) = j.val by ext; rfl]
  rfl

omit [Fintype I] [Fintype J] in
theorem pad_near_coeffs (a : J → FF 3 d 1) (D : MvPolynomial I K) (h : ∀ m, ‖D.coeff m‖ < 1) :
    ∀ j, ‖lift 3 d 1 (padA (↥D.support) a j) - extraCoeffs a D j‖ < 1 := by
  rintro (j|j)
  · simp [padA, extraCoeffs]
  simpa [padA, extraCoeffs] using h j.val

theorem pad_realization (hd : 0 < d) (a : J → FF 3 d 1) (W : J → Index I)
    (D : MvPolynomial I K) (h : ∀ m, ‖D.coeff m‖ < 1) :
    ∃ r, Nonempty (Realization hd (padA (↥D.support) a) (padW W (extraIndices D)) r) ∧
      near r (fun j => lift 3 d 1 (padA (↥D.support) a j))
        (extraCoeffs a D) (padW W (extraIndices D)) :=
  realization_near hd _ _ _ (pad_near_coeffs a D h)

theorem phaseForm_test (a : J → K) (W : J → Index I) (F : Index I → K)
    (s : Finset (Index I)) (h : ∀ j, W j ∈ s) :
    (∑ m ∈ s, (phaseForm a W).coeff (Finsupp.equivFunOnFinite.symm m) * F m) =
      ∑ j, a j * F (W j) := by
  simp only [phaseForm, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    Equiv.apply_eq_iff_eq, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [ite_mul, zero_mul, sum_ite_eq, h, ite_true]

theorem phaseForm_congr [Fintype A] {a : J → K} {W : J → Index I}
    {b : A → K} {V : A → Index I} (he : phaseForm a W = phaseForm b V) (F : Index I → K) :
    (∑ j, a j * F (W j)) = ∑ j, b j * F (V j) := by
  let s := univ.image W ∪ univ.image V
  rw [← phaseForm_test a W F s (fun j => mem_union_left _ (mem_image_of_mem _ (mem_univ j))),
    ← phaseForm_test b V F s (fun j => mem_union_right _ (mem_image_of_mem _ (mem_univ j))), he]

theorem phaseForm_rawPlain [Fintype A] {a : J → K} {W : J → Index I}
    {b : A → K} {V : A → Index I} (he : phaseForm a W = phaseForm b V) (f : Index I → K)
    (i : I) (u : Index I) :
    (∑ j, (W j i : K) * (dworkGamma 3 * a j) * (if W j ≤ u then f (u-W j) else 0)) =
      ∑ j, (V j i : K) * (dworkGamma 3 * b j) * (if V j ≤ u then f (u-V j) else 0) := by
  refine Eq.trans ?_ ((phaseForm_congr he
    (fun m => (m i : K) * dworkGamma 3 * (if m ≤ u then f (u-m) else 0))).trans ?_)
  · exact sum_congr rfl fun _ _ => by ring
  exact sum_congr rfl fun _ _ => by ring


end
end FullMoment.Germ
