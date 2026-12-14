import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle006

section
open Finset Set
open scoped BigOperators Interval ENNReal

noncomputable section
namespace SmoothPred.V2.Intrinsic
open SmoothPred.D5 SmoothPred.D2 SmoothPred.D5.PhysicalWalk

variable {n R K J P : ℕ}

private theorem canonical_index_inj
    (x y : PhysicalPath.Index n R K (J+1) P)
    (hx : canonical (PhysicalPath.startOf x.2.1 x.2.2) (PhysicalPath.complementOf x.2.1 x.2.2))
    (hy : canonical (PhysicalPath.startOf y.2.1 y.2.2) (PhysicalPath.complementOf y.2.1 y.2.2))
    (h : PhysicalPath.fromIndex x = PhysicalPath.fromIndex y) :
    x = y := by
  have H (z : PhysicalPath.Index n R K (J+1) P)
      (hz : canonical (PhysicalPath.startOf z.2.1 z.2.2) (PhysicalPath.complementOf z.2.1 z.2.2)) :
      ∃ (hr : (PhysicalPath.fromIndex z).HasRoot)
        (hb : ((PhysicalPath.fromIndex z).rooted ((PhysicalPath.fromIndex z).complement hr)).Bounded R P),
        (PhysicalPath.fromIndex z).toIndex hr hb = z := by
    let hr := PhysicalPath.fromIndex_hasRoot z hz
    have hb : ((PhysicalPath.fromIndex z).rooted ((PhysicalPath.fromIndex z).complement hr)).Bounded R P := by
      rw [PhysicalPath.rooted_fromIndex z hz hr]
      exact decode_bounded z.1
    exact ⟨hr,hb,PhysicalPath.toIndex_fromIndex z hz hr hb⟩
  obtain ⟨hxR,hxB,heX⟩ := H x hx
  obtain ⟨hyR,hyB,heY⟩ := H y hy
  rw [← heX,← heY]
  have h_congr (u v : (D5.PhysicalPath n K (J+1))) (e : u=v)
      (hu : u.HasRoot) (hv : v.HasRoot)
      (bu : (u.rooted (u.complement hu)).Bounded R P)
      (bv : (v.rooted (v.complement hv)).Bounded R P) :
      u.toIndex hu bu = v.toIndex hv bv := by
    subst v
    rfl
  exact h_congr _ _ h hxR hyR hxB hyB

private theorem rootIndex_inj {c d : (D5.Code n R K (J+1) P)} {z w : RootRows}
    (he : rootIndex c z = rootIndex d w) :
    c = d ∧ z = w := by
  refine ⟨congrArg Prod.fst he,?_⟩
  obtain ⟨⟨m,k⟩,b⟩ := z
  obtain ⟨⟨m',k'⟩,b'⟩ := w
  have hm : (m:ℤ) = (m':ℤ) := congrArg (fun x => x.2.1.1) he
  have hk : (k:ℤ) = (k':ℤ) := congrArg (fun x => x.2.1.2) he
  have hb : b=b' := congrArg (fun x => x.2.2) he
  have hm0 : m=m' := by exact_mod_cast hm
  have hk0 : k=k' := by exact_mod_cast hk
  subst m'
  subst k'
  subst b'
  rfl

set_option maxHeartbeats 4000000 in
theorem sum_paths_eq_intrinsic_root_sum
    (states : Finset (D5.PhysicalState K J)) (Bands : Fin K → Set ℕ) (box shared : ℕ → Prop)
    {U V H : ℝ} (hU : 0 < U) (hV : 0 < V) (hH : 0 ≤ H)
    (hS : ∀ s ∈ states, StateBounds U P s)
    (hVert : ∀ s ∈ states, V ≤ (s.1.2:ℝ) ∧ (s.1.2:ℝ) ≤ 2*V)
    (hDiv : ∀ s ∈ states, ∀ i m, (s.2 i m:ℤ) ∣ s.1.1)
    (hC : ∀ (s t : (D5.PhysicalState K J)) k, k ∈ admissibleChoices P Bands box shared s t → StepBounds H P s t k)
    (ν : Fin K → ℝ) (d α : ℝ) (ξ : ℕ → ℂ) :
    (∑ w ∈ paths states (admissibleChoices P Bands box shared) n, w.weight ν d α ξ) =
      ∑ c ∈ compatibleCodes (n:=n) (R:=coordRadius n H) (J:=J) (P:=P) Bands (slotEdge box shared),
        ∑ z ∈ liveRoots states U V c, physicalWeight ν d α ξ c (start z) (complement z) := by
  classical
  let R := coordRadius n H
  let Q := paths states (admissibleChoices P Bands box shared) n
  let S := compatibleCodes (n:=n) (R:=R) (J:=J) (P:=P) Bands (slotEdge box shared)
  let Kz := S.sigma fun c => liveRoots states U V c
  have hmem {c : D5.Code n R K (J+1) P} {z : RootRows} :
      ⟨c,z⟩ ∈ Kz ↔ z ∈ plainRoots U V 1 16 1 2 ∧ rootPath c z ∈ Q := by
    rw [Finset.mem_sigma,mem_compatibleCodes,mem_liveRoots]
    constructor
    · rintro ⟨⟨hcode,_⟩,hz,hd,hp⟩
      exact ⟨hz,(rootPath_mem_iff states Bands box shared hV hS hDiv c z hz).mpr
        ⟨hcode,hd,hp⟩⟩
    · rintro ⟨hz,hq⟩
      obtain ⟨hcode,hd,hp⟩ := (rootPath_mem_iff states Bands box shared hV hS hDiv c z hz).mp hq
      exact ⟨⟨hcode,compatible_of_dividesActive (rootIndex_canonical hV hz).1 hd⟩,hz,hd,hp⟩
  have hsurj : ∀ w ∈ Q, ∃ (c : D5.Code n R K (J+1) P) (z : RootRows), z ∈ plainRoots U V 1 16 1 2 ∧ rootPath c z = w := by
    intro w hw
    have hR : w.HasRoot := hasRoot_path hU hS hw
    have hB : (w.rooted (w.complement hR)).Bounded R P := bounded_path hU hH hS hC hw hR
    let s := w.complement hR
    let c := encodeRecord (w.rooted s) hB
    let z : RootRows := ⟨(w.start.1.toNat,s.1.toNat),(w.start.2,s.2)⟩
    have hc : canonical w.start s := w.canonical_complement hR
    have hu : (z.1.1:ℤ)=w.start.1 := Int.toNat_of_nonneg hR.1.le
    have hco : (z.1.2:ℤ)=s.1 := Int.toNat_of_nonneg hc.2.1
    have hStart : start z = w.start := Prod.ext hu rfl
    have hComp : complement z = s := Prod.ext hco rfl
    have hIdx : rootIndex c z = w.toIndex hR hB :=
      Prod.ext rfl (Prod.ext (Prod.ext hu hco) rfl)
    have hx : rootPath c z = w := by rw [rootPath,hIdx,PhysicalPath.fromIndex_toIndex]
    refine ⟨c,z,?_,hx⟩
    have hs0 : stateAt w 0 ∈ states :=
      ((mem_paths_iff (admissibleChoices_respectsLists _ _ _ _) w).mp hw).2.1 0 (Nat.zero_le n)
    have hs := (hS _ hs0).horizontal
    have hv := hVert _ hs0
    change U ≤ (w.start.1:ℝ) ∧ (w.start.1:ℝ) ≤ 16*U at hs
    change V ≤ (w.start.2:ℝ) ∧ (w.start.2:ℝ) ≤ 2*V at hv
    have huR : (z.1.1:ℝ)=(w.start.1:ℝ) := by exact_mod_cast hu
    have hzd : unitRow (start z) (complement z) := by rw [hStart,hComp]; exact hc.1
    have hu₀ : 0 < z.1.1 := by exact_mod_cast (show (0:ℤ) < z.1.1 by rw [hu]; exact hR.1)
    have hu₁ : z.1.1 ≤ ⌊U*16⌋₊ := by
      apply Nat.le_floor
      rw [huR,mul_comm U]
      exact hs.2
    have hu₂ : U*1 ≤ (z.1.1:ℝ) := by rw [huR, mul_one]; exact hs.1
    have hu₃ : z.1.2 < z.1.1 := by exact_mod_cast (show (z.1.2:ℤ)<(z.1.1:ℤ) by rw [hu,hco]; exact hc.2.2)
    have hp : z.1.1.Coprime z.1.2 := by
      apply Nat.isCoprime_iff_coprime.mp
      refine ⟨z.2.2,-z.2.1,?_⟩
      linear_combination (unitRow_iff_arithmetic z).mp hzd
    have hbelow : 1 ≤ (z.2.1:ℝ)/V := (le_div_iff₀ hV).mpr (by simpa [z] using hv.1)
    have habove : (z.2.1:ℝ)/V ≤ 2 := (div_le_iff₀ hV).mpr (by simpa [z] using hv.2)
    exact (mem_plainRoots hV z).mpr ⟨⟨hu₀,hu₁,hu₂,hu₃,hp⟩,hbelow,habove,hzd⟩
  change (∑ w ∈ Q, w.weight ν d α ξ) =
      ∑ c ∈ S, ∑ z ∈ liveRoots states U V c, physicalWeight ν d α ξ c (start z) (complement z)
  rw [← Finset.sum_sigma S (fun c => liveRoots states U V c)
    (fun p => physicalWeight ν d α ξ p.1 (start p.2) (complement p.2))]
  symm
  refine Finset.sum_bij (fun p _ => rootPath p.1 p.2) ?_ ?_ ?_ ?_
  · intro p hp
    exact (hmem.mp hp).2
  · rintro ⟨c,z⟩ hz ⟨c',z'⟩ hz' he
    have hc := rootIndex_canonical hV (hmem.mp hz).1
    have hc' := rootIndex_canonical hV (hmem.mp hz').1
    obtain ⟨hC,hzz⟩ := rootIndex_inj (canonical_index_inj _ _ hc hc' he)
    change c = c' at hC
    subst c'
    subst z'
    rfl
  · intro w hw
    obtain ⟨c,z,hz,he⟩ := hsurj w hw
    exact ⟨⟨c,z⟩,hmem.mpr ⟨hz,he.symm ▸ hw⟩,he⟩
  · intro p hp
    exact (PhysicalPath.weight_fromIndex (rootIndex p.1 p.2) ν d α ξ).symm

end SmoothPred.V2.Intrinsic
end

end


section
open Finset Set
open scoped BigOperators
noncomputable section
namespace SmoothPred.V2.Intrinsic
open SmoothPred.D5 SmoothPred.V2.BV SmoothPred.V2.Count

variable {n R K J P q : ℕ} [NeZero q]

def posAt (c : (D5.Code n R K (J+1) P)) (z : RootRows) (j : ℕ) : Point :=
  place (start z) (complement z) (vertex c j)

def denom (c : (D5.Code n R K (J+1) P)) (j : ℕ) : ℕ := labelProd (active c j)

theorem denom_pos (c : (D5.Code n R K (J+1) P)) (j : ℕ) : 0 < denom c j :=
  Finset.prod_pos (fun p hp => (alphabet_range c (active_subset c j hp)).1)

theorem denom_dvd_pos {c : (D5.Code n R K (J+1) P)} {z : RootRows}
    (hprime : ∀ p ∈ alphabet c, p.Prime) (hdiv : DividesActive c (start z) (complement z))
    {j : ℕ} (hj : j ≤ n) : ((denom c j:ℕ):ℤ) ∣ (posAt c z j).1 := by
  have hp (p : ℕ) (hp : p ∈ active c j) := hprime p (active_subset c j hp)
  have hi : (active c j : Set ℕ).Pairwise fun a b => IsCoprime (a:ℤ) (b:ℤ) :=
    fun a ha b hb he => ((Nat.coprime_primes (hp a ha) (hp b hb)).mpr he).isCoprime
  unfold denom labelProd
  rw [Nat.cast_prod]
  exact Finset.prod_dvd_of_coprime hi (fun p hp => hdiv j hj p hp)

theorem denom_coprime {c : (D5.Code n R K (J+1) P)}
    (hcop : ∀ p ∈ alphabet c, p.Coprime q) (j : ℕ) : (denom c j).Coprime q :=
  Nat.Coprime.prod_left (fun p hp => hcop p (active_subset c j hp))

def integerAngle (c : (D5.Code n R K (J+1) P)) (z : RootRows) : ℤ :=
  ∑ j ∈ range n, (((posAt c z j).1/(denom c j:ℤ))*(posAt c z (j+1)).2 -
    ((posAt c z (j+1)).1/(denom c (j+1):ℤ))*(posAt c z j).2)

def realAngle (c : (D5.Code n R K (J+1) P)) (z : RootRows) : ℝ :=
  pathPhase (range n) (codedEdges c) (PhysicalPath.first (start z) (complement z))
    (PhysicalPath.second (start z) (complement z)) 0

private theorem ediv_cast_real {u : ℤ} {d : ℕ} (hd : 0 < d) (h : (d:ℤ) ∣ u) :
    ((u/(d:ℤ):ℤ):ℝ) = (u:ℝ)/(d:ℝ) := by
  rw [eq_div_iff (show (d:ℝ) ≠ 0 by positivity)]
  exact_mod_cast Int.ediv_mul_cancel h

theorem realAngle_eq_integerAngle {c : (D5.Code n R K (J+1) P)} {z : RootRows}
    (hprime : ∀ p ∈ alphabet c, p.Prime)
    (hdiv : DividesActive c (start z) (complement z)) :
    realAngle c z = (integerAngle c z:ℝ) := by
  unfold realAngle pathPhase integerAngle
  rw [Int.cast_sum]
  apply Finset.sum_congr rfl
  intro j hj0
  have hj := mem_range.mp hj0
  simp only [Int.cast_sub,Int.cast_mul]
  rw [ediv_cast_real (denom_pos c j) (denom_dvd_pos hprime hdiv hj.le),
      ediv_cast_real (denom_pos c (j+1)) (denom_dvd_pos hprime hdiv hj)]
  simp only [edgePhase,codedEdges,consecutive,zero_mul,add_zero,dotV,PhysicalPath.first,
    PhysicalPath.second,posAt,place,Int.cast_add,Int.cast_mul,denom]
  ring

def modX (γ : (DetOneRows (ZMod q))) (w : Point) : ZMod q :=
  γ.1.1.1*(w.1:ZMod q)+γ.1.1.2*(w.2:ZMod q)

def modY (γ : (DetOneRows (ZMod q))) (w : Point) : ZMod q :=
  γ.1.2.1*(w.1:ZMod q)+γ.1.2.2*(w.2:ZMod q)

def modularAngle (c : (D5.Code n R K (J+1) P)) (γ : (DetOneRows (ZMod q))) : ZMod q :=
  ∑ j ∈ range n,
    (modX γ (vertex c j) * ((denom c j:ℕ):ZMod q)⁻¹ * modY γ (vertex c (j+1)) -
    modX γ (vertex c (j+1)) * ((denom c (j+1):ℕ):ZMod q)⁻¹ * modY γ (vertex c j))

def modularPhase (c₀ : ℤ) (c : (D5.Code n R K (J+1) P)) (γ : (DetOneRows (ZMod q))) : ℂ :=
  e ((c₀:ℝ)/(q:ℝ)*((modularAngle c γ).val:ℝ))

theorem modularPhase_norm (c₀ : ℤ) (c : (D5.Code n R K (J+1) P)) (γ : (DetOneRows (ZMod q))) :
    ‖modularPhase c₀ c γ‖=1 := e_norm _

private theorem ediv_cast_mod {u : ℤ} {d q : ℕ} (hc : d.Coprime q) (h : (d:ℤ) ∣ u) :
    ((u/(d:ℤ):ℤ):ZMod q) = (u:ZMod q)*(d:ZMod q)⁻¹ := by
  have hD := ZMod.coe_mul_inv_eq_one d hc
  have hmul : ((u/(d:ℤ):ℤ):ZMod q)*(d:ZMod q) = (u:ZMod q) := by
    simpa only [Int.cast_mul,Int.cast_natCast] using congrArg (fun k : ℤ => (k:ZMod q)) (Int.ediv_mul_cancel h)
  calc
    _ = (((u/(d:ℤ):ℤ):ZMod q)*(d:ZMod q))*(d:ZMod q)⁻¹ := by rw [mul_assoc,hD,mul_one]
    _ = _ := by rw [hmul]

theorem modularAngle_eq_integerAngle {c : (D5.Code n R K (J+1) P)} {z : RootRows}
    (hprime : ∀ p ∈ alphabet c, p.Prime) (hcop : ∀ p ∈ alphabet c, p.Coprime q)
    (hd : unitRow (start z) (complement z)) (hdiv : DividesActive c (start z) (complement z)) :
    (integerAngle c z:ZMod q) = modularAngle c (rootMod q z) := by
  unfold integerAngle modularAngle
  rw [Int.cast_sum]
  apply Finset.sum_congr rfl
  intro j hj0
  have hj := mem_range.mp hj0
  simp only [Int.cast_sub, Int.cast_mul]
  rw [ediv_cast_mod (denom_coprime hcop j) (denom_dvd_pos hprime hdiv hj.le),
      ediv_cast_mod (denom_coprime hcop (j+1)) (denom_dvd_pos hprime hdiv hj)]
  simp only [modX,modY,rootMod_val hd,upperMod,lowerMod,posAt,place,start,complement,
    Int.cast_add,Int.cast_mul,Int.cast_natCast]



theorem e_rational_mod (q : ℕ) [NeZero q] (a x : ℤ) :
    e ((a:ℝ)/(q:ℝ)*(x:ℝ)) = e ((a:ℝ)/(q:ℝ)*((x:ZMod q).val:ℝ)) := by
  let r := (x:ZMod q).val
  have hdiv : (q:ℤ) ∣ x-(r:ℤ) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp
    simp only [Int.cast_sub,Int.cast_natCast,r,ZMod.natCast_zmod_val,sub_self]
  obtain ⟨k,hk⟩ := hdiv
  have hx : (x:ℝ)=(r:ℝ)+(q:ℝ)*(k:ℝ) := by
    exact_mod_cast (show x=(r:ℤ)+(q:ℤ)*k by linarith)
  have hq : (q:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  change _ = e ((a:ℝ)/(q:ℝ)*(r:ℝ))
  rw [hx, show (a:ℝ)/(q:ℝ)*((r:ℝ)+(q:ℝ)*k) =
      (a:ℝ)/(q:ℝ)*(r:ℝ)+(a*k:ℤ) by push_cast; field_simp [hq]]
  rw [e_add,e_int,mul_one]


theorem actual_phase_split {c : (D5.Code n R K (J+1) P)} {z : RootRows} (c₀ : ℤ) (β : ℝ)
    (hprime : ∀ p ∈ alphabet c, p.Prime) (hcop : ∀ p ∈ alphabet c, p.Coprime q)
    (hd : unitRow (start z) (complement z)) (hdiv : DividesActive c (start z) (complement z)) :
    e (((c₀:ℝ)/(q:ℝ)+β)*realAngle c z) =
      modularPhase c₀ c (rootMod q z) * e (β*realAngle c z) := by
  rw [add_mul,e_add]
  congr 1
  rw [realAngle_eq_integerAngle hprime hdiv,e_rational_mod]
  unfold modularPhase
  rw [modularAngle_eq_integerAngle hprime hcop hd hdiv]

end SmoothPred.V2.Intrinsic
end

end


section
open Finset Set
open scoped BigOperators Interval ENNReal

noncomputable section
namespace SmoothPred.V2.Intrinsic
open SmoothPred.D5 SmoothPred.D2 SmoothPred.D5.PhysicalWalk
open SmoothPred.V2.BV SmoothPred.V2.Count

variable {n R K J P q : ℕ} [NeZero q]

theorem alphabet_satisfies {c : (D5.Code n R K (J+1) P)} {Bands : Fin K → Set ℕ} {Z : ℕ → Prop}
    (hn : 0 < n) (hslot : ∀ j, (codeOp c j).Valid Bands)
    (hZ : ∀ i p, p ∈ Bands i → Z p) :
    ∀ p ∈ alphabet c, Z p := by
  intro p hp
  rcases Finset.mem_union.mp hp with h₀|h₁
  · obtain ⟨⟨i,m⟩,_,rfl⟩ := Finset.mem_image.mp h₀
    apply hZ i
    rw [← codeOp_src c ⟨0,hn⟩]
    exact (((codeOp c ⟨0,hn⟩).valid_iff_src Bands).mp (hslot ⟨0,hn⟩) i).2.1 m
  · obtain ⟨⟨j,i⟩,_,rfl⟩ := Finset.mem_image.mp h₁
    exact hZ i _ ((((codeOp c j).valid_iff_src Bands).mp (hslot j) i).2.2.1)

def trace (states : Finset (D5.PhysicalState K J)) (Bands : Fin K → Set ℕ)
    (box shared : ℕ → Prop) (P n : ℕ)
    (ν : Fin K → ℝ) (d α : ℝ) (ξ : ℕ → ℂ) : ℂ :=
  ∑ p ∈ states.image Prod.fst,
    D7.wpair states (fun _ => statePrefactor ν J) (D7.positionIndicator Prod.fst p)
      ((D7.applyKernel states (Slots.matrix (admissibleChoices P Bands box shared)
        (edgeValue ν d α ξ)))^[n] (D7.positionIndicator Prod.fst p))




def GridEvaluation (states : Finset (D5.PhysicalState K J)) (U V β : ℝ)
    (c : (D5.Code n R K (J+1) P)) (F : ℝ → ℝ → ℝ → ℂ) : Prop := by
  classical
  exact ∀ z ∈ physicalRoots U V 1 16 1 2 c,
    tSection U F z.1 ((z.2.1:ℝ)/V) =
      if present states c z then e (β*realAngle c z) else 0

set_option maxHeartbeats 4500000 in
theorem trace_eq_intrinsic_atoms
    (states : Finset (D5.PhysicalState K J)) (Bands : Fin K → Set ℕ) (box shared : ℕ → Prop)
    {U V H : ℝ} (hU : 0 < U) (hV : 0 < V) (hH : 0 ≤ H) (hn : 0 < n)
    (hS : ∀ s ∈ states, StateBounds U P s)
    (hVert : ∀ s ∈ states, V ≤ (s.1.2:ℝ) ∧ (s.1.2:ℝ) ≤ 2*V)
    (hDiv : ∀ s ∈ states, ∀ i m, (s.2 i m:ℤ) ∣ s.1.1)
    (hC : ∀ (s t : (D5.PhysicalState K J)) k, k ∈ admissibleChoices P Bands box shared s t → StepBounds H P s t k)
    (hBands : ∀ i p, p ∈ Bands i → p.Prime ∧ p.Coprime q)
    (hDisj : ∀ i k p, p ∈ Bands i → p ∈ Bands k → i=k)
    (ν : Fin K → ℝ) (d β : ℝ) (c₀ : ℤ) (ξ : ℕ → ℂ)
    (F : D5.Code n (coordRadius n H) K (J+1) P → ℝ → ℝ → ℝ → ℂ)
    (hF : ∀ c ∈ compatibleCodes Bands (slotEdge box shared), GridEvaluation states U V β c (F c)) :
    (U*V)⁻¹ • trace states Bands box shared P n ν d ((c₀:ℝ)/(q:ℝ)+β) ξ =
      ∑ c ∈ compatibleCodes Bands (slotEdge box shared), ∑ γ : (DetOneRows (ZMod q)),
        coefficient ν d ξ (modularPhase c₀) (fun _ _ => 1) c γ * arithmeticAtom U V 1 16 1 2 c γ (F c) := by
  classical
  let R := coordRadius n H
  let S := compatibleCodes (n:=n) (R:=R) (J:=J) (P:=P) Bands (slotEdge box shared)
  let α := (c₀:ℝ)/(q:ℝ)+β
  unfold trace
  rw [sum_matrix (admissibleChoices_respectsLists P Bands box shared),
    sum_paths_eq_intrinsic_root_sum states Bands box shared hU hV hH hS hVert hDiv hC]
  change (U*V)⁻¹ • (∑ c ∈ S, ∑ z ∈ liveRoots states U V c,
      physicalWeight ν d α ξ c (start z) (complement z)) =
    ∑ c ∈ S, ∑ γ : (DetOneRows (ZMod q)),
      coefficient ν d ξ (modularPhase c₀) (fun _ _ => 1) c γ * arithmeticAtom U V 1 16 1 2 c γ (F c)
  calc
    _ = ∑ c ∈ S, (U*V)⁻¹ • (∑ z ∈ liveRoots states U V c,
        physicalWeight ν d α ξ c (start z) (complement z)) := by
      simp only [Complex.real_smul]
      rw [Finset.mul_sum]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro c hc
      have hcode := (mem_compatibleCodes.mp hc).1
      have hcomp := (mem_compatibleCodes.mp hc).2
      have hp := (alphabet_satisfies hn hcode.slots hBands : ∀ p ∈ alphabet c, p.Prime ∧ p.Coprime q)
      have hprime := fun p hp' => (hp p hp').1
      have hcop := fun p hp' => (hp p hp').2
      rw [arithmeticAtom_sum_eq_physicalRoots hV hcode.primitive hcomp hprime]
      apply congrArg (fun z : ℂ => (U*V)⁻¹ • z)
      unfold liveRoots
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro z hz
      have hg := rootIndex_canonical hV (mem_physicalRoots.mp hz).1
      have hdv := (mem_physicalRoots.mp hz).2
      have hEval := hF c hc z hz
      rw [hEval]
      by_cases hPz : present states c z
      · rw [if_pos hPz,if_pos hPz,
          physical_weight_eq ν d α ξ c (start z) (complement z) hDisj hcode.slots]
        change pathWeight K (J+1) n ν d (sharedValues c) (labelPhase ξ c) * e (α*realAngle c z) = _
        rw [actual_phase_split c₀ β hprime hcop hg.1 hdv]
        simp only [coefficient,mul_one,mul_assoc]
      · rw [if_neg hPz,if_neg hPz,mul_zero]

end SmoothPred.V2.Intrinsic
end

end


section
open Finset Set
open scoped BigOperators
noncomputable section
namespace SmoothPred.V2.Walk

open SmoothPred.D5 SmoothPred.D5.PhysicalWalk

variable {K J n : ℕ}

private def entry (l : List (Entry K J)) (j : ℕ) : Entry K J :=
  l.getD j (((0, 0), fun _ _ => 0), fun _ => (0, 0))

private def state (s : PhysicalState K J) (l : List (Entry K J)) : ℕ → PhysicalState K J
  | 0 => s
  | j + 1 => (entry l j).1

private theorem state_cons (s : PhysicalState K J) (x : Entry K J)
    (l : List (Entry K J)) (j : ℕ) :
    state s (x :: l) (j + 1) = state x.1 l j := by
  cases j <;> simp only [state, entry, List.getD_cons_zero, List.getD_cons_succ]

variable {states : Finset (PhysicalState K J)}
variable {choices : PhysicalState K J → PhysicalState K J → Finset (PhysicalChoice K J)}

private theorem step {s t : PhysicalState K J} {l : List (Entry K J)}
    (hl : Slots.legal states choices s t l) {j : ℕ} (hj : j < l.length) :
    state s l (j + 1) ∈ states ∧ (entry l j).2 ∈ choices (state s l j) (state s l (j + 1)) := by
  induction l generalizing s j with
  | nil => simp at hj
  | cons x l ih =>
    obtain ⟨u, k⟩ := x
    obtain ⟨hu, hk, hl⟩ := hl
    cases j with
    | zero => simpa only [state, entry, List.getD_cons_zero] using And.intro hu hk
    | succ j =>
      have hj' : j < l.length := Nat.lt_of_succ_lt_succ hj
      simpa only [state_cons, entry, List.getD_cons_succ] using ih hl hj'

private theorem last {s t : PhysicalState K J} {l : List (Entry K J)}
    (hl : Slots.legal states choices s t l) : state s l l.length = t := by
  induction l generalizing s with
  | nil => exact hl
  | cons x l ih =>
    obtain ⟨u, k⟩ := x
    rw [List.length_cons, state_cons]
    exact ih hl.2.2

private theorem pos_path (s : PhysicalState K J) (l : List (Entry K J))
    {j : ℕ} (hj : j ≤ n) : (path n s l).pos j = (state s l j).1 := by
  cases j with
  | zero => rfl
  | succ j =>
    simp only [PhysicalPath.pos, dite_eq_left (show j < n by omega), path, state]
    rfl

private theorem labels_path (hupdate : RespectsLists choices)
    {s t : PhysicalState K J} {l : List (Entry K J)}
    (hl : Slots.legal states choices s t l) (hlen : l.length = n) :
    ∀ j ≤ n, (path n s l).labels j = (state s l j).2 := by
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    have hj' : j < n := hj
    have h := hupdate _ _ _ (step hl (show j < l.length by omega)).2
    funext i m
    have hchange :
        (path n s l).data.changes ⟨j, hj'⟩ = (entry l j).2 := rfl
    have hval := congrFun (h i) m
    rw [Function.update_apply] at hval
    simp only [PhysicalPath.labels, dite_eq_left hj', hchange, ih hj'.le]
    exact hval.symm

private theorem prod_walk (E : PhysicalState K J → PhysicalState K J → PhysicalChoice K J → ℂ)
    (s : PhysicalState K J) (l : List (Entry K J)) :
    Slots.pathProd E s l = ∏ j : Fin l.length,
      E (state s l j.val) (state s l (j.val + 1)) (entry l j.val).2 := by
  induction l generalizing s with
  | nil => simp [Slots.pathProd]
  | cons x l ih =>
    obtain ⟨t, k⟩ := x
    rw [Slots.pathProd, List.length_cons, Fin.prod_univ_succ, ih]
    change E s t k * (∏ j : Fin l.length, _) =
      E s t k * (∏ j : Fin l.length,
        E (state s ((t, k) :: l) (j.val + 1)) (state s ((t, k) :: l) (j.val + 1 + 1))
          (entry ((t, k) :: l) (j.val + 1)).2)
    congr 1
    apply prod_congr rfl
    intro j _
    simp only [state_cons, entry, List.getD_cons_succ]

private theorem mem_closedWalks {x : WalkIndex K J} (hx : x ∈ closedWalks states choices n) :
    x.1 ∈ states ∧ x.2.1 ∈ states ∧ x.2.1.1 = x.1.1 ∧
      x.2.2.length = n ∧ Slots.legal states choices x.1 x.2.1 x.2.2 := by
  classical
  obtain ⟨hs, ht, hl⟩ := (show x.1 ∈ states ∧
    x.2.1 ∈ (states.filter fun t : PhysicalState K J => t.1 = x.1.1) ∧
    x.2.2 ∈ Slots.walks states choices n x.1 x.2.1 by simpa only [closedWalks, mem_sigma] using hx)
  obtain ⟨ht, hp⟩ := mem_filter.mp ht
  exact ⟨hs, ht, hp, (Slots.mem_walks states choices n _ _ _).mp hl⟩

private theorem indexedPath_inj (hupdate : RespectsLists choices) :
    Set.InjOn (indexedPath (K := K) (J := J) n) (closedWalks states choices n) := by
  rintro ⟨s, t, l⟩ hx ⟨s', t', l'⟩ hy hq
  obtain ⟨_, _, _, hlen, hlegal⟩ := mem_closedWalks hx
  obtain ⟨_, _, _, hlen', hlegal'⟩ := mem_closedWalks hy
  change l.length = n at hlen
  change l'.length = n at hlen'
  have hs : s = s' := Prod.ext (congrArg PhysicalPath.start hq)
    (congrArg (fun q => q.data.initial) hq)
  subst s'
  have hl : l = l' := by
    refine List.ext_getElem (hlen.trans hlen'.symm) (fun j hj hj' => ?_)
    have hjn : j < n := by omega
    have he : entry l j = entry l' j := by
      apply Prod.ext
      · apply Prod.ext
        · exact congrArg (fun q => q.data.cols ⟨j, hjn⟩) hq
        · have he := congrArg (fun q => q.labels (j + 1)) hq
          change (path n s l).labels (j + 1) = (path n s l').labels (j + 1) at he
          rw [labels_path hupdate hlegal hlen _ hjn, labels_path hupdate hlegal' hlen' _ hjn] at he
          exact he
      · exact congrArg (fun q => q.data.changes ⟨j, hjn⟩) hq
    simpa only [entry, List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hj'] using he
  subst l'
  have ht : t = t' := (last hlegal).symm.trans (last hlegal')
  subst t'
  rfl


def weightedProduct (E : PhysicalState K J → PhysicalState K J → PhysicalChoice K J → ℂ)
    (w : PhysicalState K J → ℝ) (a : PhysicalPath n K (J+1)) : ℂ :=
  (w (stateAt a 0):ℂ) * ∏ j : Fin n,
    E (stateAt a j.val) (stateAt a (j.val+1)) (a.data.changes j)

private theorem weightedProduct_path (hupdate : RespectsLists choices)
    {s t : PhysicalState K J} {l : List (Entry K J)}
    (hlegal : Slots.legal states choices s t l) (hlen : l.length = n)
    (E : PhysicalState K J → PhysicalState K J → PhysicalChoice K J → ℂ)
    (w : PhysicalState K J → ℝ) :
    weightedProduct E w (path n s l) = (w s:ℂ)*Slots.pathProd E s l := by
  subst n
  rw [weightedProduct, prod_walk]
  have h0 : stateAt (path l.length s l) 0 = s := rfl
  rw [h0]
  apply congrArg (fun z : ℂ => (w s:ℂ)*z)
  apply Finset.prod_congr rfl
  intro j _
  have H {i : ℕ} (hi : i ≤ l.length) : stateAt (path l.length s l) i = state s l i :=
    Prod.ext (pos_path s l hi) (labels_path hupdate hlegal rfl i hi)
  rw [H j.isLt.le,H j.isLt]
  rfl

open scoped Classical in
def fixedWalks (states : Finset (PhysicalState K J))
    (choices : PhysicalState K J → PhysicalState K J → Finset (PhysicalChoice K J))
    (n : ℕ) (p : Point) : Finset (WalkIndex K J) :=
  (states.filter fun s => s.1=p).sigma fun s =>
    (states.filter fun t => t.1=p).sigma fun t => Slots.walks states choices n s t

private theorem mem_fixedWalks {p : Point} {x : WalkIndex K J} :
    x ∈ fixedWalks states choices n p ↔ x ∈ closedWalks states choices n ∧ x.1.1=p := by
  classical
  simp only [fixedWalks,closedWalks,Finset.mem_sigma,Finset.mem_filter]
  constructor
  · rintro ⟨⟨hs,he⟩,⟨ht,he'⟩,hl⟩
    exact ⟨⟨hs,⟨ht,he'.trans he.symm⟩,hl⟩,he⟩
  · rintro ⟨⟨hs,⟨ht,he'⟩,hl⟩,he⟩
    exact ⟨⟨hs,he⟩,⟨ht,he'.trans he⟩,hl⟩

set_option maxHeartbeats 2500000 in

theorem matrix_at_eq_paths (hupdate : RespectsLists choices)
    (E : PhysicalState K J → PhysicalState K J → PhysicalChoice K J → ℂ)
    (w : PhysicalState K J → ℝ) (p : Point) :
    D7.wpair states w (D7.positionIndicator Prod.fst p)
      ((D7.applyKernel states (Slots.matrix choices E))^[n] (D7.positionIndicator Prod.fst p)) =
      ∑ a ∈ (paths states choices n).filter (fun a => a.start=p), weightedProduct E w a := by
  classical
  have hReindex : (paths states choices n).filter (fun a => a.start=p) =
      (fixedWalks states choices n p).image (indexedPath n) := by
    ext a
    rw [paths,Finset.mem_filter,Finset.mem_image,Finset.mem_image]
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,hp⟩
      exact ⟨x,mem_fixedWalks.mpr ⟨hx,hp⟩,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨hm,hp⟩ := mem_fixedWalks.mp hx
      exact ⟨⟨x,hm,rfl⟩,hp⟩
  rw [Slots.position_paths,hReindex,Finset.sum_image]
  · simp only [fixedWalks,Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro s hs
    apply Finset.sum_congr rfl
    intro t ht
    apply Finset.sum_congr rfl
    intro l hl
    have H := (Slots.mem_walks states choices n s t l).mp hl
    exact (weightedProduct_path hupdate H.2 H.1 E w).symm
  · exact (indexedPath_inj hupdate).mono (fun x hx => (mem_fixedWalks.mp hx).1)

end SmoothPred.V2.Walk
end

end


section
namespace SmoothPred.L5Transition.ProjectiveLine

variable {F : Type*} [Field F] [DecidableEq F]


def line (x : F × F) : Option F :=
  if x.1 = 0 then none else some (x.2/x.1)

def generator : Option F → F × F
  | none => (0,1)
  | some s => (1,s)

omit [DecidableEq F] in
theorem generator_ne_zero (l : Option F) : generator l ≠ ((0,0) : F × F) := by
  cases l <;> simp [generator]

theorem line_generator (l : Option F) : line (generator l) = l := by
  cases l <;> simp [line, generator]



theorem line_eq_iff {x y : F × F} (hx : x ≠ (0,0)) (hy : y ≠ (0,0)) :
    line x = line y ↔ x.1 * y.2 - x.2 * y.1 = 0 := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  change (if a = 0 then (none : Option F) else some (b/a)) =
    (if c = 0 then none else some (d/c)) ↔ a*d-b*c = 0
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by simpa [ha] using hx
    by_cases hc : c = 0
    · simp [ha,hc]
    · simp [ha,hc,mul_ne_zero hb hc]
  · by_cases hc : c = 0
    · have hd : d ≠ 0 := by simpa [hc] using hy
      simp [ha,hc,mul_ne_zero ha hd]
    · simp only [ite_eq_right ha, ite_eq_right hc, Option.some.injEq, sub_eq_zero]
      rw [div_eq_div_iff ha hc]
      rw [mul_comm d a, eq_comm]



theorem line_first_row_iff {u c : F} {z : F × F} (hrow : (u,c) ≠ (0,0))
    (hz : z ≠ (0,0)) : line (-c,u) = line z ↔ u*z.1 + c*z.2 = 0 := by
  have h : (-c,u) ≠ (0,0) := by
    intro he
    apply hrow
    have hu : u = 0 := congrArg Prod.snd he
    have hc : -c = 0 := congrArg Prod.fst he
    exact Prod.ext hu (neg_eq_zero.mp hc)
  rw [line_eq_iff h hz]
  change (-c)*z.2 - u*z.1 = 0 ↔ u*z.1 + c*z.2 = 0
  have heq : (-c)*z.2 - u*z.1 = -(u*z.1 + c*z.2) := by ring
  rw [heq, neg_eq_zero]


theorem registered_line_card (p : ℕ) [NeZero p] :
    Fintype.card (Option (ZMod p)) = p+1 := by
  rw [Fintype.card_option, ZMod.card]

theorem single_line_mass (p : ℕ) [NeZero p] (l : Option (ZMod p)) :
    ((Finset.univ.filter (fun x : Option (ZMod p) => x = l)).card : ℝ) /
      (Fintype.card (Option (ZMod p)) : ℝ) = ((p : ℝ)+1)⁻¹ := by
  classical
  have h : Finset.univ.filter (fun x : Option (ZMod p) => x = l) = {l} := by
    ext x
    simp
  simp [h, one_div]

end SmoothPred.L5Transition.ProjectiveLine

end


section
section
open scoped BigOperators Matrix
open Finset

namespace SmoothPred.V3

section RegisterProjection



noncomputable def meanProjector (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  fun _ _ => (n : ℂ)⁻¹


noncomputable def centeredProjector (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  1 - meanProjector n

theorem meanProjector_mul_mean (n : ℕ) (hn : 0 < n) :
    meanProjector n * meanProjector n = meanProjector n := by
  ext i j
  simp only [Matrix.mul_apply, meanProjector, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
  have h : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [← mul_assoc, mul_inv_cancel₀ h, one_mul]

theorem meanProjector_conjTranspose (n : ℕ) :
    (meanProjector n)ᴴ = meanProjector n := by
  ext i j
  simp only [Matrix.conjTranspose_apply, meanProjector, Complex.star_def, map_inv₀,
    Complex.conj_natCast]

theorem centeredProjector_mul_centered (n : ℕ) (hn : 0 < n) :
    centeredProjector n * centeredProjector n = centeredProjector n := by
  simp only [centeredProjector, sub_mul, mul_sub, mul_sub, one_mul, mul_one, meanProjector_mul_mean n hn]
  abel

theorem centeredProjector_conjTranspose (n : ℕ) :
    (centeredProjector n)ᴴ = centeredProjector n := by
  simp only [centeredProjector, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    meanProjector_conjTranspose]




theorem synthesis_centered_sum (n : ℕ) (hn : 0 < n) (i j : Fin n) :
    (∑ ell, centeredProjector n i ell * star (centeredProjector n j ell)) =
      centeredProjector n i j := by
  change ((centeredProjector n) * (centeredProjector n)ᴴ) i j = _
  rw [centeredProjector_conjTranspose, centeredProjector_mul_centered n hn]




noncomputable def constantCoordinate (n : ℕ) (_i : Fin n) : ℂ :=
  (((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ)

theorem meanProjector_eq_outer (n : ℕ) (i j : Fin n) :
    meanProjector n i j = constantCoordinate n i * star (constantCoordinate n j) := by
  simp only [constantCoordinate, meanProjector, Complex.star_def]
  rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_inv, Complex.ofReal_natCast]

end RegisterProjection

section Reachability
variable {S : Type*}



def act (states : Finset S) (T : S → S → ℂ) (x : S → ℂ) (i : S) : ℂ :=
  ∑ j ∈ states, T i j * x j

def iter (states : Finset S) (T : S → S → ℂ) (x : S → ℂ) : ℕ → S → ℂ
  | 0 => x
  | n+1 => act states T (iter states T x n)

def below (states : Finset S) (rank : S → ℕ) (x : S → ℂ) (H : ℕ) : Prop :=
  ∀ i ∈ states, H < rank i → x i = 0



def boundedRise (states : Finset S) (rank : S → ℕ) (T : S → S → ℂ) (K : ℕ) : Prop :=
  ∀ i ∈ states, ∀ j ∈ states, T i j ≠ 0 → rank i ≤ rank j + K





theorem boundedRise_of_released {P : Type*} [DecidableEq P]
    (states : Finset S) (E : S → Finset P) (release : S → S → Finset P)
    (T : S → S → ℂ) (K : ℕ)
    (hsubset : ∀ i ∈ states, ∀ j ∈ states, T i j ≠ 0 → E i ⊆ E j ∪ release i j)
    (hsize : ∀ i ∈ states, ∀ j ∈ states, T i j ≠ 0 → (release i j).card ≤ K) :
    boundedRise states (fun i => (E i).card) T K := by
  intro i hi j hj hij
  calc
    _ ≤ (E j ∪ release i j).card := card_le_card (hsubset i hi j hj hij)
    _ ≤ (E j).card + (release i j).card := card_union_le _ _
    _ ≤ _ := Nat.add_le_add_left (hsize i hi j hj hij) _




theorem card_released_per_band {P I : Type*} [DecidableEq P] [Fintype I]
    (f : I → P) : (Finset.univ.image f).card ≤ Fintype.card I := by
  simpa only [card_univ] using (card_image_le (s := (univ : Finset I)) (f := f))

def cutKernel (rank : S → ℕ) (H : ℕ) (T : S → S → ℂ) (i j : S) : ℂ :=
  if rank i ≤ H ∧ rank j ≤ H then T i j else 0

theorem act_below (states : Finset S) (rank : S → ℕ) (T : S → S → ℂ) (K B : ℕ)
    (hT : boundedRise states rank T K) (x : S → ℂ) (hx : below states rank x B) :
    below states rank (act states T x) (B+K) := by
  intro i hi hb
  unfold act
  apply sum_eq_zero
  intro j hj
  by_cases h : rank j ≤ B
  · have hz : T i j = 0 := by
      by_contra hn
      have hstep := hT i hi j hj hn
      omega
    rw [hz, zero_mul]
  · rw [hx j hj (by omega), mul_zero]

theorem iter_below (states : Finset S) (rank : S → ℕ) (T : S → S → ℂ) (K : ℕ)
    (hT : boundedRise states rank T K) (x : S → ℂ) (hx : below states rank x 0)
    (r : ℕ) :
    below states rank (iter states T x r) (r*K) := by
  induction r with
  | zero => simpa only [iter, zero_mul] using hx
  | succ r ih =>
    simpa only [iter, Nat.succ_mul] using
      act_below states rank T K (r*K) hT (iter states T x r) ih



theorem act_cut_eq (states : Finset S) (rank : S → ℕ) (T : S → S → ℂ)
    (x : S → ℂ) (H : ℕ)
    (hin : below states rank x H) (hout : below states rank (act states T x) H) :
    Set.EqOn (act states (cutKernel rank H T) x) (act states T x) states := by
  intro i hi
  change i ∈ states at hi
  by_cases h : rank i ≤ H
  · unfold act
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hj' : rank j ≤ H
    · simp only [cutKernel, h, hj', true_and, ite_true]
    · rw [hin j hj (by omega)]
      simp only [mul_zero]
  · rw [hout i hi (by omega)]
    simp only [act, cutKernel, h, false_and, ite_false, zero_mul, sum_const_zero]






theorem iter_cut_eq (states : Finset S) (rank : S → ℕ) (T : S → S → ℂ)
    (K : ℕ) (hT : boundedRise states rank T K) (x : S → ℂ) (hx : below states rank x 0)
    {r R : ℕ} (hr : r ≤ R) :
    Set.EqOn (iter states (cutKernel rank (R*K) T) x r) (iter states T x r) states := by
  induction r with
  | zero => exact fun _ _ => rfl
  | succ r ih =>
    have hle : r*K ≤ R*K := Nat.mul_le_mul_right _ (Nat.le_of_succ_le hr)
    have hle' : (r+1)*K ≤ R*K := Nat.mul_le_mul_right _ hr
    have h₁ := iter_below states rank T K hT x hx r
    have h₂ := iter_below states rank T K hT x hx (r+1)
    have h₃ := ih (Nat.le_of_succ_le hr)
    intro i hi
    change i ∈ states at hi
    have hin : below states rank (iter states T x r) (R*K) :=
      fun j hj h => h₁ j hj (lt_of_le_of_lt hle h)
    have hout : below states rank (act states T (iter states T x r)) (R*K) :=
      fun j hj h => h₂ j hj (lt_of_le_of_lt hle' h)
    calc
      _ = act states (cutKernel rank (R*K) T) (iter states T x r) i := by
        simp only [iter, act]
        exact sum_congr rfl (fun j hj => by rw [h₃ hj])
      _ = _ := act_cut_eq states rank T (iter states T x r) (R*K) hin hout hi

end Reachability


end SmoothPred.V3
end


section
namespace SmoothPred.V4






theorem recorded_line_forces_residue {p : ℕ} [Fact p.Prime]
    (G code h J : ℤ) (x y : ZMod p)
    (hJ : J = G - (p : ℤ)*code) (hG : (G : ZMod p) ≠ 0)
    (hline : ∃ c : ZMod p, (h : ZMod p) = c*x ∧ (J : ZMod p) = c*y) :
    (p : ℤ) ∣ h - (((G : ZMod p)*x/y).val : ℤ) := by
  have he : (J : ZMod p) = (G : ZMod p) := by
    rw [hJ, Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, sub_zero]
  obtain ⟨c, hc₁, hc₂⟩ := hline
  have hy : y ≠ 0 := by
    intro H
    apply hG
    rw [← he, hc₂, H, mul_zero]
  have hh : (h : ZMod p) = (G : ZMod p)*x/y := by
    apply (eq_div_iff hy).mpr
    rw [hc₁, ← he, hc₂]
    ring
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp
  rw [Int.cast_natCast, ZMod.natCast_zmod_val, hh]

private theorem int_zero_on_circle (k : ℤ) : ((k : ℝ) : UnitAddCircle) = 0 := by
  simpa only [zsmul_eq_mul, mul_one, AddCircle.coe_period, zsmul_zero] using
    (AddCircle.coe_zsmul (p := (1:ℝ)) (n := k) (x := (1:ℝ)))

private theorem circle_norm_le_abs (x : ℝ) : ‖(x : UnitAddCircle)‖ ≤ |x| := by
  rw [UnitAddCircle.norm_eq]
  simpa only [Int.cast_zero, sub_zero] using round_le x 0





theorem circle_near_of_height
    (p : ℕ) (hp : 0 < p) (G code h h₀ J : ℤ) (ρ R : ℝ)
    (hJ : J = G - (p : ℤ)*code)
    (hcong : (p : ℤ) ∣ h-h₀)
    (hheight : |(h : ℝ) + (J : ℝ)*ρ| ≤ R) :
    dist (((code : ℝ)*ρ : ℝ) : UnitAddCircle)
         ((((G : ℝ)*ρ+(h₀ : ℝ))/(p : ℝ) : ℝ) : UnitAddCircle) ≤ R/p := by
  let x : ℝ := (code : ℝ)*ρ
  let a : ℝ := ((G : ℝ)*ρ+(h₀ : ℝ))/(p : ℝ)
  obtain ⟨k,hk⟩ := hcong
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have hhr : (h : ℝ) = (h₀ : ℝ) + (p : ℝ)*(k : ℝ) := by
    exact_mod_cast (show h = h₀ + (p : ℤ)*k by omega)
  have hJr : (J : ℝ) = (G : ℝ) - (p : ℝ)*(code : ℝ) := by exact_mod_cast hJ
  have he : x-a-(k : ℝ) = -((h : ℝ)+(J : ℝ)*ρ)/(p : ℝ) := by
    unfold x a
    rw [hhr,hJr]
    field_simp [hpR.ne']
    ring
  have hreduce : ((x-a-(k : ℝ) : ℝ) : UnitAddCircle) = ((x-a : ℝ) : UnitAddCircle) := by
    rw [AddCircle.coe_sub, int_zero_on_circle, sub_zero]
  change dist (x : UnitAddCircle) (a : UnitAddCircle) ≤ _
  rw [dist_eq_norm, ← AddCircle.coe_sub, ← hreduce]
  refine (circle_norm_le_abs _).trans ?_
  rw [he, abs_div, abs_neg, abs_of_pos hpR]
  exact div_le_div_of_nonneg_right hheight hpR.le




theorem good_row_anchor {p : ℕ} [Fact p.Prime]
    (G code h J : ℤ) (x y : ZMod p) (ρ R : ℝ)
    (hJ : J = G - (p : ℤ)*code) (hG : (G : ZMod p) ≠ 0)
    (hline : ∃ c : ZMod p, (h : ZMod p) = c*x ∧ (J : ZMod p) = c*y)
    (hheight : |(h : ℝ) + (J : ℝ)*ρ| ≤ R) :
    dist (((code : ℝ)*ρ : ℝ) : UnitAddCircle)
         ((((G : ℝ)*ρ+(((G : ZMod p)*x/y).val : ℝ))/(p : ℝ) : ℝ) : UnitAddCircle) ≤ R/p := by
  exact circle_near_of_height p (Fact.out : p.Prime).pos G code h
    (((G : ZMod p)*x/y).val : ℤ) J ρ R hJ
    (recorded_line_forces_residue G code h J x y hJ hG hline) hheight



theorem height_from_normalized_strip (h J : ℤ) (tz tw tq : ℝ)
    (hz : (1:ℝ)/16 ≤ tz) (hq₀ : 0 ≤ tq) (hq : tq ≤ 16)
    (hlin : tq = (h : ℝ)*tz + (J : ℝ)*tw) :
    |(h : ℝ)+(J : ℝ)*(tw/tz)| ≤ 256 := by
  have htz : 0 < tz := by linarith
  have he : (h : ℝ)+(J : ℝ)*(tw/tz) = tq/tz := by
    rw [hlin]
    field_simp [htz.ne']
  rw [he, abs_of_nonneg (div_nonneg hq₀ htz.le), div_le_iff₀ htz]
  linarith



theorem anchor_radius_lt_separation (p : ℕ) (w : ℝ) (hp : Real.exp w ≤ (p:ℝ)) :
    2 * ((256:ℝ)/(p:ℝ)) < 1000 * Real.exp (-w) := by
  have hm : (p:ℝ)⁻¹ ≤ (Real.exp w)⁻¹ := inv_anti₀ (Real.exp_pos _) hp
  rw [Real.exp_neg]
  calc
    _ = 512 * (p:ℝ)⁻¹ := by rw [div_eq_mul_inv]; ring
    _ ≤ 512 * (Real.exp w)⁻¹ := mul_le_mul_of_nonneg_left hm (by norm_num)
    _ < _ := mul_lt_mul_of_pos_right (by norm_num) (inv_pos.mpr (Real.exp_pos _))




theorem good_row_anchor_of_nondvd {p : ℕ} [Fact p.Prime]
    (G code h J : ℤ) (x y : ZMod p) (tz tw tq : ℝ)
    (hJ : J = G - (p : ℤ)*code) (hG : ¬ (p : ℤ) ∣ G)
    (hline : ∃ c : ZMod p, (h : ZMod p) = c*x ∧ (J : ZMod p) = c*y)
    (hz : (1:ℝ)/16 ≤ tz) (hq₀ : 0 ≤ tq) (hq : tq ≤ 16)
    (hlin : tq = (h : ℝ)*tz + (J : ℝ)*tw) :
    dist (((code : ℝ)*(tw/tz) : ℝ) : UnitAddCircle)
         ((((G : ℝ)*(tw/tz)+(((G : ZMod p)*x/y).val : ℝ))/(p : ℝ) : ℝ) : UnitAddCircle)
         ≤ (256:ℝ)/p := by
  exact good_row_anchor G code h J x y (tw/tz) 256 hJ
    (fun H => hG ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp H)) hline
    (height_from_normalized_strip h J tz tw tq hz hq₀ hq hlin)


end SmoothPred.V4
end


section









open scoped BigOperators
open Finset Fintype

namespace SmoothPred.V4

section Registers
variable {P L : Type*} [DecidableEq P]


def activeAt (r : P → Option L) (p : P) : Prop := (r p).isSome




def restore (row : P → Option L) (rowLine : P → L)
    (released acquired : Finset P) (p : P) : Option L :=
  if p ∈ acquired then some (rowLine p)
  else if p ∈ released then none else row p




def Matched (row col : P → Option L) (rowLine colLine : P → L)
    (released acquired : Finset P) : Prop :=
  (∀ p ∈ released, row p = some (colLine p) ∧ col p = none) ∧
  (∀ p ∈ acquired, row p = none ∧ col p = some (rowLine p)) ∧
  ∀ p, p ∉ released → p ∉ acquired → col p = row p

theorem matched_column_unique (row col : P → Option L) (rowLine colLine : P → L)
    (released acquired : Finset P)
    (h : Matched row col rowLine colLine released acquired) :
    col = restore row rowLine released acquired := by
  funext p
  by_cases hI : p ∈ acquired
  · simpa only [restore, hI, ite_true] using (h.2.1 p hI).2
  · by_cases hS : p ∈ released
    · simpa only [restore, hI, ite_false, hS, ite_true] using (h.1 p hS).2
    · simpa only [restore, hI, hS, ite_false] using h.2.2 p hS hI

theorem activeAt_restore_iff (row : P → Option L) (rowLine : P → L)
    (released acquired : Finset P) (p : P) :
    activeAt (restore row rowLine released acquired) p ↔
      p ∈ acquired ∨ (activeAt row p ∧ p ∉ released) := by
  by_cases hI : p ∈ acquired <;> by_cases hS : p ∈ released <;>
    simp [activeAt, restore, hI, hS]


theorem active_sets_match (row col : P → Option L) (rowLine colLine : P → L)
    (Erow Ecol released acquired : Finset P)
    (hr : ∀ p, p ∈ Erow ↔ activeAt row p) (hc : ∀ p, p ∈ Ecol ↔ activeAt col p)
    (h : Matched row col rowLine colLine released acquired) :
    Ecol = (Erow \ released) ∪ acquired := by
  ext p
  rw [hc, matched_column_unique _ _ _ _ _ _ h, activeAt_restore_iff, mem_union,
    mem_sdiff, hr, or_comm]

omit [DecidableEq P] in
theorem released_subset_row_active (row col : P → Option L) (rowLine colLine : P → L)
    (Erow released acquired : Finset P) (hr : ∀ p, p ∈ Erow ↔ activeAt row p)
    (h : Matched row col rowLine colLine released acquired) :
    released ⊆ Erow := by
  intro p hp
  rw [hr, activeAt, (h.1 p hp).1]
  rfl

end Registers

section RowEnumeration
variable {ι P L Z : Type*} [DecidableEq P] {M : ℕ}

structure Frame where
  pos : Z
  fixed : ι → Fin M → P
  activeLine : P → Option L

def selected (t : Frame (ι := ι) (P := P) (L := L) (Z := Z) (M := M))
    (pick : ι → Fin M) (i : ι) : P :=
  t.fixed i (pick i)

def choices (S : Finset ι) (a : ι → P) : Finset P := S.image a




def Legal (row col : Frame (ι := ι) (P := P) (L := L) (Z := Z) (M := M))
    (pick : ι → Fin M) (S I : Finset ι) (prescribed : Z → P → L) : Prop :=
  (∀ i j, selected col pick i ≠ row.fixed i j) ∧
  (∀ i, col.fixed i = Function.update (row.fixed i) (pick i) (selected col pick i)) ∧
  Matched row.activeLine col.activeLine (prescribed row.pos) (prescribed col.pos)
    (choices S (selected col pick)) (choices I (selected row pick))




theorem row_key_injective
    (row : Frame (ι := ι) (P := P) (L := L) (Z := Z) (M := M))
    (pick : ι → Fin M) (S I : Finset ι) (prescribed : Z → P → L) :
    Set.InjOn (fun col : Frame (ι := ι) (P := P) (L := L) (Z := Z) (M := M) =>
      (selected col pick, col.pos))
      {col | Legal row col pick S I prescribed} := by
  intro a ha b hb hab
  have hs : selected a pick = selected b pick := congrArg Prod.fst hab
  have hp : a.pos = b.pos := congrArg Prod.snd hab
  have hf : a.fixed = b.fixed := by
    funext i
    rw [ha.2.1 i, hb.2.1 i, hs]
  have hline : a.activeLine = b.activeLine := by
    rw [matched_column_unique _ _ _ _ _ _ ha.2.2,
      matched_column_unique _ _ _ _ _ _ hb.2.2, hs]
  cases a
  cases b
  simp_all

open scoped Classical in



theorem row_fiber_card_le [DecidableEq Z]
    (T : Finset (Frame (ι := ι) (P := P) (L := L) (Z := Z) (M := M)))
    (U : Finset Z)
    (row : Frame (ι := ι) (P := P) (L := L) (Z := Z) (M := M))
    (pick : ι → Fin M) (S I : Finset ι) (prescribed : Z → P → L)
    (a : ι → P) (hT : ∀ t ∈ T, Legal row t pick S I prescribed)
    (hpos : ∀ t ∈ T, t.pos ∈ U) :
    (T.filter fun t => selected t pick = a).card ≤ U.card := by
  classical
  apply card_le_card_of_injOn (fun t => t.pos)
  · intro t ht
    exact hpos t (mem_filter.mp ht).1
  · intro t ht u hu h
    obtain ⟨ht,h1⟩ := mem_filter.mp ht
    obtain ⟨hu,h2⟩ := mem_filter.mp hu
    exact row_key_injective row pick S I prescribed (hT t ht) (hT u hu)
      (Prod.ext (h1.trans h2.symm) h)



theorem reuse_candidate_mem
    (row col : Frame (ι := ι) (P := P) (L := L) (Z := Z) (M := M))
    (pick : ι → Fin M) (S I : Finset ι) (prescribed : Z → P → L)
    (E : Finset P) (hr : ∀ p, p ∈ E ↔ activeAt row.activeLine p)
    (h : Legal row col pick S I prescribed) {i : ι} (hi : i ∈ S) :
    selected col pick i ∈ E :=
  released_subset_row_active _ _ _ _ _ _ _ hr h.2.2
    (mem_image.mpr ⟨i,hi,rfl⟩)




theorem incoming_old_disjoint [Fintype ι]
    (row col : Frame (ι := ι) (P := P) (L := L) (Z := Z) (M := M))
    (pick : ι → Fin M) (S I : Finset ι) (prescribed : Z → P → L)
    (owner : P → ι) (hRow : ∀ i j, owner (row.fixed i j) = i)
    (hCol : ∀ i j, owner (col.fixed i j) = i)
    (h : Legal row col pick S I prescribed) :
    Disjoint (choices univ (selected col pick)) (choices univ (selected row pick)) := by
  apply disjoint_left.mpr
  intro p hp hq
  obtain ⟨i,_,hi⟩ := mem_image.mp hp
  obtain ⟨j,_,hj⟩ := mem_image.mp hq
  have he : selected col pick i = selected row pick j := hi.trans hj.symm
  have hij : i = j := (hCol i (pick i)).symm.trans
    ((congrArg owner he).trans (hRow j (pick j)))
  subst j
  exact h.1 i (pick i) he




theorem released_eq_incoming_inter_active [Fintype ι]
    (row col : Frame (ι := ι) (P := P) (L := L) (Z := Z) (M := M))
    (pick : ι → Fin M) (S I : Finset ι) (prescribed : Z → P → L)
    (E : Finset P) (hr : ∀ p, p ∈ E ↔ activeAt row.activeLine p)
    (h : Legal row col pick S I prescribed)
    (hdis : Disjoint (choices univ (selected col pick)) (choices univ (selected row pick)))
    (hfixed : ∀ i j, col.activeLine (col.fixed i j) = none) :
    choices S (selected col pick) = choices univ (selected col pick) ∩ E := by
  ext p
  constructor
  · intro hp
    refine mem_inter.mpr ⟨?_, released_subset_row_active _ _ _ _ _ _ _ hr h.2.2 hp⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
  · intro hp
    obtain ⟨ha,he⟩ := mem_inter.mp hp
    obtain ⟨i,_,hi⟩ := mem_image.mp ha
    by_contra hS
    have hI : p ∉ choices I (selected row pick) := by
      intro hh
      obtain ⟨i,_,hi⟩ := mem_image.mp hh
      exact (disjoint_left.mp hdis ha) (mem_image.mpr ⟨i,mem_univ _,hi⟩)
    have hpnone : col.activeLine p = none := by
      rw [← hi]
      exact hfixed i (pick i)
    have hrnone : row.activeLine p = none := (h.2.2.2.2 p hS hI).symm.trans hpnone
    have ht := (hr p).mp he
    simp only [activeAt, hrnone, Option.isSome_none, Bool.false_eq_true] at ht




def rowOptions [DecidableEq ι] (B : ι → Finset P) (S : Finset ι) (E : Finset P)
    (i : ι) : Finset P := if i ∈ S then B i ∩ E else B i

theorem rowOptions_reuse_card [DecidableEq ι]
    (B : ι → Finset P) (S : Finset ι) (E : Finset P) {i : ι} (hi : i ∈ S) :
    (rowOptions B S E i).card ≤ E.card := by
  simp only [rowOptions, hi, ite_true]
  exact card_le_card inter_subset_right



theorem incoming_mem_product_options [Fintype ι] [DecidableEq ι]
    (row col : Frame (ι := ι) (P := P) (L := L) (Z := Z) (M := M))
    (pick : ι → Fin M) (S I : Finset ι) (prescribed : Z → P → L)
    (B : ι → Finset P) (E : Finset P) (hr : ∀ p, p ∈ E ↔ activeAt row.activeLine p)
    (h : Legal row col pick S I prescribed) (hB : ∀ i j, col.fixed i j ∈ B i) :
    selected col pick ∈ Fintype.piFinset (rowOptions B S E) := by
  apply Fintype.mem_piFinset.mpr
  intro i
  by_cases hi : i ∈ S
  · simp only [rowOptions, hi, ite_true, mem_inter]
    exact ⟨hB i (pick i), reuse_candidate_mem row col pick S I prescribed E hr h hi⟩
  · simpa only [rowOptions, hi, ite_false, selected] using hB i (pick i)



theorem card_classes (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Fintype.card (Finset ι × Finset ι) = 4 ^ Fintype.card ι := by
  rw [Fintype.card_prod, Fintype.card_finset, ← mul_pow]
  rfl

end RowEnumeration

section SchurRatio
variable {P : Type*} [DecidableEq P]






theorem occupied_partition (D A B E V : Finset P) (hV : V ⊆ B)
    (hDB : Disjoint D B) (hDA : Disjoint D A)
    (hAB : Disjoint A B) (hEB : Disjoint E B) :
    let H := D ∪ E ∪ V
    let rowOnly := B \ V
    let colOnly := A \ (A ∩ E)
    D ∪ B ∪ E = H ∪ rowOnly ∧
    D ∪ A ∪ ((E \ (A ∩ E)) ∪ V) = H ∪ colOnly ∧
    Disjoint H rowOnly ∧ Disjoint H colOnly := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext p
    have hv : p ∈ V → p ∈ B := fun hv => hV hv
    simp only [mem_union, mem_sdiff]
    tauto
  · ext p
    simp only [mem_union, mem_sdiff, mem_inter]
    tauto
  · apply disjoint_left.mpr
    intro p hhp hbp
    simp only [mem_union] at hhp
    obtain ⟨hb, hnv⟩ := mem_sdiff.mp hbp
    rcases hhp with (hd|he)|hv
    · exact disjoint_left.mp hDB hd hb
    · exact disjoint_left.mp hEB he hb
    · exact hnv hv
  · apply disjoint_left.mpr
    intro p hhp hap
    simp only [mem_union] at hhp
    obtain ⟨ha, hne⟩ := mem_sdiff.mp hap
    rcases hhp with (hd|he)|hv
    · exact disjoint_left.mp hDA hd ha
    · exact hne (mem_inter.mpr ⟨ha,he⟩)
    · exact disjoint_left.mp hAB ha (hV hv)




theorem registerStep_v1_ratio (D A B E V : Finset P) (hV : V ⊆ B)
    (hDB : Disjoint D B) (hDA : Disjoint D A)
    (hAB : Disjoint A B) (hEB : Disjoint E B)
    (g : P → ℝ) (hg : ∀ p, 0 < g p) :
    ((∏ p ∈ A \ (A ∩ E), g p) * (∏ p ∈ B \ V, g p)) *
      ((∏ p ∈ D ∪ A ∪ ((E \ (A ∩ E)) ∪ V), g p) /
        ∏ p ∈ D ∪ B ∪ E, g p) =
      ∏ p ∈ A \ (A ∩ E), (g p)^2 := by
  obtain ⟨hr,hc,hdR,hdC⟩ := occupied_partition D A B E V hV hDB hDA hAB hEB
  rw [hr, hc, prod_union hdR, prod_union hdC, Finset.prod_pow]
  let common := ∏ p ∈ D ∪ E ∪ V, g p
  let rowOnly := ∏ p ∈ B \ V, g p
  let colOnly := ∏ p ∈ A \ (A ∩ E), g p
  have hcommon : 0 < common := prod_pos (fun p _ => hg p)
  have hrow : 0 < rowOnly := prod_pos (fun p _ => hg p)
  change colOnly * rowOnly * ((common * colOnly) / (common * rowOnly)) = colOnly^2
  field_simp [hcommon.ne', hrow.ne']

noncomputable def registerAtom (p : ℕ) : ℝ := (Real.sqrt ((p : ℝ) + 1))⁻¹

theorem registerAtom_pos (p : ℕ) : 0 < registerAtom p :=
  inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))



theorem actual_registerStep_v1_ratio (D A B E V : Finset ℕ) (hV : V ⊆ B)
    (hDB : Disjoint D B) (hDA : Disjoint D A)
    (hAB : Disjoint A B) (hEB : Disjoint E B) :
    ((∏ p ∈ A \ (A ∩ E), registerAtom p) * (∏ p ∈ B \ V, registerAtom p)) *
      ((∏ p ∈ D ∪ A ∪ ((E \ (A ∩ E)) ∪ V), registerAtom p) /
        ∏ p ∈ D ∪ B ∪ E, registerAtom p) =
      ∏ p ∈ A \ (A ∩ E), ((p : ℝ)+1)⁻¹ := by
  rw [registerStep_v1_ratio D A B E V hV hDB hDA hAB hEB registerAtom registerAtom_pos]
  apply Finset.prod_congr rfl
  intro p _
  rw [registerAtom, inv_pow, Real.sq_sqrt (by positivity)]

end SchurRatio

section SlotTranslation
variable {P ι : Type*} [DecidableEq P] [DecidableEq ι] [Fintype ι]





theorem prod_unmarked_tags {F : Type*} [CommMonoid F]
    (a : ι → P) (ha : Function.Injective a) (S : Finset ι) (g : P → F) :
    (∏ p ∈ choices univ a \ choices S a, g p) = ∏ i ∈ univ \ S, g (a i) := by
  classical
  have H : choices univ a \ choices S a = choices (univ \ S) a := by
    ext p
    constructor
    · intro hp
      obtain ⟨hU, hS⟩ := mem_sdiff.mp hp
      obtain ⟨i, _, hi⟩ := mem_image.mp hU
      have hnot : i ∉ S := fun ht => hS (mem_image.mpr ⟨i,ht,hi⟩)
      exact mem_image.mpr ⟨i,mem_sdiff.mpr ⟨mem_univ _, hnot⟩,hi⟩
    · intro hp
      obtain ⟨i, hi, hA⟩ := mem_image.mp hp
      refine mem_sdiff.mpr ⟨mem_image.mpr ⟨i,mem_univ _,hA⟩, ?_⟩
      intro H
      obtain ⟨j, hj, hJ⟩ := mem_image.mp H
      have he := ha (hA.trans hJ.symm)
      exact (mem_sdiff.mp hi).2 (he.symm ▸ hj)
  rw [H]
  exact prod_image (fun i _ j _ h => ha h)

omit [DecidableEq P] [DecidableEq ι] [Fintype ι] in

theorem injective_band_tags (owner : P → ι) (a : ι → P)
    (ha : ∀ i, owner (a i) = i) : Function.Injective a := by
  intro i j h
  exact (ha i).symm.trans ((congrArg owner h).trans (ha j))

end SlotTranslation


end SmoothPred.V4
end


section










open scoped BigOperators
open Finset

namespace SmoothPred.V5

section Schur
variable {I J : Type*}


noncomputable def energy (S : Finset I) (x : I → ℂ) : ℝ :=
  ∑ i ∈ S, ‖x i‖^2

def applyKernel (T : Finset J) (K : I → J → ℂ) (x : J → ℂ) (i : I) : ℂ :=
  ∑ j ∈ T, K i j * x j

private theorem row_cauchy (T : Finset J) (w : J → ℝ) (k x : J → ℂ)
    (hw : ∀ j ∈ T, 0 < w j) :
    ‖∑ j ∈ T, k j * x j‖^2 ≤
       (∑ j ∈ T, ‖k j‖ * w j) * ∑ j ∈ T, (‖k j‖ / w j) * ‖x j‖^2 := by
  have h := norm_sum_le T (fun j => k j * x j)
  simp only [Complex.norm_mul] at h
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul T
    (fun j hj => mul_nonneg (norm_nonneg _) (hw j hj).le)
    (fun j hj => mul_nonneg (div_nonneg (norm_nonneg _) (hw j hj).le) (sq_nonneg _)) ?_
  intro j hj
  apply le_of_eq
  field_simp [(hw j hj).ne']



theorem weighted_schur_energy (S : Finset I) (T : Finset J)
    (K : I → J → ℂ) (wi : I → ℝ) (wj : J → ℝ)
    (A B : ℝ) (hA : 0 ≤ A) (_hwi : ∀ i ∈ S, 0 < wi i)
    (hwj : ∀ j ∈ T, 0 < wj j)
    (hrow : ∀ i ∈ S, ∑ j ∈ T, ‖K i j‖ * wj j ≤ A * wi i)
    (hcol : ∀ j ∈ T, ∑ i ∈ S, ‖K i j‖ * wi i ≤ B * wj j)
    (x : J → ℂ) :
    energy S (applyKernel T K x) ≤ (A*B) * energy T x := by
  have hcol' (j) (hj : j ∈ T) : ∑ i ∈ S, ‖K i j‖ * wi i / wj j ≤ B := by
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [← div_eq_mul_inv, div_le_iff₀ (hwj j hj)]
    exact hcol j hj
  calc
    _ ≤ ∑ i ∈ S, (A * wi i) * ∑ j ∈ T, (‖K i j‖ / wj j) * ‖x j‖^2 := by
      apply sum_le_sum
      intro i hi
      refine (row_cauchy T wj (K i) x hwj).trans ?_
      exact mul_le_mul_of_nonneg_right (hrow i hi)
        (sum_nonneg (fun j hj => mul_nonneg (div_nonneg (norm_nonneg _) (hwj j hj).le)
          (sq_nonneg _)))
    _ = A * ∑ i ∈ S, ∑ j ∈ T, (‖K i j‖ * wi i / wj j) * ‖x j‖^2 := by
      simp only [mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = A * ∑ j ∈ T, (∑ i ∈ S, ‖K i j‖ * wi i / wj j) * ‖x j‖^2 := by
      rw [sum_comm]
      simp only [sum_mul]
    _ ≤ A * ∑ j ∈ T, B * ‖x j‖^2 :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun j hj =>
        mul_le_mul_of_nonneg_right (hcol' j hj) (sq_nonneg _))) hA
    _ = _ := by rw [← mul_sum, ← mul_assoc]; rfl


theorem weighted_schur_norm (S : Finset I) (T : Finset J)
    (K : I → J → ℂ) (wi : I → ℝ) (wj : J → ℝ)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hwi : ∀ i ∈ S, 0 < wi i) (hwj : ∀ j ∈ T, 0 < wj j)
    (hrow : ∀ i ∈ S, ∑ j ∈ T, ‖K i j‖ * wj j ≤ A * wi i)
    (hcol : ∀ j ∈ T, ∑ i ∈ S, ‖K i j‖ * wi i ≤ B * wj j)
    (x : J → ℂ) :
    Real.sqrt (energy S (applyKernel T K x)) ≤ Real.sqrt (A*B) * Real.sqrt (energy T x) :=
  (Real.sqrt_le_sqrt (weighted_schur_energy S T K wi wj A B hA hwi hwj hrow hcol x)).trans_eq
    (Real.sqrt_mul (mul_nonneg hA hB) _)

end Schur

section AddedSupport
variable {I J : Type*}

open scoped Classical in



noncomputable def addedKernel (eligible repeated original : I → J → Prop)
    (newValue : I → J → ℂ) (i : I) (j : J) : ℂ :=
  if eligible i j ∧ repeated i j ∧ ¬ original i j then newValue i j else 0



noncomputable def expandedKernel (K : I → J → ℂ)
    (eligible repeated original : I → J → Prop) (newValue : I → J → ℂ)
    (i : I) (j : J) : ℂ :=
  K i j + addedKernel eligible repeated original newValue i j

theorem expanded_eq_original_of_not_added (K : I → J → ℂ)
    (eligible repeated original : I → J → Prop) (newValue : I → J → ℂ)
    (i : I) (j : J) (h : ¬ (eligible i j ∧ repeated i j ∧ ¬ original i j)) :
    expandedKernel K eligible repeated original newValue i j = K i j := by
  simp [expandedKernel, addedKernel, h]

theorem expanded_eq_original_on_old (K : I → J → ℂ)
    (eligible repeated original : I → J → Prop) (newValue : I → J → ℂ)
    (i : I) (j : J) (h : original i j) :
    expandedKernel K eligible repeated original newValue i j = K i j := by
  apply expanded_eq_original_of_not_added
  exact fun H => H.2.2 h

theorem expanded_sub_original (K : I → J → ℂ)
    (eligible repeated original : I → J → Prop) (newValue : I → J → ℂ)
    (i : I) (j : J) :
    expandedKernel K eligible repeated original newValue i j - K i j =
      addedKernel eligible repeated original newValue i j := by
  simp [expandedKernel]

end AddedSupport

section LostEdges
variable {I J X Y : Type*}




theorem fiber_budget (S : Finset I) (L : Finset X) [DecidableEq X]
    (extract : I → X) (μ : X → ℝ) (cost : I → ℝ) (C : ℝ) (N : ℕ)
    (hC : 0 ≤ C) (hμ : ∀ a ∈ L, 0 ≤ μ a)
    (hmap : ∀ i ∈ S, extract i ∈ L)
    (hcard : ∀ a ∈ L, (S.filter (fun i => extract i = a)).card ≤ N)
    (hcost : ∀ i ∈ S, cost i ≤ C * μ (extract i)) :
    (∑ i ∈ S, cost i) ≤ ((N : ℝ) * C) * ∑ a ∈ L, μ a := by
  calc
    _ ≤ ∑ i ∈ S, C * μ (extract i) := sum_le_sum hcost
    _ = ∑ a ∈ L, ∑ i ∈ S.filter (fun i => extract i = a), C * μ a := by
      rw [← sum_fiberwise_of_maps_to hmap]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro i hi
      rw [(mem_filter.mp hi).2]
    _ ≤ ∑ a ∈ L, ((N : ℝ) * C) * μ a := by
      apply sum_le_sum
      intro a ha
      rw [sum_const, nsmul_eq_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard a ha) (mul_nonneg hC (hμ a ha))
    _ = _ := by rw [mul_sum]

open scoped Classical in


theorem addedKernel_row_sum (T : Finset J) (eligible repeated original : I → J → Prop)
    (newValue : I → J → ℂ) (wj : J → ℝ) (i : I) :
    (∑ j ∈ T, ‖addedKernel eligible repeated original newValue i j‖ * wj j) =
      ∑ j ∈ T.filter (fun j => eligible i j ∧ repeated i j ∧ ¬ original i j),
        ‖newValue i j‖ * wj j := by
  simp only [sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : eligible i j ∧ repeated i j ∧ ¬ original i j <;> simp [addedKernel, h]

open scoped Classical in
theorem addedKernel_col_sum (S : Finset I) (eligible repeated original : I → J → Prop)
    (newValue : I → J → ℂ) (wi : I → ℝ) (j : J) :
    (∑ i ∈ S, ‖addedKernel eligible repeated original newValue i j‖ * wi i) =
      ∑ i ∈ S.filter (fun i => eligible i j ∧ repeated i j ∧ ¬ original i j),
        ‖newValue i j‖ * wi i := by
  simp only [sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : eligible i j ∧ repeated i j ∧ ¬ original i j <;> simp [addedKernel, h]

open scoped Classical in





theorem addedKernel_row_budget [DecidableEq X]
    (T : Finset J) (eligible repeated original : I → J → Prop)
    (newValue : I → J → ℂ) (wi : I → ℝ) (wj : J → ℝ) (i : I) (hwi : 0 < wi i)
    (L : Finset X) (extract : J → X) (μ : X → ℝ) (C ε : ℝ) (N : ℕ)
    (hC : 0 ≤ C) (hμ : ∀ a ∈ L, 0 ≤ μ a) (hε : ∑ a ∈ L, μ a ≤ ε)
    (hmap : ∀ j ∈ T, eligible i j ∧ repeated i j ∧ ¬ original i j → extract j ∈ L)
    (hcard : ∀ a ∈ L,
      (T.filter (fun j => (eligible i j ∧ repeated i j ∧ ¬ original i j) ∧ extract j = a)).card ≤ N)
    (hcost : ∀ j ∈ T, eligible i j ∧ repeated i j ∧ ¬ original i j →
      ‖newValue i j‖ * wj j / wi i ≤ C * μ (extract j)) :
    ∑ j ∈ T, ‖addedKernel eligible repeated original newValue i j‖ * wj j ≤
      ((N : ℝ) * C * ε) * wi i := by
  rw [addedKernel_row_sum]
  apply (div_le_iff₀ hwi).mp
  simp only [div_eq_mul_inv, sum_mul]
  have HB := fiber_budget
    (T.filter (fun j => eligible i j ∧ repeated i j ∧ ¬ original i j)) L
    extract μ (fun j => ‖newValue i j‖ * wj j / wi i) C N hC hμ
    (fun j hj => hmap j (mem_filter.mp hj).1 (mem_filter.mp hj).2)
    (fun a ha => by simpa only [filter_filter] using hcard a ha)
    (fun j hj => hcost j (mem_filter.mp hj).1 (mem_filter.mp hj).2)
  exact HB.trans (mul_le_mul_of_nonneg_left hε (mul_nonneg (Nat.cast_nonneg _) hC))

open scoped Classical in


theorem addedKernel_col_budget [DecidableEq X]
    (S : Finset I) (eligible repeated original : I → J → Prop)
    (newValue : I → J → ℂ) (wi : I → ℝ) (wj : J → ℝ) (j : J) (hwj : 0 < wj j)
    (L : Finset X) (extract : I → X) (μ : X → ℝ) (C ε : ℝ) (N : ℕ)
    (hC : 0 ≤ C) (hμ : ∀ a ∈ L, 0 ≤ μ a) (hε : ∑ a ∈ L, μ a ≤ ε)
    (hmap : ∀ i ∈ S, eligible i j ∧ repeated i j ∧ ¬ original i j → extract i ∈ L)
    (hcard : ∀ a ∈ L,
      (S.filter (fun i => (eligible i j ∧ repeated i j ∧ ¬ original i j) ∧ extract i = a)).card ≤ N)
    (hcost : ∀ i ∈ S, eligible i j ∧ repeated i j ∧ ¬ original i j →
      ‖newValue i j‖ * wi i / wj j ≤ C * μ (extract i)) :
    ∑ i ∈ S, ‖addedKernel eligible repeated original newValue i j‖ * wi i ≤
      ((N : ℝ) * C * ε) * wj j := by
  exact addedKernel_row_budget S (fun j i => eligible i j) (fun j i => repeated i j)
    (fun j i => original i j) (fun j i => newValue i j) wj wi j hwj
    L extract μ C ε N hC hμ hε hmap hcard hcost

end LostEdges

section NumericalV1
variable {K : Type*} [Fintype K]

noncomputable def invSqrtP (p : ℕ) : ℝ := (Real.sqrt ((p : ℝ) + 1))⁻¹

theorem invSqrtP_pos (p : ℕ) : 0 < invSqrtP p := by
  apply inv_pos.mpr
  exact Real.sqrt_pos.mpr (by positivity)

theorem invSqrtP_sq (p : ℕ) : invSqrtP p ^ 2 = ((p : ℝ) + 1)⁻¹ := by
  rw [invSqrtP, inv_pow, Real.sq_sqrt (by positivity)]





theorem empty_change_v1_row_ratio (a b : K → ℕ) (common : ℝ) (hcommon : 0 < common) :
    (∏ i, invSqrtP (a i)) * (∏ i, invSqrtP (b i)) *
      ((common * ∏ i, invSqrtP (a i)) / (common * ∏ i, invSqrtP (b i))) =
      ∏ i, ((a i : ℝ) + 1)⁻¹ := by
  let sa := ∏ i, invSqrtP (a i)
  let sb := ∏ i, invSqrtP (b i)
  have hsb : 0 < sb := prod_pos (fun i _ => invSqrtP_pos _)
  have hcancel : sa * sb * ((common * sa) / (common * sb)) = sa^2 := by
    field_simp [hcommon.ne', hsb.ne']
  change sa * sb * ((common * sa) / (common * sb)) = _
  rw [hcancel, ← Finset.prod_pow]
  exact prod_congr rfl (fun i _ => invSqrtP_sq _)




theorem empty_change_v1_row_atom_bound (a b : K → ℕ) (V : K → ℝ)
    (common : ℝ) (hcommon : 0 < common) (hV : ∀ i, 0 < V i) (ha : ∀ i, 0 < a i) :
    (∏ i, (V i)⁻¹) * ((∏ i, invSqrtP (a i)) * (∏ i, invSqrtP (b i)) *
      ((common * ∏ i, invSqrtP (a i)) / (common * ∏ i, invSqrtP (b i)))) ≤
      ∏ i, ((a i : ℝ) * V i)⁻¹ := by
  rw [empty_change_v1_row_ratio a b common hcommon, ← prod_mul_distrib]
  apply prod_le_prod₀
  · intro i _
    exact mul_nonneg (inv_nonneg.mpr (hV i).le) (inv_nonneg.mpr (by positivity))
  · intro i _
    rw [mul_inv, mul_comm ((a i : ℝ)⁻¹)]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (hV i).le)
    apply inv_anti₀ (by exact_mod_cast ha i)
    exact le_add_of_nonneg_right zero_le_one

end NumericalV1

section Perturbation
variable {I J : Type*}



theorem apply_expanded_sub_original (T : Finset J) (K : I → J → ℂ)
    (eligible repeated original : I → J → Prop) (newValue : I → J → ℂ)
    (x : J → ℂ) (i : I) :
    applyKernel T (expandedKernel K eligible repeated original newValue) x i -
      applyKernel T K x i =
    applyKernel T (addedKernel eligible repeated original newValue) x i := by
  simp only [applyKernel, ← sum_sub_distrib, ← sub_mul, expanded_sub_original]





theorem expansion_difference_schur (S : Finset I) (T : Finset J) (K : I → J → ℂ)
    (eligible repeated original : I → J → Prop) (newValue : I → J → ℂ)
    (wi : I → ℝ) (wj : J → ℝ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hwi : ∀ i ∈ S, 0 < wi i) (hwj : ∀ j ∈ T, 0 < wj j)
    (hrow : ∀ i ∈ S, ∑ j ∈ T,
      ‖addedKernel eligible repeated original newValue i j‖ * wj j ≤ A * wi i)
    (hcol : ∀ j ∈ T, ∑ i ∈ S,
      ‖addedKernel eligible repeated original newValue i j‖ * wi i ≤ B * wj j)
    (x : J → ℂ) :
    Real.sqrt (energy S (fun i =>
      applyKernel T (expandedKernel K eligible repeated original newValue) x i -
        applyKernel T K x i)) ≤ Real.sqrt (A*B) * Real.sqrt (energy T x) := by
  simp only [apply_expanded_sub_original]
  exact weighted_schur_norm S T _ wi wj A B hA hB hwi hwj hrow hcol x



theorem expansion_difference_schur_equal (S : Finset I) (T : Finset J) (K : I → J → ℂ)
    (eligible repeated original : I → J → Prop) (newValue : I → J → ℂ)
    (wi : I → ℝ) (wj : J → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hwi : ∀ i ∈ S, 0 < wi i) (hwj : ∀ j ∈ T, 0 < wj j)
    (hrow : ∀ i ∈ S, ∑ j ∈ T,
      ‖addedKernel eligible repeated original newValue i j‖ * wj j ≤ A * wi i)
    (hcol : ∀ j ∈ T, ∑ i ∈ S,
      ‖addedKernel eligible repeated original newValue i j‖ * wi i ≤ A * wj j)
    (x : J → ℂ) :
    Real.sqrt (energy S (fun i =>
      applyKernel T (expandedKernel K eligible repeated original newValue) x i -
        applyKernel T K x i)) ≤ A * Real.sqrt (energy T x) := by
  simpa only [Real.sqrt_mul_self hA] using
    expansion_difference_schur S T K eligible repeated original newValue wi wj A A
      hA hA hwi hwj hrow hcol x

end Perturbation

section Geometry

abbrev Position := ℤ × ℤ

def det (p q : Position) : ℤ := p.1*q.2 - q.1*p.2


def rootCoord (t₁ t₂ : ℝ) (p : Position) : ℝ :=
  t₁ * (p.1 : ℝ) + t₂ * (p.2 : ℝ)



theorem line_coord (p w q : Position) (d : ℤ)
    (hprim : det p w = 1) (hq : det p q = d) :
    q = (det q w * p.1 + d*w.1, det q w * p.2 + d*w.2) := by
  apply Prod.ext
  · change q.1 = det q w * p.1 + d*w.1
    calc
      _ = det p w * q.1 := by rw [hprim, one_mul]
      _ = det q w * p.1 + det p q * w.1 := by unfold det; ring
      _ = _ := by rw [hq]
  · change q.2 = det q w * p.2 + d*w.2
    calc
      _ = det p w * q.2 := by rw [hprim, one_mul]
      _ = det q w * p.2 + det p q * w.2 := by unfold det; ring
      _ = _ := by rw [hq]







theorem fixed_det_positions_card_le (T : Finset Position) (p w : Position) (d : ℤ)
    (u v l h : ℝ) (N : ℕ) (hprim : det p w = 1)
    (hτ : 0 < rootCoord u v p) (hwidth : h-l ≤ N * rootCoord u v p)
    (hT : ∀ q ∈ T, det p q = d ∧ l ≤ rootCoord u v q ∧ rootCoord u v q ≤ h) :
    T.card ≤ N + 1 := by
  let key (q : Position) : ℤ := det q w
  have hkey : Set.InjOn key T := by
    intro q hq r hr he
    calc
      q = (key q * p.1 + d*w.1, key q * p.2 + d*w.2) :=
          line_coord p w q d hprim (hT q hq).1
      _ = (key r * p.1 + d*w.1, key r * p.2 + d*w.2) := by rw [he]
      _ = r := (line_coord p w r d hprim (hT r hr).1).symm
  have hform (q) (hq : q ∈ T) :
      rootCoord u v q = (key q : ℝ)*rootCoord u v p + (d : ℝ)*rootCoord u v w := by
    have e := line_coord p w q d hprim (hT q hq).1
    conv_lhs => rw [e]
    simp only [rootCoord, Int.cast_add, Int.cast_mul]
    dsimp only [key]
    ring
  by_cases he : T.Nonempty
  · have hn : (T.image key).Nonempty := he.image _
    let m := (T.image key).min' hn
    have hm : m ∈ T.image key := min'_mem _ _
    obtain ⟨r,hr,hrm⟩ := mem_image.mp hm
    have hsub : T.image key ⊆ Icc m (m + (N : ℤ)) := by
      intro k hk
      obtain ⟨q,hq,hqk⟩ := mem_image.mp hk
      have hkmin : m ≤ k := min'_le _ _ hk
      have hqform := hform q hq
      have hrform := hform r hr
      rw [hqk] at hqform
      rw [hrm] at hrform
      have hgap : ((k : ℝ)-(m : ℝ)) * rootCoord u v p ≤
          (N : ℝ) * rootCoord u v p := by
        have hh := (hT q hq).2.2
        have hl := (hT r hr).2.1
        rw [hqform] at hh
        rw [hrform] at hl
        linarith
      have hgap' := (mul_le_mul_iff_of_pos_right hτ).mp hgap
      have hgapZ : k-m ≤ (N : ℤ) := by exact_mod_cast hgap'
      exact mem_Icc.mpr ⟨hkmin, by omega⟩
    calc
      T.card = (T.image key).card := (card_image_of_injOn hkey).symm
      _ ≤ (Icc m (m + (N : ℤ))).card := card_le_card hsub
      _ = N+1 := by rw [Int.card_Icc]; omega
  · simp [not_nonempty_iff_eq_empty.mp he]

end Geometry


end SmoothPred.V5
end

end
