import Conjectures.Cuts.Refute2bbb76cc068fc3542aafd72e.AAFiltrationGradedSymbol
import Conjectures.Cuts.Refute2bbb76cc068fc3542aafd72e.AAModuleDeviationKrullDim
import Conjectures.Cuts.Refute2bbb76cc068fc3542aafd72e.AAModuleDeviationOmega
import Mathlib.Algebra.Algebra.Opposite

-- Derived from itpplasma/algebraic-analysis, Apache-2.0, revision 22b3946.

namespace AlgebraicAnalysis

namespace RingFiltration

namespace GradedSymbol

open DirectSum MulOpposite

variable {R A G : Type*} [CommRing R] [Ring A] [Algebra R A] [CommRing G] [Algebra R G]
variable {φ : RingFiltration R A} {𝒜 : ℕ → Submodule R G} (S : GradedSymbol φ 𝒜)

def grPiece (T : AddSubgroup A) (n : ℕ) : AddSubgroup G := by
  refine { carrier := {g | ∃ u ∈ T, u ∈ φ.F n ∧ S.grAt n u = g}, add_mem' := ?addClosed,
           zero_mem' := ?zeroClosed, neg_mem' := ?negClosed }
  case addClosed =>
    rintro _ _ ⟨u, hu, hu', rfl⟩ ⟨v, hv, hv', rfl⟩
    refine ⟨u + v, T.add_mem hu hv, Submodule.add_mem _ hu' hv', ?_⟩
    rw [← sub_neg_eq_add, S.grAt_sub hu' (Submodule.neg_mem _ hv'),
      ← zero_sub v, S.grAt_sub (Submodule.zero_mem _) hv',
      show S.grAt n 0 = 0 from (S.grAt_eq_zero_iff (Submodule.zero_mem _)).mpr
        (Submodule.zero_mem _)]
    abel
  case zeroClosed =>
    exact ⟨0, T.zero_mem, Submodule.zero_mem _,
      (S.grAt_eq_zero_iff (Submodule.zero_mem _)).mpr (Submodule.zero_mem _)⟩
  case negClosed =>
    rintro _ ⟨u, hu, hu', rfl⟩
    refine ⟨-u, T.neg_mem hu, Submodule.neg_mem _ hu', ?_⟩
    rw [← zero_sub, S.grAt_sub (Submodule.zero_mem _) hu',
      show S.grAt n 0 = 0 from (S.grAt_eq_zero_iff (Submodule.zero_mem _)).mpr
        (Submodule.zero_mem _), zero_sub]

theorem mem_grPiece {T : AddSubgroup A} {n : ℕ} {g : G} :
    g ∈ S.grPiece T n ↔ ∃ u ∈ T, u ∈ φ.F n ∧ S.grAt n u = g := Iff.rfl

variable [GradedAlgebra 𝒜]

def grSpan (T : AddSubgroup A) : AddSubgroup G := by
  refine { carrier := {g | ∀ n, (decompose 𝒜 g n : G) ∈ S.grPiece T n}, add_mem' := ?addClosed,
           zero_mem' := ?zeroClosed, neg_mem' := ?negClosed }
  case addClosed =>
    intro a b ha hb n
    rw [decompose_add, DirectSum.add_apply, Submodule.coe_add]
    exact AddSubgroup.add_mem _ (ha n) (hb n)
  case zeroClosed =>
    intro n
    rw [decompose_zero, DirectSum.zero_apply, Submodule.coe_zero]
    exact AddSubgroup.zero_mem _
  case negClosed =>
    intro a ha n
    rw [decompose_neg]
    erw [DFinsupp.neg_apply]
    rw [Submodule.coe_neg]
    exact AddSubgroup.neg_mem _ (ha n)

theorem mem_grSpan {T : AddSubgroup A} {g : G} :
    g ∈ S.grSpan T ↔ ∀ n, (decompose 𝒜 g n : G) ∈ S.grPiece T n := Iff.rfl

theorem grSpan_mono {T T' : AddSubgroup A} (h : T ≤ T') : S.grSpan T ≤ S.grSpan T' := by
  intro g hg n
  obtain ⟨u, hu, hu', he⟩ := hg n
  exact ⟨u, h hu, hu', he⟩

theorem grAt_mem_grSpan {T : AddSubgroup A} {n : ℕ} {u : A} (hu : u ∈ T)
    (hn : u ∈ φ.F n) : S.grAt n u ∈ S.grSpan T := by
  classical
  intro m
  by_cases hmn : m = n
  · subst hmn
    rw [decompose_of_mem_same 𝒜 (S.grAt_mem m u)]
    exact ⟨u, hu, hn, rfl⟩
  · rw [decompose_of_mem_ne 𝒜 (S.grAt_mem n u) (Ne.symm hmn)]
    exact AddSubgroup.zero_mem _

theorem exists_of_mem_grSpan {T : AddSubgroup A} {n : ℕ} {g : G} (hg : g ∈ S.grSpan T)
    (hgn : g ∈ 𝒜 n) : ∃ u ∈ T, u ∈ φ.F n ∧ S.grAt n u = g := by
  have := hg n
  rwa [decompose_of_mem_same 𝒜 hgn] at this

theorem eq_of_le_of_grSpan_le {T T' : AddSubgroup A} (hle : T ≤ T')
    (hgr : S.grSpan T' ≤ S.grSpan T) : T = T' := by
  refine le_antisymm hle fun u hu => ?_
  obtain ⟨n, hn⟩ := φ.exists_mem_of_directed u
  induction n generalizing u with
  | zero =>
    obtain ⟨v, hv, hv0, he⟩ :=
      S.exists_of_mem_grSpan (hgr (S.grAt_mem_grSpan hu hn)) (S.grAt_mem 0 u)
    have hd := (S.grAt_eq_grAt_iff hv0 hn).mp he
    rw [below_zero, Submodule.mem_bot, sub_eq_zero] at hd
    exact hd ▸ hv
  | succ n ih =>
    obtain ⟨v, hv, hvn, he⟩ :=
      S.exists_of_mem_grSpan (hgr (S.grAt_mem_grSpan hu hn)) (S.grAt_mem (n + 1) u)
    have hd := (S.grAt_eq_grAt_iff hn hvn).mp he.symm
    rw [below_succ] at hd
    have := ih (u - v) (T'.sub_mem hu (hle hv)) hd
    simpa using T.add_mem this hv

theorem strictMono_grSpan : StrictMono S.grSpan := by
  intro T T' hlt
  refine lt_of_le_of_ne (S.grSpan_mono hlt.le) fun he => hlt.ne ?_
  exact S.eq_of_le_of_grSpan_le hlt.le he.ge

theorem mul_mem_grSpan {T : AddSubgroup A}
    (hT : ∀ i m (r g : G), r ∈ 𝒜 i → g ∈ S.grPiece T m → r * g ∈ S.grPiece T (m + i))
    (r : G) {g : G} (hg : g ∈ S.grSpan T) : r * g ∈ S.grSpan T := by
  classical
  intro n
  rw [show r * g = ∑ i ∈ (decompose 𝒜 r).support, (decompose 𝒜 r i : G) * g by
    rw [← Finset.sum_mul, sum_support_decompose]]
  rw [decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum]
  refine AddSubgroup.sum_mem _ fun i _ => ?_
  rw [coe_decompose_mul_of_left_mem 𝒜 n (decompose 𝒜 r i).2]
  split_ifs with hin
  · have := hT i (n - i) _ _ (decompose 𝒜 r i).2 (hg (n - i))
    rwa [Nat.sub_add_cancel hin] at this
  · exact AddSubgroup.zero_mem _

omit [GradedAlgebra 𝒜] in

theorem mul_mem_grPiece_right (I : Submodule Aᵐᵒᵖ A) {i m : ℕ} {r g : G}
    (hr : r ∈ 𝒜 i) (hg : g ∈ S.grPiece I.toAddSubgroup m) :
    r * g ∈ S.grPiece I.toAddSubgroup (m + i) := by
  obtain ⟨u, hu, hu', rfl⟩ := hg
  obtain ⟨v, hv, rfl⟩ := S.exists_grAt_eq hr
  refine ⟨u * v, ?_, φ.mul_mem_add hu' hv, ?_⟩
  · have := I.smul_mem (op v) hu
    rwa [op_smul_eq_mul] at this
  · rw [S.grAt_mul hu' hv, mul_comm]

omit [GradedAlgebra 𝒜] in

theorem mul_mem_grPiece_left (I : Submodule A A) {i m : ℕ} {r g : G}
    (hr : r ∈ 𝒜 i) (hg : g ∈ S.grPiece I.toAddSubgroup m) :
    r * g ∈ S.grPiece I.toAddSubgroup (m + i) := by
  obtain ⟨u, hu, hu', rfl⟩ := hg
  obtain ⟨v, hv, rfl⟩ := S.exists_grAt_eq hr
  refine ⟨v * u, ?_, add_comm i m ▸ φ.mul_mem_add hv hu', ?_⟩
  · have := I.smul_mem v hu
    rwa [smul_eq_mul] at this
  · rw [S.grAt_mul' (add_comm i m) hv hu']

def grIdealRight (I : Submodule Aᵐᵒᵖ A) : Ideal G := by
  refine { carrier := S.grSpan I.toAddSubgroup, add_mem' := ?addClosed,
           zero_mem' := ?zeroClosed, smul_mem' := ?smulClosed }
  case addClosed =>
    exact AddSubgroup.add_mem _
  case zeroClosed =>
    exact AddSubgroup.zero_mem _
  case smulClosed =>
    intro r _ hg
    exact
      S.mul_mem_grSpan (fun _ _ _ _ hr hg => S.mul_mem_grPiece_right I hr hg) r hg

def grIdealLeft (I : Submodule A A) : Ideal G := by
  refine { carrier := S.grSpan I.toAddSubgroup, add_mem' := ?addClosed,
           zero_mem' := ?zeroClosed, smul_mem' := ?smulClosed }
  case addClosed =>
    exact AddSubgroup.add_mem _
  case zeroClosed =>
    exact AddSubgroup.zero_mem _
  case smulClosed =>
    intro r _ hg
    exact
      S.mul_mem_grSpan (fun _ _ _ _ hr hg => S.mul_mem_grPiece_left I hr hg) r hg

theorem mem_grIdealRight {I : Submodule Aᵐᵒᵖ A} {g : G} :
    g ∈ S.grIdealRight I ↔ g ∈ S.grSpan I.toAddSubgroup := Iff.rfl

theorem mem_grIdealLeft {I : Submodule A A} {g : G} :
    g ∈ S.grIdealLeft I ↔ g ∈ S.grSpan I.toAddSubgroup := Iff.rfl

theorem strictMono_grIdealRight : StrictMono S.grIdealRight :=
  fun _ _ hIJ => S.strictMono_grSpan (Submodule.toAddSubgroup_strictMono hIJ)

theorem strictMono_grIdealLeft : StrictMono S.grIdealLeft :=
  fun _ _ hIJ => S.strictMono_grSpan (Submodule.toAddSubgroup_strictMono hIJ)

include S in

theorem isNoetherian_right [IsNoetherianRing G] : IsNoetherian Aᵐᵒᵖ A := by
  rw [isNoetherian_iff]
  have : WellFoundedGT (Ideal G) := isNoetherian_iff.mp inferInstance
  exact S.strictMono_grIdealRight.wellFoundedGT

include S in

theorem isNoetherianRing [IsNoetherianRing G] : IsNoetherianRing A := by
  rw [IsNoetherianRing, isNoetherian_iff]
  have : WellFoundedGT (Ideal G) := isNoetherian_iff.mp inferInstance
  exact S.strictMono_grIdealLeft.wellFoundedGT

include S in

theorem devLE_right [IsNoetherianRing G] (m : ℕ) (hm : ringKrullDim G ≤ m) :
    Module.DevLE Aᵐᵒᵖ m A :=
  Order.DevLE.of_strictMono (Module.devLE_of_ringKrullDim_le m hm) S.strictMono_grIdealRight

include S in

theorem devLE_left [IsNoetherianRing G] (m : ℕ) (hm : ringKrullDim G ≤ m) :
    Module.DevLE A m A :=
  Order.DevLE.of_strictMono (Module.devLE_of_ringKrullDim_le m hm) S.strictMono_grIdealLeft

include S in

theorem devLEOmega_right [IsNoetherianRing G] (hm : ringKrullDim G ≠ ⊤) :
    Module.DevLEOmega Aᵐᵒᵖ A := by
  obtain ⟨m, hG⟩ := Module.devLE_exists_of_ringKrullDim_ne_top hm
  exact Module.DevLE.omega (R := Aᵐᵒᵖ)
    (Order.DevLE.of_strictMono hG S.strictMono_grIdealRight)

include S in

theorem devLEOmega_left [IsNoetherianRing G] (hm : ringKrullDim G ≠ ⊤) :
    Module.DevLEOmega A A := by
  obtain ⟨m, hG⟩ := Module.devLE_exists_of_ringKrullDim_ne_top hm
  exact Module.DevLE.omega (R := A)
    (Order.DevLE.of_strictMono hG S.strictMono_grIdealLeft)

end GradedSymbol

end RingFiltration

end AlgebraicAnalysis
