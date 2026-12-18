import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.Cover
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.Extraction
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.Refinement

/-!
First bound the modulus of every ratio by 0.42. The subsequent
test fixes the orientation at every index after a single conjugation
if necessary. Successive bounds shrink the common disk until the
last test excludes all possible pairs.
-/

noncomputable section
namespace MaxTerm513
open Filter Finset
open scoped Topology

open scoped ComplexConjugate

theorem displacement_zero (u : ℂ) : displacement GI.zero u = (denom:ℝ)*‖u‖ := by
  rw [displacement,GI.zero_val,sub_zero,norm_mul,Complex.norm_natCast]

namespace Bilateral
variable (P : Bilateral)

def mirror : Bilateral where
  X := fun j n => conj (P.X j n)
  tie := by intro j; simp [(P.tie j).1,(P.tie j).2]
  bd := by intro j n; simpa using P.bd j n
  view := by
    intro j W z hz
    have h := P.view j W (conj z) (by simpa using hz)
    rw [← Complex.norm_conj (W.view (P.X j) (conj z))] at h
    simpa only [Window.view,map_sum,map_mul,map_zpow₀,Complex.conj_ofReal,starRingEnd_self_apply]
      using h
  left := by intro j n; rw [P.left j n,map_mul,map_pow]
  right := by intro j n; rw [P.right j n,map_mul,map_pow]
  energy := by intro j; simpa using P.energy j

theorem mirror_w (j : ℤ) : P.mirror.w j = conj (P.w j) := rfl

def localPair (j : ℤ) (rev : Bool) : Scene :=
  if rev then (P.scene j).swap else P.scene j

theorem mirror_pair (j : ℤ) (rev : Bool) :
    (P.mirror.localPair j rev).u = conj (P.localPair j rev).u ∧
    (P.mirror.localPair j rev).v = conj (P.localPair j rev).v := by
  cases rev <;> exact ⟨rfl,rfl⟩

end Bilateral

namespace Stage
variable (T : Stage)

structure Applies (P : Bilateral) : Prop where
  tested : P.cap T.small
  close : ∀ j, T.close (P.w j)
  power : T.small = false → ∀ j, displacement T.origin (P.w j)^2 +
    displacement T.origin (P.w (j+1))^2 ≤ (charge:ℝ)

variable {T : Stage} {P : Bilateral}

theorem use_pair (h : T.Verified) (hp : T.Applies P) (j : ℤ) (rev : Bool)
    (hu : T.narrow = false → 0 ≤ (P.localPair j rev).u.im)
    (ho : T.directed = false → displacement T.origin (P.localPair j rev).v ≤
      displacement T.origin (P.localPair j rev).u) : T.reaches (P.localPair j rev) := by
  have ht := P.tested hp.tested j
  have hl := T.contain P.negArm (fun _ => hp.close) (j-1)
  have hr := T.contain P.posArm (fun _ k => hp.close (k+1)) (j+1)
  apply h
  cases rev
  · exact ⟨ht,hl,hr,hp.close j,hp.close (j+1),hu,ho,fun hs => hp.power hs j⟩
  exact ⟨ht.swap,hr,hl,hp.close (j+1),hp.close j,hu,ho,fun hs => by
    rw [add_comm]
    exact hp.power hs j⟩

end Stage

namespace Bilateral
variable (P : Bilateral)

theorem coarse_ok : coarse.Applies P := by
  refine ⟨fun h => by contradiction,?_,?_⟩
  · intro j
    change displacement GI.zero (P.w j) ≤ denom
    rw [displacement_zero]
    exact mul_le_of_le_one_right denom_pos.le (P.w_le j)
  intro _ j
  change displacement GI.zero (P.w j)^2 + displacement GI.zero (P.w (j+1))^2 ≤
    (Stage.charge:ℝ)
  rw [displacement_zero,displacement_zero,mul_pow,mul_pow,← mul_add]
  exact (mul_le_mul_of_nonneg_left (P.energy_bound j) (sq_nonneg _)).trans
    (by norm_num [Stage.charge,lattice,denom])

theorem first_bound (h : coarse.Verified) (j : ℤ) (rev : Bool)
    (hi : 0 ≤ (P.localPair j rev).u.im)
    (ho : ‖(P.localPair j rev).v‖ ≤ ‖(P.localPair j rev).u‖) :
    ‖(P.localPair j rev).u‖ ≤ 0.42 := by
  have hu := Stage.use_pair h P.coarse_ok j rev (fun _ => hi) (fun _ => by
    rw [show coarse.origin = GI.zero from rfl, displacement_zero,displacement_zero]
    exact mul_le_mul_of_nonneg_left ho denom_pos.le)
  have he := hu.2.1
  rw [show coarse.dest = GI.zero from rfl,displacement_zero] at he
  apply le_of_mul_le_mul_left _ denom_pos
  exact he.trans (by norm_num [coarse,denom,lattice])

theorem first_any (h : coarse.Verified) (j : ℤ) (rev : Bool)
    (ho : ‖(P.localPair j rev).v‖ ≤ ‖(P.localPair j rev).u‖) :
    ‖(P.localPair j rev).u‖ ≤ 0.42 := by
  rcases le_total 0 (P.localPair j rev).u.im with hi|hi
  · exact P.first_bound h j rev hi ho
  obtain ⟨ha,hb⟩ := P.mirror_pair j rev
  have h1 := P.mirror.first_bound h j rev (by simp [ha,hi]) (by simpa [ha,hb] using ho)
  simpa [ha] using h1

theorem small (h : coarse.Verified) (j : ℤ) : ‖P.w j‖ ≤ 0.42 := by
  rcases le_total ‖P.w (j+1)‖ ‖P.w j‖ with he|he
  · exact P.first_any h j false he
  exact he.trans (P.first_any h j true he)

end Bilateral
end MaxTerm513
end

noncomputable section
namespace MaxTerm513
open Filter Finset
open scoped Topology

open scoped ComplexConjugate

namespace Bilateral
variable (P : Bilateral)

def Zone (m : ℕ) : Prop := ∀ j, displacement focus (P.w j) ≤ lattice m

theorem orient_ok (hc : coarse.Verified) : orient.Applies P := by
  refine ⟨fun _ => P.small hc,fun j => ?_,fun h => by contradiction⟩
  change displacement GI.zero (P.w j) ≤ (lattice 420000:ℝ)
  rw [displacement_zero]
  exact (mul_le_mul_of_nonneg_left (P.small hc j) denom_pos.le).trans
    (by norm_num [denom,lattice])

theorem arrow (hc : coarse.Verified) (ht : orient.Verified) (j : ℤ) (hu : 0 ≤ (P.w j).im) :
    displacement focus (P.w j) ≤ lattice 67000 ∧ 0 < (P.w (j+1)).im := by
  have hh := Stage.use_pair ht (P.orient_ok hc) j false (fun _ => hu)
    (fun h => by contradiction)
  exact ⟨hh.2.1,hh.2.2 rfl⟩

theorem uniform (hc : coarse.Verified) (ht : orient.Verified) (h0 : 0 ≤ (P.w 0).im) :
    P.Zone 67000 := by
  have hs (j : ℤ) : 0 ≤ (P.w j).im := by
    induction j using Int.induction_on with
    | zero => exact h0
    | succ i hi => exact (P.arrow hc ht _ hi).2.le
    | pred i hi =>
      by_contra! h
      have he : 0 ≤ (P.mirror.w (-(i:ℤ)-1)).im := by
        rw [mirror_w,Complex.conj_im]
        exact neg_nonneg.mpr h.le
      have hf := (P.mirror.arrow hc ht _ he).2
      rw [sub_add_cancel,mirror_w,Complex.conj_im] at hf
      exact (not_lt_of_ge hi) (neg_pos.mp hf)
  exact fun j => (P.arrow hc ht j (hs j)).1

theorem shrink_ok (hc : coarse.Verified) {a : ℕ} (h : P.Zone a) (b : ℕ) :
    (shrink a b).Applies P :=
  ⟨fun _ => P.small hc,h,fun he => by contradiction⟩

theorem reduces (hc : coarse.Verified) {a b : ℕ} (h : P.Zone a)
    (ht : (shrink a b).Verified) (j : ℤ) :
    0 < lattice b ∧ displacement focus (P.w j) ≤ lattice b := by
  have hp := P.shrink_ok hc h b
  rcases le_total (displacement focus (P.w (j+1))) (displacement focus (P.w j)) with he|he
  · have hb := Stage.use_pair ht hp j false (fun hn => by contradiction) (fun _ => he)
    exact ⟨hb.1,hb.2.1⟩
  have hb := Stage.use_pair ht hp j true (fun hn => by contradiction) (fun _ => he)
  exact ⟨hb.1,he.trans hb.2.1⟩

theorem narrows (hc : coarse.Verified) {a b : ℕ} (h : P.Zone a)
    (ht : (shrink a b).Verified) : P.Zone b :=
  fun j => (P.reduces hc h ht j).2

end Bilateral
end MaxTerm513
end

noncomputable section
namespace MaxTerm513
open Filter Finset
open scoped Topology

theorem Bilateral.impossible (P : Bilateral) (h : coarse.Verified) (h0 : 0 ≤ (P.w 0).im) :
    False := by
  have h1 := P.uniform h tiling1 h0
  have h2 := P.narrows h h1 tiling2
  have h3 := P.narrows h h2 tiling3
  have h4 := P.narrows h h3 tiling4
  have h5 := P.narrows h h4 tiling5
  have h6 := P.narrows h h5 tiling6
  exact (Nat.lt_irrefl 0) (P.reduces h h6 tiling7 0).1

theorem no_profile (h : coarse.Verified) : ¬ Nonempty Profile := by
  rintro ⟨P⟩
  obtain ⟨X⟩ := P.bilateral
  rcases le_total 0 (X.w 0).im with hp|hn
  · exact X.impossible h hp
  apply X.mirror.impossible h
  rw [Bilateral.mirror_w,Complex.conj_im]
  exact neg_nonneg.mpr hn

end MaxTerm513
end
