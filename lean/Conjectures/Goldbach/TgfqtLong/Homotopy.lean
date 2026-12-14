import Conjectures.Goldbach.TgfqtLong.LogForms

/-!
# Reduction of poles and the corrected homotopy

Express the homotopy in logarithmic coordinates and estimate its error.
Finite truncations are chosen so that clearing denominators preserves the bounds.
-/

section

open Finset Filter Dwork
open scoped Classical
noncomputable section
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

variable [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]

namespace Atlas
variable (A : Atlas p I J)

open Box

def first (s : A.Face) : A.Address := (s,0,A.axes s)

theorem atom_zero (s : A.Face) :
    A.atom (s,0) = (put (∏ j ∈ s.val, A.ℓ j))⁻¹ := by
  have hn : A.num (s,0) = 1 := by simp [num,multi,free]
  have he : A.den (A.pole (s,0)) = ∏ j ∈ s.val, A.ℓ j := by
    rw [den,multi,← prod_subset (subset_univ s.val) (by intro j _ hj;simp [pole,hj])]
    exact prod_congr rfl fun j hj => by simp [pole,hj]
  rw [atom,frac,hn,he,map_one,one_div]

def send (v : A.Face → A.All) : Sheet p J →ₗ[ℂ_[p]] A.All where
  toFun z := ∑ s : A.Face, z s.val • v s
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c x := by simp [smul_smul,smul_sum]

omit [Fintype I] [Fintype J] in
theorem send_apply (v : A.Face → A.All) (z : Sheet p J) :
    A.send v z = ∑ s : A.Face, z s.val • v s := rfl

omit [Fintype I] [Fintype J] in
theorem send_yes (v : A.Face → A.All) (s : A.Face) :
    A.send v (Pi.single s.val 1) = v s := by
  rw [send_apply,sum_eq_single s]
  · simp
  · intro y _ h
    simp [show y.val ≠ s.val from fun e => h (Subtype.ext e)]
  · simp

omit [Fintype I] [Fintype J] in
theorem send_no (v : A.Face → A.All) {S : Finset J} (h : S ∉ A.sets) :
    A.send v (Pi.single S 1) = 0 := by
  rw [send_apply]
  exact sum_eq_zero fun y _ => by simp [ne_of_mem_of_not_mem y.property h]

def bareLog := A.send (fun s => ket p (A.first s))

namespace Geometry
variable {A} (G : A.Geometry)

theorem show_first (s : A.Face) :
    G.showForm (ket p (A.first s)) = simple (word G.u s.val) (A.atom (s,0)) := by
  rw [first,show_ket,G.word_eq]

theorem first_log (j : J) (s : A.Face) :
    G.logs j (ket p (A.first s)) = A.bareLog (wedge p j (Pi.single s.val 1)) := by
  apply G.show_inj
  rw [first,G.show_logs (s,0),alt,G.word_eq,termR,wedge_single]
  split
  next hj =>
    rw [up_kill _ hj,simple_zero,map_zero,map_zero]
  next hj =>
    rw [map_smul,map_smul,bareLog]
    by_cases h : insert j s.val ∈ A.sets
    · let y : A.Face := ⟨insert j s.val,h⟩
      rw [A.send_yes _ y,G.show_first,up_word _ hj,simple_smul,atom_zero,atom_zero]
      have he : y.val = insert j s.val := rfl
      rw [he,prod_insert hj,map_mul,mul_inv,div_eq_mul_inv,mul_comm _ (put (A.ℓ j))⁻¹]
    · rw [A.send_no _ h,map_zero,smul_zero,up_span _ _ _ (G.depend s _ h),simple_zero]

end Geometry

end Atlas

end Forms

end TgfqtLongProof.Polar

end

end

section

open Finset Filter Dwork
open scoped Classical
noncomputable section
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

variable [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]

namespace Atlas
variable (A : Atlas p I J)

open Box Family

omit [LinearOrder J] [Fintype J] in
theorem top_up (u : Row p I) (z : Sheet p I) (hz : level (Fintype.card I) z) :
    up u z = 0 := by
  funext S
  exact up_level hz u S (by have := card_le_univ S; omega)

omit [LinearOrder I] [Fintype I] in
theorem by_sheet {M : Type} [AddCommGroup M] [Module ℂ_[p] M]
    {F G : Sheet p J →ₗ[ℂ_[p]] M} {z : Sheet p J} (B : Finset (Finset J))
    (hz : lies B z) (h : ∀ S ∈ B, F (Pi.single S 1) = G (Pi.single S 1)) : F z = G z := by
  have hh : z = ∑ S, z S • Pi.single S (1:ℂ_[p]) := by
    funext T
    simp [Finset.sum_apply,Pi.single_apply]
  rw [hh,map_sum,map_sum]
  refine sum_congr rfl fun S _ => ?_
  by_cases hs : S ∈ B
  · rw [map_smul,map_smul,h S hs]
  · rw [hz S hs,zero_smul,map_zero,map_zero]

namespace Geometry
variable {A} (G : A.Geometry)

theorem first_perturb {z : Sheet p J} (hz : lies A.sets z) :
    G.perturb (A.bareLog z) = A.bareLog (edge p J z) := by
  apply by_sheet (F:=G.perturb.comp A.bareLog) (G:=A.bareLog.comp (edge p J)) _ hz
  intro S hs
  let s : A.Face := ⟨S,hs⟩
  rw [LinearMap.comp_apply,LinearMap.comp_apply,show A.bareLog (Pi.single S 1) =
    ket p (A.first s) from A.send_yes _ s,perturb,LinearMap.sum_apply,
    edge,up,LinearMap.sum_apply,map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [first_log,one_smul]

theorem logs_top (j : J) (s : A.Face) (u : I → ℕ) :
    G.logs j (ket p (s,u,univ)) = 0 := by
  apply G.show_inj
  have hh := word_level (G.a s) univ
  rw [card_univ] at hh
  rw [G.show_logs (s,u),alt,top_up _ _ hh,simple_zero,map_zero]

theorem perturb_top (s : A.Face) (u : I → ℕ) :
    G.perturb (ket p (s,u,univ)) = 0 := by
  rw [perturb,LinearMap.sum_apply]
  exact sum_eq_zero fun j _ => G.logs_top ..

theorem ordinary_top (s : A.Face) (u : I → ℕ) :
    G.ordinary (ket p (s,u,univ)) = 0 := by
  apply G.show_inj
  have hh := word_level (G.a s) univ
  rw [card_univ] at hh
  rw [G.show_ordinary (s,u),map_zero]
  exact sum_eq_zero fun i _ => by rw [alt,top_up _ _ hh,simple_zero]

theorem total_top (a : ℂ_[p]) (s : A.Face) (u : I → ℕ) :
    G.total a (ket p (s,u,univ)) = 0 := by
  rw [total,LinearMap.add_apply,LinearMap.smul_apply,G.ordinary_top,G.perturb_top,
    smul_zero,add_zero]

end Geometry

end Atlas

end Forms

end TgfqtLongProof.Polar

end

end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

variable [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]

namespace Atlas
variable (A : Atlas p I J)

open Box
namespace Geometry
variable {A} (G : A.Geometry)

open Family
variable {t ρ : ℝ} {k u : ℕ} (L N : ℕ)

def window : A.End := blocks fun s => (G.block L N s).q

omit [Fintype J] in
theorem window_at (s : A.Face) (v : Vec p (Pos I)) :
    G.window L N (enter p s v) = enter p s ((G.block L N s).q v) := blocks_at ..

theorem window_cost (k : ℕ) (ht : 1 ≤ t) :
    Cost (A.mass k ht) (A.mass k ht) (G.window L N) 1 := by
  apply blocks_cost zero_le_one
  intro s
  rw [G.mass_eq k L N ht s]
  exact Chart.q_cost ..

omit [Fintype J] in
theorem window_mask (y : A.Address) :
    G.window L N (ket p y) = if within (G.block L N y.1).D y.2 then ket p y else 0 := by
  rcases y with ⟨s,x⟩
  rw [← enter_ket,window_at,Chart.q,clip_ket]
  split <;> simp_all

omit [Fintype J] in
theorem window_val (v : A.All) (y : A.Address) :
    G.window L N v y = if within (G.block L N y.1).D y.2 then v y else 0 := by
  rw [on_each,Finsupp.finsetSum_apply,sum_eq_single y]
  · rw [G.window_mask,Finsupp.smul_apply,smul_eq_mul]
    split <;> simp [ket]
  · intro z _ hz
    rw [G.window_mask]
    split <;> simp [Finsupp.smul_apply,ket_ne hz]
  · intro h
    rw [Finsupp.notMem_support_iff.mp h,zero_smul];rfl

theorem gap_cost (ht : 1 ≤ t) (hk : k+L ≤ N) :
    Cost (A.mass k ht) (unitWt _) ((1:A.End)-G.window L N) (t^L)⁻¹ := by
  have ht' := zero_lt_one.trans_le ht
  refine ⟨by positivity, fun y => ?_⟩
  rcases y with ⟨s,x⟩
  rw [LinearMap.sub_apply,one_apply_eq_self,← enter_ket,G.window_at,← map_sub]
  apply enter_room
  have hh := ((G.block L N s).edge_cost ht k hk).col x
  rw [LinearMap.sub_apply,one_apply_eq_self,← G.mass_eq k L N ht s] at hh
  exact hh

omit [Fintype J] in
theorem clipped (s : A.Face) (v : Vec p (Pos I)) :
    (G.window L N * G.ordinary * G.window L N) (enter p s v) =
      enter p s ((G.block L N s).q ((G.block L N s).d v)) := by
  rw [mul_apply_eq_comp,mul_apply_eq_comp,window_at,ordinary,blocks_at,window_at]
  have he : (G.block 0 0 s).full = (G.block L N s).full := rfl
  rw [he,← mul_apply_eq_comp,← mul_apply_eq_comp,Chart.packed_all,mul_apply_eq_comp]

omit [Fintype J] in
theorem window_first (s : A.Face) :
    G.window L N (ket p (A.first s)) = ket p (A.first s) := by
  rw [window_mask]
  apply ite_eq_left
  intro i
  by_cases h : i ∈ A.axes s <;> by_cases he : ‖G.slope s i‖ = 1 <;>
    simp [h,he,first,block,Chart.D,piece,regular,invertible,singular]

end Geometry

end Atlas

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

variable [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]

namespace Atlas
variable (A : Atlas p I J)

open Box
namespace Geometry
variable {A} (G : A.Geometry)

open Family
variable {t ρ : ℝ} {k u : ℕ} (L N : ℕ)

def live (s : A.Face) := (G.block 0 0 s).live

def nodes := A.sets.filter (fun S => ∃ h : S ∈ A.sets, G.live ⟨S,h⟩)

def receive : A.All →ₗ[ℂ_[p]] Sheet p J :=
  Finsupp.linearCombination ℂ_[p] (fun y : A.Address =>
    (G.block L N y.1).read (ket p y.2) • Pi.single y.1.val 1)

def seedAt (s : A.Face) : A.All := enter p s (G.block L N s).seed
def supply := A.send (G.seedAt L N)

omit [Fintype J] in
theorem receive_at (s : A.Face) (v : Vec p (Pos I)) :
    G.receive L N (enter p s v) = (G.block L N s).read v • Pi.single s.val 1 := by
  suffices (G.receive L N).comp (enter p s) =
      (G.block L N s).read.smulRight (Pi.single s.val 1) from DFunLike.congr_fun this v
  apply test
  intro y
  rw [LinearMap.comp_apply,enter_ket,receive,ket,Finsupp.linearCombination_single,one_smul]
  rfl

omit [Fintype J] in
theorem receive_q (v : A.All) : G.receive L N (G.window L N v) = G.receive L N v := by
  suffices (G.receive L N).comp (G.window L N) = G.receive L N from DFunLike.congr_fun this v
  apply along_enter
  intro s x
  rw [LinearMap.comp_apply,window_at,receive_at,receive_at,Chart.read_clip]

omit [Fintype J] in
theorem supply_at (s : A.Face) : G.supply L N (Pi.single s.val 1) = G.seedAt L N s :=
  A.send_yes ..

omit [Fintype J] in
theorem nodes_iff (s : A.Face) : s.val ∈ G.nodes ↔ G.live s := by
  rw [nodes,mem_filter]
  exact ⟨fun ⟨_,_,h⟩ => h,fun h => ⟨s.property,s.property,h⟩⟩

omit [Fintype J] in
theorem inactive (s : A.Face) (h : ¬G.live s) : G.seedAt L N s = 0 := by
  rw [seedAt,Chart.seed,Chart.extinct (G.block L N s) h,LinearMap.zero_apply,map_zero]

omit [Fintype J] in
theorem receive_val (s : A.Face) (v : A.All) :
    G.receive L N v s.val = (G.block L N s).read (pick p s v) := by
  suffices (LinearMap.proj s.val).comp (G.receive L N) =
      (G.block L N s).read.comp (pick p s) from DFunLike.congr_fun this v
  apply along_enter
  intro t w
  rw [LinearMap.comp_apply,receive_at,LinearMap.comp_apply,pick_enter]
  by_cases h : s = t
  · subst t; simp
  · simp [h,show s.val ≠ t.val from fun e => h (Subtype.ext e)]

omit [Fintype J] in
theorem receive_away (v : A.All) {S : Finset J} (h : S ∉ A.sets) :
    G.receive L N v S = 0 := by
  suffices (LinearMap.proj S).comp (G.receive L N) = 0 from DFunLike.congr_fun this v
  apply along_enter
  intro t w
  rw [LinearMap.comp_apply,receive_at]
  simp [Ne.symm (ne_of_mem_of_not_mem t.property h)]

omit [Fintype J] in
theorem received (v : A.All) : lies G.nodes (G.receive L N v) := by
  intro S hS
  by_cases h : S ∈ A.sets
  · let s : A.Face := ⟨S,h⟩
    have hn := mt (G.nodes_iff s).mpr hS
    rw [G.receive_val _ _ s,Chart.read_def,Chart.extinct (G.block L N s) hn];rfl
  exact G.receive_away _ _ _ h

end Geometry

end Atlas

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

variable [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]

namespace Atlas
variable (A : Atlas p I J)

open Box
namespace Geometry
variable {A} (G : A.Geometry)

open Family
variable {t ρ : ℝ} {k u : ℕ} (L N : ℕ)

theorem receive_supply (z : Sheet p J) :
    G.receive L N (G.supply L N z) = mask p G.nodes z := by
  suffices (G.receive L N).comp (G.supply L N) = mask p G.nodes from DFunLike.congr_fun this z
  apply (Pi.basisFun ℂ_[p] (Finset J)).ext
  intro S
  rw [Pi.basisFun_apply,LinearMap.comp_apply]
  by_cases h : S ∈ A.sets
  · let s : A.Face := ⟨S,h⟩
    rw [G.supply_at L N s]
    by_cases hl : G.live s
    · rw [seedAt,receive_at,Chart.read_seed (G.block L N s) hl,one_smul]
      funext T
      by_cases he : T = S
      · subst T; rw [mask_def,ite_eq_left ((G.nodes_iff s).mpr hl)]
      · simp [s,mask_def,he]
    · rw [G.inactive L N s hl,map_zero]
      funext T
      by_cases he : T = S
      · subst T; rw [mask_def,ite_eq_right (mt (G.nodes_iff s).mp hl)];rfl
      · simp [mask_def,he]
  · rw [supply,A.send_no _ h,map_zero]
    funext T
    by_cases he : T = S
    · subst T;rw [mask_def,ite_eq_right (show S ∉ G.nodes from fun e => h (mem_filter.mp e).1)];rfl
    · simp [mask_def,he]

omit [Fintype J] in
theorem q_supply (z : Sheet p J) :
    G.window L N (G.supply L N z) = G.supply L N z := by
  rw [supply,send_apply,map_sum]
  exact sum_congr rfl fun s _ => by rw [map_smul,seedAt,window_at,Chart.seed_clip]

omit [Fintype J] in
theorem q_bare (z : Sheet p J) : G.window L N (A.bareLog z) = A.bareLog z := by
  rw [bareLog,send_apply,map_sum]
  exact sum_congr rfl fun s _ => by rw [map_smul,window_first]

omit [Fintype J] in
theorem d_supply (z : Sheet p J) :
    (G.window L N * G.ordinary * G.window L N) (G.supply L N z) = 0 := by
  rw [supply,send_apply,map_sum]
  refine sum_eq_zero fun s _ => ?_
  rw [map_smul,seedAt,clipped,Chart.seed_closed,map_zero,map_zero,smul_zero]

omit [Fintype J] in
theorem receive_d (v : A.All) :
    G.receive L N ((G.window L N * G.ordinary * G.window L N) v) = 0 := by
  suffices (G.receive L N).comp (G.window L N * G.ordinary * G.window L N) = 0 from
    DFunLike.congr_fun this v
  apply along_enter
  intro s x
  rw [LinearMap.comp_apply,clipped,receive_at,Chart.read_clip,Chart.read_d,zero_smul];rfl

omit [Fintype J] in
theorem proj_enter (s : A.Face) (x : Vec p (Pos I)) :
    G.supply L N (G.receive L N (enter p s x)) = enter p s ((G.block L N s).rem x) := by
  rw [receive_at,map_smul,supply_at,Chart.rank,map_smul];rfl

theorem top_supply {z : Sheet p J} (hz : lies (topSlots G.nodes (Fintype.card I)) z)
    (a : ℂ_[p]) : G.total a (G.supply L N z) = 0 := by
  rw [supply,send_apply,map_sum]
  refine sum_eq_zero fun s _ => ?_
  by_cases h : s.val ∈ topSlots G.nodes (Fintype.card I)
  · have he : A.axes s = univ := by
      apply eq_univ_of_card
      rw [axes,card_image_of_injOn (A.coord s).mono.injOn]
      exact (mem_filter.mp h).2
    rw [map_smul,seedAt,on_each (enter p s),map_sum]
    have hh (x : Pos I) (hx : x ∈ (G.block L N s).seed.support) :
        G.total a ((G.block L N s).seed x • enter p s (ket p x)) = 0 := by
      rw [map_smul,enter_ket]
      obtain ⟨u,S⟩ := x
      have hs : S = univ := ((G.block L N s).off_support _ hx).trans he
      rw [hs,total_top,smul_zero]
    rw [sum_eq_zero hh,smul_zero]
  rw [hz s.val h,zero_smul,map_zero]

end Geometry

end Atlas

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

variable [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]

namespace Atlas
variable (A : Atlas p I J)

open Box
namespace Geometry
variable {A} (G : A.Geometry)

open Family
variable {t ρ : ℝ} {k u : ℕ} (L N : ℕ)

def raised := ∀ S ∈ G.nodes, ∀ T ∈ A.sets, S ⊆ T → T ∈ G.nodes

def mild (ρ : ℝ) := ∀ s, (G.block 0 0 s).small ρ

structure Limits (u : ℕ) (t ρ : ℝ) : Prop where
  lower : 1 ≤ t
  nonneg : 0 ≤ ρ
  prod : ρ*t ≤ 1
  small : G.mild ρ
  low : L < p^u
  high : N < p^(u+2)

variable {G L N}

omit [Fintype J] in
theorem Limits.regular (h : G.Limits L N u t ρ) (s : A.Face) :
    (G.block L N s).regularAt u t := by
  refine ⟨h.low,h.high,fun i hi h' => ?_⟩
  exact (mul_le_mul_of_nonneg_right (h.small s i hi h') (zero_le_one.trans h.lower)).trans h.prod

theorem Limits.receive (h : G.Limits L N u t ρ) {v : A.All} {b : ℝ}
    (hv : Room (A.mass k h.lower) v b) : ‖G.receive L N v‖ ≤ b := by
  apply (pi_norm_le_iff_of_nonneg hv.pos).mpr
  intro S
  by_cases hs : S ∈ A.sets
  · let s : A.Face := ⟨S,hs⟩
    have hy := pick_room s hv
    rw [G.mass_eq k L N h.lower s] at hy
    rw [G.receive_val L N s]
    exact Chart.read_cost _ _ (h.regular s) hy
  rw [G.receive_away L N v hs,norm_zero]
  exact hv.pos

theorem Limits.supply (h : G.Limits L N u t ρ) (k : ℕ) (z : Sheet p J) :
    Room (A.mass k h.lower) (G.supply L N z) ‖z‖ := by
  rw [Geometry.supply,send_apply]
  refine Room.sum _ _ (norm_nonneg _) fun s _ => ?_
  have he : Room (A.mass k h.lower) (G.seedAt L N s) 1 := by
    apply enter_room
    rw [G.mass_eq k L N h.lower s]
    exact Chart.seed_cost _ _ (h.regular s)
  exact (he.smul _).mono (by rw [mul_one];exact norm_le_pi_norm z _)

theorem Limits.close (h : G.Limits L N u t ρ) (k : ℕ) (z : Sheet p J)
    (hz : ∀ s : A.Face, ¬G.live s → z s.val = 0) :
    Room (A.mass k h.lower) (G.supply L N z - A.bareLog z) (ρ*t*‖z‖) := by
  rw [Geometry.supply,bareLog,send_apply,send_apply,← Finset.sum_sub_distrib]
  have hi := mul_nonneg h.nonneg (zero_le_one.trans h.lower)
  have hn := mul_nonneg hi (norm_nonneg z)
  refine Room.sum _ _ hn fun s _ => ?_
  rw [← smul_sub]
  by_cases hl : G.live s
  · have he : Room (A.mass k h.lower) (G.seedAt L N s - ket p (A.first s)) (ρ*t) := by
      rw [seedAt,first,← enter_ket,← map_sub]
      apply enter_room
      rw [G.mass_eq k L N h.lower s]
      exact Chart.seed_close (G.block L N s) _ hl (h.small s) h.nonneg h.prod
    exact (he.smul _).mono (by rw [mul_comm];exact mul_le_mul_of_nonneg_left (norm_le_pi_norm z _) hi)
  rw [hz s hl,zero_smul]
  exact Room.zero hn

omit [Fintype J] in
theorem nodes_sub (G : A.Geometry) : G.nodes ⊆ A.sets := filter_subset ..

theorem raised.edge {z : Sheet p J} (h : G.raised) (hz : lies G.nodes z)
    (s : A.Face) (hs : ¬G.live s) : Family.edge p J z s.val = 0 := by
  rw [edge_def]
  refine sum_eq_zero fun i _ => ?_
  have hn : s.val.erase i ∉ G.nodes := fun e =>
    hs ((G.nodes_iff s).mp (h _ e _ s.property (erase_subset ..)))
  rw [hz _ hn,mul_zero,ite_self]

end Geometry

end Atlas

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

variable [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]

namespace Atlas
variable (A : Atlas p I J)

open Box
namespace Geometry
variable {A} (G : A.Geometry)

open Family
variable {t ρ : ℝ} {k u : ℕ} (L N : ℕ)

def flat : A.End := G.window L N * G.ordinary * G.window L N
def mix : A.End := G.window L N * G.perturb * G.window L N
def net (a : ℂ_[p]) : A.End := G.flat L N + a • G.mix L N

theorem sandwich (a : ℂ_[p]) : G.net L N a = G.window L N * G.total a * G.window L N := by
  apply LinearMap.ext
  intro v
  simp only [net,flat,mix,total,LinearMap.add_apply,LinearMap.smul_apply,
    mul_apply_eq_comp,map_add,map_smul]

theorem sandwich_cost {F : A.End} {b : ℝ} (ht : 1 ≤ t)
    (h : Cost (A.mass k ht) (A.mass k ht) F b) :
    Cost (A.mass k ht) (A.mass k ht) (G.window L N * F * G.window L N) b := by
  have hq := G.window_cost L N k ht
  simpa only [one_mul,mul_one] using (hq.mul h).mul hq

theorem mix_cost (k : ℕ) (ht : 1 ≤ t) :
    Cost (A.mass k ht) (A.mass k ht) (G.mix L N) t :=
  G.sandwich_cost _ _ _ (G.perturb_cost k ht)

omit [Fintype J] in
theorem supply_mask (z : Sheet p J) :
    G.supply L N (mask p G.nodes z) = G.supply L N z := by
  simp only [supply,send_apply]
  refine sum_congr rfl fun s _ => ?_
  rw [mask_def]
  split
  next => rfl
  next h => rw [G.inactive L N s (mt (G.nodes_iff s).mpr h),smul_zero,smul_zero]

variable {G L N}

theorem Limits.almost_edge (h : G.Limits L N u t ρ) (hr : G.raised) (k : ℕ)
    {z : Sheet p J} (hz : lies G.nodes z) :
    Room (A.mass k h.lower) (G.mix L N (G.supply L N z) - G.supply L N (edge p J z))
      (ρ*t^2*‖z‖) := by
  have h1 : G.mix L N (A.bareLog z) = A.bareLog (edge p J z) := by
    rw [mix,mul_apply_eq_comp,mul_apply_eq_comp,q_bare,first_perturb _ (hz.weaken G.nodes_sub),q_bare]
  have h2 := (G.mix_cost L N k h.lower).act
    (h.close k z (fun s hn => hz _ (mt (G.nodes_iff s).mp hn)))
  rw [map_sub,h1,show t*(ρ*t*‖z‖) = ρ*t^2*‖z‖ by ring] at h2
  have h3 := h.close k _ (hr.edge hz)
  rw [← sub_sub_sub_cancel_right _ _ (A.bareLog (edge p J z))]
  apply h2.sub
  apply h3.mono
  exact mul_le_mul (mul_le_mul_of_nonneg_left (le_self_pow₀ h.lower (by decide : (2:ℕ) ≠ 0)) h.nonneg)
    (edge_short p J _) (norm_nonneg _) (mul_nonneg h.nonneg (sq_nonneg _))

end Geometry

end Atlas

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

variable [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]

namespace Atlas
variable (A : Atlas p I J)

open Box
namespace Geometry
variable {A} (G : A.Geometry)

open Family
variable {t ρ : ℝ} {k u : ℕ} (L N : ℕ)

def localH (s : A.Face) := (G.block L N s).deformation.choose

def baseH : A.End := blocks (G.localH L N)

omit [Fintype J] in
theorem local_ok (s : A.Face) :
    (G.block L N s).Retract (G.localH L N s) := (G.block L N s).deformation.choose_spec

omit [Fintype J] in
theorem base_at (s : A.Face) (v : Vec p (Pos I)) :
    G.baseH L N (enter p s v) = enter p s (G.localH L N s v) := blocks_at ..

omit [Fintype J] in
theorem base_fixed :
    G.window L N * G.baseH L N = G.baseH L N ∧ G.baseH L N * G.window L N = G.baseH L N := by
  constructor <;> apply along_enter <;> intro s v <;>
    rw [mul_apply_eq_comp]
  · rw [base_at,window_at,← mul_apply_eq_comp,(G.local_ok L N s).range_h]
  · rw [window_at,base_at,← mul_apply_eq_comp,(G.local_ok L N s).source_h,base_at]

omit [Fintype J] in
theorem base_supply (z : Sheet p J) : G.baseH L N (G.supply L N z) = 0 := by
  rw [supply,send_apply,map_sum]
  exact sum_eq_zero fun s _ => by
    rw [map_smul,seedAt,base_at,(G.local_ok L N s).kill,map_zero,smul_zero]

omit [Fintype J] in
theorem basic_identity :
    G.flat L N * G.baseH L N + G.baseH L N * G.flat L N +
      (G.supply L N).comp (G.receive L N) = G.window L N := by
  apply along_enter
  intro s v
  let C := G.block L N s
  let H := G.localH L N s
  have h1 := G.local_ok L N s
  have he : (C.q * C.d) * H + H * (C.q*C.d) + C.rem = C.q := by
    rw [← mul_assoc H,h1.source_h,← C.qd.eq,mul_assoc,h1.range_h,h1.chain]
  rw [LinearMap.add_apply,LinearMap.add_apply,LinearMap.comp_apply,proj_enter,
    mul_apply_eq_comp,mul_apply_eq_comp,base_at,flat,clipped,clipped,base_at,
    window_at,← map_add,← map_add]
  exact congrArg (enter p s) (DFunLike.congr_fun he v)

variable {G L N}
theorem Limits.base_cost (h : G.Limits L N u t ρ) (k : ℕ) :
    Cost (A.mass k h.lower) (A.mass k h.lower) (G.baseH L N) ((p:ℝ)^(u+1)*t) := by
  have ht := h.lower
  apply blocks_cost (mul_nonneg (by positivity) (zero_le_one.trans ht))
  intro s
  rw [G.mass_eq _ L N _ _]
  exact (G.local_ok L N s).control _ (h.regular s)

end Geometry

end Atlas

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar.Box

variable {p : ℕ} [Fact p.Prime]

variable {X Y Z J : Type}

namespace Improve
variable {R : Type} [Ring R]

def fail (D H P : R) := 1 - D*H - H*D - P
def miss (D H P E : R) := fail D H P - E
def geom (E : R) (n : ℕ) := ∑ i ∈ range n, E^i

variable {D H P E Q : R}

theorem geom_zero (E : R) : geom E 0 = 0 := sum_range_zero _

theorem geom_next (E : R) (n : ℕ) : geom E (n+1) = 1 + geom E n * E := by
  rw [geom,geom,sum_range_succ',pow_zero,Finset.sum_mul,add_comm]
  simp only [pow_succ]

theorem geom_kill (h : E*P = 0) (he : H*P = 0) (n : ℕ) : H*geom E n*P = 0 := by
  cases n with
  | zero => rw [geom_zero,mul_zero,zero_mul]
  | succ n => rw [geom_next,mul_add,mul_one,add_mul,he,zero_add,mul_assoc,mul_assoc,h,mul_zero,mul_zero]

theorem fail_comm (hD : D*D = 0) (hP : D*P = 0) (H : R) :
    D * fail D H P - fail D H P * D = P*D := by
  unfold fail
  simp only [mul_sub,sub_mul,mul_one,one_mul,← mul_assoc,hD,hP,zero_mul]
  rw [mul_assoc H D,hD,mul_zero]
  abel

theorem miss_comm (hD : D*D = 0) (hP : D*P = 0) (H E : R) :
    D*E - E*D - P*D = miss D H P E * D - D * miss D H P E := by
  rw [miss,sub_mul,mul_sub,← fail_comm hD hP H]
  abel

theorem miss_next (hD : D*D = 0) (hP : D*P = 0) (h : E*P = 0) (he : H*P = 0)
    (n : ℕ) :
    miss D (H*geom E (n+1)) (P*geom E (n+1)) (E^(n+1)) =
      miss D H P E + miss D (H*geom E n) (P*geom E n) (E^n) * E +
      (H*geom E n)*(miss D H P E * D - D * miss D H P E) := by
  rw [← miss_comm hD hP H E,mul_sub _ _ (P*D),← mul_assoc _ P D,geom_kill h he,zero_mul,
    sub_zero,geom_next,pow_succ]
  simp only [miss,fail,sub_mul,mul_sub,add_mul,mul_add,mul_one,one_mul,← mul_assoc]
  abel

theorem compare (hQ : Q*H=H) (hH : H*Q=H) (D P : R) :
    miss D H P (Q - Q*D*Q*H - H*(Q*D*Q) - P) =
      1 - Q - (1-Q)*D*H - H*D*(1-Q) := by
  rw [mul_assoc (Q*D),hQ,← mul_assoc H,← mul_assoc H,hH]
  simp only [miss,fail,sub_mul,mul_sub,one_mul,mul_one,mul_assoc]
  abel

end Improve

end TgfqtLongProof.Polar.Box
end

section

open Finset Filter Dwork
open scoped Classical
noncomputable section
namespace TgfqtLongProof.Polar.Box

variable {p : ℕ} [Fact p.Prime]

variable {X Y Z J : Type}

theorem Cost.cross {w v u : X → PosReal} {D E : Op p X} {a b : ℝ}
    (hD : Cost v u D a) (hE : Cost w v E b) : Cost w u (D*E) (a*b) := hD.comp hE

namespace Improve
variable {D H E P Q : Op p X} {w v : X → PosReal} {a b c t η ν : ℝ}

theorem grow (hc : 1 ≤ c) (ha : 0 ≤ a) : a ≤ a*c :=
  le_mul_of_one_le_right ha hc

theorem compare_cost (hc : 1 ≤ c) (hQ : Q*H=H) (hH : H*Q=H) (hq : Cost w v (1-Q) η)
    (hd : Cost w w D c) (hd' : Cost v v D c) (hh : Cost w w H c) (hh' : Cost v v H c)
    (P : Op p X) :
    Cost w v (miss D H P (Q - Q*D*Q*H - H*(Q*D*Q) - P)) (η*c^2) := by
  rw [compare hQ hH]
  have hc' := pow_nonneg (zero_le_one.trans hc) 2
  refine ((hq.mono (grow (one_le_pow₀ hc) hq.pos)).sub ?_).sub ?_
  · simpa only [sq,mul_assoc] using (hq.cross hd).cross hh
  · simpa only [sq,mul_comm (c*c) η] using (hh'.mul hd').cross hq

theorem half_pow (h : Cost w w E t) (h2 : Cost w w (E*E) ν) (ht : 1 ≤ t)
    (hν : ν ≤ 1) (n : ℕ) : Cost w w (E^n) t := by
  induction n using Nat.twoStepInduction with
  | zero => rw [pow_zero];exact (Cost.one p w).mono ht
  | one => rw [pow_one];exact h
  | more n ih _ =>
    rw [pow_add,pow_two]
    exact (ih.mul h2).mono (mul_le_of_le_one_right h.pos hν)

theorem geom_one (h : Cost v v E 1) (n : ℕ) : Cost v v (geom E n) 1 :=
  Cost.sum _ _ zero_le_one fun i _ => by simpa only [one_pow] using h.pow i

theorem scaled_comm (h : Cost w v Q b) (hd : Cost w w D c) (hd' : Cost v v D c) :
    Cost w v (Q*D - D*Q) (b*c) :=
  (h.cross hd).sub (by rw [mul_comm];exact hd'.cross h)

end Improve

end TgfqtLongProof.Polar.Box

end

end

section

open Finset Filter Dwork
open scoped Classical
noncomputable section
namespace TgfqtLongProof.Polar.Box

variable {p : ℕ} [Fact p.Prime]

variable {X Y Z J : Type}

namespace Improve
variable {D H E P Q : Op p X} {w v : X → PosReal} {a b c t η ν : ℝ}

structure Regime (w v : X → PosReal) (D H P E : Op p X) (c η ν : ℝ) : Prop where
  d2 : D * D = 0
  dh : D * P = 0
  ep : E * P = 0
  hp : H * P = 0
  large : 1 ≤ c
  small : ν ≤ 1
  step0 : Cost v v D c
  step : Cost w w D c
  hom : Cost v v H c
  err : Cost w w E c
  err0 : Cost v v E 1
  strict : Cost w w (E*E) ν
  leakage : Cost w v (miss D H P E) (η*c^2)
  down : Cost w v (1:Op p X) 1

namespace Regime
variable (h : Regime w v D H P E c η ν)
include h

theorem geomH (n : ℕ) : Cost v v (H * geom E n) c :=
  by simpa using h.hom.mul (geom_one h.err0 n)

theorem uniform_miss (n i : ℕ) :
    Cost w v (miss D (H*geom E n) (P*geom E n) (E^n) * E^i) (η*c^5) := by
  have hh := h.leakage.pos
  have hp := h.err.pos
  have hh' : 0 ≤ η*c^5 := by
    rw [show η*c^5 = η*c^2*c^3 by ring]
    exact mul_nonneg hh (by positivity)
  induction n generalizing i with
  | zero =>
    have he : miss D (H*geom E 0) (P*geom E 0) (E^0) = 0 := by
      simp [geom_zero,miss,fail,sub_zero (G:=Op p X)]
    rw [he,zero_mul]
    exact Cost.zero hh'
  | succ n ih =>
    rw [miss_next h.d2 h.dh h.ep h.hp,add_mul,add_mul,mul_assoc _ E,← pow_succ']
    have hi := half_pow h.err h.strict h.large h.small i
    refine ((Cost.add ?_ (ih (i+1))).add ?_)
    · refine (h.leakage.cross hi).mono ?_
      rw [show η*c^5 = (η*c^2*c)*c^2 by ring]
      exact grow (one_le_pow₀ h.large) (mul_nonneg hh hp)
    · have hu := ((h.geomH n).cross (scaled_comm h.leakage h.step h.step0)).cross hi
      rwa [show c*(η*c^2*c)*c = η*c^5 by ring] at hu

theorem full_miss (n : ℕ) :
    Cost w v (miss D (H*geom E n) (P*geom E n) (E^n)) (η*c^5) := by
  simpa only [pow_zero,mul_one] using h.uniform_miss n 0

theorem correction (n : ℕ) : Cost w v (fail D (H*geom E (2*n)) (P*geom E (2*n)))
    (max (η*c^5) (ν^n)) := by
  have hp := h.down.cross (h.strict.pow n)
  rw [one_mul,one_mul,← pow_two,← pow_mul] at hp
  have hm := ((h.full_miss (2*n)).mono (le_max_left _ (ν^n))).add
    (hp.mono (le_max_right _ _))
  rw [miss,sub_add_cancel (G:=Op p X)] at hm
  exact hm

theorem closed (n : ℕ) : Cost w v (P*geom E (2*n)*D) ((max (η*c^5) (ν^n))*c) := by
  have hp : D * (P*geom E (2*n)) = 0 := by rw [← mul_assoc,h.dh,zero_mul]
  rw [← fail_comm h.d2 hp (H*geom E (2*n))]
  have hh := h.correction n
  exact Cost.sub (by rw [mul_comm _ c];exact h.step0.cross hh) (hh.cross h.step)

end Regime

end Improve

end TgfqtLongProof.Polar.Box

end

end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar.Box

variable {p : ℕ} [Fact p.Prime]

variable {X Y Z J : Type}

namespace Improve
variable {D H E P Q : Op p X} {w v : X → PosReal} {a b c t η ν : ℝ}

theorem Room_recover {x y : Vec p X} (h : Room w (x-y) a) (hy : Room w y a) : Room w x a :=
  by simpa only [sub_add_cancel] using h.add hy

theorem reduce_cost {W : Vec p X → Vec p X} (ht : 1 ≤ t) (hν : ν ≤ 1)
    (h : ∀ x b, Room w x b → Room w (E x - W x) (ν*b))
    (hm : ∀ x b, Room w x b → Room w (W x) (t*b))
    (hs : ∀ x b, Room w x b → Room w (E (W x)) (ν*(t*b))) (h₀ : 0 ≤ ν) :
    Cost w w E t ∧ Cost w w (E*E) (ν*t) := by
  have ht' := zero_le_one.trans ht
  have he : Cost w w E t := by
    refine ⟨ht',fun i => ?_⟩
    have hi := Room.basis p w i
    exact Room_recover ((h _ _ hi).mono
      (mul_le_mul_of_nonneg_right (hν.trans ht) hi.pos)) (hm _ _ hi)
  refine ⟨he,mul_nonneg h₀ ht',fun i => ?_⟩
  rw [mul_apply_eq_comp,mul_assoc]
  have hi := Room.basis p w i
  apply Room_recover _ (hs _ _ hi)
  rw [← map_sub,mul_left_comm]
  exact he.act (h _ _ hi)

theorem boundary_vanish (hq : Q*P = P) (hd : D*P = 0) (hh : H*P = 0) (hp : P*P=P) :
    (Q-D*H-H*D-P)*P = 0 := by
  rw [sub_mul (α:=Op p X),sub_mul (α:=Op p X),sub_mul (α:=Op p X),hq,mul_assoc,mul_assoc H,
    hd,hh,mul_zero,mul_zero,hp,sub_zero (G:=Op p X),sub_zero (G:=Op p X),sub_self (G:=Op p X)]

end Improve

end TgfqtLongProof.Polar.Box
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar.Box

variable {p : ℕ} [Fact p.Prime]

variable {X Y Z J : Type}

namespace Improve
variable {D H E P Q : Op p X} {w v : X → PosReal} {a b c t η ν : ℝ}

variable {F G K : Op p X} {a : ℂ_[p]}

theorem chain_tilt (ha : a ≠ 0) (hk : F*K=0) (x : Vec p X) (G H : Op p X) :
    (F + a • G) ((H + a⁻¹ • K) x) = F (H x) + a • G (H x) + G (K x) := by
  have he : F (K x) = 0 := DFunLike.congr_fun hk x
  rw [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.smul_apply,
    map_add,map_smul,map_add,map_smul,he,smul_zero,add_zero,smul_add,smul_inv_smul₀ ha,add_assoc]

theorem tilt_chain (ha : a ≠ 0) (hk : K*F=0) (x : Vec p X) (G H : Op p X) :
    (H + a⁻¹ • K) ((F + a • G) x) = H (F x) + a • H (G x) + K (G x) := by
  have he : K (F x) = 0 := DFunLike.congr_fun hk x
  rw [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.smul_apply,
    map_add,map_smul,map_add,map_smul,he,zero_add,inv_smul_smul₀ ha]

theorem error_at (ha : a ≠ 0) (hf : F*K=0) (hk : K*F=0)
    (Q G H P : Op p X) (x v z : Vec p X)
    (he : F (H x) + H (F x) + v + z + P x = Q x) :
    let d := F + a • G
    let h := H + a⁻¹ • K
    (Q - d*h - h*d - P) x - (z - K (G x)) =
      (v - G (K x)) - a • G (H x) - a • H (G x) := by
  dsimp only
  rw [LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.sub_apply,mul_apply_eq_comp,
    mul_apply_eq_comp,chain_tilt ha hf,tilt_chain ha hk,← he]
  abel

end Improve

end TgfqtLongProof.Polar.Box
end

section

open Finset Filter Dwork
open scoped Classical
noncomputable section
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

variable [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]

namespace Atlas
variable (A : Atlas p I J)

open Box
namespace Geometry
variable {A} (G : A.Geometry)

open Family Box.Improve

structure Bundle where
  raised : G.raised
  h : Act p J
  proj : Act p J
  lh : Support G.nodes h
  lp : Support G.nodes proj
  final : ∀ z, lies (topSlots G.nodes (Fintype.card I)) (proj z)
  kill : ∀ z, h (proj z) = 0
  idem : ∀ z, proj (proj z) = proj z
  basic : ∀ z, lies G.nodes z →
    mask p G.nodes (edge p J (h z)) + h (edge p J z) + proj z = z

namespace Bundle
variable {G} (B : G.Bundle) (L N : ℕ) {k u : ℕ} {t ρ : ℝ}

def fill (G : A.Geometry) (L N : ℕ) (F : Act p J) : A.End :=
  (G.supply L N).comp (F.comp (G.receive L N))

def core := fill G L N B.h
def top := fill G L N B.proj
def liftH (a : ℂ_[p]) : A.End := G.baseH L N + a⁻¹ • B.core L N

def err (a : ℂ_[p]) :=
  G.window L N - G.net L N a * B.liftH L N a - B.liftH L N a * G.net L N a - B.top L N

theorem core_at (v : A.All) :
    B.core L N v = G.supply L N (B.h (G.receive L N v)) := rfl

theorem top_at (v : A.All) :
    B.top L N v = G.supply L N (B.proj (G.receive L N v)) := rfl

theorem core_flat : G.flat L N * B.core L N = 0 ∧ B.core L N * G.flat L N = 0 := by
  constructor <;> apply LinearMap.ext <;> intro x <;> rw [mul_apply_eq_comp,core_at,flat]
  · rw [G.d_supply];rfl
  · rw [G.receive_d,map_zero,map_zero];rfl

theorem core_fixed : G.window L N * B.core L N = B.core L N ∧
    B.core L N * G.window L N = B.core L N := by
  constructor <;> apply LinearMap.ext <;> intro v <;> rw [mul_apply_eq_comp,core_at]
  · rw [G.q_supply]
  · rw [G.receive_q];rfl

theorem lift_fixed (a : ℂ_[p]) :
    G.window L N * B.liftH L N a = B.liftH L N a ∧ B.liftH L N a * G.window L N = B.liftH L N a := by
  constructor
  · rw [liftH,mul_add,mul_smul_comm,(G.base_fixed L N).1,(B.core_fixed L N).1]
  · rw [liftH,add_mul,smul_mul_assoc,(G.base_fixed L N).2,(B.core_fixed L N).2]

theorem top_fixed : G.window L N * B.top L N = B.top L N := by
  apply LinearMap.ext
  intro v
  rw [mul_apply_eq_comp,top_at,G.q_supply]

theorem top_closed (a : ℂ_[p]) : G.total a * B.top L N = 0 := by
  apply LinearMap.ext
  intro v
  rw [mul_apply_eq_comp,top_at,G.top_supply _ _ (B.final _)];rfl

theorem top_id : B.top L N * B.top L N = B.top L N := by
  apply LinearMap.ext
  intro v
  rw [mul_apply_eq_comp,top_at,top_at,receive_supply,B.lp.fromA,B.idem]

theorem lift_top (a : ℂ_[p]) : B.liftH L N a * B.top L N = 0 := by
  apply LinearMap.ext
  intro v
  rw [mul_apply_eq_comp,liftH,LinearMap.add_apply,LinearMap.smul_apply,core_at,top_at,
    receive_supply,B.lh.fromA,B.kill,map_zero,smul_zero,base_supply,add_zero];rfl

theorem err_top (a : ℂ_[p]) : B.err L N a * B.top L N = 0 := by
  apply boundary_vanish (B.top_fixed L N) _ (B.lift_top L N a) (B.top_id L N)
  rw [sandwich,mul_assoc,B.top_fixed,mul_assoc,B.top_closed,mul_zero]

end Bundle

end Geometry

end Atlas

end Forms

end TgfqtLongProof.Polar

end

end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

variable [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]

namespace Atlas
variable (A : Atlas p I J)

open Box
namespace Geometry
variable {A} (G : A.Geometry)

open Family Box.Improve

namespace Bundle
variable {G} (B : G.Bundle) (L N : ℕ) {k u : ℕ} {t ρ : ℝ}

def target (v : A.All) :=
  G.supply L N (edge p J (B.h (G.receive L N v)))

def residual (v : A.All) :=
  B.h (edge p J (G.receive L N v)) - B.h (G.receive L N (G.mix L N v))

def secondary (v : A.All) := G.supply L N (B.residual L N v)

theorem residual_active (v : A.All) : lies G.nodes (B.residual L N v) :=
  (B.lh.intoA _).sub (B.lh.intoA _)

theorem zero_order (x : A.All) :
    G.flat L N (G.baseH L N x) + G.baseH L N (G.flat L N x) + B.target L N x +
      G.supply L N (B.h (edge p J (G.receive L N x))) + B.top L N x = G.window L N x := by
  have hh := congrArg (G.supply L N) (B.basic _ (G.received L N x))
  rw [map_add,map_add,G.supply_mask] at hh
  rw [target,top_at,add_assoc,add_assoc,← add_assoc _ (G.supply L N (B.h _)) _,hh]
  exact DFunLike.congr_fun (G.basic_identity L N) x

theorem err_formula {a : ℂ_[p]} (ha : a ≠ 0) (v : A.All) :
    B.err L N a v - B.secondary L N v =
      (B.target L N v - G.mix L N (B.core L N v)) - a • G.mix L N (G.baseH L N v) -
        a • G.baseH L N (G.mix L N v) := by
  rw [secondary,residual,map_sub]
  exact error_at ha (B.core_flat L N).1 (B.core_flat L N).2 _ _ _ _ _ _ _ (B.zero_order L N v)

variable {L N} {b : ℝ} {v : A.All}
theorem secondary_bound (h : G.Limits L N u t ρ)
    (hv : Room (A.mass k h.lower) v b) : ‖B.residual L N v‖ ≤ t*b := by
  apply (sheet_sub _ _).trans
  have hh := (G.mix_cost L N k h.lower).act hv
  exact max_le ((B.lh.norm _).trans ((edge_short p J _).trans
    ((h.receive hv).trans (le_mul_of_one_le_left hv.pos h.lower))))
    ((B.lh.norm _).trans (h.receive hh))

theorem secondary_small (h : G.Limits L N u t ρ) {z : Sheet p J} (hz : lies G.nodes z) :
    Room (A.mass k h.lower) (B.secondary L N (G.supply L N z)) (ρ*t^2*‖z‖) := by
  have ht := h.almost_edge B.raised k hz
  apply (h.supply k _).mono
  rw [residual,receive_supply,hz.eq,← B.lh.fromA (edge p J z),← map_sub]
  have he := h.receive ht
  rw [map_sub,receive_supply,norm_sub_rev] at he
  exact le_trans (B.lh.norm _) he

end Bundle

end Geometry

end Atlas

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

variable [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]

namespace Atlas
variable (A : Atlas p I J)

open Box
namespace Geometry
variable {A} (G : A.Geometry)

open Family Box.Improve

namespace Bundle
variable {G} (B : G.Bundle) (L N : ℕ) {k u : ℕ} {t ρ : ℝ}

variable {L N} {a : ℂ_[p]} {b : ℝ} {v : A.All}

theorem err_near (h : G.Limits L N u t ρ) (ha : a ≠ 0)
    (hc : ‖a‖ * (p:ℝ)^(u+1) ≤ ρ)
    (hv : Room (A.mass k h.lower) v b) :
    Room (A.mass k h.lower) (B.err L N a v - B.secondary L N v) (ρ*t^2*b) := by
  rw [B.err_formula L N ha]
  have hh := G.mix_cost L N k h.lower
  have hb := h.base_cost k
  have hi := mul_nonneg h.nonneg (sq_nonneg t)
  have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sq_nonneg t)) hv.pos
  refine (Room.sub (Room.sub ?_ ?_) ?_)
  · rw [target,core_at,← neg_sub]
    exact ((h.almost_edge B.raised k (B.lh.intoA _)).neg).mono
      (mul_le_mul_of_nonneg_left ((B.lh.norm _).trans (h.receive hv)) hi)
  · apply ((hh.act (hb.act hv)).smul _).mono
    exact le_trans (le_of_eq (by ring)) he
  · apply ((hb.act (hh.act hv)).smul _).mono
    exact le_trans (le_of_eq (by ring)) he

theorem err_seed (h : G.Limits L N u t ρ) (ha : a ≠ 0)
    (hc : ‖a‖ * (p:ℝ)^(u+1) ≤ ρ) (k : ℕ) {z : Sheet p J} (hz : lies G.nodes z) :
    Room (A.mass k h.lower) (B.err L N a (G.supply L N z)) (ρ*t^2*‖z‖) :=
  Room_recover (B.err_near h ha hc (h.supply k z)) (B.secondary_small h hz)

theorem err_power (h : G.Limits L N u t ρ) (ha : a ≠ 0)
    (hc : ‖a‖ * (p:ℝ)^(u+1) ≤ ρ) (k : ℕ) (hν : ρ*t^3 ≤ 1) :
    Cost (A.mass k h.lower) (A.mass k h.lower) (B.err L N a) t ∧
      Cost (A.mass k h.lower) (A.mass k h.lower) (B.err L N a * B.err L N a) (ρ*t^3) := by
  have hi := mul_nonneg h.nonneg (sq_nonneg t)
  have h2 : ρ*t^2 ≤ 1 := by
    rw [pow_succ,← mul_assoc] at hν
    exact (grow h.lower hi).trans hν
  rw [pow_succ,← mul_assoc]
  refine reduce_cost (W:=B.secondary L N) h.lower h2 (fun _ _ => B.err_near h ha hc)
    (fun x _ hx => (h.supply k _).mono (B.secondary_bound h hx)) ?_ hi
  intro x b hx
  exact (B.err_seed h ha hc k (B.residual_active L N x)).mono
    (mul_le_mul_of_nonneg_left (B.secondary_bound h hx) hi)

theorem err_unit (h : G.Limits L N u t ρ) (ha : a ≠ 0)
    (hc : ‖a‖ * (p:ℝ)^(u+1) ≤ ρ) :
    Cost (unitWt _) (unitWt _) (B.err L N a) 1 := by
  have hr := (grow h.lower h.nonneg).trans h.prod
  have he : G.Limits L N u 1 ρ :=
    ⟨le_rfl,h.nonneg,by simpa using hr,h.small,h.low,h.high⟩
  have hh := (B.err_power he ha hc 0 (by simpa using hr)).1
  rw [mass_one] at hh
  exact hh

theorem filled_cost (h : G.Limits L N u t ρ) (k : ℕ) (F : Act p J) (hF : short F) :
    Cost (A.mass k h.lower) (A.mass k h.lower) (fill G L N F) 1 := by
  refine ⟨zero_le_one,fun x => ?_⟩
  rw [one_mul,fill,LinearMap.comp_apply,LinearMap.comp_apply]
  exact (h.supply k _).mono ((hF _).trans (h.receive (Room.basis ..)))

theorem h_cost (h : G.Limits L N u t ρ) (k : ℕ) {c : ℝ}
    (ha : ‖a⁻¹‖ ≤ c) (hc : (p:ℝ)^(u+1)*t ≤ c) :
    Cost (A.mass k h.lower) (A.mass k h.lower) (B.liftH L N a) c :=
  ((h.base_cost k).mono hc).add (((filled_cost h k B.h B.lh.norm).smul a⁻¹).mono
    (by rw [mul_one];exact ha))

theorem h_unit (h : G.Limits L N u t ρ) {c : ℝ} (ha : ‖a⁻¹‖ ≤ c)
    (hc : (p:ℝ)^(u+1)*t ≤ c) : Cost (unitWt _) (unitWt _) (B.liftH L N a) c := by
  have hr := (grow h.lower h.nonneg).trans h.prod
  have he : G.Limits L N u 1 ρ :=
    ⟨le_rfl,h.nonneg,by simpa using hr,h.small,h.low,h.high⟩
  have hh := B.h_cost he 0 ha ((mul_le_mul_of_nonneg_left h.lower (by positivity)).trans hc)
  rw [mass_one] at hh
  exact hh

theorem regime (h : G.Limits L N u t ρ) (k : ℕ) (hk : k+L ≤ N)
    (ha : a ≠ 0) (ha' : ‖a‖ * (p:ℝ)^(u+1) ≤ ρ) (hν : ρ*t^3 ≤ 1)
    {c : ℝ} (hi : ‖a⁻¹‖ ≤ c) (hc : (p:ℝ)^(u+1)*t ≤ c) :
    Regime (A.mass k h.lower) (unitWt _) (G.total a) (B.liftH L N a)
      (B.top L N) (B.err L N a) c (t^L)⁻¹ (ρ*t^3) := by
  have hp : (1:ℝ) ≤ (p:ℝ)^(u+1) := one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have ht := ((le_mul_of_one_le_left (zero_le_one.trans h.lower) hp).trans hc)
  have hr := (grow h.lower h.nonneg).trans h.prod
  have h0 := ((grow hp (norm_nonneg _)).trans ha').trans hr
  have h1 := h.lower.trans ht
  have hd := (G.total_cost h0 k h.lower).mono ht
  have hd' := (G.total_unit h0).mono h1
  have hy := B.h_unit h hi hc
  have he := B.err_power h ha ha' k hν
  refine ⟨G.total_square _,B.top_closed ..,B.err_top ..,B.lift_top ..,h1,hν,
    hd',hd,hy,he.1.mono ht,B.err_unit h ha ha',he.2,?_,?_⟩
  · rw [err,sandwich]
    have hq := B.lift_fixed L N a
    exact compare_cost h1 hq.1 hq.2 (G.gap_cost L N h.lower hk) hd hd' (B.h_cost h k hi hc) hy _
  · refine ⟨zero_le_one,fun x => ?_⟩
    rw [one_apply_eq_self,one_mul]
    exact (Room.basis p (unitWt _) x).mono (one_le_pow₀ h.lower)

end Bundle

end Geometry

end Atlas

end Forms

end TgfqtLongProof.Polar
end

section

open Finset Filter Dwork
open scoped Classical
noncomputable section
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

variable [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]

namespace Atlas
variable (A : Atlas p I J)

open Box
namespace Geometry
variable {A} (G : A.Geometry)

open Family Box.Improve

structure Solution (L N k : ℕ) {t : ℝ} (ht : 1 ≤ t) (a : ℂ_[p]) (c : ℝ) where
  H : A.End
  P : A.All →ₗ[ℂ_[p]] Sheet p J
  range_h : ∀ x, G.window L N (H x) = H x
  top : ∀ x, lies (topSlots G.nodes (Fintype.card I)) (P x)
  hc : Cost (unitWt _) (unitWt _) H c
  pc : ∀ {x b}, Room (unitWt _) x b → ‖P x‖ ≤ b
  hom : ∀ {x b}, Room (A.mass k ht) x b →
    Room (unitWt _) (x - G.total a (H x) - H (G.total a x) - G.supply L N (P x))
      ((t^L)⁻¹*c^6*b)
  endc : ∀ {x b}, Room (A.mass k ht) x b →
    ‖P (G.total a x)‖ ≤ (t^L)⁻¹*c^6*b

namespace Bundle
variable {G} (B : G.Bundle) {L N : ℕ} {k u : ℕ} {t ρ : ℝ} {a : ℂ_[p]}

theorem top_read (v : A.All) (L N : ℕ) :
    G.receive L N (B.top L N v) = B.proj (G.receive L N v) := by
  rw [top_at,receive_supply,(B.lp.intoA _).eq]

include B in
theorem solve (h : G.Limits L N u t ρ) (k : ℕ) (hk : k+L ≤ N)
    (ha : a ≠ 0) (ha' : ‖a‖ * (p:ℝ)^(u+1) ≤ ρ) (hν : ρ*t^3 < 1)
    {c : ℝ} (hi : ‖a⁻¹‖ ≤ c) (hc : (p:ℝ)^(u+1)*t ≤ c) :
    Nonempty (G.Solution L N k h.lower a c) := by
  have R := B.regime h k hk ha ha' hν.le hi hc
  have ht := zero_lt_one.trans_le h.lower
  have hc' := zero_lt_one.trans_le R.large
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (show 0 < (t^L)⁻¹ by positivity) hν
  let F := geom (B.err L N a) (2*n)
  let H := B.liftH L N a * F
  let P := B.proj.comp ((G.receive L N).comp F)
  have hp : (t^L)⁻¹ ≤ (t^L)⁻¹*c^5 := grow (one_le_pow₀ R.large) (by positivity)
  have hm := max_eq_left (hn.le.trans hp)
  have h1 : G.Limits L N u 1 ρ :=
    ⟨le_rfl,h.nonneg,by simpa using (grow h.lower h.nonneg).trans h.prod,h.small,h.low,h.high⟩
  have hu {x : A.All} {b : ℝ} (hx : Room (unitWt _) x b) : ‖G.receive L N x‖ ≤ b :=
    h1.receive (k:=0) (by rw [mass_one];exact hx)
  refine ⟨H,P,?_,fun x => B.final _,R.geomH (2*n),?_,?_,?_⟩
  · intro x
    change (G.window L N * (B.liftH L N a * F)) x = _
    rw [← mul_assoc,(B.lift_fixed L N a).1]
  · intro x b hx
    apply (B.lp.norm _).trans
    exact hu (( (geom_one R.err0 (2*n)).act hx).mono (by rw [one_mul]))
  · intro x b hx
    have he := R.correction n
    rw [hm] at he
    have hb : (t^L)⁻¹*c^5 ≤ (t^L)⁻¹*c^6 := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ R.large (by decide : 5 ≤ 6)) (by positivity)
    exact (he.mono hb).act hx
  · intro x b hx
    have he := R.closed n
    rw [hm,mul_assoc _ (c^5),← pow_succ] at he
    have hy := hu (he.act hx)
    change ‖G.receive L N (B.top L N (F (G.total a x)))‖ ≤ _ at hy
    rw [B.top_read] at hy
    exact hy

end Bundle

end Geometry

end Atlas

end Forms

end TgfqtLongProof.Polar

end

end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Size

def length (z : ℕ) := 2*(z+1)
def depth (p z : ℕ) := (Nat.log p (length z)).succ
def width (p z : ℕ) := p^(depth p z+2)
def add (p z : ℕ) := (width p z + 1) / 2
def start (p z : ℕ) := add p z + z
def cap (p z : ℕ) := width p z - 1
def tilt (p z : ℕ) [Fact p.Prime] := residue p (depth p z + 2)

variable (p z : ℕ) [Fact p.Prime]

theorem below : length z < p^(depth p z) := Nat.lt_pow_succ_log_self (Fact.out : p.Prime).one_lt _

theorem below_width : 4 * (length z + 1) ≤ width p z := by
  rw [width,pow_add,mul_comm]
  exact Nat.mul_le_mul (below p z)
    (by have hp := (Fact.out : p.Prime).two_le;exact Nat.pow_le_pow_left hp 2)

theorem size_ge : z + 1 ≤ width p z := by
  have := below_width p z
  unfold length at this
  omega

theorem positive : 0 < width p z := lt_of_lt_of_le (Nat.succ_pos _) (size_ge p z)

theorem bounds : start p z + length z ≤ cap p z ∧ cap p z < width p z ∧
    add p z ≤ width p z := by
  have := below_width p z
  unfold length at this
  unfold start cap add length
  omega

omit [Fact p.Prime] in
theorem upper : width p z ≤ (2*p^3)*(z+1) := by
  rw [width,depth,pow_add,pow_succ]
  calc
    _ ≤ length z * p * p^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_log_le_self _ (by unfold length;omega)))
    _ = _ := by unfold length;ring

omit [Fact p.Prime] in
theorem odd_split (ho : Odd p) : 2*add p z = width p z + 1 := by
  have h : Odd (width p z) := ho.pow
  obtain ⟨k,hk⟩ := h
  unfold add
  omega

theorem tilt_eq (ho : Odd p) : tilt p z = (add p z:ℂ_[p]) - 1/2 := by
  have hh := congrArg (Nat.cast : ℕ → ℂ_[p]) (odd_split p z ho)
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at hh
  rw [tilt,residue,← Nat.cast_pow]
  change (width p z:ℂ_[p]) / 2 = _
  linear_combination -hh/2

theorem tilt_norm (ho : Odd p) : ‖tilt p z‖ = (width p z:ℝ)⁻¹ := by
  rw [tilt,residue_norm ho,width,Nat.cast_pow]

theorem tilt_ne (ho : Odd p) : tilt p z ≠ 0 := by
  apply norm_ne_zero_iff.mp
  rw [tilt_norm p z ho]
  have := positive p z
  positivity

theorem tiny (ho : Odd p) :
    ‖tilt p z‖*(p:ℝ)^(depth p z+1) = (p:ℝ)⁻¹ := by
  have hp := (Fact.out : p.Prime).pos
  rw [tilt_norm _ _ ho,width,Nat.cast_pow,pow_succ _ (depth p z+1),mul_inv]
  field_simp

theorem factor {t : ℝ} (ht : t ≤ 2) :
    (p:ℝ)^(depth p z+1)*t ≤ 2*(width p z:ℝ) := by
  rw [width,Nat.cast_pow,mul_comm (2:ℝ)]
  apply le_trans (mul_le_mul_of_nonneg_left ht (by positivity))
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
    (Nat.le_succ _)) (by positivity)

end Size

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

variable [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]

namespace Atlas
variable (A : Atlas p I J)

open Box
namespace Geometry
variable {A} (G : A.Geometry)

open Family Box.Improve

open Topology Size

structure Window where
  t : ℝ
  ρ : ℝ
  lower : 1 < t
  upper : t ≤ 2
  hi : (p:ℝ)⁻¹ ≤ ρ
  small : G.mild ρ
  shrink : ρ*t^3 < 1

omit [Fintype J] in
theorem window_exists : Nonempty G.Window := by
  have hp := (Fact.out : p.Prime).one_lt
  let r := (p:ℝ)⁻¹
  let s := (univ : Finset (A.Face × I)).image (fun x => ‖G.slope x.1 x.2‖)
  let a := insert r (s.filter (· < 1))
  obtain ⟨ρ,hρ,hmax⟩ := exists_max_image a id (insert_nonempty ..)
  have hh : ρ < 1 := by
    rcases mem_insert.mp hρ with he|hi
    · rw [he];exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp)
    · exact (mem_filter.mp hi).2
  have hhi : r ≤ ρ := hmax _ (mem_insert_self ..)
  have hsmall : G.mild ρ := by
    intro y i _ h
    exact hmax _ (mem_insert_of_mem (mem_filter.mpr
      ⟨mem_image.mpr ⟨(y,i),mem_univ _,rfl⟩,h⟩))
  have hc : Continuous (fun t : ℝ => ρ*t^3) := by fun_prop
  have h1 : ∀ᶠ t : ℝ in 𝓝[>] (1:ℝ), ρ*t^3 < 1 :=
    (hc.continuousWithinAt.eventually (gt_mem_nhds (show ρ*(1:ℝ)^3 < 1 by simpa using hh)))
  obtain ⟨t,h2,h3⟩ := (h1.and (Ioo_mem_nhdsGT (by norm_num : (1:ℝ)<2))).exists
  exact ⟨t,ρ,h3.1,h3.2.le,hhi,hsmall,h2⟩

variable {G} (W : G.Window)

omit [Fintype J] in
theorem Window.limits (z : ℕ) :
    G.Limits (Size.length z) (Size.cap p z) (Size.depth p z) W.t W.ρ := by
  have hr := le_trans (inv_nonneg.mpr (Nat.cast_nonneg p)) W.hi
  have ht := W.lower.le
  exact ⟨ht,hr,(mul_le_mul_of_nonneg_left (le_self_pow₀ ht
    (by decide : (3:ℕ) ≠ 0)) hr).trans W.shrink.le,W.small,Size.below p z,(Size.bounds p z).2.1⟩

theorem Window.solvable (B : G.Bundle) (ho : Odd p) (z : ℕ) :
    Nonempty (G.Solution (Size.length z) (Size.cap p z) (Size.start p z) W.lower.le
      (Size.tilt p z) (2*(Size.width p z:ℝ))) := by
  apply B.solve (W.limits z) _ (Size.bounds p z).1 (Size.tilt_ne p z ho) _ W.shrink _ (Size.factor p z W.upper)
  · rw [tiny _ _ ho]
    exact W.hi
  · rw [norm_inv,tilt_norm _ _ ho,inv_inv]
    exact le_mul_of_one_le_left (by positivity) (by norm_num)

end Geometry

end Atlas

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

variable [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]

namespace Atlas
variable (A : Atlas p I J)

open Box

omit [Fintype I] in
theorem den_const (m : ℕ) : A.den (fun _ => m) = A.whole^m := by
  rw [den,multi,whole,Finset.prod_pow]

omit [Fintype I] in
theorem whole_good : Tame A.whole 1 (Fintype.card J) := by
  simpa [whole] using Tame.prod univ A.ℓ (fun _ => 1) (fun j _ => A.good j)

omit [Fintype I] in
theorem frac_const (m : ℕ) (f : Pol p I) :
    A.frac (fun _ => m) f = put f / (put A.whole)^m := by
  rw [frac,A.den_const,map_pow]

omit [Fintype I] in
theorem tame_some (f : Pol p I) : ∃ b, Tame f b f.totalDegree := by
  by_cases h : f.support.Nonempty
  · obtain ⟨u,_,hu⟩ := exists_max_image f.support (fun m => ‖f.coeff m‖) h
    refine ⟨_,norm_nonneg (f.coeff u),fun v => ?_,le_rfl⟩
    by_cases hv : v ∈ f.support
    · exact hu v hv
    rw [notMem_support_iff.mp hv,norm_zero]
    exact norm_nonneg _
  · have he : f = 0 := by
      apply MvPolynomial.ext
      intro m
      rw [notMem_support_iff.mp (show m ∉ f.support from fun hh => h ⟨_,hh⟩)]
      rfl
    subst f
    exact ⟨0,Tame.zero le_rfl⟩

theorem numerator {v : Vec p A.Cell} {f : Pol p I} {b : ℝ} (m : ℕ)
    (hb : Room (unitWt _) v b) (he : put f = (put A.whole)^m * A.join v) :
    ∀ i, ‖f.coeff i‖ ≤ b := by
  have hv : A.read (A.frac (fun _ => m) f) = v := by
    rw [A.frac_const,he,mul_div_cancel_left₀ _ (pow_ne_zero _ (Geometry.whole_ne A)),A.read_join]
  obtain ⟨c,hc⟩ := tame_some f
  have hy := (A.fractions (fun _ => m) f hc).restricted
  rw [hv] at hy
  obtain ⟨g,hg,hg'⟩ := A.clear_vec v _ hb hy
  rw [A.den_const,map_pow,← he] at hg'
  rw [← put_inj hg']
  exact hg.size

def strip : FieldOf p I →ₗ[ℂ_[p]] Pol p I :=
  ((put (p:=p) (I:=I)).toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (put_inj (p:=p) (I:=I)))).choose

omit [LinearOrder I] [Fintype I] in
theorem strip_put (f : Pol p I) : strip (put f) = f :=
  DFunLike.congr_fun
    ((put (p:=p) (I:=I)).toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (put_inj (p:=p) (I:=I)))).choose_spec f

end Atlas

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

variable [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]

namespace Atlas
variable (A : Atlas p I J)

open Box
namespace Geometry
variable {A} (G : A.Geometry)

open Family
variable {t ρ : ℝ} {k u : ℕ} (L N : ℕ)

def slice (S : Finset I) : Lin p A.Address A.Cell :=
  build fun y => G.alt y.1 y.2.2 S • ket p (A.chartCell y)

theorem display (v : A.All) (S : Finset I) :
    G.showForm v S = A.join (G.slice S v) := by
  rw [on_each G.showForm,on_each (G.slice S),Finset.sum_apply,map_sum]
  refine sum_congr rfl ?_
  rintro ⟨s,u,T⟩ _
  rw [show_ket,Pi.smul_apply,simple_at,slice,build_ket,map_smul,map_smul,A.join_ket]
  rfl

omit [Fintype J] in
theorem alt_bound (s : A.Face) (T S : Finset I) : ‖G.alt s T S‖ ≤ 1 :=
  (norm_le_pi_norm _ S).trans (norm_word _ (G.norm_a s) _)

omit [Fintype J] in
theorem slice_cost (S : Finset I) :
    Cost (unitWt _) (unitWt _) (G.slice S) 1 := by
  refine Cost.mk_build zero_le_one fun y => ?_
  exact ((Room.basis p (unitWt _) (A.chartCell y)).smul _).mono
    (by change _ * (1:ℝ) ≤ 1 * 1; rw [mul_one,mul_one];exact G.alt_bound ..)

omit [Fintype J] in
theorem inside_bounds (y : A.Address) (h : within (G.block L N y.1).D y.2) :
    (∀ j, A.pole (A.chartCell y) j ≤ N+1) ∧
      ∑ i, A.free (A.chartCell y) i ≤ Fintype.card I * L := by
  have hb (i : I) : y.2.1 i ≤ if i ∈ A.axes y.1 then N else L := by
    have he := h i
    by_cases hi : i ∈ A.axes y.1 <;> by_cases hs : i ∈ y.2.2 <;>
      by_cases hu : ‖G.slope y.1 i‖ = 1 <;>
      simp [Chart.D,block,piece,regular,invertible,singular,hi,hs,hu] at he ⊢ <;> omega
  constructor
  · intro j
    by_cases hj : j ∈ y.1.val
    · have he := hb ((A.coord y.1).place j)
      rw [ite_eq_left (A.place_mem hj)] at he
      simpa [chartCell,pole,hj] using he
    · simp [chartCell,pole,hj]
  · have hh : ∑ i, A.free (A.chartCell y) i ≤ ∑ _i : I, L := by
      apply sum_le_sum
      intro i _
      by_cases hi : i ∈ A.axes y.1
      · simp [chartCell,free,hi]
      · simpa [chartCell,free,hi] using hb i
    simpa using hh

theorem slice_support {v : A.All} (hv : G.window L N v = v) (S : Finset I)
    (x : A.Cell) (h : x ∈ (G.slice S v).support) :
    (∀ j, A.pole x j ≤ N+1) ∧ ∑ i, A.free x i ≤ Fintype.card I * L := by
  by_contra hn
  apply Finsupp.mem_support_iff.mp h
  rw [on_each,Finsupp.finsetSum_apply]
  refine sum_eq_zero fun y hy => ?_
  have hi : within (G.block L N y.1).D y.2 := by
    by_contra he
    apply Finsupp.mem_support_iff.mp hy
    rw [← hv,G.window_val,ite_eq_right he]
  have hne : A.chartCell y ≠ x := fun e => hn (e ▸ G.inside_bounds L N y hi)
  rw [slice,build_ket,Finsupp.smul_apply,Finsupp.smul_apply,ket_ne hne,smul_zero,smul_zero]

end Geometry

end Atlas

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

variable [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]

namespace Atlas
variable (A : Atlas p I J)

open Box
namespace Geometry
variable {A} (G : A.Geometry)

open Family
variable {t ρ : ℝ} {k u : ℕ} (L N : ℕ)

def clear (m : ℕ) : A.All →ₗ[ℂ_[p]] Form I (Pol p I) where
  toFun v S := strip ((put A.whole)^m * G.showForm v S)
  map_add' v w := by funext S;simp [mul_add]
  map_smul' b v := by funext S;simp

def degreeCap (I J : Type) [Fintype I] [Fintype J] (m L : ℕ) :=
  Fintype.card J * m + Fintype.card I * L

theorem clear_spec {v : A.All} {b : ℝ} {m : ℕ} (hm : N+1 ≤ m)
    (hv : G.window L N v = v) (hb : Room (unitWt _) v b) (S : Finset I) :
    Tame (G.clear m v S) b (degreeCap I J m L) ∧
      put (G.clear m v S) = (put A.whole)^m * G.showForm v S := by
  have he := (G.slice_cost S).act hb
  rw [one_mul] at he
  have hi (x) (hx : x ∈ (G.slice S v).support) :
      A.pole x ≤ (fun _ => m) ∧ ∑ i, A.free x i ≤ Fintype.card I * L := by
    have hy := G.slice_support L N hv S x hx
    exact ⟨fun j => (hy.1 j).trans hm,hy.2⟩
  obtain ⟨f,hf,hf'⟩ := A.clear_vec _ _ he hi
  rw [A.den_const,map_pow,← G.display] at hf'
  have hy : G.clear m v S = f := by
    change strip _ = f
    rw [← hf',strip_put]
  rw [hy]
  exact ⟨by simpa [degreeCap] using hf,hf'⟩

theorem numerator_bound {v : A.All} {b : ℝ} (m : ℕ) {f : Pol p I} (S : Finset I)
    (hb : Room (unitWt _) v b) (he : put f = (put A.whole)^m * G.showForm v S) :
    ∀ i, ‖f.coeff i‖ ≤ b := by
  have hh := (G.slice_cost S).act hb
  rw [one_mul] at hh
  rw [G.display] at he
  exact A.numerator m hh he

theorem supply_top {z : Sheet p J} (hz : lies (topSlots G.nodes (Fintype.card I)) z)
    {S : Finset I} (hs : S ≠ univ) :
    G.showForm (G.supply L N z) S = 0 := by
  rw [supply,send_apply,map_sum,Finset.sum_apply]
  refine sum_eq_zero fun s _ => ?_
  by_cases h : s.val ∈ topSlots G.nodes (Fintype.card I)
  · have he : (A.axes s).card = Fintype.card I := by
      rw [axes,card_image_of_injOn (A.coord s).mono.injOn]
      exact (mem_filter.mp h).2
    rw [map_smul,Pi.smul_apply,seedAt,on_each (enter p s),map_sum,Finset.sum_apply]
    apply smul_eq_zero_of_right
    refine sum_eq_zero ?_
    rintro ⟨u,T⟩ hu
    have ht : T = A.axes s := (G.block L N s).off_support _ hu
    rw [map_smul,enter_ket,show_ket,Pi.smul_apply,simple_at,word_level _ _ S
      (by rw [ht,he];exact mt (eq_univ_of_card S) hs),zero_smul,smul_zero]
  rw [hz _ h,zero_smul,map_zero];rfl

end Geometry

end Atlas

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Tame
variable {a b : ℝ} {f g : Pol p I} {n m : ℕ}

theorem mon {x : I →₀ ℕ} {c : ℂ_[p]} (hc : ‖c‖ ≤ a) (hx : Finsupp.degree x ≤ n) :
    Tame (monomial x c) a n := by
  have ha := (norm_nonneg _).trans hc
  refine ⟨ha,fun y => ?_,(totalDegree_monomial_le x c).trans hx⟩
  rw [coeff_monomial]
  split <;> simp [hc,ha]

theorem diff (hf : Tame f a n) (i : I) : Tame (pderiv i f) a n := by
  conv => arg 1; rw [f.as_sum,map_sum]
  refine Tame.tsum _ _ hf.pos fun x hx => ?_
  rw [pderiv_monomial]
  refine mon ?_ ((Finsupp.degree_mono tsub_le_self).trans (hf.order hx))
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (norm_natCast_padicComplex_le_one ..)).trans (hf.size _)

theorem scale (hf : Tame f a n) {z : ℂ_[p]} (hz : ‖z‖ ≤ 1) : Tame (z • f) a n :=
  (hf.smul _).mono (mul_le_of_le_one_left hf.pos hz) le_rfl

theorem neg (hf : Tame f a n) : Tame (-f) a n := by
  simpa using hf.scale (show ‖(-1:ℂ_[p])‖ ≤ 1 by simp)

theorem sub (hf : Tame f a n) (hg : Tame g a n) : Tame (f-g) a n := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem leftmul (hf : Tame f 1 n) (hg : Tame g a m) : Tame (f*g) a (n+m) := by
  simpa only [one_mul] using hf.mul hg

end Tame

end Forms

end TgfqtLongProof.Polar
end

section

open Finset Filter Dwork
open scoped Classical
noncomputable section
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

abbrev Slab (p : ℕ) [Fact p.Prime] (I : Type) := ℕ → Pol p I

namespace Slab
variable {f g : Slab p I} {b c : ℝ} {m n r d : ℕ}

abbrev Act (p : ℕ) [Fact p.Prime] (I : Type) := Module.End ℂ_[p] (Slab p I)

def Trunc (f : Slab p I) (n : ℕ) : Prop := ∀ j, n < j → f j = 0

structure Good (f : Slab p I) (b : ℝ) (n d : ℕ) : Prop where
  trunc : Trunc f n
  tame : ∀ j, Tame (f j) b d

def place (n : ℕ) : Pol p I →ₗ[ℂ_[p]] Slab p I where
  toFun a j := if j = n then a else 0
  map_add' x y := by funext j;by_cases he : j = n <;> simp [he]
  map_smul' t x := by funext j;by_cases he : j = n <;> simp [he]

theorem place_at (n : ℕ) (a : Pol p I) (j : ℕ) :
    place n a j = if j = n then a else 0 := rfl

theorem place_sum (f : Slab p I) (hf : Trunc f n) :
    f = ∑ i ∈ Finset.range (n+1), place i (f i) := by
  funext j
  by_cases hj : j ≤ n
  · simp [Finset.sum_apply,place_at,hj]
  · simp [Finset.sum_apply,place_at,hj,hf j (lt_of_not_ge hj)]

theorem Trunc.mono (hf : Trunc f n) (h : n ≤ m) : Trunc f m :=
  fun j hj => hf j (h.trans_lt hj)

theorem Trunc.place (n : ℕ) (a : Pol p I) : Trunc (Slab.place n a) n :=
  fun _ hj => ite_eq_right (ne_of_gt hj)

namespace Good

theorem pos (hf : Good f b n d) : 0 ≤ b := (hf.tame 0).pos
theorem mono (hf : Good f b n d) (hb : b ≤ c) (hn : n ≤ m) (hd : d ≤ r) :
    Good f c m r := ⟨hf.trunc.mono hn,fun j => (hf.tame j).mono hb hd⟩

theorem zero (hb : 0 ≤ b) : Good (0:Slab p I) b n d :=
  ⟨fun _ _ => rfl,fun _ => Tame.zero hb⟩

theorem place (n : ℕ) {a : Pol p I} (ha : Tame a b d) : Good (Slab.place n a) b n d := by
  refine ⟨Trunc.place n a,fun j => ?_⟩
  rw [place_at]
  split
  next => exact ha
  next => exact Tame.zero ha.pos

theorem sub (hf : Good f b n d) (hg : Good g b n d) : Good (f-g) b n d :=
  ⟨fun j hj => by rw [Pi.sub_apply,hf.trunc _ hj,hg.trunc _ hj,sub_self],
    fun j => (hf.tame j).sub (hg.tame j)⟩

theorem smul (hf : Good f b n d) (a : ℂ_[p]) : Good (a • f) (‖a‖*b) n d :=
  ⟨fun j hj => by rw [Pi.smul_apply,hf.trunc _ hj,smul_zero],fun j => (hf.tame j).smul a⟩

theorem scale (hf : Good f b n d) {a : ℂ_[p]} (ha : ‖a‖ ≤ 1) : Good (a • f) b n d :=
  (hf.smul a).mono (mul_le_of_le_one_left hf.pos ha) le_rfl le_rfl

theorem sum (s : Finset J) (u : J → Slab p I) (hb : 0 ≤ b)
    (h : ∀ j ∈ s, Good (u j) b n d) : Good (∑ j ∈ s, u j) b n d := by
  refine ⟨fun i hi => ?_,fun i => ?_⟩ <;> rw [Finset.sum_apply]
  · exact sum_eq_zero fun j hj => (h j hj).trunc i hi
  · exact Tame.tsum _ _ hb fun j hj => (h j hj).tame i

end Good

end Slab

end Forms

end TgfqtLongProof.Polar

end

end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Slab
variable {f g : Slab p I} {b c : ℝ} {m n r d : ℕ}

variable (D : Pol p I)

def ahead : Slab.Act p I where
  toFun f j := if j = 0 then 0 else dworkGamma p • (D * f (j-1))
  map_add' f g := by funext j;by_cases h : j = 0 <;>simp [h,mul_add,smul_add]
  map_smul' a f := by funext j;by_cases h : j = 0 <;>simp [h,smul_comm a]

def half (p j : ℕ) [Fact p.Prime] : ℂ_[p] := (j:ℂ_[p]) + 1/2

def vertical : Slab.Act p I where
  toFun f j := half p j • f j + ahead D f j
  map_add' f g := by funext j;simp [smul_add,add_add_add_comm]
  map_smul' a f := by funext j;simp [smul_add,smul_comm a]

def horizontal (g : ℂ_[p]) (i : I) : Slab.Act p I where
  toFun f j := pderiv i (f j) + (dworkGamma p * g) • f j + ahead (pderiv i D) f j
  map_add' f g := by funext j;simp only [Pi.add_apply,map_add,smul_add];abel
  map_smul' a f := by
    funext j
    simp only [Pi.smul_apply,(pderiv i).map_smul,map_smul,RingHom.id_apply,smul_add]
    rw [smul_comm a]

theorem ahead_at (f : Slab p I) (j : ℕ) :
    ahead D f j = if j = 0 then 0 else dworkGamma p • (D * f (j-1)) := rfl

theorem vertical_at (f : Slab p I) (j : ℕ) :
    vertical D f j = half p j • f j + ahead D f j := rfl

theorem horizontal_at (g : ℂ_[p]) (i : I) (f : Slab p I) (j : ℕ) :
    horizontal D g i f j = pderiv i (f j) + (dworkGamma p*g) • f j + ahead (pderiv i D) f j := rfl

theorem ahead_place (f : Pol p I) (j : ℕ) :
    ahead D (place j f) = place (j+1) (dworkGamma p • (D*f)) := by
  funext k
  cases k with
  | zero => simp [ahead_at,place_at]
  | succ k => by_cases h : k = j <;> simp [ahead_at,place_at,h]

theorem vertical_place (f : Pol p I) (j : ℕ) :
    vertical D (place j f) = place j (half p j • f) + place (j+1) (dworkGamma p • (D*f)) := by
  funext k
  rw [vertical_at,ahead_place,Pi.add_apply]
  by_cases h : k = j <;> simp [place_at,h]

theorem horizontal_place (g : ℂ_[p]) (i : I) (f : Pol p I) (j : ℕ) :
    horizontal D g i (place j f) =
      place j (pderiv i f + (dworkGamma p * g) • f) +
      place (j+1) (dworkGamma p • (pderiv i D * f)) := by
  funext k
  rw [horizontal_at,ahead_place,Pi.add_apply]
  by_cases h : k = j <;> simp [place_at,h]

theorem ahead_good {D : Pol p I} (hD : Tame D 1 r) (hf : Good f b n d) :
    Good (ahead D f) b (n+1) (r+d) := by
  constructor
  · intro j hj
    simp [ahead_at,hf.trunc _ (show n < j-1 by omega)]
  · intro j
    rw [ahead_at]
    split
    next => exact Tame.zero hf.pos
    next => exact (hD.leftmul (hf.tame _)).scale (Box.gamma_le p)

end Slab

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Slab
variable {f g : Slab p I} {b c : ℝ} {m n r d : ℕ}

theorem norm_half (ho : Odd p) (j : ℕ) : ‖half p j‖ ≤ 1 := by
  rw [half]
  refine (IsUltrametricDist.norm_add_le_max ..).trans
    (max_le (norm_natCast_padicComplex_le_one ..) ?_)
  rw [norm_div,norm_one,norm_two ho,div_one]

theorem vertical_good (ho : Odd p) {D : Pol p I} (hD : Tame D 1 r) (hf : Good f b n d) :
    Good (vertical D f) b (n+1) (r+d) := by
  have hh := ahead_good hD hf
  refine ⟨fun j hj => ?_,fun j => ?_⟩
  · rw [vertical_at,hh.trunc _ hj,hf.trunc _ (by omega),smul_zero,add_zero]
  · rw [vertical_at]
    exact (((hf.tame j).scale (norm_half ho _)).mono le_rfl (Nat.le_add_left ..)).add (hh.tame j)

theorem horizontal_good {D : Pol p I} (hD : Tame D 1 r) {g : ℂ_[p]} (hg : ‖g‖ ≤ 1)
    (i : I) (hf : Good f b n d) : Good (horizontal D g i f) b (n+1) (r+d) := by
  have hh := ahead_good (hD.diff i) hf
  refine ⟨fun j hj => ?_,fun j => ?_⟩
  · rw [horizontal_at,hh.trunc _ hj,hf.trunc _ (by omega),map_zero,smul_zero,add_zero,add_zero]
  · rw [horizontal_at]
    exact ((((hf.tame j).diff i).add ((hf.tame j).scale (Box.unit_scale hg))).mono
      le_rfl (Nat.le_add_left ..)).add (hh.tame j)

variable (D : Pol p I)

def accum (m : ℕ) : Slab p I →ₗ[ℂ_[p]] Pol p I where
  toFun f := ∑ j ∈ range (m+1), rise p j • (D^(m-j) * f j)
  map_add' f g := by simp [mul_add,smul_add,Finset.sum_add_distrib]
  map_smul' t f := by simp [smul_sum,smul_comm t]

theorem accum_at (m : ℕ) (f : Slab p I) :
    accum D m f = ∑ j ∈ range (m+1), rise p j • (D^(m-j) * f j) := rfl

theorem accum_place (f : Pol p I) (h : n ≤ m) :
    accum D m (place n f) = rise p n • (D^(m-n) * f) := by
  rw [accum_at,sum_eq_single_of_mem n (mem_range.mpr (by omega))]
  · simp [place_at]
  · exact fun j _ hj => by simp [place_at,hj]

theorem accum_zero (f : Slab p I) : accum D 0 f = f 0 := by
  simp [accum_at,rise_start]

theorem accum_succ (m : ℕ) (f : Slab p I) :
    accum D (m+1) f = D * accum D m f + rise p (m+1) • f (m+1) := by
  rw [accum_at,sum_range_succ,accum_at,Finset.mul_sum,Nat.sub_self,pow_zero,one_mul]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have hh := mem_range.mp hj
  rw [show m+1-j=m-j+1 by omega,pow_succ',mul_assoc,mul_smul_comm]

theorem accum_good {D : Pol p I} (hD : Tame D 1 r) (hf : Good f b n d)
    (ho : Odd p) {l : ℕ} (hm : 2*m < p^l) :
    Tame (accum D m f) ((p:ℝ)^l*b) (r*m+d) := by
  rw [accum_at]
  refine Tame.tsum _ _ (mul_nonneg (by positivity) hf.pos) fun j hj => ?_
  have hh := mem_range.mp hj
  apply (((hD.pow _).leftmul (hf.tame j)).smul _).mono
  · exact mul_le_mul_of_nonneg_right (rise_norm ho (k:=j) (by omega : 2*j < p^l)).1 hf.pos
  · exact Nat.add_le_add_right (Nat.mul_le_mul_left r (Nat.sub_le ..)) _

end Slab

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Slab
variable {f g : Slab p I} {b c : ℝ} {m n r d : ℕ}

variable (D : Pol p I)

theorem rise_half (p j : ℕ) [Fact p.Prime] :
    dworkGamma p * rise p (j+1) = -(half p j * rise p j) := by
  rw [rise_step,neg_mul];rfl

theorem half_ne (p j : ℕ) [Fact p.Prime] : half p j ≠ 0 := by
  have h := mul_ne_zero (gamma_nz p) (rise_ne p (j+1))
  rw [rise_half,neg_ne_zero] at h
  exact left_ne_zero_of_mul h

theorem accum_vertical (m : ℕ) (f : Slab p I) :
    accum D m (vertical D f) = (half p m * rise p m) • f m := by
  induction m with
  | zero => simp [accum_zero,vertical_at,ahead_at,rise_start]
  | succ m ih =>
    rw [accum_succ,ih,vertical_at,ahead_at,ite_eq_right (Nat.succ_ne_zero _),
      Nat.add_sub_cancel,smul_add,smul_smul,smul_smul,mul_comm (rise p (m+1)) (dworkGamma p),
      rise_half,neg_smul,mul_smul_comm,mul_comm (rise p (m+1)) (half p _)]
    abel

def invert (m : ℕ) : Slab.Act p I where
  toFun f j := if j < m then (half p j * rise p j)⁻¹ • accum D j f else 0
  map_add' f g := by funext j;by_cases h : j < m <;>simp [h,smul_add]
  map_smul' a f := by funext j;by_cases h : j < m <;>simp [h,smul_comm a]

theorem invert_at (f : Slab p I) (m j : ℕ) :
    invert D m f j = if j < m then (half p j * rise p j)⁻¹ • accum D j f else 0 := rfl

theorem invert_left (hf : Trunc f n) (h : n < m) :
    invert D m (vertical D f) = f := by
  funext j
  rw [invert_at]
  split
  next => rw [accum_vertical,inv_smul_smul₀ (mul_ne_zero (half_ne _ _) (rise_ne _ _))]
  next => rw [hf _ (by omega)]

theorem invert_cancel (f : Slab p I) {j : ℕ} (h : j < m) :
    dworkGamma p • (D * invert D m f j) =
      -(rise p (j+1))⁻¹ • (D * accum D j f) := by
  have he : dworkGamma p * (half p j * rise p j)⁻¹ = -(rise p (j+1))⁻¹ := by
    have hn := gamma_nz p
    have hr := rise_ne p (j+1)
    rw [← neg_eq_iff_eq_neg.mpr (rise_half p j),inv_neg,mul_inv, mul_neg,← mul_assoc,
      mul_inv_cancel₀ hn,one_mul]
  rw [invert_at,ite_eq_left h,mul_smul_comm,smul_smul,he]

theorem invert_right_at (f : Slab p I) {j : ℕ} (h : j < m) :
    vertical D (invert D m f) j = f j := by
  have he : half p j * (half p j * rise p j)⁻¹ = (rise p j)⁻¹ := by
    rw [mul_inv,← mul_assoc,mul_inv_cancel₀ (half_ne _ _),one_mul]
  rw [vertical_at,invert_at,ite_eq_left h,smul_smul,he,ahead_at]
  cases j with
  | zero => simp [rise_start,accum_zero]
  | succ j =>
    rw [ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel,invert_cancel D f (by omega),
      accum_succ,smul_add,inv_smul_smul₀ (rise_ne _ _),neg_smul]
    abel

theorem invert_right (hf : Trunc f m) :
    f - vertical D (invert D m f) = place m ((rise p m)⁻¹ • accum D m f) := by
  funext j
  rw [Pi.sub_apply,place_at]
  rcases lt_trichotomy j m with h|h|h
  · rw [ite_eq_right h.ne,invert_right_at D f h,sub_self]
  · subst j
    rw [ite_eq_left rfl,vertical_at,invert_at,ite_eq_right (lt_irrefl _),smul_zero,zero_add,ahead_at]
    cases m with
    | zero => simp [accum_zero,rise_start]
    | succ m =>
      rw [ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel,invert_cancel D f (by omega),
        accum_succ,smul_add,inv_smul_smul₀ (rise_ne _ _),neg_smul]
      abel
  · rw [ite_eq_right (ne_of_gt h),hf _ h,vertical_at,invert_at,ite_eq_right (not_lt_of_ge h.le),
      ahead_at,ite_eq_right (by omega),invert_at,ite_eq_right (by omega)]
    simp

theorem gamma_inv (p : ℕ) [Fact p.Prime] : ‖(dworkGamma p)⁻¹‖ ≤ (p:ℝ) := by
  simpa [ladder] using inv_ladder (p:=p) (n:=1) (u:=1) (by rw [pow_one];exact
    (Fact.out : p.Prime).one_lt)

theorem inv_bound (ho : Odd p) {j l : ℕ} (h : 2*(j+1)<p^l) :
    ‖(half p j * rise p j)⁻¹‖ ≤ (p:ℝ)*(p:ℝ)^l := by
  rw [← neg_eq_iff_eq_neg.mpr (rise_half p j),inv_neg,norm_neg,mul_inv,norm_mul]
  exact mul_le_mul (gamma_inv _) (rise_norm ho h).2 (norm_nonneg _) (by positivity)

theorem invert_good {D : Pol p I} (hD : Tame D 1 r) (ho : Odd p) {l : ℕ} (h : 2*m < p^l)
    (hf : Good f b n d) :
    Good (invert D m f) ((p:ℝ)*((p:ℝ)^l)^2*b) m (r*m+d) := by
  constructor
  · exact fun j hj => ite_eq_right (not_lt_of_ge hj.le)
  · intro j
    rw [invert_at]
    have hb := hf.pos
    split
    next hj =>
      have hh := accum_good hD hf ho (show 2*j < p^l by omega)
      apply (hh.smul _).mono
      · refine le_trans (mul_le_mul_of_nonneg_right
          (inv_bound ho (show 2*(j+1) < p^l by omega)) (by positivity)) ?_
        exact le_of_eq (by ring)
      · exact Nat.add_le_add_right (Nat.mul_le_mul_left r hj.le) _
    next => exact Tame.zero (by positivity)

end Slab

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Slab
variable {f g : Slab p I} {b c : ℝ} {m n r d : ℕ}

def shadow (D : Pol p I) (k m : ℕ) : Slab p I →ₗ[ℂ_[p]] FieldOf p I where
  toFun x := put (accum D m x) / put D ^ (k+m)
  map_add' x y := by rw [map_add,map_add,add_div]
  map_smul' c x := by rw [map_smul,map_smul,smul_div_assoc];rfl

variable {D : Pol p I} (k : ℕ)

theorem shadow_at (D : Pol p I) (k m : ℕ) (x : Slab p I) :
    shadow D k m x = put (accum D m x) / put D ^ (k+m) := rfl

theorem shadow_place (hD : put D ≠ 0) {j : ℕ} (hj : j ≤ m) (f : Pol p I) :
    shadow D k m (place j f) = rise p j • (put f / put D ^ (k+j)) := by
  rw [shadow_at,accum_place _ _ hj,map_smul,map_mul,map_pow,smul_div_assoc,
    show k+m=m-j+(k+j) by omega,pow_add,mul_div_mul_left _ _ (pow_ne_zero _ hD)]

theorem shadow_vertical (hf : Trunc f n) (hn : n < m) :
    shadow D k m (vertical D f) = 0 := by
  rw [shadow_at,accum_vertical,hf m hn,smul_zero,map_zero,zero_div]

theorem logarithm {F : Type} [Field F] [Algebra ℂ_[p] F] (δ : Derivation ℂ_[p] F F)
    (a b : ℂ_[p]) (x y : F) (n : ℕ) (hy : y ≠ 0)
    (he : δ (y^n) = (n * (δ y / y)) * y^n) :
    δ (x/y^n) + a • (x/y^n) + b • (δ y / y * (x/y^n)) =
      (δ x + a • x)/y^n + (b-(n:ℂ_[p])) • (δ y*x/y^(n+1)) := by
  rw [Derivation.leibniz_div,he,smul_eq_mul,smul_eq_mul,smul_eq_mul]
  simp only [Algebra.smul_def,map_sub,map_natCast,pow_succ]
  field_simp
  ring

theorem cov_quot (hD : put D ≠ 0) (g : Row p I) (i : I) (a : ℂ_[p]) (f : Pol p I) :
    covariant g D a i (put f / put D ^ k) =
      put (pderiv i f + (dworkGamma p*g i) • f) / put D^k +
        (a-(k:ℂ_[p])) • (put (pderiv i D * f) / put D^(k+1)) := by
  rw [covariant_at,← Ratio.apply_put,
    logarithm _ _ _ _ _ _ hD (Ratio.pow_rule i _ hD k),Ratio.apply_put,Ratio.apply_put,
    map_add,map_smul,map_mul]

end Slab

end Forms

end TgfqtLongProof.Polar
end
