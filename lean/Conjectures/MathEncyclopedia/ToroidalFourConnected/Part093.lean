import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part041
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part051
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part067
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part090
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part091
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part092
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_TorusSixDiscLinkSign
open Equiv Function Fin.NatCast


namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

namespace CylDisc

 
theorem qsg_pos_inj {N : ℕ} {j₀ dir : Fin (N + 1)} (hd : dir = 1 ∨ dir = -1) {t t' : ℕ}
    (ht : t < N + 1) (ht' : t' < N + 1)
    (h : j₀ + (t : Fin (N + 1)) * dir = j₀ + (t' : Fin (N + 1)) * dir) : t = t' := by
  have h1 := add_left_cancel h
  have h2 : (t : Fin (N + 1)) = (t' : Fin (N + 1)) := by
    rcases hd with rfl | rfl
    · simpa using h1
    · have h3 : -(t : Fin (N + 1)) = -(t' : Fin (N + 1)) := by
        rw [← mul_neg_one, ← mul_neg_one (t' : Fin (N + 1))]; exact h1
      exact neg_injective h3
  have h3 := congrArg Fin.val h2
  rwa [Fin.val_cast_of_lt ht, Fin.val_cast_of_lt ht'] at h3

variable {CA : CylArc S} (CD : CylDisc CA)

 

theorem qsg_val_one_zero {Q : Finset D} {j : Fin (CD.m' + 1)}
    (h1 : ∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j)))
    (h2 : ¬ ∃ e ∈ Q, CA.disc.vert (M.α e) = CA.disc.vert (CD.c (-j))) :
    CD.qSign Q j = 1 := by
  unfold qSign
  rw [if_pos h1, if_neg h2]
  norm_num

theorem qsg_val_zero_one {Q : Finset D} {j : Fin (CD.m' + 1)}
    (h1 : ¬ ∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j)))
    (h2 : ∃ e ∈ Q, CA.disc.vert (M.α e) = CA.disc.vert (CD.c (-j))) :
    CD.qSign Q j = -1 := by
  unfold qSign
  rw [if_neg h1, if_pos h2]
  norm_num

theorem qsg_val_ge {Q : Finset D} {j : Fin (CD.m' + 1)}
    (h2 : ¬ ∃ e ∈ Q, CA.disc.vert (M.α e) = CA.disc.vert (CD.c (-j))) :
    CD.qSign Q j = 1 ∨ CD.qSign Q j = 0 := by
  unfold qSign
  rw [if_neg h2]
  by_cases h1 : ∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j))
  · rw [if_pos h1]; norm_num
  · rw [if_neg h1]; norm_num

theorem qsg_val_le {Q : Finset D} {j : Fin (CD.m' + 1)}
    (h1 : ¬ ∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j))) :
    CD.qSign Q j = -1 ∨ CD.qSign Q j = 0 := by
  unfold qSign
  rw [if_neg h1]
  by_cases h2 : ∃ e ∈ Q, CA.disc.vert (M.α e) = CA.disc.vert (CD.c (-j))
  · rw [if_pos h2]; norm_num
  · rw [if_neg h2]; norm_num

 

 
theorem qsg_pos_eq (L : CD.Layout) {t t' : ℕ} (ht : t < CD.m' + 1) (ht' : t' < CD.m' + 1)
    (h : CD.c (-(L.j₀ + (t : Fin (CD.m' + 1)) * L.dir)) =
      CD.c (-(L.j₀ + (t' : Fin (CD.m' + 1)) * L.dir))) : t = t' :=
  qsg_pos_inj L.dir_pm ht ht' (neg_injective (CA.disc.injective_of_vert_comp CD.hcv h))

 
theorem qsg_S_not_arc (hS : S.IsSimple) (L : CD.Layout) {t : ℕ} (ht : t < CD.m' + 1)
    (h1 : CA.m < t) (h2 : ∀ s, s ≤ CA.m → t ≠ CA.m + 1 + L.nR + s) {i : Fin (n + 1)} {x : D}
    (hxS : x = S.inC i ∨ x = S.outC i) (hx : CD.c (-(L.j₀ + (t : Fin (CD.m' + 1)) * L.dir)) = x) :
    ∀ k, S.cut.vert x ≠ CA.arc.vertex k := by
  intro k hk
  obtain ⟨k', hk'⟩ := CA.sdl_S_corner_arc hS hxS hk
  have hsz := L.size
  have hk'm : k'.val ≤ CA.m := Nat.lt_succ_iff.1 k'.isLt
  have hk'' : ((k'.val : ℕ) : Fin (CA.m + 1)) = k' := Fin.ext (Fin.val_cast_of_lt k'.isLt)
  rcases hk' with h | h
  · have hlo := L.arc_lo (CA.m - k'.val) (Nat.sub_le _ _)
    have e1 : CA.m - (CA.m - k'.val) = k'.val := by omega
    rw [e1, hk''] at hlo
    have := CD.qsg_pos_eq L (by omega) ht (hlo.trans (h.symm.trans hx.symm))
    exact h2 (CA.m - k'.val) (Nat.sub_le _ _) this.symm
  · have hhi := L.arc_hi k'.val hk'm
    rw [hk''] at hhi
    have := CD.qsg_pos_eq L (by omega) ht (hhi.trans (h.symm.trans hx.symm))
    omega

 

 
theorem qsg_inC_first_not (hS : S.IsSimple) {Q : Finset D} (hQ : M.IsFamily Q)
    {k : Fin (CA.m + 1)} (hu : CA.QUp Q k) {j : Fin (CD.m' + 1)} (hx : CD.c (-j) = CA.arc.inC k) :
    ¬ ∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j)) := by
  rw [hx]
  rintro ⟨d, hd, hdv⟩
  rw [CA.disc_vert_eq_inC_iff hS k d] at hdv
  obtain ⟨⟨o, ho, hos⟩, -⟩ := hu
  have hov : M.vert o = M.vert (CA.arc.inC k) :=
    VFCurve.vert_eq_of_cut_vert_eq (S := S) (CMap.vert_of_mem_sectorOf S.cut hos)
  have hdv' : M.vert d = M.vert (CA.arc.inC k) :=
    VFCurve.vert_eq_of_cut_vert_eq (S := S) (d' := CA.arc.inC k) hdv.1
  have hdo : d = o := hQ.out_unique hd ho (hdv'.trans hov.symm)
  exact hdv.2 (by rw [hdo]; exact hos)

 
theorem qsg_inC_second_not (hS : S.IsSimple) {Q : Finset D} (hQ : M.IsFamily Q)
    {k : Fin (CA.m + 1)} (hdn : CA.QDown Q k) {j : Fin (CD.m' + 1)} (hx : CD.c (-j) = CA.arc.inC k) :
    ¬ ∃ e ∈ Q, CA.disc.vert (M.α e) = CA.disc.vert (CD.c (-j)) := by
  rw [hx]
  rintro ⟨e, he, hev⟩
  rw [CA.disc_vert_eq_inC_iff hS k _] at hev
  obtain ⟨-, ⟨e0, he0, he0s⟩⟩ := hdn
  have h0 : M.vert (M.α e0) = M.vert (CA.arc.inC k) :=
    VFCurve.vert_eq_of_cut_vert_eq (S := S) (CMap.vert_of_mem_sectorOf S.cut he0s)
  have h1 : M.vert (M.α e) = M.vert (CA.arc.inC k) :=
    VFCurve.vert_eq_of_cut_vert_eq (S := S) (d' := CA.arc.inC k) hev.1
  have hee : e = e0 :=
    hQ.in_unique he he0 (show M.vert (M.α e) = M.vert (M.α e0) from h1.trans h0.symm)
  exact hev.2 (by rw [hee]; exact he0s)

 
theorem qsg_inC_first (hS : S.IsSimple) {Q : Finset D} (hQ : M.IsFamily Q)
    {k : Fin (CA.m + 1)} (hdn : CA.QDown Q k) (hin : ∀ i, M.vert (CA.arc.inC k) ≠ S.vertex i)
    {j : Fin (CD.m' + 1)} (hx : CD.c (-j) = CA.arc.inC k) :
    ∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j)) := by
  rw [hx]
  obtain ⟨hno, ⟨e0, he0, he0s⟩⟩ := hdn
  have h0 : M.vert (M.α e0) = M.vert (CA.arc.inC k) :=
    VFCurve.vert_eq_of_cut_vert_eq (S := S) (CMap.vert_of_mem_sectorOf S.cut he0s)
  obtain ⟨d, hd, hdv⟩ := (hQ.exists_head_iff (M.head e0)).1 ⟨e0, he0, rfl⟩
  refine ⟨d, hd, (CA.disc_vert_eq_inC_iff hS k d).2 ⟨?_, hno d hd⟩⟩
  have h2 : M.vert d = M.vert (CA.arc.inC k) := hdv.trans h0
  exact ((VFCurve.cut_vert_eq_iff_of_not hin d).2 h2.symm).symm

 
theorem qsg_inC_second (hS : S.IsSimple) {Q : Finset D} (hQ : M.IsFamily Q)
    {k : Fin (CA.m + 1)} (hu : CA.QUp Q k) (hin : ∀ i, M.vert (CA.arc.inC k) ≠ S.vertex i)
    {j : Fin (CD.m' + 1)} (hx : CD.c (-j) = CA.arc.inC k) :
    ∃ e ∈ Q, CA.disc.vert (M.α e) = CA.disc.vert (CD.c (-j)) := by
  rw [hx]
  obtain ⟨⟨o, ho, hos⟩, hno⟩ := hu
  have h0 : M.vert o = M.vert (CA.arc.inC k) :=
    VFCurve.vert_eq_of_cut_vert_eq (S := S) (CMap.vert_of_mem_sectorOf S.cut hos)
  obtain ⟨e, he, hev⟩ := (hQ.exists_head_iff (M.vert o)).2 ⟨o, ho, rfl⟩
  refine ⟨e, he, (CA.disc_vert_eq_inC_iff hS k _).2 ⟨?_, hno e he⟩⟩
  have h2 : M.vert (M.α e) = M.vert (CA.arc.inC k) := hev.trans h0
  exact ((VFCurve.cut_vert_eq_iff_of_not hin _).2 h2.symm).symm

 

open GNW.CMap.TorusCoords in
 
theorem qSign_layout' (hS : S.IsSimple) (hL0 : CA.bL = S.hOut) {Q : Finset D} (hQ : M.IsFamily Q)
    (hpos : PosCross S Q) {p : ℕ} (hpm : p < CA.m) (hup : ∀ k : Fin (CA.m + 1), k.val ≤ p → CA.QUp Q k)
    (hdown : ∀ k : Fin (CA.m + 1), p < k.val → CA.QDown Q k) (L : CD.Layout) :
    (∀ t : ℕ, t ≤ p → CD.qSign Q (L.j₀ + (t : Fin (CD.m' + 1)) * L.dir) = 1) ∧
    (∀ t : ℕ, p < t → t ≤ CA.m → CD.qSign Q (L.j₀ + (t : Fin (CD.m' + 1)) * L.dir) = -1) ∧
    (∀ t : ℕ, CA.m < t → t ≤ CA.m + L.nR → CD.qSign Q (L.j₀ + (t : Fin (CD.m' + 1)) * L.dir) = -1) ∧
    (CD.qSign Q (L.j₀ + ((CA.m + 1 + L.nR : ℕ) : Fin (CD.m' + 1)) * L.dir) = 1 ∨
      CD.qSign Q (L.j₀ + ((CA.m + 1 + L.nR : ℕ) : Fin (CD.m' + 1)) * L.dir) = 0) ∧
    (∀ t : ℕ, 0 < t → t < CA.m - p →
      CD.qSign Q (L.j₀ + ((CA.m + 1 + L.nR + t : ℕ) : Fin (CD.m' + 1)) * L.dir) = 1) ∧
    (∀ t : ℕ, CA.m - p ≤ t → t < CA.m →
      CD.qSign Q (L.j₀ + ((CA.m + 1 + L.nR + t : ℕ) : Fin (CD.m' + 1)) * L.dir) = -1) ∧
    (CD.qSign Q (L.j₀ + ((2 * CA.m + 1 + L.nR : ℕ) : Fin (CD.m' + 1)) * L.dir) = -1 ∨
      CD.qSign Q (L.j₀ + ((2 * CA.m + 1 + L.nR : ℕ) : Fin (CD.m' + 1)) * L.dir) = 0) ∧
    (∀ t : ℕ, 2 * CA.m + 1 + L.nR < t → t < CD.m' + 1 →
      CD.qSign Q (L.j₀ + (t : Fin (CD.m' + 1)) * L.dir) = 1) := by
  have hsz := L.size
  refine ⟨fun t ht => ?_, fun t ht1 ht2 => ?_, fun t ht1 ht2 => ?_, ?_, fun t ht1 ht2 => ?_,
    fun t ht1 ht2 => ?_, ?_, fun t ht1 ht2 => ?_⟩
  · 
    have hc := L.arc_hi t (by omega)
    have hk : ((t : Fin (CA.m + 1))).val = t := Fin.val_cast_of_lt (by omega)
    obtain ⟨⟨o, ho, hos⟩, hno⟩ := hup (t : Fin (CA.m + 1)) (by rw [hk]; exact ht)
    refine CD.qsg_val_one_zero ⟨o, ho, ?_⟩ ?_
    · rw [hc]; exact (CA.disc_vert_eq_outC_iff hS _ o).2 hos
    · rintro ⟨e, he, hev⟩
      rw [hc] at hev
      exact hno e he ((CA.disc_vert_eq_outC_iff hS _ _).1 hev)
  · 
    have hc := L.arc_hi t ht2
    have hk : ((t : Fin (CA.m + 1))).val = t := Fin.val_cast_of_lt (by omega)
    obtain ⟨hno, ⟨e, he, hes⟩⟩ := hdown (t : Fin (CA.m + 1)) (by rw [hk]; exact ht1)
    refine CD.qsg_val_zero_one ?_ ⟨e, he, ?_⟩
    · rintro ⟨d, hd, hdv⟩
      rw [hc] at hdv
      exact hno d hd ((CA.disc_vert_eq_outC_iff hS _ _).1 hdv)
    · rw [hc]; exact (CA.disc_vert_eq_outC_iff hS _ _).2 hes
  · 
    obtain ⟨i, hi⟩ := L.side_R t ht1 ht2
    have hnot := CD.qsg_S_not_arc hS L (by omega) ht1 (fun s _ => by omega) (Or.inl rfl) hi
    have hiff : ∀ d, CA.disc.vert d = CA.disc.vert (S.inC i) ↔
        M.vert d = S.vertex i ∧ d ∉ S.sector i := by
      intro d
      have h1 := CA.disc_vert_eq_iff_of_not hS hnot d
      have h2 := VFCurve.cut_vert_eq_inC_iff hS i d
      constructor
      · intro h; exact h2.1 (h1.1 h.symm).symm
      · intro h; exact (h1.2 (h2.2 h).symm).symm
    have hl := posCross_local hQ hpos i
    refine CD.qsg_val_zero_one ?_ ?_
    · rintro ⟨d, hd, hdv⟩
      rw [hi, hiff] at hdv
      exact hdv.2 (hl.2.1 d hd hdv.1)
    · obtain ⟨e, he, hev⟩ := posCross_in hQ hpos i
      exact ⟨e, he, by rw [hi, hiff]; exact ⟨hev, hl.2.2 e he hev⟩⟩
  · 
    have hc : CD.c (-(L.j₀ + ((CA.m + 1 + L.nR : ℕ) : Fin (CD.m' + 1)) * L.dir)) =
        CA.arc.inC ((CA.m : ℕ) : Fin (CA.m + 1)) := L.arc_lo 0 (Nat.zero_le _)
    have hk : ((CA.m : ℕ) : Fin (CA.m + 1)).val = CA.m := Fin.val_cast_of_lt (Nat.lt_succ_self _)
    have hdn := hdown ((CA.m : ℕ) : Fin (CA.m + 1)) (by rw [hk]; exact hpm)
    exact CD.qsg_val_ge (CD.qsg_inC_second_not hS hQ hdn hc)
  · 
    have hc := L.arc_lo t (by omega)
    have hk : ((CA.m - t : ℕ) : Fin (CA.m + 1)).val = CA.m - t := Fin.val_cast_of_lt (by omega)
    have hdn := hdown ((CA.m - t : ℕ) : Fin (CA.m + 1)) (by rw [hk]; omega)
    have hin := CA.inner ((CA.m - t : ℕ) : Fin (CA.m + 1)) (by rw [hk]; omega) (by rw [hk]; omega)
    exact CD.qsg_val_one_zero (CD.qsg_inC_first hS hQ hdn hin hc)
      (CD.qsg_inC_second_not hS hQ hdn hc)
  · 
    have hc := L.arc_lo t (by omega)
    have hk : ((CA.m - t : ℕ) : Fin (CA.m + 1)).val = CA.m - t := Fin.val_cast_of_lt (by omega)
    have hu := hup ((CA.m - t : ℕ) : Fin (CA.m + 1)) (by rw [hk]; omega)
    have hin := CA.inner ((CA.m - t : ℕ) : Fin (CA.m + 1)) (by rw [hk]; omega) (by rw [hk]; omega)
    exact CD.qsg_val_zero_one (CD.qsg_inC_first_not hS hQ hu hc)
      (CD.qsg_inC_second hS hQ hu hin hc)
  · 
    have e1 : CA.m + 1 + L.nR + CA.m = 2 * CA.m + 1 + L.nR := by omega
    have hc : CD.c (-(L.j₀ + ((2 * CA.m + 1 + L.nR : ℕ) : Fin (CD.m' + 1)) * L.dir)) =
        CA.arc.inC ((0 : ℕ) : Fin (CA.m + 1)) := by
      have h := L.arc_lo CA.m le_rfl
      rw [e1, Nat.sub_self] at h
      exact h
    have hk : ((0 : ℕ) : Fin (CA.m + 1)).val = 0 := Fin.val_cast_of_lt (Nat.succ_pos _)
    have hu := hup ((0 : ℕ) : Fin (CA.m + 1)) (by rw [hk]; exact Nat.zero_le _)
    exact CD.qsg_val_le (CD.qsg_inC_first_not hS hQ hu hc)
  · 
    obtain ⟨i, hi⟩ := L.side_L t ht1 ht2
    have hnot := CD.qsg_S_not_arc hS L ht2 (by omega) (fun s _ => by omega) (Or.inr rfl) hi
    have hiff : ∀ d, CA.disc.vert d = CA.disc.vert (S.outC i) ↔ d ∈ S.sector i := by
      intro d
      have h1 := CA.disc_vert_eq_iff_of_not hS hnot d
      have h2 := VFCurve.cut_vert_eq_outC_iff hS i d
      constructor
      · intro h; exact h2.1 (h1.1 h.symm).symm
      · intro h; exact (h1.2 (h2.2 h).symm).symm
    have hl := posCross_local hQ hpos i
    refine CD.qsg_val_one_zero ?_ ?_
    · obtain ⟨d, hd, hds⟩ := hl.1
      exact ⟨d, hd, by rw [hi, hiff]; exact hds⟩
    · rintro ⟨e, he, hev⟩
      rw [hi, hiff] at hev
      exact hl.2.2 e he (VFCurve.mem_sector_vert hev) hev

end CylDisc

end GNW.CMap
end Source_TorusSixDiscLinkSign

section Source_TorusFold
namespace GNW.CMap.TorusCoords

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

 


theorem fold_core (h4 : G.IsKVertexConnected 4) (hnp : ¬ G.IsPlanar)
    (ρ : G.RotationSystem) (hT : ρ.toCMap.IsTorus) {τ : ρ.toCMap.TorusCoords} (hτ : τ.IsGood)
    {A : Finset G.Dart} (hA : ρ.toCMap.IsFamily A)
    {a : ℤ × ℤ} (hcyc : ∀ C ∈ ρ.toCMap.famCycles A, τ.cls C = a)
    {k : ℕ} (hk : (ρ.toCMap.famCycles A).card = k)
    {n : ℕ} (S : ρ.toCMap.VFCurve n) (hS : S.IsSimple)
    (hSA : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    (CA : CylArc S) (hpos : CA.APos A) (CD : CylDisc CA) (hZ : S.cut.IsSphere)
    {s e : ℕ} (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ CD.Kk) (hek : e + 1 = s + k)
    (hs0 : CD.Kk < n + 1 + s) (heN : e ≤ n + 1)
    (hdist : ∀ (i j : ℕ) (hi : i - 1 < (CD.K (GNW.CMap.toCMap_isSimple ρ) hZ).n)
      (hj : 2 * CD.Kk + CD.e1 - 1 - j < (CD.K (GNW.CMap.toCMap_isSimple ρ) hZ).n), s ≤ i → i ≤ j → j < e →
      (j : ℤ) - i + 2 ≤ (CD.K (GNW.CMap.toCMap_isSimple ρ) hZ).faceDist ((CD.K (GNW.CMap.toCMap_isSimple ρ) hZ).gap ⟨i - 1, hi⟩)
        ((CD.K (GNW.CMap.toCMap_isSimple ρ) hZ).gap ⟨2 * CD.Kk + CD.e1 - 1 - j, hj⟩)) :
    G.IsHamiltonian := by
  classical
  have hMs := (GNW.CMap.toCMap_isSimple ρ)
  set K := CD.K hMs hZ with hKdef
  have hn : K.n = 2 * CD.Kk + CD.e1 + CD.e2 := CD.hn
  obtain ⟨f, c0, hfL, -, hfgap, hFf, hFlink⟩ := CD.exists_heightA hMs hZ hτ hA hcyc hSA hpos
  
  set P' := CD.foldPairing s e hs hse heK with hP'def
  obtain ⟨F'', hF'', hT''⟩ := K.exists_fold_tutte CD.he1 CD.he2 hs hse heK hn CD.pairing P'
    (fun j => rfl) (fun j => rfl) (CD.AK A) hFlink f hfL c0 hfgap hFf hdist
  have hfix : ∀ j, P'.π j = j ↔ CD.pairing.π j = j := by
    intro j
    have hj := j.isLt
    have h1 := CD.hn
    have h2 := CD.he1
    have h3 := CD.he2
    simp only [hP'def, CylDisc.foldPairing, CylDisc.pairing, Fin.ext_iff]
    unfold stripFoldNat stripNat
    split_ifs <;> omega
  have hspan := CD.spans' h4 hnp ρ hZ P' hfix F'' hF'' hT''
  
  exact CD.isHamiltonian_of_spanning h4 ρ hZ P' hfix F'' hF'' hspan
    (CD.fold_conn_core hT hMs hZ hτ hS hA hcyc hk hSA hpos hFlink hs hse heK hek hs0 heN)

 
theorem fold_hamiltonian_pos (h4 : G.IsKVertexConnected 4) (hnp : ¬ G.IsPlanar)
    (ρ : G.RotationSystem) (hT : ρ.toCMap.IsTorus) {τ : ρ.toCMap.TorusCoords} (hτ : τ.IsGood)
    {A B : Finset G.Dart} (hA : ρ.toCMap.IsFamily A) (hB : ρ.toCMap.IsFamily B)
    {a : ℤ × ℤ} (hcyc : ∀ C ∈ ρ.toCMap.famCycles A, τ.cls C = a)
    {k : ℕ} (hk : (ρ.toCMap.famCycles A).card = k) (hk2 : 2 ≤ k)
    {n : ℕ} (S : ρ.toCMap.VFCurve n) (hS : S.IsSimple)
    (hSA : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    (hSB : det (τ.cls B) (τ.curveCls S) = det (τ.cls A) (τ.curveCls S))
    {d : ℤ} (hd : τ.cls A - τ.cls B = d • τ.curveCls S) (hd2 : 2 ≤ d)
    {n' : ℕ} (S' : ρ.toCMap.VFCurve n') (hS' : S'.IsSimple)
    (hS'A : ((n' + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S'))
    (hδ : det (τ.curveCls S') (τ.curveCls S) ≠ 0)
    (hshort : ∀ a₀ : ℤ, 0 ≤ a₀ → a₀ * |det (τ.curveCls S') (τ.curveCls S)| ≤ n' + 1 →
      a₀ ≤ n + 1 - k) :
    G.IsHamiltonian := by
  classical
  have hMs := (GNW.CMap.toCMap_isSimple ρ)
  
  obtain ⟨CA, hpos, hCA⟩ := exists_cylArc_short hT hτ hA S hS hSA S' hS' hS'A hδ
  have ha0 : (CA.a0 : ℤ) ≤ n + 1 - k := hshort _ (by positivity) hCA
  have hak : CA.a0 + k ≤ n + 1 := by omega
  
  have hZ : S.cut.IsSphere := cut_isSphere_of_tight hT hτ hA hS hSA
  obtain ⟨CD⟩ := CA.exists_cylDisc hS
  have hKk := CD.Kk_eq hS
  set K := CD.K hMs hZ with hKdef
  
  obtain ⟨f, c0, -, hfstep, hfgap, -, -⟩ := CD.exists_heightA hMs hZ hτ hA hcyc hSA hpos
  obtain ⟨φ, hφL, hφgap⟩ :=
    CD.heightB_core hMs hZ hτ hS hA hB hSA hSB hd (by omega) hpos f c0 hfstep hfgap
  have hdist : ∀ (i j : ℕ) (hi : i - 1 < K.n) (hj : 2 * CD.Kk + CD.e1 - 1 - j < K.n),
      CA.a0 + 1 ≤ i → i ≤ j → j < CA.a0 + k →
      (j : ℤ) - i + 2 ≤ K.faceDist (K.gap ⟨i - 1, hi⟩) (K.gap ⟨2 * CD.Kk + CD.e1 - 1 - j, hj⟩) := by
    intro i j hi hj h1 h2 h3
    have e := hφgap i j hi hj (by omega) (by omega) (by omega) (by omega)
    have hle := hφL.abs_sub_le_faceDist (K.gap ⟨i - 1, hi⟩)
      (K.gap ⟨2 * CD.Kk + CD.e1 - 1 - j, hj⟩)
    rw [e] at hle
    have : (j : ℤ) - i + d ≤ |(i : ℤ) - j - d| := by
      rw [abs_sub_comm]; exact le_trans (le_of_eq (by ring)) (le_abs_self _)
    linarith
  exact fold_core h4 hnp ρ hT hτ hA hcyc hk S hS hSA CA hpos CD hZ (s := CA.a0 + 1)
    (e := CA.a0 + k) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hdist

 
theorem fold_hamiltonian_one (h4 : G.IsKVertexConnected 4) (hnp : ¬ G.IsPlanar)
    (ρ : G.RotationSystem) (hT : ρ.toCMap.IsTorus) {τ : ρ.toCMap.TorusCoords} (hτ : τ.IsGood)
    {A : Finset G.Dart} (hA : ρ.toCMap.IsFamily A)
    {a : ℤ × ℤ} (ha : Lattice.Primitive a) (hcyc : ∀ C ∈ ρ.toCMap.famCycles A, τ.cls C = a)
    (hk : (ρ.toCMap.famCycles A).card = 1)
    {n : ℕ} (S : ρ.toCMap.VFCurve n) (hS : S.IsSimple)
    (hSA : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    {n' : ℕ} (S' : ρ.toCMap.VFCurve n') (hS' : S'.IsSimple)
    (hS'A : ((n' + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S'))
    (hδ : det (τ.curveCls S') (τ.curveCls S) ≠ 0) :
    G.IsHamiltonian := by
  obtain ⟨A', hA', hspan, -, hcard, -⟩ :=
    exists_spanning_family h4 hnp ρ hT hτ hA ha.ne_zero hcyc S hS hSA S' hS' hS'A hδ
  exact isHamiltonian_of_spanning_cyc h4 ρ hA' hspan (hcard.trans hk)

 
theorem fold_hamiltonian_neg (h4 : G.IsKVertexConnected 4) (hnp : ¬ G.IsPlanar)
    (ρ : G.RotationSystem) (hT : ρ.toCMap.IsTorus) {τ : ρ.toCMap.TorusCoords} (hτ : τ.IsGood)
    {A B : Finset G.Dart} (hA : ρ.toCMap.IsFamily A) (hB : ρ.toCMap.IsFamily B)
    {a : ℤ × ℤ} (ha : Lattice.Primitive a) (hcyc : ∀ C ∈ ρ.toCMap.famCycles A, τ.cls C = a)
    {k : ℕ} (hk : (ρ.toCMap.famCycles A).card = k) (hk2 : 2 ≤ k)
    {n : ℕ} (S : ρ.toCMap.VFCurve n) (hS : S.IsSimple)
    (hSA : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    (hSB : det (τ.cls B) (τ.curveCls S) = det (τ.cls A) (τ.curveCls S))
    {d : ℤ} (hd : τ.cls A - τ.cls B = d • τ.curveCls S) (hd2 : d ≤ -2)
    {n' : ℕ} (S' : ρ.toCMap.VFCurve n') (hS' : S'.IsSimple)
    (hS'A : ((n' + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S'))
    (hδ : det (τ.curveCls S') (τ.curveCls S) ≠ 0)
    (hshort : ∀ a₀ : ℤ, 0 ≤ a₀ → a₀ * |det (τ.curveCls S') (τ.curveCls S)| ≤ n' + 1 →
      a₀ ≤ n + 1 - k) :
    G.IsHamiltonian := by
  classical
  
  have hdm : ∀ x y : ℤ × ℤ, det (Lattice.mirror (-x)) (Lattice.mirror y) = det x y := by
    rintro ⟨x1, x2⟩ ⟨y1, y2⟩
    show (-x1) * (-y2) - (-(-x2)) * y1 = x1 * y2 - x2 * y1
    ring
  have hmm : ∀ x y : ℤ × ℤ, det (Lattice.mirror x) (Lattice.mirror y) = -det x y := by
    rintro ⟨x1, x2⟩ ⟨y1, y2⟩
    show x1 * (-y2) - (-x2) * y1 = -(x1 * y2 - x2 * y1)
    ring
  have hT' : ρ.reverse.toCMap.IsTorus := by
    rw [SimpleGraph.RotationSystem.reverse_toCMap]
    exact (CMap.reverse_isTorus_iff ρ.toCMap).2 hT
  have hA' : ρ.reverse.toCMap.IsFamily (A.image ρ.toCMap.α) :=
    (CMap.reverse_isFamily_iff (M := ρ.toCMap) _).2 hA.reverse
  have hB' : ρ.reverse.toCMap.IsFamily (B.image ρ.toCMap.α) :=
    (CMap.reverse_isFamily_iff (M := ρ.toCMap) _).2 hB.reverse
  have hclsA : τ.mirror.cls (A.image ρ.toCMap.α) = Lattice.mirror (-τ.cls A) := by
    rw [τ.mirror_cls, cls_reverse hA]
  have hclsB : τ.mirror.cls (B.image ρ.toCMap.α) = Lattice.mirror (-τ.cls B) := by
    rw [τ.mirror_cls, cls_reverse hB]
  have hcS := τ.mirror_curveCls S
  have hcS' := τ.mirror_curveCls S'
  have hcyc' : ∀ C ∈ ρ.reverse.toCMap.famCycles (A.image ρ.toCMap.α),
      τ.mirror.cls C = Lattice.mirror (-a) := by
    intro C hC
    rw [SimpleGraph.RotationSystem.reverse_toCMap, CMap.reverse_famCycles, hA.famCycles_reverse,
      Finset.mem_image] at hC
    obtain ⟨C0, hC0, rfl⟩ := hC
    rw [τ.mirror_cls, cls_reverse (hA.mem_famCycles hC0).1.isFamily, hcyc C0 hC0]
  have hk' : (ρ.reverse.toCMap.famCycles (A.image ρ.toCMap.α)).card = k := by
    rw [SimpleGraph.RotationSystem.reverse_toCMap, CMap.reverse_famCycles, hA.famCycles_reverse,
      Finset.card_image_of_injective _ (Finset.image_injective ρ.toCMap.α.injective), hk]
  have hSr : S.reverse.IsSimple := (CMap.VFCurve.reverse_isSimple_iff S).2 hS
  have hS'r : S'.reverse.IsSimple := (CMap.VFCurve.reverse_isSimple_iff S').2 hS'
  have hSA' : ((n + 1 : ℕ) : ℤ) =
      det (τ.mirror.cls (A.image ρ.toCMap.α)) (τ.mirror.curveCls S.reverse) := by
    rw [hclsA, hcS, hdm]; exact hSA
  have hSB' : det (τ.mirror.cls (B.image ρ.toCMap.α)) (τ.mirror.curveCls S.reverse) =
      det (τ.mirror.cls (A.image ρ.toCMap.α)) (τ.mirror.curveCls S.reverse) := by
    rw [hclsA, hclsB, hcS, hdm, hdm]; exact hSB
  have hd' : τ.mirror.cls (A.image ρ.toCMap.α) - τ.mirror.cls (B.image ρ.toCMap.α) =
      (-d) • τ.mirror.curveCls S.reverse := by
    rw [hclsA, hclsB, hcS, ← map_sub, ← map_zsmul]
    congr 1
    rw [neg_smul, ← hd]; abel
  have hS'A' : ((n' + 1 : ℕ) : ℤ) =
      det (τ.mirror.cls (A.image ρ.toCMap.α)) (τ.mirror.curveCls S'.reverse) := by
    rw [hclsA, hcS', hdm]; exact hS'A
  have hδ' : det (τ.mirror.curveCls S'.reverse) (τ.mirror.curveCls S.reverse) ≠ 0 := by
    rw [hcS', hcS, hmm]; exact neg_ne_zero.2 hδ
  have hshort' : ∀ a₀ : ℤ, 0 ≤ a₀ →
      a₀ * |det (τ.mirror.curveCls S'.reverse) (τ.mirror.curveCls S.reverse)| ≤ n' + 1 →
      a₀ ≤ n + 1 - k := by
    intro a₀ h0 h
    rw [hcS', hcS, hmm, abs_neg] at h
    exact hshort a₀ h0 h
  exact fold_hamiltonian_pos h4 hnp ρ.reverse hT' (τ := τ.mirror) hτ.mirror hA' hB' hcyc' hk' hk2
    S.reverse hSr hSA' hSB' hd' (by linarith) S'.reverse hS'r hS'A' hδ' hshort'

 

theorem fold_hamiltonian (h4 : G.IsKVertexConnected 4) (hnp : ¬ G.IsPlanar)
    (ρ : G.RotationSystem) (hT : ρ.toCMap.IsTorus) {τ : ρ.toCMap.TorusCoords} (hτ : τ.IsGood)
    {A B : Finset G.Dart} (hA : ρ.toCMap.IsFamily A) (hB : ρ.toCMap.IsFamily B)
    {a : ℤ × ℤ} (ha : Lattice.Primitive a) (hcyc : ∀ C ∈ ρ.toCMap.famCycles A, τ.cls C = a)
    {k : ℕ} (hk : (ρ.toCMap.famCycles A).card = k)
    {n : ℕ} (S : ρ.toCMap.VFCurve n) (hS : S.IsSimple)
    (hSA : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    (hSB : det (τ.cls B) (τ.curveCls S) = det (τ.cls A) (τ.curveCls S))
    {d : ℤ} (hd : τ.cls A - τ.cls B = d • τ.curveCls S) (hd2 : 2 ≤ |d|)
    {n' : ℕ} (S' : ρ.toCMap.VFCurve n') (hS' : S'.IsSimple)
    (hS'A : ((n' + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S'))
    (hδ : det (τ.curveCls S') (τ.curveCls S) ≠ 0)
    (hshort : ∀ a₀ : ℤ, 0 ≤ a₀ → a₀ * |det (τ.curveCls S') (τ.curveCls S)| ≤ n' + 1 →
      a₀ ≤ n + 1 - k) :
    G.IsHamiltonian := by
  
  have hk0 : k ≠ 0 := by
    rintro rfl
    have h0 : τ.cls A = 0 := by
      rw [cls_eq_sum_famCycles hA, Finset.card_eq_zero.1 hk, Finset.sum_empty]
    rw [h0, det_zero_left] at hSA
    omega
  rcases Nat.lt_or_ge k 2 with hk1 | hk2
  · have : k = 1 := by omega
    subst this
    exact fold_hamiltonian_one h4 hnp ρ hT hτ hA ha hcyc hk S hS hSA S' hS' hS'A hδ
  rcases le_or_gt 0 d with hd0 | hd0
  · exact fold_hamiltonian_pos h4 hnp ρ hT hτ hA hB hcyc hk hk2 S hS hSA hSB hd
      (by rw [abs_of_nonneg hd0] at hd2; exact hd2) S' hS' hS'A hδ hshort
  · exact fold_hamiltonian_neg h4 hnp ρ hT hτ hA hB ha hcyc hk hk2 S hS hSA hSB hd
      (by rw [abs_of_neg hd0] at hd2; linarith) S' hS' hS'A hδ hshort

end GNW.CMap.TorusCoords
end Source_TorusFold

section Source_TorusSixDiscLink
open Equiv Function Fin.NatCast


namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

namespace CylDisc

variable {CA : CylArc S} (CD : CylDisc CA)

 
theorem exists_qLinkage (hMs : M.IsSimple) (hZ : S.cut.IsSphere) {Q : Finset D}
    (hQ : M.IsFamily Q) (hQ1 : M.famCycles Q = {Q}) (hsplit : ∃ d ∈ Q, CA.Split d)
    (hcross : ∀ d ∈ Q, ∀ e ∈ Q, M.head e = M.vert d → CA.Split d →
      CA.disc.vert d ≠ CA.disc.vert (M.α e)) :
    ∃ P : Pairing (CD.m' + 1),
      (CD.K hMs hZ).IsLinkage P ((Q ∪ Q.image M.α).image Sum.inl) ∧
      (∀ j, P.π j = j ↔ CD.qSign Q j = 0) ∧
      (∀ j, P.π j ≠ j → CD.qSign Q j + CD.qSign Q (P.π j) = 0) ∧
      ∀ j, CD.qSign Q j = 1 → ∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j)) ∧
        ∃ ℓ : ℕ, (∀ i < ℓ, ¬ CA.Split (M.α ((M.famNext Q)^[i] d))) ∧
          CA.Split (M.α ((M.famNext Q)^[ℓ] d)) ∧
          CA.disc.vert (M.α ((M.famNext Q)^[ℓ] d)) = CA.disc.vert (CD.c (-(P.π j))) := by
  exact CD.exists_qLinkage' hMs hZ hQ hQ1 hsplit hcross

end CylDisc

namespace CylArc

variable {CA : CylArc S}

open GNW.CMap.TorusCoords in
 

theorem cross_of_profile (hS : S.IsSimple) {Q : Finset D} (hQ : M.IsFamily Q)
    (hpos : PosCross S Q) (hprof : ∀ k, CA.QUp Q k ∨ CA.QDown Q k) :
    ∀ d ∈ Q, ∀ e ∈ Q, M.head e = M.vert d → CA.Split d → CA.disc.vert d ≠ CA.disc.vert (M.α e) := by
  intro d hd e he hed hsplit hdv
  have hZ : S.cut.vert d = S.cut.vert (M.α e) := CA.sdl_cut_vert_of_disc hdv
  by_cases hSv : ∃ i, M.vert d = S.vertex i
  · obtain ⟨i, hi⟩ := hSv
    obtain ⟨-, hout, hin⟩ := posCross_local hQ hpos i
    have h1 : d ∈ S.sector i := hout d hd hi
    have h2 : M.α e ∉ S.sector i := hin e he (hed.trans hi)
    exact h2 ((VFCurve.cut_vert_eq_outC_iff hS i _).1
      (hZ.symm.trans ((VFCurve.cut_vert_eq_outC_iff hS i d).2 h1)))
  · have hk' : ∃ k, S.cut.vert d = CA.arc.vertex k := by
      rcases hsplit with ⟨i, hi⟩ | hk
      · exact absurd ⟨i, hi⟩ hSv
      · exact hk
    obtain ⟨k, hk⟩ := hk'
    have hvd : M.vert d = M.vert (CA.arc.inC k) :=
      VFCurve.vert_eq_of_cut_vert_eq (S := S) (d' := CA.arc.inC k) hk
    rcases hprof k with hU | hD
    · obtain ⟨⟨o, hoQ, hos⟩, hnot⟩ := hU
      have hov : M.vert o = M.vert d :=
        (VFCurve.vert_eq_of_cut_vert_eq (S := S) (CMap.vert_of_mem_sectorOf S.cut hos)).trans hvd.symm
      have hod : o = d := hQ.out_unique hoQ hd hov
      subst hod
      have h1 := (CA.disc_vert_eq_outC_iff hS k o).2 hos
      exact hnot e he ((CA.disc_vert_eq_outC_iff hS k _).1 (hdv.symm.trans h1))
    · obtain ⟨hnot, ⟨e', he'Q, he's⟩⟩ := hD
      have h3 : M.vert (M.α e') = M.vert (CA.arc.inC k) :=
        VFCurve.vert_eq_of_cut_vert_eq (S := S) (CMap.vert_of_mem_sectorOf S.cut he's)
      have hev : M.head e' = M.head e := by
        show M.vert (M.α e') = M.head e
        rw [hed]
        exact h3.trans hvd.symm
      have hee : e' = e := hQ.in_unique he'Q he hev
      subst hee
      have h1 := (CA.disc_vert_eq_outC_iff hS k _).2 he's
      exact hnot d hd ((CA.disc_vert_eq_outC_iff hS k d).1 (hdv.trans h1))

open GNW.CMap.TorusCoords in
 
theorem onQ_of_profile (hS : S.IsSimple) {Q : Finset D} (hQ : M.IsFamily Q)
    (hpos : PosCross S Q) (hprof : ∀ k, CA.QUp Q k ∨ CA.QDown Q k) :
    ∀ d, CA.Split d → ∃ q ∈ Q, M.vert q = M.vert d := by
  intro d hsplit
  rcases hsplit with ⟨i, hi⟩ | ⟨k, hk⟩
  · obtain ⟨⟨q, hq, hqs⟩, -, -⟩ := posCross_local hQ hpos i
    exact ⟨q, hq, (VFCurve.mem_sector_vert hqs).trans hi.symm⟩
  · have hvd : M.vert d = M.vert (CA.arc.inC k) :=
      VFCurve.vert_eq_of_cut_vert_eq (S := S) (d' := CA.arc.inC k) hk
    rcases hprof k with hU | hD
    · obtain ⟨⟨o, hoQ, hos⟩, -⟩ := hU
      exact ⟨o, hoQ, (VFCurve.vert_eq_of_cut_vert_eq (S := S)
        (CMap.vert_of_mem_sectorOf S.cut hos)).trans hvd.symm⟩
    · obtain ⟨-, ⟨e, he, hes⟩⟩ := hD
      have h3 : M.vert (M.α e) = M.vert (CA.arc.inC k) :=
        VFCurve.vert_eq_of_cut_vert_eq (S := S) (CMap.vert_of_mem_sectorOf S.cut hes)
      obtain ⟨q, hq, hqv⟩ := (hQ.exists_head_iff (M.head e)).1 ⟨e, he, rfl⟩
      exact ⟨q, hq, hqv.trans (h3.trans hvd.symm)⟩

end CylArc

namespace CylDisc

variable {CA : CylArc S} (CD : CylDisc CA)

open GNW.CMap.TorusCoords in
 
theorem qSign_layout (hS : S.IsSimple) (hL0 : CA.bL = S.hOut) {Q : Finset D} (hQ : M.IsFamily Q)
    (hpos : PosCross S Q) {p : ℕ} (hpm : p < CA.m) (hup : ∀ k : Fin (CA.m + 1), k.val ≤ p → CA.QUp Q k)
    (hdown : ∀ k : Fin (CA.m + 1), p < k.val → CA.QDown Q k) (L : CD.Layout) :
    (∀ t : ℕ, t ≤ p → CD.qSign Q (L.j₀ + (t : Fin (CD.m' + 1)) * L.dir) = 1) ∧
    (∀ t : ℕ, p < t → t ≤ CA.m → CD.qSign Q (L.j₀ + (t : Fin (CD.m' + 1)) * L.dir) = -1) ∧
    (∀ t : ℕ, CA.m < t → t ≤ CA.m + L.nR → CD.qSign Q (L.j₀ + (t : Fin (CD.m' + 1)) * L.dir) = -1) ∧
    (CD.qSign Q (L.j₀ + ((CA.m + 1 + L.nR : ℕ) : Fin (CD.m' + 1)) * L.dir) = 1 ∨
      CD.qSign Q (L.j₀ + ((CA.m + 1 + L.nR : ℕ) : Fin (CD.m' + 1)) * L.dir) = 0) ∧
    (∀ t : ℕ, 0 < t → t < CA.m - p →
      CD.qSign Q (L.j₀ + ((CA.m + 1 + L.nR + t : ℕ) : Fin (CD.m' + 1)) * L.dir) = 1) ∧
    (∀ t : ℕ, CA.m - p ≤ t → t < CA.m →
      CD.qSign Q (L.j₀ + ((CA.m + 1 + L.nR + t : ℕ) : Fin (CD.m' + 1)) * L.dir) = -1) ∧
    (CD.qSign Q (L.j₀ + ((2 * CA.m + 1 + L.nR : ℕ) : Fin (CD.m' + 1)) * L.dir) = -1 ∨
      CD.qSign Q (L.j₀ + ((2 * CA.m + 1 + L.nR : ℕ) : Fin (CD.m' + 1)) * L.dir) = 0) ∧
    (∀ t : ℕ, 2 * CA.m + 1 + L.nR < t → t < CD.m' + 1 →
      CD.qSign Q (L.j₀ + (t : Fin (CD.m' + 1)) * L.dir) = 1) := by
  exact CD.qSign_layout' hS hL0 hQ hpos hpm hup hdown L

open GNW.CMap.TorusCoords in
 

theorem peak_not_both (hS : S.IsSimple) {Q : Finset D} (hQ : M.IsFamily Q)
    (hQ1 : M.famCycles Q = {Q}) (hQS : ∃ d ∈ Q, ∃ i, M.vert d = S.vertex i)
    (hpos : PosCross S Q)
    {P : Pairing (CD.m' + 1)}
    (hfix : ∀ j, P.π j = j ↔ CD.qSign Q j = 0)
    (hP : ∀ j, CD.qSign Q j = 1 → ∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j)) ∧
        ∃ ℓ : ℕ, (∀ i < ℓ, ¬ CA.Split (M.α ((M.famNext Q)^[i] d))) ∧
          CA.Split (M.α ((M.famNext Q)^[ℓ] d)) ∧
          CA.disc.vert (M.α ((M.famNext Q)^[ℓ] d)) = CA.disc.vert (CD.c (-(P.π j))))
    (hsym : ∀ j, P.π j ≠ j → CD.qSign Q j + CD.qSign Q (P.π j) = 0)
    {p : ℕ} (hpm : p < CA.m) (L : CD.Layout) :
    ¬ (P.π (L.j₀ + (p : Fin (CD.m' + 1)) * L.dir) = L.j₀ + ((p + 1 : ℕ) : Fin (CD.m' + 1)) * L.dir ∧
      P.π (L.j₀ + ((CA.m + 1 + L.nR + (CA.m - p - 1) : ℕ) : Fin (CD.m' + 1)) * L.dir) =
        L.j₀ + ((CA.m + 1 + L.nR + (CA.m - p) : ℕ) : Fin (CD.m' + 1)) * L.dir) := by
  exact CD.peak_not_both' hS hQ hQ1 hQS hpos hfix hP hsym hpm L

end CylDisc

end GNW.CMap
end Source_TorusSixDiscLink
