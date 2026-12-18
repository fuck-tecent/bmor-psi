import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part020
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part056
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part057
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_TorusCylDiscVert
open Equiv Function Fin.NatCast


namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

 

section SectorOf

variable (N : CMap D)

private lemma dv_mem_sectorOf {c e x : D} :
    x ∈ N.sectorOf c e ↔ ∃ j : ℕ, 0 < j ∧ (N.σ ^ j) c = x ∧
      ∀ j' : ℕ, 0 < j' → j' < j → (N.σ ^ j') c ≠ e := by
  simp only [sectorOf, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma dv_vert_of_mem_sectorOf {c e x : D} (hx : x ∈ N.sectorOf c e) :
    N.vert x = N.vert c := by
  obtain ⟨j, -, rfl, -⟩ := (dv_mem_sectorOf N).1 hx
  exact (N.vert_eq_iff _ _).2 (sameCycle_pow_apply N.σ c j).symm

private lemma dv_self_mem_sectorOf {c e : D} (hne : c ≠ e) (h : N.σ.SameCycle c e) :
    e ∈ N.sectorOf c e := by
  classical
  have hex : ∃ j : ℕ, 0 < j ∧ (N.σ ^ j) c = e := by
    obtain ⟨j, hj⟩ := sameCycle_iff_nat.1 h
    refine ⟨j, Nat.pos_of_ne_zero fun h0 => hne ?_, hj⟩
    rw [← hj, h0, pow_zero, Perm.one_apply]
  exact (dv_mem_sectorOf N).2 ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
    fun j' hj0 hj' hje => Nat.find_min hex hj' ⟨hj0, hje⟩⟩

private lemma dv_not_mem_sectorOf_left {c e : D} (hne : c ≠ e) (h : N.σ.SameCycle c e) :
    c ∉ N.sectorOf c e := by
  intro hc
  obtain ⟨j, hj0, hjc, hmin⟩ := (dv_mem_sectorOf N).1 hc
  obtain ⟨p, hp⟩ := sameCycle_iff_nat.1 h
  have hper : ∀ q : ℕ, (N.σ ^ (j * q)) c = c := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show j * (q + 1) = j * q + j by ring, pow_add, Perm.mul_apply, hjc, ih]
  have hmod : (N.σ ^ (p % j)) c = e := by
    rw [← hp]
    calc (N.σ ^ (p % j)) c = (N.σ ^ (p % j)) ((N.σ ^ (j * (p / j))) c) := by rw [hper]
      _ = (N.σ ^ p) c := by rw [← Perm.mul_apply, ← pow_add, Nat.mod_add_div]
  have hpos : 0 < p % j := by
    refine Nat.pos_of_ne_zero fun h0 => hne ?_
    rw [← hmod, h0, pow_zero, Perm.one_apply]
  exact hmin (p % j) hpos (Nat.mod_lt _ hj0) hmod

 

private lemma dv_sameCycle_iff {g : Perm D} {c e : D} (hne : c ≠ e) (h : N.σ.SameCycle c e)
    (hge : g e = N.σ c) (hg : ∀ x ∈ N.sectorOf c e, x ≠ e → g x = N.σ x) (z : D) :
    g.SameCycle z e ↔ z ∈ N.sectorOf c e := by
  constructor
  · intro hz
    obtain ⟨k, rfl⟩ := sameCycle_iff_nat.1 hz.symm
    clear hz
    induction k with
    | zero => simpa using dv_self_mem_sectorOf N hne h
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply]
      by_cases hxe : (g ^ k) e = e
      · rw [hxe, hge]
        exact (dv_mem_sectorOf N).2 ⟨1, one_pos, by rw [pow_one],
          fun j' h1 h2 => absurd h2 (by omega)⟩
      · rw [hg _ ih hxe]
        obtain ⟨j, hj0, hjx, hmin⟩ := (dv_mem_sectorOf N).1 ih
        refine (dv_mem_sectorOf N).2 ⟨j + 1, Nat.succ_pos j, ?_, fun j' h1 h2 => ?_⟩
        · rw [pow_succ', Perm.mul_apply, hjx]
        · rcases Nat.lt_or_ge j' j with hlt | hge'
          · exact hmin j' h1 hlt
          · rw [show j' = j by omega, hjx]
            exact hxe
  · intro hz
    obtain ⟨j, hj0, rfl, hmin⟩ := (dv_mem_sectorOf N).1 hz
    have key : ∀ t, 1 ≤ t → t ≤ j → (g ^ t) e = (N.σ ^ t) c := by
      intro t ht1 htj
      induction t with
      | zero => omega
      | succ t ih =>
        rcases Nat.eq_zero_or_pos t with rfl | ht0
        · simpa using hge
        · rw [pow_succ', Perm.mul_apply, ih ht0 (by omega), pow_succ' N.σ t, Perm.mul_apply]
          exact hg _ ((dv_mem_sectorOf N).2 ⟨t, ht0, rfl, fun j' h1 h2 => hmin j' h1 (by omega)⟩)
            (hmin t ht0 (by omega))
    exact (sameCycle_iff_nat.2 ⟨j, key j hj0 le_rfl⟩).symm

private lemma dv_mul_swap_sameCycle_iff {c e : D} (hne : c ≠ e) (h : N.σ.SameCycle c e) (z : D) :
    (N.σ * swap c e).SameCycle z e ↔ z ∈ N.sectorOf c e := by
  refine dv_sameCycle_iff N hne h ?_ (fun x hx hxe => ?_) z
  · rw [Perm.mul_apply, swap_apply_right]
  · have hxc : x ≠ c := by
      rintro rfl
      exact dv_not_mem_sectorOf_left N hne h hx
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne hxc hxe]

 
private lemma dv_mem_sectorOf_or {c e z : D} (hne : c ≠ e) (h : N.σ.SameCycle c e)
    (hz : N.σ.SameCycle z c) : z ∈ N.sectorOf c e ∨ z ∈ N.sectorOf e c := by
  rcases sameCycle_mul_swap_or hne h hz with h1 | h1
  · right
    rw [swap_comm] at h1
    exact (dv_mul_swap_sameCycle_iff N hne.symm h.symm z).1 h1
  · left
    exact (dv_mul_swap_sameCycle_iff N hne h z).1 h1

end SectorOf

 

private lemma dv_M_vert_S (i : Fin (n + 1)) {x : D} (hx : x = S.inC i ∨ x = S.outC i) :
    M.vert x = S.vertex i := by
  rcases hx with rfl | rfl
  · rfl
  · exact VFCurve.vert_outC S i

private lemma dv_cut_vert_inC_ne_outC (hS : S.IsSimple) (i : Fin (n + 1)) :
    S.cut.vert (S.inC i) ≠ S.cut.vert (S.outC i) := fun h =>
  VFCurve.inC_not_mem_sector (S := S) i ((VFCurve.cut_vert_eq_outC_iff hS i _).1 h)

private lemma dv_S_corner_eq (hS : S.IsSimple) {i : Fin (n + 1)} {x y : D}
    (hx : x = S.inC i ∨ x = S.outC i) (hy : y = S.inC i ∨ y = S.outC i)
    (h : S.cut.vert x = S.cut.vert y) : x = y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · rfl
  · exact absurd h (dv_cut_vert_inC_ne_outC hS i)
  · exact absurd h.symm (dv_cut_vert_inC_ne_outC hS i)
  · rfl

namespace CylArc

variable (CA : CylArc S)

 

private lemma dv_arc_vert {x : D} {k : Fin (CA.m + 1)}
    (hk : x = CA.arc.inC k ∨ x = CA.arc.outC k) : S.cut.vert x = CA.arc.vertex k := by
  rcases hk with rfl | rfl
  · rfl
  · exact CA.arc.vert_outC k

private lemma dv_M_vert_outC (k : Fin (CA.m + 1)) :
    M.vert (CA.arc.outC k) = M.vert (CA.arc.inC k) :=
  VFCurve.vert_eq_of_cut_vert_eq (S := S) (d' := CA.arc.inC k) (CA.arc.vert_outC k)

private lemma dv_cut_vert_of_disc {y y' : D} (h : CA.disc.vert y = CA.disc.vert y') :
    S.cut.vert y = S.cut.vert y' := by
  rw [CMap.vert_eq_iff] at h ⊢
  exact S.cut.sameCycle_of_splitCorners CA.arc.pairs (VFArc.pairsAtVertices CA.arc) h

 
private lemma dv_not_arc {k : Fin (CA.m + 1)} {x : D} (hx : S.cut.vert x = CA.arc.vertex k)
    (h1 : x ≠ CA.arc.inC k) (h2 : x ≠ CA.arc.outC k) :
    ∀ k', x ≠ CA.arc.inC k' ∧ x ≠ CA.arc.outC k' := by
  intro k'
  refine ⟨fun h => h1 ?_, fun h => h2 ?_⟩
  · subst h
    have : k' = k := CA.simple.1 (show CA.arc.vertex k' = CA.arc.vertex k from hx)
    rw [this]
  · subst h
    rw [CA.arc.vert_outC] at hx
    have : k' = k := CA.simple.1 hx
    rw [this]

private lemma dv_disc_σ_eq {k : Fin (CA.m + 1)} {x : D} (hx : S.cut.vert x = CA.arc.vertex k)
    (h1 : x ≠ CA.arc.inC k) (h2 : x ≠ CA.arc.outC k) : CA.disc.σ x = S.cut.σ x :=
  VFArc.cut_σ_of_ne (dv_not_arc CA hx h1 h2)

private lemma dv_outC_mem_sector {k k' : Fin (CA.m + 1)}
    (h : S.cut.vert (CA.arc.outC k) = CA.arc.vertex k') : CA.arc.outC k ∈ CA.sector k' := by
  have : k = k' := CA.simple.1 ((CA.arc.vert_outC k).symm.trans h)
  rw [← this]
  exact dv_self_mem_sectorOf S.cut (CA.arc.ne k) (CA.arc.same_vertex k)

private lemma dv_inC_not_mem_sector {k k' : Fin (CA.m + 1)}
    (h : S.cut.vert (CA.arc.inC k) = CA.arc.vertex k') : CA.arc.inC k ∉ CA.sector k' := by
  have : k = k' := CA.simple.1 (show CA.arc.vertex k = CA.arc.vertex k' from h)
  rw [← this]
  exact dv_not_mem_sectorOf_left S.cut (CA.arc.ne k) (CA.arc.same_vertex k)

 
private lemma dv_S_corner_arc (hS : S.IsSimple) {i : Fin (n + 1)} {k : Fin (CA.m + 1)} {x : D}
    (hxS : x = S.inC i ∨ x = S.outC i) (hxk : S.cut.vert x = CA.arc.vertex k) : CA.IsArcC x := by
  have hMv : M.vert (CA.arc.inC k) = S.vertex i :=
    (VFCurve.vert_eq_of_cut_vert_eq (S := S) (d' := CA.arc.inC k) hxk).symm.trans
      (dv_M_vert_S i hxS)
  have hk : k.val = 0 ∨ k.val = CA.m := by
    by_contra hcon
    push Not at hcon
    obtain ⟨hc1, hc2⟩ := hcon
    exact CA.inner k (Nat.pos_of_ne_zero hc1) (by have := k.isLt; omega) i hMv
  rcases hk with hk | hk
  · have hk0 : k = 0 := Fin.ext (by simp [hk])
    subst hk0
    rcases CA.start i hMv with h1 | h1 | ⟨hm0, h1 | h1⟩
    · exact ⟨0, Or.inl (dv_S_corner_eq hS hxS (Or.inl h1) hxk)⟩
    · exact ⟨0, Or.inl (dv_S_corner_eq hS hxS (Or.inr h1) hxk)⟩
    · have hl : Fin.last CA.m = 0 := Fin.ext (by simp [hm0])
      have e : CA.arc.vertex 0 = S.cut.vert (CA.arc.outC (Fin.last CA.m)) := by
        rw [CA.arc.vert_outC, hl]
      exact ⟨Fin.last CA.m, Or.inr (dv_S_corner_eq hS hxS (Or.inl h1) (hxk.trans e))⟩
    · have hl : Fin.last CA.m = 0 := Fin.ext (by simp [hm0])
      have e : CA.arc.vertex 0 = S.cut.vert (CA.arc.outC (Fin.last CA.m)) := by
        rw [CA.arc.vert_outC, hl]
      exact ⟨Fin.last CA.m, Or.inr (dv_S_corner_eq hS hxS (Or.inr h1) (hxk.trans e))⟩
  · have hkl : k = Fin.last CA.m := Fin.ext (by simp [hk])
    subst hkl
    have hMv' : M.vert (CA.arc.outC (Fin.last CA.m)) = S.vertex i :=
      (dv_M_vert_outC CA _).trans hMv
    have e0 : S.cut.vert x = S.cut.vert (CA.arc.outC (Fin.last CA.m)) :=
      hxk.trans (CA.arc.vert_outC _).symm
    rcases CA.stop i hMv' with h1 | h1 | ⟨hm0, h1 | h1⟩
    · exact ⟨Fin.last CA.m, Or.inr (dv_S_corner_eq hS hxS (Or.inl h1) e0)⟩
    · exact ⟨Fin.last CA.m, Or.inr (dv_S_corner_eq hS hxS (Or.inr h1) e0)⟩
    · have hl : Fin.last CA.m = 0 := Fin.ext (by simp [hm0])
      have e : CA.arc.vertex (Fin.last CA.m) = CA.arc.vertex 0 := by rw [hl]
      exact ⟨0, Or.inl (dv_S_corner_eq hS hxS (Or.inl h1) (hxk.trans e))⟩
    · have hl : Fin.last CA.m = 0 := Fin.ext (by simp [hm0])
      have e : CA.arc.vertex (Fin.last CA.m) = CA.arc.vertex 0 := by rw [hl]
      exact ⟨0, Or.inl (dv_S_corner_eq hS hxS (Or.inr h1) (hxk.trans e))⟩

 

theorem disc_vert_eq_outC_iff (hS : S.IsSimple) (k : Fin (CA.m + 1)) (d : D) :
    CA.disc.vert d = CA.disc.vert (CA.arc.outC k) ↔ d ∈ CA.sector k := by
  have hne := CA.arc.ne k
  have hsc := CA.arc.same_vertex k
  rw [CMap.vert_eq_iff]
  refine dv_sameCycle_iff S.cut hne hsc (CA.disc_σ_outC k) (fun x hx hxe => ?_) d
  refine dv_disc_σ_eq CA (k := k) (dv_vert_of_mem_sectorOf S.cut hx) (fun h => ?_) hxe
  rw [h] at hx
  exact dv_not_mem_sectorOf_left S.cut hne hsc hx

theorem disc_vert_eq_inC_iff (hS : S.IsSimple) (k : Fin (CA.m + 1)) (d : D) :
    CA.disc.vert d = CA.disc.vert (CA.arc.inC k) ↔
      S.cut.vert d = CA.arc.vertex k ∧ d ∉ CA.sector k := by
  have hne := CA.arc.ne k
  have hsc := CA.arc.same_vertex k
  
  have key : ∀ z, CA.disc.vert z = CA.disc.vert (CA.arc.inC k) ↔
      z ∈ S.cut.sectorOf (CA.arc.outC k) (CA.arc.inC k) := by
    intro z
    rw [CMap.vert_eq_iff]
    refine dv_sameCycle_iff S.cut hne.symm hsc.symm (CA.disc_σ_inC k) (fun x hx hxc => ?_) z
    refine dv_disc_σ_eq CA (k := k)
      ((dv_vert_of_mem_sectorOf S.cut hx).trans (CA.arc.vert_outC k)) hxc (fun h => ?_)
    rw [h] at hx
    exact dv_not_mem_sectorOf_left S.cut hne.symm hsc.symm hx
  rw [key]
  constructor
  · intro hz
    refine ⟨(dv_vert_of_mem_sectorOf S.cut hz).trans (CA.arc.vert_outC k), fun hs => ?_⟩
    have h1 := (CA.disc_vert_eq_outC_iff hS k d).2 hs
    have h2 := (key d).2 hz
    have h3 : CA.arc.inC k ∈ CA.sector k := (CA.disc_vert_eq_outC_iff hS k _).1 (h2.symm.trans h1)
    exact dv_not_mem_sectorOf_left S.cut hne hsc h3
  · rintro ⟨hz, hs⟩
    rcases dv_mem_sectorOf_or S.cut hne hsc ((S.cut.vert_eq_iff d (CA.arc.inC k)).1 hz) with h | h
    · exact absurd h hs
    · exact h

theorem disc_vert_eq_iff_of_not (hS : S.IsSimple) {d : D} (hd : ∀ k, S.cut.vert d ≠ CA.arc.vertex k)
    (d' : D) : CA.disc.vert d = CA.disc.vert d' ↔ S.cut.vert d = S.cut.vert d' := by
  rw [CMap.vert_eq_iff, CMap.vert_eq_iff]
  refine sameCycle_iff_of_agree (f := S.cut.σ) (g := CA.disc.σ) (fun w hw => ?_) d'
  have hwv : S.cut.vert w = S.cut.vert d := ((S.cut.vert_eq_iff _ _).2 hw).symm
  refine VFArc.cut_σ_of_ne (A := CA.arc) (fun k => ⟨fun hk => hd k ?_, fun hk => hd k ?_⟩)
  · rw [← hwv, hk]; rfl
  · rw [← hwv, hk]; exact (S.cut.vert_eq_iff _ _).2 (CA.arc.same_vertex k).symm

 
private lemma dv_arc_inj (hS : S.IsSimple) {y y' : D} (hy : CA.IsArcC y) (hy' : CA.IsArcC y')
    (h : CA.disc.vert y = CA.disc.vert y') : y = y' := by
  obtain ⟨k, hk⟩ := hy
  obtain ⟨k', hk'⟩ := hy'
  have hZ : S.cut.vert y = S.cut.vert y' := dv_cut_vert_of_disc CA h
  have hkk : k = k' := CA.simple.1 ((dv_arc_vert CA hk).symm.trans (hZ.trans (dv_arc_vert CA hk')))
  rw [← hkk] at hk'
  have hns : CA.arc.inC k ∉ CA.sector k :=
    dv_not_mem_sectorOf_left S.cut (CA.arc.ne k) (CA.arc.same_vertex k)
  rcases hk with rfl | rfl <;> rcases hk' with rfl | rfl
  · rfl
  · exact absurd ((CA.disc_vert_eq_outC_iff hS k _).1 h) hns
  · exact absurd ((CA.disc_vert_eq_outC_iff hS k _).1 h.symm) hns
  · rfl

 
theorem cut_inj (hS : S.IsSimple) {x x' : D} (hx : CA.IsCutC x) (hx' : CA.IsCutC x')
    (h : CA.disc.vert x = CA.disc.vert x') : x = x' := by
  have hZ := dv_cut_vert_of_disc CA h
  rcases hx with ⟨i, hi⟩ | hxa <;> rcases hx' with ⟨i', hi'⟩ | hxa'
  · have hii : i = i' := hS.1 ((dv_M_vert_S i hi).symm.trans
      ((VFCurve.vert_eq_of_cut_vert_eq hZ).trans (dv_M_vert_S i' hi')))
    subst hii
    exact dv_S_corner_eq hS hi hi' hZ
  · obtain ⟨k', hk'⟩ := hxa'
    exact dv_arc_inj CA hS (dv_S_corner_arc CA hS hi (hZ.trans (dv_arc_vert CA hk')))
      ⟨k', hk'⟩ h
  · obtain ⟨k, hk⟩ := hxa
    exact dv_arc_inj CA hS ⟨k, hk⟩
      (dv_S_corner_arc CA hS hi' (hZ.symm.trans (dv_arc_vert CA hk))) h
  · exact dv_arc_inj CA hS hxa hxa' h

 
theorem exists_cut_of_split (hS : S.IsSimple) {d : D} (hd : CA.Split d) :
    ∃ x, CA.IsCutC x ∧ CA.disc.vert d = CA.disc.vert x := by
  by_cases harc : ∃ k, S.cut.vert d = CA.arc.vertex k
  · obtain ⟨k, hk⟩ := harc
    by_cases hs : d ∈ CA.sector k
    · exact ⟨CA.arc.outC k, Or.inr ⟨k, Or.inr rfl⟩, (CA.disc_vert_eq_outC_iff hS k d).2 hs⟩
    · exact ⟨CA.arc.inC k, Or.inr ⟨k, Or.inl rfl⟩, (CA.disc_vert_eq_inC_iff hS k d).2 ⟨hk, hs⟩⟩
  · push Not at harc
    rcases hd with ⟨i, hi⟩ | ⟨k, hk⟩
    · by_cases hs : d ∈ S.sector i
      · refine ⟨S.outC i, Or.inl ⟨i, Or.inr rfl⟩, ?_⟩
        exact (CA.disc_vert_eq_iff_of_not hS harc _).2 ((VFCurve.cut_vert_eq_outC_iff hS i d).2 hs)
      · refine ⟨S.inC i, Or.inl ⟨i, Or.inl rfl⟩, ?_⟩
        exact (CA.disc_vert_eq_iff_of_not hS harc _).2
          ((VFCurve.cut_vert_eq_inC_iff hS i d).2 ⟨hi, hs⟩)
    · exact absurd hk (harc k)

theorem highPart_outC_S (hS : S.IsSimple) (i : Fin (n + 1)) (hi : ¬ CA.IsArcC (S.outC i)) :
    CA.HighPart (S.outC i) := by
  have hno : ∀ k, S.cut.vert (S.outC i) ≠ CA.arc.vertex k := fun k hk =>
    hi (dv_S_corner_arc CA hS (x := S.outC i) (Or.inr rfl) hk)
  have key : ∀ d, CA.disc.vert d = CA.disc.vert (S.outC i) ↔ d ∈ S.sector i := fun d =>
    eq_comm.trans ((CA.disc_vert_eq_iff_of_not hS hno d).trans
      (eq_comm.trans (VFCurve.cut_vert_eq_outC_iff hS i d)))
  refine ⟨fun d hd => ?_, fun d hdv hd => (key d).2 (hd.1 i (hdv.trans (VFCurve.vert_outC S i)))⟩
  have hs := (key d).1 hd
  refine ⟨fun i' hi' => ?_, fun k hk => ?_⟩
  · have : i' = i := hS.1 (hi'.symm.trans (VFCurve.mem_sector_vert hs))
    rw [this]
    exact hs
  · exact absurd ((dv_cut_vert_of_disc CA hd).symm.trans hk) (hno k)

theorem lowPart_inC_S (hS : S.IsSimple) (i : Fin (n + 1)) (hi : ¬ CA.IsArcC (S.inC i)) :
    CA.LowPart (S.inC i) := by
  have hno : ∀ k, S.cut.vert (S.inC i) ≠ CA.arc.vertex k := fun k hk =>
    hi (dv_S_corner_arc CA hS (x := S.inC i) (Or.inl rfl) hk)
  have key : ∀ d, CA.disc.vert d = CA.disc.vert (S.inC i) ↔
      M.vert d = S.vertex i ∧ d ∉ S.sector i := fun d =>
    eq_comm.trans ((CA.disc_vert_eq_iff_of_not hS hno d).trans
      (eq_comm.trans (VFCurve.cut_vert_eq_inC_iff hS i d)))
  refine ⟨fun d hd => ?_, fun d hdv hd => (key d).2 ⟨hdv, hd.1 i hdv⟩⟩
  obtain ⟨hdv, hs⟩ := (key d).1 hd
  refine ⟨fun i' hi' => ?_, fun k hk => ?_⟩
  · have : i' = i := hS.1 (hi'.symm.trans hdv)
    rw [this]
    exact hs
  · exact absurd ((dv_cut_vert_of_disc CA hd).symm.trans hk) (hno k)

theorem highPart_outC (hS : S.IsSimple) (k : Fin (CA.m + 1)) (hk : ¬ CA.UI k) :
    CA.HighPart (CA.arc.outC k) := by
  refine ⟨fun d hd => ?_, fun d hdv hd => ?_⟩
  · have hs := (CA.disc_vert_eq_outC_iff hS k d).1 hd
    have hZ : S.cut.vert d = CA.arc.vertex k := dv_vert_of_mem_sectorOf S.cut hs
    refine ⟨fun i hi => ?_, fun k' hk' => ?_⟩
    · by_contra hns
      exact hk ⟨i, hZ.symm.trans ((VFCurve.cut_vert_eq_inC_iff hS i d).2 ⟨hi, hns⟩)⟩
    · have : k' = k := CA.simple.1 (hk'.symm.trans hZ)
      rw [this]
      exact hs
  · have hMv : M.vert d = M.vert (CA.arc.inC k) := hdv.trans (dv_M_vert_outC CA k)
    have hZ : S.cut.vert d = CA.arc.vertex k := by
      by_cases hon : ∃ i, M.vert (CA.arc.inC k) = S.vertex i
      · obtain ⟨i, hi⟩ := hon
        have hds : d ∈ S.sector i := hd.1 i (hMv.trans hi)
        by_cases has : CA.arc.inC k ∈ S.sector i
        · exact ((VFCurve.cut_vert_eq_outC_iff hS i d).2 hds).trans
            ((VFCurve.cut_vert_eq_outC_iff hS i _).2 has).symm
        · exact (hk ⟨i, (VFCurve.cut_vert_eq_inC_iff hS i _).2 ⟨hi, has⟩⟩).elim
      · push Not at hon
        exact ((VFCurve.cut_vert_eq_iff_of_not hon d).2 hMv.symm).symm
    exact (CA.disc_vert_eq_outC_iff hS k d).2 (hd.2 k hZ)

theorem mixedPart_outC (hS : S.IsSimple) (k : Fin (CA.m + 1)) (hk : CA.UI k) :
    CA.MixedPart (CA.arc.outC k) := by
  obtain ⟨i, hi⟩ := hk
  intro d hd
  have hs := (CA.disc_vert_eq_outC_iff hS k d).1 hd
  have hZ : S.cut.vert d = CA.arc.vertex k := dv_vert_of_mem_sectorOf S.cut hs
  have h2 := (VFCurve.cut_vert_eq_inC_iff hS i d).1 (hZ.trans hi)
  exact ⟨fun hH => h2.2 (hH.1 i h2.1), fun hL => hL.2 k hZ hs⟩

theorem lowPart_inC (hS : S.IsSimple) (k : Fin (CA.m + 1)) (hk : ¬ CA.UO k) :
    CA.LowPart (CA.arc.inC k) := by
  refine ⟨fun d hd => ?_, fun d hdv hd => ?_⟩
  · obtain ⟨hZ, hs⟩ := (CA.disc_vert_eq_inC_iff hS k d).1 hd
    refine ⟨fun i hi hds => ?_, fun k' hk' => ?_⟩
    · exact hk ⟨i, hZ.symm.trans ((VFCurve.cut_vert_eq_outC_iff hS i d).2 hds)⟩
    · have : k' = k := CA.simple.1 (hk'.symm.trans hZ)
      rw [this]
      exact hs
  · have hZ : S.cut.vert d = CA.arc.vertex k := by
      by_cases hon : ∃ i, M.vert (CA.arc.inC k) = S.vertex i
      · obtain ⟨i, hi⟩ := hon
        have hds : d ∉ S.sector i := hd.1 i (hdv.trans hi)
        by_cases has : CA.arc.inC k ∈ S.sector i
        · exact (hk ⟨i, (VFCurve.cut_vert_eq_outC_iff hS i _).2 has⟩).elim
        · exact ((VFCurve.cut_vert_eq_inC_iff hS i d).2 ⟨hdv.trans hi, hds⟩).trans
            ((VFCurve.cut_vert_eq_inC_iff hS i _).2 ⟨hi, has⟩).symm
      · push Not at hon
        exact ((VFCurve.cut_vert_eq_iff_of_not hon d).2 hdv.symm).symm
    exact (CA.disc_vert_eq_inC_iff hS k d).2 ⟨hZ, hd.2 k hZ⟩

theorem mixedPart_inC (hS : S.IsSimple) (k : Fin (CA.m + 1)) (hk : CA.UO k) :
    CA.MixedPart (CA.arc.inC k) := by
  obtain ⟨i, hi⟩ := hk
  intro d hd
  obtain ⟨hZ, hs⟩ := (CA.disc_vert_eq_inC_iff hS k d).1 hd
  have hds : d ∈ S.sector i := (VFCurve.cut_vert_eq_outC_iff hS i d).1 (hZ.trans hi)
  exact ⟨fun hH => hs (hH.2 k hZ), fun hL => hL.1 i (VFCurve.mem_sector_vert hds) hds⟩

theorem high_ex (hS : S.IsSimple) {d : D} (hd : CA.Split d) :
    ∃ d', M.vert d' = M.vert d ∧ CA.High d' := by
  by_cases hon : ∃ i, M.vert d = S.vertex i
  · obtain ⟨i, hi⟩ := hon
    by_cases ho : ∃ k, S.cut.vert (S.outC i) = CA.arc.vertex k
    · obtain ⟨k, hk⟩ := ho
      have has : CA.arc.outC k ∈ S.sector i :=
        (VFCurve.cut_vert_eq_outC_iff hS i _).1 ((CA.arc.vert_outC k).trans hk.symm)
      refine ⟨CA.arc.outC k, (VFCurve.mem_sector_vert has).trans hi.symm, fun i' hi' => ?_,
        fun k' hk' => dv_outC_mem_sector CA hk'⟩
      have : i' = i := hS.1 (hi'.symm.trans (VFCurve.mem_sector_vert has))
      rw [this]
      exact has
    · push Not at ho
      refine ⟨S.outC i, (VFCurve.vert_outC S i).trans hi.symm, fun i' hi' => ?_,
        fun k hk => (ho k hk).elim⟩
      have : i' = i := hS.1 (hi'.symm.trans (VFCurve.vert_outC S i))
      rw [this]
      exact VFCurve.outC_mem_sector i
  · push Not at hon
    rcases hd with ⟨i, hi⟩ | ⟨k, hk⟩
    · exact (hon i hi).elim
    · have hMv : M.vert d = M.vert (CA.arc.inC k) :=
        VFCurve.vert_eq_of_cut_vert_eq (S := S) (d' := CA.arc.inC k) hk
      refine ⟨CA.arc.outC k, (dv_M_vert_outC CA k).trans hMv.symm, fun i hi => ?_,
        fun k' hk' => dv_outC_mem_sector CA hk'⟩
      exact (hon i ((hMv.trans (dv_M_vert_outC CA k).symm).trans hi)).elim

theorem low_ex (hS : S.IsSimple) {d : D} (hd : CA.Split d) :
    ∃ d', M.vert d' = M.vert d ∧ CA.Low d' := by
  by_cases hon : ∃ i, M.vert d = S.vertex i
  · obtain ⟨i, hi⟩ := hon
    by_cases ho : ∃ k, S.cut.vert (S.inC i) = CA.arc.vertex k
    · obtain ⟨k, hk⟩ := ho
      have h2 := (VFCurve.cut_vert_eq_inC_iff hS i (CA.arc.inC k)).1 hk.symm
      refine ⟨CA.arc.inC k, h2.1.trans hi.symm, fun i' hi' => ?_,
        fun k' hk' => dv_inC_not_mem_sector CA hk'⟩
      have : i' = i := hS.1 (hi'.symm.trans h2.1)
      rw [this]
      exact h2.2
    · push Not at ho
      refine ⟨S.inC i, hi.symm, fun i' hi' => ?_, fun k hk => (ho k hk).elim⟩
      have : i' = i := hS.1 hi'.symm
      rw [this]
      exact VFCurve.inC_not_mem_sector i
  · push Not at hon
    rcases hd with ⟨i, hi⟩ | ⟨k, hk⟩
    · exact (hon i hi).elim
    · have hMv : M.vert d = M.vert (CA.arc.inC k) :=
        VFCurve.vert_eq_of_cut_vert_eq (S := S) (d' := CA.arc.inC k) hk
      refine ⟨CA.arc.inC k, hMv.symm, fun i hi => ?_, fun k' hk' => dv_inC_not_mem_sector CA hk'⟩
      exact (hon i (hMv.trans hi)).elim

end CylArc

end GNW.CMap
end Source_TorusCylDiscVert

section Source_TorusCylDiscWalk
open Equiv Function Fin.NatCast


namespace GNW

 

section WalkAux

variable {β : Type*} [Fintype β] [DecidableEq β] {f : Perm β}

private lemma wk_pow_pow (a b : ℕ) (z : β) : (f ^ a) ((f ^ b) z) = (f ^ (a + b)) z := by
  rw [pow_add, Perm.mul_apply]

 
private lemma wk_tail {z u v : β} {t : ℕ} (ht : (f ^ t) z = u) (hv : ∀ k < t, (f ^ k) z ≠ v)
    {k : ℕ} (hk : k ≤ t) : HitB f ((f ^ k) z) u v := by
  refine ⟨t - k, ?_, fun j hj => ?_⟩
  · rw [wk_pow_pow, Nat.sub_add_cancel hk, ht]
  · rw [wk_pow_pow]
    exact hv _ (by omega)

 
private lemma wk_concat {z w u v : β} (h1 : HitB f z w v) (h2 : HitB f w u v) : HitB f z u v := by
  obtain ⟨s, hs, hsv⟩ := h1
  obtain ⟨t, ht, htv⟩ := h2
  refine ⟨t + s, by rw [← wk_pow_pow, hs, ht], fun k hk => ?_⟩
  by_cases hks : k < s
  · exact hsv k hks
  · have e : (f ^ k) z = (f ^ (k - s)) w := by
      rw [← hs, wk_pow_pow, Nat.sub_add_cancel (by omega)]
    rw [e]
    exact htv _ (by omega)

private lemma wk_after {a b : β} (h : f.SameCycle a b) : HitB f (f a) b a := by
  obtain ⟨m, hm, hmin⟩ := CMap.exists_hit_after f h
  exact ⟨m, hm, fun k hk => (hmin k hk).1⟩

private lemma wk_step {z u v : β} (hzu : z ≠ u) (h : HitB f z u v) : HitB f (f z) u v := by
  obtain ⟨t, ht, htv⟩ := h
  cases t with
  | zero => exact absurd ht (by simpa using hzu)
  | succ t =>
    refine ⟨t, ?_, fun k hk => ?_⟩
    · rw [← ht, pow_succ, Perm.mul_apply]
    · have := htv (k + 1) (by omega)
      rwa [pow_succ, Perm.mul_apply] at this

private lemma wk_antisymm {z a b : β} (hab : a ≠ b) (h1 : HitB f z a b) (h2 : HitB f z b a) :
    False := by
  obtain ⟨s, hs, hsb⟩ := h1
  obtain ⟨t, ht, hta⟩ := h2
  rcases lt_trichotomy s t with hst | rfl | hst
  · exact hta s hst hs
  · exact hab (hs.symm.trans ht)
  · exact hsb t hst ht

 

private lemma wk_side {d u P Q v : β} (h1 : HitB f d u Q) (h2 : HitB f u P Q)
    (hv : ¬ HitB f v P Q) : HitB f d u v := by
  obtain ⟨s, hs, hsQ⟩ := h1
  refine ⟨s, hs, fun k hk heq => hv ?_⟩
  rw [← heq]
  exact wk_concat (wk_tail hs hsQ hk.le) h2

 
private lemma wk_firstMark {T : β → Prop} {z u : β} (hzu : f.SameCycle z u)
    (h : ∀ v, T v → f.SameCycle z v → v ≠ u → HitB f z u v) :
    ∃ t : ℕ, (f ^ t) z = u ∧ ∀ k < t, ¬ T ((f ^ k) z) := by
  classical
  have hex : ∃ t : ℕ, (f ^ t) z = u := hzu.exists_nat_pow_eq
  refine ⟨Nat.find hex, Nat.find_spec hex, fun k hk hT => ?_⟩
  have hne : (f ^ k) z ≠ u := Nat.find_min hex hk
  obtain ⟨t', ht', ht'v⟩ := h _ hT (CMap.sameCycle_pow_apply f z k) hne
  exact ht'v k (lt_of_lt_of_le hk (Nat.find_min' hex ht')) rfl

 
private lemma wk_gl1 {T : β → Prop} {P Q : β} (hPQ : f.SameCycle Q P)
    (hT : ∀ v, T v → f.SameCycle Q v → v ≠ P → ¬ HitB f v P Q) :
    ∃ t : ℕ, (f ^ t) (f Q) = P ∧ ∀ k < t, ¬ T ((f ^ k) (f Q)) := by
  have hQ : f.SameCycle (f Q) Q := (Perm.SameCycle.refl f Q).apply_left
  refine wk_firstMark (hQ.trans hPQ) (fun v hv hzv hvP => ?_)
  exact wk_side (wk_after hPQ) (hitB_self P Q) (hT v hv (hQ.symm.trans hzv) hvP)

 

private lemma wk_gl2 {T : β → Prop} {P Q Y : β} (hPQ : P ≠ Q) (hQY : f.SameCycle Q Y)
    (hY : HitB f Y P Q) (hYP : Y ≠ P)
    (hT : ∀ v, T v → f.SameCycle Q v → v ≠ P → v ≠ Y → ¬ HitB f v P Q) :
    ∃ t : ℕ, (f ^ t) (f Q) = Y ∧ ∀ k < t, ¬ T ((f ^ k) (f Q)) := by
  have hQ : f.SameCycle (f Q) Q := (Perm.SameCycle.refl f Q).apply_left
  have hAfter : HitB f (f Q) Y Q := wk_after hQY
  refine wk_firstMark (hQ.trans hQY) (fun v hv hzv hvY => ?_)
  by_cases hvP : v = P
  · rw [hvP] at hzv ⊢
    have hvQ : f.SameCycle P Q := (hQ.symm.trans hzv).symm
    obtain ⟨s, hs, hsQ⟩ := hAfter
    refine ⟨s, hs, fun k hk heq => ?_⟩
    have h1 : HitB f P Y Q := by rw [← heq]; exact wk_tail hs hsQ hk.le
    exact wk_antisymm hPQ (wk_concat (wk_step (Ne.symm hYP) h1) hY) (wk_after hvQ)
  · exact wk_side hAfter hY (hT v hv (hQ.symm.trans hzv) hvP hvY)

 
private lemma wk_gl3 {T : β → Prop} {P Q Y : β} (hYP : f.SameCycle Y P)
    (hY : HitB f Y P Q) (hYP' : Y ≠ P)
    (hT : ∀ v, T v → f.SameCycle Y v → v ≠ P → v ≠ Y → ¬ HitB f v P Q) :
    ∃ t : ℕ, (f ^ t) (f Y) = P ∧ ∀ k < t, ¬ T ((f ^ k) (f Y)) := by
  have hY' : f.SameCycle (f Y) Y := (Perm.SameCycle.refl f Y).apply_left
  refine wk_firstMark (hY'.trans hYP) (fun v hv hzv hvP => ?_)
  by_cases hvY : v = Y
  · rw [hvY]; exact wk_after hYP
  · exact wk_side (wk_step hYP' hY) (hitB_self P Q) (hT v hv (hY'.symm.trans hzv) hvP hvY)

end WalkAux

namespace CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

private lemma σ_eq_φα (c : D) : M.σ c = M.φ (M.α c) := by
  rw [φ_apply, α_α']

namespace VFCurve

 

variable (S) in
 
private def nxP (o : Bool) (i : Fin (n + 1)) : D := if o then S.outC i else S.inC (i + 1)

variable (S) in
 
private def nxQ (o : Bool) (i : Fin (n + 1)) : D := if o then S.inC (i + 1) else S.outC i

variable (S) in
 
private def nxX (o : Bool) (i : Fin (n + 1)) : D := if o then S.outC (i + 1) else S.inC i

 
private def nxF (o : Bool) (p : Fin (n + 1)) (t : ℕ) : Fin (n + 1) :=
  if o then p - (t : Fin (n + 1)) - 1 else p + 1 + (t : Fin (n + 1))

private lemma face_nxP (o : Bool) (i : Fin (n + 1)) : M.face (M.α (S.nxP o i)) = S.face i := by
  cases o
  · show M.face (M.α (S.inC (i + 1))) = S.face i
    rw [face_α_inC, add_sub_cancel_right]
  · exact face_α_outC S i

private lemma face_nxQ (o : Bool) (i : Fin (n + 1)) : M.face (M.α (S.nxQ o i)) = S.face i := by
  cases o
  · exact face_α_outC S i
  · show M.face (M.α (S.inC (i + 1))) = S.face i
    rw [face_α_inC, add_sub_cancel_right]

private lemma nxP_ne_nxQ (hS : S.IsSimple) (o : Bool) (i : Fin (n + 1)) :
    M.α (S.nxP o i) ≠ M.α (S.nxQ o i) := by
  intro h
  have h' := M.α.injective h
  cases o
  · exact inC_ne_outC hS (i + 1) i h'
  · exact inC_ne_outC hS (i + 1) i h'.symm

private lemma cut_σ_nxX (hS : S.IsSimple) (o : Bool) (i : Fin (n + 1)) :
    S.cut.σ (S.nxX o i) = M.φ (M.α (S.nxQ o i)) := by
  cases o
  · show S.cut.σ (S.inC i) = M.φ (M.α (S.outC i))
    rw [cut_σ_inC hS, φ_apply, α_α']
  · show S.cut.σ (S.outC (i + 1)) = M.φ (M.α (S.inC (i + 1)))
    rw [cut_σ_outC hS, φ_apply, α_α']

private lemma hole_true_ne_false (hS : S.IsSimple) : S.hole true ≠ S.hole false :=
  (cut_cornerFace_inC_ne_outC hS 0 0).symm

 
private lemma half_iff (hS : S.IsSimple) {o : Bool} {i : Fin (n + 1)} {w : D} (hw : M.face w = S.face i) :
    HitB M.φ w (M.α (S.nxP o i)) (M.α (S.nxQ o i)) ↔ S.cut.face w = S.hole o := by
  cases o
  · exact (cut_face_eq_inC_iff hS hw).symm
  · exact (cut_face_eq_outC_iff hS hw).symm

private lemma holeC_eq_nxX (o : Bool) (p : Fin (n + 1)) (t : ℕ) : S.holeC o p t = S.nxX o (nxF o p t) := by
  cases o
  · rfl
  · show S.outC (p - (t : Fin (n + 1))) = S.outC (p - (t : Fin (n + 1)) - 1 + 1)
    rw [sub_add_cancel]

private lemma holeC_succ_eq_nxP (o : Bool) (p : Fin (n + 1)) (t : ℕ) :
    S.holeC o p (t + 1) = S.nxP o (nxF o p t) := by
  cases o
  · show S.inC (p + 1 + ((t + 1 : ℕ) : Fin (n + 1))) = S.inC (p + 1 + (t : Fin (n + 1)) + 1)
    rw [Nat.cast_succ, add_assoc (p + 1)]
  · show S.outC (p - ((t + 1 : ℕ) : Fin (n + 1))) = S.outC (p - (t : Fin (n + 1)) - 1)
    rw [Nat.cast_succ, sub_sub]

private lemma holeC_zero_eq_nxP (o : Bool) (p : Fin (n + 1)) : S.holeC o p 0 = S.nxP o p := by
  cases o
  · show S.inC (p + 1 + ((0 : ℕ) : Fin (n + 1))) = S.inC (p + 1)
    rw [Nat.cast_zero, add_zero]
  · show S.outC (p - ((0 : ℕ) : Fin (n + 1))) = S.outC p
    rw [Nat.cast_zero, sub_zero]

private lemma holeC_congr {o : Bool} {p : Fin (n + 1)} {t t' : ℕ} (h : t % (n + 1) = t' % (n + 1)) :
    S.holeC o p t = S.holeC o p t' := by
  have e : (t : Fin (n + 1)) = (t' : Fin (n + 1)) :=
    Fin.ext (by rw [Fin.val_natCast, Fin.val_natCast, h])
  unfold holeC
  rw [e]

private lemma nxF_n (o : Bool) (p : Fin (n + 1)) : nxF o p n = p := by
  have h0 : (n : Fin (n + 1)) + 1 = 0 := by
    have e : ((n + 1 : ℕ) : Fin (n + 1)) = 0 :=
      Fin.ext (by rw [Fin.val_natCast, Nat.mod_self, Fin.val_zero])
    rwa [Nat.cast_succ] at e
  cases o
  · show p + 1 + (n : Fin (n + 1)) = p
    rw [add_assoc, add_comm (1 : Fin (n + 1)), h0, add_zero]
  · show p - (n : Fin (n + 1)) - 1 = p
    rw [sub_sub, h0, sub_zero]

private lemma nxF_ne {o : Bool} {p : Fin (n + 1)} {t : ℕ} (ht : t < n) : nxF o p t ≠ p := by
  have h0 : (t : Fin (n + 1)) + 1 ≠ 0 := by
    intro h
    have e : ((t + 1 : ℕ) : Fin (n + 1)) = 0 := by rw [Nat.cast_succ]; exact h
    have h2 := congrArg Fin.val e
    rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega), Fin.val_zero] at h2
    omega
  intro h
  apply h0
  cases o
  · change p + 1 + (t : Fin (n + 1)) = p at h
    have h' : p + ((t : Fin (n + 1)) + 1) = p + 0 := by
      rw [add_zero, add_comm (t : Fin (n + 1)), ← add_assoc]; exact h
    exact add_left_cancel h'
  · change p - (t : Fin (n + 1)) - 1 = p at h
    have h' : p - ((t : Fin (n + 1)) + 1) = p - 0 := by
      rw [sub_zero, ← sub_sub]; exact h
    exact sub_right_inj.1 h'

end VFCurve

namespace CylArc

variable (CA : CylArc S)

 
private def NxEnd (y : D) : Prop :=
  (y = CA.arc.inC 0 ∨ y = CA.arc.outC (Fin.last CA.m)) ∧ ∀ j, y ≠ S.inC j ∧ y ≠ S.outC j

private lemma nxEnd_ne_nxP {y : D} (hy : CA.NxEnd y) (o : Bool) (i : Fin (n + 1)) :
    y ≠ S.nxP o i := by
  cases o
  · exact (hy.2 _).1
  · exact (hy.2 _).2

 
private lemma nxEnd_unique {y y' : D} (hy : CA.NxEnd y) (hy' : CA.NxEnd y')
    (h : S.cut.cornerFace y = S.cut.cornerFace y') : y = y' := by
  have hLR := CA.simple.2.2.2
  rcases hy.1 with rfl | rfl <;> rcases hy'.1 with rfl | rfl
  · rfl
  · rw [CA.arc.start, CA.arc.stop] at h; exact absurd h hLR
  · rw [CA.arc.start, CA.arc.stop] at h; exact absurd h.symm hLR
  · rfl

private lemma inner_ne_hole (j : Fin CA.m) :
    CA.arc.innerFace j ≠ S.hIn ∧ CA.arc.innerFace j ≠ S.hOut := by
  obtain ⟨h1, h2⟩ := CA.simple.2.2.1 j
  rcases CA.holes with ⟨hL, hR⟩ | ⟨hL, hR⟩
  · exact ⟨by rw [← hR]; exact h2, by rw [← hL]; exact h1⟩
  · exact ⟨by rw [← hL]; exact h1, by rw [← hR]; exact h2⟩

 
private lemma inner_not_S (hS : S.IsSimple) (j : Fin CA.m) {z : D}
    (hz : S.cut.face z = CA.arc.innerFace j) (i : Fin (n + 1)) : M.face z ≠ S.face i := by
  intro h
  have hne := CA.inner_ne_hole j
  rcases VFCurve.cut_face_of_mem hS h with h' | h'
  · exact hne.1 (hz.symm.trans h')
  · exact hne.2 (hz.symm.trans h')

private lemma notS_of_face {x : D} (h : ∀ i, M.face (M.α x) ≠ S.face i) :
    ∀ j, x ≠ S.inC j ∧ x ≠ S.outC j := by
  intro j
  constructor
  · rintro rfl; exact h _ (VFCurve.face_α_inC S j)
  · rintro rfl; exact h _ (VFCurve.face_α_outC S j)

 
private lemma S_corner_face (hS : S.IsSimple) {x : D} {i j : Fin (n + 1)}
    (hx : x = S.inC j ∨ x = S.outC j) (hf : M.cornerFace x = S.face i) :
    x = S.outC i ∨ x = S.inC (i + 1) := by
  rcases hx with rfl | rfl
  · right
    rw [cornerFace_eq, VFCurve.face_α_inC] at hf
    rw [← hS.2 hf, sub_add_cancel]
  · left
    rw [hS.2 hf]

 
private lemma cut_corner_cases (hS : S.IsSimple) {x : D} (hx : CA.IsCutC x) {i : Fin (n + 1)}
    (hf : M.cornerFace x = S.face i) :
    x = S.outC i ∨ x = S.inC (i + 1) ∨ CA.NxEnd x := by
  by_cases hxS : ∃ j, x = S.inC j ∨ x = S.outC j
  · obtain ⟨j, hj⟩ := hxS
    rcases S_corner_face hS hj hf with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · right; right
    push Not at hxS
    refine ⟨?_, hxS⟩
    have hf' : M.face (M.α x) = S.face i := (M.cornerFace_eq x).symm.trans hf
    rcases hx with ⟨j, hj⟩ | ⟨k, hk | hk⟩
    · exfalso
      rcases hj with h | h
      · exact (hxS j).1 h
      · exact (hxS j).2 h
    · subst hk
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
      · exact Or.inl rfl
      · exfalso
        have hz : S.cut.face (M.α (CA.arc.inC j.succ)) = CA.arc.innerFace j :=
          CA.arc.face_α_inC_succ j
        exact CA.inner_not_S hS j hz i hf'
    · subst hk
      rcases Fin.eq_castSucc_or_eq_last k with ⟨j, rfl⟩ | rfl
      · exfalso
        have hz : S.cut.face (M.α (CA.arc.outC j.castSucc)) = CA.arc.innerFace j :=
          CA.arc.face_α_outC_castSucc j
        exact CA.inner_not_S hS j hz i hf'
      · exact Or.inr rfl

 
private lemma inner_corner_cases (hS : S.IsSimple) {k : ℕ} (hk : k < CA.m) {x : D}
    (hx : CA.IsCutC x)
    (hf : M.face (M.α x) = M.face (M.α (CA.arc.outC (k : Fin (CA.m + 1))))) :
    x = CA.arc.outC (k : Fin (CA.m + 1)) ∨ x = CA.arc.inC ((k + 1 : ℕ) : Fin (CA.m + 1)) := by
  have hz0 : S.cut.face (M.α (CA.arc.outC (k : Fin (CA.m + 1)))) = CA.arc.innerFace ⟨k, hk⟩ :=
    CA.arc.face_α_outC_nat hk
  have hnS := CA.inner_not_S hS ⟨k, hk⟩ hz0
  have hZ : S.cut.face (M.α x) = CA.arc.innerFace ⟨k, hk⟩ := by
    rw [← hz0]; exact ((VFCurve.cut_face_eq_iff_of_not_mem hnS _).2 hf.symm).symm
  have hinj := CA.simple.2.1
  have hne := CA.simple.2.2.1 ⟨k, hk⟩
  rcases hx with ⟨j, hj | hj⟩ | ⟨k', hk' | hk'⟩
  · exfalso; rw [hj, VFCurve.face_α_inC] at hf; exact hnS _ hf.symm
  · exfalso; rw [hj, VFCurve.face_α_outC] at hf; exact hnS _ hf.symm
  · subst hk'
    rcases Fin.eq_zero_or_eq_succ k' with rfl | ⟨j, rfl⟩
    · exfalso
      have h0 : S.cut.face (M.α (CA.arc.inC 0)) = CA.bL := CA.arc.face_α_inC_zero
      exact hne.1 (hZ.symm.trans h0)
    · right
      have h1 : S.cut.face (M.α (CA.arc.inC j.succ)) = CA.arc.innerFace j :=
        CA.arc.face_α_inC_succ j
      have e := hinj (h1.symm.trans hZ)
      subst e
      rw [natCast_succ_eq_succ hk]
  · subst hk'
    rcases Fin.eq_castSucc_or_eq_last k' with ⟨j, rfl⟩ | rfl
    · left
      have h1 : S.cut.face (M.α (CA.arc.outC j.castSucc)) = CA.arc.innerFace j :=
        CA.arc.face_α_outC_castSucc j
      have e := hinj (h1.symm.trans hZ)
      subst e
      rw [natCast_eq_castSucc hk]
    · exfalso
      have h0 : S.cut.face (M.α (CA.arc.outC (Fin.last CA.m))) = CA.bR := CA.arc.face_α_outC_last
      exact hne.2 (hZ.symm.trans h0)

 
private lemma mark_side (hS : S.IsSimple) {o : Bool} {i : Fin (n + 1)} {v : D}
    (hvf : M.face v = S.face i) (hv : CA.IsCutC (M.α v)) (hvP : v ≠ M.α (S.nxP o i))
    (hH : HitB M.φ v (M.α (S.nxP o i)) (M.α (S.nxQ o i))) :
    CA.NxEnd (M.α v) ∧ M.cornerFace (M.α v) = S.face i ∧
      S.cut.cornerFace (M.α v) = S.hole o := by
  have hZ : S.cut.face v = S.hole o := (VFCurve.half_iff hS hvf).1 hH
  have hM : M.cornerFace (M.α v) = S.face i := by rw [cornerFace_eq, α_α']; exact hvf
  have hZc : S.cut.cornerFace (M.α v) = S.hole o := by
    rw [cornerFace_eq, VFCurve.cut_α, α_α']; exact hZ
  refine ⟨?_, hM, hZc⟩
  have hvα : ∀ c, M.α v = c → v = M.α c := fun c h => by rw [← h, α_α']
  rcases CA.cut_corner_cases hS hv hM with h | h | h
  · exfalso
    cases o
    · rw [h, VFCurve.cut_cornerFace_outC hS i 0] at hZc
      exact VFCurve.hole_true_ne_false hS hZc
    · exact hvP (hvα _ h)
  · exfalso
    cases o
    · exact hvP (hvα _ h)
    · rw [h, VFCurve.cut_cornerFace_inC hS (i + 1) 0] at hZc
      exact VFCurve.hole_true_ne_false hS hZc.symm
  · exact h

 

 
private lemma walk_step (hS : S.IsSimple) (o : Bool) (i : Fin (n + 1))
    (hno : ∀ y, CA.NxEnd y → M.cornerFace y = S.face i → S.cut.cornerFace y ≠ S.hole o) :
    CA.WalkTo (S.cut.σ (S.nxX o i)) (S.nxP o i) := by
  rw [VFCurve.cut_σ_nxX hS, walkTo_iff]
  have hPQ : M.φ.SameCycle (M.α (S.nxQ o i)) (M.α (S.nxP o i)) :=
    (M.face_eq_iff _ _).1 ((VFCurve.face_nxQ o i).trans (VFCurve.face_nxP o i).symm)
  refine wk_gl1 (T := fun v => CA.IsCutC (M.α v)) hPQ (fun v hv hQv hvP hH => ?_)
  have hvf : M.face v = S.face i := ((M.face_eq_iff _ _).2 hQv).symm.trans (VFCurve.face_nxQ o i)
  obtain ⟨h1, h2, h3⟩ := CA.mark_side hS hvf hv hvP hH
  exact hno _ h1 h2 h3

 
private lemma walk_ins1 (hS : S.IsSimple) {o : Bool} {i : Fin (n + 1)} {y : D} (hy : CA.NxEnd y)
    (hyM : M.cornerFace y = S.face i) (hyZ : S.cut.cornerFace y = S.hole o) :
    CA.WalkTo (S.cut.σ (S.nxX o i)) y := by
  rw [VFCurve.cut_σ_nxX hS, walkTo_iff]
  have hyf : M.face (M.α y) = S.face i := (M.cornerFace_eq y).symm.trans hyM
  have hQY : M.φ.SameCycle (M.α (S.nxQ o i)) (M.α y) :=
    (M.face_eq_iff _ _).1 ((VFCurve.face_nxQ o i).trans hyf.symm)
  have hyZ' : S.cut.face (M.α y) = S.hole o := (S.cut.cornerFace_eq y).symm.trans hyZ
  have hY : HitB M.φ (M.α y) (M.α (S.nxP o i)) (M.α (S.nxQ o i)) :=
    (VFCurve.half_iff hS hyf).2 hyZ'
  have hYP : M.α y ≠ M.α (S.nxP o i) := fun h => CA.nxEnd_ne_nxP hy o i (M.α.injective h)
  refine wk_gl2 (T := fun v => CA.IsCutC (M.α v)) (VFCurve.nxP_ne_nxQ hS o i) hQY hY hYP
    (fun v hv hQv hvP hvY hH => ?_)
  have hvf : M.face v = S.face i := ((M.face_eq_iff _ _).2 hQv).symm.trans (VFCurve.face_nxQ o i)
  obtain ⟨h1, -, h3⟩ := CA.mark_side hS hvf hv hvP hH
  apply hvY
  rw [← CA.nxEnd_unique h1 hy (h3.trans hyZ.symm), α_α']

 
private lemma walk_ins2 (hS : S.IsSimple) {o : Bool} {i : Fin (n + 1)} {y : D} (hy : CA.NxEnd y)
    (hyM : M.cornerFace y = S.face i) (hyZ : S.cut.cornerFace y = S.hole o) :
    CA.WalkTo (M.σ y) (S.nxP o i) := by
  rw [σ_eq_φα, walkTo_iff]
  have hyf : M.face (M.α y) = S.face i := (M.cornerFace_eq y).symm.trans hyM
  have hYP : M.φ.SameCycle (M.α y) (M.α (S.nxP o i)) :=
    (M.face_eq_iff _ _).1 (hyf.trans (VFCurve.face_nxP o i).symm)
  have hyZ' : S.cut.face (M.α y) = S.hole o := (S.cut.cornerFace_eq y).symm.trans hyZ
  have hY : HitB M.φ (M.α y) (M.α (S.nxP o i)) (M.α (S.nxQ o i)) :=
    (VFCurve.half_iff hS hyf).2 hyZ'
  have hYP' : M.α y ≠ M.α (S.nxP o i) := fun h => CA.nxEnd_ne_nxP hy o i (M.α.injective h)
  refine wk_gl3 (T := fun v => CA.IsCutC (M.α v)) hYP hY hYP' (fun v hv hYv hvP hvY hH => ?_)
  have hvf : M.face v = S.face i := ((M.face_eq_iff _ _).2 hYv).symm.trans hyf
  obtain ⟨h1, -, h3⟩ := CA.mark_side hS hvf hv hvP hH
  apply hvY
  rw [← CA.nxEnd_unique h1 hy (h3.trans hyZ.symm), α_α']

 

private lemma eS_cases : CA.eS = 0 ∨ CA.eS = 1 := by have := CA.eS_le; omega

private lemma eE_cases : CA.eE = 0 ∨ CA.eE = 1 := by have := CA.eE_le; omega

private lemma eS_eq_zero_of_nxEnd (h : CA.NxEnd (CA.arc.inC 0)) : CA.eS = 0 := by
  unfold eS
  split_ifs with hc
  · obtain ⟨i, hi | hi⟩ := hc
    · exact absurd hi (h.2 i).1
    · exact absurd hi (h.2 i).2
  · rfl

private lemma eE_eq_zero_of_nxEnd (h : CA.NxEnd (CA.arc.outC (Fin.last CA.m))) : CA.eE = 0 := by
  unfold eE
  split_ifs with hc
  · obtain ⟨i, hi | hi⟩ := hc
    · exact absurd hi (h.2 i).1
    · exact absurd hi (h.2 i).2
  · rfl

private lemma hyZ_L (hS : S.IsSimple) : S.cut.cornerFace (CA.arc.inC 0) = S.hole CA.oL :=
  CA.arc.start.trans (CA.bL_eq_hole hS)

private lemma hyZ_R (hS : S.IsSimple) :
    S.cut.cornerFace (CA.arc.outC (Fin.last CA.m)) = S.hole (!CA.oL) :=
  CA.arc.stop.trans (CA.bR_eq_hole hS)

 
private lemma L_walk (hS : S.IsSimple) {t : ℕ} (ht : t < n ∨ CA.eS = 1) :
    CA.WalkTo (S.cut.σ (S.holeC CA.oL CA.pL t)) (S.holeC CA.oL CA.pL (t + 1)) := by
  rw [VFCurve.holeC_eq_nxX (S := S) CA.oL CA.pL t, VFCurve.holeC_succ_eq_nxP (S := S) CA.oL CA.pL t]
  refine CA.walk_step hS _ _ (fun y hy hyM hyZ => ?_)
  rcases hy.1 with rfl | rfl
  · have he := CA.eS_eq_zero_of_nxEnd hy
    have htn : t < n := by rcases ht with h | h; exact h; omega
    rw [CA.cornerFace_inC_zero hS] at hyM
    exact VFCurve.nxF_ne htn (hS.2 hyM).symm
  · rw [CA.arc.stop, ← CA.bL_eq_hole hS] at hyZ
    exact CA.simple.2.2.2 hyZ.symm

 
private lemma R_walk (hS : S.IsSimple) {t : ℕ} (ht : t < n ∨ CA.eE = 1) :
    CA.WalkTo (S.cut.σ (S.holeC (!CA.oL) CA.pR t)) (S.holeC (!CA.oL) CA.pR (t + 1)) := by
  rw [VFCurve.holeC_eq_nxX (S := S) (!CA.oL) CA.pR t,
    VFCurve.holeC_succ_eq_nxP (S := S) (!CA.oL) CA.pR t]
  refine CA.walk_step hS _ _ (fun y hy hyM hyZ => ?_)
  rcases hy.1 with rfl | rfl
  · rw [CA.arc.start, ← CA.bR_eq_hole hS] at hyZ
    exact CA.simple.2.2.2 hyZ
  · have he := CA.eE_eq_zero_of_nxEnd hy
    have htn : t < n := by rcases ht with h | h; exact h; omega
    rw [CA.cornerFace_outC_last hS] at hyM
    exact VFCurve.nxF_ne htn (hS.2 hyM).symm

 

 
theorem next_inC (hS : S.IsSimple) (k : ℕ) (hk : k < CA.m) :
    CA.Next (CA.arc.inC (k : Fin (CA.m + 1))) (CA.arc.inC ((k + 1 : ℕ) : Fin (CA.m + 1))) := by
  have hz0 : S.cut.face (M.α (CA.arc.outC (k : Fin (CA.m + 1)))) = CA.arc.innerFace ⟨k, hk⟩ :=
    CA.arc.face_α_outC_nat hk
  have hnS := CA.inner_not_S hS ⟨k, hk⟩ hz0
  have hz1 : S.cut.face (M.α (CA.arc.inC ((k + 1 : ℕ) : Fin (CA.m + 1)))) =
      CA.arc.innerFace ⟨k, hk⟩ := CA.arc.face_α_inC_nat_succ hk
  have hsame : M.face (M.α (CA.arc.outC (k : Fin (CA.m + 1)))) =
      M.face (M.α (CA.arc.inC ((k + 1 : ℕ) : Fin (CA.m + 1)))) :=
    (VFCurve.cut_face_eq_iff_of_not_mem hnS _).1 (hz0.trans hz1.symm)
  have hsc := (M.face_eq_iff _ _).1 hsame
  have h0 := (Perm.SameCycle.refl M.φ (M.α (CA.arc.outC (k : Fin (CA.m + 1))))).apply_left
  unfold Next
  rw [CA.disc_σ_inC, VFCurve.cut_σ_of_ne (notS_of_face hnS), σ_eq_φα, walkTo_iff]
  refine wk_firstMark (T := fun v => CA.IsCutC (M.α v)) (h0.trans hsc)
    (fun v hv hzv hvu => ?_)
  have hvf : M.face (M.α (M.α v)) = M.face (M.α (CA.arc.outC (k : Fin (CA.m + 1)))) := by
    rw [α_α']; exact ((M.face_eq_iff _ _).2 (h0.symm.trans hzv)).symm
  rcases CA.inner_corner_cases hS hk hv hvf with h | h
  · have e : v = M.α (CA.arc.outC (k : Fin (CA.m + 1))) := by rw [← h, α_α']
    rw [e]; exact wk_after hsc
  · exact (hvu (by rw [← h, α_α'])).elim

 
theorem next_outC (hS : S.IsSimple) (k : ℕ) (hk : k < CA.m) :
    CA.Next (CA.arc.outC ((k + 1 : ℕ) : Fin (CA.m + 1))) (CA.arc.outC (k : Fin (CA.m + 1))) := by
  have hz0 : S.cut.face (M.α (CA.arc.outC (k : Fin (CA.m + 1)))) = CA.arc.innerFace ⟨k, hk⟩ :=
    CA.arc.face_α_outC_nat hk
  have hnS := CA.inner_not_S hS ⟨k, hk⟩ hz0
  have hz1 : S.cut.face (M.α (CA.arc.inC ((k + 1 : ℕ) : Fin (CA.m + 1)))) =
      CA.arc.innerFace ⟨k, hk⟩ := CA.arc.face_α_inC_nat_succ hk
  have hsame : M.face (M.α (CA.arc.outC (k : Fin (CA.m + 1)))) =
      M.face (M.α (CA.arc.inC ((k + 1 : ℕ) : Fin (CA.m + 1)))) :=
    (VFCurve.cut_face_eq_iff_of_not_mem hnS _).1 (hz0.trans hz1.symm)
  have hnS1 : ∀ i, M.face (M.α (CA.arc.inC ((k + 1 : ℕ) : Fin (CA.m + 1)))) ≠ S.face i :=
    fun i h => hnS i (hsame.trans h)
  have hsc := ((M.face_eq_iff _ _).1 hsame).symm
  have h0 :=
    (Perm.SameCycle.refl M.φ (M.α (CA.arc.inC ((k + 1 : ℕ) : Fin (CA.m + 1))))).apply_left
  unfold Next
  rw [CA.disc_σ_outC, VFCurve.cut_σ_of_ne (notS_of_face hnS1), σ_eq_φα, walkTo_iff]
  refine wk_firstMark (T := fun v => CA.IsCutC (M.α v)) (h0.trans hsc)
    (fun v hv hzv hvu => ?_)
  have hvf : M.face (M.α (M.α v)) = M.face (M.α (CA.arc.outC (k : Fin (CA.m + 1)))) := by
    rw [α_α']; exact ((M.face_eq_iff _ _).2 (h0.symm.trans hzv)).symm.trans hsame.symm
  rcases CA.inner_corner_cases hS hk hv hvf with h | h
  · exact (hvu (by rw [← h, α_α'])).elim
  · have e : v = M.α (CA.arc.inC ((k + 1 : ℕ) : Fin (CA.m + 1))) := by rw [← h, α_α']
    rw [e]; exact wk_after hsc

 
theorem next_L_first (hS : S.IsSimple) (h : 0 < CA.lenL) :
    CA.Next (CA.arc.outC 0) (S.holeC CA.oL CA.pL CA.eS) := by
  unfold Next
  rw [CA.disc_σ_outC]
  rcases CA.eS_cases with he | he
  · have hns := CA.inC_zero_not_S he
    rw [VFCurve.cut_σ_of_ne hns, he, VFCurve.holeC_zero_eq_nxP]
    exact CA.walk_ins2 hS ⟨Or.inl rfl, hns⟩ (CA.cornerFace_inC_zero hS) (CA.hyZ_L hS)
  · have hn : 0 < n := by unfold lenL at h; omega
    rw [CA.inC_zero_eq_holeC hS he, he]
    exact CA.L_walk hS (t := 0) (Or.inl hn)

 
theorem next_L_empty (hS : S.IsSimple) (h : CA.lenL = 0) :
    CA.Next (CA.arc.outC 0) (CA.arc.inC 0) := by
  have he : CA.eS = 1 := by have := CA.eS_le; unfold lenL at h; omega
  have hn : n = 0 := by have := CA.eS_le; unfold lenL at h; omega
  unfold Next
  rw [CA.disc_σ_outC]
  have hw := CA.L_walk hS (t := 0) (Or.inr he)
  rw [VFCurve.holeC_congr (S := S) (t := 0 + 1) (t' := 0) (by simp [hn]),
    ← CA.inC_zero_eq_holeC hS he] at hw
  exact hw

theorem next_L_step (hS : S.IsSimple) {t : ℕ} (h1 : CA.eS ≤ t) (h2 : t < n) :
    CA.Next (S.holeC CA.oL CA.pL t) (S.holeC CA.oL CA.pL (t + 1)) := by
  unfold Next
  rw [CA.disc_σ_of_not_arc (CA.holeC_L_not_arc hS h1 h2.le)]
  exact CA.L_walk hS (Or.inl h2)

theorem next_L_last (hS : S.IsSimple) (h : 0 < CA.lenL) :
    CA.Next (S.holeC CA.oL CA.pL n) (CA.arc.inC 0) := by
  have heS : CA.eS ≤ n := by unfold lenL at h; omega
  unfold Next
  rw [CA.disc_σ_of_not_arc (CA.holeC_L_not_arc hS heS le_rfl)]
  rcases CA.eS_cases with he | he
  · rw [VFCurve.holeC_eq_nxX (S := S) CA.oL CA.pL n, VFCurve.nxF_n]
    exact CA.walk_ins1 hS ⟨Or.inl rfl, CA.inC_zero_not_S he⟩ (CA.cornerFace_inC_zero hS)
      (CA.hyZ_L hS)
  · have hw := CA.L_walk hS (t := n) (Or.inr he)
    rw [VFCurve.holeC_congr (S := S) (t := n + 1) (t' := 0) (by simp),
      ← CA.inC_zero_eq_holeC hS he] at hw
    exact hw

 
theorem next_R_first (hS : S.IsSimple) (h : 0 < CA.lenR) :
    CA.Next (CA.arc.inC (Fin.last CA.m)) (S.holeC (!CA.oL) CA.pR CA.eE) := by
  unfold Next
  rw [CA.disc_σ_inC]
  rcases CA.eE_cases with he | he
  · have hns := CA.outC_last_not_S he
    rw [VFCurve.cut_σ_of_ne hns, he, VFCurve.holeC_zero_eq_nxP]
    exact CA.walk_ins2 hS ⟨Or.inr rfl, hns⟩ (CA.cornerFace_outC_last hS) (CA.hyZ_R hS)
  · have hn : 0 < n := by unfold lenR at h; omega
    rw [CA.outC_last_eq_holeC hS he, he]
    exact CA.R_walk hS (t := 0) (Or.inl hn)

theorem next_R_empty (hS : S.IsSimple) (h : CA.lenR = 0) :
    CA.Next (CA.arc.inC (Fin.last CA.m)) (CA.arc.outC (Fin.last CA.m)) := by
  have he : CA.eE = 1 := by have := CA.eE_le; unfold lenR at h; omega
  have hn : n = 0 := by have := CA.eE_le; unfold lenR at h; omega
  unfold Next
  rw [CA.disc_σ_inC]
  have hw := CA.R_walk hS (t := 0) (Or.inr he)
  rw [VFCurve.holeC_congr (S := S) (t := 0 + 1) (t' := 0) (by simp [hn]),
    ← CA.outC_last_eq_holeC hS he] at hw
  exact hw

theorem next_R_step (hS : S.IsSimple) {t : ℕ} (h1 : CA.eE ≤ t) (h2 : t < n) :
    CA.Next (S.holeC (!CA.oL) CA.pR t) (S.holeC (!CA.oL) CA.pR (t + 1)) := by
  unfold Next
  rw [CA.disc_σ_of_not_arc (CA.holeC_R_not_arc hS h1 h2.le)]
  exact CA.R_walk hS (Or.inl h2)

theorem next_R_last (hS : S.IsSimple) (h : 0 < CA.lenR) :
    CA.Next (S.holeC (!CA.oL) CA.pR n) (CA.arc.outC (Fin.last CA.m)) := by
  have heE : CA.eE ≤ n := by unfold lenR at h; omega
  unfold Next
  rw [CA.disc_σ_of_not_arc (CA.holeC_R_not_arc hS heE le_rfl)]
  rcases CA.eE_cases with he | he
  · rw [VFCurve.holeC_eq_nxX (S := S) (!CA.oL) CA.pR n, VFCurve.nxF_n]
    exact CA.walk_ins1 hS ⟨Or.inr rfl, CA.outC_last_not_S he⟩ (CA.cornerFace_outC_last hS)
      (CA.hyZ_R hS)
  · have hw := CA.R_walk hS (t := n) (Or.inr he)
    rw [VFCurve.holeC_congr (S := S) (t := n + 1) (t' := 0) (by simp),
      ← CA.outC_last_eq_holeC hS he] at hw
    exact hw

end CylArc


end CMap

end GNW
end Source_TorusCylDiscWalk

section Source_TorusSixLevelBase
open Equiv Function


namespace GNW.CMap.TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords} {n : ℕ}
  {S : M.VFCurve n}

 

lemma sl_sIdx_succ (k : ℤ) : sIdx n (k + 1) = sIdx n k + 1 := by
  apply Fin.ext
  rw [Fin.val_add, Fin.val_one']
  have h1 := sIdx_val n (k + 1)
  have h2 := sIdx_val n k
  have key : ((((sIdx n k : ℕ) + 1 % (n + 1)) % (n + 1) : ℕ) : ℤ) = (k + 1) % ((n : ℤ) + 1) := by
    push_cast
    rw [h2, ← Int.add_emod]
  exact_mod_cast h1.trans key.symm

lemma sl_sIdx_add (k : ℤ) : sIdx n (k + (n + 1)) = sIdx n k := by
  apply Fin.ext
  have h1 := sIdx_val n (k + (n + 1))
  have h2 := sIdx_val n k
  have h3 : (k + ((n : ℤ) + 1)) % ((n : ℤ) + 1) = k % ((n : ℤ) + 1) := by
    have := Int.add_mul_emod_self_right k 1 ((n : ℤ) + 1)
    rwa [one_mul] at this
  rw [h3] at h1
  exact_mod_cast h1.trans h2.symm

lemma sl_sameCycle_inv {X Y : Type*} {π : Perm X} {v : X → Y} (hv : ∀ x, v (π x) = v x)
    {x y : X} (h : π.SameCycle x y) : v x = v y := by
  obtain ⟨i, rfl⟩ := h
  induction i using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [add_comm, zpow_add, zpow_one, Perm.mul_apply, hv]
    exact ih
  | pred i ih =>
    have hinv : ∀ y, v (π⁻¹ y) = v y := fun y => by
      rw [← hv (π⁻¹ y)]; simp
    rw [show -(i : ℤ) - 1 = -1 + -(i : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply, hinv]
    exact ih

 

lemma sl_cover_φ_pow_fst (m : ℕ) (p : D × ℤ × ℤ) : ((τ.cover.φ ^ m) p).1 = (M.φ ^ m) p.1 := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', Perm.mul_apply, cover_φ_apply, ih, pow_succ', Perm.mul_apply]

lemma sl_ι_cover_φ_pow {G : D → ℤ × ℤ} (hG : ∀ d, G (M.φ d) = G d + τ.ω d) (m : ℕ)
    (p : D × ℤ × ℤ) : ((τ.cover.φ ^ m) p).2 - G ((τ.cover.φ ^ m) p).1 = p.2 - G p.1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Perm.mul_apply, cover_φ_apply, hG, ← ih]
    exact add_sub_add_right_eq_sub _ _ _

 
lemma sl_cover_face_eq_iff {G : D → ℤ × ℤ} (hG : ∀ d, G (M.φ d) = G d + τ.ω d)
    {p q : D × ℤ × ℤ} :
    τ.cover.face p = τ.cover.face q ↔ M.face p.1 = M.face q.1 ∧ p.2 - G p.1 = q.2 - G q.1 := by
  constructor
  · intro h
    have hsc := (τ.cover.face_eq_iff p q).1 h
    refine ⟨sl_sameCycle_inv (v := fun r : D × ℤ × ℤ => M.face r.1) (fun r => ?_) hsc,
      sl_sameCycle_inv (v := fun r : D × ℤ × ℤ => r.2 - G r.1) (fun r => ?_) hsc⟩
    · simp only [cover_φ_apply, M.face_φ]
    · simp only [cover_φ_apply]
      rw [hG]
      abel
  · rintro ⟨h1, h2⟩
    obtain ⟨m, hm⟩ := ((M.face_eq_iff _ _).1 h1).exists_nat_pow_eq
    have a1 : ((τ.cover.φ ^ m) p).1 = q.1 := (sl_cover_φ_pow_fst m p).trans hm
    have a2 := (sl_ι_cover_φ_pow hG m p).trans h2
    rw [a1] at a2
    have e : (τ.cover.φ ^ m) p = q := Prod.ext a1 ((sub_left_inj).1 a2)
    rw [← e]
    exact (τ.cover.face_eq_iff _ _).2 (sameCycle_pow_apply _ _ m)

lemma sl_eq_of_cover_face_eq {p q : D × ℤ × ℤ} (h : τ.cover.face p = τ.cover.face q)
    (h1 : p.1 = q.1) : p = q := by
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  have h2 := ((sl_cover_face_eq_iff hG).1 h).2
  rw [h1] at h2
  exact Prod.ext h1 ((sub_left_inj).1 h2)

lemma sl_cover_face_pow (m : ℕ) (p : D × ℤ × ℤ) :
    τ.cover.face ((τ.cover.φ ^ m) p) = τ.cover.face p :=
  ((τ.cover.face_eq_iff _ _).2 (sameCycle_pow_apply _ _ m)).symm

lemma sl_segDisp_eq {G : D → ℤ × ℤ} (hG : ∀ d, G (M.φ d) = G d + τ.ω d) (i : Fin (n + 1)) :
    τ.segDisp S i = G (M.σ (S.inC (i + 1))) - G (M.σ (S.outC i)) := by
  unfold segDisp
  rw [← S.pow_segLen i, potential_pow hG]
  abel

 

 
lemma sl_cylReach_cover_φ_pow {p : D × ℤ × ℤ} {m : ℕ}
    (h : ∀ j < m, S.cut.φ ((M.φ ^ j) p.1) = M.φ ((M.φ ^ j) p.1)) :
    τ.CylReach S p ((τ.cover.φ ^ m) p) := by
  induction m with
  | zero =>
    simp only [pow_zero, Perm.one_apply]
    exact Relation.ReflTransGen.refl
  | succ m ih =>
    refine (ih fun j hj => h j (by omega)).trans ?_
    have hm := h m (by omega)
    rw [← sl_cover_φ_pow_fst (τ := τ) m p] at hm
    set r := (τ.cover.φ ^ m) p with hr
    have e : (τ.cover.φ ^ (m + 1)) p = (S.cut.σ (τ.cover.α r).1, (τ.cover.α r).2) := by
      rw [pow_succ', Perm.mul_apply, ← hr]
      exact Prod.ext hm.symm rfl
    rw [e]
    exact Relation.ReflTransGen.head (Or.inr rfl) (Relation.ReflTransGen.single (Or.inl rfl))

 
lemma sl_cut_φ_of_not_mem {z : D} (hz : ∀ i, M.face z ≠ S.face i) : S.cut.φ z = M.φ z := by
  apply VFCurve.cut_φ_of_ne
  intro j
  constructor
  · intro h
    apply hz (j - 1)
    rw [← S.face_α_inC j, ← h, M.α_α']
  · intro h
    apply hz j
    rw [← S.face_α_outC j, ← h, M.α_α']

 
lemma sl_reach_anchor (hS : S.IsSimple) {p : D × ℤ × ℤ} {i : Fin (n + 1)} {x y : D}
    (hxy : (x = M.α (S.outC i) ∧ y = M.α (S.inC (i + 1))) ∨
      (x = M.α (S.inC (i + 1)) ∧ y = M.α (S.outC i)))
    (hp : M.face p.1 = S.face i)
    (hex : ∃ m : ℕ, (M.φ ^ m) p.1 = x ∧ ∀ k < m, (M.φ ^ k) p.1 ≠ y) :
    ∃ m : ℕ, (M.φ ^ m) p.1 = x ∧ τ.CylReach S p ((τ.cover.φ ^ m) p) := by
  classical
  have hex' : ∃ m : ℕ, (M.φ ^ m) p.1 = x := let ⟨m, hm, _⟩ := hex; ⟨m, hm⟩
  obtain ⟨m0, hm0, hy⟩ := hex
  refine ⟨Nat.find hex', Nat.find_spec hex', sl_cylReach_cover_φ_pow fun j hj => ?_⟩
  have hjx : (M.φ ^ j) p.1 ≠ x := Nat.find_min hex' hj
  have hjy : (M.φ ^ j) p.1 ≠ y := hy j (lt_of_lt_of_le hj (Nat.find_min' hex' hm0))
  have hw : M.φ.SameCycle (M.α (S.outC i)) ((M.φ ^ j) p.1) := by
    rw [← M.face_eq_iff, S.face_α_outC, ← hp]
    exact (M.face_eq_iff _ _).2 (sameCycle_pow_apply _ _ j)
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact VFCurve.cut_φ_agree_on_face hS i _ hw hjx hjy
  · exact VFCurve.cut_φ_agree_on_face hS i _ hw hjy hjx

 
theorem sl_cylReach_of_sface_eq (hS : S.IsSimple) {p q : D × ℤ × ℤ}
    (h : τ.sface S p = τ.sface S q) : τ.CylReach S p q := by
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  have h1 : τ.cover.face p = τ.cover.face q := congrArg Prod.fst h
  have h2 : S.cut.face p.1 = S.cut.face q.1 := congrArg Prod.snd h
  have hMf : M.face p.1 = M.face q.1 := ((sl_cover_face_eq_iff hG).1 h1).1
  by_cases hv : ∃ i, M.face p.1 = S.face i
  · obtain ⟨i, hi⟩ := hv
    have hqi : M.face q.1 = S.face i := hMf.symm.trans hi
    have key : ∀ x y, ((x = M.α (S.outC i) ∧ y = M.α (S.inC (i + 1))) ∨
        (x = M.α (S.inC (i + 1)) ∧ y = M.α (S.outC i))) →
        (∃ m : ℕ, (M.φ ^ m) p.1 = x ∧ ∀ k < m, (M.φ ^ k) p.1 ≠ y) →
        (∃ m : ℕ, (M.φ ^ m) q.1 = x ∧ ∀ k < m, (M.φ ^ k) q.1 ≠ y) → τ.CylReach S p q := by
      intro x y hxy hpx hqx
      obtain ⟨m, hm, hr⟩ := sl_reach_anchor (τ := τ) hS hxy hi hpx
      obtain ⟨m', hm', hr'⟩ := sl_reach_anchor (τ := τ) hS hxy hqi hqx
      have heq : (τ.cover.φ ^ m) p = (τ.cover.φ ^ m') q :=
        sl_eq_of_cover_face_eq (by rw [sl_cover_face_pow, sl_cover_face_pow, h1])
          (by rw [sl_cover_φ_pow_fst, sl_cover_φ_pow_fst, hm, hm'])
      rw [heq] at hr
      exact hr.trans (cylReach_symm hr')
    rcases VFCurve.cut_face_of_mem hS hi with hc | hc
    · exact key _ _ (Or.inr ⟨rfl, rfl⟩) ((VFCurve.cut_face_eq_inC_iff hS hi).1 hc)
        ((VFCurve.cut_face_eq_inC_iff hS hqi).1 (h2.symm.trans hc))
    · exact key _ _ (Or.inl ⟨rfl, rfl⟩) ((VFCurve.cut_face_eq_outC_iff hS hi).1 hc)
        ((VFCurve.cut_face_eq_outC_iff hS hqi).1 (h2.symm.trans hc))
  · push_neg at hv
    obtain ⟨m, hm⟩ := ((M.face_eq_iff _ _).1 hMf).exists_nat_pow_eq
    have hr : τ.CylReach S p ((τ.cover.φ ^ m) p) := sl_cylReach_cover_φ_pow fun j _ =>
      sl_cut_φ_of_not_mem fun i hi => hv i (by
        rw [← hi]; exact (M.face_eq_iff _ _).2 (sameCycle_pow_apply _ _ j))
    have heq : (τ.cover.φ ^ m) p = q :=
      sl_eq_of_cover_face_eq (by rw [sl_cover_face_pow, h1]) (by rw [sl_cover_φ_pow_fst, hm])
    rwa [heq] at hr

 
theorem inStripD_of_inStrip (hS : S.IsSimple) {p : D × ℤ × ℤ}
    (h : τ.InStrip S (τ.sface S p)) : τ.InStripD S p := by
  obtain ⟨q, hq, hqe⟩ := (inStrip_iff hS _).1 h
  exact hq.cylReach (sl_cylReach_of_sface_eq hS hqe)

 

 
lemma sface_σ_inC (hS : S.IsSimple) (k : ℤ) :
    τ.sface S (M.σ (S.inC (sIdx n (k + 1))), τ.sPos S (k + 1)) = τ.lGap S k := by
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  have hsucc := τ.sPos_succ S k
  rw [sl_sIdx_succ k]
  unfold lGap
  generalize sIdx n k = i at hsucc ⊢
  refine Prod.ext ?_ ?_
  · show τ.cover.face _ = τ.cover.face _
    rw [sl_cover_face_eq_iff hG]
    refine ⟨?_, ?_⟩
    · show M.cornerFace (S.inC (i + 1)) = M.face (M.α (S.outC i))
      rw [← S.same_face, M.cornerFace_eq]
    · show τ.sPos S (k + 1) - G (M.σ (S.inC (i + 1))) =
        (τ.sPos S k + τ.ω (S.outC i)) - G (M.α (S.outC i))
      rw [hsucc, sl_segDisp_eq hG i]
      have := hG (M.α (S.outC i))
      rw [M.φ_apply, M.α_α', τ.ω_α] at this
      rw [this]
      abel
  · show S.cut.face (M.σ (S.inC (i + 1))) = S.cut.face (M.α (S.outC i))
    rw [← VFCurve.cut_σ_outC hS (i + 1)]
    show S.cut.cornerFace (S.outC (i + 1)) = S.cut.face (S.cut.α (S.outC i))
    rw [← S.cut.cornerFace_eq, VFCurve.cut_cornerFace_outC hS (i + 1) i]

 
lemma sface_α_inC (hS : S.IsSimple) (T : ℤ × ℤ) (k : ℤ) :
    τ.sface S (τ.cover.α (S.inC (sIdx n (k + 1)), τ.sPos S (k + 1) + T)) = τ.rGap S T k := by
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  have hsucc := τ.sPos_succ S k
  rw [sl_sIdx_succ k]
  unfold rGap
  generalize sIdx n k = i at hsucc ⊢
  refine Prod.ext ?_ ?_
  · show τ.cover.face _ = τ.cover.face _
    rw [sl_cover_face_eq_iff hG]
    refine ⟨?_, ?_⟩
    · show M.face (M.α (S.inC (i + 1))) = M.face (M.σ (S.outC i))
      rw [S.face_α_inC, add_sub_cancel_right]
      rfl
    · show (τ.sPos S (k + 1) + T + τ.ω (S.inC (i + 1))) - G (M.α (S.inC (i + 1))) =
        (τ.sPos S k + T) - G (M.σ (S.outC i))
      rw [hsucc, sl_segDisp_eq hG i]
      have := hG (M.α (S.inC (i + 1)))
      rw [M.φ_apply, M.α_α', τ.ω_α] at this
      rw [this]
      abel
  · show S.cut.face (M.α (S.inC (i + 1))) = S.cut.face (M.σ (S.outC i))
    rw [← VFCurve.cut_cornerFace_inC_eq_face hS i]
    show S.cut.face (S.cut.α (S.inC (i + 1))) = S.cut.cornerFace (S.inC i)
    rw [← S.cut.cornerFace_eq, VFCurve.cut_cornerFace_inC hS (i + 1) i]

 
lemma inStripD_lGap (hS : S.IsSimple) (k : ℤ) :
    τ.InStripD S (τ.cover.α (S.outC (sIdx n k), τ.sPos S k)) := by
  have step : ∀ k : ℤ, τ.CylReach S (τ.cover.α (S.outC (sIdx n k), τ.sPos S k))
      (τ.cover.α (S.outC (sIdx n (k + 1)), τ.sPos S (k + 1))) := by
    intro k
    have h1 : τ.CylReach S (τ.cover.α (S.outC (sIdx n k), τ.sPos S k))
        (M.σ (S.inC (sIdx n (k + 1))), τ.sPos S (k + 1)) :=
      sl_cylReach_of_sface_eq hS (sface_σ_inC hS k).symm
    have h2 : τ.CylReach S (M.σ (S.inC (sIdx n (k + 1))), τ.sPos S (k + 1))
        (S.outC (sIdx n (k + 1)), τ.sPos S (k + 1)) := by
      apply cylReach_of_sameSV
      refine ⟨rfl, ?_⟩
      rw [← VFCurve.cut_σ_outC hS]
      exact ((Perm.SameCycle.refl _ _).apply_right).symm
    exact (h1.trans h2).tail (Or.inr rfl)
  induction k using Int.induction_on with
  | zero => exact Relation.ReflTransGen.refl
  | succ i ih => exact ih.cylReach (step i)
  | pred i ih =>
    have := step (-(i : ℤ) - 1)
    rw [sub_add_cancel] at this
    exact ih.cylReach (cylReach_symm this)

 
lemma inStripD_outC (hS : S.IsSimple) (k : ℤ) :
    τ.InStripD S (S.outC (sIdx n k), τ.sPos S k) := by
  have := (inStripD_lGap (τ := τ) hS k).α
  rwa [τ.cover.α_α] at this

namespace SixData

variable (E : SixData τ)

lemma N_two : (2 : ℤ) ≤ (E.n : ℤ) + 1 := by have := E.hn; omega

 
lemma inStripD_inC (hτ : τ.IsGood) (k : ℤ) :
    τ.InStripD E.S (E.S.inC (sIdx E.n k), τ.sPos E.S k + E.a) := by
  have h1 : τ.InStripD E.S (M.σ (E.S.outC (sIdx E.n k)), τ.sPos E.S k + E.a) :=
    inStripD_of_inStrip E.hS (E.inStrip_rGap hτ k)
  refine h1.cylReach (cylReach_of_sameSV ⟨rfl, ?_⟩)
  rw [← VFCurve.cut_σ_inC E.hS]
  exact ((Perm.SameCycle.refl _ _).apply_right).symm

 

 
noncomputable abbrev ht : τ.SFace E.S → ℤ := τ.hR E.S E.a

lemma ht_lip (hτ : τ.IsGood) {X Y : τ.SFace E.S} (hX : τ.InStrip E.S X)
    (h : (τ.stripGraph E.S).Adj X Y) : |E.ht X - E.ht Y| ≤ 1 := by
  obtain ⟨ψ, hψ, hψL, hψR⟩ := E.exists_heightA hτ
  have hψs := hψ.sLip (S := E.S) E.hA
  have hf := fL_lip E.hS hψs hψL hX h
  have hg := gR_lip E.hS (E.inStrip_rGap hτ) hψs hψR hX h
  exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le hf hg)

lemma ht_lGap (hτ : τ.IsGood) (k : ℤ) : E.ht (τ.lGap E.S k) = k := by
  obtain ⟨ψ, hψ, hψL, hψR⟩ := E.exists_heightA hτ
  have hψs := hψ.sLip (S := E.S) E.hA
  obtain ⟨h1, h2⟩ := fL_lt_gR_lGap E.hS (E.inStrip_rGap hτ) hψs hψL hψR k
  show min _ _ = k
  rw [h1]
  exact min_eq_left (by omega)

lemma ht_rGap (hτ : τ.IsGood) (k : ℤ) : E.ht (τ.rGap E.S E.a k) = k + 1 := by
  obtain ⟨ψ, hψ, hψL, hψR⟩ := E.exists_heightA hτ
  obtain ⟨χ, hχ, hχL, hχR⟩ := E.exists_heightB hτ
  have hψs := hψ.sLip (S := E.S) E.hA
  have hχs := hχ.sLip (S := E.S) E.hB
  have hNe : (2 : ℤ) ≤ ((E.n + 1 : ℕ) : ℤ) * E.e := by
    have := E.he; have := E.N_two; push_cast; nlinarith
  obtain ⟨h1, h2⟩ := gR_lt_fL_rGap E.hS (E.inStrip_rGap hτ) hψs hψR hχs hχL
    (fun k => by rw [hχR k]; omega) k
  show min _ _ = k + 1
  rw [h1]
  exact min_eq_right (by omega)

lemma ht_sshift (hτ : τ.IsGood) {X : τ.SFace E.S} (hX : τ.InStrip E.S X) :
    E.ht (τ.sshift E.S (τ.curveCls E.S) X) = E.ht X + ((E.n : ℤ) + 1) := by
  obtain ⟨ψ, hψ, hψL, hψR⟩ := E.exists_heightA hτ
  have hψs := hψ.sLip (S := E.S) E.hA
  show min _ _ = min _ _ + _
  rw [fL_shift E.hS hψs hψL hX, gR_shift E.hS (E.inStrip_rGap hτ) hψs hψR E.ha hX,
    min_add_add_right]

 
lemma ht_shift_dart (hτ : τ.IsGood) {p : D × ℤ × ℤ} (hp : τ.InStripD E.S p) (j : ℤ) :
    E.ht (τ.sface E.S (p.1, p.2 + j • τ.curveCls E.S)) = E.ht (τ.sface E.S p) + j * ((E.n : ℤ) + 1) := by
  have key : ∀ j : ℤ, E.ht (τ.sface E.S (p.1, p.2 + (j + 1) • τ.curveCls E.S)) =
      E.ht (τ.sface E.S (p.1, p.2 + j • τ.curveCls E.S)) + ((E.n : ℤ) + 1) := by
    intro j
    have hin : τ.InStrip E.S (τ.sface E.S (p.1, p.2 + j • τ.curveCls E.S)) :=
      (hp.shift E.hS j).inStrip E.hS
    have e : τ.sface E.S (p.1, p.2 + (j + 1) • τ.curveCls E.S) =
        τ.sshift E.S (τ.curveCls E.S) (τ.sface E.S (p.1, p.2 + j • τ.curveCls E.S)) := by
      rw [show p.2 + (j + 1) • τ.curveCls E.S = p.2 + j • τ.curveCls E.S + τ.curveCls E.S by
        rw [add_smul, one_smul, add_assoc]]
      rfl
    rw [e, E.ht_sshift hτ hin]
  induction j using Int.induction_on with
  | zero => simp
  | succ i ih => rw [key, ih]; ring
  | pred i ih =>
    have := key (-(i : ℤ) - 1)
    rw [sub_add_cancel] at this
    rw [this] at ih
    linarith

 
lemma ht_near (hτ : τ.IsGood) {p q : D × ℤ × ℤ} (hp : τ.InStripD E.S p) (hpq : SameSV E.S p q)
    {X Y : τ.SFace E.S} (hX : τ.SAt E.S X p) (hY : τ.SAt E.S Y q) : |E.ht X - E.ht Y| ≤ 1 := by
  by_cases hXY : X = Y
  · rw [hXY, sub_self, abs_zero]; exact zero_le_one
  · have hXin : τ.InStrip E.S X := by
      rcases hX with rfl | rfl
      · exact hp.inStrip E.hS
      · exact hp.α.inStrip E.hS
    exact E.ht_lip hτ hXin ⟨hXY, p, q, hpq, hX, hY⟩

 

 

noncomputable def Lay (r : ℤ) : Finset D := by
  classical
  exact Finset.univ.filter fun d => ∃ z : ℤ × ℤ, τ.InStripD E.S (d, z) ∧
    E.ht (τ.sface E.S (τ.cover.α (d, z))) = E.ht (τ.sface E.S (d, z)) + 1 ∧
    ((E.n : ℤ) + 1) ∣ E.ht (τ.sface E.S (τ.cover.α (d, z))) - r

 
lemma ht_shift_dart_α (hτ : τ.IsGood) {p : D × ℤ × ℤ} (hp : τ.InStripD E.S p) (j : ℤ) :
    E.ht (τ.sface E.S (τ.cover.α (p.1, p.2 + j • τ.curveCls E.S))) =
      E.ht (τ.sface E.S (τ.cover.α p)) + j * ((E.n : ℤ) + 1) := by
  have e : τ.cover.α (p.1, p.2 + j • τ.curveCls E.S) =
      ((τ.cover.α p).1, (τ.cover.α p).2 + j • τ.curveCls E.S) := by
    simp only [cover_α_apply, Prod.mk.injEq, true_and]
    exact add_right_comm _ _ _
  rw [e]
  exact E.ht_shift_dart hτ hp.α j

 
lemma eq_shift_dart (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) {d : D} {z z' : ℤ × ℤ}
    (hp : τ.InStripD E.S (d, z)) (hp' : τ.InStripD E.S (d, z')) :
    ∃ k : ℤ, z' = z + k • τ.curveCls E.S :=
  InStripD.eq_shift hτ hZ E.hS E.hA.balanced E.hB.balanced E.det_cls_A_B E.ha hp hp' rfl

 
lemma mem_Lay_iff (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) {d : D} {z : ℤ × ℤ}
    (hp : τ.InStripD E.S (d, z)) (r : ℤ) :
    d ∈ E.Lay r ↔ E.ht (τ.sface E.S (τ.cover.α (d, z))) = E.ht (τ.sface E.S (d, z)) + 1 ∧
      ((E.n : ℤ) + 1) ∣ E.ht (τ.sface E.S (τ.cover.α (d, z))) - r := by
  classical
  unfold Lay
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨z', hp', h1, h2⟩
    obtain ⟨k, rfl⟩ := E.eq_shift_dart hτ hZ hp hp'
    have a1 := E.ht_shift_dart hτ hp k
    have a2 := E.ht_shift_dart_α hτ hp k
    simp only at a1 a2
    rw [a1, a2] at h1
    rw [a2] at h2
    refine ⟨by linarith, ?_⟩
    have h3 : ((E.n : ℤ) + 1) ∣ k * ((E.n : ℤ) + 1) := dvd_mul_left _ _
    have := dvd_sub h2 h3
    rwa [show E.ht (τ.sface E.S (τ.cover.α (d, z))) + k * ((E.n : ℤ) + 1) - r -
      k * ((E.n : ℤ) + 1) = E.ht (τ.sface E.S (τ.cover.α (d, z))) - r by ring] at this
  · rintro ⟨h1, h2⟩
    exact ⟨z, hp, h1, h2⟩

 
lemma α_mem_Lay_iff (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) {d : D} {z : ℤ × ℤ}
    (hp : τ.InStripD E.S (d, z)) (r : ℤ) :
    M.α d ∈ E.Lay r ↔ E.ht (τ.sface E.S (d, z)) = E.ht (τ.sface E.S (τ.cover.α (d, z))) + 1 ∧
      ((E.n : ℤ) + 1) ∣ E.ht (τ.sface E.S (d, z)) - r := by
  have hq : τ.InStripD E.S (M.α d, z + τ.ω d) := hp.α
  rw [E.mem_Lay_iff hτ hZ hq r]
  have e1 : τ.cover.α (M.α d, z + τ.ω d) = (d, z) := τ.cover.α_α (d, z)
  rw [e1]
  rfl

end SixData

end GNW.CMap.TorusCoords
end Source_TorusSixLevelBase
