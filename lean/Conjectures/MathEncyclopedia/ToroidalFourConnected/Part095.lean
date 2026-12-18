import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part083
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part084
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part092
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part094
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_TorusFiveBlueArcAlign
open Equiv Function Fin.NatCast


namespace GNW.CMap.TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}

 

lemma bal_mod {N e i : ℕ} (he : e ≤ N) (hi : i < N) :
    (e + (i + N - e) % N) % N = i ∧ (e + (i + N - e) % N + 1) % N = (i + 1) % N := by
  constructor
  · rw [Nat.add_mod_mod, show e + (i + N - e) = i + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hi]
  · rw [show e + (i + N - e) % N + 1 = (e + 1) + (i + N - e) % N by ring, Nat.add_mod_mod,
      show e + 1 + (i + N - e) = (i + 1) + N by omega, Nat.add_mod_right]

lemma bal_natCast_ne_zero {n t : ℕ} (h1 : 1 ≤ t) (h2 : t ≤ n) : (t : Fin (n + 1)) ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega), Fin.val_zero] at this
  omega

variable {n : ℕ} {S : M.VFCurve n}

lemma bal_sface_snd {x : D} {z z' : ℤ × ℤ} (h : τ.sface S (x, z) = τ.sface S (x, z')) : z = z' :=
  congrArg Prod.snd (sr_eq_of_cover_face_eq (congrArg Prod.fst h) rfl)

lemma bal_lGap_eq (hS : S.IsSimple) (k : ℤ) :
    τ.lGap S k = τ.sface S (M.σ (S.inC (sIdx n (k + 1))), τ.sPos S (k + 1)) := by
  refine Prod.ext (lGap_fst_eq k) ?_
  rw [lGap_snd hS]
  show S.cut.cornerFace (S.outC 0) = S.cut.face (M.σ (S.inC (sIdx n (k + 1))))
  rw [← VFCurve.cut_cornerFace_outC_eq_face hS]
  exact VFCurve.cut_cornerFace_outC hS _ _

lemma bal_rGap_eq_ccf (hS : S.IsSimple) (T : ℤ × ℤ) (k : ℤ) : τ.rGap S T k =
    τ.ccf S (S.inC (sIdx n (k + 1)), τ.sPos S (k + 1) + T) := by
  refine Prod.ext ?_ ?_
  · rw [rGap_fst, lGap_fst_eq]
    show τ.cover.face (shift T (M.σ (S.inC (sIdx n (k + 1))), τ.sPos S (k + 1))) =
      τ.cover.face (τ.cover.α (S.inC (sIdx n (k + 1)), τ.sPos S (k + 1) + T))
    rw [τ.cover.face_α_eq_face_σ]
    rfl
  · rw [rGap_snd hS]
    exact (VFCurve.cut_cornerFace_inC hS 0 _).trans (S.cut.cornerFace_eq _)

lemma bal_ccf_inC_inj (hS : S.IsSimple) {i i' : Fin (n + 1)} {z z' : ℤ × ℤ}
    (h : τ.ccf S (S.inC i, z) = τ.ccf S (S.inC i', z')) : i = i' ∧ z = z' := by
  have h1 : τ.cover.face (τ.cover.α (S.inC i, z)) = τ.cover.face (τ.cover.α (S.inC i', z')) :=
    congrArg Prod.fst h
  have hf := strip_cover_face_proj h1
  simp only [cover_α_apply] at hf
  rw [VFCurve.face_α_inC, VFCurve.face_α_inC] at hf
  have hii : i = i' := by
    have := hS.2 hf
    simpa using this
  subst hii
  have h2 := congrArg τ.cover.α (sr_eq_of_cover_face_eq h1 rfl)
  rw [τ.cover.α_α, τ.cover.α_α] at h2
  exact ⟨rfl, congrArg Prod.snd h2⟩

 
lemma bal_lGap_inv (hS : S.IsSimple) {x : Fin (n + 1)} {z : ℤ × ℤ} {k : ℤ}
    (h : τ.lGap S k = τ.sface S (M.σ (S.inC x), z)) :
    x = sIdx n (k + 1) ∧ z = τ.sPos S (k + 1) := by
  rw [bal_lGap_eq hS] at h
  have h1 : τ.cover.face (M.σ (S.inC (sIdx n (k + 1))), τ.sPos S (k + 1)) =
      τ.cover.face (M.σ (S.inC x), z) := congrArg Prod.fst h
  have hf : M.cornerFace (S.inC (sIdx n (k + 1))) = M.cornerFace (S.inC x) :=
    strip_cover_face_proj h1
  rw [M.cornerFace_eq, M.cornerFace_eq, VFCurve.face_α_inC, VFCurve.face_α_inC] at hf
  have hx : sIdx n (k + 1) = x := by
    have := hS.2 hf
    simpa using this
  subst hx
  exact ⟨rfl, (bal_sface_snd h).symm⟩

namespace BlueArc

variable {A : Finset D} {ψ : τ.cover.Face → ℤ} {T : ℤ × ℤ} {u v : ℤ} (BA : BlueArc A ψ T S u v)

 

lemma oL_eq (hS : S.IsSimple) : BA.CA.oL = false :=
  BA.CA.oL_eq_of_bL hS (o := false) BA.bL

lemma eS_eq : (BA.CA.eS : ℤ) = BA.v0 - BA.c := by
  rcases BA.start with ⟨hv, he⟩ | ⟨hv, -⟩
  · have h1 : BA.CA.arc.inC 0 = S.inC (sIdx n (BA.v0 - det (τ.cls A) T)) := congrArg Prod.fst he
    rw [BA.CA.eS_eq_one_of ⟨_, Or.inl h1⟩, hv]
    push_cast; ring
  · have h0 : BA.CA.eS = 0 := by
      unfold CylArc.eS
      rw [if_neg]
      rintro ⟨i, hi | hi⟩
      · exact (BA.start_nc hv i).1 hi
      · exact (BA.start_nc hv i).2 hi
    rw [h0, hv]; simp

lemma eE_eq : (BA.CA.eE : ℤ) = BA.c + BA.CA.m + 1 - BA.u0 := by
  rcases BA.stop with ⟨hu, he⟩ | ⟨hu, -⟩
  · have h1 : BA.CA.arc.outC (Fin.last BA.CA.m) = S.outC (sIdx n (BA.u0 + 1)) :=
      congrArg Prod.fst he
    rw [BA.CA.eE_eq_one_of ⟨_, Or.inr h1⟩, hu]
    push_cast; ring
  · have h0 : BA.CA.eE = 0 := by
      unfold CylArc.eE
      rw [if_neg]
      rintro ⟨i, hi | hi⟩
      · exact (BA.stop_nc hu i).1 hi
      · exact (BA.stop_nc hu i).2 hi
    rw [h0, hu]; ring

lemma pR_eq' (hS : S.IsSimple) : BA.CA.pR = sIdx n (BA.c + BA.CA.m + 1) :=
  (hS.2 ((BA.CA.cornerFace_outC_last hS).symm.trans BA.pR))

lemma pL_eq' (hS : S.IsSimple) : BA.CA.pL = sIdx n (BA.c - det (τ.cls A) T) :=
  (hS.2 ((BA.CA.cornerFace_inC_zero hS).symm.trans BA.pL))

 
lemma outC_ne_arc (hS : S.IsSimple) {x : Fin (n + 1)}
    (hx : BA.u0 = BA.c + BA.CA.m → x ≠ sIdx n (BA.c + BA.CA.m + 1)) :
    ∀ k, S.outC x ≠ BA.CA.arc.inC k ∧ S.outC x ≠ BA.CA.arc.outC k := by
  intro k
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos (k : ℕ) with hk | hk
    · have hk0 : k = 0 := Fin.ext hk
      subst hk0
      rcases BA.start with ⟨-, he⟩ | ⟨hv, -⟩
      · have h1 : BA.CA.arc.inC 0 = S.inC (sIdx n (BA.v0 - det (τ.cls A) T)) :=
          congrArg Prod.fst he
        exact VFCurve.inC_ne_outC hS _ _ (h1.symm.trans h.symm)
      · exact (BA.start_nc hv x).2 h.symm
    · exact (BA.inC_nc k hk x).2 h.symm
  · intro h
    rcases Nat.lt_or_ge (k : ℕ) BA.CA.m with hk | hk
    · exact (BA.outC_nc k hk x).2 h.symm
    · have hk' : k = Fin.last BA.CA.m := Fin.ext (by have := k.isLt; simp; omega)
      subst hk'
      rcases BA.stop with ⟨hu, he⟩ | ⟨hu, -⟩
      · have h1 : BA.CA.arc.outC (Fin.last BA.CA.m) = S.outC (sIdx n (BA.u0 + 1)) :=
          congrArg Prod.fst he
        apply hx hu
        have := VFCurve.outC_injective hS (h.trans h1)
        rw [this, hu]
      · exact (BA.stop_nc hu x).2 h.symm

 
lemma inC_ne_arc (hS : S.IsSimple) {y : Fin (n + 1)}
    (hy : BA.v0 = BA.c + 1 → y ≠ sIdx n (BA.v0 - det (τ.cls A) T)) :
    ∀ k, S.inC y ≠ BA.CA.arc.inC k ∧ S.inC y ≠ BA.CA.arc.outC k := by
  intro k
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos (k : ℕ) with hk | hk
    · have hk0 : k = 0 := Fin.ext hk
      subst hk0
      rcases BA.start with ⟨hv, he⟩ | ⟨hv, -⟩
      · have h1 : BA.CA.arc.inC 0 = S.inC (sIdx n (BA.v0 - det (τ.cls A) T)) :=
          congrArg Prod.fst he
        exact hy hv (VFCurve.inC_injective hS (h.trans h1))
      · exact (BA.start_nc hv y).1 h.symm
    · exact (BA.inC_nc k hk y).1 h.symm
  · intro h
    rcases Nat.lt_or_ge (k : ℕ) BA.CA.m with hk | hk
    · exact (BA.outC_nc k hk y).1 h.symm
    · have hk' : k = Fin.last BA.CA.m := Fin.ext (by have := k.isLt; simp; omega)
      subst hk'
      rcases BA.stop with ⟨-, he⟩ | ⟨hu, -⟩
      · have h1 : BA.CA.arc.outC (Fin.last BA.CA.m) = S.outC (sIdx n (BA.u0 + 1)) :=
          congrArg Prod.fst he
        exact VFCurve.inC_ne_outC hS _ _ (h.trans h1)
      · exact (BA.stop_nc hu y).1 h.symm

 

lemma eS_le_N : BA.CA.eS ≤ BA.CA.N := by
  have := BA.CA.eS_le; have := BA.CA.two_le_N; omega

lemma pt_σ (L : BA.CA.DPos τ) (x : D) :
    L.pt (BA.CA.disc.σ x) = (BA.CA.disc.σ x, (L.pt x).2) :=
  Prod.ext rfl (L.pt_of_vert (BA.CA.disc.vert_σ x))

variable (CD : CylDisc BA.CA)
include CD

 
noncomputable def tix (s : ℕ) : Fin (CD.m' + 1) :=
  ⟨(s + BA.CA.N - BA.CA.eS) % BA.CA.N, by
    rw [CD.hN]; exact Nat.mod_lt _ (by have := BA.CA.two_le_N; omega)⟩

lemma tix_val (s : ℕ) : (BA.tix CD s : ℕ) = (s + BA.CA.N - BA.CA.eS) % BA.CA.N := rfl

lemma c_tix (hS : S.IsSimple) {s : ℕ} (hs : s < BA.CA.N) : CD.c (-BA.tix CD s) = BA.CA.w s := by
  rw [CD.c_eq]
  show BA.CA.w ((BA.CA.r0 + (BA.tix CD s : ℕ)) % BA.CA.N) = _
  rw [BA.tix_val, BA.CA.r0_false (BA.oL_eq hS), (bal_mod (BA.eS_le_N) hs).1]

lemma c_tix_succ (hS : S.IsSimple) {s : ℕ} (hs : s < BA.CA.N) :
    CD.c (-(BA.tix CD s + 1)) = BA.CA.w ((s + 1) % BA.CA.N) := by
  rw [CD.c_eq]
  have hv : ((BA.tix CD s + 1 : Fin (CD.m' + 1)) : ℕ) =
      ((s + BA.CA.N - BA.CA.eS) % BA.CA.N + 1) % BA.CA.N := by
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, BA.tix_val, CD.hN]
  show BA.CA.w ((BA.CA.r0 + ((BA.tix CD s + 1 : Fin (CD.m' + 1)) : ℕ)) % BA.CA.N) = _
  rw [hv, BA.CA.r0_false (BA.oL_eq hS), Nat.add_mod_mod, ← add_assoc,
    (bal_mod (BA.eS_le_N) hs).2]

 
lemma gap_rel (hS : S.IsSimple) (hMs : M.IsSimple) (hZ : S.cut.IsSphere) (L : BA.CA.DPos τ)
    {s : ℕ} (hs : s < BA.CA.N) :
    τ.sface S (τ.cover.α (L.pt (BA.CA.w s))) =
      τ.sface S (L.pt (BA.CA.disc.σ (BA.CA.w ((s + 1) % BA.CA.N)))) := by
  have h := CD.faceLift_gap' L hS hMs hZ (BA.tix CD s)
  have h2 := CD.faceLift_gap L hS hMs hZ (BA.tix CD s)
  rw [h, ← neg_add', BA.c_tix CD hS hs, BA.c_tix_succ CD hS hs] at h2
  exact h2

lemma gap_lift (hS : S.IsSimple) (hMs : M.IsSimple) (hZ : S.cut.IsSphere) (L : BA.CA.DPos τ)
    {s : ℕ} (hs : s < BA.CA.N) :
    CD.faceLift L hS ((CD.K hMs hZ).gap (BA.tix CD s)) =
      τ.sface S (τ.cover.α (L.pt (BA.CA.w s))) := by
  rw [CD.faceLift_gap' L hS hMs hZ, BA.c_tix CD hS hs]

 

 
lemma arc_chain (hS : S.IsSimple) (hMs : M.IsSimple) (hZ : S.cut.IsSphere) (L : BA.CA.DPos τ)
    (h0 : L.pt (BA.CA.arc.outC 0) = (BA.CA.arc.outC 0, (BA.V 0).2)) :
    ∀ k : Fin (BA.CA.m + 1), L.pt (BA.CA.arc.outC k) = (BA.CA.arc.outC k, (BA.V k).2) := by
  have hN := BA.CA.arith
  intro k
  induction k using Fin.induction with
  | zero => simpa using h0
  | succ i ih =>
    have hi := i.isLt
    have hs : (i : ℕ) < BA.CA.N := by omega
    have hrel := BA.gap_rel CD hS hMs hZ L hs
    rw [Nat.mod_eq_of_lt (by omega), BA.CA.w_outC_fin (k := i.castSucc) (by simp),
      BA.CA.w_outC_fin (k := i.succ) (by simp), ih, BA.pt_σ,
      VFArc.cut_σ_outC BA.CA.simple] at hrel
    have e1 : τ.sface S (τ.cover.α (BA.CA.arc.outC i.castSucc, (BA.V (i.castSucc : ℕ)).2)) =
        BA.Z ((i : ℕ) + 1) := by
      have := BA.outC_ccf i.castSucc (by rw [Fin.coe_castSucc]; exact hi)
      rw [Fin.coe_castSucc] at this
      exact this
    have e2 : τ.sface S (S.cut.σ (BA.CA.arc.inC i.succ), (BA.V (i.succ : ℕ)).2) =
        BA.Z ((i : ℕ) + 1) := by
      have := BA.inC_scf i.succ (by simp)
      rw [Fin.val_succ] at this
      rw [Fin.val_succ]
      exact this
    have hz := bal_sface_snd ((e2.trans e1.symm).trans hrel)
    exact Prod.ext rfl hz.symm

 
lemma p_chain (hS : S.IsSimple) (hMs : M.IsSimple) (hZ : S.cut.IsSphere) (L : BA.CA.DPos τ)
    (hL : ∀ k : Fin (BA.CA.m + 1), L.pt (BA.CA.arc.outC k) = (BA.CA.arc.outC k, (BA.V k).2)) :
    ∀ d : ℕ, d ≤ BA.CA.lenR → τ.sface S (τ.cover.α (L.pt (BA.CA.w (BA.CA.m + d)))) =
      τ.lGap S (BA.c + BA.CA.m + d + 1) := by
  obtain ⟨hN, hLS, hRE, heS1, heE1, hKkA⟩ := BA.CA.arith
  have hoL := BA.oL_eq hS
  intro d
  induction d with
  | zero =>
    intro _
    rw [Nat.add_zero, BA.CA.w_outC_fin (k := Fin.last BA.CA.m) (by simp), hL, Fin.val_last]
    rcases BA.stop with ⟨hu, he⟩ | ⟨-, he⟩
    · rw [he]
      show τ.lGap S (BA.u0 + 1) = _
      rw [hu]; push_cast; ring_nf
    · rw [show τ.sface S (τ.cover.α (BA.CA.arc.outC (Fin.last BA.CA.m), (BA.V BA.CA.m).2)) =
        τ.ccf S (BA.CA.arc.outC (Fin.last BA.CA.m), (BA.V BA.CA.m).2) from rfl, he, BA.Zm]
      push_cast; ring_nf
  | succ d ih =>
    intro hd
    have ih' := ih (by omega)
    have hs : BA.CA.m + d < BA.CA.N := by omega
    have hrel := BA.gap_rel CD hS hMs hZ L hs
    rw [ih', Nat.mod_eq_of_lt (by omega)] at hrel
    
    set t := BA.CA.m + BA.CA.lenR - (BA.CA.m + d + 1) + BA.CA.eE with ht
    have hw : BA.CA.w (BA.CA.m + d + 1) = S.outC (BA.CA.pR - (t : Fin (n + 1))) := by
      rw [BA.CA.w_holeR (by omega) (by omega) ht.symm, hoL]
      rfl
    have hnc := BA.outC_ne_arc hS (x := BA.CA.pR - (t : Fin (n + 1))) (by
      intro hu hx
      have heE : BA.CA.eE = 1 := by have := BA.eE_eq; rw [hu] at this; omega
      rw [BA.pR_eq' hS] at hx
      have h0 : ((t : ℕ) : Fin (n + 1)) = 0 := sub_eq_self.1 hx
      exact bal_natCast_ne_zero (n := n) (t := t) (by omega) (by omega) h0)
    have hσ : BA.CA.disc.σ (S.outC (BA.CA.pR - (t : Fin (n + 1)))) =
        M.σ (S.inC (BA.CA.pR - (t : Fin (n + 1)))) := by
      rw [show BA.CA.disc.σ (S.outC (BA.CA.pR - (t : Fin (n + 1)))) =
        S.cut.σ (S.outC (BA.CA.pR - (t : Fin (n + 1)))) from
        VFArc.cut_σ_of_ne (A := BA.CA.arc) hnc, VFCurve.cut_σ_outC hS]
    rw [hw, BA.pt_σ, hσ] at hrel
    obtain ⟨hx, hz⟩ := bal_lGap_inv hS hrel
    rw [show BA.CA.m + (d + 1) = BA.CA.m + d + 1 by omega, hw]
    show τ.sface S (τ.cover.α (S.outC (BA.CA.pR - (t : Fin (n + 1))),
      (L.pt (S.outC (BA.CA.pR - (t : Fin (n + 1))))).2)) = _
    rw [hz, hx, show BA.c + ↑BA.CA.m + ↑(d + 1) + 1 = BA.c + ↑BA.CA.m + ↑d + 1 + 1 by
      push_cast; ring]
    rfl

 
lemma q_chain (hS : S.IsSimple) (hMs : M.IsSimple) (hZ : S.cut.IsSphere) (L : BA.CA.DPos τ)
    (hL : ∀ k : Fin (BA.CA.m + 1), L.pt (BA.CA.arc.outC k) = (BA.CA.arc.outC k, (BA.V k).2)) :
    ∀ j : ℕ, j ≤ n → τ.sface S (τ.cover.α (L.pt (BA.CA.w (BA.CA.N - 1 - j)))) =
      τ.rGap S T (BA.v0 + j - det (τ.cls A) T) := by
  obtain ⟨hN, hLS, hRE, heS1, heE1, hKkA⟩ := BA.CA.arith
  have hoL := BA.oL_eq hS
  have heS := BA.eS_eq
  intro j
  induction j with
  | zero =>
    intro _
    have hs : BA.CA.N - 1 - 0 < BA.CA.N := by omega
    rw [BA.gap_rel CD hS hMs hZ L hs, show (BA.CA.N - 1 - 0 + 1) % BA.CA.N = 0 by
      rw [show BA.CA.N - 1 - 0 + 1 = BA.CA.N by omega, Nat.mod_self],
      BA.CA.w_outC_fin (k := 0) (by simp), BA.pt_σ, VFArc.cut_σ_outC BA.CA.simple, hL 0,
      Fin.val_zero]
    show τ.scf S (BA.CA.arc.inC 0, (BA.V 0).2) = _
    rcases BA.start with ⟨hv, he⟩ | ⟨hv, he⟩
    · rw [he]
      show τ.sface S (S.cut.σ (S.inC _), _) = _
      rw [VFCurve.cut_σ_inC hS, show BA.v0 + ((0 : ℕ) : ℤ) - det (τ.cls A) T =
        BA.v0 - det (τ.cls A) T by push_cast; ring]
      rfl
    · rw [he, BA.Z0, hv, show BA.c + ((0 : ℕ) : ℤ) - det (τ.cls A) T =
        BA.c - det (τ.cls A) T by push_cast; ring]
  | succ j ih =>
    intro hj
    have ih' := ih (by omega)
    have hs : BA.CA.N - 1 - (j + 1) < BA.CA.N := by omega
    have hrel := BA.gap_rel CD hS hMs hZ L hs
    rw [show (BA.CA.N - 1 - (j + 1) + 1) % BA.CA.N = BA.CA.N - 1 - j by
      rw [Nat.mod_eq_of_lt (by omega)]; omega] at hrel
    
    set t := BA.CA.N - 1 - (BA.CA.N - 1 - j) + BA.CA.eS with ht
    have hw : BA.CA.w (BA.CA.N - 1 - j) = S.inC (BA.CA.pL + 1 + (t : Fin (n + 1))) := by
      rw [BA.CA.w_holeL (by omega) ht.symm, hoL]
      rfl
    have hnc := BA.inC_ne_arc hS (y := BA.CA.pL + 1 + (t : Fin (n + 1))) (by
      intro hv hy
      have heS1' : BA.CA.eS = 1 := by rw [hv] at heS; omega
      rw [BA.pL_eq' hS, hv, show BA.c + 1 - det (τ.cls A) T = BA.c - det (τ.cls A) T + 1 by ring,
        sIdx_succ] at hy
      have h0 : ((t : ℕ) : Fin (n + 1)) = 0 := add_left_cancel (a := sIdx n (BA.c - det (τ.cls A) T) + 1) (by rw [add_zero]; exact hy)
      exact bal_natCast_ne_zero (n := n) (t := t) (by omega) (by omega) h0)
    have hσ : BA.CA.disc.σ (S.inC (BA.CA.pL + 1 + (t : Fin (n + 1)))) =
        M.σ (S.outC (BA.CA.pL + 1 + (t : Fin (n + 1)))) := by
      rw [show BA.CA.disc.σ (S.inC (BA.CA.pL + 1 + (t : Fin (n + 1)))) =
        S.cut.σ (S.inC (BA.CA.pL + 1 + (t : Fin (n + 1)))) from
        VFArc.cut_σ_of_ne (A := BA.CA.arc) hnc, VFCurve.cut_σ_inC hS]
    rw [hw, BA.pt_σ, hσ] at hrel
    rw [hw] at ih'
    have ih'' : τ.ccf S (S.inC (BA.CA.pL + 1 + (t : Fin (n + 1))),
        (L.pt (S.inC (BA.CA.pL + 1 + (t : Fin (n + 1))))).2) =
        τ.ccf S (S.inC (sIdx n (BA.v0 + j - det (τ.cls A) T + 1)),
          τ.sPos S (BA.v0 + j - det (τ.cls A) T + 1) + T) := by
      rw [← bal_rGap_eq_ccf hS]; exact ih'
    obtain ⟨hy, hz⟩ := bal_ccf_inC_inj hS ih''
    rw [hrel, hz, hy, show BA.v0 + ((j + 1 : ℕ) : ℤ) - det (τ.cls A) T =
      BA.v0 + j - det (τ.cls A) T + 1 by push_cast; ring]
    rfl

 

 
theorem Kk_eq (hS : S.IsSimple) : (CD.Kk : ℤ) = n + 1 + (BA.u0 - BA.v0) := by
  rw [CD.Kk_eq hS]
  push_cast
  rw [BA.a0_eq]

 
theorem align (hS : S.IsSimple) (hMs : M.IsSimple) (hZ : S.cut.IsSphere) :
    ∃ L : BA.CA.DPos τ,
      (∀ (i : ℕ) (hi : i - 1 < (CD.K hMs hZ).n), CD.Kk < n + 1 + i → i ≤ n + 1 →
        CD.faceLift L hS ((CD.K hMs hZ).gap ⟨i - 1, hi⟩) = τ.lGap S (BA.v0 + i)) ∧
      (∀ (j : ℕ) (hj : 2 * CD.Kk + CD.e1 - 1 - j < (CD.K hMs hZ).n), j < n + 1 →
        CD.faceLift L hS ((CD.K hMs hZ).gap ⟨2 * CD.Kk + CD.e1 - 1 - j, hj⟩) =
          τ.rGap S T (BA.v0 + j - det (τ.cls A) T)) := by
  obtain ⟨hN, hLS, hRE, heS1, heE1, hKkA⟩ := BA.CA.arith
  have hNeq := BA.CA.N_eq
  have hm1 := CylDisc.fo_eS_eE hS BA.CA
  have hKk := CD.hKk
  have he1 := CD.he1eq
  have hNm := CD.hN
  have heS := BA.eS_eq
  
  obtain ⟨L0⟩ := BA.CA.exists_dPos CD hZ τ
  set L := L0.shift ((BA.V 0).2 - L0.P (BA.CA.disc.vert (BA.CA.arc.outC 0))) with hLdef
  have h0 : L.pt (BA.CA.arc.outC 0) = (BA.CA.arc.outC 0, (BA.V 0).2) := by
    rw [hLdef, CylArc.DPos.shift_pt]
    congr 1
    abel
  have hL := BA.arc_chain CD hS hMs hZ L h0
  refine ⟨L, fun i hi hlo hhi => ?_, fun j hj hjN => ?_⟩
  · have hiK : i - 1 < CD.m' + 1 := hi
    have hi1 : 1 ≤ i := by omega
    have hidx : (⟨i - 1, hi⟩ : Fin ((CD.K hMs hZ).n)) = BA.tix CD (BA.CA.m + (BA.CA.eS + i - 1 - BA.CA.m)) := by
      apply Fin.ext
      show i - 1 = (BA.tix CD _ : ℕ)
      rw [BA.tix_val, show BA.CA.m + (BA.CA.eS + i - 1 - BA.CA.m) + BA.CA.N - BA.CA.eS =
        (i - 1) + BA.CA.N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hidx, BA.gap_lift CD hS hMs hZ L (by omega),
      BA.p_chain CD hS hMs hZ L hL _ (by omega)]
    congr 1
    have : ((BA.CA.eS + i - 1 - BA.CA.m : ℕ) : ℤ) = BA.CA.eS + i - 1 - BA.CA.m := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [this]
    linarith
  · have hidx : (⟨2 * CD.Kk + CD.e1 - 1 - j, hj⟩ : Fin ((CD.K hMs hZ).n)) =
        BA.tix CD (BA.CA.N - 1 - j) := by
      apply Fin.ext
      show 2 * CD.Kk + CD.e1 - 1 - j = (BA.tix CD _ : ℕ)
      rw [BA.tix_val, show BA.CA.N - 1 - j + BA.CA.N - BA.CA.eS =
        (BA.CA.N - 1 - j - BA.CA.eS) + BA.CA.N by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hidx, BA.gap_lift CD hS hMs hZ L (by omega), BA.q_chain CD hS hMs hZ L hL j (by omega)]

 

theorem hdist (hS : S.IsSimple) (hMs : M.IsSimple) (hZ : S.cut.IsSphere) {s e : ℕ}
    (hs0 : CD.Kk < n + 1 + s) (heN : e ≤ n + 1)
    (hred : ∀ i j : ℕ, s ≤ i → i ≤ j → j < e →
      ∀ p : (τ.stripGraph S).Walk (τ.lGap S (BA.v0 + i)) (τ.rGap S T (BA.v0 + j - det (τ.cls A) T)),
        (j : ℤ) - i + 2 ≤ p.length) :
    ∀ (i j : ℕ) (hi : i - 1 < (CD.K hMs hZ).n)
      (hj : 2 * CD.Kk + CD.e1 - 1 - j < (CD.K hMs hZ).n), s ≤ i → i ≤ j → j < e →
      (j : ℤ) - i + 2 ≤ (CD.K hMs hZ).faceDist ((CD.K hMs hZ).gap ⟨i - 1, hi⟩)
        ((CD.K hMs hZ).gap ⟨2 * CD.Kk + CD.e1 - 1 - j, hj⟩) := by
  obtain ⟨L, hp, hq⟩ := BA.align CD hS hMs hZ
  intro i j hi hj hsi hij hje
  obtain ⟨w, hw⟩ := CD.exists_strip_walk_faceDist L hS hMs hZ ((CD.K hMs hZ).gap ⟨i - 1, hi⟩)
    ((CD.K hMs hZ).gap ⟨2 * CD.Kk + CD.e1 - 1 - j, hj⟩)
  have h1 := hred i j hsi hij hje
    (w.copy (hp i hi (by omega) (by omega)) (hq j hj (by omega)))
  rw [SimpleGraph.Walk.length_copy] at h1
  have h2 : (w.length : ℤ) ≤ ((CD.K hMs hZ).faceDist ((CD.K hMs hZ).gap ⟨i - 1, hi⟩)
      ((CD.K hMs hZ).gap ⟨2 * CD.Kk + CD.e1 - 1 - j, hj⟩) : ℤ) := by exact_mod_cast hw
  linarith

end BlueArc

end GNW.CMap.TorusCoords
end Source_TorusFiveBlueArcAlign

section Source_TorusFiveRedBlueAlign
open Equiv Function


namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

 

namespace TorusCoords

variable {τ : M.TorusCoords}

lemma rba_sIdx_add_mul (k t : ℤ) : sIdx n (k + t * (n + 1)) = sIdx n k := by
  apply Fin.ext
  have h1 := sIdx_val n (k + t * (n + 1))
  have h2 := sIdx_val n k
  rw [Int.add_mul_emod_self_right] at h1
  exact_mod_cast h1.trans h2.symm

lemma rba_sIdx_fin (q : Fin (n + 1)) : sIdx n (q.val : ℤ) = q := by
  apply Fin.ext
  have h1 := sIdx_val n (q.val : ℤ)
  rw [Int.emod_eq_of_lt (by positivity) (by have := q.isLt; omega)] at h1
  exact_mod_cast h1

lemma rba_sPos_add_mul (k t : ℤ) :
    τ.sPos S (k + t * (n + 1)) = τ.sPos S k + t • τ.curveCls S := by
  unfold sPos
  have hN : ((n : ℤ) + 1) ≠ 0 := by omega
  rw [Int.add_mul_emod_self_right, Int.add_mul_ediv_right _ _ hN, add_smul]
  abel

lemma rba_lGap_of_pos (k t : ℤ) :
    τ.sface S (τ.cover.α (S.outC (sIdx n k), τ.sPos S k + t • τ.curveCls S)) =
      τ.lGap S (k + t * (n + 1)) := by
  unfold lGap
  rw [rba_sIdx_add_mul, rba_sPos_add_mul]

lemma rba_rGap_inC (hS : S.IsSimple) (T : ℤ × ℤ) (k : ℤ) :
    τ.sface S (τ.cover.α (S.inC (sIdx n (k + 1)), τ.sPos S (k + 1) + T)) = τ.rGap S T k := by
  refine Prod.ext ?_ ?_
  · rw [rGap_fst, lGap_fst_eq, shiftFace_face]
    show τ.cover.face (τ.cover.α (S.inC (sIdx n (k + 1)), τ.sPos S (k + 1) + T)) = _
    rw [← τ.cover.cornerFace_eq]
    rfl
  · rw [rGap_snd hS]
    show S.cut.face (M.α (S.inC (sIdx n (k + 1)))) = S.cut.cornerFace (S.inC 0)
    rw [← VFCurve.cut_cornerFace_inC hS (sIdx n (k + 1)) 0]
    exact (S.cut.cornerFace_eq _).symm

lemma rba_rGap_shift (T : ℤ × ℤ) (k t : ℤ) :
    τ.rGap S (T + t • τ.curveCls S) k = τ.rGap S T (k + t * (n + 1)) := by
  unfold rGap
  rw [rba_sIdx_add_mul, rba_sPos_add_mul,
    show τ.sPos S k + (T + t • τ.curveCls S) = τ.sPos S k + t • τ.curveCls S + T by abel]

lemma rba_height_lGap {C : Finset D} {ψ : τ.cover.Face → ℤ} (hC : τ.IsHeight C ψ)
    (hS : S.IsSimple) (hpos : PosCross S C) (k : ℤ) :
    ψ (τ.lGap S k).1 = ψ (τ.lGap S 0).1 + k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [hC.lGap_succ hS hpos, ih]; ring
  | pred k ih =>
    have h := hC.lGap_succ hS hpos (-(k : ℤ) - 1)
    rw [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by ring, ih] at h
    linarith

lemma rba_decomp {T Γ : ℤ × ℤ} (h : det T Γ = 1) (X : ℤ × ℤ) :
    X = det X Γ • T + det T X • Γ := by
  unfold det at h ⊢
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; linear_combination (-X.1) * h
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; linear_combination (-X.2) * h

end TorusCoords

 

 
def copyVal (Kk e1 j : ℕ) : ℤ :=
  if j < Kk then 1 else if j < Kk + e1 then 0 else if j < 2 * Kk + e1 then -1 else 0

namespace CylDisc

variable {CA : CylArc S} (CD : CylDisc CA)

lemma hHL {d : D} (hs : CA.Split d) (hH : CA.High d) (hL : CA.Low d) : False := by
  rcases hs with ⟨i, hi⟩ | ⟨k, hk⟩
  · exact hL.1 i hi (hH.1 i hi)
  · exact hL.2 k hk (hH.2 k hk)

theorem copy_flow {τ : M.TorusCoords} (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A)
    (j : Fin (CD.m' + 1)) :
    ∑ y ∈ Finset.univ.filter (fun y => CA.disc.vert y = CA.disc.vert (CD.c (-j))), M.flow A y =
      copyVal CD.Kk CD.e1 j.val := by
  classical
  have hsplit : CA.Split (CD.c (-j)) := CD.term_split _
  
  obtain ⟨dp, hdpA, hdpv⟩ : ∃ dp ∈ A, M.vert dp = M.vert (CD.c (-j)) := by
    rcases hsplit with ⟨i, hi⟩ | ⟨k, hk⟩
    · obtain ⟨⟨d, hdA, hds⟩, -, -⟩ := TorusCoords.tight_local hτ hA S hSN i
      exact ⟨d, hdA, (VFCurve.mem_sector_vert hds).trans hi.symm⟩
    · have hvk : M.vert (CD.c (-j)) = M.vert (CA.arc.inC k) := VFCurve.vert_eq_of_cut_vert_eq hk
      by_cases hS0 : ∃ i, M.vert (CA.arc.inC k) = S.vertex i
      · obtain ⟨i, hi⟩ := hS0
        obtain ⟨⟨d, hdA, hds⟩, -, -⟩ := TorusCoords.tight_local hτ hA S hSN i
        exact ⟨d, hdA, (VFCurve.mem_sector_vert hds).trans (hi.symm.trans hvk.symm)⟩
      · push Not at hS0
        obtain ⟨d, hdA, hdv⟩ := hpos.2.2 k hS0
        exact ⟨d, hdA, VFCurve.vert_eq_of_cut_vert_eq (hdv.trans hk.symm)⟩
  obtain ⟨e, heA, hev⟩ : ∃ e ∈ A, M.head e = M.vert (CD.c (-j)) :=
    (hA.exists_head_iff _).2 ⟨dp, hdpA, hdpv⟩
  have hHdp : CA.High dp :=
    ⟨fun i hi => (TorusCoords.tight_local hτ hA S hSN i).2.1 dp hdpA hi,
     fun k hk => hpos.1 k dp hdpA hk⟩
  have hLe : CA.Low (M.α e) :=
    ⟨fun i hi => (TorusCoords.tight_local hτ hA S hSN i).2.2 e heA hi,
     fun k hk => hpos.2.1 k e heA hk⟩
  have hsdp : CA.Split dp := (CA.split_iff_of_vert_eq hdpv).2 hsplit
  have hse : CA.Split (M.α e) := (CA.split_iff_of_vert_eq hev).2 hsplit
  
  have hflow : ∀ y ∈ Finset.univ.filter (fun y => CA.disc.vert y = CA.disc.vert (CD.c (-j))),
      M.flow A y = (if y = dp then 1 else 0) - (if y = M.α e then 1 else 0) := by
    intro y hy
    have hyv : M.vert y = M.vert (CD.c (-j)) :=
      CA.vert_eq_of_disc_vert_eq (Finset.mem_filter.1 hy).2
    unfold CMap.flow
    congr 1
    · by_cases h : y = dp
      · rw [ite_eq_left (h ▸ hdpA), ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right]
        intro hyA
        exact h (hA.out_unique hyA hdpA (hyv.trans hdpv.symm))
    · by_cases h : y = M.α e
      · rw [ite_eq_left (by rw [h, M.α_α']; exact heA), ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right]
        intro hyA
        apply h
        have := hA.in_unique hyA heA (by
          show M.vert (M.α (M.α y)) = M.head e
          rw [M.α_α', hyv, hev])
        rw [← this, M.α_α']
  rw [Finset.sum_congr rfl hflow, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  unfold copyVal
  by_cases h1 : j.val < CD.Kk
  · rw [ite_eq_left h1, ite_eq_left (CD.high_all j h1 dp hdpv hHdp), ite_eq_right]
    · norm_num
    · intro hin
      exact hHL hse (CD.high j h1 _ hin) hLe
  rw [ite_eq_right h1]
  by_cases h2 : j.val < CD.Kk + CD.e1
  · rw [ite_eq_left h2, ite_eq_right, ite_eq_right]
    · norm_num
    · intro hin
      exact (CD.mixed j (Or.inl ⟨by omega, h2⟩) _ hin).2 hLe
    · intro hin
      exact (CD.mixed j (Or.inl ⟨by omega, h2⟩) _ hin).1 hHdp
  rw [ite_eq_right h2]
  by_cases h3 : j.val < 2 * CD.Kk + CD.e1
  · rw [ite_eq_left h3, ite_eq_right, ite_eq_left (CD.low_all j (by omega) h3 (M.α e) hev hLe)]
    · norm_num
    · intro hin
      exact hHL hsdp hHdp (CD.low j (by omega) h3 _ hin)
  · rw [ite_eq_right h3, ite_eq_right, ite_eq_right]
    · norm_num
    · intro hin
      exact (CD.mixed j (Or.inr (by omega)) _ hin).2 hLe
    · intro hin
      exact (CD.mixed j (Or.inr (by omega)) _ hin).1 hHdp

 

variable {τ : M.TorusCoords}

 
lemma sum_copy_σ (j : Fin (CD.m' + 1)) (f : D → ℤ) :
    ∑ y ∈ Finset.univ.filter (fun y => CA.disc.vert y = CA.disc.vert (CD.c (-j))), f (CA.disc.σ y) =
      ∑ y ∈ Finset.univ.filter (fun y => CA.disc.vert y = CA.disc.vert (CD.c (-j))), f y := by
  refine Finset.sum_nbij' (CA.disc.σ) (CA.disc.σ.symm) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    rw [CA.disc.vert_σ]; exact ha
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    have := CA.disc.vert_σ (CA.disc.σ.symm a)
    rw [Equiv.apply_symm_apply] at this
    rw [← this]; exact ha
  · intro a _; simp
  · intro a _; simp

 
theorem height_step (hS : S.IsSimple) (hMs : M.IsSimple) (hZ : S.cut.IsSphere) {A : Finset D}
    {ψ : τ.cover.Face → ℤ} (hψ : τ.IsHeight A ψ) (L : CA.DPos τ) (j : Fin (CD.m' + 1)) :
    ψ (CD.faceLift L hS ((CD.K hMs hZ).gap j)).1 =
      ψ (CD.faceLift L hS ((CD.K hMs hZ).gap (j - 1 : Fin (CD.m' + 1)))).1 +
        ∑ y ∈ Finset.univ.filter (fun y => CA.disc.vert y = CA.disc.vert (CD.c (-j))),
          M.flow A y := by
  classical
  have hcv := CD.hcv
  rw [CD.faceLift_gap' L hS hMs hZ j, CD.faceLift_gap L hS hMs hZ (j - 1),
    show -(j - 1) - 1 = -j by rw [neg_sub, sub_sub_cancel_left]]
  set z := L.P (CA.disc.vert (CD.c (-j))) with hz
  set x₀ := CA.disc.σ (CD.c (-j)) with hx₀
  have hpt0 : L.pt x₀ = (x₀, z) := by
    show (x₀, L.P (CA.disc.vert x₀)) = (x₀, z)
    rw [hx₀, CA.disc.vert_σ]
  have hptc : L.pt (CD.c (-j)) = (CD.c (-j), z) := rfl
  rw [hpt0, hptc]
  show ψ (τ.cover.face (τ.cover.α (CD.c (-j), z))) = ψ (τ.cover.face (x₀, z)) + _
  rw [← τ.cover.cornerFace_eq]
  
  set H : D → ℤ := fun y => ψ (τ.cover.cornerFace (y, z)) with hH
  have hHσ : ∀ y, H (M.σ y) = H y + M.flow A (M.σ y) := fun y => hψ.rot (y, z)
  set C := Finset.univ.filter (fun y => CA.disc.vert y = CA.disc.vert (CD.c (-j))) with hC
  have hcC : CD.c (-j) ∈ C := by simp [hC]
  have hterm : ∀ y ∈ C, y ≠ CD.c (-j) →
      H (CA.disc.σ y) - H y - M.flow A (CA.disc.σ y) = 0 := by
    intro y hy hne
    have hnot : ∀ i, CD.c i ≠ y := by
      intro i hi
      apply hne
      have h1 : CA.disc.vert (CD.c i) = CA.disc.vert (CD.c (-j)) := by
        rw [hi]; exact (Finset.mem_filter.1 hy).2
      have := hcv h1
      rw [← hi, this]
    rw [CD.disc_σ_eq hS hnot, hHσ]
    ring
  have hsum := Finset.sum_eq_single_of_mem (CD.c (-j)) hcC hterm
  have e1 : ∑ y ∈ C, (H (CA.disc.σ y) - H y - M.flow A (CA.disc.σ y)) =
      -∑ y ∈ C, M.flow A y := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, CD.sum_copy_σ j H, CD.sum_copy_σ j]
    ring
  rw [e1] at hsum
  have hx0 : H x₀ = ψ (τ.cover.face (x₀, z)) + M.flow A x₀ := by
    show ψ (τ.cover.face (τ.cover.σ (x₀, z))) = _
    rw [TorusCoords.cover_σ_apply]
    exact TorusCoords.rbc_face_σ hψ x₀ z
  show H (CD.c (-j)) = _
  rw [← hx₀] at hsum
  linarith

 
lemma stripVal_step {Kk e1 e2 m' : ℕ} (hn : m' + 1 = 2 * Kk + e1 + e2) (he1 : e1 ≤ 1)
    (he2 : e2 ≤ 1) (_hK : 1 ≤ Kk) {t : ℕ} (ht : t + 1 ≤ m') :
    stripVal Kk e1 (t + 1) = stripVal Kk e1 t + copyVal Kk e1 (t + 1) := by
  unfold stripVal copyVal
  split_ifs <;> push_cast <;> omega

 
theorem height_gap {τ : M.TorusCoords} (hτ : τ.IsGood) (hS : S.IsSimple) (hMs : M.IsSimple)
    (hZ : S.cut.IsSphere) {A : Finset D} (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A)
    {ψ : τ.cover.Face → ℤ} (hψ : τ.IsHeight A ψ) (L : CA.DPos τ) :
    ∃ κ : ℤ, ∀ j : Fin (CD.m' + 1),
      ψ (CD.faceLift L hS ((CD.K hMs hZ).gap j)).1 = κ + stripVal CD.Kk CD.e1 j.val := by
  have hK : 1 ≤ CD.Kk := by rw [CD.Kk_eq hS]; omega
  refine ⟨ψ (CD.faceLift L hS ((CD.K hMs hZ).gap (0 : Fin (CD.m' + 1)))).1 - 1, fun j => ?_⟩
  obtain ⟨t, ht⟩ := j
  induction t with
  | zero =>
    show _ = _ + stripVal CD.Kk CD.e1 0
    rw [show stripVal CD.Kk CD.e1 0 = 1 by unfold stripVal; rw [ite_eq_left (by omega)]; rfl]
    have : (⟨0, ht⟩ : Fin (CD.m' + 1)) = 0 := rfl
    rw [this]; ring
  | succ t ih =>
    have ih' := ih (by omega)
    have hstep := CD.height_step hS hMs hZ hψ L ⟨t + 1, ht⟩
    have hprev : (⟨t + 1, ht⟩ : Fin (CD.m' + 1)) - 1 = ⟨t, by omega⟩ := by
      apply Fin.ext
      rw [Fin.coe_sub_one, ite_eq_right (by intro h; simp [Fin.ext_iff] at h)]
      simp
    rw [hprev, ih', CD.copy_flow hτ hA hSN hpos] at hstep
    rw [hstep]
    show _ = _ + stripVal CD.Kk CD.e1 (t + 1)
    rw [stripVal_step CD.hn CD.he1 CD.he2 hK (by have := CD.hn; omega)]
    ring

 

 
theorem exists_align (hτ : τ.IsGood) (hZc : τ.ZeroClassBd) (hS : S.IsSimple) (hMs : M.IsSimple)
    (hZ : S.cut.IsSphere) {A B : Finset D} (hA : M.IsFamily A) (hB : M.IsFamily B)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    (hSB : det (τ.cls B) (τ.curveCls S) = det (τ.cls A) (τ.curveCls S))
    (hd : τ.cls A - τ.cls B = τ.curveCls S) {T : ℤ × ℤ} (hTΓ : det T (τ.curveCls S) = 1)
    (hpos : CA.APos A) :
    ∃ (L : CA.DPos τ) (c : ℤ),
      (∀ (i : ℕ) (hi : i - 1 < CD.m' + 1), CD.Kk < n + 1 + i → i ≤ n + 1 →
        CD.faceLift L hS ((CD.K hMs hZ).gap (⟨i - 1, hi⟩ : Fin (CD.m' + 1))) = τ.lGap S (c + i)) ∧
      (∀ (j : ℕ) (hj : 2 * CD.Kk + CD.e1 - 1 - j < CD.m' + 1),
        CD.Kk < n + 1 + (j + 1) → j + 1 ≤ n + 1 →
        CD.faceLift L hS ((CD.K hMs hZ).gap (⟨2 * CD.Kk + CD.e1 - 1 - j, hj⟩ : Fin (CD.m' + 1))) =
          τ.rGap S T (c + j - det (τ.cls A) T)) := by
  classical
  have hSNB : ((n + 1 : ℕ) : ℤ) = det (τ.cls B) (τ.curveCls S) := hSN.trans hSB.symm
  have hbL : CA.bL = S.hIn :=
    rbc_bL hZ hτ hS hA hB hSN hSB (d := 1) (by rw [one_smul]; exact hd) one_pos CA hpos
  obtain ⟨-, -, -, -, hE3'⟩ := CD.order hS
  obtain ⟨r₀, r₁, hE⟩ := hE3' hbL
  
  obtain ⟨L₀⟩ := CA.exists_dPos CD hZ τ
  set d₀ := S.outC (sIdx n 0) with hd₀
  set L := L₀.shift (τ.sPos S 0 - L₀.P (CA.disc.vert d₀)) with hL
  have hL0 : L.pt d₀ = (d₀, τ.sPos S 0) := by
    rw [hL, CylArc.DPos.shift_pt]
    congr 1; abel
  have hbase : τ.InStripD S (L.pt d₀) := by
    have h0 : τ.InStripD S (τ.sBase S) := Relation.ReflTransGen.refl
    have h := h0.α
    rw [TorusCoords.sBase, τ.cover.α_α] at h
    rw [hL0]; exact h
  have hall : ∀ d, τ.InStripD S (L.pt d) := L.inStripD_pt hZ hbase
  
  obtain ⟨ψA, hψA1, hψA2⟩ := TorusCoords.exists_height hτ A hA.balanced
  obtain ⟨ψB, hψB1, hψB2⟩ := TorusCoords.exists_height hτ B hB.balanced
  have hψA : τ.IsHeight A ψA := ⟨hψA1, hψA2⟩
  have hψB : τ.IsHeight B ψB := ⟨hψB1, hψB2⟩
  have hpA : TorusCoords.PosCross S A := fun i => hb_sum_sector hτ hA hSN i
  have hpB : TorusCoords.PosCross S B := fun i => hb_sum_sector hτ hB hSNB i
  obtain ⟨κ, hκ⟩ := CD.height_gap hτ hS hMs hZ hA hSN hpos hψA L
  
  obtain ⟨g, hg, hgd⟩ := rbc_cylPot hZ hτ hS hA hB hSN hSB (d := 1) (by rw [one_smul]; exact hd)
  have hconst : ∀ p, τ.InStripD S p →
      TorusCoords.rbcG (S := S) ψA ψB g p = TorusCoords.rbcG (S := S) ψA ψB g (τ.sBase S) :=
    fun p hp => TorusCoords.rbcG_cylReach hS hψA hψB hpA hpB hg hp
  have hdet : det (τ.cls A) (τ.cls B) ≠ 0 := by
    have hB' : τ.cls B = τ.cls A - τ.curveCls S := by rw [← hd]; abel
    rw [hB', GNW.det_sub_right, GNW.det_self, zero_sub, ← hSN]
    push_cast
    omega
  set c := κ - ψA (τ.lGap S 0).1 with hc
  have hKk := CD.Kk_eq hS
  refine ⟨L, c, ?_, ?_⟩
  · 
    intro i hi h1 h2
    have hi' : 2 * CD.Kk + CD.e1 - i < CD.m' + 1 := by have := CD.hn; omega
    have he := (hE i hi hi' h1 h2).1
    set q : Fin (n + 1) := ⟨(r₀ + i) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ with hq
    rw [CD.faceLift_gap' L hS hMs hZ, he]
    have hp : τ.InStripD S (S.outC (sIdx n (q.val : ℤ)), τ.sPos S (q.val : ℤ)) := by
      have h0 : τ.InStripD S (τ.cover.α (S.outC (sIdx n (q.val : ℤ)), τ.sPos S (q.val : ℤ))) :=
        TorusCoords.sr_cylReach_lgap (τ := τ) hS (τ.sPos_succ S) (q.val : ℤ)
      have h := h0.α
      rwa [τ.cover.α_α] at h
    obtain ⟨t, ht⟩ := TorusCoords.InStripD.eq_shift hτ hZc hS hA.balanced hB.balanced hdet hTΓ
      hp (hall (S.outC q)) (by rw [TorusCoords.rba_sIdx_fin]; rfl)
    have hpt : L.pt (S.outC q) =
        (S.outC (sIdx n (q.val : ℤ)), τ.sPos S (q.val : ℤ) + t • τ.curveCls S) := by
      rw [TorusCoords.rba_sIdx_fin]
      exact Prod.ext rfl ht
    rw [hpt, TorusCoords.rba_lGap_of_pos]
    congr 1
    
    have hh := hκ ⟨i - 1, hi⟩
    rw [CD.faceLift_gap' L hS hMs hZ, he, hpt, TorusCoords.rba_lGap_of_pos,
      TorusCoords.rba_height_lGap hψA hS hpA] at hh
    have hsv : stripVal CD.Kk CD.e1 (i - 1) = i := by
      unfold stripVal
      rw [ite_eq_left (by omega)]
      omega
    rw [hsv] at hh
    linarith
  · 
    intro j hj h1 h2
    have hj1 : j + 1 - 1 < CD.m' + 1 := by have := CD.hn; omega
    have hj2 : 2 * CD.Kk + CD.e1 - (j + 1) < CD.m' + 1 := by have := CD.hn; omega
    have he := (hE (j + 1) hj1 hj2 h1 h2).2
    have hJ : (⟨2 * CD.Kk + CD.e1 - 1 - j, hj⟩ : Fin (CD.m' + 1)) =
        ⟨2 * CD.Kk + CD.e1 - (j + 1), hj2⟩ := Fin.ext (by simp only; omega)
    set q : Fin (n + 1) := ⟨(r₁ + (j + 1)) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ with hq
    set k : ℤ := (q.val : ℤ) with hk
    set T' : ℤ × ℤ := (L.pt (S.inC q)).2 - τ.sPos S k with hT'
    have hpt : L.pt (S.inC q) = (S.inC (sIdx n ((k - 1) + 1)), τ.sPos S ((k - 1) + 1) + T') := by
      rw [sub_add_cancel, hk, TorusCoords.rba_sIdx_fin]
      refine Prod.ext rfl ?_
      show (L.pt (S.inC q)).2 = τ.sPos S k + ((L.pt (S.inC q)).2 - τ.sPos S k)
      abel
    have hgapR : CD.faceLift L hS
        ((CD.K hMs hZ).gap (⟨2 * CD.Kk + CD.e1 - 1 - j, hj⟩ : Fin (CD.m' + 1))) =
        τ.rGap S T' (k - 1) := by
      rw [hJ, CD.faceLift_gap' L hS hMs hZ, he, hpt, TorusCoords.rba_rGap_inC hS]
    
    have hR0 : τ.InStripD S (τ.cover.α (L.pt (S.inC q))) := (hall _).α
    have hG := hconst _ hR0
    have hGsface : ∀ p : D × ℤ × ℤ, TorusCoords.rbcG (S := S) ψA ψB g p =
        ψA (τ.sface S p).1 - ψB (τ.sface S p).1 - g (τ.sface S p).2 := fun _ => rfl
    rw [hGsface, hGsface] at hG
    have hRface : τ.sface S (τ.cover.α (L.pt (S.inC q))) = τ.rGap S T' (k - 1) := by
      rw [hpt, TorusCoords.rba_rGap_inC hS]
    have hbaseface : τ.sface S (τ.sBase S) = τ.lGap S 0 := rfl
    rw [hRface, hbaseface, TorusCoords.rGap_snd hS, TorusCoords.lGap_snd hS] at hG
    rw [hψA.rGap, hψB.rGap, TorusCoords.rba_height_lGap hψA hS hpA,
      TorusCoords.rba_height_lGap hψB hS hpB] at hG
    have hgd' : g (S.cut.cornerFace (S.outC 0)) - g (S.cut.cornerFace (S.inC 0)) = 1 := hgd
    have hdetAB : det (τ.cls A) T' - det (τ.cls B) T' = det (τ.curveCls S) T' := by
      rw [← hd]; unfold det; simp only [Prod.fst_sub, Prod.snd_sub]; ring
    have hT'1 : det T' (τ.curveCls S) = 1 := by
      have : det (τ.curveCls S) T' = -det T' (τ.curveCls S) := by unfold det; ring
      linarith
    
    have hT'eq : T' = T + det T (T' - T) • τ.curveCls S := by
      have h0 : det (T' - T) (τ.curveCls S) = 0 := by
        have : det (T' - T) (τ.curveCls S) = det T' (τ.curveCls S) - det T (τ.curveCls S) := by
          unfold det; simp only [Prod.fst_sub, Prod.snd_sub]; ring
        rw [this, hT'1, hTΓ, sub_self]
      have := TorusCoords.rba_decomp hTΓ (T' - T)
      rw [h0, zero_smul, zero_add] at this
      rw [← this]; abel
    rw [hgapR, hT'eq, TorusCoords.rba_rGap_shift]
    congr 1
    
    have hh := hκ ⟨2 * CD.Kk + CD.e1 - 1 - j, hj⟩
    rw [hgapR, hT'eq, TorusCoords.rba_rGap_shift, hψA.rGap, TorusCoords.rba_height_lGap hψA hS hpA]
      at hh
    have hsv : stripVal CD.Kk CD.e1 (2 * CD.Kk + CD.e1 - 1 - j) = j := by
      unfold stripVal
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      omega
    rw [hsv] at hh
    linarith

end CylDisc

end GNW.CMap
end Source_TorusFiveRedBlueAlign

section Source_TorusSixMain
open Equiv Function Fin.NatCast


namespace GNW.CMap.TorusCoords

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

 
theorem exists_mem_of_posCross {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ}
    {S : M.VFCurve n} {Q : Finset D} (h : PosCross S Q) (i : Fin (n + 1)) :
    ∃ d ∈ Q, M.vert d = S.vertex i := by
  classical
  by_contra hcon
  push Not at hcon
  have h1 := h i
  have hle : ∑ d ∈ S.sector i, M.flow Q d ≤ 0 := by
    apply Finset.sum_nonpos
    intro d hd
    have hdQ : d ∉ Q := fun hdQ => hcon d hdQ (VFCurve.mem_sector_vert hd)
    unfold CMap.flow
    rw [if_neg hdQ]
    split_ifs <;> norm_num
  omega

 
theorem six_hamiltonian_core (h4 : G.IsKVertexConnected 4) (hnp : ¬ G.IsPlanar)
    (ρ : G.RotationSystem) (hT : ρ.toCMap.IsTorus) {τ : ρ.toCMap.TorusCoords} (hτ : τ.IsGood)
    (hZ : τ.ZeroClassBd) (E : SixData τ)
    (hlay : ∀ CA : CylArc E.S, CA.bL = E.S.hOut → CA.bR = E.S.hIn →
      ∃ CD : CylDisc CA, Nonempty CD.Layout) :
    G.IsHamiltonian := by
  obtain ⟨Q, hQh, hQf, hQ1, hQpos, hIsH, hQL, hQR, hQlev⟩ := E.exists_levelCycle hτ hZ hT
  obtain ⟨CA, hbL, hbR, p, hpm, hup, hdown⟩ :=
    E.exists_peakArc hτ hZ hT hQf hQ1 hQpos hIsH hQL hQR hQlev
  have hZcyl : E.S.cut.IsSphere := cut_isSphere_of_tight hT hτ E.hA E.hS E.tight_A
  obtain ⟨CD, ⟨L⟩⟩ := hlay CA hbL hbR
  have hprof : ∀ k, CA.QUp Q k ∨ CA.QDown Q k := by
    intro k
    by_cases hk : k.val ≤ p
    · exact Or.inl (hup k hk)
    · exact Or.inr (hdown k (by omega))
  have hcross := CA.cross_of_profile E.hS hQf hQpos hprof
  have hQS : ∀ i, ∃ d ∈ Q, ρ.toCMap.vert d = E.S.vertex i := exists_mem_of_posCross hQpos
  have hsplit : ∃ d ∈ Q, CA.Split d := by
    obtain ⟨d, hd, hdv⟩ := hQS 0
    exact ⟨d, hd, Or.inl ⟨0, hdv⟩⟩
  obtain ⟨P, hlink, hfix, hsym, hP⟩ :=
    CD.exists_qLinkage (GNW.CMap.toCMap_isSimple ρ) hZcyl hQf hQ1 hsplit hcross
  have hnc : P.NonCrossing := hlink.nonCrossing
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := CD.qSign_layout E.hS hbL hQf hQpos hpm hup hdown L
  have hpeak := CD.peak_not_both E.hS hQf hQ1 ⟨_, (hQS 0).choose_spec.1, 0,
    (hQS 0).choose_spec.2⟩ hQpos hfix hP hsym hpm L
  have hl : P.leaves.card ≤ 3 :=
    leaves_le_three_of_layout P (CD.qSign Q) hfix hsym L.j₀ L.dir L.dir_pm CA.m p L.nR hpm L.size
      s1 s2 s3 s4 s5 s6 s7 s8 hpeak
  exact CylDisc.six_hamiltonian_of_disc h4 hnp ρ E.hS hZcyl CD hQf hQ1 hQS
    (CA.onQ_of_profile E.hS hQf hQpos hprof) hcross hlink hfix hP hnc hl

end GNW.CMap.TorusCoords
end Source_TorusSixMain
