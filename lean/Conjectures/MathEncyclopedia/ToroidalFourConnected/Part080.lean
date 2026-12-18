import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part076
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part077
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_TorusFiveBlueArcStrip
open Equiv Function


namespace GNW.CMap.TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}

namespace BlueCtx

variable {τ : M.TorusCoords} (C : BlueCtx τ)

 
def Cand (lo hi : ℤ) (m : ℕ) : Prop :=
  ∃ (Z : ℕ → τ.SFace C.S) (V : ℕ → D × ℤ × ℤ) (c : ℤ), τ.InStrip C.S (Z 0) ∧
    (∀ k ≤ m, τ.AtV C.S (Z k) (V k) ∧ τ.AtV C.S (Z (k + 1)) (V k)) ∧
    (∀ k ≤ m + 1, C.ψ (Z k).1 = c + k) ∧ (Z 0).2 = C.S.hIn ∧ (Z (m + 1)).2 = C.S.hOut ∧
    lo ≤ c ∧ c + m + 1 ≤ hi

 
structure BStrip where
  m : ℕ
  Z : ℕ → τ.SFace C.S
  V : ℕ → D × ℤ × ℤ
  c : ℤ
  inStrip0 : τ.InStrip C.S (Z 0)
  atL : ∀ k ≤ m, τ.AtV C.S (Z k) (V k)
  atR : ∀ k ≤ m, τ.AtV C.S (Z (k + 1)) (V k)
  up : ∀ k ≤ m + 1, C.ψ (Z k).1 = c + k
  hm : m + 1 ≤ C.n
  start : (Z 0).2 = C.S.hIn
  stop : (Z (m + 1)).2 = C.S.hOut
  hole : ∀ k, 1 ≤ k → k ≤ m → (Z k).2 ≠ C.S.hIn ∧ (Z k).2 ≠ C.S.hOut
  rcopy0 : ∀ k ≤ m, ∀ i, M.vert (V k).1 = C.S.vertex i → (V k).1 ∉ C.S.sector i → k = 0
  lcopym : ∀ k ≤ m, ∀ i, (V k).1 ∈ C.S.sector i → k = m

 
lemma inStrip_chain {m : ℕ} {Z : ℕ → τ.SFace C.S} {V : ℕ → D × ℤ × ℤ}
    (h0 : τ.InStrip C.S (Z 0))
    (hat : ∀ k ≤ m, τ.AtV C.S (Z k) (V k) ∧ τ.AtV C.S (Z (k + 1)) (V k)) :
    ∀ k ≤ m + 1, τ.InStrip C.S (Z k) := by
  intro k hk
  induction k with
  | zero => exact h0
  | succ k ih =>
    obtain ⟨h1, h2⟩ := hat k (by omega)
    exact AtV.inStrip C.hS (AtV.inStripD C.hS (ih (by omega)) h1) h2

 
theorem exists_bStrip {lo hi : ℤ} (hlh : hi - lo ≤ C.n) {m0 : ℕ} (h0 : C.Cand lo hi m0) :
    ∃ B : C.BStrip, lo ≤ B.c ∧ B.c + B.m + 1 ≤ hi := by
  classical
  have hex : ∃ m, C.Cand lo hi m := ⟨m0, h0⟩
  obtain ⟨Z, V, c, hZ0, hat, hψ, hst, hsp, hlo, hhi⟩ := Nat.find_spec hex
  have hmin : ∀ m', m' < Nat.find hex → ¬ C.Cand lo hi m' := fun m' h => Nat.find_min hex h
  generalize Nat.find hex = m at hat hψ hsp hhi hmin
  have hstrip := C.inStrip_chain hZ0 hat
  
  have hhole : ∀ k, 1 ≤ k → k ≤ m → (Z k).2 ≠ C.S.hIn ∧ (Z k).2 ≠ C.S.hOut := by
    intro k hk1 hkm
    constructor
    · intro hin
      refine hmin (m - k) (by omega) ⟨fun j => Z (j + k), fun j => V (j + k), c + k, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_⟩
      · show τ.InStrip C.S (Z (0 + k))
        rw [zero_add]; exact hstrip k (by omega)
      · intro j hj
        have h := hat (j + k) (by omega)
        show τ.AtV C.S (Z (j + k)) (V (j + k)) ∧ τ.AtV C.S (Z (j + 1 + k)) (V (j + k))
        rw [show j + 1 + k = j + k + 1 by omega]
        exact h
      · intro j hj
        show C.ψ (Z (j + k)).1 = c + k + j
        rw [hψ (j + k) (by omega)]
        push_cast; ring
      · show (Z (0 + k)).2 = C.S.hIn
        rw [zero_add]; exact hin
      · show (Z (m - k + 1 + k)).2 = C.S.hOut
        rw [show m - k + 1 + k = m + 1 by omega]; exact hsp
      · omega
      · have : ((m - k : ℕ) : ℤ) = m - k := Nat.cast_sub hkm
        rw [this]; linarith
    · intro hout
      refine hmin (k - 1) (by omega) ⟨Z, V, c, hZ0, fun j hj => hat j (by omega),
        fun j hj => hψ j (by omega), hst, ?_, hlo, ?_⟩
      · rw [show k - 1 + 1 = k by omega]; exact hout
      · have : ((k - 1 : ℕ) : ℤ) = k - 1 := by
          rw [Nat.cast_sub (by omega)]; rfl
        rw [this]
        have : (k : ℤ) ≤ m := by exact_mod_cast hkm
        linarith
  
  have hR0 : ∀ k ≤ m, ∀ i, M.vert (V k).1 = C.S.vertex i → (V k).1 ∉ C.S.sector i → k = 0 := by
    intro k hkm i hv hs
    by_contra hk0
    have hDk : τ.InStripD C.S (V k) := AtV.inStripD C.hS (hstrip k (by omega)) (hat k hkm).1
    have hsv := C.sameSV_inC hv hs
    have hat0 : τ.AtV C.S (τ.ccf C.S (C.S.inC i, (V k).2)) (V k) := (atV_ccf _).congr hsv.symm
    have hval := (C.rcopy_vals hv hs (hat k hkm).1 (hat k hkm).2
      (by rw [hψ k (by omega), hψ (k + 1) (by omega)]; push_cast; ring)).2
    refine hmin (m - k) (by omega) ⟨fun j => if j = 0 then τ.ccf C.S (C.S.inC i, (V k).2)
      else Z (j + k), fun j => V (j + k), c + k, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only
      rw [if_pos rfl]
      exact AtV.inStrip C.hS hDk hat0
    · intro j hj
      dsimp only
      rcases Nat.eq_zero_or_pos j with rfl | hjp
      · rw [if_pos rfl, zero_add, if_neg (show (1 : ℕ) ≠ 0 by omega)]
        refine ⟨hat0, ?_⟩
        rw [add_comm]; exact (hat k hkm).2
      · rw [if_neg (show j ≠ 0 by omega), if_neg (show j + 1 ≠ 0 by omega)]
        have h := hat (j + k) (by omega)
        rw [show j + 1 + k = j + k + 1 by omega]
        exact h
    · intro j hj
      dsimp only
      rcases Nat.eq_zero_or_pos j with rfl | hjp
      · rw [if_pos rfl, hval, hψ k (by omega)]; push_cast; ring
      · rw [if_neg (show j ≠ 0 by omega), hψ (j + k) (by omega)]; push_cast; ring
    · dsimp only
      rw [if_pos rfl]
      exact C.ccf_inC_snd _ i
    · dsimp only
      rw [if_neg (show m - k + 1 ≠ 0 by omega), show m - k + 1 + k = m + 1 by omega]
      exact hsp
    · omega
    · have : ((m - k : ℕ) : ℤ) = m - k := Nat.cast_sub hkm
      rw [this]; linarith
  
  have hLm : ∀ k ≤ m, ∀ i, (V k).1 ∈ C.S.sector i → k = m := by
    intro k hkm i hs
    by_contra hkm'
    have hDk : τ.InStripD C.S (V k) := AtV.inStripD C.hS (hstrip k (by omega)) (hat k hkm).1
    have hsv := C.sameSV_outC hs
    have hat1 : τ.AtV C.S (τ.ccf C.S (C.S.outC i, (V k).2)) (V k) := (atV_ccf _).congr hsv.symm
    have hval := (C.lcopy_vals hs (hat k hkm).1 (hat k hkm).2
      (by rw [hψ k (by omega), hψ (k + 1) (by omega)]; push_cast; ring)).2
    refine hmin k (by omega) ⟨fun j => if j = k + 1 then τ.ccf C.S (C.S.outC i, (V k).2)
      else Z j, V, c, ?_, ?_, ?_, ?_, ?_, hlo, ?_⟩
    · dsimp only
      rw [if_neg (show (0 : ℕ) ≠ k + 1 by omega)]
      exact hZ0
    · intro j hj
      dsimp only
      rw [if_neg (show j ≠ k + 1 by omega)]
      rcases Nat.lt_or_ge j k with hjk | hjk
      · rw [if_neg (show j + 1 ≠ k + 1 by omega)]
        exact hat j (by omega)
      · obtain rfl : j = k := by omega
        rw [if_pos rfl]
        exact ⟨(hat j hkm).1, hat1⟩
    · intro j hj
      dsimp only
      by_cases hjk : j = k + 1
      · subst hjk
        rw [if_pos rfl, hval, hψ (k + 1) (by omega)]
      · rw [if_neg hjk]
        exact hψ j (by omega)
    · dsimp only
      rw [if_neg (show (0 : ℕ) ≠ k + 1 by omega)]
      exact hst
    · dsimp only
      rw [if_pos rfl]
      exact C.ccf_outC_snd _ i
    · have : (k : ℤ) < m := by exact_mod_cast (show k < m by omega)
      linarith
  have hmn : m + 1 ≤ C.n := by
    have : ((m + 1 : ℕ) : ℤ) ≤ C.n := by push_cast; linarith
    exact_mod_cast this
  exact ⟨⟨m, Z, V, c, hZ0, fun k hk => (hat k hk).1, fun k hk => (hat k hk).2, hψ, hmn, hst, hsp,
    hhole, hR0, hLm⟩, hlo, hhi⟩

 
lemma walk_ψ_lip {X Y : τ.SFace C.S} (p : (τ.stripGraph C.S).Walk X Y) :
    ∀ d i, i + d ≤ p.length → |C.ψ (p.getVert (i + d)).1 - C.ψ (p.getVert i).1| ≤ d := by
  intro d
  induction d with
  | zero => intro i _; simp
  | succ d ih =>
    intro i hi
    have h1 := ih i (by omega)
    have h2 := C.ψ_adj (p.adj_getVert_succ (i := i + d) (by omega))
    rw [show i + (d + 1) = i + d + 1 by omega]
    rw [abs_le] at h1 h2 ⊢
    push_cast
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

 
theorem cand_of_walk {u v : ℤ} (huv : v < u)
    (p : (τ.stripGraph C.S).Walk (τ.lGap C.S u) (τ.rGap C.S C.T (v - det (τ.cls C.A) C.T)))
    (hp : (p.length : ℤ) ≤ u - v) : C.Cand v u (p.length - 1) := by
  classical
  set ℓ := p.length with hℓ
  have hlip := C.walk_ψ_lip p
  have hψ0 : C.ψ (p.getVert 0).1 = u := by rw [p.getVert_zero, C.hψL]
  have hψℓ : C.ψ (p.getVert ℓ).1 = v := by
    rw [hℓ, p.getVert_length, C.ψ_rGap]; ring
  have hℓpos : 1 ≤ ℓ := by
    by_contra h0
    have h0' : ℓ = 0 := by omega
    rw [h0'] at hψℓ
    rw [hψ0] at hψℓ
    omega
  
  have hval : ∀ k ≤ ℓ, C.ψ (p.getVert (ℓ - k)).1 = v + k := by
    intro k hk
    have h1 := hlip (ℓ - k) 0 (by omega)
    have h2 := hlip k (ℓ - k) (by omega)
    rw [zero_add, hψ0] at h1
    rw [show ℓ - k + k = ℓ by omega, hψℓ] at h2
    rw [abs_le] at h1 h2
    have hc : ((ℓ - k : ℕ) : ℤ) = ℓ - k := Nat.cast_sub hk
    rw [hc] at h1
    apply le_antisymm <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hV : ∀ k, ∃ w : D × ℤ × ℤ, k < ℓ →
      τ.AtV C.S (p.getVert (ℓ - k)) w ∧ τ.AtV C.S (p.getVert (ℓ - (k + 1))) w := by
    intro k
    by_cases hk : k < ℓ
    · have hadj := p.adj_getVert_succ (i := ℓ - (k + 1)) (by omega)
      rw [show ℓ - (k + 1) + 1 = ℓ - k by omega] at hadj
      obtain ⟨w, h1, h2⟩ := exists_atV_of_adj hadj
      exact ⟨w, fun _ => ⟨h2, h1⟩⟩
    · exact ⟨τ.sBase C.S, fun h => absurd h hk⟩
  choose V hV using hV
  refine ⟨fun k => p.getVert (ℓ - k), V, v, ?_, fun k hk => hV k (by omega), ?_, ?_, ?_, le_rfl, ?_⟩
  · show τ.InStrip C.S (p.getVert (ℓ - 0))
    rw [Nat.sub_zero, hℓ, p.getVert_length]
    exact C.hR _
  · intro k hk
    exact hval k (by omega)
  · show (p.getVert (ℓ - 0)).2 = C.S.hIn
    rw [Nat.sub_zero, hℓ, p.getVert_length]
    exact rGap_snd C.hS _ _
  · show (p.getVert (ℓ - (ℓ - 1 + 1))).2 = C.S.hOut
    rw [show ℓ - (ℓ - 1 + 1) = 0 by omega, p.getVert_zero]
    exact lGap_snd C.hS _
  · have : ((ℓ - 1 : ℕ) : ℤ) = ℓ - 1 := by rw [Nat.cast_sub hℓpos]; rfl
    rw [this]; linarith

end BlueCtx

end GNW.CMap.TorusCoords
end Source_TorusFiveBlueArcStrip

section Source_TorusSixArcStripFace
open Equiv Function


namespace GNW.CMap.TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}

namespace SixData

variable {E : SixData τ}

namespace ArcCtx

namespace Cfg

variable {C : E.ArcCtx} {X : C.Cfg}

 
lemma IsMin.L_hole (hX : X.IsMin) {i : ℕ} (hi : i < X.L.len) :
    (X.L.P i).2 ≠ E.S.hOut ∧ (X.L.P i).2 ≠ E.S.hIn := by
  have hsi := X.L_inStrip hi.le
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨k, hk⟩ := C.lGap_of_hOut hsi h
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rw [X.L.P0] at hk
      exact X.F_ne_lGap k hk
    · obtain ⟨A', hlen, -, hv⟩ := X.L.trunc hi.le ⟨k, hk⟩
      have := hX.L_le A' (by omega) (hv 0 hpos)
      omega
  · obtain ⟨k, hk⟩ := C.rGap_of_hIn hsi h
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rw [X.L.P0] at hk
      exact X.F_ne_rGap k hk
    · have h1 := X.L_g (i := i) (by omega) hi.le
      have h2 := X.L_f hi.le
      rw [hk] at h1 h2
      have h3 := C.g_rGap k
      have h4 := C.f_rGap k
      linarith

 
lemma IsMin.R_hole (hX : X.IsMin) {j : ℕ} (hj : j < X.R.len) :
    (X.R.P j).2 ≠ E.S.hOut ∧ (X.R.P j).2 ≠ E.S.hIn := by
  have hsj := X.R_inStrip hj.le
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨k, hk⟩ := C.lGap_of_hOut hsj h
    have h1 := X.R_g hj.le
    have h2 := X.R_f hj.le
    rw [hk] at h1 h2
    have h3 := C.f_lGap k
    have h4 := C.g_lGap k
    linarith
  · obtain ⟨k, hk⟩ := C.rGap_of_hIn hsj h
    obtain ⟨A', hlen, -, -⟩ := X.R.trunc hj.le ⟨k, hk⟩
    have := hX.R_le A'
    omega

 
lemma IsMin.L_face_lt (hX : X.IsMin) {i i' : ℕ} (hii : i < i') (hi' : i' < X.L.len)
    (h : (X.L.P i).2 = (X.L.P i').2) : False := by
  have hi : i < X.L.len := hii.trans hi'
  obtain ⟨hout, hin⟩ := hX.L_hole hi
  obtain ⟨t, ht⟩ := C.sface_eq_shift (X.L_inStrip hi.le) (X.L_inStrip hi'.le) h hin hout
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · rw [X.L.P0] at ht
    have h1 := C.f_shift X.hF t
    have h2 := C.g_shift X.hF t
    rw [← ht] at h1 h2
    have h3 := X.L_f hi'.le
    have h4 := X.L_g (i := i') (by omega) hi'.le
    have h5 := X.hFg
    linarith
  · have hsh : ∀ (Z : τ.SFace E.S) (t : ℤ), τ.InStrip E.S Z →
        τ.fL E.S (τ.sshift E.S (t • τ.curveCls E.S) Z) = τ.fL E.S Z + t * (E.n + 1) :=
      fun Z t hZ => C.f_shift hZ t
    have hGsh : ∀ (Z : τ.SFace E.S) (t : ℤ), (∃ k, Z = τ.lGap E.S k) →
        ∃ k, τ.sshift E.S (t • τ.curveCls E.S) Z = τ.lGap E.S k := by
      rintro Z t ⟨k, rfl⟩
      exact ⟨k + t * (E.n + 1), (lGap_add_zsmul k t).symm⟩
    obtain ⟨A', hlen, -, hv⟩ := X.L.cut_face E.hS X.hF hsh hGsh hii hi'.le ht
    have := hX.L_le A' (by omega) (hv 0 hpos)
    omega

 
lemma IsMin.R_face_lt (hX : X.IsMin) {j j' : ℕ} (hjj : j < j') (hj' : j' < X.R.len)
    (h : (X.R.P j).2 = (X.R.P j').2) : False := by
  have hj : j < X.R.len := hjj.trans hj'
  obtain ⟨hout, hin⟩ := hX.R_hole hj
  obtain ⟨t, ht⟩ := C.sface_eq_shift (X.R_inStrip hj.le) (X.R_inStrip hj'.le) h hin hout
  have hsh : ∀ (Z : τ.SFace E.S) (t : ℤ), τ.InStrip E.S Z →
      τ.gR E.S E.a (τ.sshift E.S (t • τ.curveCls E.S) Z) = τ.gR E.S E.a Z + t * (E.n + 1) :=
    fun Z t hZ => C.g_shift hZ t
  have hGsh : ∀ (Z : τ.SFace E.S) (t : ℤ), (∃ k, Z = τ.rGap E.S E.a k) →
      ∃ k, τ.sshift E.S (t • τ.curveCls E.S) Z = τ.rGap E.S E.a k := by
    rintro Z t ⟨k, rfl⟩
    exact ⟨k + t * (E.n + 1), (rGap_add_zsmul E.a k t).symm⟩
  obtain ⟨A', hlen, -, -⟩ := X.R.cut_face E.hS X.hF hsh hGsh hjj hj'.le ht
  have := hX.R_le A'
  omega

 
lemma IsMin.L_face_inj (hX : X.IsMin) {i i' : ℕ} (hi : i < X.L.len) (hi' : i' < X.L.len)
    (h : (X.L.P i).2 = (X.L.P i').2) : i = i' := by
  rcases lt_trichotomy i i' with hlt | heq | hgt
  · exact (hX.L_face_lt hlt hi' h).elim
  · exact heq
  · exact (hX.L_face_lt hgt hi h.symm).elim

 
lemma IsMin.R_face_inj (hX : X.IsMin) {j j' : ℕ} (hj : j < X.R.len) (hj' : j' < X.R.len)
    (h : (X.R.P j).2 = (X.R.P j').2) : j = j' := by
  rcases lt_trichotomy j j' with hlt | heq | hgt
  · exact (hX.R_face_lt hlt hj' h).elim
  · exact heq
  · exact (hX.R_face_lt hgt hj h.symm).elim

 
lemma IsMin.LR_face (hX : X.IsMin) {i j : ℕ} (hi : i < X.L.len) (hj1 : 1 ≤ j) (hj : j < X.R.len) :
    (X.L.P i).2 ≠ (X.R.P j).2 := by
  intro h
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · have h' : (X.R.P 0).2 = (X.R.P j).2 := by rw [X.R.P0, ← h, X.L.P0]
    have := hX.R_face_inj (by omega) hj h'
    omega
  · obtain ⟨hout, hin⟩ := hX.L_hole hi
    obtain ⟨t, ht⟩ := C.sface_eq_shift (X.L_inStrip hi.le) (X.R_inStrip hj.le) h hin hout
    have h1 := C.f_shift (X.L_inStrip hi.le) t
    have h2 := C.g_shift (X.L_inStrip hi.le) t
    rw [← ht] at h1 h2
    have h3 := X.L_f hi.le
    have h4 := X.L_g (i := i) (by omega) hi.le
    have h5 := X.R_g hj.le
    have h6 := X.R_f hj.le
    linarith

end Cfg

end ArcCtx

end SixData

end GNW.CMap.TorusCoords
end Source_TorusSixArcStripFace

section Source_TorusSixArcStripVert
open Equiv Function


namespace GNW.CMap.TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}

namespace SixData

variable {E : SixData τ}

namespace ArcCtx

namespace Cfg

variable {C : E.ArcCtx} {X : C.Cfg}

 
lemma IsMin.L_vert_inj (hX : X.IsMin) {i i' : ℕ} (hi : i < X.L.len) (hi' : i' < X.L.len)
    (h : E.S.cut.vert (X.L.v i).1 = E.S.cut.vert (X.L.v i').1) : i = i' := by
  have key : ∀ {a b : ℕ}, a < b → b < X.L.len →
      E.S.cut.vert (X.L.v a).1 = E.S.cut.vert (X.L.v b).1 → False := by
    intro a b hab hb hv
    have ha : a < X.L.len := lt_trans hab hb
    have hua := (X.L.atL a ha).inStripD E.hS (X.L_inStrip ha.le)
    have hub := (X.L.atL b hb).inStripD E.hS (X.L_inStrip hb.le)
    obtain ⟨t, ht⟩ := C.vert_shift hua hub hv
    obtain ⟨L', hlen, -, hv'⟩ := X.L.cut_vert E.hS X.hF (fun Y t hY => C.f_shift hY t)
      (fun Y t hY => by
        obtain ⟨k, rfl⟩ := hY
        exact ⟨k + t * (E.n + 1), (lGap_add_zsmul k t).symm⟩)
      (fun _ _ _ hY hYu hZu => C.f_atV hY hYu hZu) hab hb ht
    have h1 : 1 ≤ L'.len := by omega
    have := hX.L_le L' h1 (hv' 0 (Nat.zero_le _))
    omega
  rcases lt_trichotomy i i' with hlt | heq | hgt
  · exact (key hlt hi' h).elim
  · exact heq
  · exact (key hgt hi h.symm).elim

 
lemma IsMin.R_vert_inj (hX : X.IsMin) {j j' : ℕ} (hj : j < X.R.len) (hj' : j' < X.R.len)
    (h : E.S.cut.vert (X.R.v j).1 = E.S.cut.vert (X.R.v j').1) : j = j' := by
  have key : ∀ {a b : ℕ}, a < b → b < X.R.len →
      E.S.cut.vert (X.R.v a).1 = E.S.cut.vert (X.R.v b).1 → False := by
    intro a b hab hb hv
    have ha : a < X.R.len := lt_trans hab hb
    have hua := (X.R.atL a ha).inStripD E.hS (X.R_inStrip ha.le)
    have hub := (X.R.atL b hb).inStripD E.hS (X.R_inStrip hb.le)
    obtain ⟨t, ht⟩ := C.vert_shift hua hub hv
    obtain ⟨R', hlen, -, -⟩ := X.R.cut_vert E.hS X.hF (fun Y t hY => C.g_shift hY t)
      (fun Y t hY => by
        obtain ⟨k, rfl⟩ := hY
        exact ⟨k + t * (E.n + 1), (rGap_add_zsmul E.a k t).symm⟩)
      (fun _ _ _ hY hYu hZu => C.g_atV hY hYu hZu) hab hb ht
    have := hX.R_le R'
    omega
  rcases lt_trichotomy j j' with hlt | heq | hgt
  · exact (key hlt hj' h).elim
  · exact heq
  · exact (key hgt hj h.symm).elim

variable (X)

 
lemma LR_vert {i j : ℕ} (hi : i < X.L.len) (hj : j < X.R.len) :
    E.S.cut.vert (X.L.v i).1 ≠ E.S.cut.vert (X.R.v j).1 := by
  intro hv
  have hLi := X.L_inStrip hi.le
  have hLi1 := X.L_inStrip (Nat.succ_le_of_lt hi)
  have hRj := X.R_inStrip hj.le
  have hRj1 := X.R_inStrip (Nat.succ_le_of_lt hj)
  have hu := (X.L.atL i hi).inStripD E.hS hLi
  have hw := (X.R.atL j hj).inStripD E.hS hRj
  obtain ⟨t, ht⟩ := C.vert_shift hw hu hv.symm
  set w := t • τ.curveCls E.S with hwdef
  have hA0 : τ.AtV E.S (τ.sshift E.S w (X.R.P j)) (X.L.v i) :=
    ((X.R.atL j hj).translate w).congr ht
  have hA1 : τ.AtV E.S (τ.sshift E.S w (X.R.P (j + 1))) (X.L.v i) :=
    ((X.R.atR j hj).translate w).congr ht
  have hS0 : τ.InStrip E.S (τ.sshift E.S w (X.R.P j)) := InStrip.sshift_zsmul E.hS hRj t
  have hS1 : τ.InStrip E.S (τ.sshift E.S w (X.R.P (j + 1))) := InStrip.sshift_zsmul E.hS hRj1 t
  have eh0 := C.h_shift hRj t
  have eh1 := C.h_shift hRj1 t
  have eg1 := C.g_shift hRj1 t
  rw [← hwdef] at eh0 eh1 eg1
  rw [X.R_h hj.le] at eh0
  rw [X.R_h (Nat.succ_le_of_lt hj)] at eh1
  rw [X.R_g (Nat.succ_le_of_lt hj)] at eg1
  have hLh0 := X.L_h hi.le
  have hLh1 := X.L_h (Nat.succ_le_of_lt hi)
  have d1 := C.h_atV hLi (X.L.atL i hi) hA1
  have d2 := C.h_atV hS0 hA0 (X.L.atR i hi)
  rw [hLh0, eh1] at d1
  rw [eh0, hLh1] at d2
  rw [abs_le] at d1 d2
  push_cast at d1 d2 eg1
  have hx : τ.fL E.S X.F - (i : ℤ) = τ.fL E.S X.F - (j : ℤ) + t * (E.n + 1) := by
    linarith [d1.1, d1.2, d2.1, d2.2]
  have hg : τ.gR E.S E.a (τ.sshift E.S w (X.R.P (j + 1))) = τ.fL E.S X.F - i - 1 := by
    rw [eg1]; linarith
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · have := X.free _ hA1
    rw [hg] at this
    push_cast at this
    linarith
  · have hLg := X.L_g hpos hi.le
    have d3 := C.g_atV hLi (X.L.atL i hi) hA1
    rw [hg, abs_le] at d3
    linarith [d3.1, d3.2]

end Cfg

end ArcCtx

end SixData

end GNW.CMap.TorusCoords
end Source_TorusSixArcStripVert
