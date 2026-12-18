import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part009
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_TorusTightVertexPf
open Equiv Function


namespace GNW.CMap.TorusCoords.TightSetup

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
  (T : τ.TightSetup)

 

private lemma tv_vert_pow (n : ℕ) (c : D) : M.vert ((M.σ ^ n) c) = M.vert c := by
  induction n with
  | zero => rw [pow_zero, Perm.one_apply]
  | succ n ih => rw [pow_succ', Perm.mul_apply, M.vert_σ, ih]

private lemma tv_r_ne {o : D} (ho : o ∈ T.A) : M.α (M.rowPrev T.A o) ≠ o := by
  intro h
  apply T.hA.α_not_mem _ (T.hA.rowPrev_mem ho)
  rw [h]; exact ho

private lemma tv_vert_r {o : D} (ho : o ∈ T.A) : M.vert (M.α (M.rowPrev T.A o)) = M.vert o :=
  T.hA.head_rowPrev ho

private lemma tv_flow_o {o : D} (ho : o ∈ T.A) : M.flow T.A o = 1 := by
  simp [CMap.flow, ho, T.hA.α_not_mem o ho]

private lemma tv_flow_r {o : D} (ho : o ∈ T.A) : M.flow T.A (M.α (M.rowPrev T.A o)) = -1 := by
  have hiA := T.hA.rowPrev_mem ho
  simp [CMap.flow, hiA, T.hA.α_not_mem _ hiA]

private lemma tv_flow_zero {o c : D} (ho : o ∈ T.A) (hc : M.vert c = M.vert o) (h1 : c ≠ o)
    (h2 : c ≠ M.α (M.rowPrev T.A o)) : M.flow T.A c = 0 := by
  have n1 : c ∉ T.A := fun h => h1 (T.hA.out_unique h ho hc)
  have n2 : M.α c ∉ T.A := by
    intro h
    apply h2
    have e : M.α c = M.rowPrev T.A o := T.hA.eq_rowPrev ho h (by
      show M.vert (M.α (M.α c)) = M.vert o
      rw [M.α_α']; exact hc)
    rw [← e, M.α_α']
  simp [CMap.flow, n1, n2]

 

theorem vertex_struct_pf {o : D} (ho : o ∈ T.A) : ∃ m L : ℕ, 0 < m ∧ m < L ∧
    (M.σ ^ L) o = o ∧ (M.σ ^ m) o = M.α (M.rowPrev T.A o) ∧
    (∀ i j, i < L → j < L → (M.σ ^ i) o = (M.σ ^ j) o → i = j) ∧
    (∀ c, M.vert c = M.vert o → ∃ j < L, (M.σ ^ j) o = c) ∧
    (∀ j, j < L → ∀ z, T.H ((M.σ ^ j) o, z) = if j < m then T.lev o z + 1 else T.lev o z) := by
  classical
  have hex : ∃ n, 0 < n ∧ (M.σ ^ n) o = o :=
    ⟨orderOf M.σ, orderOf_pos M.σ, by rw [pow_orderOf_eq_one, Perm.one_apply]⟩
  obtain ⟨L, hL, hLmin⟩ : ∃ L, (0 < L ∧ (M.σ ^ L) o = o) ∧
      ∀ n, 0 < n → n < L → (M.σ ^ n) o ≠ o :=
    ⟨Nat.find hex, Nat.find_spec hex, fun n hn hnL h => Nat.find_min hex hnL ⟨hn, h⟩⟩
  
  have hinj : ∀ i j, i < L → j < L → (M.σ ^ i) o = (M.σ ^ j) o → i = j := by
    have aux : ∀ i j, i < j → j < L → (M.σ ^ i) o = (M.σ ^ j) o → False := by
      intro i j hij hj h
      apply hLmin (j - i) (by omega) (by omega)
      apply (M.σ ^ i).injective
      rw [← Perm.mul_apply, ← pow_add, show i + (j - i) = j by omega, h]
    intro i j hi hj h
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (aux i j hij hj h).elim
    · exact hij
    · exact (aux j i hij hi h.symm).elim
  
  have hpow : ∀ k, (M.σ ^ (L * k)) o = o := by
    intro k
    induction k with
    | zero => rw [Nat.mul_zero, pow_zero, Perm.one_apply]
    | succ k ih => rw [show L * (k + 1) = L * k + L by ring, pow_add, Perm.mul_apply, hL.2, ih]
  have hcov : ∀ c, M.vert c = M.vert o → ∃ j < L, (M.σ ^ j) o = c := by
    intro c hc
    obtain ⟨n, hn⟩ := ((M.vert_eq_iff o c).1 hc.symm).exists_nat_pow_eq
    refine ⟨n % L, Nat.mod_lt _ hL.1, ?_⟩
    rw [← hn]
    conv_rhs => rw [← Nat.mod_add_div n L]
    rw [pow_add, Perm.mul_apply, hpow]
  
  obtain ⟨m, hmL, hm⟩ := hcov _ (tv_vert_r T ho)
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exfalso
      apply tv_r_ne T ho
      rw [← hm, h, pow_zero, Perm.one_apply]
    · exact h
  
  have hH0 : ∀ z, T.H (o, z) = T.lev o z + 1 := by
    intro z
    have e := T.H_σ (M.σ.symm o) z
    rw [Equiv.apply_symm_apply, tv_flow_o T ho] at e
    exact e
  have hH : ∀ j, j < L → ∀ z, T.H ((M.σ ^ j) o, z) =
      if j < m then T.lev o z + 1 else T.lev o z := by
    intro j
    induction j with
    | zero =>
      intro _ z
      rw [if_pos hm0, pow_zero, Perm.one_apply, hH0]
    | succ j ih =>
      intro hj z
      have e : T.H ((M.σ ^ (j + 1)) o, z) =
          T.H ((M.σ ^ j) o, z) + M.flow T.A ((M.σ ^ (j + 1)) o) := by
        rw [pow_succ', Perm.mul_apply]; exact T.H_σ _ z
      rw [e, ih (by omega) z]
      have hne : (M.σ ^ (j + 1)) o ≠ o := hLmin (j + 1) (by omega) hj
      by_cases hjm : j + 1 = m
      · have hr : (M.σ ^ (j + 1)) o = M.α (M.rowPrev T.A o) := by rw [hjm, hm]
        rw [hr, tv_flow_r T ho, if_pos (by omega : j < m), if_neg (by omega : ¬ (j + 1 < m))]
        ring
      · have hnr : (M.σ ^ (j + 1)) o ≠ M.α (M.rowPrev T.A o) := by
          intro h
          apply hjm
          rw [← hm] at h
          exact hinj _ _ hj hmL h
        rw [tv_flow_zero T ho (tv_vert_pow _ _) hne hnr, add_zero]
        by_cases h1 : j + 1 < m
        · rw [if_pos (by omega : j < m), if_pos h1]
        · rw [if_neg (by omega : ¬ j < m), if_neg h1]
  exact ⟨m, L, hm0, hmL, hL.2, hm, hinj, hcov, hH⟩

 

theorem H_step_pf {c c' : D} (h : M.vert c = M.vert c') (z : ℤ × ℤ) :
    T.H (c', z) ≤ T.H (c, z) + 1 ∧
    (T.H (c', z) = T.H (c, z) + 1 → ∃ o ∈ T.A, M.vert o = M.vert c ∧ T.H (c, z) = T.lev o z) := by
  by_cases hex : ∃ o ∈ T.A, M.vert o = M.vert c
  · obtain ⟨o, ho, hoc⟩ := hex
    obtain ⟨m, L, -, -, -, -, -, hcov, hH⟩ := T.vertex_struct_pf ho
    have key : ∀ d, M.vert d = M.vert o →
        T.H (d, z) = T.lev o z ∨ T.H (d, z) = T.lev o z + 1 := by
      intro d hd
      obtain ⟨j, hj, rfl⟩ := hcov d hd
      rw [hH j hj z]
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    have k1 := key c hoc.symm
    have k2 := key c' (h.symm.trans hoc.symm)
    refine ⟨by omega, fun he => ⟨o, ho, hoc, by omega⟩⟩
  · push_neg at hex
    have hflow : ∀ e, M.vert e = M.vert c → M.flow T.A e = 0 := by
      intro e he
      have n1 : e ∉ T.A := fun h' => hex e h' he
      have n2 : M.α e ∉ T.A := by
        intro h'
        obtain ⟨d, hd, hdv⟩ := (T.hA.exists_head_iff (M.vert c)).1 ⟨M.α e, h', by
          show M.vert (M.α (M.α e)) = M.vert c
          rw [M.α_α']; exact he⟩
        exact hex d hd hdv
      simp [CMap.flow, n1, n2]
    have hconst : ∀ n : ℕ, T.H ((M.σ ^ n) c, z) = T.H (c, z) := by
      intro n
      induction n with
      | zero => rw [pow_zero, Perm.one_apply]
      | succ n ih =>
        rw [pow_succ', Perm.mul_apply, T.H_σ, ih,
          hflow (M.σ ((M.σ ^ n) c)) (by rw [M.vert_σ, tv_vert_pow]), add_zero]
    obtain ⟨n, hn⟩ := ((M.vert_eq_iff c c').1 h).exists_nat_pow_eq
    rw [← hn, hconst n]
    exact ⟨by omega, fun h' => by exfalso; omega⟩

 

theorem lev_rowNext_pf {o : D} (ho : o ∈ T.A) (z : ℤ × ℤ) :
    T.lev (M.rowNext T.A o) (z + τ.ω o) = T.lev o z := by
  have ho'' := T.hA.rowNext_mem ho
  obtain ⟨m, L, -, hmL, -, hm, -, -, hH⟩ := T.vertex_struct_pf ho''
  rw [T.hA.rowPrev_rowNext ho] at hm
  have h1 := hH m hmL (z + τ.ω o)
  rw [if_neg (lt_irrefl m), hm] at h1
  rw [← h1]
  show T.H (M.α o, z + τ.ω o) = T.H (M.σ.symm o, z)
  apply T.H_face
  · rw [Equiv.apply_symm_apply]
    exact M.face_φ o
  · rw [Equiv.apply_symm_apply]
    have hg : T.G (M.σ (M.α o)) = T.G o + τ.ω o := T.hG o
    rw [hg]
    abel

 

theorem not_g_of_hi_pf {q : D × ℤ × ℤ} (h : T.hi q ≤ 0) : ¬ T.g q := by
  unfold g
  rintro (h1 | h1)
  · linarith [T.lo_le_hi q]
  · linarith [T.lo_le_hi_α' q]

theorem g_of_lo_pf {q : D × ℤ × ℤ} (h : 0 < T.lo q) : T.g q := Or.inl h

theorem g_α_pf (q : D × ℤ × ℤ) : T.g (τ.cover.α q) ↔ T.g q := by
  unfold g
  rw [τ.cover.α_α]
  exact Or.comm

theorem g_out_pf {o : D} {z : ℤ × ℤ} (hx : T.IsX o z) : T.g (o, z) := by
  obtain ⟨ho, -, hhi⟩ := hx
  have e : T.lo (M.α o, z + τ.ω o) = T.P (Sum.inl o) + det z T.Y := by
    show T.P (M.vIn T.A (M.head o)) +
        det (z + τ.ω o - M.nodeVolt τ.ω (M.vIn T.A (M.head o))) T.Y = _
    rw [T.hA.vIn_head ho]
    show T.P (Sum.inl o) + det (z + τ.ω o - τ.ω o) T.Y = _
    rw [add_sub_cancel_right]
  refine Or.inr ?_
  show 0 < T.lo (M.α o, z + τ.ω o)
  rw [e, ← T.hi_of_mem ho]
  exact hhi

theorem not_g_in_pf {o : D} {z : ℤ × ℤ} (hx : T.IsX o z) : ¬ T.g (M.α (M.rowPrev T.A o), z) := by
  obtain ⟨ho, hlo, -⟩ := hx
  have hiA := T.hA.rowPrev_mem ho
  have e1 : T.lo (M.α (M.rowPrev T.A o), z) = T.lo (o, z) :=
    T.lo_of_vert (tv_vert_r T ho) z
  have e2 : τ.cover.α (M.α (M.rowPrev T.A o), z) =
      (M.rowPrev T.A o, z - τ.ω (M.rowPrev T.A o)) := by
    simp only [cover_α_apply, CMap.α_α', τ.ω_α, sub_eq_add_neg]
  have h2 := T.lo_le_hi (M.rowPrev T.A o, z - τ.ω (M.rowPrev T.A o))
  rw [T.hi_of_mem hiA] at h2
  have hlo' := hlo
  rw [T.lo_of_mem ho] at hlo'
  unfold g
  rw [e1, e2]
  rintro (h | h) <;> linarith

end GNW.CMap.TorusCoords.TightSetup
end Source_TorusTightVertexPf

section Source_TorusTightSimplePf
open Equiv Function


namespace GNW.CMap.TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}

 

 

def tspChain (M : CMap D) : M.Face → List (D × D) → M.Face → Prop
  | F, [], F' => F = F'
  | F, p :: L, F' => M.cornerFace p.1 = F ∧ tspChain M (M.cornerFace p.2) L F'

lemma tspChain_cons {F F' : M.Face} {p : D × D} {L : List (D × D)} :
    tspChain M F (p :: L) F' ↔ M.cornerFace p.1 = F ∧ tspChain M (M.cornerFace p.2) L F' :=
  Iff.rfl

lemma tspChain_head : ∀ {L : List (D × D)} {F F' : M.Face}, tspChain M F L F' →
    ∀ (hL : 0 < L.length), M.cornerFace (L[0]'hL).1 = F
  | [], _, _, _, hL => by simp at hL
  | _ :: _, _, _, h, _ => (tspChain_cons.1 h).1

lemma tspChain_succ : ∀ (L : List (D × D)) (F F' : M.Face), tspChain M F L F' →
    ∀ (k : ℕ) (hk : k + 1 < L.length),
      M.cornerFace (L[k]'(by omega)).2 = M.cornerFace (L[k + 1]'hk).1
  | [], _, _, _, k, hk => by simp at hk
  | p :: L, F, F', h, 0, hk => by
      have h2 := (tspChain_cons.1 h).2
      simp only [List.getElem_cons_zero, List.getElem_cons_succ]
      exact (tspChain_head h2 (by rw [List.length_cons] at hk; omega)).symm
  | p :: L, F, F', h, k + 1, hk => by
      simp only [List.getElem_cons_succ]
      exact tspChain_succ L _ _ (tspChain_cons.1 h).2 k (by rw [List.length_cons] at hk; omega)

lemma tspChain_last : ∀ (L : List (D × D)) (F F' : M.Face), tspChain M F L F' →
    ∀ (k : ℕ) (hk : k + 1 = L.length), M.cornerFace (L[k]'(by omega)).2 = F'
  | [], _, _, _, k, hk => by simp at hk
  | [p], F, F', h, 0, _ => (tspChain_cons.1 h).2
  | p :: q :: L, F, F', h, 0, hk => by simp at hk
  | [p], F, F', h, k + 1, hk => by simp at hk
  | p :: q :: L, F, F', h, k + 1, hk => by
      simp only [List.getElem_cons_succ]
      exact tspChain_last (q :: L) _ _ (tspChain_cons.1 h).2 k
        (by simp only [List.length_cons] at hk ⊢; omega)

lemma tsp_getElem_eq {α : Type*} (L : List α) {a b : ℕ} (h : a = b) (ha : a < L.length)
    (hb : b < L.length) : L[a] = L[b] := by
  subst h; rfl

 

 
def tspK (M : CMap D) (G : D → ℤ × ℤ) (p : D × D) : ℤ × ℤ := G (M.σ p.1) - G (M.σ p.2)

 
def tspNd (L : List (D × D)) : List (D × D) := L.filter fun p => decide (p.1 ≠ p.2)

lemma tsp_sum_filter (G : D → ℤ × ℤ) (L : List (D × D)) :
    ((tspNd L).map (tspK M G)).sum = (L.map (tspK M G)).sum := by
  unfold tspNd
  induction L with
  | nil => rfl
  | cons p L ih =>
    by_cases hp : p.1 = p.2
    · rw [List.filter_cons_of_neg (by simpa using hp), ih, List.map_cons, List.sum_cons]
      simp [tspK, hp]
    · rw [List.filter_cons_of_pos (by simpa using hp), List.map_cons, List.map_cons,
        List.sum_cons, List.sum_cons, ih]

lemma tspChain_filter (L : List (D × D)) (F F' : M.Face) (h : tspChain M F L F') :
    tspChain M F (tspNd L) F' := by
  unfold tspNd
  induction L generalizing F with
  | nil => exact h
  | cons p L ih =>
    obtain ⟨h1, h2⟩ := tspChain_cons.1 h
    by_cases hp : p.1 = p.2
    · rw [List.filter_cons_of_neg (by simpa using hp)]
      have := ih _ h2
      rwa [← hp, h1] at this
    · rw [List.filter_cons_of_pos (by simpa using hp)]
      exact tspChain_cons.2 ⟨h1, ih _ h2⟩

 

 
theorem tsp_curve_of_chain (τ : M.TorusCoords) {G : D → ℤ × ℤ}
    (hG : ∀ d, G (M.φ d) = G d + τ.ω d) (L : List (D × D)) (m : ℕ) (hm : L.length = m + 1)
    (F : M.Face) (hL : tspChain M F L F) (hsc : ∀ p ∈ L, M.σ.SameCycle p.1 p.2)
    (hnd : ∀ p ∈ L, p.1 ≠ p.2) :
    ∃ S : M.VFCurve m, τ.curveCls S = (L.map (tspK M G)).sum := by
  have hlt : ∀ i : Fin (m + 1), i.val < L.length := fun i => by have := i.isLt; omega
  refine ⟨⟨fun i => (L[i.val]'(hlt i)).1, fun i => (L[i.val]'(hlt i)).2,
    fun i => hsc _ (List.getElem_mem _), fun i => hnd _ (List.getElem_mem _), fun i => ?_⟩, ?_⟩
  · show M.cornerFace (L[i.val]'(hlt i)).2 = M.cornerFace (L[(i + 1).val]'(hlt (i + 1))).1
    by_cases hi : i = Fin.last m
    · have h1 : ((i + 1 : Fin (m + 1)) : ℕ) = 0 := by rw [Fin.val_add_one, if_pos hi]
      have h2 : i.val + 1 = L.length := by rw [hi, Fin.val_last, hm]
      rw [tsp_getElem_eq L h1 (hlt _) (by omega), tspChain_last L F F hL i.val h2,
        tspChain_head hL (by omega)]
    · have h1 : ((i + 1 : Fin (m + 1)) : ℕ) = i.val + 1 := by rw [Fin.val_add_one, if_neg hi]
      have h2 : i.val + 1 < L.length := by
        have : i.val ≠ m := fun h => hi (Fin.ext (by rw [h, Fin.val_last]))
        have := i.isLt
        omega
      rw [tsp_getElem_eq L h1 (hlt _) h2]
      exact tspChain_succ L F F hL i.val h2
  · rw [τ.curveCls_eq_sumG' _ hG]
    exact (Fin.sum_congr' (fun j : Fin L.length => tspK M G L[j.1]) hm.symm).trans
      (Fin.sum_univ_fun_getElem L (tspK M G))

 
theorem tsp_curve_or_zero (τ : M.TorusCoords) {G : D → ℤ × ℤ}
    (hG : ∀ d, G (M.φ d) = G d + τ.ω d) (L : List (D × D)) (F : M.Face)
    (hL : tspChain M F L F) (hsc : ∀ p ∈ L, M.σ.SameCycle p.1 p.2) :
    (L.map (tspK M G)).sum = 0 ∨
      ∃ m, m + 1 ≤ L.length ∧ ∃ S : M.VFCurve m, τ.curveCls S = (L.map (tspK M G)).sum := by
  have hsum := tsp_sum_filter (M := M) G L
  have hlen : (tspNd L).length ≤ L.length := List.length_filter_le _ _
  have hch : tspChain M F (tspNd L) F := tspChain_filter L F F hL
  have hmem : ∀ p ∈ tspNd L, M.σ.SameCycle p.1 p.2 ∧ p.1 ≠ p.2 := by
    intro p hp
    simp only [tspNd, List.mem_filter] at hp
    exact ⟨hsc p hp.1, by simpa using hp.2⟩
  rcases hc : (tspNd L).length with _ | m
  · left
    rw [← hsum, List.eq_nil_of_length_eq_zero hc]
    rfl
  · right
    obtain ⟨S, hS⟩ := tsp_curve_of_chain τ hG (tspNd L) m hc F hch (fun p hp => (hmem p hp).1)
      (fun p hp => (hmem p hp).2)
    exact ⟨m, by omega, S, hS.trans hsum⟩

 

theorem tsp_lattice {Y XA XB Z₁ Z₂ : ℤ × ℤ} (hY : Lattice.Primitive Y) (hne : XB ≠ XA)
    (hBY : det XB Y = det XA Y) {c₁ c₂ : ℤ} (hc : c₁ + c₂ ≤ det XA Y) (hc₁ : 1 ≤ c₁)
    (hc₂ : 1 ≤ c₂) (hA₁ : det XA Z₁ ≤ c₁) (hA₂ : det XA Z₂ ≤ c₂) (hB₁ : det XB Z₁ ≤ c₁)
    (hB₂ : det XB Z₂ ≤ c₂) (hZ : Z₁ + Z₂ = Y) : False := by
  have eA : det XA Y = det XA Z₁ + det XA Z₂ := by rw [← hZ, det_add_right]
  have eB : det XB Y = det XB Z₁ + det XB Z₂ := by rw [← hZ, det_add_right]
  have a1 : det XA Z₁ = c₁ := by linarith
  have a2 : det XA Z₂ = c₂ := by linarith
  have b1 : det XB Z₁ = c₁ := by linarith
  have b2 : det XB Z₂ = c₂ := by linarith
  obtain ⟨s, hs⟩ := Lattice.eq_smul_of_det_eq_zero hY (V := XA - XB) (by
    simp only [Lattice.det, Prod.fst_sub, Prod.snd_sub]
    simp only [det] at hBY
    linear_combination (-1 : ℤ) * hBY)
  have hs1 : XA.1 - XB.1 = s * Y.1 := by
    have := congrArg Prod.fst hs
    simpa using this
  have hs2 : XA.2 - XB.2 = s * Y.2 := by
    have := congrArg Prod.snd hs
    simpa using this
  have hs0 : s ≠ 0 := by
    rintro rfl
    apply hne
    ext
    · linarith
    · linarith
  have key : ∀ Z : ℤ × ℤ, det XA Z = det XB Z → ∃ t : ℤ, Z = t • Y := by
    intro Z hZ'
    apply Lattice.eq_smul_of_det_eq_zero hY
    simp only [det] at hZ'
    simp only [Lattice.det]
    have h0 : s * (Z.1 * Y.2 - Z.2 * Y.1) = 0 := by
      linear_combination (-1 : ℤ) * hZ' + Z.2 * hs1 - Z.1 * hs2
    exact (mul_eq_zero.1 h0).resolve_left hs0
  obtain ⟨t₁, rfl⟩ := key Z₁ (by rw [a1, b1])
  obtain ⟨t₂, rfl⟩ := key Z₂ (by rw [a2, b2])
  have d1 : det XA (t₁ • Y) = t₁ * det XA Y := by
    simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have d2 : det XA (t₂ • Y) = t₂ * det XA Y := by
    simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  rw [d1] at a1
  rw [d2] at a2
  have hN : 0 < det XA Y := by linarith
  have ht₁ : 0 < t₁ := by
    by_contra h
    nlinarith
  have ht₂ : 0 < t₂ := by
    by_contra h
    nlinarith
  have e1 : det XA Y ≤ t₁ * det XA Y := by nlinarith
  have e2 : det XA Y ≤ t₂ * det XA Y := by nlinarith
  linarith

 
theorem tsp_split (τ : M.TorusCoords) {Y XA XB : ℤ × ℤ} (hY : Lattice.Primitive Y)
    (hwdA : ∀ m (S : M.VFCurve m), det XA (τ.curveCls S) ≤ (m : ℤ) + 1)
    (hwdB : ∀ m (S : M.VFCurve m), det XB (τ.curveCls S) ≤ (m : ℤ) + 1)
    (hBY : det XB Y = det XA Y) (hne : XB ≠ XA) {n : ℕ} (hn : ((n + 1 : ℕ) : ℤ) = det XA Y)
    (hmin : ∀ m (S' : M.VFCurve m), τ.curveCls S' = Y → n ≤ m)
    {G : D → ℤ × ℤ} (hG : ∀ d, G (M.φ d) = G d + τ.ω d)
    (l₁ l₂ : List (D × D)) (F₁ F₂ : M.Face) (h₁ : tspChain M F₁ l₁ F₁)
    (h₂ : tspChain M F₂ l₂ F₂)
    (hsc₁ : ∀ p ∈ l₁, M.σ.SameCycle p.1 p.2) (hsc₂ : ∀ p ∈ l₂, M.σ.SameCycle p.1 p.2)
    (hlen : l₁.length + l₂.length = n + 1) (hpos₁ : 1 ≤ l₁.length) (hpos₂ : 1 ≤ l₂.length)
    (hsum : (l₁.map (tspK M G)).sum + (l₂.map (tspK M G)).sum = Y) : False := by
  rcases tsp_curve_or_zero τ hG l₁ F₁ h₁ hsc₁ with z₁ | ⟨m₁, hm₁, S₁, hS₁⟩ <;>
    rcases tsp_curve_or_zero τ hG l₂ F₂ h₂ hsc₂ with z₂ | ⟨m₂, hm₂, S₂, hS₂⟩
  · exact hY.ne_zero (by rw [← hsum, z₁, z₂, add_zero])
  · have := hmin m₂ S₂ (by rw [hS₂, ← hsum, z₁, zero_add])
    omega
  · have := hmin m₁ S₁ (by rw [hS₁, ← hsum, z₂, add_zero])
    omega
  · refine tsp_lattice hY hne hBY (c₁ := (m₁ : ℤ) + 1) (c₂ := (m₂ : ℤ) + 1) ?_ (by omega)
      (by omega) (hwdA m₁ S₁) (hwdA m₂ S₂) (hwdB m₁ S₁) (hwdB m₂ S₂)
      (by rw [hS₁, hS₂, hsum])
    rw [← hn]
    push_cast
    omega

 

lemma tsp_sum_range'_add {A : Type*} [AddCommMonoid A] (h : ℕ → A) (a l₁ l₂ : ℕ) :
    ((List.range' a (l₁ + l₂)).map h).sum =
      ((List.range' a l₁).map h).sum + ((List.range' (a + l₁) l₂).map h).sum := by
  rw [← List.range'_append_1, List.map_append, List.sum_append]

lemma tsp_sum_split4 {A : Type*} [AddCommMonoid A] (h : ℕ → A) (i x y : ℕ) :
    ((List.range' i (x + 1 + (y + 1))).map h).sum =
      h i + ((List.range' (i + 1) x).map h).sum +
        (h (i + (x + 1)) + ((List.range' (i + (x + 1) + 1) y).map h).sum) := by
  rw [tsp_sum_range'_add h i (x + 1) (y + 1)]
  simp only [List.range'_succ, List.map_cons, List.sum_cons]

lemma tsp_sum_period {A : Type*} [AddCommMonoid A] (h : ℕ → A) (N : ℕ)
    (hper : ∀ k, h (k + N) = h k) :
    ∀ a, ((List.range' a N).map h).sum = ((List.range' 0 N).map h).sum
  | 0 => rfl
  | a + 1 => by
    rw [← tsp_sum_period h N hper a]
    cases N with
    | zero => rfl
    | succ N =>
      rw [tsp_sum_range'_add h (a + 1) N 1, List.range'_succ (s := a) (n := N), List.map_cons,
        List.sum_cons]
      have e : ((List.range' (a + 1 + N) 1).map h).sum = h a := by
        rw [List.range'_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          show a + 1 + N = a + (N + 1) by omega, hper]
      rw [e]
      exact add_comm _ _

lemma tsp_sum_range'_zero {A : Type*} [AddCommMonoid A] (h : ℕ → A) :
    ∀ N : ℕ, ((List.range' 0 N).map h).sum = ∑ i : Fin N, h i
  | 0 => by simp
  | N + 1 => by
    rw [tsp_sum_range'_add h 0 N 1, tsp_sum_range'_zero h N, Fin.sum_univ_castSucc]
    simp

 

 
def tspF {n : ℕ} (S : M.VFCurve n) (k : ℕ) : D × D :=
  (S.inC (Fin.ofNat (n + 1) k), S.outC (Fin.ofNat (n + 1) k))

lemma tspF_face {n : ℕ} (S : M.VFCurve n) (k : ℕ) :
    M.cornerFace (tspF S k).2 = M.cornerFace (tspF S (k + 1)).1 := by
  have e : Fin.ofNat (n + 1) (k + 1) = Fin.ofNat (n + 1) k + 1 := by
    apply Fin.ext
    rw [Fin.val_add]
    exact Nat.add_mod k 1 (n + 1)
  simp only [tspF, e]
  exact S.same_face _

lemma tspF_per {n : ℕ} (S : M.VFCurve n) (k : ℕ) : tspF S (k + (n + 1)) = tspF S k := by
  have e : Fin.ofNat (n + 1) (k + (n + 1)) = Fin.ofNat (n + 1) k :=
    Fin.ext (Nat.add_mod_right k (n + 1))
  simp only [tspF, e]

lemma tspF_val {n : ℕ} (S : M.VFCurve n) (i : Fin (n + 1)) :
    tspF S i.val = (S.inC i, S.outC i) := by
  have e : Fin.ofNat (n + 1) i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  simp only [tspF, e]

lemma tspF_sc {n : ℕ} (S : M.VFCurve n) (k : ℕ) : M.σ.SameCycle (tspF S k).1 (tspF S k).2 :=
  S.same_vertex _

lemma tspF_chain {n : ℕ} (S : M.VFCurve n) (a len : ℕ) :
    tspChain M (M.cornerFace (tspF S a).1) ((List.range' a len).map (tspF S))
      (M.cornerFace (tspF S (a + len)).1) := by
  induction len generalizing a with
  | zero => exact rfl
  | succ len ih =>
    rw [List.range'_succ, List.map_cons, tspChain_cons]
    refine ⟨rfl, ?_⟩
    rw [tspF_face S a, show a + (len + 1) = a + 1 + len by omega]
    exact ih (a + 1)

lemma tspF_sum (τ : M.TorusCoords) {G : D → ℤ × ℤ} (hG : ∀ d, G (M.φ d) = G d + τ.ω d)
    {n : ℕ} (S : M.VFCurve n) (a : ℕ) :
    (((List.range' a (n + 1)).map (tspF S)).map (tspK M G)).sum = τ.curveCls S := by
  rw [List.map_map, tsp_sum_period (tspK M G ∘ tspF S) (n + 1)
      (fun k => by simp only [Function.comp_apply, tspF_per]) a,
    tsp_sum_range'_zero, τ.curveCls_eq_sumG' S hG]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, tspF_val, tspK]

 

 

theorem isSimple_of_min_pf (τ : M.TorusCoords) {Y XA XB : ℤ × ℤ} (hY : Lattice.Primitive Y)
    (hwdA : ∀ m (S : M.VFCurve m), det XA (τ.curveCls S) ≤ (m : ℤ) + 1)
    (hwdB : ∀ m (S : M.VFCurve m), det XB (τ.curveCls S) ≤ (m : ℤ) + 1)
    (hBY : det XB Y = det XA Y) (hne : XB ≠ XA)
    {n : ℕ} (S : M.VFCurve n) (hS : τ.curveCls S = Y) (hn : ((n + 1 : ℕ) : ℤ) = det XA Y)
    (hmin : ∀ m (S' : M.VFCurve m), τ.curveCls S' = Y → n ≤ m) : S.IsSimple := by
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  have hsplit := tsp_split τ hY hwdA hwdB hBY hne hn hmin hG
  have hsum : ∀ a, (((List.range' a (n + 1)).map (tspF S)).map (tspK M G)).sum = Y :=
    fun a => (tspF_sum τ hG S a).trans hS
  have hmemsc : ∀ (a len : ℕ), ∀ p ∈ (List.range' a len).map (tspF S),
      M.σ.SameCycle p.1 p.2 := by
    intro a len p hp
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hp
    exact tspF_sc S k
  
  have vkey : ∀ a b : ℕ, a < b → b ≤ n →
      M.vert (tspF S a).1 = M.vert (tspF S b).1 → False := by
    intro a b hab hbn hv
    have hsc := (M.vert_eq_iff _ _).1 hv
    have c1 := tspF_chain S (a + 1) (b - a - 1)
    rw [show a + 1 + (b - a - 1) = b by omega, ← tspF_face S a] at c1
    have c2 := tspF_chain S (b + 1) (n + a - b)
    rw [show b + 1 + (n + a - b) = a + (n + 1) by omega, tspF_per, ← tspF_face S b] at c2
    have hs := hsum a
    rw [List.map_map, show n + 1 = b - a - 1 + 1 + (n + a - b + 1) by omega, tsp_sum_split4,
      show a + (b - a - 1 + 1) = b by omega] at hs
    refine hsplit (((tspF S b).1, (tspF S a).2) :: (List.range' (a + 1) (b - a - 1)).map (tspF S))
      (((tspF S a).1, (tspF S b).2) :: (List.range' (b + 1) (n + a - b)).map (tspF S))
      (M.cornerFace (tspF S b).1) (M.cornerFace (tspF S a).1)
      (tspChain_cons.2 ⟨rfl, c1⟩) (tspChain_cons.2 ⟨rfl, c2⟩) ?_ ?_ ?_ (by simp) (by simp) ?_
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hsc.symm.trans (tspF_sc S a)
      · exact hmemsc _ _ p hp
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hsc.trans (tspF_sc S b)
      · exact hmemsc _ _ p hp
    · simp only [List.length_cons, List.length_map, List.length_range']
      omega
    · rw [← hs]
      simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_apply, tspK]
      abel
  
  have fkey : ∀ a b : ℕ, a < b → b ≤ n →
      M.cornerFace (tspF S a).2 = M.cornerFace (tspF S b).2 → False := by
    intro a b hab hbn hf
    have c1 := tspF_chain S (a + 1) (b - a)
    rw [show a + 1 + (b - a) = b + 1 by omega, ← tspF_face S b, ← hf, tspF_face S a] at c1
    have c2 := tspF_chain S (b + 1) (n + 1 - (b - a))
    rw [show b + 1 + (n + 1 - (b - a)) = a + 1 + (n + 1) by omega, tspF_per, ← tspF_face S b,
      ← hf, tspF_face S a] at c2
    have hs := hsum (a + 1)
    rw [List.map_map, show n + 1 = (b - a) + (n + 1 - (b - a)) by omega, tsp_sum_range'_add,
      show a + 1 + (b - a) = b + 1 by omega] at hs
    refine hsplit ((List.range' (a + 1) (b - a)).map (tspF S))
      ((List.range' (b + 1) (n + 1 - (b - a))).map (tspF S))
      (M.cornerFace (tspF S (a + 1)).1) (M.cornerFace (tspF S (a + 1)).1) c1 c2
      (hmemsc _ _) (hmemsc _ _) ?_ ?_ ?_ ?_
    · simp only [List.length_map, List.length_range']
      omega
    · simp only [List.length_map, List.length_range']
      omega
    · simp only [List.length_map, List.length_range']
      omega
    · rw [List.map_map, List.map_map]
      exact hs
  show Injective S.vertex ∧ Injective S.face
  refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩
  · by_contra hij'
    have hne' : i.val ≠ j.val := fun h => hij' (Fin.ext h)
    have hv : ∀ k : Fin (n + 1), S.vertex k = M.vert (tspF S k.val).1 := fun k => by
      simp only [tspF_val, VFCurve.vertex]
    rw [hv, hv] at hij
    rcases Nat.lt_or_gt_of_ne hne' with h | h
    · exact vkey _ _ h (Nat.le_of_lt_succ j.isLt) hij
    · exact vkey _ _ h (Nat.le_of_lt_succ i.isLt) hij.symm
  · by_contra hij'
    have hne' : i.val ≠ j.val := fun h => hij' (Fin.ext h)
    have hv : ∀ k : Fin (n + 1), S.face k = M.cornerFace (tspF S k.val).2 := fun k => by
      simp only [tspF_val, VFCurve.face]
    rw [hv, hv] at hij
    rcases Nat.lt_or_gt_of_ne hne' with h | h
    · exact fkey _ _ h (Nat.le_of_lt_succ j.isLt) hij
    · exact fkey _ _ h (Nat.le_of_lt_succ i.isLt) hij.symm

end GNW.CMap.TorusCoords
end Source_TorusTightSimplePf

section Source_TorusPotential
open Equiv Function

namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}

 
theorem exists_arcPotential {A : Finset D} (w : M.Arc → ℤ)
    (hw : ∀ W : List M.Arc, M.IsSimpleClosedWalk A W → 0 ≤ (W.map w).sum) :
    ∃ P : M.Node → ℤ, ∀ a : M.Arc, M.IsArc A a → P a.src ≤ P a.tgt + w a :=
  exists_arcPotential_pf w hw

end GNW.CMap
end Source_TorusPotential
