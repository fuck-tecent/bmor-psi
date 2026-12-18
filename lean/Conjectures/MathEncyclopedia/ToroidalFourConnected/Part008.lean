import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part003
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_TorusHomologyRadial
open Equiv Function


namespace GNW

namespace CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}

section Corner

variable (M)

 
def cornerDiff (g : D → ℤ) (d : D) : ℤ := g d - g (M.σ.symm (M.α d))

 
def FourCorner (g : D → ℤ) : Prop :=
  ∀ d, g d - g (M.σ.symm (M.α d)) + g (M.α d) - g (M.σ.symm d) = 0

 
def cornerPair (n g : D → ℤ) : ℤ := ∑ d, n d * M.cornerDiff g d

lemma vert_σ_symm (d : D) : M.vert (M.σ.symm d) = M.vert d := by
  rw [← M.vert_σ (M.σ.symm d), Equiv.apply_symm_apply]

 
lemma isCocycle_cornerDiff {g : D → ℤ} (hg : M.FourCorner g) : M.IsCocycle (M.cornerDiff g) := by
  refine ⟨fun d => ?_, fun F => ?_⟩
  · have := hg d
    simp only [cornerDiff, M.α_α']
    linarith
  · have e : ∀ d, M.cornerDiff g d = g (M.σ.symm d) - g (M.σ.symm (M.φ d)) := by
      intro d
      have := hg d
      simp only [cornerDiff, M.φ_apply, Equiv.symm_apply_apply]
      linarith
    simp only [e, Finset.sum_sub_distrib]
    rw [sub_eq_zero, Finset.sum_filter, Finset.sum_filter,
      ← Equiv.sum_comp M.φ (fun x => if M.face x = F then g (M.σ.symm x) else 0)]
    simp only [M.face_φ]

 
lemma exists_face_of_cornerDiff {g : D → ℤ} (hg : ∀ d, M.cornerDiff g d = 0) :
    ∃ b : M.Face → ℤ, ∀ d, g d = b (M.cornerFace d) := by
  have hφ : ∀ x, g (M.σ.symm (M.φ x)) = g (M.σ.symm x) := by
    intro x
    have := hg (M.α x)
    simp only [cornerDiff, M.α_α'] at this
    simp only [M.φ_apply, Equiv.symm_apply_apply]
    linarith
  have hpow : ∀ (k : ℕ) x, g (M.σ.symm ((M.φ ^ k) x)) = g (M.σ.symm x) := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih => intro x; rw [pow_succ', Perm.mul_apply, hφ, ih]
  refine ⟨fun F => g (M.σ.symm (Quotient.out (s := M.faceSetoid) F)), fun d => ?_⟩
  have hF : M.face (Quotient.out (s := M.faceSetoid) (M.cornerFace d)) = M.face (M.σ d) :=
    Quotient.out_eq _
  obtain ⟨k, hk⟩ := ((M.face_eq_iff _ _).1 hF).exists_nat_pow_eq
  show g d = g (M.σ.symm (Quotient.out (s := M.faceSetoid) (M.cornerFace d)))
  rw [← hpow k, hk, Equiv.symm_apply_apply]

 
lemma sigmaPot_sub {n Q : D → ℤ} (hQ : ∀ c, Q (M.σ c) = Q c + M.flowN n (M.σ c)) (y : D) :
    Q y - Q (M.σ.symm y) = n y - n (M.α y) := by
  have := hQ (M.σ.symm y)
  simp only [Equiv.apply_symm_apply, flowN] at this
  linarith

 
lemma fourCorner_of_sigmaPot {n Q : D → ℤ} (hQ : ∀ c, Q (M.σ c) = Q c + M.flowN n (M.σ c)) :
    M.FourCorner Q := by
  intro d
  have h1 := M.sigmaPot_sub hQ d
  have h2 := M.sigmaPot_sub hQ (M.α d)
  simp only [M.α_α'] at h2
  linarith

 
lemma cornerPair_self {n Q : D → ℤ} (hQ : ∀ c, Q (M.σ c) = Q c + M.flowN n (M.σ c)) :
    M.cornerPair n Q = 0 := by
  have hQ' := M.sigmaPot_sub hQ
  have e1 : ∑ d, n d * Q (M.σ.symm (M.α d)) = ∑ y, n (M.α y) * Q (M.σ.symm y) := by
    rw [← Equiv.sum_comp M.α]
    simp only [M.α_α']
  have e2 : ∑ y, Q (M.σ.symm y) ^ 2 = ∑ y, Q y ^ 2 :=
    Equiv.sum_comp M.σ.symm (fun y => Q y ^ 2)
  have e3 : ∑ y, n (M.α y) ^ 2 = ∑ y, n y ^ 2 :=
    Equiv.sum_comp M.α (fun y => n y ^ 2)
  have key : ∑ y, (2 * (n y * Q y) - 2 * (n (M.α y) * Q (M.σ.symm y))) =
      ∑ y, ((Q y ^ 2 - Q (M.σ.symm y) ^ 2) + (n y ^ 2 - n (M.α y) ^ 2)) := by
    refine Finset.sum_congr rfl fun y _ => ?_
    linear_combination (n y + n (M.α y) - Q y - Q (M.σ.symm y)) * hQ' y
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, e2, e3, ← Finset.mul_sum, ← Finset.mul_sum] at key
  have hP : M.cornerPair n Q = ∑ y, n y * Q y - ∑ y, n (M.α y) * Q (M.σ.symm y) := by
    rw [← e1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [cornerDiff]
    ring
  rw [hP]
  linarith

 
lemma cornerPair_swap {n₁ n₂ Q₁ Q₂ : D → ℤ}
    (h₁ : ∀ c, Q₁ (M.σ c) = Q₁ c + M.flowN n₁ (M.σ c))
    (h₂ : ∀ c, Q₂ (M.σ c) = Q₂ c + M.flowN n₂ (M.σ c)) :
    M.cornerPair n₁ Q₂ + M.cornerPair n₂ Q₁ = 0 := by
  have h12 : ∀ c, (Q₁ + Q₂) (M.σ c) = (Q₁ + Q₂) c + M.flowN (n₁ + n₂) (M.σ c) := by
    intro c
    simp only [Pi.add_apply, h₁, h₂, flowN]
    ring
  have h := M.cornerPair_self h12
  have e : M.cornerPair (n₁ + n₂) (Q₁ + Q₂) = M.cornerPair n₁ Q₁ + M.cornerPair n₁ Q₂ +
      M.cornerPair n₂ Q₁ + M.cornerPair n₂ Q₂ := by
    simp only [cornerPair, cornerDiff, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  rw [M.cornerPair_self h₁, M.cornerPair_self h₂, h] at e
  linarith

 
lemma sum_mul_coboundary {m : D → ℤ} (hm : M.BalancedN m) (a : M.Vertex → ℤ) :
    ∑ d, m d * (a (M.head d) - a (M.vert d)) = 0 := by
  have e1 : ∑ d, m d * a (M.head d) = ∑ d, m (M.α d) * a (M.vert d) := by
    rw [← Equiv.sum_comp M.α]
    simp only [head, M.α_α']
  have e2 : ∑ d, M.flowN m d * a (M.vert d) = 0 := by
    rw [← Finset.sum_fiberwise Finset.univ M.vert]
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [Finset.sum_congr rfl (g := fun d => M.flowN m d * a v)
      (fun d hd => by rw [(Finset.mem_filter.1 hd).2]), ← Finset.sum_mul, hm v, zero_mul]
  have e3 : ∑ d, M.flowN m d * a (M.vert d) =
      ∑ d, m d * a (M.vert d) - ∑ d, m (M.α d) * a (M.vert d) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [flowN]
    ring
  rw [Finset.sum_congr rfl (fun d _ => mul_sub (m d) _ _), Finset.sum_sub_distrib, e1]
  linarith

end Corner

namespace TorusCoords

variable {τ : M.TorusCoords}

lemma pairN_fst (m : D → ℤ) : (τ.pairN m).1 = ∑ d, m d * (τ.ω d).1 := by
  simp [TorusCoords.pairN, Prod.fst_sum]

lemma pairN_snd (m : D → ℤ) : (τ.pairN m).2 = ∑ d, m d * (τ.ω d).2 := by
  simp [TorusCoords.pairN, Prod.snd_sum]

 
lemma Basis.cornerPair_eq (B : τ.Basis) {n Q : D → ℤ}
    (hQ : ∀ c, Q (M.σ c) = Q c + M.flowN n (M.σ c)) {m : D → ℤ} (hm : M.BalancedN m) :
    M.cornerPair m Q =
      M.cornerPair B.nx Q * (τ.pairN m).1 + M.cornerPair B.ny Q * (τ.pairN m).2 := by
  obtain ⟨a, ha⟩ := B.decomp (M.cornerDiff Q) (M.isCocycle_cornerDiff (M.fourCorner_of_sigmaPot hQ))
  have ha' : ∀ d, M.cornerDiff Q d = M.cornerPair B.nx Q * (τ.ω d).1 +
      M.cornerPair B.ny Q * (τ.ω d).2 + (a (M.head d) - a (M.vert d)) := ha
  have h3 := M.sum_mul_coboundary hm a
  rw [pairN_fst, pairN_snd, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [← sub_eq_zero, ← h3, cornerPair, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [ha' d]
  ring

 
theorem Basis.exists_radial (B : τ.Basis) : ∃ s : ℤ, ∀ G : D → ℤ × ℤ,
    (∀ d, G (M.φ d) = G d + τ.ω d) → ∀ m : D → ℤ, M.BalancedN m → ∀ Q : D → ℤ,
    (∀ c, Q (M.σ c) = Q c + M.flowN m (M.σ c)) →
    ∃ (a : M.Vertex → ℤ) (b : M.Face → ℤ), ∀ d,
      Q d + s * det (τ.pairN m) (G (M.σ d)) + a (M.vert d) = b (M.cornerFace d) := by
  obtain ⟨Qx, hQx⟩ := M.exists_sigmaPotential B.nx_bal
  obtain ⟨Qy, hQy⟩ := M.exists_sigmaPotential B.ny_bal
  refine ⟨M.cornerPair B.ny Qx, fun G hG m hm Q hQ => ?_⟩
  have hxx := M.cornerPair_self hQx
  have hyy := M.cornerPair_self hQy
  have hxy := M.cornerPair_swap hQx hQy
  have hmx := B.cornerPair_eq hQx hm
  have hmy := B.cornerPair_eq hQy hm
  have hQx' := M.cornerPair_swap hQ hQx
  have hQy' := M.cornerPair_swap hQ hQy
  have c1 : M.cornerPair B.nx Q = -(M.cornerPair B.ny Qx * (τ.pairN m).2) := by
    linear_combination hQx' - hmx - (τ.pairN m).1 * hxx
  have c2 : M.cornerPair B.ny Q = M.cornerPair B.ny Qx * (τ.pairN m).1 := by
    linear_combination hQy' - hmy - (τ.pairN m).2 * hyy - (τ.pairN m).1 * hxy
  obtain ⟨a, ha⟩ := B.decomp (M.cornerDiff Q) (M.isCocycle_cornerDiff (M.fourCorner_of_sigmaPot hQ))
  have ha' : ∀ d, M.cornerDiff Q d = M.cornerPair B.nx Q * (τ.ω d).1 +
      M.cornerPair B.ny Q * (τ.ω d).2 + (a (M.head d) - a (M.vert d)) := ha
  have hg' : ∀ d, M.cornerDiff (fun d => Q d + M.cornerPair B.nx Q * (G (M.σ d)).1 +
      M.cornerPair B.ny Q * (G (M.σ d)).2 + a (M.vert d)) d = 0 := by
    intro d
    have hGd : G (M.σ d) = G (M.α d) - τ.ω d := by
      have := hG (M.α d)
      rw [M.φ_apply, M.α_α', τ.ω_α] at this
      rw [this]
      abel
    have hv : M.vert (M.σ.symm (M.α d)) = M.head d := M.vert_σ_symm _
    have h := ha' d
    simp only [cornerDiff] at h ⊢
    rw [Equiv.apply_symm_apply, hGd, hv, Prod.fst_sub, Prod.snd_sub]
    linear_combination h
  obtain ⟨b, hb⟩ := M.exists_face_of_cornerDiff hg'
  refine ⟨a, b, fun d => ?_⟩
  rw [← hb d, det, c1, c2]
  ring

end TorusCoords

end CMap

end GNW
end Source_TorusHomologyRadial

section Source_TorusHomologyWalk
open Equiv Function


namespace GNW

namespace CMap

variable {D : Type*} [Fintype D] [DecidableEq D] (M : CMap D)

 

 
def homDual : CMap D where
  σ := M.φ
  α := M.α
  α_α := M.α_α
  α_ne := M.α_ne

@[simp] lemma homDual_σ : M.homDual.σ = M.φ := rfl
@[simp] lemma homDual_α : M.homDual.α = M.α := rfl

lemma homDual_vert (d : D) : M.homDual.vert d = M.face d := rfl
lemma homDual_head (d : D) : M.homDual.head d = M.face (M.α d) := rfl

 

 
def IsVWalk : M.Vertex → List D → M.Vertex → Prop
  | u, [], w => u = w
  | u, d :: L, w => M.vert d = u ∧ IsVWalk (M.head d) L w

variable {M}

@[simp] lemma isVWalk_nil {u w : M.Vertex} : M.IsVWalk u [] w ↔ u = w := Iff.rfl

@[simp] lemma isVWalk_cons {u w : M.Vertex} {d : D} {L : List D} :
    M.IsVWalk u (d :: L) w ↔ M.vert d = u ∧ M.IsVWalk (M.head d) L w := Iff.rfl

lemma IsVWalk.append : ∀ {u v w : M.Vertex} {L L' : List D},
    M.IsVWalk u L v → M.IsVWalk v L' w → M.IsVWalk u (L ++ L') w
  | u, v, w, [], L', h, h' => by
    simp only [isVWalk_nil] at h
    subst h
    simpa using h'
  | u, v, w, d :: L, L', h, h' => by
    simp only [isVWalk_cons] at h
    simp only [List.cons_append, isVWalk_cons]
    exact ⟨h.1, IsVWalk.append h.2 h'⟩

lemma IsVWalk.reverse : ∀ {u w : M.Vertex} {L : List D},
    M.IsVWalk u L w → M.IsVWalk w (L.reverse.map M.α) u
  | u, w, [], h => by
    simp only [isVWalk_nil] at h
    subst h
    simp
  | u, w, d :: L, h => by
    simp only [isVWalk_cons] at h
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
    refine IsVWalk.append (IsVWalk.reverse h.2) ?_
    simp only [isVWalk_cons, isVWalk_nil]
    refine ⟨rfl, ?_⟩
    rw [← h.1]
    simp [head]

 
def repList (L : List D) : ℕ → List D
  | 0 => []
  | k + 1 => L ++ repList L k

lemma IsVWalk.repList {u : M.Vertex} {L : List D} (h : M.IsVWalk u L u) :
    ∀ k, M.IsVWalk u (CMap.repList L k) u
  | 0 => by simp [CMap.repList]
  | k + 1 => by
    simp only [CMap.repList]
    exact h.append (IsVWalk.repList h k)

lemma mem_repList {L : List D} {d : D} : ∀ {k}, d ∈ CMap.repList L k → d ∈ L
  | 0, h => by simp [CMap.repList] at h
  | k + 1, h => by
    simp only [CMap.repList, List.mem_append] at h
    rcases h with h | h
    · exact h
    · exact mem_repList h

lemma sum_repList {A : Type*} [AddCommMonoid A] (L : List D) (f : D → A) :
    ∀ k, ((CMap.repList L k).map f).sum = k • (L.map f).sum
  | 0 => by simp [CMap.repList]
  | k + 1 => by
    simp only [CMap.repList, List.map_append, List.sum_append, sum_repList L f k]
    rw [succ_nsmul']

lemma repList_ne_nil {L : List D} (hL : L ≠ []) {k : ℕ} (hk : k ≠ 0) : CMap.repList L k ≠ [] := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  simp [CMap.repList, hL]

lemma sum_reverse_map_α (L : List D) (g : D → ℤ) (hg : ∀ d, g (M.α d) = -g d) :
    ((L.reverse.map M.α).map g).sum = -(L.map g).sum := by
  rw [List.map_map, List.map_reverse, List.sum_reverse]
  induction L with
  | nil => simp
  | cons d L ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, hg, ih]
    ring

variable (M) in
 
def powList (L : List D) (k : ℤ) : List D :=
  if 0 ≤ k then CMap.repList L k.toNat else CMap.repList (L.reverse.map M.α) (-k).toNat

lemma IsVWalk.powList {u : M.Vertex} {L : List D} (h : M.IsVWalk u L u) (k : ℤ) :
    M.IsVWalk u (M.powList L k) u := by
  unfold CMap.powList
  split_ifs
  · exact h.repList _
  · exact h.reverse.repList _

lemma sum_powList (L : List D) (g : D → ℤ) (hg : ∀ d, g (M.α d) = -g d) (k : ℤ) :
    ((M.powList L k).map g).sum = k * (L.map g).sum := by
  unfold CMap.powList
  split_ifs with hk
  · rw [sum_repList, nsmul_eq_mul, Int.toNat_of_nonneg hk]
  · rw [sum_repList, nsmul_eq_mul, sum_reverse_map_α L g hg, Int.toNat_of_nonneg (by omega)]
    ring

lemma mem_powList {L : List D} {k : ℤ} {d : D} (h : d ∈ M.powList L k) :
    d ∈ L ∨ ∃ e ∈ L, d = M.α e := by
  unfold CMap.powList at h
  split_ifs at h
  · exact Or.inl (mem_repList h)
  · have := mem_repList h
    simp only [List.mem_map, List.mem_reverse] at this
    obtain ⟨e, he, rfl⟩ := this
    exact Or.inr ⟨e, he, rfl⟩

lemma powList_ne_nil {L : List D} (hL : L ≠ []) {k : ℤ} (hk : k ≠ 0) : M.powList L k ≠ [] := by
  unfold CMap.powList
  split_ifs with h
  · exact repList_ne_nil hL (by omega)
  · exact repList_ne_nil (by simpa using hL) (by omega)

lemma IsVWalk.getElem_succ : ∀ {u w : M.Vertex} {L : List D}, M.IsVWalk u L w →
    ∀ (i : ℕ) (h : i + 1 < L.length), M.vert L[i + 1] = M.head L[i]
  | u, w, [], _, i, h => by simp at h
  | u, w, d :: L, hw, i, h => by
    simp only [isVWalk_cons] at hw
    cases i with
    | zero =>
      cases L with
      | nil => simp at h
      | cons e L =>
        simp only [isVWalk_cons] at hw
        simpa using hw.2.1
    | succ i =>
      simp only [List.getElem_cons_succ]
      exact IsVWalk.getElem_succ hw.2 i (by simp at h; omega)

lemma IsVWalk.vert_getElem_zero {u w : M.Vertex} {L : List D} (hw : M.IsVWalk u L w)
    (h : 0 < L.length) : M.vert L[0] = u := by
  cases L with
  | nil => simp at h
  | cons d L =>
    simp only [isVWalk_cons] at hw
    simpa using hw.1

lemma IsVWalk.head_getLast : ∀ {u w : M.Vertex} {L : List D} (hw : M.IsVWalk u L w)
    (h : L ≠ []), M.head (L.getLast h) = w
  | u, w, [], _, h => absurd rfl h
  | u, w, [d], hw, _ => by
    simp only [isVWalk_cons, isVWalk_nil] at hw
    simpa using hw.2
  | u, w, d :: e :: L, hw, _ => by
    simp only [isVWalk_cons] at hw
    rw [List.getLast_cons (List.cons_ne_nil e L)]
    exact IsVWalk.head_getLast (show M.IsVWalk (M.head d) (e :: L) w from hw.2) _

 

namespace VFCurve

 
def ofDarts {n : ℕ} (w : Fin (n + 1) → D) (hσ : ∀ i, M.σ (w i) ≠ w i)
    (hstep : ∀ i, M.face (M.α (w i)) = M.face (w (i + 1))) : M.VFCurve n where
  inC i := M.σ.symm (w i)
  outC := w
  same_vertex i := ⟨1, by simp⟩
  ne i h := by
    apply hσ i
    have := congrArg M.σ h
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  same_face i := by
    rw [M.cornerFace_eq]
    show _ = M.face (M.σ (M.σ.symm (w (i + 1))))
    rw [Equiv.apply_symm_apply]
    exact hstep i

lemma crossingN_ofDarts {n : ℕ} (w : Fin (n + 1) → D) (hσ : ∀ i, M.σ (w i) ≠ w i)
    (hstep : ∀ i, M.face (M.α (w i)) = M.face (w (i + 1))) (f : D → ℤ) :
    (ofDarts w hσ hstep).crossingN f = ∑ i, f (w i) := by
  unfold crossingN
  refine Finset.sum_congr rfl fun i _ => ?_
  set S := ofDarts w hσ hstep with hS
  have hlen : S.sectorLen i = 1 := by
    apply le_antisymm
    · exact Nat.find_min' _ ⟨one_pos, by simp [hS, ofDarts]⟩
    · exact S.sectorLen_pos i
  rw [S.sum_sector f i, hlen, Finset.sum_range_one, zero_add, pow_one]
  simp [hS, ofDarts]

end VFCurve

 

theorem exists_curve_of_dualWalk {F : M.homDual.Vertex} {L : List D} (hL : L ≠ [])
    (hw : M.homDual.IsVWalk F L F) (hσ : ∀ d ∈ L, M.σ d ≠ d) :
    ∃ n, ∃ S : M.VFCurve n, ∀ f : D → ℤ, S.crossingN f = (L.map f).sum := by
  obtain ⟨n, hn⟩ : ∃ n, L.length = n + 1 :=
    ⟨L.length - 1, by have := List.length_pos_of_ne_nil hL; omega⟩
  have key : ∀ (a b : ℕ) (ha : a < L.length) (hb : b < L.length), a = b → L[a] = L[b] := by
    intro a b ha hb h; subst h; rfl
  let w : Fin (n + 1) → D := fun i => L[i.val]'(by rw [hn]; exact i.isLt)
  have hwσ : ∀ i, M.σ (w i) ≠ w i := fun i => hσ _ (List.getElem_mem _)
  have hstep : ∀ i, M.face (M.α (w i)) = M.face (w (i + 1)) := by
    intro i
    show M.homDual.head (w i) = M.homDual.vert (w (i + 1))
    have hv : (i + 1 : Fin (n + 1)).val = if i = Fin.last n then 0 else i.val + 1 :=
      Fin.val_add_one i
    by_cases hi : i = Fin.last n
    · have h0 : (i + 1 : Fin (n + 1)).val = 0 := by rw [hv]; simp [hi]
      have e1 : w (i + 1) = L[0]'(by omega) := key _ _ _ _ h0
      have e2 : w i = L.getLast hL := by
        rw [List.getLast_eq_getElem]
        exact key _ _ _ _ (by rw [hi, Fin.val_last]; omega)
      rw [e1, e2, hw.head_getLast hL, hw.vert_getElem_zero (by omega)]
    · have h1 : (i + 1 : Fin (n + 1)).val = i.val + 1 := by rw [hv]; simp [hi]
      have hlt : i.val + 1 < L.length := by
        rw [hn]
        have : i.val ≠ n := fun h => hi (Fin.ext (by simpa using h))
        have := i.isLt
        omega
      have e1 : w (i + 1) = L[i.val + 1] := key _ _ _ _ h1
      rw [e1, hw.getElem_succ i.val hlt]
  refine ⟨n, VFCurve.ofDarts w hwσ hstep, fun f => ?_⟩
  rw [VFCurve.crossingN_ofDarts, ← List.ofFn_getElem_eq_map, List.sum_ofFn]
  exact Fintype.sum_equiv (finCongr hn.symm) _ _ (fun i => rfl)

end CMap

end GNW
end Source_TorusHomologyWalk

section Source_TorusCylLinkCorner
open Equiv Function


namespace GNW.CMap

variable {E : Type*} [Fintype E] [DecidableEq E] (N : CMap E)

private lemma vert_σ_pow_lnk (n : ℕ) (x : E) : N.vert ((N.σ ^ n) x) = N.vert x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Perm.mul_apply, N.vert_σ, ih]

private lemma corner_step_lnk (b : N.Face → ℤ) (f : E → ℤ)
    (hb : ∀ x, f x = b (N.face x) - b (N.face (N.α x))) (y : E) :
    b (N.cornerFace (N.σ y)) = b (N.cornerFace y) + -f (N.σ y) := by
  rw [hb, N.cornerFace_eq (N.σ y), cornerFace]; ring

private lemma pow_succ_ne_lnk {π : Perm E} {c c' : E} {k : ℕ} (hk : (π ^ k) c = c')
    (hmin : ∀ m < k, (π ^ m) c ≠ c') {i j : ℕ} (hij : i < j) (hj : j < k)
    (heq : (π ^ (i + 1)) c = (π ^ (j + 1)) c) : False := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt hij
  have h1 : (π ^ (p + 1)) c = c := by
    have : (π ^ (i + 1)) ((π ^ (p + 1)) c) = (π ^ (i + 1)) c := by
      rw [← Perm.mul_apply, ← pow_add, heq]
      have e : i + 1 + (p + 1) = i + p + 1 + 1 := by omega
      rw [e]
    exact (π ^ (i + 1)).injective this
  have h2 : (π ^ (k - (p + 1))) c = c' := by
    have : (π ^ k) c = (π ^ (k - (p + 1))) ((π ^ (p + 1)) c) := by
      rw [← Perm.mul_apply, ← pow_add]
      have e : k = k - (p + 1) + (p + 1) := by omega
      rw [← e]
    rw [h1] at this
    rw [← this]
    exact hk
  exact hmin _ (by omega) h2

 
theorem exists_corner_sub (b : N.Face → ℤ) (f : E → ℤ)
    (hb : ∀ x, f x = b (N.face x) - b (N.face (N.α x))) {c c' : E} (h : N.vert c = N.vert c') :
    ∃ T : Finset E, (∀ x ∈ T, N.vert x = N.vert c) ∧
      b (N.cornerFace c) - b (N.cornerFace c') = ∑ x ∈ T, f x := by
  classical
  have hsc : N.σ.SameCycle c c' := (N.vert_eq_iff c c').1 h
  have hex : ∃ k : ℕ, (N.σ ^ k) c = c' := hsc.exists_nat_pow_eq
  have hk : (N.σ ^ Nat.find hex) c = c' := Nat.find_spec hex
  have hmin : ∀ m < Nat.find hex, (N.σ ^ m) c ≠ c' := fun m hm => Nat.find_min hex hm
  have hpot := potential_pow' (π := N.σ) (h := fun x => -f x)
    (G := fun y => b (N.cornerFace y)) (corner_step_lnk N b f hb) (Nat.find hex) c
  rw [hk] at hpot
  refine ⟨(Finset.range (Nat.find hex)).image (fun j => (N.σ ^ (j + 1)) c), ?_, ?_⟩
  · intro x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    exact vert_σ_pow_lnk N _ _
  · rw [Finset.sum_image]
    · rw [hpot, Finset.sum_neg_distrib]; ring
    · intro i hi j hj hij
      simp only [Finset.coe_range, Set.mem_Iio] at hi hj
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact pow_succ_ne_lnk hk hmin hlt hj hij
      · exact pow_succ_ne_lnk hk hmin hlt hi hij.symm

theorem abs_corner_sub_le (b : N.Face → ℤ) (f : E → ℤ)
    (hb : ∀ x, f x = b (N.face x) - b (N.face (N.α x))) {v : N.Vertex}
    (hf : ∀ x, N.vert x = v → f x = -1 ∨ f x = 0 ∨ f x = 1)
    (hp : ∀ x y, N.vert x = v → N.vert y = v → f x = 1 → f y = 1 → x = y)
    (hq : ∀ x y, N.vert x = v → N.vert y = v → f x = -1 → f y = -1 → x = y)
    {c c' : E} (hc : N.vert c = v) (hc' : N.vert c' = v) :
    |b (N.cornerFace c) - b (N.cornerFace c')| ≤ 1 := by
  classical
  obtain ⟨T, hT, hsum⟩ := exists_corner_sub N b f hb (hc.trans hc'.symm)
  rw [hsum]
  have hTv : ∀ x ∈ T, N.vert x = v := fun x hx => (hT x hx).trans hc
  have hpt : ∀ x ∈ T,
      f x = (if f x = 1 then (1 : ℤ) else 0) - (if f x = -1 then (1 : ℤ) else 0) := by
    intro x hx
    rcases hf x (hTv x hx) with h | h | h <;> rw [h] <;> norm_num
  rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
  have h1 : (T.filter (fun x => f x = 1)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    rw [Finset.mem_filter] at hx hy
    exact hp x y (hTv x hx.1) (hTv y hy.1) hx.2 hy.2
  have h2 : (T.filter (fun x => f x = -1)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    rw [Finset.mem_filter] at hx hy
    exact hq x y (hTv x hx.1) (hTv y hy.1) hx.2 hy.2
  rw [abs_le]
  constructor <;> omega

theorem corner_eq_of_zero (b : N.Face → ℤ) (f : E → ℤ)
    (hb : ∀ x, f x = b (N.face x) - b (N.face (N.α x))) {v : N.Vertex}
    (hz : ∀ x, N.vert x = v → f x = 0) {c c' : E} (hc : N.vert c = v) (hc' : N.vert c' = v) :
    b (N.cornerFace c) = b (N.cornerFace c') := by
  obtain ⟨T, hT, hsum⟩ := exists_corner_sub N b f hb (hc.trans hc'.symm)
  have h0 : ∑ x ∈ T, f x = 0 := Finset.sum_eq_zero fun x hx => hz x ((hT x hx).trans hc)
  exact sub_eq_zero.1 (hsum.trans h0)

end GNW.CMap
end Source_TorusCylLinkCorner
