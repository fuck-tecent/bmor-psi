import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part007
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part021
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part038
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_TorusStripWalk
open Equiv Function


namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}

 

namespace VFCurve

variable {n : ℕ} {S : M.VFCurve n}

lemma strip_mem_sector_vert {i : Fin (n + 1)} {d : D} (hd : d ∈ S.sector i) :
    M.vert d = S.vertex i := by
  unfold VFCurve.sector at hd
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hd
  exact (M.vert_eq_iff _ _).2 (Equiv.Perm.sameCycle_pow_left.2 (Equiv.Perm.SameCycle.refl _ _))

lemma strip_pow_inC_ne_inC {i : Fin (n + 1)} {t : ℕ} (ht0 : 0 < t) (htL : t ≤ S.sectorLen i) :
    (M.σ ^ t) (S.inC i) ≠ S.inC i := by
  intro h
  have hL := S.pow_sectorLen i
  have h2 : (M.σ ^ S.sectorLen i) (S.inC i) = (M.σ ^ (S.sectorLen i - t)) (S.inC i) := by
    conv_lhs => rw [show S.sectorLen i = (S.sectorLen i - t) + t by omega, pow_add, Perm.mul_apply, h]
  rw [h2] at hL
  by_cases h0 : S.sectorLen i - t = 0
  · rw [h0, pow_zero, Perm.one_apply] at hL; exact S.ne i hL
  · exact S.sectorLen_min i (by omega) (by omega) hL

lemma strip_inC_not_mem_sector (i : Fin (n + 1)) : S.inC i ∉ S.sector i := by
  intro h
  unfold VFCurve.sector at h
  obtain ⟨j, hj, hj'⟩ := Finset.mem_image.1 h
  rw [Finset.mem_range] at hj
  exact strip_pow_inC_ne_inC (S := S) (Nat.succ_pos j) (by omega) hj'

lemma strip_pow_mem_sector {i : Fin (n + 1)} {t : ℕ} (ht0 : 0 < t) (htL : t ≤ S.sectorLen i) :
    (M.σ ^ t) (S.inC i) ∈ S.sector i := by
  unfold VFCurve.sector
  exact Finset.mem_image.2 ⟨t - 1, by rw [Finset.mem_range]; omega, by rw [Nat.sub_add_cancel ht0]⟩

lemma strip_not_corner_of_mem_sector (hS : S.IsSimple) {i : Fin (n + 1)} {x : D}
    (hx : x ∈ S.sector i) (hxe : x ≠ S.outC i) : ∀ j, x ≠ S.inC j ∧ x ≠ S.outC j := by
  intro j
  by_cases hij : j = i
  · subst hij; exact ⟨fun h => strip_inC_not_mem_sector (S := S) j (h ▸ hx), hxe⟩
  · have hv : M.vert x ≠ S.vertex j := by
      rw [strip_mem_sector_vert hx]; exact fun h => hij (hS.1 h).symm
    exact ⟨fun h => hv (by rw [h]; rfl), fun h => hv (by rw [h]; exact VFCurve.vert_outC S j)⟩

 
lemma strip_cut_σ_mem_sector (hS : S.IsSimple) {i : Fin (n + 1)} {x : D} (hx : x ∈ S.sector i) :
    S.cut.σ x ∈ S.sector i := by
  by_cases hxe : x = S.outC i
  · rw [hxe, VFCurve.cut_σ_outC hS]
    simpa using strip_pow_mem_sector (S := S) (i := i) (t := 1) one_pos (S.sectorLen_pos i)
  · rw [VFCurve.cut_σ_of_ne (S := S) (strip_not_corner_of_mem_sector hS hx hxe)]
    unfold VFCurve.sector at hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_range] at hj
    have hj1 : j + 1 < S.sectorLen i := by
      by_contra hcon
      apply hxe
      rw [show j + 1 = S.sectorLen i by omega]; exact S.pow_sectorLen i
    rw [← Perm.mul_apply, ← pow_succ']
    exact strip_pow_mem_sector (by omega) (by omega)

lemma strip_cut_σ_pow_mem_sector (hS : S.IsSimple) {i : Fin (n + 1)} {x : D}
    (hx : x ∈ S.sector i) (k : ℕ) : (S.cut.σ ^ k) x ∈ S.sector i := by
  induction k with
  | zero => simpa using hx
  | succ k ih => rw [pow_succ', Perm.mul_apply]; exact strip_cut_σ_mem_sector hS ih

 
lemma strip_mem_sector_of_cut_σ (hS : S.IsSimple) {i : Fin (n + 1)} {x : D}
    (hx : S.cut.σ x ∈ S.sector i) : x ∈ S.sector i := by
  obtain ⟨k, hk⟩ := ((Equiv.Perm.SameCycle.refl S.cut.σ x).apply_left).exists_nat_pow_eq
  rw [← hk]
  exact strip_cut_σ_pow_mem_sector hS hx k

 
lemma strip_sector_disjoint (hS : S.IsSimple) {i j : Fin (n + 1)} {d : D} (hi : d ∈ S.sector i)
    (hj : d ∈ S.sector j) : i = j :=
  hS.1 ((strip_mem_sector_vert hi).symm.trans (strip_mem_sector_vert hj))

lemma inSec_cut_σ_iff (hS : S.IsSimple) (d : D) : S.InSec (S.cut.σ d) ↔ S.InSec d :=
  ⟨fun ⟨i, hi⟩ => ⟨i, strip_mem_sector_of_cut_σ hS hi⟩,
    fun ⟨i, hi⟩ => ⟨i, strip_cut_σ_mem_sector hS hi⟩⟩

 
lemma crossingN_single (hS : S.IsSimple) (e : D) :
    S.crossingN (fun d => if d = e then 1 else 0) = S.secInd e := by
  unfold crossingN secInd
  simp only [Finset.sum_ite_eq']
  by_cases h : S.InSec e
  · rw [if_pos h]
    obtain ⟨i0, hi0⟩ := h
    rw [Finset.sum_eq_single i0]
    · rw [if_pos hi0]
    · intro j _ hj
      rw [if_neg]
      intro hej
      exact hj (strip_sector_disjoint hS hej hi0)
    · intro h; exact absurd (Finset.mem_univ i0) h
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun i _ => if_neg fun h' => h ⟨i, h'⟩

lemma crossingN_add (f g : D → ℤ) :
    S.crossingN (fun d => f d + g d) = S.crossingN f + S.crossingN g := by
  unfold crossingN
  simp only [Finset.sum_add_distrib]

lemma crossingN_sub (f g : D → ℤ) :
    S.crossingN (fun d => f d - g d) = S.crossingN f - S.crossingN g := by
  unfold crossingN
  simp only [Finset.sum_sub_distrib]

lemma crossingN_comb (a b c : ℤ) (f g h : D → ℤ) :
    S.crossingN (fun d => a * f d - b * g d - c * h d) =
      a * S.crossingN f - b * S.crossingN g - c * S.crossingN h := by
  unfold crossingN
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]

 
lemma strip_vert_prod_swap (l : List (Fin (n + 1))) (z : D) :
    M.vert ((l.map fun i => swap (S.inC i) (S.outC i)).prod z) = M.vert z := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, Perm.mul_apply]
    rw [← ih]
    generalize (l.map fun i => swap (S.inC i) (S.outC i)).prod z = w
    by_cases h1 : w = S.inC i
    · rw [h1, swap_apply_left, S.vert_outC, S.vert_inC]
    by_cases h2 : w = S.outC i
    · rw [h2, swap_apply_right, S.vert_inC, S.vert_outC]
    rw [swap_apply_of_ne_of_ne h1 h2]

lemma strip_vert_cut_σ (d : D) : M.vert (S.cut.σ d) = M.vert d := by
  rw [VFCurve.cut_σ, Perm.mul_apply, M.vert_σ, strip_vert_prod_swap]

end VFCurve

namespace TorusCoords

variable (τ : M.TorusCoords) {n : ℕ} (S : M.VFCurve n)

 
lemma strip_sameCycle_invariant {X Y : Type*} {π : Perm X} {v : X → Y} (hv : ∀ x, v (π x) = v x)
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

lemma pairN_comb (a b c : ℤ) (m₁ m₂ m₃ : D → ℤ) :
    τ.pairN (fun d => a * m₁ d - b * m₂ d - c * m₃ d) =
      a • τ.pairN m₁ - b • τ.pairN m₂ - c • τ.pairN m₃ := by
  unfold pairN
  simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]

 
theorem crossingN_faceBd (b : M.Face → ℤ) :
    S.crossingN (fun d => b (M.face d) - b (M.face (M.α d))) = 0 := by
  have hQ : ∀ c, (fun c => -b (M.cornerFace c)) (M.σ c) =
      (fun c => -b (M.cornerFace c)) c +
        (fun d => b (M.face d) - b (M.face (M.α d))) (M.σ c) := by
    intro c
    simp only [CMap.cornerFace]
    rw [M.face_α_eq_face_σ (M.σ c)]
    ring
  rw [S.crossingN_eq_radSum (f := fun d => b (M.face d) - b (M.face (M.α d)))
    (Q := fun c => -b (M.cornerFace c)) hQ]
  have h0 := S.radSum_vert_face (fun _ => (0 : ℤ)) (fun F => -b F)
  simpa only [zero_add] using h0

variable {τ}

 
theorem crossingN_balancedN (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) {C₁ C₂ : Finset D}
    (h₁ : M.Balanced C₁) (h₂ : M.Balanced C₂) (hdet : det (τ.cls C₁) (τ.cls C₂) ≠ 0)
    {m : D → ℤ} (hm : M.BalancedN m) :
    S.crossingN (M.flowN m) = det (τ.pairN m) (τ.curveCls S) := by
  have hb₁ := (M.balanced_iff_balancedN C₁).1 h₁
  have hb₂ := (M.balanced_iff_balancedN C₂).1 h₂
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = det (τ.cls C₁) (τ.cls C₂) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = det (τ.pairN m) (τ.cls C₂) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = det (τ.cls C₁) (τ.pairN m) := ⟨_, rfl⟩
  set m' : D → ℤ := fun d => δ * m d - x * ind C₁ d - y * ind C₂ d with hm'
  have hfl : ∀ d, M.flowN m' d =
      δ * M.flowN m d - x * M.flowN (ind C₁) d - y * M.flowN (ind C₂) d := by
    intro d; simp only [flowN, hm']; ring
  have hbal : M.BalancedN m' := by
    intro v
    simp only [hfl, Finset.sum_sub_distrib, ← Finset.mul_sum, hm v, hb₁ v, hb₂ v]
    ring
  have hpair : τ.pairN m' = 0 := by
    rw [hm', pairN_comb, ← cls_eq_pairN, ← cls_eq_pairN, hδ, hx, hy]
    ext <;> simp [det] <;> ring
  obtain ⟨b, hb⟩ := hZ m' hbal hpair
  have h0 : S.crossingN (M.flowN m') = 0 := by
    rw [show M.flowN m' = fun d => b (M.face d) - b (M.face (M.α d)) from funext hb]
    exact crossingN_faceBd S b
  have hlin : S.crossingN (M.flowN m') =
      δ * S.crossingN (M.flowN m) - x * S.crossingN (M.flowN (ind C₁)) -
        y * S.crossingN (M.flowN (ind C₂)) := by
    rw [show M.flowN m' = fun d =>
      δ * M.flowN m d - x * M.flowN (ind C₁) d - y * M.flowN (ind C₂) d from funext hfl]
    exact VFCurve.crossingN_comb _ _ _ _ _ _
  have e₁ : S.crossingN (M.flowN (ind C₁)) = det (τ.cls C₁) (τ.curveCls S) := by
    rw [← M.flow_eq_flowN, ← S.crossing_eq_crossingN]; exact hτ.1 n S C₁ h₁
  have e₂ : S.crossingN (M.flowN (ind C₂)) = det (τ.cls C₂) (τ.curveCls S) := by
    rw [← M.flow_eq_flowN, ← S.crossing_eq_crossingN]; exact hτ.1 n S C₂ h₂
  rw [hlin, e₁, e₂] at h0
  have hδ0 : δ ≠ 0 := by rw [hδ]; exact hdet
  apply mul_left_cancel₀ hδ0
  rw [hδ, hx, hy] at h0
  rw [hδ]
  unfold det at h0 ⊢
  linear_combination h0

variable {S}

 
lemma secInd_cut_σ (hS : S.IsSimple) (d : D) : S.secInd (S.cut.σ d) = S.secInd d := by
  rw [VFCurve.secInd, VFCurve.secInd]
  by_cases h : S.InSec d
  · rw [if_pos ((VFCurve.inSec_cut_σ_iff hS d).2 h), if_pos h]
  · rw [if_neg (fun h' => h ((VFCurve.inSec_cut_σ_iff hS d).1 h')), if_neg h]

variable (τ)

 
theorem cylReach_walk (hS : S.IsSimple) {p q : D × ℤ × ℤ} (h : τ.CylReach S p q) :
    ∃ m : D → ℤ,
      (∀ v : M.Vertex, ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), M.flowN m d =
        (if v = M.vert p.1 then 1 else 0) - (if v = M.vert q.1 then 1 else 0)) ∧
      τ.pairN m = q.2 - p.2 ∧
      S.crossingN (M.flowN m) = S.secInd p.1 - S.secInd q.1 := by
  induction h with
  | refl =>
    refine ⟨0, fun v => ?_, ?_, ?_⟩
    · simp [flowN]
    · simp [pairN]
    · simp [VFCurve.crossingN, flowN]
  | @tail x y _ hxy ih =>
    obtain ⟨m, hv, hp, hc⟩ := ih
    rcases hxy with rfl | rfl
    · refine ⟨m, fun v => ?_, hp, ?_⟩
      · rw [hv v]
        show _ = (if v = M.vert p.1 then 1 else 0) - (if v = M.vert (S.cut.σ x.1) then 1 else 0)
        rw [VFCurve.strip_vert_cut_σ]
      · rw [hc]
        show _ = S.secInd p.1 - S.secInd (S.cut.σ x.1)
        rw [secInd_cut_σ hS]
    · have hαiff : ∀ d, (M.α d = x.1) ↔ (d = M.α x.1) := fun d =>
        ⟨fun h => by rw [← h, M.α_α'], fun h => by rw [h, M.α_α']⟩
      have hfl : ∀ d, M.flowN (fun d => m d + if d = x.1 then 1 else 0) d =
          M.flowN m d + ((if d = x.1 then 1 else 0) - (if d = M.α x.1 then 1 else 0)) := by
        intro d
        simp only [flowN]
        rw [if_congr (hαiff d) rfl rfl]
        ring
      refine ⟨fun d => m d + if d = x.1 then 1 else 0, fun v => ?_, ?_, ?_⟩
      · simp only [hfl, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
          Finset.mem_filter, Finset.mem_univ, true_and, hv v]
        show _ = (if v = M.vert p.1 then 1 else 0) - (if v = M.vert (M.α x.1) then 1 else 0)
        simp only [@eq_comm _ (M.vert x.1) v, @eq_comm _ (M.vert (M.α x.1)) v]
        ring
      · unfold pairN at hp ⊢
        simp only [add_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hp]
        show _ = (x.2 + τ.ω x.1) - p.2
        abel
      · rw [show M.flowN (fun d => m d + if d = x.1 then 1 else 0) = fun d =>
            M.flowN m d + ((if d = x.1 then 1 else 0) - (if d = M.α x.1 then 1 else 0)) from
            funext hfl, VFCurve.crossingN_add, VFCurve.crossingN_sub,
          VFCurve.crossingN_single hS, VFCurve.crossingN_single hS, hc]
        show _ = S.secInd p.1 - S.secInd (M.α x.1)
        ring

variable {τ}

 
theorem cylReach_same_dart (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) (hS : S.IsSimple)
    {C₁ C₂ : Finset D} (h₁ : M.Balanced C₁) (h₂ : M.Balanced C₂)
    (hdet : det (τ.cls C₁) (τ.cls C₂) ≠ 0)
    {p q : D × ℤ × ℤ} (h : τ.CylReach S p q) (hd : p.1 = q.1) :
    det (q.2 - p.2) (τ.curveCls S) = 0 := by
  obtain ⟨m, hv, hp, hc⟩ := cylReach_walk τ hS h
  have hbal : M.BalancedN m := fun v => by rw [hv v, hd, sub_self]
  have := crossingN_balancedN S hτ hZ h₁ h₂ hdet hbal
  rw [hc, hd, sub_self, hp] at this
  exact this.symm

end TorusCoords

end GNW.CMap
end Source_TorusStripWalk

section Source_TorusStripReachAux
open Equiv Function


namespace GNW.CMap.TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords} {n : ℕ}
  {S : M.VFCurve n}

 

lemma sr_sIdx_add (k : ℤ) : sIdx n (k + (n + 1)) = sIdx n k := by
  apply Fin.ext
  have h1 := sIdx_val n (k + (n + 1))
  have h2 := sIdx_val n k
  have h3 : (k + ((n : ℤ) + 1)) % ((n : ℤ) + 1) = k % ((n : ℤ) + 1) := by
    have := Int.add_mul_emod_self_right k 1 ((n : ℤ) + 1)
    rwa [one_mul] at this
  rw [h3] at h1
  exact_mod_cast h1.trans h2.symm

lemma sr_sIdx_succ (k : ℤ) : sIdx n (k + 1) = sIdx n k + 1 := by
  apply Fin.ext
  rw [Fin.val_add, Fin.val_one']
  have h1 := sIdx_val n (k + 1)
  have h2 := sIdx_val n k
  have key : ((((sIdx n k : ℕ) + 1 % (n + 1)) % (n + 1) : ℕ) : ℤ) = (k + 1) % ((n : ℤ) + 1) := by
    push_cast
    rw [h2, ← Int.add_emod]
  exact_mod_cast h1.trans key.symm

 

lemma sr_sameCycle_inv {X Y : Type*} {π : Perm X} {v : X → Y} (hv : ∀ x, v (π x) = v x)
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

 

lemma sr_cover_φ_pow_fst (m : ℕ) (p : D × ℤ × ℤ) : ((τ.cover.φ ^ m) p).1 = (M.φ ^ m) p.1 := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', Perm.mul_apply, cover_φ_apply, ih, pow_succ', Perm.mul_apply]

lemma sr_ι_cover_φ {G : D → ℤ × ℤ} (hG : ∀ d, G (M.φ d) = G d + τ.ω d) (r : D × ℤ × ℤ) :
    (τ.cover.φ r).2 - G (τ.cover.φ r).1 = r.2 - G r.1 := by
  simp only [cover_φ_apply]
  rw [hG]
  abel

lemma sr_ι_cover_φ_pow {G : D → ℤ × ℤ} (hG : ∀ d, G (M.φ d) = G d + τ.ω d) (m : ℕ)
    (p : D × ℤ × ℤ) : ((τ.cover.φ ^ m) p).2 - G ((τ.cover.φ ^ m) p).1 = p.2 - G p.1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Perm.mul_apply, sr_ι_cover_φ hG]
    exact ih

lemma sr_cover_face_eq_iff {G : D → ℤ × ℤ} (hG : ∀ d, G (M.φ d) = G d + τ.ω d)
    {p q : D × ℤ × ℤ} :
    τ.cover.face p = τ.cover.face q ↔ M.face p.1 = M.face q.1 ∧ p.2 - G p.1 = q.2 - G q.1 := by
  constructor
  · intro h
    have hsc := (τ.cover.face_eq_iff p q).1 h
    refine ⟨sr_sameCycle_inv (v := fun r : D × ℤ × ℤ => M.face r.1) (fun r => ?_) hsc,
      sr_sameCycle_inv (v := fun r : D × ℤ × ℤ => r.2 - G r.1) (fun r => ?_) hsc⟩
    · simp only [cover_φ_apply, M.face_φ]
    · simp only [cover_φ_apply]
      rw [hG]
      abel
  · rintro ⟨h1, h2⟩
    obtain ⟨m, hm⟩ := ((M.face_eq_iff _ _).1 h1).exists_nat_pow_eq
    have a1 : ((τ.cover.φ ^ m) p).1 = q.1 := (sr_cover_φ_pow_fst m p).trans hm
    have a2 := (sr_ι_cover_φ_pow hG m p).trans h2
    rw [a1] at a2
    have e : (τ.cover.φ ^ m) p = q := Prod.ext a1 ((sub_left_inj).1 a2)
    rw [← e]
    exact (τ.cover.face_eq_iff _ _).2 (sameCycle_pow_apply _ _ m)

lemma sr_eq_of_cover_face_eq {p q : D × ℤ × ℤ} (h : τ.cover.face p = τ.cover.face q)
    (h1 : p.1 = q.1) : p = q := by
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  have h2 := ((sr_cover_face_eq_iff hG).1 h).2
  rw [h1] at h2
  exact Prod.ext h1 ((sub_left_inj).1 h2)

lemma sr_cover_face_pow (m : ℕ) (p : D × ℤ × ℤ) :
    τ.cover.face ((τ.cover.φ ^ m) p) = τ.cover.face p :=
  ((τ.cover.face_eq_iff _ _).2 (sameCycle_pow_apply _ _ m)).symm

lemma sr_segDisp_eq {G : D → ℤ × ℤ} (hG : ∀ d, G (M.φ d) = G d + τ.ω d) (i : Fin (n + 1)) :
    τ.segDisp S i = G (M.σ (S.inC (i + 1))) - G (M.σ (S.outC i)) := by
  unfold segDisp
  rw [← S.pow_segLen i, potential_pow hG]
  abel

 

lemma sr_cylReach_σ_pow (x : D) (z : ℤ × ℤ) (k : ℕ) :
    τ.CylReach S (x, z) ((S.cut.σ ^ k) x, z) := by
  induction k with
  | zero =>
    rewrite [pow_zero, Perm.one_apply]
    exact Relation.ReflTransGen.refl
  | succ k ih =>
    refine ih.tail (Or.inl ?_)
    rw [pow_succ', Perm.mul_apply]

lemma sr_cylReach_of_sameSV {p q : D × ℤ × ℤ} (h : SameSV S p q) : τ.CylReach S p q := by
  obtain ⟨k, hk⟩ := h.2.exists_nat_pow_eq
  have hq : q = ((S.cut.σ ^ k) p.1, p.2) := Prod.ext hk.symm h.1.symm
  rw [hq]
  exact sr_cylReach_σ_pow p.1 p.2 k

lemma sr_cylReach_symm {p q : D × ℤ × ℤ} (h : τ.CylReach S p q) : τ.CylReach S q p := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih =>
    refine Relation.ReflTransGen.trans ?_ ih
    rcases hst with rfl | rfl
    · exact sr_cylReach_of_sameSV ⟨rfl, ((Perm.SameCycle.refl _ _).apply_right).symm⟩
    · exact Relation.ReflTransGen.single (Or.inr (τ.cover.α_α _).symm)

lemma sr_cylStep_shift (w : ℤ × ℤ) {p q : D × ℤ × ℤ} (h : τ.CylStep S p q) :
    τ.CylStep S (p.1, p.2 + w) (q.1, q.2 + w) := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · right
    simp only [cover_α_apply, Prod.mk.injEq, true_and]
    abel

lemma sr_cylReach_shift (w : ℤ × ℤ) {p q : D × ℤ × ℤ} (h : τ.CylReach S p q) :
    τ.CylReach S (p.1, p.2 + w) (q.1, q.2 + w) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih => exact ih.tail (sr_cylStep_shift w hst)

 
lemma sr_cylReach_cover_φ_pow {p : D × ℤ × ℤ} {m : ℕ}
    (h : ∀ j < m, S.cut.φ ((M.φ ^ j) p.1) = M.φ ((M.φ ^ j) p.1)) :
    τ.CylReach S p ((τ.cover.φ ^ m) p) := by
  induction m with
  | zero =>
    rewrite [pow_zero, Perm.one_apply]
    exact Relation.ReflTransGen.refl
  | succ m ih =>
    refine (ih fun j hj => h j (by omega)).trans ?_
    have hm := h m (by omega)
    rw [← sr_cover_φ_pow_fst (τ := τ) m p] at hm
    set r := (τ.cover.φ ^ m) p with hr
    have e : (τ.cover.φ ^ (m + 1)) p = (S.cut.σ (τ.cover.α r).1, (τ.cover.α r).2) := by
      rw [pow_succ', Perm.mul_apply, ← hr]
      exact Prod.ext hm.symm rfl
    rw [e]
    exact Relation.ReflTransGen.head (Or.inr rfl) (Relation.ReflTransGen.single (Or.inl rfl))

 
lemma sr_cut_φ_of_not_mem {z : D} (hz : ∀ i, M.face z ≠ S.face i) : S.cut.φ z = M.φ z := by
  apply VFCurve.cut_φ_of_ne
  intro j
  constructor
  · intro h
    apply hz (j - 1)
    rw [← S.face_α_inC j, ← h, M.α_α']
  · intro h
    apply hz j
    rw [← S.face_α_outC j, ← h, M.α_α']

 
lemma sr_reach_anchor (hS : S.IsSimple) {p : D × ℤ × ℤ} {i : Fin (n + 1)} {x y : D}
    (hxy : (x = M.α (S.outC i) ∧ y = M.α (S.inC (i + 1))) ∨
      (x = M.α (S.inC (i + 1)) ∧ y = M.α (S.outC i)))
    (hp : M.face p.1 = S.face i)
    (hex : ∃ m : ℕ, (M.φ ^ m) p.1 = x ∧ ∀ k < m, (M.φ ^ k) p.1 ≠ y) :
    ∃ m : ℕ, (M.φ ^ m) p.1 = x ∧ τ.CylReach S p ((τ.cover.φ ^ m) p) := by
  classical
  have hex' : ∃ m : ℕ, (M.φ ^ m) p.1 = x := let ⟨m, hm, _⟩ := hex; ⟨m, hm⟩
  obtain ⟨m0, hm0, hy⟩ := hex
  refine ⟨Nat.find hex', Nat.find_spec hex', sr_cylReach_cover_φ_pow fun j hj => ?_⟩
  have hjx : (M.φ ^ j) p.1 ≠ x := Nat.find_min hex' hj
  have hjy : (M.φ ^ j) p.1 ≠ y := hy j (lt_of_lt_of_le hj (Nat.find_min' hex' hm0))
  have hw : M.φ.SameCycle (M.α (S.outC i)) ((M.φ ^ j) p.1) := by
    rw [← M.face_eq_iff, S.face_α_outC, ← hp]
    exact (M.face_eq_iff _ _).2 (sameCycle_pow_apply _ _ j)
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact VFCurve.cut_φ_agree_on_face hS i _ hw hjx hjy
  · exact VFCurve.cut_φ_agree_on_face hS i _ hw hjy hjx

 
theorem sr_cylReach_of_sface_eq (hS : S.IsSimple) {p q : D × ℤ × ℤ}
    (h : τ.sface S p = τ.sface S q) : τ.CylReach S p q := by
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  have h1 : τ.cover.face p = τ.cover.face q := congrArg Prod.fst h
  have h2 : S.cut.face p.1 = S.cut.face q.1 := congrArg Prod.snd h
  have hMf : M.face p.1 = M.face q.1 := ((sr_cover_face_eq_iff hG).1 h1).1
  by_cases hv : ∃ i, M.face p.1 = S.face i
  · obtain ⟨i, hi⟩ := hv
    have hqi : M.face q.1 = S.face i := hMf.symm.trans hi
    have key : ∀ x y, ((x = M.α (S.outC i) ∧ y = M.α (S.inC (i + 1))) ∨
        (x = M.α (S.inC (i + 1)) ∧ y = M.α (S.outC i))) →
        (∃ m : ℕ, (M.φ ^ m) p.1 = x ∧ ∀ k < m, (M.φ ^ k) p.1 ≠ y) →
        (∃ m : ℕ, (M.φ ^ m) q.1 = x ∧ ∀ k < m, (M.φ ^ k) q.1 ≠ y) → τ.CylReach S p q := by
      intro x y hxy hpx hqx
      obtain ⟨m, hm, hr⟩ := sr_reach_anchor (τ := τ) hS hxy hi hpx
      obtain ⟨m', hm', hr'⟩ := sr_reach_anchor (τ := τ) hS hxy hqi hqx
      have heq : (τ.cover.φ ^ m) p = (τ.cover.φ ^ m') q :=
        sr_eq_of_cover_face_eq (by rw [sr_cover_face_pow, sr_cover_face_pow, h1])
          (by rw [sr_cover_φ_pow_fst, sr_cover_φ_pow_fst, hm, hm'])
      rw [heq] at hr
      exact hr.trans (sr_cylReach_symm hr')
    rcases VFCurve.cut_face_of_mem hS hi with hc | hc
    · exact key _ _ (Or.inr ⟨rfl, rfl⟩) ((VFCurve.cut_face_eq_inC_iff hS hi).1 hc)
        ((VFCurve.cut_face_eq_inC_iff hS hqi).1 (h2.symm.trans hc))
    · exact key _ _ (Or.inl ⟨rfl, rfl⟩) ((VFCurve.cut_face_eq_outC_iff hS hi).1 hc)
        ((VFCurve.cut_face_eq_outC_iff hS hqi).1 (h2.symm.trans hc))
  · push Not at hv
    obtain ⟨m, hm⟩ := ((M.face_eq_iff _ _).1 hMf).exists_nat_pow_eq
    have hr : τ.CylReach S p ((τ.cover.φ ^ m) p) := sr_cylReach_cover_φ_pow fun j _ =>
      sr_cut_φ_of_not_mem fun i hi => hv i (by
        rw [← hi]; exact (M.face_eq_iff _ _).2 (sameCycle_pow_apply _ _ j))
    have heq : (τ.cover.φ ^ m) p = q :=
      sr_eq_of_cover_face_eq (by rw [sr_cover_face_pow, h1]) (by rw [sr_cover_φ_pow_fst, hm])
    rwa [heq] at hr

 

lemma sr_reachable_of_cylStep {p q : D × ℤ × ℤ} (h : τ.CylStep S p q) :
    (τ.stripGraph S).Reachable (τ.sface S p) (τ.sface S q) := by
  rcases eq_or_ne (τ.sface S p) (τ.sface S q) with he | he
  · rw [he]
  · apply SimpleGraph.Adj.reachable
    show τ.SAdj S _ _
    refine ⟨he, ?_⟩
    rcases h with rfl | rfl
    · exact ⟨p, (S.cut.σ p.1, p.2), ⟨rfl, (Perm.SameCycle.refl _ _).apply_right⟩,
        Or.inl rfl, Or.inl rfl⟩
    · exact ⟨p, p, ⟨rfl, Perm.SameCycle.refl _ _⟩, Or.inl rfl, Or.inr rfl⟩

lemma sr_reachable_of_cylReach {p q : D × ℤ × ℤ} (h : τ.CylReach S p q) :
    (τ.stripGraph S).Reachable (τ.sface S p) (τ.sface S q) := by
  induction h with
  | refl => exact SimpleGraph.Reachable.refl _
  | tail _ hst ih => exact ih.trans (sr_reachable_of_cylStep hst)

 

 
lemma sr_lstep (hS : S.IsSimple) (k : ℤ)
    (hsucc : τ.sPos S (k + 1) = τ.sPos S k + τ.segDisp S (sIdx n k)) :
    τ.CylReach S (τ.cover.α (S.outC (sIdx n k), τ.sPos S k))
      (τ.cover.α (S.outC (sIdx n (k + 1)), τ.sPos S (k + 1))) := by
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  rw [sr_sIdx_succ k]
  generalize sIdx n k = i at hsucc ⊢
  have hface : τ.sface S (τ.cover.α (S.outC i, τ.sPos S k)) =
      τ.sface S (M.σ (S.inC (i + 1)), τ.sPos S (k + 1)) := by
    refine Prod.ext ?_ ?_
    · show τ.cover.face _ = τ.cover.face _
      rw [sr_cover_face_eq_iff hG]
      refine ⟨?_, ?_⟩
      · show M.face (M.α (S.outC i)) = M.cornerFace (S.inC (i + 1))
        rw [← S.same_face, M.cornerFace_eq]
      · show (τ.sPos S k + τ.ω (S.outC i)) - G (M.α (S.outC i)) =
          τ.sPos S (k + 1) - G (M.σ (S.inC (i + 1)))
        rw [hsucc, sr_segDisp_eq hG i]
        have := hG (M.α (S.outC i))
        rw [M.φ_apply, M.α_α', τ.ω_α] at this
        rw [this]
        abel
    · show S.cut.face (M.α (S.outC i)) = S.cut.face (M.σ (S.inC (i + 1)))
      rw [← VFCurve.cut_σ_outC hS (i + 1)]
      show S.cut.face (S.cut.α (S.outC i)) = S.cut.cornerFace (S.outC (i + 1))
      rw [← S.cut.cornerFace_eq, VFCurve.cut_cornerFace_outC hS i (i + 1)]
  refine (sr_cylReach_of_sface_eq hS hface).trans
    ((sr_cylReach_of_sameSV (p := (M.σ (S.inC (i + 1)), τ.sPos S (k + 1)))
      (q := (S.outC (i + 1), τ.sPos S (k + 1))) ⟨rfl, ?_⟩).tail
      (Or.inr rfl))
  show S.cut.σ.SameCycle (M.σ (S.inC (i + 1))) (S.outC (i + 1))
  rw [← VFCurve.cut_σ_outC hS (i + 1)]
  exact ((Perm.SameCycle.refl _ _).apply_right).symm

 
lemma sr_cylReach_lgap (hS : S.IsSimple)
    (hsucc : ∀ k : ℤ, τ.sPos S (k + 1) = τ.sPos S k + τ.segDisp S (sIdx n k)) (k : ℤ) :
    τ.CylReach S (τ.cover.α (S.outC (sIdx n 0), τ.sPos S 0))
      (τ.cover.α (S.outC (sIdx n k), τ.sPos S k)) := by
  induction k using Int.induction_on with
  | zero => exact Relation.ReflTransGen.refl
  | succ i ih => exact ih.trans (sr_lstep hS i (hsucc i))
  | pred i ih =>
    have := sr_lstep (τ := τ) hS (-(i : ℤ) - 1) (hsucc _)
    rw [sub_add_cancel] at this
    exact ih.trans (sr_cylReach_symm this)

 
lemma sr_cylReach_base_shift (hS : S.IsSimple)
    (hsucc : ∀ k : ℤ, τ.sPos S (k + 1) = τ.sPos S k + τ.segDisp S (sIdx n k))
    (hadd : τ.sPos S (0 + (n + 1)) = τ.sPos S 0 + τ.curveCls S) :
    τ.CylReach S (τ.cover.α (S.outC (sIdx n 0), τ.sPos S 0))
      ((τ.cover.α (S.outC (sIdx n 0), τ.sPos S 0)).1,
        (τ.cover.α (S.outC (sIdx n 0), τ.sPos S 0)).2 + τ.curveCls S) := by
  have h := sr_cylReach_lgap (τ := τ) hS hsucc (0 + (n + 1))
  rw [sr_sIdx_add, hadd] at h
  have e : ((τ.cover.α (S.outC (sIdx n 0), τ.sPos S 0)).1,
      (τ.cover.α (S.outC (sIdx n 0), τ.sPos S 0)).2 + τ.curveCls S) =
      τ.cover.α (S.outC (sIdx n 0), τ.sPos S 0 + τ.curveCls S) := by
    simp only [cover_α_apply, Prod.mk.injEq, true_and]
    abel
  rw [e]
  exact h

 
lemma sr_cylReach_zsmul_of {b : D × ℤ × ℤ} {w : ℤ × ℤ} (hb : τ.CylReach S b (b.1, b.2 + w))
    (k : ℤ) : τ.CylReach S b (b.1, b.2 + k • w) := by
  have hstep : ∀ x : ℤ × ℤ, τ.CylReach S (b.1, x) (b.1, x + w) := by
    intro x
    have := sr_cylReach_shift (τ := τ) (S := S) (x - b.2) hb
    have e1 : (b.1, b.2 + (x - b.2)) = (b.1, x) := by
      simp only [Prod.mk.injEq, true_and]; abel
    have e2 : ((b.1, b.2 + w).1, (b.1, b.2 + w).2 + (x - b.2)) = (b.1, x + w) := by
      simp only [Prod.mk.injEq, true_and]; abel
    rwa [e1, e2] at this
  induction k using Int.induction_on with
  | zero =>
    rewrite [zero_smul, add_zero]
    exact Relation.ReflTransGen.refl
  | succ i ih =>
    refine ih.trans ?_
    rw [add_smul, one_smul, ← add_assoc]
    exact hstep _
  | pred i ih =>
    rw [sub_smul, one_smul]
    refine ih.trans (sr_cylReach_symm ?_)
    have e : b.2 + (-(i : ℤ) • w - w) + w = b.2 + -(i : ℤ) • w := by
      rw [add_assoc, sub_add_cancel]
    have := hstep (b.2 + (-(i : ℤ) • w - w))
    rwa [e] at this

 
lemma sr_eq_smul_of_det {a Γ w : ℤ × ℤ} (ha : det a Γ = 1) (hw : det w Γ = 0) :
    w = det a w • Γ := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨g1, g2⟩ := Γ
  obtain ⟨w1, w2⟩ := w
  simp only [det] at ha hw ⊢
  refine Prod.ext ?_ ?_
  · show w1 = (a1 * w2 - a2 * w1) * g1
    linear_combination (-w1) * ha + a1 * hw
  · show w2 = (a1 * w2 - a2 * w1) * g2
    linear_combination (-w2) * ha + a2 * hw

end GNW.CMap.TorusCoords
end Source_TorusStripReachAux

section Source_TorusFiveDiscCover
open Equiv Function

namespace GNW

namespace FiveDisc

open Equiv.Perm CMap


variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} (τ : M.TorusCoords)

 
def cvert (M : CMap D) (q : D × ℤ × ℤ) : M.Vertex × ℤ × ℤ := (M.vert q.1, q.2)

 
def cα (q : D × ℤ × ℤ) : D × ℤ × ℤ := (M.α q.1, q.2 + τ.ω q.1)

lemma cα_cα (q : D × ℤ × ℤ) : cα τ (cα τ q) = q := by
  rcases q with ⟨d, z⟩
  simp [cα, τ.ω_α]

 
def cstep (p q : D × ℤ × ℤ) : Prop := q = (M.σ p.1, p.2) ∨ q = cα τ p

 
def cshift (w : ℤ × ℤ) (q : D × ℤ × ℤ) : D × ℤ × ℤ := (q.1, q.2 + w)

 
def red (L : ℕ) (q : D × ℤ × ℤ) : D × QA L := (q.1, castZ L q.2)

lemma red_cα (L : ℕ) [NeZero L] (q : D × ℤ × ℤ) :
    red L (cα τ q) = (quotMap τ L).α (red L q) := by
  simp [red, cα]

lemma red_cstep (L : ℕ) [NeZero L] {p q : D × ℤ × ℤ} (h : cstep τ p q) :
    (quotMap τ L).step (red L p) (red L q) := by
  rcases h with rfl | rfl
  · left; rfl
  · right; exact red_cα τ L p

lemma red_reach (L : ℕ) [NeZero L] {p q : D × ℤ × ℤ} (h : Relation.ReflTransGen (cstep τ) p q) :
    Relation.ReflTransGen (quotMap τ L).step (red L p) (red L q) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih => exact ih.tail (red_cstep τ L hst)

lemma rtg_mono {α : Type*} {r p : α → α → Prop} (h : ∀ a b, r a b → p a b) {a b : α}
    (hab : Relation.ReflTransGen r a b) : Relation.ReflTransGen p a b := by
  induction hab with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h' ih => exact ih.tail (h _ _ h')

 

lemma int_eq_of_cast_eq {L : ℕ} {a b : ℤ} (h : (a : ZMod L) = (b : ZMod L))
    (hab : |a - b| < L) : a = b := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  have h' : (L : ℤ) ∣ a - b := by
    have := dvd_neg.2 h; simpa using this
  have : a - b = 0 := by
    by_contra hne
    have := Int.le_of_dvd (abs_pos.2 hne) ((dvd_abs _ _).2 h')
    linarith
  linarith

lemma castZ_inj {L : ℕ} {z z' : ℤ × ℤ} (h : castZ L z = castZ L z') (h1 : |z.1 - z'.1| < L)
    (h2 : |z.2 - z'.2| < L) : z = z' := by
  have e1 := congrArg Prod.fst h
  have e2 := congrArg Prod.snd h
  simp only [castZ] at e1 e2
  exact Prod.ext (int_eq_of_cast_eq e1 h1) (int_eq_of_cast_eq e2 h2)

 

lemma quotMap_sameCycle_iff (L : ℕ) [NeZero L] (p q : D × QA L) :
    (quotMap τ L).σ.SameCycle p q ↔ M.σ.SameCycle p.1 q.1 ∧ p.2 = q.2 :=
  sameCycle_prodCongr_iff M.σ p q

set_option maxHeartbeats 1600000 in
 
theorem exists_coverPGraph (hM : M.IsTorus) (hS : M.IsSimple) {d₁ d₂ : D} {v₁ v₂ : ℤ × ℤ}
    (hdet : det v₁ v₂ ≠ 0)
    (h₁ : Relation.ReflTransGen (cstep τ) (d₁, 0) (d₁, v₁))
    (h₂ : Relation.ReflTransGen (cstep τ) (d₂, 0) (d₂, v₂))
    (K : Finset (D × ℤ × ℤ)) (hKne : K.Nonempty) (hKα : ∀ q ∈ K, cα τ q ∈ K)
    (hKconn : ∀ q ∈ K, ∀ q' ∈ K,
      Relation.ReflTransGen (fun a b => b ∈ K ∧ (cvert M a = cvert M b ∨ b = cα τ a)) q q') :
    ∃ P : PGraph (M.Vertex × ℤ × ℤ), P.verts = K.image (cvert M) ∧
      ∀ x y, P.adj x y ↔ ∃ q ∈ K, cvert M q = x ∧ cvert M (cα τ q) = y := by
  classical
  
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ q ∈ K, |q.2.1| ≤ B ∧ |q.2.2| ≤ B := by
    refine ⟨∑ q ∈ K, (q.2.1.natAbs + q.2.2.natAbs), fun q hq => ?_⟩
    have hle := Finset.single_le_sum (f := fun q : D × ℤ × ℤ => q.2.1.natAbs + q.2.2.natAbs)
      (fun _ _ => Nat.zero_le _) hq
    constructor
    · rw [Int.abs_eq_natAbs]; exact_mod_cast (Nat.le_add_right _ _).trans hle
    · rw [Int.abs_eq_natAbs]; exact_mod_cast (Nat.le_add_left _ _).trans hle
  set W : ℤ := 2 * B + 1 with hW
  set w : ℤ × ℤ := (W, 0) with hw
  obtain ⟨L, hLge, hLp⟩ := Nat.exists_infinite_primes (4 * B + 3 + (det v₁ v₂).natAbs)
  haveI : Fact L.Prime := ⟨hLp⟩
  haveI : NeZero L := ⟨hLp.ne_zero⟩
  have hLB : (4 * B + 3 : ℤ) ≤ L := by exact_mod_cast (Nat.le_add_right _ _).trans hLge
  have hLdet : |det v₁ v₂| < L := by
    have : ((det v₁ v₂).natAbs : ℤ) < L := by
      exact_mod_cast (lt_of_lt_of_le (by omega) hLge)
    rwa [Int.abs_eq_natAbs]
  
  set S : Fin 2 → ℤ × ℤ := fun i => if i = 0 then 0 else w with hSdef
  set U : Fin 2 → Finset (D × QA L) := fun i => K.image (fun q => red L (cshift (S i) q)) with hU
  have hmemU : ∀ i p, p ∈ U i ↔ ∃ q ∈ K, red L (cshift (S i) q) = p := by
    intro i p; simp [hU]
  set κ : D × QA L → Fin 3 := fun p => if p ∈ U 0 then 0 else if p ∈ U 1 then 1 else 2 with hκ
  
  have hpos : ∀ i (q : D × ℤ × ℤ), q ∈ K →
      |(q.2 + S i).1 - (S i).1| ≤ B ∧ |(q.2 + S i).2| ≤ B := by
    intro i q hq
    have := hB q hq
    constructor
    · simp only [Prod.fst_add, add_sub_cancel_right]; exact this.1
    · fin_cases i <;> simp [hSdef, hw, this.2]
  
  have hinj : ∀ i (q q' : D × ℤ × ℤ), q ∈ K → q' ∈ K →
      castZ L (q.2 + S i) = castZ L (q'.2 + S i) → q.2 = q'.2 := by
    intro i q q' hq hq' h
    have hb := hB q hq
    have hb' := hB q' hq'
    have := castZ_inj h (by
        simp only [Prod.fst_add]
        rw [show q.2.1 + (S i).1 - (q'.2.1 + (S i).1) = q.2.1 - q'.2.1 by ring]
        have := abs_sub (q.2.1) (q'.2.1)
        linarith [hb.1, hb'.1])
      (by
        simp only [Prod.snd_add]
        rw [show q.2.2 + (S i).2 - (q'.2.2 + (S i).2) = q.2.2 - q'.2.2 by ring]
        have := abs_sub (q.2.2) (q'.2.2)
        linarith [hb.2, hb'.2])
    simpa using this
  
  have hdisj : ∀ (q q' : D × ℤ × ℤ), q ∈ K → q' ∈ K → castZ L q.2 ≠ castZ L (q'.2 + w) := by
    intro q q' hq hq' h
    have e1 := congrArg Prod.fst h
    simp only [castZ, Prod.fst_add, hw] at e1
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at e1
    have hb := hB q hq
    have hb' := hB q' hq'
    have hlo : (0 : ℤ) < q'.2.1 + W - q.2.1 := by
      have := neg_abs_le q'.2.1; have := le_abs_self q.2.1; linarith
    have hhi : q'.2.1 + W - q.2.1 < L := by
      have := le_abs_self q'.2.1; have := neg_abs_le q.2.1; linarith
    have := Int.le_of_dvd hlo e1
    linarith
  
  have hS0 : S 0 = 0 := by simp [hSdef]
  have hS1 : S 1 = w := by simp [hSdef]
  have hU01 : ∀ p, p ∈ U 0 → p ∉ U 1 := by
    intro p h0 h1
    obtain ⟨q, hq, rfl⟩ := (hmemU 0 p).1 h0
    obtain ⟨q', hq', hq'e⟩ := (hmemU 1 _).1 h1
    have e2 := congrArg Prod.snd hq'e
    simp only [red, cshift, hS0, hS1, add_zero] at e2
    exact hdisj q q' hq hq' e2.symm
  have hκval : ∀ p, κ p = if p ∈ U 0 then 0 else if p ∈ U 1 then 1 else 2 := fun p => rfl
  have hκ0 : ∀ p, κ p = 0 ↔ p ∈ U 0 := by
    intro p
    rw [hκval]
    by_cases h0 : p ∈ U 0
    · rw [if_pos h0]; exact ⟨fun _ => h0, fun _ => rfl⟩
    · rw [if_neg h0]
      refine ⟨fun h => ?_, fun h => absurd h h0⟩
      by_cases h1 : p ∈ U 1
      · rw [if_pos h1] at h; exact absurd h (by decide)
      · rw [if_neg h1] at h; exact absurd h (by decide)
  have hκ1 : ∀ p, κ p = 1 ↔ p ∈ U 1 := by
    intro p
    rw [hκval]
    by_cases h0 : p ∈ U 0
    · rw [if_pos h0]; exact ⟨fun h => absurd h (by decide), fun h => absurd h (hU01 p h0)⟩
    · rw [if_neg h0]
      by_cases h1 : p ∈ U 1
      · rw [if_pos h1]; exact ⟨fun _ => h1, fun _ => rfl⟩
      · rw [if_neg h1]; exact ⟨fun h => absurd h (by decide), fun h => absurd h h1⟩
  have hκ2 : ∀ p, κ p ≠ 2 ↔ p ∈ U 0 ∨ p ∈ U 1 := by
    intro p
    rw [hκval]
    by_cases h0 : p ∈ U 0
    · rw [if_pos h0]; exact ⟨fun _ => Or.inl h0, fun _ => by decide⟩
    · rw [if_neg h0]
      by_cases h1 : p ∈ U 1
      · rw [if_pos h1]; exact ⟨fun _ => Or.inr h1, fun _ => by decide⟩
      · rw [if_neg h1]
        exact ⟨fun h => absurd rfl h, fun h => (h.elim (fun h => absurd h h0) (fun h => absurd h h1))⟩
  
  have hred_inj : ∀ i (q q' : D × ℤ × ℤ), q ∈ K → q' ∈ K →
      red L (cshift (S i) q) = red L (cshift (S i) q') → q = q' := by
    intro i q q' hq hq' h
    have e1 := congrArg Prod.fst h
    have e2 := congrArg Prod.snd h
    simp only [red, cshift] at e1 e2
    exact Prod.ext e1 (hinj i q q' hq hq' e2)
  
  have hcα_shift : ∀ s (q : D × ℤ × ℤ), cα τ (cshift s q) = cshift s (cα τ q) := by
    intro s q; simp [cα, cshift]; abel
  have hUα : ∀ i p, p ∈ U i → (quotMap τ L).α p ∈ U i := by
    intro i p hp
    obtain ⟨q, hq, rfl⟩ := (hmemU i p).1 hp
    rw [hmemU]
    exact ⟨cα τ q, hKα q hq, by rw [← hcα_shift, red_cα]⟩
  have hUα' : ∀ i p, (quotMap τ L).α p ∈ U i ↔ p ∈ U i := by
    intro i p
    refine ⟨fun h => ?_, hUα i p⟩
    have := hUα i _ h
    rwa [(quotMap τ L).α_α] at this
  have hκα : ∀ p, κ ((quotMap τ L).α p) = κ p := by
    intro p; rw [hκval, hκval]; simp only [hUα']
  
  have hκσ : ∀ a b, (quotMap τ L).σ.SameCycle a b → κ a ≠ 2 → κ b ≠ 2 → κ a = κ b := by
    intro a b hab ha hb
    have hab' := (quotMap_sameCycle_iff τ L a b).1 hab
    rw [hκ2] at ha hb
    have cross : ∀ a b, (quotMap τ L).σ.SameCycle a b → a ∈ U 0 → b ∈ U 1 → False := by
      intro a b hab h0 h1
      have hab'' := (quotMap_sameCycle_iff τ L a b).1 hab
      obtain ⟨q, hq, rfl⟩ := (hmemU 0 a).1 h0
      obtain ⟨q', hq', rfl⟩ := (hmemU 1 b).1 h1
      have e2 := hab''.2
      simp only [red, cshift, hS0, hS1, add_zero] at e2
      exact hdisj q q' hq hq' e2
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · rw [(hκ0 a).2 ha, (hκ0 b).2 hb]
    · exact (cross a b hab ha hb).elim
    · exact (cross b a hab.symm hb ha).elim
    · rw [(hκ1 a).2 ha, (hκ1 b).2 hb]
  
  have hstep_red : ∀ i (a b : D × ℤ × ℤ), b ∈ K → (cvert M a = cvert M b ∨ b = cα τ a) →
      ((quotMap τ L).σ.SameCycle (red L (cshift (S i) a)) (red L (cshift (S i) b)) ∨
        red L (cshift (S i) b) = (quotMap τ L).α (red L (cshift (S i) a))) := by
    intro i a b _ h
    rcases h with h | rfl
    · left
      rw [quotMap_sameCycle_iff]
      simp only [cvert, Prod.mk.injEq] at h
      refine ⟨(M.vert_eq_iff _ _).1 h.1, ?_⟩
      simp [red, cshift, h.2]
    · right; rw [← red_cα, hcα_shift]
  have hconnU : ∀ i (q q' : D × ℤ × ℤ), q ∈ K → q' ∈ K →
      Relation.ReflTransGen (fun x y => y ∈ U i ∧ ((quotMap τ L).σ.SameCycle x y ∨
        y = (quotMap τ L).α x)) (red L (cshift (S i) q)) (red L (cshift (S i) q')) := by
    intro i q q' hq hq'
    have := hKconn q hq q' hq'
    clear hq'
    induction this with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b _ hst ih =>
      refine ih.tail ⟨(hmemU i _).2 ⟨b, hst.1, rfl⟩, hstep_red i a b hst.1 hst.2⟩
  have hconn : ∀ i : Fin 3, i ≠ 2 → ∀ a b, κ a = i → κ b = i →
      Relation.ReflTransGen (fun x y => κ y = i ∧ ((quotMap τ L).σ.SameCycle x y ∨
        y = (quotMap τ L).α x)) a b := by
    intro i hi a b ha hb
    have hcases : (i = 0 ∧ ∀ p, κ p = i ↔ p ∈ U 0) ∨ (i = 1 ∧ ∀ p, κ p = i ↔ p ∈ U 1) := by
      fin_cases i
      · exact Or.inl ⟨rfl, hκ0⟩
      · exact Or.inr ⟨rfl, hκ1⟩
      · exact absurd rfl hi
    rcases hcases with ⟨-, hiU⟩ | ⟨-, hiU⟩
    · obtain ⟨q, hq, rfl⟩ := (hmemU 0 a).1 ((hiU a).1 ha)
      obtain ⟨q', hq', rfl⟩ := (hmemU 0 b).1 ((hiU b).1 hb)
      refine rtg_mono ?_ (hconnU 0 q q' hq hq')
      intro x y h; exact ⟨(hiU y).2 h.1, h.2⟩
    · obtain ⟨q, hq, rfl⟩ := (hmemU 1 a).1 ((hiU a).1 ha)
      obtain ⟨q', hq', rfl⟩ := (hmemU 1 b).1 ((hiU b).1 hb)
      refine rtg_mono ?_ (hconnU 1 q q' hq hq')
      intro x y h; exact ⟨(hiU y).2 h.1, h.2⟩
  have hne : ∀ i : Fin 3, i ≠ 2 → ∃ a, κ a = i := by
    intro i hi
    obtain ⟨q, hq⟩ := hKne
    fin_cases i
    · exact ⟨_, (hκ0 _).2 ((hmemU 0 _).2 ⟨q, hq, rfl⟩)⟩
    · exact ⟨_, (hκ1 _).2 ((hmemU 1 _).2 ⟨q, hq, rfl⟩)⟩
    · exact absurd rfl hi
  
  have hloopM : ∀ d, ¬ M.σ.SameCycle d (M.α d) := by
    intro d h
    exact hS.head_ne d ((M.vert_eq_iff _ _).2 h).symm
  have hdetL : IsUnit (((det v₁ v₂ : ℤ) : ZMod L)) := by
    rw [isUnit_iff_ne_zero]
    intro h0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    have := Int.le_of_dvd (abs_pos.2 hdet) ((dvd_abs _ _).2 h0)
    linarith
  have hr₁ := red_reach τ L h₁
  have hr₂ := red_reach τ L h₂
  simp only [red, castZ_zero] at hr₁ hr₂
  have hψ := quotMap_psi τ L hM hdetL hr₁ hr₂
  obtain ⟨i, hi2, N, hNs, hNα, hNsc⟩ := exists_sphere (quotMap τ L).σ (quotMap τ L).α
    (quotMap τ L).α_α (quotMap τ L).α_ne (quotMap_noLoop τ L hloopM) (by rw [hψ])
    κ hκα hκσ hconn hne
  
  obtain ⟨j, hj⟩ : ∃ j : Fin 2, ∀ p, κ p = i ↔ p ∈ U j := by
    fin_cases i
    · exact ⟨0, hκ0⟩
    · exact ⟨1, hκ1⟩
    · exact absurd rfl hi2
  
  have hNvert : ∀ a b, N.vert a = N.vert b ↔ (quotMap τ L).σ.SameCycle a.1 b.1 := by
    intro a b; rw [N.vert_eq_iff]; exact hNsc a b
  have hNS : N.IsSimple := by
    refine ⟨fun a h => ?_, fun a b h1 h2 => ?_⟩
    · rw [head, hNvert, hNα] at h
      exact quotMap_noLoop τ L hloopM a.1 h.symm
    · rw [hNvert] at h1
      rw [head, head, hNvert, hNα, hNα] at h2
      have e1 := (quotMap_sameCycle_iff τ L _ _).1 h1
      have e2 := (quotMap_sameCycle_iff τ L _ _).1 h2
      have hd : a.1.1 = b.1.1 := hS.eq_of_vert_head _ _ ((M.vert_eq_iff _ _).2 e1.1)
        ((M.vert_eq_iff _ _).2 e2.1)
      exact Subtype.ext (Prod.ext hd e1.2)
  
  have hpick : ∀ a : {p // κ p = i}, ∃ q ∈ K, red L (cshift (S j) q) = a.1 :=
    fun a => (hmemU j a.1).1 ((hj a.1).1 a.2)
  choose qa hqaK hqa using hpick
  have hqa_eq : ∀ a (q : D × ℤ × ℤ), q ∈ K → red L (cshift (S j) q) = a.1 → qa a = q :=
    fun a q hq h => hred_inj j _ _ (hqaK a) hq ((hqa a).trans h.symm)
  have hcv_iff : ∀ a b : {p // κ p = i}, cvert M (qa a) = cvert M (qa b) ↔ N.vert a = N.vert b := by
    intro a b
    rw [hNvert, ← hqa a, ← hqa b, quotMap_sameCycle_iff]
    simp only [cvert, red, cshift, Prod.mk.injEq, M.vert_eq_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h2]⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, hinj j _ _ (hqaK a) (hqaK b) h2⟩
  let lv : N.Vertex → M.Vertex × ℤ × ℤ :=
    Quotient.lift (fun a => cvert M (qa a)) (fun a b h => (hcv_iff a b).2 (Quotient.sound h))
  have hlv : ∀ a, lv (N.vert a) = cvert M (qa a) := fun a => rfl
  have hlv_inj : Set.InjOn lv ↑(N.toPGraph hNS hNs).verts := by
    intro u _ v _ h
    obtain ⟨a, rfl⟩ := N.vert_surjective u
    obtain ⟨b, rfl⟩ := N.vert_surjective v
    rw [hlv, hlv] at h
    exact (hcv_iff a b).1 h
  
  have hqa_α : ∀ a, qa (N.α a) = cα τ (qa a) := by
    intro a
    refine hqa_eq _ _ (hKα _ (hqaK a)) ?_
    rw [← hcα_shift, red_cα, hqa a, hNα]
  refine ⟨(N.toPGraph hNS hNs).mapOn lv hlv_inj, ?_, ?_⟩
  · ext x
    rw [PGraph.mapOn_mem_verts_iff, Finset.mem_image]
    constructor
    · rintro ⟨u, -, rfl⟩
      obtain ⟨a, rfl⟩ := N.vert_surjective u
      exact ⟨qa a, hqaK a, (hlv a).symm⟩
    · rintro ⟨q, hq, rfl⟩
      have hp : κ (red L (cshift (S j) q)) = i := (hj _).2 ((hmemU j _).2 ⟨q, hq, rfl⟩)
      refine ⟨N.vert ⟨_, hp⟩, Finset.mem_univ _, ?_⟩
      rw [hlv, hqa_eq ⟨_, hp⟩ q hq rfl]
  · intro x y
    rw [PGraph.mapOn_adj]
    simp only [toPGraph_adj]
    constructor
    · rintro ⟨u, v, rfl, rfl, d, rfl, rfl⟩
      refine ⟨qa d, hqaK d, (hlv d).symm, ?_⟩
      rw [head, hlv, hqa_α]
    · rintro ⟨q, hq, rfl, rfl⟩
      have hp : κ (red L (cshift (S j) q)) = i := (hj _).2 ((hmemU j _).2 ⟨q, hq, rfl⟩)
      set a : {p // κ p = i} := ⟨_, hp⟩
      have ha : qa a = q := hqa_eq a q hq rfl
      refine ⟨N.vert a, N.head a, by rw [hlv, ha], ?_, a, rfl, rfl⟩
      rw [head, hlv, hqa_α, ha]

end FiveDisc

end GNW
end Source_TorusFiveDiscCover
