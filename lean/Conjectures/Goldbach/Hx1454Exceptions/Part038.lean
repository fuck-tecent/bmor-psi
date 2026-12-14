import Conjectures.Goldbach.Hx1454Exceptions.Part030
import Conjectures.Goldbach.Hx1454Exceptions.Part031
import Conjectures.Goldbach.Hx1454Exceptions.Part037
import Mathlib

/- Copyright 2026 Tianbao Zhou, Lutong Zou, Kairui Yang, Xu Miao and Tong Yang
CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
Adapted from https://github.com/czynb666/goldbach-19-8/tree/a1e203b0e313cec3c4027392e8e6724ce1237891/lean
Changed module layout, namespaces and large power calculations.
Omitted diagnostic commands. -/

/- Goldbach19.LiftGraphCost -/
section
namespace HXEX19.LiftGraph

open Finset Sample

theorem fejer_total {K S : ℕ} {I : Finset (ℕ × ℕ)} {g : ℕ × ℕ → ℕ} {B Q P V : ℝ}
    (hK : 0 < K) (hS : 0 < S) (hKS : K < S^6)
    (hB : 0 < B) (hQ : 0 < Q) (hP : 0 ≤ P) (hBK : B ≤ (K:ℝ))
    (hcap : ∀ y ∈ range K, n I g y ≤ 128 * (P*S/Q)) (hV : energy I g K = V) :
    (∑ s ∈ band S, specCost K (spanLen K S) (fun y => (n I g y)^2) s) ≤
      2^28 * (S:ℝ)^3 * V * ((P/Q)^2 + V / (B*S)) := by
  unfold energy at hV
  have hv : 0 ≤ V := (sum_nonneg fun _ _ => sq_nonneg _).trans_eq hV
  have h4 : (∑ y ∈ range K, ((n I g y)^2)^2) ≤ (128 * (P*S/Q))^2 * V := by
    rw [← hV, mul_sum]
    refine sum_le_sum fun y hy => ?_
    have hn : 0 ≤ n I g y := Nat.cast_nonneg _
    have hr : 0 ≤ 128 * (P*S/Q) := by positivity
    rw [pow_two ((n I g y)^2)]
    exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ hn hr).mpr (hcap y hy)) (sq_nonneg _)
  apply (specCost_band hK hS hKS (fun y => (n I g y)^2)).trans
  rw [hV]
  calc
    _ ≤ 256 * (S:ℝ) / K * (S * V^2 + 10 * (K:ℝ) * ((128 * (P*S/Q))^2 * V)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left h4 (by positivity))) (by positivity)
    _ = (S:ℝ)^3 * V * (256 * 10 * 128^2 * (P/Q)^2 + 256 * (V / ((K:ℝ)*S))) := by
      field_simp
      ring
    _ ≤ (S:ℝ)^3 * V * (2^28 * (P/Q)^2 + 2^28 * (V / (B*S))) := by
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
      · exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
      · exact mul_le_mul (by norm_num) (div_le_div_of_nonneg_left hv (by positivity)
          (mul_le_mul_of_nonneg_right hBK (Nat.cast_nonneg _))) (by positivity) (by positivity)
    _ = _ := by ring

end HXEX19.LiftGraph
end

/- Goldbach19.LiftGraphDensity -/
section
namespace HXEX19.LiftGraph

open EndpointPowers

theorem retained_density (p : Params) {Q P B W : ℝ} {J : Finset ℕ} {S K : ℕ}
    {g : ℕ × ℕ → ℕ} {I : Finset (ℕ × ℕ)}
    (h : TablePower.Retained J S K g (P*S/Q) W I) (hQ : 1 < Q)
    (hN : (J.card:ℝ) = Q^(p.ν-p.u)) (hS : (S:ℝ) = Q^p.a) (hB : B = Q^p.b)
    (hP : 0 ≤ P) (hPQ : P ≤ Q) (hW : 2^227*(J.card:ℝ)*S^2*Q^(-p.u) ≤ W) :
    let V := Sample.energy I g K
    ∃ r : Params, r.u = p.u ∧ r.w = p.w ∧ r.d = p.d ∧
      r.e₀ = r.u-r.σ ∧ r.π₀ = 0 ∧ r.ξ = 0 ∧ (J.card:ℝ)*S^2/V ≤ Q^r.σ ∧
      2^20*(S:ℝ)^2*J.card/W ≤ Q^p.u/2^49 ∧ (P/Q)^2 + V/(B*S) ≤ 2^8*Q^r.lam := by
  intro V
  let M := (J.card:ℝ)*S^2
  let Rc := M / V
  have hM : 0 < M := by
    have hq := zero_lt_one.trans hQ
    unfold M
    rw [hN, hS]
    positivity
  have hbase : 2^227 * Q^(0-p.u) ≤ W / M := by
    rw [zero_sub, le_div_iff₀ hM, mul_right_comm]
    unfold M
    rw [← mul_assoc ((2:ℝ)^227)]
    exact hW
  obtain ⟨hv, hlo, _, hσ, _, hμ⟩ := pruned_scales (k := 207) (c := 0) (Rc := Rc)
    (μ := 2^20*(S:ℝ)^2*J.card/W) hQ p.hu le_rfl (by decide) hM hbase h.keep h.cap rfl
    (by unfold M; ring)
  let σ := max 0 (Real.logb Q Rc)
  have hs : 0 ≤ σ := le_max_left _ _
  let r : Params := { p with
    σ := σ
    e₀ := p.u - σ
    π₀ := 0
    ξ := 0
    slo := hs
    shi := hσ
    elo := sub_nonneg.mpr hσ
    ehi := sub_le_sub_left hs _
    plo := le_rfl
    phi := hs
    xlo := le_rfl }
  obtain ⟨hr, hrec⟩ := density_powers (σ := σ) hQ hlo rfl
  exact ⟨r, rfl, rfl, rfl, rfl, rfl, rfl, hr, hμ,
    fejer_scale r (Rc := Rc) hQ hP hPQ hv hN hS hB rfl hrec⟩

end HXEX19.LiftGraph
end

/- Goldbach19.LiftGraphMoment -/
section
namespace HXEX19.LiftGraph

open Finset
open scoped Classical

variable {α β γ : Type*}

noncomputable def momentTag (X : Finset α) (ok : α → β → Prop) (cell : α → β → γ)
    (y : γ) (s : β) : ℝ :=
  ∑ i ∈ X, if ok i s ∧ cell i s = y then (1 : ℝ) else 0

noncomputable def momentWeight (X : Finset α) (A : Finset β) (ok : α → β → Prop)
    (cell : α → β → γ) (n : γ → ℝ) : ℝ :=
  ∑ st ∈ A ×ˢ A, ∑ p ∈ A, ∑ x ∈ X ×ˢ X,
    if (st.1 ≠ st.2 ∧ ok x.1 st.1 ∧ ok x.2 st.2 ∧ cell x.1 st.1 = cell x.2 st.2) ∧
        p ≠ st.1 ∧ p ≠ st.2 ∧ ok x.1 p ∧ ok x.2 p then
      n (cell x.1 p) * n (cell x.2 p) else 0

private theorem split_square (A : Finset β) (f : β → ℝ) :
    (∑ s ∈ A, f s) ^ 2 =
      (∑ s ∈ A, ∑ t ∈ A, if s ≠ t then f s * f t else 0) + ∑ s ∈ A, f s ^ 2 := by
  rw [pow_two, sum_mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun s hs => ?_
  have hd : (∑ t ∈ A, if s = t then f s * f t else 0) = f s ^ 2 := by
    rw [sum_ite_eq_of_mem _ _ _ hs, pow_two]
  rw [← hd, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  by_cases h : s = t <;> simp [h]

private noncomputable def wt (ok : α → β → Prop) (cell : α → β → γ) (n : γ → ℝ)
    (i : α) (s : β) : ℝ :=
  if ok i s then n (cell i s) else 0

private noncomputable def arm (ok : α → β → Prop) (cell : α → β → γ) (n : γ → ℝ)
    (p : β) (y : γ) (s : β) (i : α) : ℝ :=
  if p ≠ s then (if ok i s ∧ cell i s = y then (1 : ℝ) else 0) * wt ok cell n i p else 0

private noncomputable def part (X : Finset α) (ok : α → β → Prop) (cell : α → β → γ)
    (n : γ → ℝ) (p : β) (y : γ) (s : β) : ℝ :=
  ∑ i ∈ X, arm ok cell n p y s i

private noncomputable def linkSum (X : Finset α) (A : Finset β) (ok : α → β → Prop)
    (cell : α → β → γ) (n : γ → ℝ) (p : β) (y : γ) : ℝ :=
  ∑ s ∈ A, part X ok cell n p y s

variable {X : Finset α} {A : Finset β} {Y : Finset γ}
  {ok : α → β → Prop} {cell : α → β → γ} {n : γ → ℝ} {N S R V : ℝ}

private theorem pull_cell (n : γ → ℝ) {i : α} {s : β} (hc : ok i s → cell i s ∈ Y) :
    (∑ y ∈ Y, n y * (if ok i s ∧ cell i s = y then (1 : ℝ) else 0)) =
      wt ok cell n i s := by
  by_cases ho : ok i s
  · rw [sum_eq_single_of_mem (cell i s) (hc ho)]
    · simp [wt, ho]
    · intro y _ hy
      simp [Ne.symm hy]
  · simp [wt, ho]

private theorem total_mass (hc : ∀ i ∈ X, ∀ s ∈ A, ok i s → cell i s ∈ Y)
    (hn : ∀ y ∈ Y, n y = ∑ s ∈ A, momentTag X ok cell y s) :
    (∑ i ∈ X, ∑ s ∈ A, wt ok cell n i s) = ∑ y ∈ Y, n y ^ 2 := by
  calc
    _ = ∑ i ∈ X, ∑ s ∈ A, ∑ y ∈ Y,
        n y * (if ok i s ∧ cell i s = y then (1 : ℝ) else 0) :=
      sum_congr rfl fun i hi => sum_congr rfl fun s hs => (pull_cell n (hc i hi s hs)).symm
    _ = ∑ y ∈ Y, ∑ i ∈ X, ∑ s ∈ A,
        n y * (if ok i s ∧ cell i s = y then (1 : ℝ) else 0) := sum_comm_cycle
    _ = ∑ y ∈ Y, n y * ∑ s ∈ A, momentTag X ok cell y s := by
      refine sum_congr rfl fun y _ => ?_
      rw [sum_comm]
      simp only [momentTag, mul_sum]
    _ = _ := sum_congr rfl fun y hy => by rw [← hn y hy, pow_two]

private theorem link_mass (n : γ → ℝ) (hc : ∀ i ∈ X, ∀ s ∈ A, ok i s → cell i s ∈ Y) :
    (∑ p ∈ A, ∑ y ∈ Y, n y * linkSum X A ok cell n p y) =
      ∑ i ∈ X, ∑ p ∈ A, ∑ s ∈ A, if p ≠ s then wt ok cell n i p * wt ok cell n i s else 0 := by
  calc
    _ = ∑ p ∈ A, ∑ s ∈ A, ∑ i ∈ X, ∑ y ∈ Y, n y * arm ok cell n p y s i := by
      refine sum_congr rfl fun p _ => ?_
      simp only [linkSum, part, mul_sum]
      symm
      exact sum_comm_cycle
    _ = ∑ i ∈ X, ∑ p ∈ A, ∑ s ∈ A, ∑ y ∈ Y, n y * arm ok cell n p y s i := sum_comm_cycle
    _ = _ := by
      refine sum_congr rfl fun i hi => sum_congr rfl fun p _ => sum_congr rfl fun s hs => ?_
      by_cases h : p ≠ s
      · simp only [arm, if_pos h, ← mul_assoc, ← sum_mul]
        rw [pull_cell n (hc i hi s hs), mul_comm]
      · simp [arm, h]

private theorem first_cs (hc : ∀ i ∈ X, ∀ s ∈ A, ok i s → cell i s ∈ Y)
    (hn : ∀ y ∈ Y, n y = ∑ s ∈ A, momentTag X ok cell y s)
    (hw : ∀ i ∈ X, ∀ s ∈ A, 0 ≤ wt ok cell n i s ∧ wt ok cell n i s ≤ R)
    (hV : (∑ y ∈ Y, n y ^ 2) = V) (hX : (X.card : ℝ) ≤ N) :
    V ^ 2 ≤ N * ((∑ p ∈ A, ∑ y ∈ Y, n y * linkSum X A ok cell n p y) + R * V) := by
  have hm := (total_mass hc hn).trans hV
  have hd : (∑ i ∈ X, ∑ s ∈ A, wt ok cell n i s ^ 2) ≤ R * V := by
    rw [← hm, mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [mul_sum]
    refine sum_le_sum fun s hs => ?_
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (hw i hi s hs).2 (hw i hi s hs).1
  calc
    _ ≤ (X.card : ℝ) * ∑ i ∈ X, (∑ s ∈ A, wt ok cell n i s) ^ 2 := by
      simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, hm] using
        sum_mul_sq_le_sq_mul_sq X (fun _ => (1 : ℝ)) (fun i => ∑ s ∈ A, wt ok cell n i s)
    _ ≤ N * ∑ i ∈ X, (∑ s ∈ A, wt ok cell n i s) ^ 2 :=
      mul_le_mul_of_nonneg_right hX (sum_nonneg fun _ _ => sq_nonneg _)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ ((Nat.cast_nonneg _).trans hX)
      rw [link_mass n hc]
      simp only [split_square A, sum_add_distrib]
      exact add_le_add le_rfl hd

private theorem arm_eq (ok : α → β → Prop) (cell : α → β → γ) (n : γ → ℝ)
    (p : β) (y : γ) (s : β) (i : α) :
    arm ok cell n p y s i =
      if p ≠ s ∧ ok i s ∧ ok i p ∧ cell i s = y then n (cell i p) else 0 := by
  by_cases h : p ≠ s
  · by_cases hi : ok i p
    · simp [arm, wt, h, hi, ite_mul]
    · simp [arm, wt, h, hi]
  · simp [arm, h]

private theorem arm_product (n : γ → ℝ) (p t : β) (k : α) {i : α} {s : β}
    (hst : s ≠ t) (hc : ok i s → cell i s ∈ Y) :
    (∑ y ∈ Y, arm ok cell n p y s i * arm ok cell n p y t k) =
      if (s ≠ t ∧ ok i s ∧ ok k t ∧ cell i s = cell k t) ∧ p ≠ s ∧ p ≠ t ∧ ok i p ∧ ok k p then
        n (cell i p) * n (cell k p) else 0 := by
  by_cases h : (s ≠ t ∧ ok i s ∧ ok k t ∧ cell i s = cell k t) ∧ p ≠ s ∧ p ≠ t ∧ ok i p ∧ ok k p
  · rw [if_pos h]
    obtain ⟨⟨_, hi, hk, he⟩, hs, ht, hu, hv⟩ := h
    rw [sum_eq_single_of_mem (cell i s) (hc hi)]
    · simp [arm_eq, hi, hk, he, hs, ht, hu, hv]
    · intro y _ hy
      simp [arm_eq, Ne.symm hy]
  · rw [if_neg h]
    refine sum_eq_zero fun y _ => ?_
    by_cases ha : p ≠ s ∧ ok i s ∧ ok i p ∧ cell i s = y
    · have hb : ¬ (p ≠ t ∧ ok k t ∧ ok k p ∧ cell k t = y) := by
        intro hb
        exact h ⟨⟨hst, ha.2.1, hb.2.1, ha.2.2.2.trans hb.2.2.2.symm⟩,
          ha.1, hb.1, ha.2.2.1, hb.2.2.1⟩
      simp only [arm_eq, if_neg hb, mul_zero]
    · simp only [arm_eq, if_neg ha, zero_mul]

private theorem off_diagonal (n : γ → ℝ) (hc : ∀ i ∈ X, ∀ s ∈ A, ok i s → cell i s ∈ Y) :
    (∑ p ∈ A, ∑ y ∈ Y, ∑ s ∈ A, ∑ t ∈ A,
      if s ≠ t then part X ok cell n p y s * part X ok cell n p y t else 0) =
      momentWeight X A ok cell n := by
  unfold momentWeight
  rw [sum_comm (s := A ×ˢ A) (t := A)]
  simp only [sum_product]
  refine sum_congr rfl fun p _ => ?_
  rw [← sum_comm_cycle (s := A) (t := A) (u := Y)]
  refine sum_congr rfl fun s hs => sum_congr rfl fun t _ => ?_
  by_cases h : s = t
  · subst t
    simp
  · have hst : s ≠ t := h
    simp only [if_pos hst, part, sum_mul_sum]
    rw [← sum_comm_cycle (s := X) (t := X) (u := Y)]
    exact sum_congr rfl fun i hi => sum_congr rfl fun k _ => arm_product n p t k hst (hc i hi s hs)

private theorem part_sq (hw : ∀ i ∈ X, ∀ s ∈ A, 0 ≤ wt ok cell n i s ∧ wt ok cell n i s ≤ R)
    (hr : 0 ≤ R) {p : β} (hp : p ∈ A) (y : γ) (s : β) :
    part X ok cell n p y s ^ 2 ≤ R ^ 2 * momentTag X ok cell y s ^ 2 := by
  have h (i : α) (hi : i ∈ X) : 0 ≤ arm ok cell n p y s i ∧
      arm ok cell n p y s i ≤ R * (if ok i s ∧ cell i s = y then (1 : ℝ) else 0) := by
    by_cases q : ok i s ∧ cell i s = y
    · by_cases he : p ≠ s
      · simpa only [arm, if_pos q, if_pos he, one_mul, mul_one] using hw i hi p hp
      · simpa only [arm, if_neg he, if_pos q, mul_one] using And.intro (le_refl (0 : ℝ)) hr
    · simpa only [arm, if_neg q, zero_mul, ite_self, mul_zero] using
        And.intro (le_refl (0 : ℝ)) (le_refl (0 : ℝ))
  have hl : 0 ≤ part X ok cell n p y s := by
    unfold part
    exact sum_nonneg fun i hi => (h i hi).1
  have hu : part X ok cell n p y s ≤ R * momentTag X ok cell y s := by
    rw [part, momentTag, mul_sum]
    exact sum_le_sum fun i hi => (h i hi).2
  rw [← mul_pow]
  exact pow_le_pow_left₀ hl hu 2

private theorem same_label (Y : Finset γ)
    (hw : ∀ i ∈ X, ∀ s ∈ A, 0 ≤ wt ok cell n i s ∧ wt ok cell n i s ≤ R)
    (hr : 0 ≤ R) (hA : (A.card : ℝ) ≤ S) :
    (∑ p ∈ A, ∑ y ∈ Y, ∑ s ∈ A, part X ok cell n p y s ^ 2) ≤
      S * (R ^ 2 * ∑ y ∈ Y, ∑ s ∈ A, momentTag X ok cell y s ^ 2) := by
  calc
    _ ≤ ∑ _p ∈ A, ∑ y ∈ Y, ∑ s ∈ A, R ^ 2 * momentTag X ok cell y s ^ 2 :=
      sum_le_sum fun _ hp => sum_le_sum fun y _ => sum_le_sum fun s _ => part_sq hw hr hp y s
    _ = (A.card : ℝ) * (R ^ 2 * ∑ y ∈ Y, ∑ s ∈ A, momentTag X ok cell y s ^ 2) := by
      rw [sum_const, nsmul_eq_mul]
      simp only [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_right hA (mul_nonneg (sq_nonneg _)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _))

private theorem second_cs (hc : ∀ i ∈ X, ∀ s ∈ A, ok i s → cell i s ∈ Y)
    (hw : ∀ i ∈ X, ∀ s ∈ A, 0 ≤ wt ok cell n i s ∧ wt ok cell n i s ≤ R)
    (hr : 0 ≤ R) (hV : (∑ y ∈ Y, n y ^ 2) = V) (hv : 0 < V) (hA : (A.card : ℝ) ≤ S) :
    (∑ p ∈ A, ∑ y ∈ Y, n y * linkSum X A ok cell n p y) ^ 2 ≤ S * V *
      (momentWeight X A ok cell n + S * (R ^ 2 * ∑ y ∈ Y, ∑ s ∈ A, momentTag X ok cell y s ^ 2)) := by
  calc
    _ ≤ (∑ _p ∈ A, ∑ y ∈ Y, n y ^ 2) * ∑ p ∈ A, ∑ y ∈ Y, linkSum X A ok cell n p y ^ 2 := by
      simpa only [sum_product] using sum_mul_sq_le_sq_mul_sq (A ×ˢ Y)
        (fun z => n z.2) (fun z => linkSum X A ok cell n z.1 z.2)
    _ ≤ _ := by
      refine mul_le_mul ?_ ?_ (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
        (mul_nonneg ((Nat.cast_nonneg _).trans hA) hv.le)
      · rw [sum_const, nsmul_eq_mul, hV]
        exact mul_le_mul_of_nonneg_right hA hv.le
      · simp only [linkSum, split_square A, sum_add_distrib]
        rw [off_diagonal n hc]
        exact add_le_add le_rfl (same_label Y hw hr hA)

private theorem moment_numeric {T M E : ℝ} (hN : 0 < N) (hS : 0 < S) (hv : 0 < V)
    (hr : 0 ≤ R) (hR : R ≤ 128 * S) (he : 0 ≤ E) (hE : E ≤ 2 ^ 10 * S * N)
    (hcut : 2 * R * N ≤ V) (hbig : 2 ^ 27 * S ^ 5 * N ^ 3 ≤ V ^ 3)
    (h₁ : V ^ 2 ≤ N * (T + R * V)) (h₂ : T ^ 2 ≤ S * V * (M + S * (R ^ 2 * E))) :
    V ^ 3 / (8 * N ^ 2 * S) ≤ M := by
  have ht : V ^ 2 ≤ 2 * N * T := by
    linarith only [h₁, mul_le_mul_of_nonneg_right hcut hv.le]
  have hm : V ^ 3 ≤ 4 * N ^ 2 * S * (M + S * (R ^ 2 * E)) := by
    apply le_of_mul_le_mul_right _ hv
    linarith only [pow_le_pow_left₀ (sq_nonneg V) ht 2,
      mul_le_mul_of_nonneg_left h₂ (sq_nonneg (2 * N))]
  have hd : S * (R ^ 2 * E) ≤ S * ((128 * S) ^ 2 * (2 ^ 10 * S * N)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ hr hR 2) hE he (sq_nonneg _)) hS.le
  have hb : 8 * N ^ 2 * S * (S * (R ^ 2 * E)) ≤ V ^ 3 := by
    apply le_trans _ hbig
    apply (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 8 * N ^ 2 * S)).trans_eq
    ring
  rw [div_le_iff₀ (by positivity)]
  linarith only [hm, hb]

theorem moment_bound (X : Finset α) (A : Finset β) (Y : Finset γ)
    (ok : α → β → Prop) (cell : α → β → γ) (n : γ → ℝ)
    (hc : ∀ i ∈ X, ∀ s ∈ A, ok i s → cell i s ∈ Y)
    (hn : ∀ y ∈ Y, n y = ∑ s ∈ A, momentTag X ok cell y s)
    (hX : (X.card : ℝ) ≤ N) (hA : (A.card : ℝ) ≤ S) (hN : 0 < N) (hS : 0 < S)
    (hV : (∑ y ∈ Y, n y ^ 2) = V) (hv : 0 < V)
    (hcap : ∀ y ∈ Y, n y ≤ R) (hr : 0 ≤ R) (hR : R ≤ 128 * S)
    (hE : (∑ y ∈ Y, ∑ s ∈ A, momentTag X ok cell y s ^ 2) ≤ 2 ^ 10 * S * N)
    (hcut : 2 * R * N ≤ V) (hbig : 2 ^ 27 * S ^ 5 * N ^ 3 ≤ V ^ 3) :
    V ^ 3 / (8 * N ^ 2 * S) ≤ momentWeight X A ok cell n := by
  have hw : ∀ i ∈ X, ∀ s ∈ A, 0 ≤ wt ok cell n i s ∧ wt ok cell n i s ≤ R := by
    intro i hi s hs
    unfold wt
    by_cases ho : ok i s
    · rw [if_pos ho]
      have hy := hc i hi s hs ho
      refine ⟨?_, hcap _ hy⟩
      rw [hn _ hy]
      refine sum_nonneg fun t _ => ?_
      unfold momentTag
      refine sum_nonneg fun j _ => ?_
      split <;> norm_num
    · rw [if_neg ho]
      exact ⟨le_rfl, hr⟩
  exact moment_numeric hN hS hv hr hR
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) hE hcut hbig
    (first_cs hc hn hw hV hX) (second_cs hc hw hr hV hv hA)

section Table

variable [DecidableEq β] [DecidableEq γ] {I : Finset (α × β)}

theorem momentTag_table (hI : I ⊆ X ×ˢ A) (g : α × β → γ) (y : γ) (s : β) :
    momentTag X (fun i t => (i, t) ∈ I) (fun i t => g (i, t)) y s =
      ((I.filter fun w => g w = y ∧ w.2 = s).card : ℝ) := by
  have hsum : momentTag X (fun i t => (i, t) ∈ I) (fun i t => g (i, t)) y s =
      ∑ _i ∈ X.filter (fun i => (i, s) ∈ I ∧ g (i, s) = y), (1 : ℝ) := by
    unfold momentTag
    rw [sum_filter] <;> exact sum_congr rfl fun _ _ => by split_ifs <;> rfl
  rw [hsum, sum_const, nsmul_eq_mul, mul_one, Nat.cast_inj]
  refine card_bij (fun i _ => (i, s)) ?_ ?_ ?_
  · intro i hi
    obtain ⟨_, hm, hy⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hm, hy, rfl⟩
  · intro i _ k _ he
    exact congrArg Prod.fst he
  · rintro ⟨i, t⟩ ht
    obtain ⟨hm, hy, he⟩ := mem_filter.mp ht
    change t = s at he
    subst t
    exact ⟨i, mem_filter.mpr ⟨(mem_product.mp (hI hm)).1, hm, hy⟩, rfl⟩

theorem momentWeight_table [DecidableEq α] (X : Finset α) (A : Finset β)
    (I : Finset (α × β)) (g : α × β → γ) (n : γ → ℝ) :
    momentWeight X A (fun i s => (i, s) ∈ I) (fun i s => g (i, s)) n =
      ∑ st ∈ A ×ˢ A, ∑ p ∈ A, ∑ x ∈ ((X ×ˢ X).filter (fun x =>
        st.1 ≠ st.2 ∧ (x.1, st.1) ∈ I ∧ (x.2, st.2) ∈ I ∧ g (x.1, st.1) = g (x.2, st.2))).filter
        (fun x => p ≠ st.1 ∧ p ≠ st.2 ∧ (x.1, p) ∈ I ∧ (x.2, p) ∈ I),
          n (g (x.1, p)) * n (g (x.2, p)) := by
  unfold momentWeight
  refine sum_congr rfl fun st _ => sum_congr rfl fun p _ => ?_
  rw [filter_filter, sum_filter] <;> exact sum_congr rfl fun _ _ => by split_ifs <;> rfl

theorem table_moment (X : Finset α) (A : Finset β) (Y : Finset γ) (I : Finset (α × β))
    (g : α × β → γ) (n : γ → ℝ) (hI : I ⊆ X ×ˢ A) (hc : ∀ w ∈ I, g w ∈ Y)
    (hn : ∀ y ∈ Y, n y = ((I.filter fun w => g w = y).card : ℝ))
    (hX : (X.card : ℝ) ≤ N) (hA : (A.card : ℝ) ≤ S) (hN : 0 < N) (hS : 0 < S)
    (hV : (∑ y ∈ Y, n y ^ 2) = V) (hv : 0 < V)
    (hcap : ∀ y ∈ Y, n y ≤ R) (hr : 0 ≤ R) (hR : R ≤ 128 * S)
    (hE : (∑ y ∈ Y, ∑ s ∈ A, ((I.filter fun w => g w = y ∧ w.2 = s).card : ℝ) ^ 2) ≤
      2 ^ 10 * S * N)
    (hcut : 2 * R * N ≤ V) (hbig : 2 ^ 27 * S ^ 5 * N ^ 3 ≤ V ^ 3) :
    V ^ 3 / (8 * N ^ 2 * S) ≤
      momentWeight X A (fun i s => (i, s) ∈ I) (fun i s => g (i, s)) n := by
  refine moment_bound X A Y (fun i s => (i, s) ∈ I) (fun i s => g (i, s)) n
    (fun i _ s _ h => hc (i, s) h) ?_ hX hA hN hS hV hv hcap hr hR ?_ hcut hbig
  · intro y hy
    have hm : ∀ w ∈ I.filter (fun w => g w = y), w.2 ∈ A :=
      fun _ hw => (mem_product.mp (hI (mem_filter.mp hw).1)).2
    rw [hn y hy, card_eq_sum_card_fiberwise (f := Prod.snd) (t := A) hm, Nat.cast_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [momentTag_table hI g y s, filter_filter]
  · apply le_trans _ hE
    refine sum_le_sum fun y _ => sum_le_sum fun s _ => ?_
    rw [momentTag_table hI g y s]

end Table

end HXEX19.LiftGraph
end

/- Goldbach19.LiftGraphMass -/
section
namespace HXEX19.LiftGraph

open Finset

theorem retained_mass {J : Finset ℕ} {S K : ℕ} {g : ℕ × ℕ → ℕ} {T W : ℝ}
    {I : Finset (ℕ × ℕ)} (h : TablePower.Retained J S K g T W I)
    (hT : 0 ≤ T) (hTS : T ≤ S) (hS : 0 < S) (hJ : 0 < (J.card : ℝ)) :
    (Sample.energy I g K) ^ 3 / (8 * (J.card : ℝ) ^ 2 * S) ≤
      ∑ st ∈ Sample.band S ×ˢ Sample.band S, ∑ b ∈ range K ×ˢ range K,
        pairWeight I g b * loads J I g (Sample.band S) st b := by
  have hc : ∀ w ∈ I, g w ∈ range K := fun w hw => mem_range.mpr (h.valid w hw)
  have hA : ((Sample.band S).card : ℝ) ≤ S := Nat.cast_le.mpr (Sample.card_band_le S)
  have hm := table_moment (V := Sample.energy I g K) (R := 128 * T)
    J (Sample.band S) (range K) I g (occupancy I g) h.sub hc (fun _ _ => rfl)
    le_rfl hA hJ (Nat.cast_pos.mpr hS) rfl h.pos (fun y _ => h.cells y)
    (by positivity) (mul_le_mul_of_nonneg_left hTS (by norm_num)) h.tagSq h.cut h.big
  rw [momentWeight_table] at hm
  refine hm.trans_eq ?_
  exact sum_congr rfl fun st _ => (loads_sum J (Sample.band S) hc st).symm

end HXEX19.LiftGraph
end

/- Goldbach19.LiftGraphCross -/
section
namespace HXEX19.LiftGraph

open AddCircle Sample Finset
open scoped ComplexConjugate

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem cross_expand (K L s t : ℕ) (w : ℕ → ℝ) :
    ((∑ b ∈ range K ×ˢ range K, w b.1 * w b.2 *
      tagKernel L (s • center K b.1 - t • center K b.2) : ℝ) : ℂ) =
      ∑ a ∈ range L ×ˢ range L, wave K w s a * conj (wave K w t a) := by
  have hk (z : AddCircle (1:ℝ)) : (tagKernel L z : ℂ) =
      ∑ a ∈ range L ×ˢ range L, fourier ((a.1:ℤ) - a.2) z := by
    rw [tagKernel, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum,
      sum_mul_sum, sum_product]
    simp only [sub_eq_add_neg, fourier_add, fourier_neg]
  have hsub (d : ℤ) (x y : AddCircle (1:ℝ)) :
      fourier d (x - y) = fourier d x * conj (fourier d y) := by
    rw [← fourier_neg, sub_eq_add_neg, fourier_apply, fourier_apply, fourier_apply,
      zsmul_add, smul_neg, neg_smul, toCircle_add, Circle.coe_mul]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, hk, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_product, wave, wave, map_sum, sum_mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [hsub, map_mul, Complex.conj_ofReal]
  exact mul_mul_mul_comm _ _ _ _

private theorem cross_sq (K L s t : ℕ) (w : ℕ → ℝ) :
    (4 / (L:ℝ)^2 * ∑ b ∈ range K ×ˢ range K, w b.1 * w b.2 *
      tagKernel L (s • center K b.1 - t • center K b.2))^2 ≤
      specCost K L w s * specCost K L w t := by
  have h := norm_sum_le (range L ×ˢ range L) fun a => wave K w s a * conj (wave K w t a)
  simp only [norm_mul, Complex.norm_conj] at h
  have hsq := (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (sum_mul_sq_le_sq_mul_sq _ (fun a => ‖wave K w s a‖) (fun a => ‖wave K w t a‖))
  rw [← cross_expand, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hsq
  unfold specCost
  rw [mul_pow, mul_mul_mul_comm (4 / (L:ℝ)^2) _ (4 / (L:ℝ)^2), ← sq]
  exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)

theorem specCost_pair {K S s t : ℕ} {w : ℕ → ℝ} {D : Finset (ℕ × ℕ)}
    (hK : 0 < K) (hS : 0 < S) (hw : ∀ i ∈ range K, 0 ≤ w i)
    (hD : D ⊆ range K ×ˢ range K)
    (hclose : ∀ b ∈ D, ‖s • center K b.1 - t • center K b.2‖ ≤ 4 * (S:ℝ) / K) :
    (∑ b ∈ D, w b.1 * w b.2)^2 ≤
      specCost K (spanLen K S) w s * specCost K (spanLen K S) w t := by
  let L := spanLen K S
  let z (b : ℕ × ℕ) := s • center K b.1 - t • center K b.2
  have hB : 0 < (K:ℝ) / (4*S) := by positivity
  have hL : 0 < L := Nat.ceil_pos.mpr (div_pos hB (by norm_num))
  have hW : ∀ b ∈ range K ×ˢ range K, 0 ≤ w b.1 * w b.2 := fun b hb =>
    mul_nonneg (hw _ (mem_product.mp hb).1) (hw _ (mem_product.mp hb).2)
  refine le_trans ?_ (cross_sq K L s t w)
  refine pow_le_pow_left₀ (sum_nonneg fun b hb => hW b (hD hb)) ?_ 2
  rw [mul_sum]
  calc
    _ ≤ ∑ b ∈ D, 4 / (L:ℝ)^2 * (w b.1 * w b.2 * tagKernel L (z b)) := by
      refine sum_le_sum fun b hb => ?_
      have hz : ‖z b‖ ≤ 1 / ((K:ℝ) / (4*S)) := by
        rw [one_div_div]
        exact hclose b hb
      rw [mul_left_comm, div_mul_eq_mul_div]
      exact le_mul_of_one_le_right (hW b (hD hb))
        ((one_le_div (by positivity)).mpr (tagKernel_lower hB hz))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hD fun b hb _ =>
      mul_nonneg (by positivity) (mul_nonneg (hW b hb) (tagKernel_nonneg _ _))

end HXEX19.LiftGraph
end
