import Mathlib
import Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeCount

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
The exponent choice and ratio bound are adapted from
Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeRatio
(b80b7718a). Changes: common threshold, exceptional count and Hall matching.
-/
set_option maxHeartbeats 1800000 in
theorem Conjectures.Goldbach.WeakShiftsDistinctPrimeMatching : (by
  classical
  exact
    ∀ a δ : ℝ, 1 < a → 0 < δ → δ < 1/2 →
      ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, 3 ≤ X₀ ∧ ∀ X ≥ X₀,
        ∀ N : ℕ, 3*X ≤ 2*N → N ≤ 2*X → Even N →
        ∀ S : Finset ℕ, (∀ s ∈ S, Even s ∧ 2*s ≤ X) →
        (X:ℝ)^δ ≤ (S.card:ℝ) → S.card^2 ≤ X →
        ∃ B : Finset ℕ, B ⊆ S ∧ 2*B.card ≥ S.card ∧
          ∃ p : ℕ → ℕ, Set.InjOn p (↑B : Set ℕ) ∧
          ∀ s ∈ B,
            let P := (Finset.Icc 1 (N-s)).filter fun u => u.Prime ∧
              ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ N = s+u+r*q ∧
                (r:ℝ) ≤ (q:ℝ)^(a-1) ∧ r*q ∈ Finset.Ioc (X/4) (X/2)
            p s ∈ P ∧ c*(X:ℝ)/Real.log (X:ℝ)^3 ≤ (P.card:ℝ)) := by
  classical
  have seed := Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeCount
  have matchBig (B : Finset ℕ) (P : ℕ → Finset ℕ) (h : ∀ s ∈ B, B.card ≤ (P s).card) :
      ∃ p : ℕ → ℕ, Set.InjOn p (↑B : Set ℕ) ∧ ∀ s ∈ B, p s ∈ P s := by
    let Q := fun s : B => P s.val
    have hh : ∀ t : Finset B, t.card ≤ (t.biUnion Q).card := by
      intro t
      by_cases ht : t.Nonempty
      · obtain ⟨i,hi⟩ := ht
        have h1 : t.card ≤ B.card := by simpa using Finset.card_le_univ t
        exact h1.trans ((h _ i.property).trans (Finset.card_le_card
          (show Q i ⊆ t.biUnion Q from fun y hy => Finset.mem_biUnion.mpr ⟨i,hi,hy⟩)))
      simp [Finset.not_nonempty_iff_eq_empty.mp ht]
    obtain ⟨g,hg,hm⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective Q).mp hh
    refine ⟨fun s => if hs : s ∈ B then g ⟨s,hs⟩ else 0,?_,?_⟩
    · intro s hs t ht e
      change s ∈ B at hs
      change t ∈ B at ht
      simp only [dite_eq_left hs,dite_eq_left ht] at e
      exact congrArg Subtype.val (hg e)
    · intro s hs
      simp only [dite_eq_left hs]
      exact hm ⟨s,hs⟩
  have growth (c : ℝ) (hc : 0<c) :
      ∀ᶠ X : ℕ in Filter.atTop, Real.sqrt (X:ℝ) ≤ c*X/Real.log (X:ℝ)^3 := by
    have h := ((isLittleO_log_rpow_rpow_atTop (3:ℝ) (by norm_num : (0:ℝ)<1/2)).bound hc)
    have he := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually h
    filter_upwards [he,Filter.eventually_ge_atTop 2] with X h₁ h₂
    have hx : 1 < (X:ℝ) := by exact_mod_cast h₂
    have hl := Real.log_pos hx
    change ‖Real.log (X:ℝ) ^ (3:ℝ)‖ ≤ c * ‖(X:ℝ)^((1:ℝ)/2)‖ at h₁
    rw [Real.rpow_ofNat,←Real.sqrt_eq_rpow,Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)] at h₁
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ Real.sqrt (X:ℝ) * (c*Real.sqrt (X:ℝ)) :=
        mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ = _ := by rw [mul_left_comm,Real.mul_self_sqrt (by positivity)]
  intro a τ ha hτ hτ2
  let γ := min ((τ/2) / 2) (min (1 / 4) ((a - 1) / (2 * a)))
  have ha₀ : 0 < a := by linarith
  have hγ : 0 < γ := lt_min (by linarith) (lt_min (by norm_num) (div_pos (by linarith) (by positivity)))
  have hγ₁ : γ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hγε : γ < (τ/2) := (min_le_left _ _).trans_lt (by linarith)
  have hγa : γ * a ≤ (a - 1) / 2 := by
    have h := (min_le_right ((τ/2) / 2) (min (1 / 4) ((a - 1) / (2 * a)))).trans (min_le_right _ _)
    have h' := (le_div_iff₀ (show 0 < 2 * a by positivity)).mp h
    linarith only [h']
  have hδ : 0 < (1 - γ) * (a - 1) - γ := by nlinarith only [hγa, ha]
  obtain ⟨c,C,hc,hC,hcount⟩ := seed γ hγ (by linarith) (τ/2) hγε
  obtain ⟨Y,hY⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_atTop hδ).eventually_ge_atTop (4 * (16 : ℝ) ^ (a - 1)))
  obtain ⟨Z,hZ⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_atTop (by linarith : 0 < τ/2)).eventually_ge_atTop (2*C))
  obtain ⟨W,hW⟩ := Filter.eventually_atTop.1 (growth c hc)
  refine ⟨c,hc,max (max 3 W) (max ⌈Y⌉₊ ⌈Z⌉₊),by omega,?_⟩
  intro X hX N h1 h2 he S hs hlo hhi
  have hX3 : 3 ≤ X := by omega
  have hx₁ : 1 ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hx : 0 < (X : ℝ) := by linarith
  let δ := (1 - γ) * (a - 1) - γ
  have hlarge : 4 * (16 : ℝ) ^ (a - 1) ≤ (X : ℝ) ^ δ :=
    hY _ ((Nat.le_ceil Y).trans (Nat.cast_le.mpr (by omega)))
  have hratio (r q : ℕ) (hr : r.Prime)
      (hrUpper : r < 2 * ⌈(X : ℝ)^γ⌉₊) (hprod : r * q ∈ Finset.Ioc (X / 4) (X / 2)) :
      (r : ℝ) ≤ (q : ℝ) ^ (a - 1) := by
    have hpow : 1 ≤ (X : ℝ)^γ := Real.one_le_rpow hx₁ hγ.le
    have hr₁ : (r : ℝ) ≤ 4 * (X : ℝ)^γ := by
      have hc := Nat.ceil_lt_add_one (show 0 ≤ (X : ℝ)^γ by positivity)
      have hu : (r : ℝ) < 2 * (⌈(X : ℝ)^γ⌉₊ : ℝ) := by exact_mod_cast hrUpper
      linarith only [hpow, hc, hu]
    have hXmul : X ≤ 4 * (r*q) := by
      have hlo := (Finset.mem_Ioc.mp hprod).1
      omega
    have hre : (X : ℝ) ≤ 4 * ((r : ℝ) * (q : ℝ)) := by exact_mod_cast hXmul
    have hq : (X : ℝ) ^ (1 - γ) / 16 ≤ (q : ℝ) := by
      rw [Real.rpow_sub hx, Real.rpow_one]
      have hnon : 0 ≤ (q : ℝ) := Nat.cast_nonneg _
      have hp : 0 < (X : ℝ)^γ := Real.rpow_pos_of_pos hx _
      rw [div_div, div_le_iff₀ (mul_pos hp (by norm_num))]
      have hmul := mul_le_mul_of_nonneg_right hr₁ hnon
      nlinarith only [hre, hmul]
    have hden : 0 < (16 : ℝ) ^ (a - 1) := by positivity
    calc
      (r : ℝ) ≤ 4 * (X : ℝ)^γ := hr₁
      _ ≤ ((X : ℝ) ^ (1 - γ) / 16) ^ (a - 1) := by
        rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hx.le]
        apply (le_div_iff₀ hden).2
        rw [show (1 - γ) * (a - 1) = δ + γ by dsimp [δ]; ring, Real.rpow_add hx]
        have h := mul_le_mul_of_nonneg_right hlarge (show 0 ≤ (X : ℝ)^γ by positivity)
        nlinarith only [h]
      _ ≤ (q : ℝ) ^ (a - 1) := Real.rpow_le_rpow (by positivity) hq (by linarith)
  let Q := fun n : ℕ => (Finset.Icc 1 n).filter (fun p => p.Prime ∧ ∃ r q : ℕ,
    r.Prime ∧ q.Prime ∧ n = p + r*q ∧
    ⌈(X : ℝ)^γ⌉₊ ≤ r ∧ r < 2 * ⌈(X : ℝ)^γ⌉₊ ∧ r*q ∈ Finset.Ioc (X / 4) (X / 2))
  let z := c*(X:ℝ)/Real.log (X:ℝ)^3
  let E := (Finset.Icc X (2*X)).filter (fun n => Even n ∧ ((Q n).card:ℝ) < z)
  let B := S.filter (fun s => N-s ∉ E)
  have heven (s : ℕ) (h : s ∈ S) : Even (N-s) := by
    obtain ⟨u,hu⟩ := he
    obtain ⟨v,hv⟩ := (hs s h).1
    exact ⟨u-v, by omega⟩
  have hb (s : ℕ) (h : s ∈ S) : X ≤ N-s ∧ N-s ≤ 2*X := by
    have := (hs s h).2
    omega
  have herr : 2*(E.card:ℝ) ≤ S.card := by
    have h := hZ (X:ℝ) ((Nat.le_ceil Z).trans (Nat.cast_le.mpr (by omega)))
    have ht : (E.card:ℝ) ≤ C*(X:ℝ)^(τ/2) := hcount X hX3
    refine le_trans ?_ hlo
    calc
      _ ≤ (2*C)*(X:ℝ)^(τ/2) := by linarith
      _ ≤ (X:ℝ)^(τ/2)*(X:ℝ)^(τ/2) := mul_le_mul_of_nonneg_right h (by positivity)
      _ = (X:ℝ)^τ := by rw [← Real.rpow_add hx]; ring_nf
  have bs : B ⊆ S := Finset.filter_subset _ _
  have rem : (S \ B).card ≤ E.card := by
    apply Finset.card_le_card_of_injOn (fun s => N-s)
    · intro s h
      obtain ⟨hs',hn⟩ := Finset.mem_sdiff.mp h
      exact by_contra fun he' => hn (Finset.mem_filter.mpr ⟨hs',he'⟩)
    · intro s h t g e
      have := (hs s (Finset.mem_sdiff.mp h).1).2
      have := (hs t (Finset.mem_sdiff.mp g).1).2
      dsimp at e
      omega
  rw [Finset.card_sdiff_of_subset bs] at rem
  have hi : 2*E.card ≤ S.card := by exact_mod_cast herr
  refine ⟨B,bs,by omega,?_⟩
  have hg (s : ℕ) (h : s ∈ B) : z ≤ ((Q (N-s)).card : ℝ) := by
    obtain ⟨ht,hn⟩ := Finset.mem_filter.mp h
    exact le_of_not_gt fun hd => hn (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (hb s ht), heven s ht, hd⟩)
  obtain ⟨p,hp,hm⟩ := matchBig B (fun s => Q (N-s)) (by
    intro s h
    have hsx : (S.card:ℝ)^2 ≤ (X:ℝ) := by exact_mod_cast hhi
    have hv : (S.card:ℝ) ≤ Real.sqrt (X:ℝ) := Real.le_sqrt_of_sq_le hsx
    exact Nat.cast_le.mp ((Nat.cast_le.mpr (Finset.card_le_card bs)).trans
      (hv.trans ((hW X (by omega)).trans (hg s h)))))
  refine ⟨p,hp,?_⟩
  intro s h P
  have sub : Q (N-s) ⊆ P := by
    intro t ht
    obtain ⟨hi',ht',r,q,hr,hq,hq',_,hr',hl⟩ := Finset.mem_filter.mp ht
    have := hb s (bs h)
    exact Finset.mem_filter.mpr ⟨hi',ht',r,q,hr,hq,by omega,hratio r q hr hr' hl,hl⟩
  exact ⟨sub (hm s h),(hg s h).trans (Nat.cast_le.mpr (Finset.card_le_card sub))⟩
