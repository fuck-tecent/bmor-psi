import Conjectures.Erdos.P1057.Part055

universe u uA uE uF uG uJ uK uP uX uY v w z

section
section
open Filter Finset Set MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_long_rough_four_factor_integral_decay_log_radius
    {a beta c d Bcoeff A As H Cmean Cres kmean kres q t aLong : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) (hbeta : beta < 1) (hc : 0 ≤ c) (hd : 0 < d)
    (hBcoeff : 1 ≤ Bcoeff) (hAs0 : 0 ≤ As) (haLong : 0 < aLong)
    (hAs : A + (Cmean + 2 + 2 * kmean) + 1 ≤ 2 * As)
    (hH : A + 2 + (Cres + 2 + 2 * kres) + 1 ≤ 2 * H) (Tmod Sshift : ℝ) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ Bsave : ℝ,
      A + B0 + 2 + 2 * q + 2 * t + 1 ≤ 2 * Bsave →
    ∀ᶠ L : ℝ in atTop, ∀ (s : Finset ℕ), (∀ p ∈ s, Nat.Prime p) →
      ∀ (coeff : s → ℂ) (Y P R : ℝ),
      1 ≤ Y → d * L ≤ Real.log Y → Real.log Y ≤ c * L →
      Real.exp (L ^ a) / 2 ≤ P → P ≤ Real.exp (L ^ beta) →
      0 ≤ R → R ≤ Y →
      (∀ p ∈ s, P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P) →
      (∀ p : s, ‖coeff p‖ ≤ Bcoeff) →
      ∀ (Q M T : ℝ → ℂ), Continuous M → Continuous T →
      ∀ (Ylong Alo Blo σ : ℝ) (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r),
      Real.exp (aLong * L) ≤ Ylong → Ylong ≤ Alo → Alo ≤ Blo → Blo ≤ 2 * Ylong →
      (r : ℝ) ≤ L ^ Tmod → |σ| ≤ L ^ Sshift →
      (∀ u, Q u = ∑ i ∈ roughBand Alo Blo (Real.exp (Real.sqrt L)),
        harmonicMellinWeight (u + σ) i * χ (i : ZMod r)) →
      (∀ u ∈ Set.Icc (-R) R, ‖Q u‖ ≤ L ^ q) →
      (∀ u ∈ Set.Icc (-R) R, ‖T u‖ ≤ L ^ t) →
      (∀ u ∈ Set.Icc (-R) R, |u| ≤ L ^ B0 → ‖M u‖ ≤ L ^ (-Bsave)) →
      ∀ (Km Kr : ℕ) (lom him : Fin Km → ℕ) (lor hir : Fin Kr → ℕ)
        (wm : Fin Km → ℕ → ℂ) (wr : Fin Kr → ℕ → ℂ)
        (Um : Fin Km → ℝ) (Ur : Fin Kr → ℝ),
      (Km : ℝ) ≤ L ^ kmean → (Kr : ℝ) ≤ L ^ kres →
      (∀ j, 1 ≤ Um j ∧ R ≤ Um j ∧ Real.log (Um j) ≤ c * L ∧
        Um j ≤ (lom j : ℝ) ∧ (him j : ℝ) ≤ 2 * Um j ∧
        (∑ n ∈ Finset.Icc (lom j) (him j), ‖wm j n‖ ^ 2) ≤ L ^ Cmean / Um j) →
      (∀ j, Y ^ (3 / 5 : ℝ) ≤ Ur j ∧ Ur j ≤ (lor j : ℝ) ∧
        (hir j : ℝ) ≤ 2 * Ur j ∧
        (∑ n ∈ Finset.Icc (lor j) (hir j), ‖wr j n‖ ^ 2) ≤ L ^ Cres / Ur j) →
      (∀ u, Q u * M u * T u = ∑ j : Fin Km, ∑ n ∈ Finset.Icc (lom j) (him j),
        wm j n * Complex.exp ((Real.log (n : ℝ) * u : ℝ) * Complex.I)) →
      (∀ u, M u * T u = ∑ j : Fin Kr, ∑ n ∈ Finset.Icc (lor j) (hir j),
        wr j n * Complex.exp ((Real.log (n : ℝ) * u : ℝ) * Complex.I)) →
      (∫ u in Set.Icc (-R) R, ‖primeReciprocalPolynomial s coeff u * Q u * M u * T u‖ ^ 2)
        ≤ L ^ (-A) := by
  obtain ⟨B0, hB0, hhigh⟩ := eventually_long_roughBand_shifted_power_bound_radius haLong
    (show 0 < max 1 c from zero_lt_one.trans_le (le_max_left _ _)) Tmod Sshift H
  refine ⟨B0, hB0, ?_⟩
  intro Bsave hBsave
  filter_upwards [hhigh, eventually_prime_four_factor_integral_decay
    ha ha1 hbeta hc hd hBcoeff hAs0 hAs hH hBsave,
    eventually_ge_atTop (0 : ℝ)] with L hrough hmain hL
  intro s hs coeff Y P R hY hloglo hloghi hPlo hPhi hR hRY hband hcoeff
    Q M T hM hT Ylong Alo Blo σ r hr χ hYlong hAlo hAB hBlo hmod hσ hQeq
    hQbound hTbound hlow Km Kr lom him lor hir wm wr Um Ur hKm hKr hmdata hrdata hmrep hrrep
  have hRexp : R ≤ Real.exp (max 1 c * L) := by
    calc
      R ≤ Y := hRY
      _ = Real.exp (Real.log Y) := (Real.exp_log (zero_lt_one.trans_le hY)).symm
      _ ≤ Real.exp (max 1 c * L) := Real.exp_le_exp.mpr
        (hloghi.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hL))
  have hQ : Continuous Q := by
    have hh : Continuous (fun u => ∑ i ∈ roughBand Alo Blo (Real.exp (Real.sqrt L)),
        harmonicMellinWeight (u + σ) i * χ (i : ZMod r)) := by
      unfold harmonicMellinWeight
      fun_prop
    exact hh.congr (fun u => (hQeq u).symm)
  apply hmain s hs coeff Y P R hY hloglo hloghi hPlo hPhi hR hRY hband hcoeff
    Q M T hQ hM hT hQbound hTbound _ hlow Km Kr lom him lor hir wm wr Um Ur
    hKm hKr hmdata hrdata hmrep hrrep
  intro u hu hlarge
  rw [hQeq u]
  exact hrough Ylong hYlong r χ hmod u σ hlarge.le ((abs_le.mpr hu).trans hRexp)
    hσ Alo Blo hAlo hAB hBlo
end Bounty
end
section
open scoped Classical
namespace Bounty
section Terminal
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ g, ∀ p : ↥(P g), NeZero p.val]
  (C : Fin n → Fin N → Finset (Fin J)) (aux : ∀ j, PhysicalAuxLabels P (C j))
  (L : Fin (n + 1) → PhysicalMarkLists P J ell)
  (σ τ : Fin n → PhysicalPermutations (Fin N) J ell)
  (k : Fin n → ℤ) (β : (g : Fin N) → ↥(P g) → ℝ)
  (V : Fin N → ℝ) (ρ : ℝ) (hV : ∀ g, V g ≠ 0)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (retention : Fin (n + 1) → ℝ)
end Terminal
end Bounty
end
section
namespace Bounty
section Energy
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ g, ∀ p : ↥(P g), NeZero p.val]
  (C : Fin n → Fin N → Finset (Fin J)) (aux : ∀ j, PhysicalAuxLabels P (C j))
  (L : Fin (n + 1) → PhysicalMarkLists P J ell)
  (σ τ : Fin n → PhysicalPermutations (Fin N) J ell)
  (k : Fin n → ℤ) (β : (g : Fin N) → ↥(P g) → ℝ)
  (V : Fin N → ℝ) (ρ : ℝ) (hV : ∀ g, V g ≠ 0)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (retention : Fin (n + 1) → ℝ)
end Energy
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Fine
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J))
  (cut : ℕ → Fin N → Finset (Fin J))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_fine_record_data_unique
    {aux aux' : ∀ j, PhysicalAuxLabels P (C j)}
    {L L' : Fin (n + 1) → PhysicalMarkLists P J ell}
    {σ τ σ' τ' : Fin n → PhysicalPermutations (Fin N) J ell}
    (r : List (PhysicalFullTraceEntry (P := P) (ell := ell) (B := B) C))
    (h : List.Forall₂ (physicalSelectedFineTraceTest C aux L σ τ cut) (List.range (4 * n + 1)) r)
    (h' : List.Forall₂ (physicalSelectedFineTraceTest C aux' L' σ' τ' cut) (List.range (4 * n + 1)) r) :
    aux = aux' ∧ L = L' ∧ σ = σ' ∧ τ = τ' := by
  apply physical_selected_fine_data_unique_of_joint_tests C
  intro i hi
  have hir : i < r.length := by simpa only [← h.length_eq, List.length_range] using hi
  have hil : i < (List.range (4 * n + 1)).length := by simpa only [List.length_range] using hi
  have ha : physicalSelectedFineTraceTest C aux L σ τ cut i (r.get ⟨i, hir⟩) := by
    simpa only [List.get_eq_getElem, List.getElem_range] using h.get hil hir
  have hb : physicalSelectedFineTraceTest C aux' L' σ' τ' cut i (r.get ⟨i, hir⟩) := by
    simpa only [List.get_eq_getElem, List.getElem_range] using h'.get hil hir
  obtain ⟨t, het, ht⟩ := ha
  obtain ⟨u, heu, hu⟩ := hb
  have he : u = t := physical_bounded_mark_encode_injective (cut (i + 1)) (heu.trans het.symm)
  exact ⟨(r.get ⟨i, hir⟩).2.1, t, ht, he ▸ hu⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSelectedDataRecordTest (d : PhysicalSelectedData P ell C)
    (r : List (PhysicalFullTraceEntry (P := P) (ell := ell) (B := B) C)) : Prop :=
  List.Forall₂ (physicalSelectedFineTraceTest C d.1 d.2.1 d.2.2.1 d.2.2.2 cut)
    (List.range (4 * n + 1)) r
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_data_record_unique {d e : PhysicalSelectedData P ell C}
    (r : List (PhysicalFullTraceEntry (P := P) (ell := ell) (B := B) C))
    (hd : physicalSelectedDataRecordTest C cut d r)
    (he : physicalSelectedDataRecordTest C cut e r) : d = e := by
  obtain ⟨ha, hL, hσ, hτ⟩ := physical_selected_fine_record_data_unique C cut r hd he
  exact Prod.ext ha (Prod.ext hL (Prod.ext hσ hτ))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSelectedDataRecordPhase
    (S : Finset (PhysicalSelectedData P ell C))
    (w : PhysicalSelectedData P ell C → ℂ)
    (r : List (PhysicalFullTraceEntry (P := P) (ell := ell) (B := B) C)) : ℂ :=
  ∑ d ∈ S, if physicalSelectedDataRecordTest C cut d r then w d else 0
end Fine
end Bounty
end
section
open Finset
namespace Bounty
section Packing
variable {I : Type*} {N J ell n : ℕ} {P : Fin N → Finset ℕ}
    (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalPathSelectedEquiv :
    (PhysicalMarkLists P J ell ×
      (Fin n → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell)) ≃
    (Σ pattern : Fin n → patterns, PhysicalSelectedData P ell (fun j => C (pattern j).val)) where
  toFun x :=
    ⟨(fun j => (x.2 j).1.2.2.1), (fun j => (x.2 j).1.2.2.2),
      Fin.cons x.1 (fun j => (x.2 j).2),
      (fun j => (x.2 j).1.1), (fun j => (x.2 j).1.2.1)⟩
  invFun y :=
    (y.2.2.1 0, fun j =>
      ((y.2.2.2.1 j, y.2.2.2.2 j, ⟨y.1 j, y.2.1 j⟩), y.2.2.1 j.succ))
  left_inv x := by
    apply Prod.ext
    · rfl
    · funext j
      change (((x.2 j).1.1, (x.2 j).1.2.1,
        ⟨(x.2 j).1.2.2.1, (x.2 j).1.2.2.2⟩), (x.2 j).2) = x.2 j
      rcases x.2 j with ⟨⟨σ, τ, ⟨i, aux⟩⟩, L⟩
      rfl
  right_inv y := by
    rcases y with ⟨pattern, aux, L, σ, τ⟩
    change (⟨pattern, aux, Fin.cons (L 0) (fun j => L j.succ), σ, τ⟩ :
      Σ pattern : Fin n → patterns, PhysicalSelectedData P ell (fun j => C (pattern j).val)) =
      ⟨pattern, aux, L, σ, τ⟩
    have hL : Fin.cons (L 0) (fun j => L j.succ) = L := by
      funext j
      refine Fin.cases ?_ (fun i => ?_) j <;> rfl
    rw [hL]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_path_selected_patterns
    (L : PhysicalMarkLists P J ell)
    (p : Fin n → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell) :
    (physicalPathSelectedEquiv patterns C (L, p)).1 = fun j => (p j).1.2.2.1 := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_path_selected_aux
    (L : PhysicalMarkLists P J ell)
    (p : Fin n → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell) :
    (physicalPathSelectedEquiv patterns C (L, p)).2.1 = fun j => (p j).1.2.2.2 := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_path_selected_marks_succ
    (L : PhysicalMarkLists P J ell)
    (p : Fin n → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell)
    (j : Fin n) :
    (physicalPathSelectedEquiv patterns C (L, p)).2.2.1 j.succ = (p j).2 := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_path_selected_sigma
    (L : PhysicalMarkLists P J ell)
    (p : Fin n → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell) :
    (physicalPathSelectedEquiv patterns C (L, p)).2.2.2.1 = fun j => (p j).1.1 := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_path_selected_marks_eq_finite_path
    (L : PhysicalMarkLists P J ell)
    (p : Fin n → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell) :
    (physicalPathSelectedEquiv patterns C (L, p)).2.2.1 = fun j => finitePathMarks L p j.val := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · rfl
  · simp only [physical_path_selected_marks_succ, Fin.val_succ, finitePathMarks, dif_pos i.isLt]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_path_selected_inverse_step
    (pattern : Fin n → patterns) (d : PhysicalSelectedData P ell (fun j => C (pattern j).val))
    (j : Fin n) :
    ((physicalPathSelectedEquiv patterns C).symm ⟨pattern, d⟩).2 j =
      ((d.2.2.1 j, d.2.2.2 j, ⟨pattern j, d.1 j⟩), d.2.1 j.succ) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_inverse_finite_path_marks
    (pattern : Fin n → patterns) (d : PhysicalSelectedData P ell (fun j => C (pattern j).val)) :
    (fun j : Fin (n + 1) => finitePathMarks
      ((physicalPathSelectedEquiv patterns C).symm ⟨pattern, d⟩).1
      ((physicalPathSelectedEquiv patterns C).symm ⟨pattern, d⟩).2 j.val) = d.2.1 := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · rfl
  · simp only [Fin.val_succ, finitePathMarks, dif_pos i.isLt,
      physical_path_selected_inverse_step]
end Packing
end Bounty
end
section
open Finset
namespace Bounty
section Coefficient
variable {N J ell n : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J)) (ζ : Fin n → ℝ)
  (K : ∀ j, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C j) → ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSelectedCoefficient (d : PhysicalSelectedData P ell C) : ℂ :=
  ∏ j : Fin n,
    K j (physicalPermuteLabels (d.2.2.1 j) (d.2.1 j.castSucc))
      (physicalPermuteLabels (d.2.2.2 j) (d.2.1 j.succ)) (d.1 j) *
    physicalPhase (ζ j) (physicalD (C j)
      (physicalPermuteLabels (d.2.2.1 j) (d.2.1 j.castSucc)) (d.1 j))
end Coefficient
end Bounty
end
section
open Finset Filter
open scoped Classical
namespace Bounty
end Bounty
end
section
open scoped Classical
namespace Bounty
section Fine
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_data_test_iff_four
    (d : PhysicalSelectedData P ell C)
    (o : ℕ → PhysicalMarkObservation P ell C)
    (t : ℕ → PhysicalBoundedMarkState P J ell B) :
    physicalSelectedDataTest C d o t ↔
      (∀ j : Fin (n + 1), o (4 * j.val) = .inr none ∧ (t (4 * j.val)).1 = d.2.1 j) ∧
      (∀ j : Fin n, o (4 * j.val + 1) = .inl (d.2.2.1 j)) ∧
      (∀ j : Fin n, o (4 * j.val + 2) = .inr (some ⟨j, d.1 j⟩) ∧
        (t (4 * j.val + 2)).1 = physicalPermuteLabels (d.2.2.2 j) (d.2.1 j.succ)) ∧
      (∀ j : Fin n, o (4 * j.val + 3) = .inl (physicalInversePermutations (d.2.2.2 j))) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j
      exact (physical_selected_fine_test_visit C _ _ _ _ j _ _).mp (h _ (by have := j.isLt; omega))
    · intro j
      exact (physical_selected_fine_test_source_permutation C _ _ _ _ j _ _).mp
        (h _ (by have := j.isLt; omega))
    · intro j
      exact (physical_selected_fine_test_edge C _ _ _ _ j _ _).mp (h _ (by have := j.isLt; omega))
    · intro j
      exact (physical_selected_fine_test_target_permutation C _ _ _ _ j _ _).mp
        (h _ (by have := j.isLt; omega))
  · rintro ⟨h0, h1, h2, h3⟩ i hi
    have hr : i % 4 < 4 := Nat.mod_lt _ (by omega)
    have he : i = 4 * (i / 4) + i % 4 := by omega
    rcases (show i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 by omega) with h | h | h | h
    · let j : Fin (n + 1) := ⟨i / 4, by omega⟩
      have hij : i = 4 * j.val := by dsimp [j]; omega
      rw [hij]
      exact (physical_selected_fine_test_visit C _ _ _ _ j _ _).mpr (h0 j)
    · let j : Fin n := ⟨i / 4, by omega⟩
      have hij : i = 4 * j.val + 1 := by dsimp [j]; omega
      rw [hij]
      exact (physical_selected_fine_test_source_permutation C _ _ _ _ j _ _).mpr (h1 j)
    · let j : Fin n := ⟨i / 4, by omega⟩
      have hij : i = 4 * j.val + 2 := by dsimp [j]; omega
      rw [hij]
      exact (physical_selected_fine_test_edge C _ _ _ _ j _ _).mpr (h2 j)
    · let j : Fin n := ⟨i / 4, by omega⟩
      have hij : i = 4 * j.val + 3 := by dsimp [j]; omega
      rw [hij]
      exact (physical_selected_fine_test_target_permutation C _ _ _ _ j _ _).mpr (h3 j)
end Fine
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pair_main_term_normalization {L θ K B C X V U P H A : ℝ}
    (hL : 0 < L) (hθ : 0 < θ) (hK : 0 ≤ K) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hX : 0 ≤ X) (hU : 0 ≤ U) (hA : 0 ≤ A)
    (harea : X ≤ B*Real.exp L) (hUbound : U ≤ 1/(θ*L))
    (hmass : P*H ≤ C*(L/Real.exp L)*A) :
    K*X*V^2*U*P*H ≤ (K*B*C/θ)*A*V^2 := by
  calc
    _ = (K*X*V^2*U)*(P*H) := by ring
    _ ≤ (K*X*V^2*U)*(C*(L/Real.exp L)*A) :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ ≤ (K*(B*Real.exp L)*V^2*U)*(C*(L/Real.exp L)*A) := by
      gcongr
    _ ≤ (K*(B*Real.exp L)*V^2*(1/(θ*L)))*(C*(L/Real.exp L)*A) := by
      gcongr
    _ = _ := by field_simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pair_error_term_normalization {L C H A E R : ℝ}
    (_hL : 0 < L) (_hC : 0 ≤ C) (hH : 0 ≤ H) (hA : 0 ≤ A)
    (hE : E ≤ 3*Real.exp ((69/100 : ℝ)*L))
    (hmass : H ≤ C*(L/Real.exp L)*A)
    (hprofile : (3*C)*L*Real.exp (-(31/100 : ℝ)*L) ≤ R) : E*H ≤ A*R := by
  calc
    _ ≤ (3*Real.exp ((69/100 : ℝ)*L))*H := mul_le_mul_of_nonneg_right hE hH
    _ ≤ (3*Real.exp ((69/100 : ℝ)*L))*(C*(L/Real.exp L)*A) :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = ((3*C)*L*Real.exp (-(31/100 : ℝ)*L))*A := by
      have he : Real.exp ((69/100 : ℝ)*L) / Real.exp L = Real.exp (-(31/100 : ℝ)*L) := by
        rw [← Real.exp_sub]
        congr 1
        ring
      calc
        _ = ((3*C)*L*(Real.exp ((69/100 : ℝ)*L)/Real.exp L))*A := by ring
        _ = _ := by rw [he]
    _ ≤ R*A := mul_le_mul_of_nonneg_right hprofile hA
    _ = _ := mul_comm _ _
end Bounty
end
section
open Finset Filter
open scoped Classical
namespace Bounty
section
variable
  (hZ : PrimitiveZeroFreeHalfPlane)
  (c s z a v D ε E beta tau : ℝ)
  (m J ell : ℕ)
  (hc : 0 < c)
  (hs : 0 ≤ s)
  (hz : 0 ≤ z)
  (ha : 0 ≤ a)
  (hv : 0 < v)
  (hD : 0 ≤ D)
  (hε : 0 < ε)
  (htau : 0 ≤ tau)
  (hell : 0 < ell)
  (hml : ell ≤ m)
  (hgap : beta * Real.log ((ell : ℝ) ^ ell / (m : ℝ) ^ ell) / 2 ≤ -(E + 2))
  (hDgap : (m : ℝ) * a * Real.log 3 + E + 2 ≤ D)
include hZ c s z a v D ε E beta tau m J ell hc hs hz ha hv hD hε htau hell hml hgap hDgap
end
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section ResiduePath
variable {N J ell n : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J)) (aux : ∀ j, PhysicalAuxLabels P (C j))
  (k : Fin n → ℤ) (L : Fin (n + 1) → PhysicalMarkLists P J ell)
  (a : Fin (n + 1) → ℤ) (σ τ : Fin n → PhysicalPermutations (Fin N) J ell)
  (hstep : ∀ j : Fin n, a j.succ = a j.castSucc +
    k j * (physicalD (C j) (physicalPermuteLabels (σ j) (L j.castSucc)) (aux j) : ℤ))
  (hlist : ∀ j : Fin n, physicalListAdmissible (C j) (aux j)
    (physicalPermuteLabels (σ j) (L j.castSucc))
    (physicalPermuteLabels (τ j) (L j.succ)))
  (hP : ∀ g p, p ∈ P g → Nat.Prime p)
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
  (hk : ∀ j : Fin n, ∀ g s, ¬ ((L j.castSucc g s).val : ℤ) ∣ k j)
  (β : (g : Fin N) → ↥(P g) → ℝ) (η : Fin N → Fin (n + 1) → ℝ)
  (V : Fin N → ℝ) (ρ : ℝ) (hV : ∀ g, V g ≠ 0) (B : ℕ)
variable
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (retention : Fin (n + 1) → ℝ)
variable [∀ g, ∀ p : ↥(P g), NeZero p.val]
end ResiduePath
end Bounty
end
section
open Finset Filter
namespace Bounty
end Bounty
end
section
open Finset Classical
namespace Bounty
section Owner
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} [∀ g, Fintype (P g)]
    [∀ g, DecidableEq (P g)] {M : Fin N → ℕ}
    (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
    (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*) [∀ k c, Fintype (A k c)]
    (Δ D : ∀ k c, A k c → Fin N → ℤ) (ω : ∀ k c, A k c → ℝ)
    (μ : ∀ g, P g → ℝ) (q : J → ℝ) (ρ v vmin : ℝ) (V η : Fin N → ℝ) (β : ℝ)
    (steps : List (Option (J ⊕ K)))
    (code : BirthForestCode (Fintype.card (FullMixedBirthAddress S B steps)))
end Owner
end Bounty
end
section
open Finset MeasureTheory
open scoped ComplexConjugate
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeIICrossCharacterAmplitude {d : ℕ} (χ : DirichletCharacter ℂ d)
    (α aH : ℕ → ℂ) (y : TypeIIShiftIndex) : ℂ :=
  α y.2.1.1 * conj (α y.2.2.1) * aH y.2.1.2 * conj (aH y.2.2.2) *
    χ (y.2.1.1 : ZMod d) * conj (χ (y.2.2.1 : ZMod d))
end Bounty
end
section
open Finset
open scoped ContDiff
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeIIHarmonicDyadic (t : ℝ) : ℝ := t * typeIISmoothDyadic t
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_harmonic_dyadic_contDiff : ContDiff ℝ ∞ typeIIHarmonicDyadic :=
  contDiff_id.mul typeII_smooth_dyadic_contDiff
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_harmonic_dyadic_bounds (t : ℝ) :
    0 ≤ typeIIHarmonicDyadic t ∧ typeIIHarmonicDyadic t ≤ 2 := by
  by_cases hzero : typeIISmoothDyadic t = 0
  · simp [typeIIHarmonicDyadic, hzero]
  · have hs := typeII_smooth_dyadic_support hzero
    have hb := typeII_smooth_dyadic_bounds t
    have ht : 0 ≤ t := by linarith [hs.1]
    exact ⟨mul_nonneg ht hb.1, (mul_le_of_le_one_right ht hb.2).trans hs.2.le⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_finite_harmonic_normalization (S : Finset ℕ) {Z : ℝ} (hZ : 0 < Z)
    (ψ : ℝ → ℝ) (f : ℕ → ℂ) (hS : ∀ z ∈ S, 0 < z) :
    (∑ z ∈ S, (ψ ((z : ℝ) / Z) : ℂ) * f z) =
      (Z : ℂ) * ∑ z ∈ S,
        ((((z : ℝ) / Z) * ψ ((z : ℝ) / Z) / (z : ℝ) : ℝ) : ℂ) * f z := by
  rw [mul_sum]
  apply sum_congr rfl
  intro z hz
  have hz0 : (z : ℝ) ≠ 0 := by exact_mod_cast (hS z hz).ne'
  have hid : Z * (((z : ℝ) / Z) * ψ ((z : ℝ) / Z) / (z : ℝ)) =
      ψ ((z : ℝ) / Z) := by field_simp
  rw [← mul_assoc, ← Complex.ofReal_mul, hid]
end Bounty
end
section
open Finset Filter MeasureTheory Real
namespace Bounty
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section
variable {S G : Type} [Fintype S] [Fintype G] [DecidableEq G]
    {Ps : S → Finset ℕ} {P : G → Finset ℕ} {J ell B : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMixedFullResidualPhase
    (C : G → Finset (Fin J)) (ζ θ : ℝ) (k : ℤ)
    (sourceGate targetGate : PhysicalSmallBigState Ps J ell
      (CleanFullMemoryState P J ell B) → ℂ)
    (a : PhysicalAuxLabels P C)
    (s : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B))
    (e : PhysicalMixedCoefficientEvent C k a s) : ℂ :=
  let source := physicalMixedRepeatedLabels C s.2
  let targetState := physicalMixedCoefficientTarget C k a s e
  let target := physicalMixedRepeatedLabels C targetState.2
  let d := physicalSharedPrefix s.1.2
  let cp := (productActiveMemorySplit (fun g => physicalFullSharedIndices (ell := ell) (C g)) B s.2).1
  if repeatedBigAuxAvoids C a source ∧ repeatedBigAuxAvoids C a target then
    (starRingEnd ℂ) (sourceGate s) *
      physicalPhase ζ (physicalMixedSharedD C d cp a) *
      physicalReturnPhase θ (physicalMixedBigStep C k cp a * (physicalSharedProduct d : ℕ)) *
      targetGate targetState
  else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_clean_coefficient_action_eq_gated
    (initial : ∀ g, Finset (P g)) (V : G → ℝ) (b : ∀ g, P g → ℝ)
    (C : G → Finset (Fin J)) (ζ θ ρ : ℝ) (k : ℤ)
    (K : RepeatedBigLists P J ell → RepeatedBigLists P J ell → PhysicalAuxLabels P C → ℂ)
    (Vs : S → ℝ) (q : ℝ)
    (sourceGate targetGate f : PhysicalSmallBigState Ps J ell
      (CleanFullMemoryState P J ell B) → ℂ)
    (s : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B)) :
    physicalMixedCoefficientAction C k V b ρ Vs q initial
      (fun a y e => if ∀ g, (e.2.2 g).1 = ∅ ∧ (e.2.2 g).2.1 = ∅ then
        K (physicalMixedRepeatedLabels C y.2)
          (physicalMixedRepeatedLabels C (physicalMixedCoefficientTarget C k a y e).2) a *
          physicalMixedFullResidualPhase C ζ θ k sourceGate targetGate a y e else 0) f s =
      physicalMixedGatedCleanAction initial V b C ζ θ ρ k K Vs q sourceGate targetGate f s := by
  unfold physicalMixedCoefficientAction physicalMixedGatedCleanAction
  apply sum_congr rfl
  intro a _
  congr 1
  apply congrArg (fun phase => physicalSmallBigFullPhasedAction
    (fun g (p : P g) => p.val) (fun g => physicalFullSharedIndices (ell := ell) (C g)) B
    (fun d c => physicalMixedEdgeDelta C k d c a)
    (fun d c => physicalMixedEdgeD C d c a)
    (fun g => tiltedPhysicalBirthLaw V g (b g)) ρ V
    (fun c => physicalMixedBigStep C k c a) Vs q phase f s)
  funext y e
  unfold physicalSmallBigEndpointPhase physicalSmallBigCleanInitialPhase
  dsimp only
  rw [physical_mixed_clean_prefix_phase_eq_labels]
  unfold physicalMixedFullResidualPhase physicalMixedCoefficientTarget physicalSmallBigTarget
  dsimp only
  by_cases hi : ∀ g i, (e.2.2 g).2.2.2 i ∉ initial g
  · by_cases hc : ∀ g, (e.2.2 g).1 = ∅ ∧ (e.2.2 g).2.1 = ∅
    · rw [if_pos hi, if_pos hc, if_pos (And.intro hc hi)]
      split_ifs <;> ring
    · rw [if_pos hi, if_neg hc, if_neg (fun h => hc h.1)]
      simp only [mul_zero, zero_mul]
  · rw [if_neg hi, if_neg (fun h => hi h.2)]
    simp only [mul_zero, zero_mul]
end
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section
variable {S G : Type} [Fintype S] [Fintype G] [DecidableEq G]
  {Ps : S → Finset ℕ} {P : G → Finset ℕ} {J ell B : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMixedCleanPhase (C : G → Finset (Fin J)) (k : ℤ)
    (Ψ : ∀ a (s : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B)),
      PhysicalMixedCoefficientEvent C k a s → ℂ)
    (a : PhysicalAuxLabels P C)
    (s : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B))
    (e : PhysicalMixedCoefficientEvent C k a s) : ℂ :=
  if ∀ g, (e.2.2 g).1 = ∅ ∧ (e.2.2 g).2.1 = ∅ then Ψ a s e else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_coefficient_clean_dirty
    (C : G → Finset (Fin J)) (k : ℤ)
    (V : G → ℝ) (b : ∀ g, P g → ℝ) (ρ : ℝ) (Vs : S → ℝ) (q : ℝ)
    (initial : ∀ g, Finset (P g))
    (Ψ : ∀ a (s : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B)),
      PhysicalMixedCoefficientEvent C k a s → ℂ)
    (f : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B) → ℂ) :
    physicalMixedCoefficientAction C k V b ρ Vs q initial Ψ f =
      physicalMixedCoefficientAction C k V b ρ Vs q initial (physicalMixedCleanPhase C k Ψ) f +
      physicalMixedCoefficientAction C k V b ρ Vs q initial (physicalMixedDirtyPhase C k Ψ) f := by
  funext s
  simp only [physicalMixedCoefficientAction, physicalSmallBigFullPhasedAction,
    physicalSmallBigPhasedAction, Pi.add_apply, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro e _
  unfold physicalMixedCleanPhase physicalMixedDirtyPhase
  split_ifs <;> ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_prime_family_clean_dirty
    (V : G → ℝ) (b : ∀ g, P g → ℝ) (ρ : ℝ) (Vs : S → ℝ) (q : ℝ)
    (probes : G → Finset (Fin J)) (r t : Finset G) (hrt : Disjoint r t)
    (Q : ℕ) (h ξ : ℝ) (k : ℤ) (initial : ∀ g, Finset (P g))
    (φ : ∀ i : RepeatedBigPrimePatternIndex (ell := ell) probes r t,
      ∀ a (s : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B)),
        PhysicalMixedCoefficientEvent (repeatedBigPrimePatternCut probes r t i) k a s → ℂ)
    (f : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B) → ℂ) :
    physicalMixedPrimePatternAction V b ρ Vs q probes r t hrt Q h ξ k initial φ f =
      physicalMixedPrimePatternAction V b ρ Vs q probes r t hrt Q h ξ k initial
        (fun i => physicalMixedCleanPhase (repeatedBigPrimePatternCut probes r t i) k (φ i)) f +
      physicalMixedPrimePatternAction V b ρ Vs q probes r t hrt Q h ξ k initial
        (fun i => physicalMixedDirtyPhase (repeatedBigPrimePatternCut probes r t i) k (φ i)) f := by
  unfold physicalMixedPrimePatternAction
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  refine (physical_mixed_coefficient_clean_dirty
    (repeatedBigPrimePatternCut probes r t i) k V b ρ Vs q initial _ f).trans ?_
  apply congrArg₂ (fun x y : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B) → ℂ => x + y)
  all_goals
    apply congrArg (fun Ψ => physicalMixedCoefficientAction
      (repeatedBigPrimePatternCut probes r t i) k V b ρ Vs q initial Ψ f)
    funext a y e
  · unfold physicalMixedCleanPhase
    by_cases hc : ∀ g, (e.2.2 g).1 = ∅ ∧ (e.2.2 g).2.1 = ∅
    · simp only [if_pos hc]
    · simp only [if_neg hc, mul_zero]
  · unfold physicalMixedDirtyPhase
    by_cases hc : ∀ g, (e.2.2 g).1 = ∅ ∧ (e.2.2 g).2.1 = ∅
    · simp only [if_neg (not_not_intro hc), mul_zero]
    · simp only [if_pos hc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_joint_average_add [DecidableEq S]
    (f g : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B) → ℂ) :
    physicalSmallBigJointAverage (f + g) = physicalSmallBigJointAverage f + physicalSmallBigJointAverage g := by
  funext s
  simp only [physical_small_big_joint_average_eq_sum, Pi.add_apply, mul_add, sum_add_distrib]
end
end Bounty
end
section
open Finset Filter
open scoped Classical Topology
namespace Bounty
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_prime_dirty_norm_of_rows
    {S G : Type} [Fintype S] [DecidableEq S] [Fintype G] [DecidableEq G]
    {Ps : S → Finset ℕ} {P : G → Finset ℕ}
    [∀ p : PhysicalPrime Ps, NeZero p.2.val] [∀ g (p : P g), NeZero p.val]
    {J ell B m : ℕ}
    (V : G → ℝ) (baseline : ∀ g, P g → ℝ) (ρ : ℝ) (Vs : S → ℝ) (q : ℝ)
    (probes : G → Finset (Fin J)) (r t : Finset G) (hrt : Disjoint r t)
    (hp : ∀ g, (probes g).card ≤ m) (Q : ℕ) (h ξ : ℝ) (hξ : 0 < ξ) (k : ℤ)
    (initial : ∀ g, Finset (P g))
    (φ : ∀ i : RepeatedBigPrimePatternIndex (ell := ell) probes r t,
      ∀ a (s : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B)),
      PhysicalMixedCoefficientEvent (repeatedBigPrimePatternCut probes r t i) k a s → ℂ)
    (hφ : ∀ i a s e, ‖φ i a s e‖ ≤ 1)
    (w : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B) → ℝ)
    (hw : ∀ s, 0 ≤ w s) (cost : ℝ) (hcost : 0 ≤ cost)
    (f : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B) → ℂ)
    (hrow : ∀ (C : G → Finset (Fin J)), (∀ g, (C g).card ≤ m) →
      ∀ Ψ : ∀ a (s : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B)),
        PhysicalMixedCoefficientEvent C k a s → ℂ,
      (∀ a s e, ‖Ψ a s e‖ ≤ 1) →
      cleanActiveNorm w (physicalSmallBigJointAverage
        (physicalMixedCoefficientAction C k V baseline ρ Vs q initial
          (physicalMixedDirtyPhase C k Ψ) (physicalSmallBigJointAverage f))) ≤
        cost * cleanActiveNorm w f) :
    cleanActiveNorm w (physicalSmallBigJointAverage (physicalMixedPrimePatternAction
      V baseline ρ Vs q probes r t hrt Q h ξ k initial
      (fun i => physicalMixedDirtyPhase (repeatedBigPrimePatternCut probes r t i) k (φ i))
      (physicalSmallBigJointAverage f))) ≤
      repeatedBigFamilyEnvelope (Fintype.card G) m Q ξ * cost * cleanActiveNorm w f := by
  let C := repeatedBigPrimePatternCut (ell := ell) probes r t
  let kept := fun U : Finset (RepeatedBigFlatIndex G J ell) => primeProductRetainedCells
    (fun j : U => P j.val.1) (fun j => V j.val.1) h ξ
  let K := repeatedBigPrimePatternKernel P V probes r t hrt Q h kept
  let b := repeatedBigPrimePatternBound (ell := ell) probes r t Q ξ
  let Ψ := fun i a s (e : PhysicalMixedCoefficientEvent (B := B) (C i) k a s) =>
    repeatedBigPrimePatternWeight probes r t i * K i
      (physicalMixedRepeatedLabels (C i) s.2)
      (physicalMixedRepeatedLabels (C i) (physicalMixedCoefficientTarget (C i) k a s e).2) a * φ i a s e
  have hb : ∀ i, 0 ≤ b i := repeated_big_prime_pattern_bound_nonneg probes r t Q ξ
  have hΨ : ∀ i a s e, ‖Ψ i a s e‖ ≤ b i := by
    intro i a s e
    dsimp only [Ψ]
    rw [norm_mul, norm_mul, repeated_big_prime_pattern_weight_norm, one_mul]
    exact (mul_le_mul_of_nonneg_right
      (repeated_big_prime_pattern_kernel_norm_le P V probes r t hrt Q h ξ hξ i _ _ a)
      (norm_nonneg _)).trans ((mul_le_mul_of_nonneg_left (hφ i a s e) (hb i)).trans_eq (mul_one _))
  have hsum : ∑ i, b i ≤ repeatedBigFamilyEnvelope (Fintype.card G) m Q ξ := by
    apply (repeated_big_prime_pattern_bound_sum_le (ell := ell) probes r t hp Q ξ).trans
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    apply Nat.mul_le_mul_left
    rw [← card_union_of_disjoint hrt]
    exact card_le_univ _
  let u := fun i => physicalSmallBigJointAverage (physicalMixedCoefficientAction (C i) k V baseline ρ Vs q initial
    (physicalMixedDirtyPhase (C i) k (Ψ i)) (physicalSmallBigJointAverage f))
  have hu (i) : cleanActiveNorm w (u i) ≤
      b i * cost * cleanActiveNorm w f := by
    let ψ := fun a s e => Ψ i a s e / (b i : ℂ)
    have hψ : ∀ a s e, ‖ψ a s e‖ ≤ 1 := fun a s e => norm_div_real_bound_le_one (hb i) (hΨ i a s e)
    have hh := hrow (C i)
      (fun g => repeated_big_prime_pattern_cut_card_le probes r t hp i g) ψ hψ
    have hpdiv : (fun a s e => physicalMixedDirtyPhase (C i) k (Ψ i) a s e / (b i : ℂ)) =
        physicalMixedDirtyPhase (C i) k ψ := by
      funext a s e
      unfold physicalMixedDirtyPhase
      split_ifs <;> simp only [ψ, zero_div]
    have he := physical_mixed_coefficient_phase_normalize (C i) k V baseline ρ Vs q initial
      (physicalMixedDirtyPhase (C i) k (Ψ i)) (physicalSmallBigJointAverage f) (b i)
      (physical_mixed_dirty_phase_norm_le (C i) k (Ψ i) (hb i) (hΨ i))
    rw [hpdiv] at he
    have heq : u i = (b i : ℂ) • physicalSmallBigJointAverage
        (physicalMixedCoefficientAction (C i) k V baseline ρ Vs q initial
          (physicalMixedDirtyPhase (C i) k ψ) (physicalSmallBigJointAverage f)) := by
      dsimp only [u]
      rw [he, physical_small_big_joint_average_smul]
    rw [heq, clean_active_norm_smul _ hw]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb i)]
    convert mul_le_mul_of_nonneg_left hh (hb i) using 1 <;> first | ring | rfl
  have heq : physicalSmallBigJointAverage (physicalMixedPrimePatternAction V baseline ρ Vs q
      probes r t hrt Q h ξ k initial (fun i => physicalMixedDirtyPhase (C i) k (φ i))
      (physicalSmallBigJointAverage f)) = ∑ i, u i := by
    rw [physicalMixedPrimePatternAction, physical_small_big_joint_average_sum]
    apply sum_congr rfl
    intro i _
    congr 2
    funext a s e
    unfold physicalMixedDirtyPhase
    split_ifs <;> first | rfl | simp only [mul_zero]
  calc
    _ = cleanActiveNorm w (∑ i, u i) := by congr 1
    _ ≤ ∑ i, cleanActiveNorm w (u i) := clean_active_norm_sum_le _ hw univ u
    _ ≤ ∑ i, b i * cost * cleanActiveNorm w f := sum_le_sum fun i _ => hu i
    _ = (∑ i, b i) * cost * cleanActiveNorm w f := by rw [sum_mul, sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum hcost) (Real.sqrt_nonneg _)
end Bounty
end
section
open Finset Filter MeasureTheory Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_original_finite_mixed_mellin_reduction {c b q : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hq0 : 0 ≤ q) (hq1 : q < 1) (R : ℝ) (hR : 1 ≤ R) {r : ℕ} (hr : 6 ≤ r) :
    ∃ J : ℕ, ∀ jStar : ℕ, J < jStar → ∀ A D : ℝ,
      ∃ B : ℝ, 1 ≤ B ∧ ∃ K : ℝ, 0 < K ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (E : ℝ) (S : Finset ℕ) (F : ℕ → ℕ → ℂ),
        (∀ u ∈ S, 0 < u ∧ (u : ℝ) ≤ R*exp L) →
        arithmeticProductWindow 1 (exp L) ⊆ S →
        1 ≤ E → log E ≤ (1-b)*L →
        (∀ u, ∀ m ∈ (2*u+1).divisors, ‖F u m‖ ≤ L^A) →
        (∀ u ∈ arithmeticProductWindow 1 (exp L), ∀ m ∈ (2*u+1).divisors,
          ¬(∀ p ∈ m.primeFactors, exp (sqrt L) ≤ (p : ℝ)) → F u m = 0) →
        Integrable (candidateFiniteMixedMellinIntegrand c L q r jStar E B R S F) ∧
        ‖(∑ u ∈ arithmeticProductWindow 1 (exp L),
            (candidateCoefficient c L q r jStar u : ℂ)*∑ m ∈ (2*u+1).divisors, F u m) -
          (∫ ν in {ν : ℝ | ‖ν‖ ≤ L^K},
            candidateFiniteMixedMellinIntegrand c L q r jStar E B R S F ν)‖ ≤ exp L*L^(-D) := by
  obtain ⟨J,hJ⟩ := exists_candidate_original_finite_mellin_reduction hc hb hq0 hq1 R hR hr
  refine ⟨J,fun jStar hj A D => ?_⟩
  obtain ⟨B,hB,K,hK,hbound⟩ := hJ jStar hj A D
  refine ⟨B,hB,K,hK,?_⟩
  filter_upwards [hbound, eventually_candidate_finite_mixed_mellin_eq hc] with L hL heq
  intro E S F hS hSW hE hlogE hF hsupp
  have h := hL E S F hS hSW hE hlogE hF hsupp
  have he : candidateFiniteMellinIntegrand c L q r jStar E B S F =
      candidateFiniteMixedMellinIntegrand c L q r jStar E B R S F :=
    funext (heq q r jStar E B R S F hS)
  rwa [he] at h
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateB0TakenSupport (c L : ℝ) (r jStar : ℕ)
    (take : Fin ((candidateQIndices c L).card*r) → Bool) (X : ℝ) : Finset ℕ :=
  (orderedSlotProductSupport
    (fun slot : CandidateTakenSlot c L r take => candidateQSlotChoices c L r jStar slot.val)).filter
      (fun e : ℕ => X/L^88 ≤ (e : ℝ) ∧ (e : ℝ) ≤ X)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateB0TakenCoefficient (c L : ℝ) (r jStar : ℕ)
    (take : Fin ((candidateQIndices c L).card*r) → Bool)
    (twist : (candidateQIndices c L) × Fin r → ℕ → ℂ) (ν : ℝ) (e : ℕ) : ℂ :=
  candidateTakenComplexCoefficient c L r jStar take twist e*typeIIMellinPhase ν e
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateB0RetainedCoefficient (c L q : ℝ) (r jStar : ℕ)
    (take : Fin ((candidateQIndices c L).card*r) → Bool)
    (twist : (candidateQIndices c L) × Fin r → ℕ → ℂ) (ν : ℝ) (h : ℕ) : ℂ :=
  candidateRetainedComplexCoefficient c L q r jStar take twist h*typeIIMellinPhase ν h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_taken_product_support_pos (c L : ℝ) (r jStar : ℕ)
    (take : Fin ((candidateQIndices c L).card*r) → Bool) {e : ℕ}
    (he : e ∈ orderedSlotProductSupport
      (fun slot : CandidateTakenSlot c L r take => candidateQSlotChoices c L r jStar slot.val)) : 0 < e := by
  classical
  obtain ⟨x,hx,rfl⟩ := mem_image.mp he
  apply Nat.pos_of_ne_zero
  exact prod_ne_zero_iff.mpr (fun slot _ => candidate_Q_slot_nonzero c L r jStar slot.val (x slot).property)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_retained_allocation_support_pos (c L : ℝ) (r jStar : ℕ) (P : Finset ℕ)
    (take : Fin ((candidateQIndices c L).card*r) → Bool) (hP : ∀ p ∈ P, 0 < p) {h : ℕ}
    (hh : h ∈ candidateRetainedAllocationSupport c L r jStar P take) : 0 < h := by
  classical
  obtain ⟨⟨p,n⟩,hpn,rfl⟩ := mem_image.mp hh
  obtain ⟨hp,hn⟩ := mem_product.mp hpn
  apply Nat.mul_pos (hP p hp)
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
  apply Nat.pos_of_ne_zero
  exact prod_ne_zero_iff.mpr (fun slot _ => candidate_Q_slot_nonzero c L r jStar slot.val (x slot).property)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_B0_coefficient_norms (c L q : ℝ) (r jStar : ℕ)
    (take : Fin ((candidateQIndices c L).card*r) → Bool)
    (twist : (candidateQIndices c L) × Fin r → ℕ → ℂ) (ν : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖candidateB0TakenCoefficient c L r jStar take twist ν n‖ =
      ‖candidateTakenComplexCoefficient c L r jStar take twist n‖ ∧
    ‖candidateB0RetainedCoefficient c L q r jStar take twist ν n‖ =
      ‖candidateRetainedComplexCoefficient c L q r jStar take twist n‖ := by
  simp only [candidateB0TakenCoefficient,candidateB0RetainedCoefficient,norm_mul,
    typeII_mellin_phase_norm ν hn,mul_one,and_self]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_retained_box_typeII (c L q : ℝ) (r jStar : ℕ)
    (P M N : Finset ℕ) (take : Fin ((candidateQIndices c L).card*r) → Bool)
    (ξ : ActiveAllocationIndex (candidateAllocationActive c L r jStar) → ℝ)
    (X ν R U V : ℝ) (α β : ℕ → ℂ)
    (hP : ∀ p ∈ P, 0 < p) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hM : ∀ m ∈ M, (m : ℝ) ≤ 2*U) (hN : ∀ n ∈ N, (n : ℝ) ≤ 2*V)
    (hR : 2*U*V ≤ R*Real.exp L)
    (hα : ∀ m, m ∉ M → α m = 0) (hβ : ∀ n, n ∉ N → β n = 0) :
    candidateRetainedAllocationIntegrand c L q r jStar (Real.log X) P take
      (candidateBoxFiniteTest L X (Icc 1 ⌊R*Real.exp L⌋₊)
        (fun u => typeIIMellinPhase ν u*∑ m ∈ (2*u+1).divisors, α m*β ((2*u+1)/m))) ξ =
      candidateAllocationFourierScalar c L r jStar (Real.log X) ξ *
        (∑ e ∈ candidateB0TakenSupport c L r jStar take X, ∑ n ∈ N,
          candidateB0TakenCoefficient c L r jStar take
            (candidateAllocationFourierTwist c L r jStar take ξ) ν e * β n *
          typeIIInnerSum M (candidateRetainedAllocationSupport c L r jStar P take) α
            (candidateB0RetainedCoefficient c L q r jStar take
              (candidateAllocationFourierTwist c L r jStar take ξ) ν) e n) *
      activeAllocationFourierWeight (candidateAllocationRadius r)
        (candidateAllocationActive c L r jStar) take ξ := by
  unfold candidateRetainedAllocationIntegrand candidateB0TakenSupport
    candidateB0TakenCoefficient candidateB0RetainedCoefficient
  apply congrArg (fun z : ℂ =>
    candidateAllocationFourierScalar c L r jStar (Real.log X) ξ * z *
      activeAllocationFourierWeight (candidateAllocationRadius r)
        (candidateAllocationActive c L r jStar) take ξ)
  apply finite_mellin_divisor_typeII_compatible _ M N _ _ _ α β _ L X ν hα hβ
  intro e he hr n hn m hm h hh heq
  exact typeII_equation_coarse_bounds (candidate_taken_product_support_pos c L r jStar take he)
    (candidate_retained_allocation_support_pos c L r jStar P take hP hh)
    hU hV (hM m hm) (hN n hn) hR heq
end Bounty
end
section
open Finset Classical
namespace Bounty
section Ghost
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} [∀ g, Fintype (P g)]
    [∀ g, DecidableEq (P g)] {M : Fin N → ℕ}
    (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
    (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*)
    (Δ D : ∀ k c, A k c → Fin N → ℤ)
    (steps : List (Option (J ⊕ K))) (u : Fin steps.length) (j : J)
    (htag : steps.get u = some (.inl j))
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (history : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) → Option (Sigma P))
    (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps)))
    (μ : ∀ g, P g → ℝ) (q ρ v : ℝ) (V η : Fin N → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_ghost_all_skeletons_stage_le
    (hη : ∀ g, 0 ≤ η g) (hμ : ∀ g p, 0 ≤ μ g p) (hμatom : ∀ g p, μ g p ≤ η g) (hv : 0 < v)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hρ : 0 < ρ)
    (hD : q / ρ ^ 2 + ((1 - q) / ρ) / v ≤ 1) :
    let d := fullMixedCommonSelectedCount M B steps code u
    (∑ sk : CoupledGhostSkeleton M B s, ∑ births : CoupledGhostSamples M B s sk,
      if birthForestStageCondition
        (fullMixedCommonIndexStage M B steps) u.succ
        (fullMixedCommonHistoryWrite n S B A Δ D steps u s
          (fullMixedTaggedOwnerEvent n S B A Δ D steps u (some (.inl j)) htag s
            ((fullPermutationGhostBirthEquiv n S B A Δ D s j).symm ⟨sk, births⟩)) history) code then
        |coupledGhostJointEventWeight
          (fun g => physicalGhostRetention (n g) q ρ)
          (fun g => physicalGhostTermination (n g) q ρ)
          (fun g => physicalGhostBirth (n g) q ρ (V g))
          (fun g => unrestrictedResidueWeight (μ g)) M B s
          ((coupledGhostSkeletonEquiv M B s).symm ⟨sk, births⟩)| *
        productLengthLyapunov v
          (coupledGhostJointEventTarget M B s ((coupledGhostSkeletonEquiv M B s).symm ⟨sk, births⟩))
      else 0) ≤
    (∏ g, ((|(1 - q) * V g / ρ| * η g) * v) ^ d g) *
      (∏ g, Real.exp ((|(1 - q) * V g / ρ| * ∑ p, μ g p) * v)) * productLengthLyapunov v s := by
  dsimp only
  refine le_trans (sum_le_sum fun sk _ =>
    full_mixed_common_ghost_skeleton_stage_le n S B A Δ D steps u j htag s history code sk μ q ρ v V η hη hμ hμatom hv.le) ?_
  have h := coupled_physical_ghost_marked_length_row_le n μ q ρ v V
    (fun g => |(1 - q) * V g / ρ| * η g) hμ
    (fun g => mul_nonneg (abs_nonneg _) (hη g)) hq0 hq1 hρ hv hD M B
    (fullMixedCommonSelectedCount M B steps code u) s
  refine le_trans (le_of_eq ?_) h
  apply sum_congr rfl
  intro sk _
  split_ifs <;> rfl
end Ghost
end Bounty
end
section
open Finset Classical
namespace Bounty
section Edge
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} [∀ g, Fintype (P g)]
    [∀ g, DecidableEq (P g)] {M : Fin N → ℕ}
    (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
    (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*)
    (Δ D : ∀ k c, A k c → Fin N → ℤ)
    (steps : List (Option (J ⊕ K))) (u : Fin steps.length) (k : K)
    (htag : steps.get u = some (.inr k))
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (history : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) → Option (Sigma P))
    (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps)))
    [∀ c, Fintype (A k c)]
    (ω : ∀ c, A k c → ℝ) (μ : ∀ g, P g → ℝ) (ρ v vmin : ℝ) (V η : Fin N → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_edge_all_skeletons_stage_le
    (hη : ∀ g, 0 ≤ η g) (hμ : ∀ g p, 0 ≤ μ g p) (hμatom : ∀ g p, μ g p ≤ η g) (hv : 1 < v)
    (hω : ∀ c a, 0 ≤ ω c a) (hωmass : ∀ c, ∑ a, ω c a ≤ 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hvmin : 0 < vmin) (hV : ∀ g, vmin ≤ V g)
    (hmass : ∀ g, ∑ p, μ g p ≤ 2) (T : ℕ) (ht : ∀ g, (S k g)ᶜ.card ≤ T) :
    let d := fullMixedCommonSelectedCount M B steps code u
    (∑ sk : FullActiveEdgeSkeleton n (S k) B (A k) (Δ k) (D k) s, ∑ fresh : FullActiveEdgeSamples n (S k) B (A k) (Δ k) (D k) s sk,
      if birthForestStageCondition
        (fullMixedCommonIndexStage M B steps) u.succ
        (fullMixedCommonHistoryWrite n S B A Δ D steps u s
          (fullMixedTaggedOwnerEvent n S B A Δ D steps u (some (.inr k)) htag s
            ((fullPermutationEdgeBirthEquiv n S B A Δ D s k).symm ⟨sk, fresh⟩)) history) code then
        |fullActiveEdgeEventWeight n (S k) B (A k) (Δ k) (D k) ω μ ρ V s ((fullActiveEdgeSkeletonEquiv n (S k) B (A k) (Δ k) (D k) s).symm ⟨sk, fresh⟩)| * productLengthLyapunov v (fullActiveEdgeEventTarget n (S k) B (A k) (Δ k) (D k) s ((fullActiveEdgeSkeletonEquiv n (S k) B (A k) (Δ k) (D k) s).symm ⟨sk, fresh⟩))
      else 0) ≤
    (∏ g, η g ^ d g) * productLengthLyapunov v s * unrestrictedEdgeRowBound ρ v vmin T ^ N := by
  dsimp only
  refine le_trans (sum_le_sum fun sk _ =>
    full_mixed_common_edge_skeleton_stage_le n S B A Δ D steps u k htag s history code sk ω μ ρ v V η hη hμ hμatom (zero_lt_one.trans hv).le) ?_
  have h := full_active_edge_marked_length_row_le n (S k) B (A k) (Δ k) (D k) ω
    ρ v vmin V (fun g => ∑ p, μ g p) η hω hωmass hρ0 hρ1 hv hvmin hV
    (fun g => sum_nonneg fun p _ => hμ g p) hmass hη T ht
    (fullMixedCommonSelectedCount M B steps code u) s
  simp only [Fintype.card_fin] at h
  refine le_trans (le_of_eq ?_) h
  apply sum_congr rfl
  intro sk _
  split_ifs <;> rfl
end Edge
end Bounty
end
section
open Finset MeasureTheory Real
namespace Bounty
end Bounty
end
section
open Finset Filter
namespace Bounty
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalSelectedGroupReindex
    {G : Type*} {M J ell n : ℕ} (e : G ≃ Fin M) (P : G → Finset ℕ)
    (C : Fin n → G → Finset (Fin J)) :
    PhysicalGroupSelectedData P ell C ≃
      PhysicalSelectedData (fun h => P (e.symm h)) ell (fun j h => C j (e.symm h)) :=
  Equiv.prodCongr (Equiv.piCongrRight (fun j => physicalAuxGroupReindex e P J (C j)))
    (Equiv.prodCongr (Equiv.piCongrRight (fun _ => physicalMarkGroupReindex e P J ell))
      (Equiv.prodCongr (Equiv.piCongrRight (fun _ => physicalPermutationGroupReindex e J ell))
        (Equiv.piCongrRight (fun _ => physicalPermutationGroupReindex e J ell))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalPrimeReindex {G H : Type*} (e : G ≃ H) (P : G → Finset ℕ) :
    PhysicalPrime (fun h => P (e.symm h)) ≃ PhysicalPrime P :=
  Equiv.sigmaCongrLeft (β := fun g => ↥(P g)) e.symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_inactive_capped_history_reindex
    {I H : Type*} [Fintype I] [Fintype H] [DecidableEq I] [DecidableEq H]
    {R : I → Type*} [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]
    (e : H ≃ I) (a : I → ℕ → Bool) (h : (i : I) → ℕ → R i)
    (η : I → ℕ → ℝ) (β V : I → ℝ) (B n : ℕ) (hB : Fintype.card I ≤ B) :
    ghostPhaseCappedHistory (fun p => a (e p)) (fun p => h (e p))
      (fun p => η (e p)) (fun p => β (e p)) (fun p => V (e p))
      (fun _ => B) (fun _ => B) n =
    ghostPhaseCappedHistory a h η β V (fun _ => B) (fun _ => B) n := by
  have hH : Fintype.card H ≤ B := (Fintype.card_congr e).trans_le hB
  rw [ghost_phase_capped_history_eq_run_product _ _ _ _ _ _ _ (fun _ => hH) (fun _ => hH),
    ghost_phase_capped_history_eq_run_product _ _ _ _ _ _ _ (fun _ => hB) (fun _ => hB)]
  exact e.prod_comp (fun p => ghostPhaseRunHistory (a p) (h p) (η p) (β p) (V p) n)
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_unbalanced_rough_bin_upper_uniform_precision
    (hZ : PrimitiveZeroFreeHalfPlane) {c q γ a v M : ℝ} {r : ℕ}
    (hc : 0 < c) (hr : 0 < r) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hcenter : (11 / 5 : ℝ) * (r : ℝ) * c = 1)
    (hγ : 0 < γ) (ha : 0 < a) (hav : a ≤ v) (hvhalf : v < 1 / 2)
    (hvγ : v < 1 - γ) (hM : 0 ≤ M)
    (hdensity : ∀ α ∈ Set.Icc a v, buchstabDensity γ (1 - α) ≤ M) :
    ∃ J : ℕ, ∀ S : ℝ, 0 ≤ S → ∀ jStar : ℕ, J < jStar → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ L : ℝ in atTop, ∀ (F : Finset (ℕ × ℕ)) (u : ℕ × ℕ → ℕ),
        (∀ w ∈ F, u w ∈ arithmeticProductWindow 1 (Real.exp L) ∧
          w.1 ∈ primeBand (Real.exp (a * L)) (Real.exp (v * L)) ∧ w.1 * w.2 = 2 * u w + 1) →
        (∑ w ∈ F, candidateCoefficient c L q r jStar (u w) * roughTestLogarithmicProxy γ L S w.2) ≤
          (shiftedSieveRatioConstant * M * Real.log (v / a) + ε) *
            candidateCoefficientWindowMass c L q r jStar / L := by
  obtain ⟨J, hJ⟩ := exists_candidate_unbalanced_rough_logarithmic_proxy_upper
    hZ hc hr hq0 hq1 hcenter ha hav hvhalf
  refine ⟨J, ?_⟩
  intro S hS jStar hj ε hε
  let R := shiftedSieveRatioConstant * Real.log (v / a)
  let η := ε / (2 * (|R| + 1))
  have hη : 0 < η ∧ R * η ≤ ε / 2 := half_error_density_slack hε
  filter_upwards [hJ jStar hj (M + η) (by positivity) (ε / 2) (by positivity),
    eventually_cofactor_rough_test_coefficient_upper hγ ha hav hvγ
      (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 33) hS hdensity hη.1,
    eventually_gt_atTop (0 : ℝ)] with L hbound hcoef hL
  intro F u hdata
  have hb := hbound γ S F u hdata (by
    intro w hw
    obtain ⟨huw, hpw, hprod⟩ := hdata w hw
    obtain ⟨hm, hlo, hhi⟩ := arithmetic_window_cofactor_product_bounds hL.le huw hprod
    exact hcoef w.1 w.2 hpw hm hlo hhi)
  have hX : 0 ≤ candidateCoefficientWindowMass c L q r jStar := by
    apply sum_nonneg
    intro n hn
    exact candidate_coefficient_nonneg c L hq0 r jStar n
  apply hb.trans
  apply div_le_div_of_nonneg_right _ hL.le
  apply mul_le_mul_of_nonneg_right _ hX
  dsimp [R] at hη
  nlinarith [hη.2]
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_prime_pair_comparison {G : Type*} [Fintype G] [dG : DecidableEq G]
    (P : G → Finset ℕ) {J ell : ℕ} (probes : G → Finset (Fin J))
    (hprime : ∀ g p, p ∈ P g → p.Prime)
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
    (V : G → ℝ) (hV : ∀ g, 0 < V g)
    (hMass : ∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (r t : Finset G) (hrt : Disjoint r t) (Q : ℕ) (h ξ : ℝ) (hξ : 0 < ξ)
    (i : RepeatedBigPrimePatternIndex (ell := ell) probes r t)
    (aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut probes r t i))
    (a b : ℝ) {w z : ℕ} (hw : 0 < w) (hz : 0 < z)
    {Pmin : ℝ} (hPmin : 0 < Pmin) (hp : ∀ g (p : P g), Pmin ≤ (p.val : ℝ)) :
    let C := repeatedBigPrimePatternCut probes r t i
    let W0 := markedDivisorWeight univ P q V (fun g => ell + (C g).card) (w : ℤ)
    let W1 := markedDivisorWeight univ P q V (fun g => ell + (C g).card) (z : ℤ)
    let H := repeatedBigPrimePatternBound probes r t Q ξ i
    ‖physicalFullPairCorrelation P C V q w z
        (physicalOriginalPrimePairCoefficient P V probes r t hrt Q h ξ i aux a b w z) -
      (W0 : ℂ) * (W1 : ℂ) *
        groupMarkedAverage P (fun g => ell + (C g).card) (w : ℤ) (fun u =>
          groupMarkedAverage P (fun g => ell + (C g).card) (z : ℤ)
            (physicalUnsharedPrimePairCoefficient P V probes r t hrt Q h ξ i aux a b w z u))‖ ≤
      (W0 * W1) *
        ((∑ g, (J - (C g).card : ℕ) *
            (Real.log w / Real.log 2 + Real.log z / Real.log 2 + J) / (V g * Pmin)) *
          (H + H / q ^ (2 * ∑ g : G, (J - (C g).card)))) := by
  cases Subsingleton.elim dG (Classical.typeDecidableEq G)
  dsimp only
  apply physical_whole_pair_comparison P _ hprime hdis V hV hMass hq0 hq1 aux hw hz
    hPmin hp _ _ (repeated_big_prime_pattern_bound_nonneg probes r t Q ξ i)
  · intro L R _
    exact physical_original_prime_pair_coefficient_norm_le P V probes r t hrt Q h ξ i
      aux a b w z hξ L R
  · intro u v
    exact physical_unshared_prime_pair_coefficient_norm_le P V probes r t hrt Q h ξ i
      aux a b w z hξ u.val v.val
  · intro L R hLR hgood
    exact physical_prime_pair_coefficient_eq_of_good_shared P V probes r t hrt Q h ξ i
      aux a b w z hprime hw hz L R hLR hgood
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_no_free_divisor_natAbs {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J : ℕ} (C : G → Finset (Fin J)) (aux : PhysicalAuxLabels P C)
    (n : ℤ) (hn : ∀ p ∈ physicalFreePrimeSet C aux, ¬ (p : ℤ) ∣ n) :
    ∀ p ∈ physicalFreePrimeSet C aux, ¬ (p : ℤ) ∣ (n.natAbs : ℤ) := by
  intro p hp
  simpa only [Int.natCast_dvd, Int.natAbs_natCast] using hn p hp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_marked_pair_aux_restriction_eq_signed {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (C : G → Finset (Fin J)) (aux : PhysicalAuxLabels P C)
    (n k : ℤ) (hn : ∀ p ∈ physicalFreePrimeSet C aux, ¬ (p : ℤ) ∣ n)
    (b : GroupMarkedLists P (fun g => ell + (C g).card) →
      GroupMarkedLists P (fun g => ell + (C g).card) → ℂ) :
    groupMarkedAverage P (fun g => ell + (C g).card) (n.natAbs : ℤ) (fun u =>
      groupMarkedAverage P (fun g => ell + (C g).card)
        ((n + k * (physicalFreeFactor C aux : ℕ)).natAbs : ℤ)
        (fun v => if physicalUnsharedAuxAvoids C aux u ∧ physicalUnsharedAuxAvoids C aux v
          then b u v else 0)) =
    groupMarkedAverage P (fun g => ell + (C g).card) (n.natAbs : ℤ) (fun u =>
      groupMarkedAverage P (fun g => ell + (C g).card)
        ((n + k * (physicalFreeFactor C aux : ℕ)).natAbs : ℤ) (b u)) := by
  have hw := physical_no_free_divisor_natAbs C aux n hn
  have hz := physical_no_free_divisor_natAbs C aux _ (physical_no_free_divisor_shift C aux n k hn)
  unfold groupMarkedAverage
  congr 1
  apply sum_congr rfl
  intro u _
  dsimp only
  congr 1
  apply sum_congr rfl
  intro v _
  exact if_pos ⟨physical_unshared_aux_avoids_of_no_free_divisor C aux _ hw u,
    physical_unshared_aux_avoids_of_no_free_divisor C aux _ hz v⟩
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Coefficient
variable {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
  (P : G → Finset ℕ) (V : G → ℝ) (probes : G → Finset (Fin J))
  (r t : Finset G) (hrt : Disjoint r t) (Q : ℕ) (h ξ : ℝ)
  (i : RepeatedBigPrimePatternIndex (ell := ell) probes r t)
  (aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut probes r t i))
  (a b : ℝ) (w z : ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalFreePrimePairCoefficient
    (u v : GroupMarkedLists P (fun g => ell + (repeatedBigPrimePatternCut probes r t i g).card)) : ℂ :=
  let cut := repeatedBigPrimePatternCut probes r t i
  let kept := fun U : Finset (RepeatedBigFlatIndex G J ell) =>
    primeProductRetainedCells (fun j : U => P j.val.1) (fun j => V j.val.1) h ξ
  (repeatedBigPrimePatternWeight probes r t i *
    physicalUnsharedPrimePatternKernel P V probes r t hrt Q h kept i u v aux) *
    physicalPhase a w * physicalPhase b z * physicalPhase (-(a+b)) (physicalFreeFactor cut aux)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_free_prime_pair_coefficient_norm_le (hξ : 0 < ξ)
    (u v : GroupMarkedLists P (fun g => ell + (repeatedBigPrimePatternCut probes r t i g).card)) :
    ‖physicalFreePrimePairCoefficient P V probes r t hrt Q h ξ i aux a b w z u v‖ ≤
      repeatedBigPrimePatternBound probes r t Q ξ i := by
  exact physical_unshared_prime_three_phase_norm_le P V probes r t hrt Q h ξ hξ
    i u v aux a b (-(a+b)) w z _
end Coefficient
end Bounty
end
section
open Finset Filter
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_free_prime_set_card_le_total {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J : ℕ} (C : G → Finset (Fin J)) (aux : PhysicalAuxLabels P C) :
    (physicalFreePrimeSet C aux).card ≤ J * Fintype.card G := by
  apply (physical_free_prime_set_card C aux).trans
  calc
    _ ≤ ∑ _g : G, J := sum_le_sum (fun g _ =>
      (card_le_card (subset_univ (C g))).trans_eq (by simp))
    _ = _ := by simp [Nat.mul_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_free_reciprocal_bound {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J : ℕ} (C : G → Finset (Fin J)) (aux : PhysicalAuxLabels P C)
    {Pmin : ℝ} (hPmin : 0 < Pmin) (hP : ∀ g (p : P g), Pmin ≤ (p.val : ℝ)) :
    (∑ p ∈ physicalFreePrimeSet C aux, 1/(p : ℝ)) ≤ (J * Fintype.card G : ℕ) / Pmin := by
  apply (finite_reciprocal_sum_le_card_div _ hPmin
    (fun _ hp => physical_free_prime_set_lower C aux hP hp)).trans
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (physical_free_prime_set_card_le_total C aux)) hPmin.le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_physical_free_error_decay {c A : ℝ} (hc : 0 < c) (hA : 0 ≤ A)
    (E D : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ (G : Type) [Fintype G] (J : ℕ) (P : G → Finset ℕ)
      (C : G → Finset (Fin J)) (aux : PhysicalAuxLabels P C) (H : ℝ),
      (J * Fintype.card G : ℕ) ≤ A * Real.log L → 0 ≤ H → H ≤ L^E →
      (∀ g (p : P g), Real.exp (L^c) ≤ (p.val : ℝ)) →
      H * (∑ p ∈ physicalFreePrimeSet C aux, 1/(p : ℝ)) ≤ L^(-D) := by
  filter_upwards [eventually_polynomial_div_exp_power hc A (E+1) D,
    eventually_gt_atTop (0 : ℝ)] with L hdec hL
  intro G _ J P C aux H hcount hH hHL hP
  have hlog : Real.log L ≤ L := (Real.log_le_sub_one_of_pos hL).trans (by linarith)
  have hn : (0 : ℝ) ≤ (J * Fintype.card G : ℕ) := Nat.cast_nonneg _
  calc
    _ ≤ H * ((J * Fintype.card G : ℕ) / Real.exp (L^c)) :=
      mul_le_mul_of_nonneg_left (physical_free_reciprocal_bound C aux (Real.exp_pos _) hP) hH
    _ ≤ L^E * (A * L / Real.exp (L^c)) := by
      apply mul_le_mul hHL
        (div_le_div_of_nonneg_right (hcount.trans (mul_le_mul_of_nonneg_left hlog hA))
          (Real.exp_pos _).le)
        (div_nonneg hn (Real.exp_pos _).le) (Real.rpow_nonneg hL.le _)
    _ = A * L^(E+1) / Real.exp (L^c) := by rw [Real.rpow_add hL, Real.rpow_one]; ring
    _ ≤ _ := hdec
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_free_error_decay {c : ℝ} (hc : 0 < c)
    (J : ℕ) (E D : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ (S : Finset ℕ), S ⊆ candidatePIndices c L →
      ∀ (C : S → Finset (Fin J))
        (aux : PhysicalAuxLabels (fun g : S => candidatePBand (c*L) g.val) C) (H : ℝ),
      0 ≤ H → H ≤ L^E →
      H * (∑ p ∈ physicalFreePrimeSet C aux, 1/(p : ℝ)) ≤ L^(-D) := by
  obtain ⟨v, A, _, hA, hinputs⟩ := exists_candidate_shared_error_inputs hc J
  filter_upwards [hinputs,
    eventually_physical_free_error_decay (c := (1/10 : ℝ)) (by norm_num) hA E D]
      with L hinputs hdec
  intro S hS C aux H hH hHL
  obtain ⟨hcount, hdata⟩ := hinputs S hS
  exact hdec S J _ C aux H (by simpa only [Fintype.card_coe] using hcount) hH hHL
    (fun g p => ((hdata g).2 p.val p.property).2)
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
end Bounty
end
section
open Finset Filter MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_literal_four_factor_integral_decay_log_radius
    {a beta c d Bcoeff A As H E Et aLong : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) (hbeta : beta < 1) (hc : 0 ≤ c) (hd : 0 < d)
    (hBcoeff : 1 ≤ Bcoeff) (hAs0 : 0 ≤ As) (haLong : 0 < aLong)
    (hAs : A+2*E+21 ≤ 2*As) (hH : A+2*E+23 ≤ 2*H) (Tmod Sshift : ℝ) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ Bsave : ℝ, A+B0+2*Et+7 ≤ 2*Bsave →
      ∀ᶠ L : ℝ in atTop, ∀ (s : Finset ℕ), (∀ p ∈ s, Nat.Prime p) →
      ∀ (coeff : s → ℂ) (Y P R : ℝ),
      1 ≤ Y → d*L ≤ Real.log Y → Real.log Y ≤ c*L →
      Real.exp (L^a)/2 ≤ P → P ≤ Real.exp (L^beta) →
      0 ≤ R → R ≤ Y →
      (∀ p ∈ s, P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2*P) →
      (∀ p : s, ‖coeff p‖ ≤ Bcoeff) →
      ∀ (D F : Finset ℕ) (α γ : ℕ → ℂ) (UM UT BM BT : ℝ),
      0 < UM → 1 ≤ UT → 0 ≤ BM → 0 ≤ BT → BM*BT ≤ L^E → BT ≤ L^Et →
      (∀ n ∈ D, ‖α n‖ ≤ BM) → (∀ n ∈ F, ‖γ n‖ ≤ BT) →
      (∀ n ∈ D, UM ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*UM) →
      (∀ n ∈ F, UT ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*UT) →
      ∀ (UQ Alo Blo σ : ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      Real.exp (aLong*L) ≤ UQ → UQ ≤ Alo → Alo ≤ Blo → Blo ≤ 2*UQ →
      (q : ℝ) ≤ L^Tmod → |σ| ≤ L^Sshift →
      R ≤ UQ*UM*UT/2 → Y^(3/5 : ℝ) ≤ UM*UT/2 → Real.log (8*(UQ*UM*UT)) ≤ c*L →
      (∀ u ∈ Set.Icc (-R) R, |u| ≤ L^B0 →
        ‖∑ n ∈ D, α n*harmonicMellinWeight u n‖ ≤ L^(-Bsave)) →
      (∫ u in Set.Icc (-R) R,
        ‖primeReciprocalPolynomial s coeff u *
          (∑ n ∈ roughBand Alo Blo (Real.exp (Real.sqrt L)), harmonicMellinWeight (u+σ) n*χ (n : ZMod q))*
          (∑ n ∈ D, α n*harmonicMellinWeight u n)*
          (∑ n ∈ F, γ n*harmonicMellinWeight u n)‖^2) ≤ L^(-A) := by
  obtain ⟨B0,hB0,hmain⟩ := exists_long_rough_four_factor_integral_decay_log_radius
    (a := a) (beta := beta) (c := c) (d := d) (Bcoeff := Bcoeff)
    (A := A) (As := As) (H := H) (Cmean := 2*E+16) (Cres := 2*E+16)
    (kmean := 1) (kres := 1) (q := 1) (t := Et+1) (aLong := aLong)
    ha ha1 hbeta hc hd hBcoeff hAs0 haLong (by linarith) (by linarith) Tmod Sshift
  refine ⟨B0,hB0,?_⟩
  intro Bsave hsave
  filter_upwards [hmain Bsave (by linarith),
    eventually_finite_pair_five_dyad_data (E := E) hc,
    eventually_finite_triple_five_dyad_data (E := E) hc,
    eventually_ge_atTop (5 : ℝ)] with L hdecay hpair htriple hL
  intro s hs coeff Y P R hY hYlo hYhi hPlo hPhi hR hRY hsp hcoeff
    D F α γ UM UT BM BT hUM hUT hBM hBT hprod hBTpow hα hγ hD hF
    UQ Alo Blo σ q hqInst χ hUQ hQA hAB hBQ hq hσ hmeanScale hresScale hlog hlow
  have hLpos : 0 < L := by linarith
  have hUQ1 : 1 ≤ UQ := (Real.one_le_exp (mul_nonneg haLong.le hLpos.le)).trans hUQ
  have hUQpos : 0 < UQ := zero_lt_one.trans_le hUQ1
  have hUTpos : 0 < UT := zero_lt_one.trans_le hUT
  have hpair1 : 1 ≤ UM*UT/2 := (Real.one_le_rpow hY (by norm_num : (0 : ℝ) ≤ 3/5)).trans hresScale
  have hpairs : UM*UT ≤ UQ*UM*UT := by nlinarith [mul_pos hUM hUTpos]
  have htriple1 : 1 ≤ UQ*UM*UT/2 := by linarith
  have hpairlog : Real.log (8*(UM*UT)) ≤ c*L :=
    (Real.log_le_log (by positivity) (by linarith : 8*(UM*UT) ≤ 8*(UQ*UM*UT))).trans hlog
  let Qs := roughBand Alo Blo (Real.exp (Real.sqrt L))
  let δ : ℕ → ℂ := fun n => χ (n : ZMod q)*(n : ℂ)^((σ : ℂ)*Complex.I)
  have hQs : ∀ n ∈ Qs, UQ ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*UQ := by
    intro n hn
    have hm := mem_Ioc.mp (mem_filter.mp hn).1
    exact ⟨hQA.trans ((Nat.floor_lt (hUQpos.le.trans hQA)).mp hm.1).le,
      ((Nat.le_floor_iff (hUQpos.le.trans (hQA.trans hAB))).mp hm.2).trans hBQ⟩
  have hδ : ∀ n ∈ Qs, ‖δ n‖ ≤ 1 := by
    intro n hn
    have hnpos : 0 < (n : ℝ) := hUQpos.trans_le (hQs n hn).1
    have hphase : ‖(n : ℂ)^((σ : ℂ)*Complex.I)‖ = 1 := by
      rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp, Complex.norm_cpow_eq_rpow_re_of_pos hnpos]
      simp
    dsimp [δ]
    rw [norm_mul,hphase,mul_one]
    exact χ.norm_le_one _
  have hQrep : ∀ u : ℝ,
      (∑ n ∈ Qs, harmonicMellinWeight (u+σ) n*χ (n : ZMod q)) =
        ∑ n ∈ Qs, δ n*harmonicMellinWeight u n := by
    intro u
    apply sum_congr rfl
    intro n hn
    rw [← harmonic_mellin_weight_cpow_shift u σ (hUQpos.trans_le (hQs n hn).1)]
    dsimp [δ]
    ring
  obtain ⟨lom,him,wm,Vm,hmdata,hmrep⟩ := htriple Qs D F δ α γ UQ UM UT 1 BM BT
    hUQpos hUM hUTpos zero_le_one hBM hBT (by simpa only [one_mul] using hprod)
    hδ hα hγ hQs hD hF htriple1 hlog
  obtain ⟨lor,hir,wr,Vr,hrdata,hrrep⟩ := hpair D F α γ UM UT BM BT
    hUM hUTpos hBM hBT hprod hα hγ hD hF hpair1 hpairlog
  have hTbound : ∀ u : ℝ, ‖∑ n ∈ F, γ n*harmonicMellinWeight u n‖ ≤ L^(Et+1) := by
    intro u
    have hh := finite_dyadic_mellin_bounded_norm F γ u UT BT hUT hBT hF hγ
    simp only [mul_comm (harmonicMellinWeight u _) (γ _)] at hh
    calc
      _ ≤ 2*BT := hh
      _ ≤ L*L^Et := mul_le_mul (by linarith) hBTpow hBT hLpos.le
      _ = _ := by rw [Real.rpow_add hLpos,Real.rpow_one]; ring
  apply hdecay s hs coeff Y P R hY hYlo hYhi hPlo hPhi hR hRY hsp hcoeff
    (fun u => ∑ n ∈ Qs, harmonicMellinWeight (u+σ) n*χ (n : ZMod q))
    (fun u => ∑ n ∈ D, α n*harmonicMellinWeight u n)
    (fun u => ∑ n ∈ F, γ n*harmonicMellinWeight u n)
    (by unfold harmonicMellinWeight; fun_prop) (by unfold harmonicMellinWeight; fun_prop)
    UQ Alo Blo σ q χ hUQ hQA hAB hBQ hq hσ (fun _ => rfl)
    (fun u _ => by
      simpa only [Real.rpow_one] using
        (roughBand_mellin_global_norm UQ Alo Blo (Real.exp (Real.sqrt L)) (u+σ)
          hUQ1 hQA hAB hBQ q χ).trans (by linarith : 2 ≤ L))
    (fun u _ => hTbound u) hlow
    5 5 lom him lor hir wm wr Vm Vr
    (by simpa only [Nat.cast_ofNat, Real.rpow_one] using hL) (by simpa only [Nat.cast_ofNat, Real.rpow_one] using hL)
  · intro j
    exact ⟨(hmdata j).2.1,hmeanScale.trans (hmdata j).1,(hmdata j).2.2⟩
  · intro j
    exact ⟨hresScale.trans (hrdata j).1,(hrdata j).2.2.2⟩
  · intro u
    rw [hQrep]
    exact hmrep u
  · exact hrrep
end Bounty
end
section
open Finset
namespace Bounty
section Energy
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ g, ∀ p : ↥(P g), NeZero p.val]
  (C : Fin n → Fin N → Finset (Fin J)) (k : Fin n → ℤ)
  (β : (g : Fin N) → ↥(P g) → ℝ) (V : Fin N → ℝ) (ρ : ℝ) (hV : ∀ g, V g ≠ 0)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (retention : Fin (n + 1) → ℝ) (cut : ℕ → Fin N → Finset (Fin J))
  (S : Finset (PhysicalSelectedData P ell C)) (w : PhysicalSelectedData P ell C → ℂ)
end Energy
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable abbrev physicalLabeledPathFintype {I : Type*}
    {N J ell n : ℕ} {P : Fin N → Finset ℕ}
    (patterns : Finset I) (C : I → Fin N → Finset (Fin J)) :
    Fintype (Fin n → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell) := by
  classical
  letI : Fintype (PhysicalEdgeLabels P J ell patterns C) := inferInstance
  letI : Fintype (PhysicalMarkLists P J ell) := inferInstance
  exact inferInstance
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable abbrev physicalSelectedDataFintype {N J ell n : ℕ}
    {P : Fin N → Finset ℕ} (C : Fin n → Fin N → Finset (Fin J)) :
    Fintype (PhysicalSelectedData P ell C) := by
  classical
  letI : Fintype (PhysicalMarkLists P J ell) := inferInstance
  letI : Fintype (PhysicalPermutations (Fin N) J ell) := inferInstance
  letI : ∀ j, Fintype (PhysicalAuxLabels P (C j)) := fun _ => inferInstance
  exact inferInstance
section Packing
variable {I R : Type*} [AddCommMonoid R] {N J ell n : ℕ} {P : Fin N → Finset ℕ}
    (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
end Packing
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Coherence
variable {I : Type*} {N J ell n : ℕ} {P : Fin N → Finset ℕ}
  {patterns : Finset I} (C : I → Fin N → Finset (Fin J)) (k : ℕ → I → ℤ)
  (L : PhysicalMarkLists P J ell)
  (p : Fin (n + 1) → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalPathSelectedOffset : Fin (n + 2) → ℤ :=
  fun j => physicalBareOffset C k (finitePathLabels p) (finitePathMarks L p) (n + 1) j.val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalPathSelectedMultiplier (j : Fin (n + 1)) : ℤ :=
  k (n - j.val) (p j).1.2.2.1.val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_path_selected_offset_zero : physicalPathSelectedOffset C k L p 0 = 0 := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_path_selected_offset_step (j : Fin (n + 1)) :
    physicalPathSelectedOffset C k L p j.succ =
      physicalPathSelectedOffset C k L p j.castSucc + physicalPathSelectedMultiplier C k p j *
        (physicalD (C ((physicalPathSelectedEquiv patterns C (L, p)).1 j).val)
          (physicalPermuteLabels ((physicalPathSelectedEquiv patterns C (L, p)).2.2.2.1 j)
            ((physicalPathSelectedEquiv patterns C (L, p)).2.2.1 j.castSucc))
          ((physicalPathSelectedEquiv patterns C (L, p)).2.1 j) : ℤ) := by
  rw [physical_path_selected_marks_eq_finite_path]
  simp only [physicalPathSelectedOffset, Fin.val_succ, Fin.val_castSucc]
  rw [physicalBareOffset]
  have ha : finitePathLabels p j.val = (p j).1 := by
    simp only [finitePathLabels, dif_pos j.isLt]
  rw [ha]
  simp only [physicalBareStep, Nat.add_sub_cancel, physicalPathSelectedMultiplier,
    physical_path_selected_patterns, physical_path_selected_sigma, physical_path_selected_aux]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_path_selected_marks_of_compatible
    (r : PhysicalResidues P) (hr : physicalFinitePathResidueCompatible C k n r L p) :
    ∀ j : Fin (n + 2), ∀ a ∈ physicalMarkedPrimes ((physicalPathSelectedEquiv patterns C (L, p)).2.2.1 j),
      r a = -(physicalPathSelectedOffset C k L p j : ZMod a.2.val) := by
  rw [physical_path_selected_marks_eq_finite_path]
  exact (physical_finite_path_residue_compatible_iff C k n r L p).mp hr
end Coherence
end Bounty
end
section
open Finset
namespace Bounty
section Scalar
variable {I : Type*} {N J ell r : ℕ} {P : Fin N → Finset ℕ}
    (V : Fin N → ℝ) (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
    (ζ : ℕ → I → ℝ)
    (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (pattern : Fin (r + 1) → patterns)
    (d : PhysicalSelectedData P ell (fun j => C (pattern j).val))
end Scalar
end Bounty
end
section
open scoped Classical
namespace Bounty
section Fine
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def PhysicalFineHistoryCoherent
    (o : ℕ → PhysicalMarkObservation P ell C)
    (t : ℕ → PhysicalBoundedMarkState P J ell B) : Prop :=
  (∀ j : Fin (n + 1), o (4 * j.val) = .inr none) ∧
  (∀ j : Fin n, ∃ σ : PhysicalPermutations (Fin N) J ell,
    o (4 * j.val + 1) = .inl σ ∧
    (t (4 * j.val + 1)).1 = physicalPermuteLabels σ (t (4 * j.val)).1) ∧
  (∀ j : Fin n, ∃ a : PhysicalAuxLabels P (C j), o (4 * j.val + 2) = .inr (some ⟨j, a⟩)) ∧
  (∀ j : Fin n, ∃ κ : PhysicalPermutations (Fin N) J ell,
    o (4 * j.val + 3) = .inl κ ∧
    (t (4 * j.val + 4)).1 = physicalPermuteLabels κ (t (4 * j.val + 2)).1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_coherent_fine_history_has_selection
    (o : ℕ → PhysicalMarkObservation P ell C)
    (t : ℕ → PhysicalBoundedMarkState P J ell B)
    (h : PhysicalFineHistoryCoherent C o t) :
    ∃! d : PhysicalSelectedData P ell C, physicalSelectedDataTest C d o t := by
  classical
  obtain ⟨h0, h1, h2, h3⟩ := h
  choose σ hσ hσmark using h1
  choose a ha using h2
  choose κ hκ hκmark using h3
  let L : Fin (n + 1) → PhysicalMarkLists P J ell := fun j => (t (4 * j.val)).1
  let d : PhysicalSelectedData P ell C := (a, L, σ, fun j => physicalInversePermutations (κ j))
  have hd : physicalSelectedDataTest C d o t := by
    apply (physical_selected_data_test_iff_four C d o t).mpr
    refine ⟨fun j => ⟨h0 j, rfl⟩, hσ, ?_, ?_⟩
    · intro j
      refine ⟨ha j, ?_⟩
      change (t (4 * j.val + 2)).1 =
        physicalPermuteLabels (physicalInversePermutations (κ j)) (t (4 * (j.val + 1))).1
      rw [show 4 * (j.val + 1) = 4 * j.val + 4 by omega, hκmark j]
      exact (physical_permute_inverse (κ j) _).symm
    · intro j
      change o (4 * j.val + 3) = .inl (physicalInversePermutations (physicalInversePermutations (κ j)))
      have hi : physicalInversePermutations (physicalInversePermutations (κ j)) = κ j := by
        funext g
        exact Equiv.symm_symm _
      rw [hi]
      exact hκ j
  exact ⟨d, hd, fun e he => physical_selected_data_unique C o t he hd⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_coherent_selected_source_marks
    (o : ℕ → PhysicalMarkObservation P ell C)
    (t : ℕ → PhysicalBoundedMarkState P J ell B)
    (h : PhysicalFineHistoryCoherent C o t)
    (d : PhysicalSelectedData P ell C) (hd : physicalSelectedDataTest C d o t)
    (j : Fin n) :
    physicalPermuteLabels (d.2.2.1 j) (d.2.1 j.castSucc) = (t (4 * j.val + 1)).1 := by
  obtain ⟨h0, h1, _, _⟩ := (physical_selected_data_test_iff_four C d o t).mp hd
  obtain ⟨σ, ho, hm⟩ := h.2.1 j
  have he : σ = d.2.2.1 j := Sum.inl.inj (ho.symm.trans (h1 j))
  rw [← he, ← (h0 j.castSucc).2]
  exact hm.symm
end Fine
end Bounty
end
section
open Finset Filter
open scoped Topology
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_pair_mass_bound {c q θ Barea : ℝ} {r : ℕ}
    (hc : 0 < c) (hr : 0 < r) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hcenter : (11/5 : ℝ)*(r : ℝ)*c = 1) (hθ : 0 < θ) (hBarea : 0 < Barea)
    (J : ℕ) (hcut : θ < 2*c/(2 : ℝ)^J)
    (hsize : (12/5 : ℝ)*(r : ℝ)*c/(2 : ℝ)^J ≤ 1/25) (hθsmall : 10*θ ≤ 1/20) :
    ∃ C : ℝ, 0 < C ∧ ∃ J0 : ℕ, J ≤ J0 ∧ ∀ D : ℝ,
      ∀ᶠ L : ℝ in atTop, ∀ jStar : ℕ, J0 < jStar →
      ∀ (a b s t : ℕ) (W : ℝ) (S : Finset (ℕ × ℕ)) (u : ℕ × ℕ → ℕ),
        a ≤ b → s ≤ t → 0 ≤ W → W ≤ Real.exp (θ*L) →
        (b : ℝ)-a ≤ Real.exp ((27/50 : ℝ)*L) →
        (t : ℝ)-s ≤ Real.exp ((27/50 : ℝ)*L) →
        ((b : ℝ)-a)*((t : ℝ)-s) ≤ Barea*Real.exp L →
        (∀ v ∈ S, v.1*v.2 = 2*u v+1) →
        (∀ v ∈ S, v.1 ∈ Ioc a b ∧ v.2 ∈ Ioc s t) →
        (∀ v ∈ S, ∀ p ∈ primeBand 0 W, ¬p ∣ v.1*v.2) →
        (∑ v ∈ S, candidateCoefficient c L q r jStar (u v)) ≤
          C*candidateCoefficientWindowMass c L q r jStar *
            (∏ p ∈ primeBand 0 W, (1-1/(p : ℝ)))^2 +
          candidateCoefficientWindowMass c L q r jStar * L^(-D) := by
  obtain ⟨K, hK, hpair⟩ := exists_candidate_pair_sieve_bound
  obtain ⟨Cm, hCm, J0, hJJ0, hnorm⟩ := exists_candidate_micro_mass_normalization hc hr hq0 hq1 hcenter J
  refine ⟨K*Barea*Cm/θ, by positivity, J0, hJJ0, ?_⟩
  intro D
  filter_upwards [hpair c q θ hc hq0 hq1.le hθ r J hcut hsize, hnorm,
    eventually_pair_lattice_profile_small (3*Cm) D, eventually_gt_atTop (0 : ℝ)]
    with L hp hm he hL
  intro jStar hj a b s t W S u hab hst hW hWz hx hy harea hv hrect hrough
  have hjJ : J ≤ jStar := hJJ0.trans (Nat.le_of_lt hj)
  have hXA : 0 ≤ candidateCoefficientWindowMass c L q r jStar :=
    sum_nonneg (fun n _ => candidate_coefficient_nonneg c L hq0 r jStar n)
  have hVz : 0 ≤ ∏ p ∈ primeBand 0 (Real.exp (θ*L)), (1-1/(p : ℝ)) := by
    apply prod_nonneg
    intro p hpm
    exact (avoidance_factor_bounds ((mem_filter.mp hpm).2).two_le).1.le
  have hmain := pair_main_term_normalization hL hθ hK.le hBarea.le hCm.le
    (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hab)) (sub_nonneg.mpr (Nat.cast_le.mpr hst)))
    hVz hXA harea (full_prime_avoidance_exp_upper (mul_pos hθ hL)) (hm jStar hj).1
    (V := ∏ p ∈ primeBand 0 W, (1-1/(p : ℝ)))
  have herr := pair_error_term_normalization hL hCm.le
    (candidate_micro_Q_harmonic_nonneg c L r jStar J) hXA
    (pair_lattice_error_scale hL.le hθsmall hx hy) (hm jStar hj).2 he
  refine (hp jStar hjJ a b s t W S u hab hst hW hWz hv hrect hrough).trans ?_
  convert add_le_add hmain herr using 1; ring
end Bounty
end
section
open scoped Classical
namespace Bounty
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section ResiduePath
variable {N J ell n : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J)) (aux : ∀ j, PhysicalAuxLabels P (C j))
  (k : Fin n → ℤ) (L : Fin (n + 1) → PhysicalMarkLists P J ell)
  (a : Fin (n + 1) → ℤ) (σ τ : Fin n → PhysicalPermutations (Fin N) J ell)
  (hstep : ∀ j : Fin n, a j.succ = a j.castSucc +
    k j * (physicalD (C j) (physicalPermuteLabels (σ j) (L j.castSucc)) (aux j) : ℤ))
  (hP : ∀ g p, p ∈ P g → Nat.Prime p)
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
  (hk : ∀ j : Fin n, ∀ g s, ¬ ((L j.castSucc g s).val : ℤ) ∣ k j)
  (β : (g : Fin N) → ↥(P g) → ℝ)
  (V : Fin N → ℝ) (ρ : ℝ) (hV : ∀ g, V g ≠ 0) (B : ℕ)
variable
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (retention : Fin (n + 1) → ℝ)
variable [∀ g, ∀ p : ↥(P g), NeZero p.val]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hstep hP hdis hk in
theorem physical_selected_fine_normalization_unrestricted (hρ : ρ ≠ 0) :
    ((∏ g, ∏ s : PhysicalSlots J ell, β g (L 0 g s) / V g : ℝ) : ℂ) *
      finiteRowComposition (S := fun _ => PhysicalBoundedMarkState P J ell B)
        (physicalSelectedFineRow (B := B) C aux L σ τ k β V ρ hV ω retention)
        (4 * n + 1) physicalEmptyMemoryTerminal (physicalInitialMarkState B (L 0)) =
    (if ∀ j : Fin n, physicalListAdmissible (C j) (aux j)
        (physicalPermuteLabels (σ j) (L j.castSucc))
        (physicalPermuteLabels (τ j) (L j.succ)) then (1 : ℂ) else 0) *
    (∏ i ∈ range (2 * n + 1), physicalSelectedCoarseScalar C aux L σ ω i) *
      (ghostPhaseCappedHistory
        (fun p : PhysicalPrime P => fun j =>
          globalBirthFiniteActivity (physicalGroupBareFiniteActivity L p.1) j p.2)
        (fun p => physicalResidueAbsoluteHit a p.1 p.2)
        (fun _ j => 1 - retention (globalBirthFiniteIndex n j))
        (fun p => β p.1 p.2) (fun p => V p.1)
        (fun _ => B) (fun _ => B) n : ℂ) := by
  by_cases hlist : ∀ j : Fin n, physicalListAdmissible (C j) (aux j)
    (physicalPermuteLabels (σ j) (L j.castSucc))
    (physicalPermuteLabels (τ j) (L j.succ))
  · simp only [if_pos hlist, one_mul]
    exact (by
      by_cases hc : ∀ j : Fin n, ∀ g s t,
        ((physicalPermuteLabels (σ j) (L j.castSucc)) g s).val =
          ((physicalPermuteLabels (τ j) (L j.succ)) g t).val →
        (((physicalPermuteLabels (σ j) (L j.castSucc)) g s).val : ℤ) ∣
          k j * (physicalD (C j) (physicalPermuteLabels (σ j) (L j.castSucc)) (aux j) : ℤ)
      · exact physical_selected_fine_adjacent_normalization C aux k L a σ τ hstep hc
          hlist hP hdis hk β V ρ hV B ω retention hρ
      · rw [physical_selected_fine_history_zero_of_bad C aux k L σ τ β V ρ hV ω retention
          hlist hP hdis hk hc physicalEmptyMemoryTerminal,
          physical_capped_history_zero_of_bad C aux k L a σ τ hstep hc]
        simp only [Complex.ofReal_zero, mul_zero]
    )
  · rw [if_neg hlist, zero_mul, zero_mul,
      physical_selected_fine_history_zero_of_nonadmissible C aux k L σ τ β V ρ hV ω retention
        hlist physicalEmptyMemoryTerminal, mul_zero]
end ResiduePath
end Bounty
end
section
open Finset Filter
open scoped Classical
namespace Bounty
end Bounty
end
section
open Finset Classical
namespace Bounty
section Owner
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} [∀ g, Fintype (P g)]
    [∀ g, DecidableEq (P g)] {M : Fin N → ℕ}
    (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
    (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*) [∀ k c, Fintype (A k c)]
    (Δ D : ∀ k c, A k c → Fin N → ℤ) (ω : ∀ k c, A k c → ℝ)
    (μ : ∀ g, P g → ℝ) (q : J → ℝ) (ρ v vmin : ℝ) (V η : Fin N → ℝ) (β : ℝ)
    (steps : List (Option (J ⊕ K)))
    (code : BirthForestCode (Fintype.card (FullMixedBirthAddress S B steps)))
end Owner
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section
variable {S G : Type} [Fintype S] [Fintype G] [DecidableEq G]
  {Ps : S → Finset ℕ} {P : G → Finset ℕ} {J ell B : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_prime_clean_action_eq_gated
    (V : G → ℝ) (b : ∀ g, P g → ℝ) (ρ : ℝ) (Vs : S → ℝ) (q : ℝ)
    (probes : G → Finset (Fin J)) (r t : Finset G) (hrt : Disjoint r t)
    (Q : ℕ) (h ξ ζ θ : ℝ) (k : ℤ) (initial : ∀ g, Finset (P g))
    (sourceGate targetGate f : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B) → ℂ) :
    let C := repeatedBigPrimePatternCut (ell := ell) probes r t
    let kept := fun U : Finset (RepeatedBigFlatIndex G J ell) => primeProductRetainedCells
      (fun j : U => P j.val.1) (fun j => V j.val.1) h ξ
    let K := repeatedBigPrimePatternKernel P V probes r t hrt Q h kept
    physicalMixedPrimePatternAction V b ρ Vs q probes r t hrt Q h ξ k initial
      (fun i => physicalMixedCleanPhase (C i) k
        (physicalMixedFullResidualPhase (C i) ζ θ k sourceGate targetGate)) f =
    physicalMixedGatedCleanPatternAction initial V b C ζ θ ρ k
      (fun i a b c => repeatedBigPrimePatternWeight probes r t i * K i a b c)
      Vs q sourceGate targetGate f := by
  intro C kept K
  funext s
  unfold physicalMixedPrimePatternAction physicalMixedGatedCleanPatternAction
  simp only [Finset.sum_apply]
  apply sum_congr rfl
  intro i _
  rw [← physical_mixed_clean_coefficient_action_eq_gated]
  congr 1
  funext a y e
  dsimp only [C, K, kept]
  unfold physicalMixedCleanPhase
  split_ifs <;> simp_all
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_prime_projected_clean_dirty [DecidableEq S]
    (V : G → ℝ) (b : ∀ g, P g → ℝ) (ρ : ℝ) (Vs : S → ℝ) (q : ℝ)
    (probes : G → Finset (Fin J)) (r t : Finset G) (hrt : Disjoint r t)
    (Q : ℕ) (h ξ ζ θ : ℝ) (k : ℤ) (initial : ∀ g, Finset (P g))
    (sourceGate targetGate f : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B) → ℂ) :
    let C := repeatedBigPrimePatternCut (ell := ell) probes r t
    let kept := fun U : Finset (RepeatedBigFlatIndex G J ell) => primeProductRetainedCells
      (fun j : U => P j.val.1) (fun j => V j.val.1) h ξ
    let K := repeatedBigPrimePatternKernel P V probes r t hrt Q h kept
    physicalSmallBigJointAverage (physicalMixedPrimePatternAction V b ρ Vs q probes r t hrt Q h ξ k initial
      (fun i => physicalMixedFullResidualPhase (C i) ζ θ k sourceGate targetGate)
      (physicalSmallBigJointAverage f)) =
    physicalSmallBigJointAverage (physicalMixedGatedCleanPatternAction initial V b C ζ θ ρ k
      (fun i a b c => repeatedBigPrimePatternWeight probes r t i * K i a b c)
      Vs q sourceGate targetGate (physicalSmallBigJointAverage f)) +
    physicalSmallBigJointAverage (physicalMixedPrimePatternAction V b ρ Vs q probes r t hrt Q h ξ k initial
      (fun i => physicalMixedDirtyPhase (C i) k
        (physicalMixedFullResidualPhase (C i) ζ θ k sourceGate targetGate))
      (physicalSmallBigJointAverage f)) := by
  intro C kept K
  rw [physical_mixed_prime_family_clean_dirty, physical_small_big_joint_average_add,
    physical_mixed_prime_clean_action_eq_gated]
end
end Bounty
end
section
open Finset Filter
open scoped Classical Topology
namespace Bounty
end Bounty
end
section
open Finset Classical
namespace Bounty
section
variable {S G : Type} [Fintype S] [Fintype G] [DecidableEq G]
  {Ps : S → Finset ℕ} {P : G → Finset ℕ} {J ell B : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [DecidableEq G] in
theorem physical_mixed_full_residual_phase_norm_le
    (C : G → Finset (Fin J)) (ζ θ : ℝ) (k : ℤ)
    (sourceGate targetGate : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B) → ℂ)
    (hs : ∀ s, ‖sourceGate s‖ ≤ 1) (ht : ∀ s, ‖targetGate s‖ ≤ 1)
    (a : PhysicalAuxLabels P C)
    (s : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B))
    (e : PhysicalMixedCoefficientEvent C k a s) :
    ‖physicalMixedFullResidualPhase C ζ θ k sourceGate targetGate a s e‖ ≤ 1 := by
  unfold physicalMixedFullResidualPhase
  dsimp only
  split_ifs
  · have hc : ‖(starRingEnd ℂ) (sourceGate s)‖ ≤ 1 := by
      change ‖star (sourceGate s)‖ ≤ 1
      simpa only [norm_star] using hs s
    simpa only [norm_mul, physical_phase_norm, physicalReturnPhase_norm, mul_one] using
      mul_le_mul hc (ht (physicalMixedCoefficientTarget C k a s e)) (norm_nonneg _) zero_le_one
  · simp only [norm_zero, zero_le_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMixedResidualObservable
    (C : G → Finset (Fin J)) (ζ θ : ℝ) (k : ℤ)
    (sourceGate targetGate : PhysicalBareResidueState Ps J ell → (∀ g, Fin (J + ell) → P g) → ℂ)
    (a : PhysicalAuxLabels P C)
    (s t : PhysicalBareResidueState Ps J ell)
    (x y : ∀ g, Fin (J + ell) → P g)
    (_draw : ∀ g, EdgeDrawObservation (P g) (physicalFullSharedIndices (ell := ell) (C g))ᶜ.card) : ℂ :=
  let source := fun g j => x g ((physicalFullSlotIndex (C g)).symm j)
  let target := fun g j => y g ((physicalFullSlotIndex (C g)).symm j)
  let d := physicalSharedPrefix s.2
  let cp := fun g => (activeTupleSplit (physicalFullSharedIndices (ell := ell) (C g)) (x g)).1
  if repeatedBigAuxAvoids C a source ∧ repeatedBigAuxAvoids C a target then
    (starRingEnd ℂ) (sourceGate s x) *
      physicalPhase ζ (physicalMixedSharedD C d cp a) *
      physicalReturnPhase θ (physicalMixedBigStep C k cp a * (physicalSharedProduct d : ℕ)) *
      targetGate t y
  else 0
variable [∀ g (p : P g), NeZero p.val]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [DecidableEq G] [∀ g (p : P g), NeZero p.val] in
theorem physical_mixed_full_residual_eq_observable
    (C : G → Finset (Fin J)) (ζ θ : ℝ) (k : ℤ)
    (sourceGate targetGate : PhysicalBareResidueState Ps J ell → (∀ g, Fin (J + ell) → P g) → ℂ)
    (a : PhysicalAuxLabels P C)
    (s : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B))
    (e : PhysicalMixedCoefficientEvent C k a s) :
    physicalMixedFullResidualPhase C ζ θ k
      (fun z => sourceGate z.1 (fun g => (z.2 g).1))
      (fun z => targetGate z.1 (fun g => (z.2 g).1)) a s e =
      physicalMixedCoefficientObservablePhase C k a
        (physicalMixedResidualObservable C ζ θ k sourceGate targetGate a) s e := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [DecidableEq G] in
theorem physical_mixed_concrete_residual_reindex
    (C : G → Finset (Fin J)) (ζ θ : ℝ) (k : ℤ) (Fs : ∀ g, Finset (Ps g))
    (a : PhysicalAuxLabels P C)
    (s : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B))
    (τ : ∀ g, Equiv.Perm (Fin (s.2 g).2.1.val)) (e : PhysicalMixedCoefficientEvent C k a s) :
    physicalMixedFullResidualPhase C ζ θ k cleanMixedSourceGate (cleanMixedTargetGate Fs) a
      (s.1, productMemoryReindex s.2 τ) (physicalMixedCoefficientReindex C k a s τ e) =
      physicalMixedFullResidualPhase C ζ θ k cleanMixedSourceGate (cleanMixedTargetGate Fs) a s e := by
  let gs := fun (_ : PhysicalBareResidueState Ps J ell) (x : ∀ g, Fin (J + ell) → P g) =>
    (if ∀ g, Function.Injective (x g) then (1 : ℂ) else 0)
  let gt := fun (t : PhysicalBareResidueState Ps J ell) (y : ∀ g, Fin (J + ell) → P g) =>
    (if (∀ g, Function.Injective (y g)) ∧ (∀ g (j : Fin ell), t.2 g (Sum.inr j) ∉ Fs g)
      then (1 : ℂ) else 0)
  have hs : (cleanMixedSourceGate : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B) → ℂ) =
      fun z => gs z.1 (fun g => (z.2 g).1) := by
    funext z
    simp only [cleanMixedSourceGate, CleanMixedBigActiveInjective, gs]
    split_ifs with h
    · exact if_pos h
    · exact if_neg h
  have ht : (cleanMixedTargetGate Fs : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B) → ℂ) =
      fun z => gt z.1 (fun g => (z.2 g).1) := by
    funext z
    simp only [cleanMixedTargetGate, CleanMixedBigActiveInjective, gt]
    split_ifs with h
    · exact if_pos h
    · exact if_neg h
  rw [hs, ht]
  rw [physical_mixed_full_residual_eq_observable, physical_mixed_full_residual_eq_observable]
  exact physical_mixed_coefficient_observable_reindex C k a
    (physicalMixedResidualObservable C ζ θ k gs gt a) s τ e
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [DecidableEq G] [∀ g (p : P g), NeZero p.val] in
theorem physical_mixed_concrete_residual_norm_le
    (C : G → Finset (Fin J)) (ζ θ : ℝ) (k : ℤ) (Fs : ∀ g, Finset (Ps g))
    (a : PhysicalAuxLabels P C)
    (s : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B))
    (e : PhysicalMixedCoefficientEvent C k a s) :
    ‖physicalMixedFullResidualPhase C ζ θ k cleanMixedSourceGate (cleanMixedTargetGate Fs) a s e‖ ≤ 1 :=
  physical_mixed_full_residual_phase_norm_le C ζ θ k _ _ clean_mixed_source_gate_norm_le
    (clean_mixed_target_gate_norm_le Fs) a s e
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [DecidableEq G] [∀ g (p : P g), NeZero p.val] in
theorem physical_mixed_concrete_residual_mul_norm_le
    (C : G → Finset (Fin J)) (ζ θ : ℝ) (k : ℤ) (Fs : ∀ g, Finset (Ps g))
    (a : PhysicalAuxLabels P C)
    (s : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B))
    (e : PhysicalMixedCoefficientEvent C k a s) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖physicalMixedFullResidualPhase C ζ θ k cleanMixedSourceGate (cleanMixedTargetGate Fs) a s e * z‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_mul (physical_mixed_concrete_residual_norm_le C ζ θ k Fs a s e) hz
    (norm_nonneg z) zero_le_one).trans_eq (one_mul 1)
variable [DecidableEq S]
end
end Bounty
end
section
open Finset MeasureTheory Filter
open scoped ComplexConjugate
namespace Bounty
end Bounty
end
section
open Finset
open scoped ComplexConjugate
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_cross_character_amplitude_norm_le {d : ℕ}
    (χ : DirichletCharacter ℂ d) (α aH : ℕ → ℂ) (y : TypeIIShiftIndex) :
    ‖typeIICrossCharacterAmplitude χ α aH y‖ ≤
      ‖α y.2.1.1 * aH y.2.2.2‖ * ‖α y.2.2.1 * aH y.2.1.2‖ := by
  unfold typeIICrossCharacterAmplitude
  simp only [norm_mul, Complex.norm_conj]
  calc
    _ ≤ (‖α y.2.1.1‖ * ‖α y.2.2.1‖ * ‖aH y.2.1.2‖ * ‖aH y.2.2.2‖) * 1 * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (χ.norm_le_one _) (by positivity))
        (χ.norm_le_one _) (norm_nonneg _) (by positivity)
    _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem factorization_absolute_mass_product_eq_cross_sum
    (M H : Finset ℕ) (α aH : ℕ → ℂ) (z w : ℕ) :
    factorizationAbsoluteMass M H α aH z * factorizationAbsoluteMass M H α aH w =
      ∑ m ∈ M, ∑ h' ∈ H, ∑ m' ∈ M, ∑ h ∈ H,
        if m'*h=z ∧ m*h'=w then ‖α m * aH h'‖ * ‖α m' * aH h‖ else 0 := by
  classical
  rw [mul_comm (factorizationAbsoluteMass M H α aH z)]
  simp only [factorizationAbsoluteMass, sum_filter, sum_product]
  simp_rw [sum_mul]
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro h' hh'
  apply sum_congr rfl
  intro m' hm'
  apply sum_congr rfl
  intro h hh
  by_cases hz : m'*h=z <;> by_cases hw : m*h'=w <;>
    simp only [hz, hw, and_self, and_true, and_false, if_true, if_false,
      mul_zero, zero_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_cross_character_absolute_mass_le
    (M H Zs : Finset ℕ) (k : ℤ) (Z : ℝ) (ψ : ℝ → ℝ) (α aH : ℕ → ℂ)
    (χ : DirichletCharacter ℂ (2*k.natAbs))
    (hM : ∀ m ∈ M, 0 < m) (hk : k ≠ 0)
    (hψ : ∀ z ∈ Zs, |ψ ((z:ℝ)/Z)| ≤ 1)
    (hpos : ∀ z ∈ Zs, 0 < z ∧ 0 < (z:ℤ)+k) :
    (∑ y ∈ typeIICrossSlice M H Zs k,
      ‖(ψ ((y.1.2:ℝ)/Z) : ℂ) * typeIICrossCharacterAmplitude χ α aH y‖) ≤
      ∑ z ∈ Zs, factorizationAbsoluteMass M H α aH z *
        factorizationAbsoluteMass M H α aH ((z:ℤ)+k).toNat := by
  classical
  have hcastif (p : Prop) [Decidable p] (a b : ℝ) :
      ((if p then a else b : ℝ) : ℂ) = if p then (a:ℂ) else (b:ℂ) := by
    split_ifs <;> rfl
  have hreindex :
      (∑ y ∈ typeIICrossSlice M H Zs k,
        ‖(ψ ((y.1.2:ℝ)/Z) : ℂ) * typeIICrossCharacterAmplitude χ α aH y‖) =
      ∑ z ∈ Zs, ∑ m ∈ M, ∑ h' ∈ H, ∑ m' ∈ M, ∑ h ∈ H,
        if m'*h=z ∧ (z:ℤ)+k=(m:ℤ)*h' then
          ‖(ψ ((z:ℝ)/Z) : ℂ) * typeIICrossCharacterAmplitude χ α aH
            ((k,z),((m,h),(m',h')))‖ else 0 := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum, hcastif, Complex.ofReal_zero]
    exact typeII_cross_slice_sum_reindex M H Zs k
      (fun y => (‖(ψ ((y.1.2:ℝ)/Z) : ℂ) * typeIICrossCharacterAmplitude χ α aH y‖ : ℂ)) hM hk
  rw [hreindex]
  apply sum_le_sum
  intro z hz
  rw [factorization_absolute_mass_product_eq_cross_sum]
  apply sum_le_sum
  intro m hm
  apply sum_le_sum
  intro h' hh'
  apply sum_le_sum
  intro m' hm'
  apply sum_le_sum
  intro h hh
  have hcross : ((z:ℤ)+k=(m:ℤ)*h') ↔ m*h'=((z:ℤ)+k).toNat := by
    have hcast : (((z:ℤ)+k).toNat : ℤ) = (z:ℤ)+k :=
      Int.toNat_of_nonneg (hpos z hz).2.le
    constructor
    · intro heq
      have hh : (((z:ℤ)+k).toNat : ℤ) = ((m*h' : ℕ):ℤ) := by
        simpa only [Int.natCast_mul] using hcast.trans heq
      exact (Int.ofNat_inj.mp hh).symm
    · intro heq
      have hh := congrArg (fun n : ℕ => (n:ℤ)) heq
      simpa only [Int.natCast_mul, hcast] using hh.symm
  simp only [hcross]
  split_ifs
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ 1 * ‖typeIICrossCharacterAmplitude χ α aH ((k,z),((m,h),(m',h')))‖ :=
        mul_le_mul_of_nonneg_right (hψ z hz) (norm_nonneg _)
      _ ≤ _ := by
        simpa only [one_mul] using
          typeII_cross_character_amplitude_norm_le χ α aH ((k,z),((m,h),(m',h')))
  · exact le_rfl
end Bounty
end
section
open Finset MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeIIActiveCrossZ (Z : ℝ) (k : ℤ) (Zs : Finset ℕ) : Finset ℕ := by
  classical
  exact Zs.filter (fun z => 0 < z ∧ 0 < (z:ℤ)+k ∧ (z:ℝ) ≤ 2*Z)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_smooth_cross_sum_active_support
    (M H Zs : Finset ℕ) (k : ℤ) (Z : ℝ) (F : TypeIIShiftIndex → ℂ)
    (hZ : 0 < Z) (hH : ∀ h ∈ H, 0 < h) :
    (∑ y ∈ typeIICrossSlice M H Zs k,
      (typeIISmoothDyadic ((y.1.2:ℝ)/Z):ℂ) * F y) =
    ∑ y ∈ typeIICrossSlice M H (typeIIActiveCrossZ Z k Zs) k,
      (typeIISmoothDyadic ((y.1.2:ℝ)/Z):ℂ) * F y := by
  classical
  have hsub : typeIICrossSlice M H (typeIIActiveCrossZ Z k Zs) k ⊆
      typeIICrossSlice M H Zs k := by
    intro y hy
    obtain ⟨hprod, hc⟩ := mem_filter.mp hy
    obtain ⟨hks, hpairs⟩ := mem_product.mp hprod
    obtain ⟨hk, hz⟩ := mem_product.mp hks
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr
      ⟨hk, (mem_filter.mp hz).1⟩, hpairs⟩, hc⟩
  symm
  apply sum_subset hsub
  intro y hy hnot
  by_cases hψ : typeIISmoothDyadic ((y.1.2:ℝ)/Z) = 0
  · simp [hψ]
  exfalso
  apply hnot
  obtain ⟨hprod, hc⟩ := mem_filter.mp hy
  obtain ⟨hks, hpairs⟩ := mem_product.mp hprod
  obtain ⟨hyk, hyz⟩ := mem_product.mp hks
  obtain ⟨hleft, hright⟩ := mem_product.mp hpairs
  have hkp : y.1.1 = k := mem_singleton.mp hyk
  have hψs := typeII_smooth_dyadic_support hψ
  have hz0 : 0 < y.1.2 := by
    have hh := (lt_div_iff₀ hZ).mp hψs.1
    have hzR : (0:ℝ) < (y.1.2:ℝ) := by linarith
    exact_mod_cast hzR
  have hzupper : (y.1.2:ℝ) ≤ 2*Z := ((div_lt_iff₀ hZ).mp hψs.2).le
  have hw0 : 0 < (y.1.2:ℤ)+k := by
    obtain ⟨hm, _, _, hcross⟩ := hc
    rw [hkp] at hcross
    rw [hcross]
    apply mul_pos
    · exact_mod_cast hm
    · exact_mod_cast hH _ (mem_product.mp hright).2
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr
    ⟨hyk, mem_filter.mpr ⟨hyz, hz0, hw0, hzupper⟩⟩, hpairs⟩, hc⟩
end Bounty
end
section
open Finset MeasureTheory
open scoped ComplexConjugate
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeIISmoothDyadicCount (L : ℝ) : ℕ :=
  ⌈Real.logb 2 (192 * L^88)⌉₊ + 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeIISmoothDyadicScale (U V E : ℝ) (j : ℕ) : ℝ :=
  U^2 * V / (16*E) * 2^j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_smooth_dyadic_scale_pos {U V E : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hE : 0 < E) (j : ℕ) :
    0 < typeIISmoothDyadicScale U V E j := by
  unfold typeIISmoothDyadicScale
  positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_majorant_character_dyadic_partition
    (L U V E : ℝ) (k : ℤ) (M H Zs : Finset ℕ) (α aH : ℕ → ℂ)
    (χ : DirichletCharacter ℂ (2*k.natAbs))
    (hL : 0 < L) (hU : 0 < U) (hV : 0 < V) (hE : 0 < E)
    (hUV : 4 ≤ U*V) (hM : ∀ m ∈ M, (m:ℝ) ∈ Set.Icc U (2*U)) :
    (∑ y ∈ typeIICrossSlice M H Zs k,
      typeIIRealShiftWeight
        (fun e n => typeIIEMajorant (L^88) (e/E) * typeIINMajorant (n/V)) α aH y *
        χ (y.2.1.1 : ZMod (2*k.natAbs)) * conj (χ (y.2.2.1 : ZMod (2*k.natAbs)))) =
    ∑ j ∈ range (typeIISmoothDyadicCount L),
      ∑ y ∈ typeIICrossSlice M H Zs k,
        (typeIISmoothDyadic ((y.1.2:ℝ)/typeIISmoothDyadicScale U V E j) : ℂ) *
          typeIIRealShiftWeight
            (fun e n => typeIIEMajorant (L^88) (e/E) * typeIINMajorant (n/V)) α aH y *
            χ (y.2.1.1 : ZMod (2*k.natAbs)) * conj (χ (y.2.2.1 : ZMod (2*k.natAbs))) := by
  classical
  rw [sum_comm]
  apply sum_congr rfl
  intro y hy
  by_cases hη : typeIIEMajorant (L^88) (typeIIRealE y/E) *
      typeIINMajorant (typeIIRealN y/V) = 0
  · simp [typeIIRealShiftWeight, hη]
  obtain ⟨hprod, hc⟩ := mem_filter.mp hy
  obtain ⟨_, hpairs⟩ := mem_product.mp hprod
  obtain ⟨hv, hw⟩ := mem_product.mp hpairs
  have hp := typeII_majorant_smooth_partition hL hU hV hE hUV hc.2.1
    (hM _ (mem_product.mp hv).1) (hM _ (mem_product.mp hw).1) hc.2.2.1 hη
  have hpc : (∑ j ∈ range (typeIISmoothDyadicCount L),
      (typeIISmoothDyadic ((y.1.2:ℝ)/typeIISmoothDyadicScale U V E j) : ℂ)) = 1 := by
    rw [← Complex.ofReal_sum]
    simpa only [typeIISmoothDyadicCount, typeIISmoothDyadicScale, Complex.ofReal_one] using
      congrArg (fun x : ℝ => (x:ℂ)) hp
  simp only [← sum_mul, hpc, one_mul]
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_remaining_coefficient_zero (c L : ℝ) (r jStar : ℕ)
    (take : Fin ((candidateQIndices c L).card*r) → Bool)
    (twist : (candidateQIndices c L) × Fin r → ℕ → ℂ) :
    candidateRemainingComplexCoefficient c L r jStar take twist 0 = 0 := by
  classical
  unfold candidateRemainingComplexCoefficient
  apply div_eq_zero_iff.mpr
  left
  unfold orderedSlotComplexWeight
  apply sum_eq_zero
  intro x hx
  have hn : orderedSlotProduct
      (fun slot : CandidateRemainingSlot c L r take => candidateQSlotChoices c L r jStar slot.val) x ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro slot hslot
    exact candidate_Q_slot_nonzero c L r jStar slot.val (x slot).property
  simp only [hn, if_false]
section
variable
  (c L q : ℝ)
  (r jStar : ℕ)
  (take : Fin ((candidateQIndices c L).card*r) → Bool)
  (twist : (candidateQIndices c L) × Fin r → ℕ → ℂ)
include c L q r jStar take twist
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_retained_coefficient_zero  :
    candidateRetainedComplexCoefficient c L q r jStar take twist 0 = 0 := by
  simp only [candidateRetainedComplexCoefficient, primePoolFreePart, Nat.zero_div,
    candidate_remaining_coefficient_zero, mul_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_B0_retained_eq_phase  (ν : ℝ) :
    candidateB0RetainedCoefficient c L q r jStar take twist ν =
      fun h => typeIIPhase (2*Real.pi*ν) h * candidateRetainedComplexCoefficient c L q r jStar take twist h := by
  funext h
  by_cases hh : h = 0
  · subst h
    simp [candidateB0RetainedCoefficient, candidate_retained_coefficient_zero]
  · rw [candidateB0RetainedCoefficient, typeIIPhase_eq_cpow _ (Nat.pos_of_ne_zero hh)]
    exact mul_comm _ _
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_B0_polynomial_bounds {c : ℝ} (hc : 0 < c) {r : ℕ} (hr : 6 ≤ r) :
    ∃ aE aH : ℝ, 0 ≤ aE ∧ 0 ≤ aH ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (jStar : ℕ) (hj : jStar ∈ candidateQIndices c L)
        (take : Fin ((candidateQIndices c L).card*r) → Bool),
      take ((candidateAllocationOrder c L r).symm
        (candidateRoughSlot c L r jStar (by omega) hj)) = false →
      ∀ (ξ : ActiveAllocationIndex (candidateAllocationActive c L r jStar) → ℝ) (ν : ℝ),
      (∀ e : ℕ, 0 < e → ‖candidateB0TakenCoefficient c L r jStar take
        (candidateAllocationFourierTwist c L r jStar take ξ) ν e‖ ≤ L^aE) ∧
      (∀ h : ℕ, 0 < h → ‖candidateB0RetainedCoefficient c L (1/2) r jStar take
        (candidateAllocationFourierTwist c L r jStar take ξ) ν h‖ ≤ L^aH*(h.divisors.card:ℝ)) := by
  have hr0 : 0 < r := by omega
  obtain ⟨aE, haE, htake⟩ := exists_candidate_separated_coefficients_polynomial_bound hc hr0
  obtain ⟨aH, haH, hret⟩ := exists_candidate_retained_divisor_bound
    (q := (1/2:ℝ)) hc (by norm_num) (by norm_num)
  refine ⟨aE, aH, haE, haH, ?_⟩
  filter_upwards [htake, hret] with L htake hret
  intro jStar hj take hkeep ξ ν
  have htwist : ∀ slot p, p ∈ candidateQSlotChoices c L r jStar slot →
      ‖candidateAllocationFourierTwist c L r jStar take ξ slot p‖ ≤ 1 := by
    intro slot p hp
    exact (candidate_allocation_fourier_twist_norm c L r jStar take ξ slot
      (Nat.pos_of_ne_zero (candidate_Q_slot_nonzero c L r jStar slot hp))).le
  constructor
  · intro e he
    rw [(candidate_B0_coefficient_norms c L (1/2) r jStar take _ ν he).1]
    exact (htake jStar hj take hkeep _ htwist).1 e
  · intro h hh
    rw [(candidate_B0_coefficient_norms c L (1/2) r jStar take _ ν hh).2]
    exact hret r jStar hr0 hj take hkeep _ htwist h hh.ne'
end Bounty
end
section
open Finset Classical
namespace Bounty
section Rows
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} [∀ g, Fintype (P g)]
    [∀ g, DecidableEq (P g)] {M : Fin N → ℕ}
    (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
    (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*) [∀ k c, Fintype (A k c)]
    (Δ D : ∀ k c, A k c → Fin N → ℤ)
    (ω : ∀ k c, A k c → ℝ) (μ : ∀ g, P g → ℝ) (q : J → ℝ) (ρ v : ℝ) (V : Fin N → ℝ)
    (steps : List (Option (J ⊕ K))) (u : Fin steps.length)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (history : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) → Option (Sigma P))
    (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_ghost_original_stage_le (j : J) (htag : steps.get u = some (.inl j))
    (η : Fin N → ℝ) (hη : ∀ g, 0 ≤ η g) (hμ : ∀ g p, 0 ≤ μ g p)
    (hμatom : ∀ g p, μ g p ≤ η g) (hv : 0 < v)
    (hq0 : 0 ≤ q j) (hq1 : q j ≤ 1) (hρ : 0 < ρ)
    (hD : q j / ρ ^ 2 + ((1 - q j) / ρ) / v ≤ 1) :
    let _ : ∀ (tag : Option (J ⊕ K)) s, Fintype (FullPermutationMixedEvent n S B A Δ D tag s) :=
      fullPermutationMixedEventFintype n S B A Δ D
    (∑ e : FullPermutationMixedEvent n S B A Δ D (some (.inl j)) s,
      |fullPermutationMixedEventWeight n S B A Δ D ω μ q ρ V (some (.inl j)) s e| *
        fullMixedCommonForestHistoryGain n S B A Δ D steps code u.val (some (.inl j)) s e history *
        productLengthLyapunov v (fullPermutationMixedEventTarget n S B A Δ D (some (.inl j)) s e)) ≤
    (∏ g, ((|(1 - q j) * V g / ρ| * η g) * v) ^ fullMixedCommonSelectedCount M B steps code u g) *
      (∏ g, Real.exp ((|(1 - q j) * V g / ρ| * ∑ p, μ g p) * v)) * productLengthLyapunov v s := by
  refine le_trans (le_of_eq (full_mixed_common_ghost_stage_reindex n S B A Δ D ω μ q ρ v V steps u s history code j htag)) ?_
  exact full_mixed_common_ghost_all_skeletons_stage_le n S B A Δ D steps u j htag s history code μ (q j) ρ v V η
    hη hμ hμatom hv hq0 hq1 hρ hD
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_edge_original_stage_le (k : K) (htag : steps.get u = some (.inr k))
    (η : Fin N → ℝ) (hη : ∀ g, 0 ≤ η g) (hμ : ∀ g p, 0 ≤ μ g p)
    (hμatom : ∀ g p, μ g p ≤ η g) (hv : 1 < v)
    (hω : ∀ c a, 0 ≤ ω k c a) (hωmass : ∀ c, ∑ a, ω k c a ≤ 1)
    (vmin : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hvmin : 0 < vmin) (hV : ∀ g, vmin ≤ V g)
    (hmass : ∀ g, ∑ p, μ g p ≤ 2) (T : ℕ) (ht : ∀ g, (S k g)ᶜ.card ≤ T) :
    let _ : ∀ (tag : Option (J ⊕ K)) s, Fintype (FullPermutationMixedEvent n S B A Δ D tag s) :=
      fullPermutationMixedEventFintype n S B A Δ D
    (∑ e : FullPermutationMixedEvent n S B A Δ D (some (.inr k)) s,
      |fullPermutationMixedEventWeight n S B A Δ D ω μ q ρ V (some (.inr k)) s e| *
        fullMixedCommonForestHistoryGain n S B A Δ D steps code u.val (some (.inr k)) s e history *
        productLengthLyapunov v (fullPermutationMixedEventTarget n S B A Δ D (some (.inr k)) s e)) ≤
    (∏ g, η g ^ fullMixedCommonSelectedCount M B steps code u g) * productLengthLyapunov v s *
      unrestrictedEdgeRowBound ρ v vmin T ^ N := by
  refine le_trans (le_of_eq (full_mixed_common_edge_stage_reindex n S B A Δ D ω μ q ρ v V steps u s history code k htag)) ?_
  exact full_mixed_common_edge_all_skeletons_stage_le n S B A Δ D steps u k htag s history code (ω k) μ ρ v vmin V η
    hη hμ hμatom hv hω hωmass hρ0 hρ1 hvmin hV hmass T ht
end Rows
end Bounty
end
section
open Finset MeasureTheory Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem active_allocation_box_ae_support {N : ℕ} (active : Fin N → Bool) (R : ℝ) :
    ∀ᵐ ξ ∂activeAllocationBoxMeasure active R, ∀ i, ‖ξ i‖ ≤ R := by
  unfold activeAllocationBoxMeasure
  exact Filter.eventually_all.2 (fun i =>
    (Measure.tendsto_eval_ae_ae
      (μ := fun _ : ActiveAllocationIndex active =>
        volume.restrict {x : ℝ | ‖x‖ ≤ R}) (i := i)).eventually
      (ae_restrict_mem ((isClosed_le continuous_norm continuous_const).measurableSet)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_finite_mixed_mellin_norm_le_box_variation
    (c L q : ℝ) (r jStar : ℕ) (E B R : ℝ) (S : Finset ℕ)
    (F : ℕ → ℕ → ℂ) (T : ℝ) {Q : ℝ} (_hQ : 0 ≤ Q)
    (hbound : ∀ ν : ℝ, ‖ν‖ ≤ T →
      ∀ take : Fin ((candidateQIndices c L).card*r) → Bool,
        (∀ i, candidateAllocationActive c L r jStar i = false → take i = false) →
      ∀ ξ : ActiveAllocationIndex (candidateAllocationActive c L r jStar) → ℝ,
        (∀ i, ‖ξ i‖ ≤ L) →
        ‖candidateRetainedAllocationIntegrand c L q r jStar (log E)
          (candidateSmallPSet c L (R*exp L+1)) take
          (candidateFiniteCoarseMellinTest L E S ν F) ξ‖ ≤
        Q*‖activeAllocationFourierWeight (candidateAllocationRadius r)
          (candidateAllocationActive c L r jStar) take ξ‖) :
    ‖∫ ν in {ν : ℝ | ‖ν‖ ≤ T},
      candidateFiniteMixedMellinIntegrand c L q r jStar E B R S F ν‖ ≤
      Q*candidateMixedFourierVariation c L r jStar B L T := by
  classical
  let patterns := (univ : Finset (Fin ((candidateQIndices c L).card*r) → Bool)).filter
    (fun take => ∀ i, candidateAllocationActive c L r jStar i = false → take i = false)
  let C : ℝ := ∑ take ∈ patterns,
    ∫ ξ, ‖activeAllocationFourierWeight (candidateAllocationRadius r)
      (candidateAllocationActive c L r jStar) take ξ‖
      ∂activeAllocationBoxMeasure (candidateAllocationActive c L r jStar) L
  have hinner (ν : ℝ) (hν : ‖ν‖ ≤ T) (take : Fin ((candidateQIndices c L).card*r) → Bool)
      (htake : take ∈ patterns) :
      ‖∫ ξ, candidateRetainedAllocationIntegrand c L q r jStar (log E)
          (candidateSmallPSet c L (R*exp L+1)) take
          (candidateFiniteCoarseMellinTest L E S ν F) ξ
          ∂activeAllocationBoxMeasure (candidateAllocationActive c L r jStar) L‖ ≤
        Q * ∫ ξ, ‖activeAllocationFourierWeight (candidateAllocationRadius r)
          (candidateAllocationActive c L r jStar) take ξ‖
          ∂activeAllocationBoxMeasure (candidateAllocationActive c L r jStar) L := by
    calc
      _ ≤ ∫ ξ, Q*‖activeAllocationFourierWeight (candidateAllocationRadius r)
          (candidateAllocationActive c L r jStar) take ξ‖
          ∂activeAllocationBoxMeasure (candidateAllocationActive c L r jStar) L :=
        norm_integral_le_of_norm_le
          ((active_allocation_box_weight_integrable (candidateAllocationRadius r) L
            (candidateAllocationActive c L r jStar) take).norm.const_mul Q)
          (by
            filter_upwards [active_allocation_box_ae_support
              (candidateAllocationActive c L r jStar) L] with ξ hξ
            exact hbound ν hν take (mem_filter.mp htake).2 ξ hξ)
      _ = _ := integral_const_mul Q _
  have hsum (ν : ℝ) (hν : ‖ν‖ ≤ T) :
      ‖∑ take ∈ patterns, ∫ ξ,
        candidateRetainedAllocationIntegrand c L q r jStar (log E)
          (candidateSmallPSet c L (R*exp L+1)) take
          (candidateFiniteCoarseMellinTest L E S ν F) ξ
          ∂activeAllocationBoxMeasure (candidateAllocationActive c L r jStar) L‖ ≤ Q*C := by
    calc
      _ ≤ ∑ take ∈ patterns, ‖∫ ξ,
          candidateRetainedAllocationIntegrand c L q r jStar (log E)
            (candidateSmallPSet c L (R*exp L+1)) take
            (candidateFiniteCoarseMellinTest L E S ν F) ξ
            ∂activeAllocationBoxMeasure (candidateAllocationActive c L r jStar) L‖ :=
        norm_sum_le _ _
      _ ≤ ∑ take ∈ patterns, Q * ∫ ξ,
          ‖activeAllocationFourierWeight (candidateAllocationRadius r)
            (candidateAllocationActive c L r jStar) take ξ‖
          ∂activeAllocationBoxMeasure (candidateAllocationActive c L r jStar) L :=
        sum_le_sum (fun take htake => hinner ν hν take htake)
      _ = Q*C := (mul_sum ..).symm
  have hphase (ν : ℝ) :
      ‖(exp L : ℂ)^(-((2*Real.pi*ν : ℝ) : ℂ)*Complex.I)‖ = 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (exp_pos L)]
    simp
  have hT : MeasurableSet {ν : ℝ | ‖ν‖ ≤ T} :=
    (isClosed_le continuous_norm continuous_const).measurableSet
  have hdom : ∀ᵐ ν ∂volume.restrict {ν : ℝ | ‖ν‖ ≤ T},
      ‖candidateFiniteMixedMellinIntegrand c L q r jStar E B R S F ν‖ ≤
        ‖typeIIWindowFourier (L^B) ν‖*(Q*C) := by
    filter_upwards [ae_restrict_mem hT] with ν hν
    unfold candidateFiniteMixedMellinIntegrand
    rw [norm_mul, norm_mul, hphase, one_mul]
    exact mul_le_mul_of_nonneg_left (hsum ν hν) (norm_nonneg _)
  calc
    _ ≤ ∫ ν in {ν : ℝ | ‖ν‖ ≤ T}, ‖typeIIWindowFourier (L^B) ν‖*(Q*C) :=
      norm_integral_le_of_norm_le
        (((typeII_window_fourier_integrable (L^B)).norm).mul_const (Q*C)).integrableOn hdom
    _ = (∫ ν in {ν : ℝ | ‖ν‖ ≤ T}, ‖typeIIWindowFourier (L^B) ν‖)*(Q*C) :=
      integral_mul_const _ _
    _ = Q*candidateMixedFourierVariation c L r jStar B L T := by
      dsimp only [candidateMixedFourierVariation, C, patterns]
      ring
end Bounty
end
section
open scoped Classical
namespace Bounty
section
variable
  {G : Type*}
  [sharedInstance1 : Fintype G]
  {P : G → Finset ℕ}
  {J ell n : ℕ}
  (small : G → Prop)
  (C : Fin n → G → Finset (Fin J))
include G sharedInstance1 P J ell n small C
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_group_D_split
    (d : PhysicalGroupSelectedData P ell C) (j : Fin n) :
    physicalD (C j) (physicalPermuteLabels (d.2.2.1 j) (d.2.1 j.castSucc)) (d.1 j) =
      physicalD (fun g : {g // small g} => C j g.val)
        (physicalPermuteLabels ((physicalGroupSelectedSplit small C d).1.2.2.1 j)
          ((physicalGroupSelectedSplit small C d).1.2.1 j.castSucc))
        ((physicalGroupSelectedSplit small C d).1.1 j) *
      physicalD (fun g : {g // ¬small g} => C j g.val)
        (physicalPermuteLabels ((physicalGroupSelectedSplit small C d).2.2.2.1 j)
          ((physicalGroupSelectedSplit small C d).2.2.1 j.castSucc))
        ((physicalGroupSelectedSplit small C d).2.1 j) := by
  simpa only [physical_group_selected_split_small, physical_group_selected_split_big,
    ← physical_permute_group_restrict] using
    (physical_D_group_split small (C j) (d.1 j)
      (physicalPermuteLabels (d.2.2.1 j) (d.2.1 j.castSucc)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_group_inverse_D
    (ds : PhysicalGroupSelectedData (fun g : {g // small g} => P g.val) ell (fun j g => C j g.val))
    (db : PhysicalGroupSelectedData (fun g : {g // ¬small g} => P g.val) ell (fun j g => C j g.val))
    (j : Fin n) :
    let d := (physicalGroupSelectedSplit small C).symm (ds, db)
    physicalD (C j) (physicalPermuteLabels (d.2.2.1 j) (d.2.1 j.castSucc)) (d.1 j) =
      physicalD (fun g : {g // small g} => C j g.val)
        (physicalPermuteLabels (ds.2.2.1 j) (ds.2.1 j.castSucc)) (ds.1 j) *
      physicalD (fun g : {g // ¬small g} => C j g.val)
        (physicalPermuteLabels (db.2.2.1 j) (db.2.1 j.castSucc)) (db.1 j) := by
  have h := physical_selected_group_D_split small C
    ((physicalGroupSelectedSplit small C).symm (ds, db)) j
  rw [Equiv.apply_symm_apply] at h
  exact h
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_group_reindexed_D
    {G : Type*} [Fintype G] {M J ell n : ℕ} (e : G ≃ Fin M) (P : G → Finset ℕ)
    (C : Fin n → G → Finset (Fin J)) (d : PhysicalGroupSelectedData P ell C) (j : Fin n) :
    let dn := physicalSelectedGroupReindex e P C d
    physicalD (fun h => C j (e.symm h))
      (physicalPermuteLabels (dn.2.2.1 j) (dn.2.1 j.castSucc)) (dn.1 j) =
    physicalD (C j) (physicalPermuteLabels (d.2.2.1 j) (d.2.1 j.castSucc)) (d.1 j) := by
  exact physical_D_group_reindex e (C j) (d.1 j)
    (physicalPermuteLabels (d.2.2.1 j) (d.2.1 j.castSucc))
end Bounty
end
section
open Filter Finset Set MeasureTheory
namespace Bounty
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_box_finite_test_large_P (L E X : ℝ) (S : Finset ℕ) (G : ℕ → ℂ)
    (hS : ∀ u ∈ S, (u : ℝ) ≤ X) (e p n : ℕ) (he : 0 < e) (hn : 0 < n)
    (hp : X < (p : ℝ)) : candidateBoxFiniteTest L E S G e (p*n) = 0 := by
  have hmul : p ≤ e*(p*n) := by
    calc
      p = p*1 := by ring
      _ ≤ p*(e*n) := Nat.mul_le_mul_left p (Nat.mul_pos he hn)
      _ = _ := by ring
  have hnot : e*(p*n) ∉ S := by
    intro hm
    have hbound := hS _ hm
    have hmR : (p : ℝ) ≤ (e*(p*n) : ℕ) := by exact_mod_cast hmul
    linarith
  unfold candidateBoxFiniteTest
  exact if_neg (fun h => hnot h.2)
end Bounty
end
end
