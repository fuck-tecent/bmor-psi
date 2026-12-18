import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M6PatternBound.GraphPaths

/-!
# M6 Submodule 2b: Alon-Hoory-Linial Non-Backtracking Walk Moore Bound

Uses `GraphPaths` (`core_exists`, `trailTo`, `trailEndRev`, `cyclicallyImmersed_of_two_immersed`)
to prove `moore_excess_bound`: for any rev-closed `E : Finset (OrientedEdge Γ)` with
`GirthGe Γ L` (`3 ≤ L`) and `E.card ≤ 2 * C_nat * L` (`1 ≤ C_nat`),
`(E.card : ℤ) - 2 * ((subVerts E).card : ℤ) ≤ 2 * (qBound C_nat : ℤ)`.
-/

namespace Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M6PatternBound

open Conjectures.Cuts.Refute386f98f1c42de874af53aaf5

section NatLogBound

lemma nat_add_two_le_two_pow_half (j : ℕ) : j + 2 ≤ 2 ^ (j / 2 + 2) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hj : j < 2
    · interval_cases j <;> norm_num
    · have hih := ih (j - 2) (by omega)
      have hdiv : j / 2 + 2 = ((j - 2) / 2 + 2) + 1 := by omega
      rw [hdiv, pow_succ]
      omega

lemma nat_moore_q_lt (C_nat q : ℕ) (hC : 1 ≤ C_nat)
    (hq : q ≤ 4 * C_nat * (Nat.log 2 q + 2)) :
    q < qBound C_nat := by
  unfold qBound
  by_cases hq0 : q = 0
  · subst hq0; positivity
  · set j := Nat.log 2 q
    have hpow : 2 ^ j ≤ q := Nat.pow_log_le_self 2 hq0
    have hlt : q < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by omega) q
    have hhalf : 2 ^ (j / 2) * 2 ^ (j / 2) ≤ 2 ^ j := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have hlin : j + 2 ≤ 4 * 2 ^ (j / 2) := by
      have h1 := nat_add_two_le_two_pow_half j
      have h2 : 2 ^ (j / 2 + 2) = 4 * 2 ^ (j / 2) := by ring
      omega
    have hstep : 2 ^ (j / 2) * 2 ^ (j / 2) ≤ (16 * C_nat) * 2 ^ (j / 2) := by
      calc 2 ^ (j / 2) * 2 ^ (j / 2)
          ≤ 2 ^ j := hhalf
        _ ≤ q := hpow
        _ ≤ 4 * C_nat * (j + 2) := hq
        _ ≤ 4 * C_nat * (4 * 2 ^ (j / 2)) := Nat.mul_le_mul_left _ hlin
        _ = (16 * C_nat) * 2 ^ (j / 2) := by ring
    have hpos : 0 < 2 ^ (j / 2) := by positivity
    have hbound : 2 ^ (j / 2) ≤ 16 * C_nat := Nat.le_of_mul_le_mul_right hstep hpos
    have hpow_j1 : 2 ^ (j + 1) ≤ 4 * (2 ^ (j / 2)) ^ 2 := by
      have hexp : j + 1 ≤ j / 2 + j / 2 + 2 := by omega
      calc 2 ^ (j + 1)
          ≤ 2 ^ (j / 2 + j / 2 + 2) := Nat.pow_le_pow_right (by omega) hexp
        _ = 4 * (2 ^ (j / 2)) ^ 2 := by ring
    have hsq : (2 ^ (j / 2)) ^ 2 ≤ (16 * C_nat) ^ 2 := Nat.pow_le_pow_left hbound 2
    calc q < 2 ^ (j + 1) := hlt
      _ ≤ 4 * (2 ^ (j / 2)) ^ 2 := hpow_j1
      _ ≤ 4 * (16 * C_nat) ^ 2 := Nat.mul_le_mul_left 4 hsq
      _ = 1024 * C_nat ^ 2 := by ring

end NatLogBound

section DartRandomWalk

/-- Finite multigraph dart system of minimum degree at least 3. -/
structure DartSystem where
  D : Type
  finD : Fintype D
  decD : DecidableEq D
  V : Type
  finV : Fintype V
  decV : DecidableEq V
  src : D → V
  dst : D → V
  rev : D → D
  rev_invol : ∀ d, rev (rev d) = d
  rev_ne : ∀ d, rev d ≠ d
  src_rev : ∀ d, src (rev d) = dst d
  dst_rev : ∀ d, dst (rev d) = src d
  min_deg : ∀ v : V, 3 ≤ (Finset.univ.filter (fun d : D => src d = v)).card

instance instFintypeDSD (X : DartSystem) : Fintype X.D := X.finD
instance instDecEqDSD (X : DartSystem) : DecidableEq X.D := X.decD
instance instFintypeDSV (X : DartSystem) : Fintype X.V := X.finV
instance instDecEqDSV (X : DartSystem) : DecidableEq X.V := X.decV

def DartSystem.deg (X : DartSystem) (v : X.V) : ℕ :=
  (Finset.univ.filter (fun d : X.D => X.src d = v)).card

lemma DartSystem.card_D_even (X : DartSystem) : Even (Fintype.card X.D) := by
  suffices h : ∀ (S : Finset X.D), (∀ d ∈ S, X.rev d ∈ S) → Even S.card by
    simpa using h Finset.univ (fun _ _ => Finset.mem_univ _)
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hcl
    by_cases hempty : S = ∅
    · simp [hempty]
    · obtain ⟨d, hd⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      let S' := (S.erase d).erase (X.rev d)
      have hlt : S' ⊂ S := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _),
         fun h => (Finset.notMem_erase d S) (Finset.erase_subset _ _ (h.symm ▸ hd))⟩
      have hcl' : ∀ x ∈ S', X.rev x ∈ S' := by
        intro x hx
        simp only [S', Finset.mem_erase] at hx ⊢
        refine ⟨fun h => hx.2.1 (by simpa [X.rev_invol] using congrArg X.rev h),
                fun h => hx.1 (by simpa [X.rev_invol] using congrArg X.rev h),
                hcl x hx.2.2⟩
      have hev := ih S' hlt hcl'
      have hcard : S'.card + 2 = S.card := by
        have h1 : X.rev d ∈ S.erase d := Finset.mem_erase.mpr ⟨X.rev_ne d, hcl d hd⟩
        have hc1 : S'.card + 1 = (S.erase d).card := Finset.card_erase_add_one h1
        have hc2 := Finset.card_erase_add_one hd
        omega
      rw [← hcard]
      exact hev.add ⟨1, rfl⟩

/-- Non-backtracking walks of `k + 1` darts in `X` (indexed by `Fin k` for automatic `Decidable`). -/
def DartSystem.NBWalk (X : DartSystem) (k : ℕ) : Type :=
  { w : Fin (k + 1) → X.D //
    ∀ i : Fin k,
      X.src (w ⟨i.1 + 1, by omega⟩) = X.dst (w ⟨i.1, by omega⟩) ∧
      w ⟨i.1 + 1, by omega⟩ ≠ X.rev (w ⟨i.1, by omega⟩) }

instance instDecEqNBWalk (X : DartSystem) (k : ℕ) : DecidableEq (X.NBWalk k) := by
  unfold DartSystem.NBWalk
  infer_instance

instance instFintypeNBWalk (X : DartSystem) (k : ℕ) : Fintype (X.NBWalk k) := by
  unfold DartSystem.NBWalk
  infer_instance

/-- Transition probability weight of a non-backtracking walk of `k + 1` darts. -/
noncomputable def DartSystem.walkProb (X : DartSystem) {k : ℕ} (w : X.NBWalk k) : ℝ :=
  (Fintype.card X.D : ℝ)⁻¹ *
    ∏ i : Fin k, ((X.deg (X.dst (w.1 ⟨i.1, by omega⟩)) - 1 : ℕ) : ℝ)⁻¹

lemma DartSystem.walkProb_nonneg (X : DartSystem) {k : ℕ} (w : X.NBWalk k) :
    0 ≤ X.walkProb w := by
  unfold DartSystem.walkProb
  apply mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
  exact Finset.prod_nonneg (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))

lemma finset_prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hps : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hih hps (le_trans hfa hga)

lemma DartSystem.walkProb_le (X : DartSystem) {k : ℕ} (w : X.NBWalk k) :
    X.walkProb w ≤ (Fintype.card X.D : ℝ)⁻¹ * ((2 : ℝ)⁻¹) ^ k := by
  unfold DartSystem.walkProb
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hprod : ((2 : ℝ)⁻¹) ^ k = ∏ _i : Fin k, (2 : ℝ)⁻¹ := by simp
  rw [hprod]
  apply finset_prod_le_prod_nonneg
  · intro i _; exact inv_nonneg.mpr (Nat.cast_nonneg _)
  · intro i _
    have hdeg3 : 3 ≤ X.deg (X.dst (w.1 ⟨i.1, by omega⟩)) := X.min_deg _
    have hge2 : (2 : ℝ) ≤ ((X.deg (X.dst (w.1 ⟨i.1, by omega⟩)) - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 2 ≤ X.deg (X.dst (w.1 ⟨i.1, by omega⟩)) - 1 by omega)
    exact inv_anti₀ (by norm_num) hge2

/-- Stationarity of the uniform distribution on darts for the non-backtracking walk. -/
lemma DartSystem.walkProb_marginal (X : DartSystem) (hD : 0 < Fintype.card X.D) :
    ∀ (k : ℕ) (i : Fin (k + 1)) (d : X.D),
      ∑ w ∈ Finset.univ.filter (fun w : X.NBWalk k => w.1 i = d), X.walkProb w =
        (Fintype.card X.D : ℝ)⁻¹
  | 0, i, d => by
      have hi0 : i = 0 := Fin.ext (by omega)
      subst hi0
      let w0 : X.NBWalk 0 := ⟨fun _ => d, fun j => Fin.elim0 j⟩
      have hfilt : Finset.univ.filter (fun w : X.NBWalk 0 => w.1 0 = d) = {w0} := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h
          apply Subtype.ext; funext j
          have hj0 : j = 0 := Fin.ext (by omega)
          subst hj0; exact h
        · intro h; rw [h]
      rw [hfilt, Finset.sum_singleton]
      simp [DartSystem.walkProb]
  | k + 1, i, d => by
      by_cases hi_last : i.1 = k + 1
      · have hieq : i = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := Fin.ext hi_last
        rw [hieq]
        let preds : Finset X.D := Finset.univ.filter (fun d' : X.D => X.dst d' = X.src d ∧ d ≠ X.rev d')
        have hpreds_card : preds.card = X.deg (X.src d) - 1 := by
          have hbij : preds.card = ((Finset.univ.filter (fun e : X.D => X.src e = X.src d)).erase d).card := by
            refine Finset.card_bij (fun d' _ => X.rev d') ?_ ?_ ?_
            · intro d' hd'
              simp only [preds, Finset.mem_filter, Finset.mem_univ, true_and] at hd'
              exact Finset.mem_erase.mpr ⟨hd'.2.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (X.src_rev d').trans hd'.1⟩⟩
            · intro a _ b _ h
              have := congrArg X.rev h
              simpa [X.rev_invol] using this
            · intro e he
              have hne := (Finset.mem_erase.mp he).1
              have hsrc := (Finset.mem_filter.mp (Finset.mem_erase.mp he).2).2
              refine ⟨X.rev e, ?_, X.rev_invol e⟩
              simp only [preds, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨(X.dst_rev e).trans hsrc, by simpa [X.rev_invol] using hne.symm⟩
          rw [hbij]
          have hd_mem : d ∈ Finset.univ.filter (fun e : X.D => X.src e = X.src d) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
          have hc := Finset.card_erase_add_one hd_mem
          unfold DartSystem.deg
          omega
        let extend : ∀ (w' : X.NBWalk k), X.dst (w'.1 ⟨k, by omega⟩) = X.src d →
            d ≠ X.rev (w'.1 ⟨k, by omega⟩) → X.NBWalk (k + 1) :=
          fun w' hdst hne =>
            ⟨fun j => if h : j.1 < k + 1 then w'.1 ⟨j.1, h⟩ else d, by
              intro j
              by_cases hj1 : j.1 + 1 < k + 1
              · have hj0 : j.1 < k + 1 := by omega
                simp only [hj1, hj0, ↓reduceDIte]
                exact w'.2 ⟨j.1, by omega⟩
              · have hjeq : j.1 = k := by have := j.2; omega
                have hj0 : j.1 < k + 1 := by omega
                simp only [hj1, hj0, ↓reduceDIte]
                have hfin : (⟨j.1, hj0⟩ : Fin (k + 1)) = ⟨k, by omega⟩ := Fin.ext hjeq
                rw [hfin]
                exact ⟨hdst.symm, hne⟩⟩
        have hprob_ext : ∀ (w' : X.NBWalk k) (hdst : X.dst (w'.1 ⟨k, by omega⟩) = X.src d)
            (hne : d ≠ X.rev (w'.1 ⟨k, by omega⟩)),
            X.walkProb (extend w' hdst hne) =
              X.walkProb w' * ((X.deg (X.src d) - 1 : ℕ) : ℝ)⁻¹ := by
          intro w' hdst hne
          unfold DartSystem.walkProb
          rw [mul_assoc]
          congr 1
          rw [Fin.prod_univ_castSucc]
          congr 1
          · refine Finset.prod_congr rfl (fun j _ => ?_)
            have hj : j.1 < k + 1 := by omega
            simp [extend, hj]
          · have hk : k < k + 1 := by omega
            simp [extend, hk, hdst]
        have hsum_eq :
            ∑ w ∈ Finset.univ.filter (fun w : X.NBWalk (k + 1) => w.1 ⟨k + 1, by omega⟩ = d), X.walkProb w =
            ∑ d' ∈ preds, ∑ w' ∈ Finset.univ.filter (fun w' : X.NBWalk k => w'.1 ⟨k, by omega⟩ = d'),
              X.walkProb w' * ((X.deg (X.src d) - 1 : ℕ) : ℝ)⁻¹ := by
          rw [Finset.sum_sigma']
          refine Finset.sum_bij
            (fun w _ =>
              let w' : X.NBWalk k := ⟨fun j => w.1 ⟨j.1, by omega⟩, fun j => w.2 ⟨j.1, by omega⟩⟩
              ⟨w.1 ⟨k, by omega⟩, w'⟩)
            ?_ ?_ ?_ ?_
          · intro w hw
            have hwlast : w.1 ⟨k + 1, by omega⟩ = d := (Finset.mem_filter.mp hw).2
            have hstep := w.2 ⟨k, by omega⟩
            rw [hwlast] at hstep
            exact Finset.mem_sigma.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hstep.1.symm, hstep.2⟩⟩,
               Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
          · intro w₁ hw₁ w₂ hw₂ heq
            have hwi1 : w₁.1 ⟨k + 1, by omega⟩ = d := (Finset.mem_filter.mp hw₁).2
            have hwi2 : w₂.1 ⟨k + 1, by omega⟩ = d := (Finset.mem_filter.mp hw₂).2
            have hw'eq : (⟨fun j => w₁.1 ⟨j.1, by omega⟩, fun j => w₁.2 ⟨j.1, by omega⟩⟩ : X.NBWalk k) =
                ⟨fun j => w₂.1 ⟨j.1, by omega⟩, fun j => w₂.2 ⟨j.1, by omega⟩⟩ :=
              eq_of_heq (Sigma.mk.inj heq).2
            apply Subtype.ext; funext j
            by_cases hj : j.1 < k + 1
            · exact congrArg (fun x : X.NBWalk k => x.1 ⟨j.1, hj⟩) hw'eq
            · have hjeq : j = ⟨k + 1, by omega⟩ := Fin.ext (by have := j.2; omega)
              rw [hjeq, hwi1, hwi2]
          · intro x hx
            rcases x with ⟨d', w'⟩
            have h1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).1).2
            have hw'k : w'.1 ⟨k, by omega⟩ = d' := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).2
            let w := extend w' (hw'k.symm ▸ h1.1) (hw'k.symm ▸ h1.2)
            refine ⟨w, ?_, ?_⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [w, extend]⟩
            · refine Sigma.ext (by simp [w, extend, hw'k]) (heq_of_eq ?_)
              apply Subtype.ext; funext j; simp [w, extend, j.2]
          · intro w hw
            have hwi : w.1 ⟨k + 1, by omega⟩ = d := (Finset.mem_filter.mp hw).2
            have hstep := w.2 ⟨k, by omega⟩
            rw [hwi] at hstep
            let w' : X.NBWalk k := ⟨fun j => w.1 ⟨j.1, by omega⟩, fun j => w.2 ⟨j.1, by omega⟩⟩
            have hweq : w = extend w' hstep.1.symm hstep.2 := by
              apply Subtype.ext; funext j
              by_cases hj : j.1 < k + 1
              · simp [extend, hj, w']
              · have hjeq : j = ⟨k + 1, by omega⟩ := Fin.ext (by have := j.2; omega)
                rw [hjeq]; simp [extend, hwi]
            conv_lhs => rw [hweq]
            exact hprob_ext w' hstep.1.symm hstep.2
        rw [hsum_eq]
        have hinner : ∀ d' ∈ preds,
            ∑ w' ∈ Finset.univ.filter (fun w' : X.NBWalk k => w'.1 ⟨k, by omega⟩ = d'),
              X.walkProb w' * ((X.deg (X.src d) - 1 : ℕ) : ℝ)⁻¹ =
            (Fintype.card X.D : ℝ)⁻¹ * ((X.deg (X.src d) - 1 : ℕ) : ℝ)⁻¹ := by
          intro d' _
          rw [← Finset.sum_mul, X.walkProb_marginal hD k ⟨k, by omega⟩ d']
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, hpreds_card]
        have hdeg3 : 3 ≤ X.deg (X.src d) := X.min_deg _
        have hne0 : ((X.deg (X.src d) - 1 : ℕ) : ℝ) ≠ 0 := by
          have : 0 < X.deg (X.src d) - 1 := by omega
          exact_mod_cast this.ne'
        field_simp
      · have hi_lt : i.1 < k + 1 := by have := i.2; omega
        let i' : Fin (k + 1) := ⟨i.1, hi_lt⟩
        have hsum_eq :
            ∑ w ∈ Finset.univ.filter (fun w : X.NBWalk (k + 1) => w.1 i = d), X.walkProb w =
            ∑ w' ∈ Finset.univ.filter (fun w' : X.NBWalk k => w'.1 i' = d),
              ∑ e ∈ Finset.univ.filter (fun e : X.D => X.src e = X.dst (w'.1 ⟨k, by omega⟩) ∧
                  e ≠ X.rev (w'.1 ⟨k, by omega⟩)),
                X.walkProb w' * ((X.deg (X.dst (w'.1 ⟨k, by omega⟩)) - 1 : ℕ) : ℝ)⁻¹ := by
          rw [Finset.sum_sigma']
          refine Finset.sum_bij
            (fun w _ =>
              ⟨⟨fun j => w.1 ⟨j.1, by omega⟩, fun j => w.2 ⟨j.1, by omega⟩⟩,
               w.1 ⟨k + 1, by omega⟩⟩)
            ?_ ?_ ?_ ?_
          · intro w hw
            have hwi : w.1 i = d := (Finset.mem_filter.mp hw).2
            have hstep := w.2 ⟨k, by omega⟩
            exact Finset.mem_sigma.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwi⟩,
               Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstep⟩⟩
          · intro w₁ _ w₂ _ heq
            have hw'eq := (Sigma.mk.inj heq).1
            have hlast : w₁.1 ⟨k + 1, by omega⟩ = w₂.1 ⟨k + 1, by omega⟩ :=
              eq_of_heq (Sigma.mk.inj heq).2
            apply Subtype.ext; funext j
            by_cases hj : j.1 < k + 1
            · exact congrArg (fun x : X.NBWalk k => x.1 ⟨j.1, hj⟩) hw'eq
            · have hjeq : j = ⟨k + 1, by omega⟩ := Fin.ext (show j.1 = k + 1 by have := j.2; omega)
              rw [hjeq, hlast]
          · intro x hx
            rcases x with ⟨w', e⟩
            have hwi' : w'.1 i' = d := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).1).2
            have hstep := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).2
            let w : X.NBWalk (k + 1) :=
              ⟨fun j => if h : j.1 < k + 1 then w'.1 ⟨j.1, h⟩ else e, by
                intro j
                by_cases hj1 : j.1 + 1 < k + 1
                · have hj0 : j.1 < k + 1 := by omega
                  simp only [hj1, hj0, ↓reduceDIte]
                  exact w'.2 ⟨j.1, by omega⟩
                · have hjeq : j.1 = k := by have := j.2; omega
                  have hj0 : j.1 < k + 1 := by omega
                  simp only [hj1, hj0, ↓reduceDIte]
                  have hfin : (⟨j.1, hj0⟩ : Fin (k + 1)) = ⟨k, by omega⟩ := Fin.ext hjeq
                  rw [hfin]
                  exact hstep⟩
            refine ⟨w, ?_, ?_⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [w, hi_lt, i', hwi']⟩
            · refine Sigma.ext ?_ (heq_of_eq (by simp [w]))
              apply Subtype.ext; funext j; simp [w, j.2]
          · intro w _
            unfold DartSystem.walkProb
            rw [mul_assoc]
            congr 1
            rw [Fin.prod_univ_castSucc]
            rfl
        rw [hsum_eq]
        have hinner : ∀ w' ∈ Finset.univ.filter (fun w' : X.NBWalk k => w'.1 i' = d),
            ∑ e ∈ Finset.univ.filter (fun e : X.D => X.src e = X.dst (w'.1 ⟨k, by omega⟩) ∧
                e ≠ X.rev (w'.1 ⟨k, by omega⟩)),
              X.walkProb w' * ((X.deg (X.dst (w'.1 ⟨k, by omega⟩)) - 1 : ℕ) : ℝ)⁻¹ =
            X.walkProb w' := by
          intro w' _
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : (Finset.univ.filter (fun e : X.D =>
              X.src e = X.dst (w'.1 ⟨k, by omega⟩) ∧ e ≠ X.rev (w'.1 ⟨k, by omega⟩))).card =
              X.deg (X.dst (w'.1 ⟨k, by omega⟩)) - 1 := by
            have heq : Finset.univ.filter (fun e : X.D =>
                X.src e = X.dst (w'.1 ⟨k, by omega⟩) ∧ e ≠ X.rev (w'.1 ⟨k, by omega⟩)) =
                (Finset.univ.filter (fun e : X.D => X.src e = X.dst (w'.1 ⟨k, by omega⟩))).erase
                  (X.rev (w'.1 ⟨k, by omega⟩)) := by
              ext e; simp [and_comm]
            rw [heq]
            have hmem : X.rev (w'.1 ⟨k, by omega⟩) ∈
                Finset.univ.filter (fun e : X.D => X.src e = X.dst (w'.1 ⟨k, by omega⟩)) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, X.src_rev _⟩
            have hc := Finset.card_erase_add_one hmem
            unfold DartSystem.deg
            omega
          rw [hcard]
          have hdeg3 : 3 ≤ X.deg (X.dst (w'.1 ⟨k, by omega⟩)) := X.min_deg _
          have hne0 : ((X.deg (X.dst (w'.1 ⟨k, by omega⟩)) - 1 : ℕ) : ℝ) ≠ 0 := by
            have : 0 < X.deg (X.dst (w'.1 ⟨k, by omega⟩)) - 1 := by omega
            exact_mod_cast this.ne'
          field_simp
        rw [Finset.sum_congr rfl hinner]
        exact X.walkProb_marginal hD k i' d

lemma DartSystem.sum_walkProb (X : DartSystem) (hD : 0 < Fintype.card X.D) (k : ℕ) :
    ∑ w : X.NBWalk k, X.walkProb w = 1 := by
  have hpart : ∑ w : X.NBWalk k, X.walkProb w =
      ∑ d : X.D, ∑ w ∈ Finset.univ.filter (fun w : X.NBWalk k => w.1 0 = d), X.walkProb w := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext w; simp
    · intro d₁ _ d₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro w h1 h2; simp only [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  rw [hpart]
  have h1 : ∀ d ∈ (Finset.univ : Finset X.D),
      ∑ w ∈ Finset.univ.filter (fun w : X.NBWalk k => w.1 0 = d), X.walkProb w =
        (Fintype.card X.D : ℝ)⁻¹ :=
    fun d _ => X.walkProb_marginal hD k 0 d
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hDne : (Fintype.card X.D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  exact mul_inv_cancel₀ hDne

lemma DartSystem.expected_walkLen (X : DartSystem) (hD : 0 < Fintype.card X.D)
    (len : X.D → ℕ) (k : ℕ) :
    ∑ w : X.NBWalk k, X.walkProb w * (∑ i : Fin (k + 1), (len (w.1 i) : ℝ)) =
      ((k + 1 : ℕ) : ℝ) * (Fintype.card X.D : ℝ)⁻¹ * ∑ d : X.D, (len d : ℝ) := by
  have h1 : ∑ w : X.NBWalk k, X.walkProb w * (∑ i : Fin (k + 1), (len (w.1 i) : ℝ)) =
      ∑ i : Fin (k + 1), ∑ w : X.NBWalk k, X.walkProb w * (len (w.1 i) : ℝ) := by
    trans ∑ w : X.NBWalk k, ∑ i : Fin (k + 1), X.walkProb w * (len (w.1 i) : ℝ)
    · refine Finset.sum_congr rfl (fun w _ => Finset.mul_sum _ _ _)
    · exact Finset.sum_comm
  rw [h1]
  have hstep : ∀ i : Fin (k + 1),
      ∑ w : X.NBWalk k, X.walkProb w * (len (w.1 i) : ℝ) =
        (Fintype.card X.D : ℝ)⁻¹ * ∑ d : X.D, (len d : ℝ) := by
    intro i
    have hpart : ∑ w : X.NBWalk k, X.walkProb w * (len (w.1 i) : ℝ) =
        ∑ d : X.D, ∑ w ∈ Finset.univ.filter (fun w : X.NBWalk k => w.1 i = d),
          X.walkProb w * (len (w.1 i) : ℝ) := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext w; simp
      · intro d₁ _ d₂ _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]
        intro w h1 h2; simp only [Finset.mem_filter] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
    rw [hpart, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    have hcongr : ∑ w ∈ Finset.univ.filter (fun w : X.NBWalk k => w.1 i = d),
        X.walkProb w * (len (w.1 i) : ℝ) =
        ∑ w ∈ Finset.univ.filter (fun w : X.NBWalk k => w.1 i = d), X.walkProb w * (len d : ℝ) := by
      refine Finset.sum_congr rfl (fun w hw => ?_)
      rw [(Finset.mem_filter.mp hw).2]
    rw [hcongr, ← Finset.sum_mul, X.walkProb_marginal hD k i d]
  simp only [hstep, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

end DartRandomWalk

section MooreTheorem

variable {S V : Type} [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]

/-- Alon-Hoory-Linial Moore bound: for any rev-closed `E : Finset (OrientedEdge Γ)`
    with `GirthGe Γ L` (`3 ≤ L`) and `E.card ≤ 2 * C_nat * L` (`1 ≤ C_nat`),
    its excess satisfies `E.card - 2 * (subVerts E).card ≤ 2 * qBound C_nat`. -/
theorem moore_excess_bound {Γ : LabeledGraph S V} {L C_nat : ℕ}
    (hL : 3 ≤ L) (hC : 1 ≤ C_nat) (hG : GirthGe Γ L)
    (E : Finset (OrientedEdge Γ))
    (hrev : ∀ e ∈ E, e.rev ∈ E)
    (hcard : E.card ≤ 2 * C_nat * L) :
    (E.card : ℤ) - 2 * ((subVerts E).card : ℤ) ≤ 2 * (qBound C_nat : ℤ) := by
  have hnoloop : ∀ e ∈ E, e.src ≠ e.dst := fun e _ => girthGe_three_no_loops hL hG e
  obtain ⟨E₀, hsub, hrev0, hdeg0, hex0⟩ := core_exists E.card E le_rfl hrev hnoloop
  refine le_trans hex0 ?_
  have hcard0 : E₀.card ≤ 2 * C_nat * L := le_trans (Finset.card_le_card hsub) hcard
  set V3 := (subVerts E₀).filter (fun u => 3 ≤ subDeg E₀ u)
  set D3 := E₀.filter (fun e => e.src ∈ V3)
  have hdeg2_V3 : ∀ u ∈ subVerts E₀, u ∉ V3 → subDeg E₀ u = 2 := by
    intro u hu hnot
    have hge := hdeg0 u hu
    have hlt : ¬ (3 ≤ subDeg E₀ u) := fun h3 => hnot (Finset.mem_filter.mpr ⟨hu, h3⟩)
    omega
  have hex_eq : (E₀.card : ℤ) - 2 * ((subVerts E₀).card : ℤ) ≤ (D3.card : ℤ) := by
    have hsum := sum_subDeg E₀
    have h1 : (E₀.card : ℤ) - 2 * ((subVerts E₀).card : ℤ) =
        ∑ u ∈ subVerts E₀, ((subDeg E₀ u : ℤ) - 2) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have : (∑ u ∈ subVerts E₀, (subDeg E₀ u : ℤ)) = (E₀.card : ℤ) := by exact_mod_cast hsum
      omega
    rw [h1]
    have hD3_card : D3.card = ∑ u ∈ V3, subDeg E₀ u := by
      unfold subDeg subOut
      rw [← Finset.card_biUnion]
      · congr 1; ext e; simp only [D3, Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · intro ⟨he, hV3⟩; exact ⟨e.src, hV3, he, rfl⟩
        · rintro ⟨u, hu, he, rfl⟩; exact ⟨he, hu⟩
      · intro u₁ _ u₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
        intro e h1 h2; simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
    have hD3_int : (D3.card : ℤ) = ∑ u ∈ V3, (subDeg E₀ u : ℤ) := by exact_mod_cast hD3_card
    rw [hD3_int]
    have hsplit : ∑ u ∈ subVerts E₀, ((subDeg E₀ u : ℤ) - 2) =
        ∑ u ∈ V3, ((subDeg E₀ u : ℤ) - 2) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) (fun u hu hnot => ?_)
      have h2 := hdeg2_V3 u hu hnot
      omega
    rw [hsplit]
    exact Finset.sum_le_sum (fun u _ => by omega)
  refine le_trans hex_eq ?_
  by_cases hD3_empty : D3 = ∅
  · simp [hD3_empty]
  have hD3_pos : 0 < D3.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hD3_empty)
  let revD3 : { e // e ∈ D3 } → { e // e ∈ D3 } := fun d =>
    have hdE := (Finset.mem_filter.mp d.2).1
    have hds := (Finset.mem_filter.mp d.2).2
    have hrl := trailTo_rev_last E₀ V3 hrev0 hdeg2_V3 hdE hds
    ⟨trailEndRev E₀ V3 d.1, Finset.mem_filter.mpr ⟨hrl.1, hrl.2.1⟩⟩
  have hrevD3_invol : ∀ d : { e // e ∈ D3 }, revD3 (revD3 d) = d := by
    intro d
    apply Subtype.ext
    exact trailEndRev_invol E₀ V3 hrev0 hdeg2_V3
      (Finset.mem_filter.mp d.2).1 (Finset.mem_filter.mp d.2).2
  have hrevD3_ne : ∀ d : { e // e ∈ D3 }, revD3 d ≠ d := by
    intro d heq
    have hrl := trailTo_rev_last E₀ V3 hrev0 hdeg2_V3
      (Finset.mem_filter.mp d.2).1 (Finset.mem_filter.mp d.2).2
    exact hrl.2.2.1 (congrArg Subtype.val heq)
  let X : DartSystem :=
    { D := { e // e ∈ D3 }
      finD := inferInstance
      decD := inferInstance
      V := { u // u ∈ V3 }
      finV := inferInstance
      decV := inferInstance
      src := fun d => ⟨d.1.src, (Finset.mem_filter.mp d.2).2⟩
      dst := fun d => ⟨(revD3 d).1.src, (Finset.mem_filter.mp (revD3 d).2).2⟩
      rev := revD3
      rev_invol := hrevD3_invol
      rev_ne := hrevD3_ne
      src_rev := fun _ => rfl
      dst_rev := fun d => by
        apply Subtype.ext
        change (revD3 (revD3 d)).1.src = d.1.src
        rw [hrevD3_invol]
      min_deg := fun v => by
        have hv3 : 3 ≤ subDeg E₀ v.1 := (Finset.mem_filter.mp v.2).2
        have hcard_eq : (Finset.univ.filter (fun d : { e // e ∈ D3 } =>
            (⟨d.1.src, (Finset.mem_filter.mp d.2).2⟩ : { u // u ∈ V3 }) = v)).card = subDeg E₀ v.1 := by
          unfold subDeg subOut
          refine Finset.card_bij (fun d _ => d.1) ?_ ?_ ?_
          · intro d hd
            have hsrc : d.1.src = v.1 := congrArg Subtype.val (Finset.mem_filter.mp hd).2
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp d.2).1, hsrc⟩
          · intro a _ b _ h; exact Subtype.ext h
          · intro e he
            have heE := (Finset.mem_filter.mp he).1
            have hesrc := (Finset.mem_filter.mp he).2
            refine ⟨⟨e, Finset.mem_filter.mpr ⟨heE, hesrc ▸ v.2⟩⟩, ?_, rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext hesrc⟩
        rw [hcard_eq]; exact hv3 }
  have hXcardD : Fintype.card X.D = D3.card := Fintype.card_coe D3
  have hXcardV : Fintype.card X.V = V3.card := Fintype.card_coe V3
  obtain ⟨q, hq_eq⟩ := X.card_D_even
  have hD3_2q : D3.card = 2 * q := by omega
  have hq_pos : 1 ≤ q := by omega
  have hV3_le_q : V3.card ≤ q := by
    have hsumV3 : 3 * V3.card ≤ D3.card := by
      have h1 : 3 * V3.card = ∑ _u ∈ V3, 3 := by simp [mul_comm]
      have h2 : ∑ u ∈ V3, 3 ≤ ∑ u ∈ V3, subDeg E₀ u :=
        Finset.sum_le_sum (fun u hu => (Finset.mem_filter.mp hu).2)
      have h3 : ∑ u ∈ V3, subDeg E₀ u = D3.card := by
        unfold subDeg subOut
        rw [← Finset.card_biUnion]
        · congr 1; ext e; simp only [D3, Finset.mem_biUnion, Finset.mem_filter]
          constructor
          · rintro ⟨u, hu, he, rfl⟩; exact ⟨he, hu⟩
          · intro ⟨he, hV3⟩; exact ⟨e.src, hV3, he, rfl⟩
        · intro u₁ _ u₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
          intro e h1 h2; simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
      omega
    omega
  set k : ℕ := Nat.log 2 q + 1
  let dLen : X.D → ℕ := fun d => (trailTo E₀ V3 d.1).length
  let wLen : X.NBWalk k → ℕ := fun w => ∑ i : Fin (k + 1), dLen (w.1 i)
  have hsum_dLen : ∑ d : X.D, dLen d ≤ 2 * C_nat * L := by
    have h1 : ∑ d : X.D, dLen d = ∑ d ∈ D3, (trailTo E₀ V3 d).length :=
      Finset.sum_coe_sort D3 (fun d => (trailTo E₀ V3 d).length)
    rw [h1]
    exact le_trans (sum_trailTo_length_le E₀ V3 hrev0 hdeg2_V3) hcard0
  have hexp : ∑ w : X.NBWalk k, X.walkProb w * (wLen w : ℝ) ≤
      ((k + 1 : ℕ) : ℝ) * (C_nat : ℝ) * (L : ℝ) / (q : ℝ) := by
    have h2 : ∀ w : X.NBWalk k, (wLen w : ℝ) = ∑ i : Fin (k + 1), (dLen (w.1 i) : ℝ) := by
      intro w; simp [wLen]
    simp_rw [h2]
    rw [X.expected_walkLen (hXcardD.symm ▸ hD3_pos) dLen k]
    have hsum_r : ∑ d : X.D, (dLen d : ℝ) ≤ 2 * (C_nat : ℝ) * (L : ℝ) := by
      have : (∑ d : X.D, (dLen d : ℝ)) = ((∑ d : X.D, dLen d : ℕ) : ℝ) := by push_cast; rfl
      rw [this]
      exact_mod_cast hsum_dLen
    have hD_r : (Fintype.card X.D : ℝ) = 2 * (q : ℝ) := by
      rw [hXcardD, hD3_2q]; push_cast; ring
    rw [hD_r]
    have hq_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
    calc ((k + 1 : ℕ) : ℝ) * (2 * (q : ℝ))⁻¹ * ∑ d : X.D, (dLen d : ℝ)
        ≤ ((k + 1 : ℕ) : ℝ) * (2 * (q : ℝ))⁻¹ * (2 * (C_nat : ℝ) * (L : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_r (by positivity)
      _ = ((k + 1 : ℕ) : ℝ) * (C_nat : ℝ) * (L : ℝ) / (q : ℝ) := by field_simp
  let B : ℝ := 2 * ((k + 1 : ℕ) : ℝ) * (C_nat : ℝ) * (L : ℝ) / (q : ℝ)
  let Good : Finset (X.NBWalk k) := Finset.univ.filter (fun w => (wLen w : ℝ) ≤ B)
  have hGood_prob : (1 / 2 : ℝ) ≤ ∑ w ∈ Good, X.walkProb w := by
    let Bad : Finset (X.NBWalk k) := Finset.univ.filter (fun w => ¬ ((wLen w : ℝ) ≤ B))
    have htot := X.sum_walkProb (hXcardD.symm ▸ hD3_pos) k
    have hpart : ∑ w ∈ Good, X.walkProb w + ∑ w ∈ Bad, X.walkProb w = 1 := by
      rw [← Finset.sum_union]
      · have hunion : Good ∪ Bad = Finset.univ := by
          ext w; simp only [Good, Bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          simp only [iff_true]
          exact em _
        rw [hunion]; exact htot
      · rw [Finset.disjoint_left]; intro w h1 h2
        simp only [Good, Bad, Finset.mem_filter] at h1 h2; exact h2.2 h1.2
    have hB_pos : 0 < B := by
      have hq_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
      have hC_r : (0 : ℝ) < (C_nat : ℝ) := by exact_mod_cast hC
      have hL_r : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
      dsimp only [B]; positivity
    have hBad : B * ∑ w ∈ Bad, X.walkProb w ≤ ∑ w : X.NBWalk k, X.walkProb w * (wLen w : ℝ) := by
      rw [Finset.mul_sum]
      calc ∑ w ∈ Bad, B * X.walkProb w
          ≤ ∑ w ∈ Bad, X.walkProb w * (wLen w : ℝ) := by
            refine Finset.sum_le_sum (fun w hw => ?_)
            have hgt : B < (wLen w : ℝ) := lt_of_not_ge (Finset.mem_filter.mp hw).2
            rw [mul_comm B]
            exact mul_le_mul_of_nonneg_left (le_of_lt hgt) (X.walkProb_nonneg w)
        _ ≤ ∑ w : X.NBWalk k, X.walkProb w * (wLen w : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg (fun w =>
              mul_nonneg (X.walkProb_nonneg w) (Nat.cast_nonneg _))
    have hBad_half : ∑ w ∈ Bad, X.walkProb w ≤ 1 / 2 := by
      have hle : B * ∑ w ∈ Bad, X.walkProb w ≤ B / 2 := by
        calc B * ∑ w ∈ Bad, X.walkProb w
            ≤ ((k + 1 : ℕ) : ℝ) * (C_nat : ℝ) * (L : ℝ) / (q : ℝ) := le_trans hBad hexp
          _ = B / 2 := by dsimp only [B]; ring
      nlinarith
    linarith
  have hGood_card : q * 2 ^ k ≤ Good.card := by
    have hupper : ∑ w ∈ Good, X.walkProb w ≤ (Good.card : ℝ) * ((2 * (q : ℝ))⁻¹ * ((2 : ℝ)⁻¹) ^ k) := by
      calc ∑ w ∈ Good, X.walkProb w
          ≤ ∑ _w ∈ Good, ((Fintype.card X.D : ℝ)⁻¹ * ((2 : ℝ)⁻¹) ^ k) :=
            Finset.sum_le_sum (fun w _ => X.walkProb_le w)
        _ = (Good.card : ℝ) * ((2 * (q : ℝ))⁻¹ * ((2 : ℝ)⁻¹) ^ k) := by
            rw [Finset.sum_const, nsmul_eq_mul, hXcardD, hD3_2q]; push_cast; ring
    have hle : (1 / 2 : ℝ) ≤ (Good.card : ℝ) * ((2 * (q : ℝ))⁻¹ * ((2 : ℝ)⁻¹) ^ k) :=
      le_trans hGood_prob hupper
    have hq_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hreal : (q : ℝ) * (2 : ℝ) ^ k ≤ (Good.card : ℝ) := by
      have hmul : (1 / 2 : ℝ) * (2 * (q : ℝ) * (2 : ℝ) ^ k) ≤
          (Good.card : ℝ) * ((2 * (q : ℝ))⁻¹ * ((2 : ℝ)⁻¹) ^ k) * (2 * (q : ℝ) * (2 : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_right hle (by positivity)
      have hsimp : (Good.card : ℝ) * ((2 * (q : ℝ))⁻¹ * ((2 : ℝ)⁻¹) ^ k) * (2 * (q : ℝ) * (2 : ℝ) ^ k) =
          (Good.card : ℝ) := by
        rw [inv_pow]; field_simp
      linarith
    exact_mod_cast hreal
  have hcard_lt : Fintype.card (X.V × X.V) < Good.card := by
    rw [Fintype.card_prod, hXcardV]
    have h2k : q < 2 ^ k := Nat.lt_pow_succ_log_self (by omega) q
    have hVsq : V3.card * V3.card ≤ q * q := Nat.mul_le_mul hV3_le_q hV3_le_q
    have hqsq : q * q < q * 2 ^ k := Nat.mul_lt_mul_of_pos_left h2k hq_pos
    omega
  let endpoints : { w // w ∈ Good } → X.V × X.V :=
    fun w => (X.src (w.1.1 0), X.dst (w.1.1 ⟨k, by omega⟩))
  have hcard_lt' : Fintype.card (X.V × X.V) < Fintype.card { w // w ∈ Good } := by
    rw [Fintype.card_coe]; exact hcard_lt
  obtain ⟨w₁, w₂, hne_w, hend_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt endpoints hcard_lt'
  let expand : X.NBWalk k → List (OrientedEdge Γ) :=
    fun w => (List.finRange (k + 1)).flatMap (fun i => trailTo E₀ V3 (w.1 i).1)
  have hexpand_len : ∀ w : X.NBWalk k, (expand w).length = wLen w := by
    intro w
    simp only [expand, wLen, dLen, List.length_flatMap]
    rw [← Fin.sum_univ_def]
  have hexpand_imm : ∀ w : X.NBWalk k,
      IsImmersedPath Γ (expand w) ∧
      (∀ h : 0 < (expand w).length, ((expand w)[0]'h).src = (X.src (w.1 0)).1) ∧
      (∀ h : 0 < (expand w).length,
        ((expand w)[(expand w).length - 1]'(Nat.sub_lt h Nat.zero_lt_one)).dst =
        (X.dst (w.1 ⟨k, by omega⟩)).1) := by
    intro w
    suffices hinit : ∀ (m : ℕ) (hm : m < k + 1),
        let p := ((List.finRange (k + 1)).take (m + 1)).flatMap (fun i => trailTo E₀ V3 (w.1 i).1)
        IsImmersedPath Γ p ∧
        (∀ h : 0 < p.length, (p[0]'h).src = (X.src (w.1 0)).1) ∧
        (∀ h : 0 < p.length,
          (p[p.length - 1]'(Nat.sub_lt h Nat.zero_lt_one)).dst = (X.dst (w.1 ⟨m, hm⟩)).1) ∧
        (∀ h : 0 < p.length,
          p[p.length - 1]'(Nat.sub_lt h Nat.zero_lt_one) = (X.rev (w.1 ⟨m, hm⟩)).1.rev) by
      have hfull := hinit k (by omega)
      have htake : (List.finRange (k + 1)).take (k + 1) = List.finRange (k + 1) :=
        List.take_of_length_le (by simp)
      rw [htake] at hfull
      exact ⟨hfull.1, hfull.2.1, hfull.2.2.1⟩
    intro m
    induction m with
    | zero =>
      intro hm
      have htake1 : (List.finRange (k + 1)).take 1 = [0] := by
        rw [List.take_one, List.head?_eq_getElem?]
        simp
      simp only [htake1, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have hdE := (Finset.mem_filter.mp (w.1 0).2).1
      have hds := (Finset.mem_filter.mp (w.1 0).2).2
      have hspec := trailTo_spec E₀ V3 hrev0 hdeg2_V3 hdE hds
      refine ⟨hspec.1, fun h => by rw [hspec.2.2.1 h], ?_, ?_⟩
      · intro h
        change ((trailTo E₀ V3 (w.1 0).1)[(trailTo E₀ V3 (w.1 0).1).length - 1]'_).dst =
          (trailEndRev E₀ V3 (w.1 0).1).src
        rfl
      · intro h
        change (trailTo E₀ V3 (w.1 0).1)[(trailTo E₀ V3 (w.1 0).1).length - 1]'_ =
          (trailEndRev E₀ V3 (w.1 0).1).rev
        unfold trailEndRev
        rw [OrientedEdge.rev_rev]
    | succ m ih =>
      intro hm
      have hih := ih (by omega)
      have htake_s : (List.finRange (k + 1)).take (m + 1 + 1) =
          (List.finRange (k + 1)).take (m + 1) ++ [⟨m + 1, hm⟩] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]
        simp
      simp only [htake_s, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      let p1 := ((List.finRange (k + 1)).take (m + 1)).flatMap (fun i => trailTo E₀ V3 (w.1 i).1)
      let p2 := trailTo E₀ V3 (w.1 ⟨m + 1, hm⟩).1
      have hdE := (Finset.mem_filter.mp (w.1 ⟨m + 1, hm⟩).2).1
      have hds := (Finset.mem_filter.mp (w.1 ⟨m + 1, hm⟩).2).2
      have hspec := trailTo_spec E₀ V3 hrev0 hdeg2_V3 hdE hds
      have hp1_pos : 0 < p1.length := List.length_pos_iff.mpr hih.1.1.1
      have hp2_pos : 0 < p2.length := trailTo_length_pos E₀ V3 _
      have hstep := w.2 ⟨m, by omega⟩
      have hjoin_src : (p2[0]'hp2_pos).src = (p1[p1.length - 1]'(Nat.sub_lt hp1_pos Nat.zero_lt_one)).dst := by
        rw [hspec.2.2.1 hp2_pos, hih.2.2.1 hp1_pos]
        exact congrArg Subtype.val hstep.1
      have hjoin_imm : (p2[0]'hp2_pos).letter ≠
          invLetter (p1[p1.length - 1]'(Nat.sub_lt hp1_pos Nat.zero_lt_one)).letter := by
        rw [hspec.2.2.1 hp2_pos, hih.2.2.2 hp1_pos]
        intro hl
        apply hstep.2
        apply Subtype.ext
        have hsrc : (w.1 ⟨m + 1, hm⟩).1.src = (X.rev (w.1 ⟨m, by omega⟩)).1.src :=
          congrArg Subtype.val hstep.1
        have hlet : (w.1 ⟨m + 1, hm⟩).1.letter = (X.rev (w.1 ⟨m, by omega⟩)).1.letter := by
          simpa [OrientedEdge.rev] using hl
        exact OrientedEdge.ext hsrc hlet
      have hlen_app : (p1 ++ p2).length = p1.length + p2.length := List.length_append
      have hp2_len : (trailTo E₀ V3 (w.1 ⟨m + 1, hm⟩).1).length = p2.length := rfl
      change IsImmersedPath Γ (p1 ++ p2) ∧
        (∀ h : 0 < (p1 ++ p2).length, ((p1 ++ p2)[0]'h).src = (X.src (w.1 0)).1) ∧
        (∀ h : 0 < (p1 ++ p2).length,
          ((p1 ++ p2)[(p1 ++ p2).length - 1]'(Nat.sub_lt h Nat.zero_lt_one)).dst =
          (X.dst (w.1 ⟨m + 1, hm⟩)).1) ∧
        (∀ h : 0 < (p1 ++ p2).length,
          (p1 ++ p2)[(p1 ++ p2).length - 1]'(Nat.sub_lt h Nat.zero_lt_one) =
          (X.rev (w.1 ⟨m + 1, hm⟩)).1.rev)
      refine ⟨⟨⟨List.append_ne_nil_of_left_ne_nil hih.1.1.1 _, ?_⟩, ?_⟩, ?_, ?_, ?_⟩
      · intro i hi
        by_cases h1 : i + 1 < p1.length
        · rw [List.getElem_append_left h1, List.getElem_append_left (Nat.lt_of_succ_lt h1)]
          exact hih.1.1.2 i h1
        · by_cases h2 : i < p1.length
          · rw [List.getElem_append_right (by omega), List.getElem_append_left h2]
            rw [getElem_congr_idx (show i + 1 - p1.length = 0 by omega) (by omega),
              getElem_congr_idx (show i = p1.length - 1 by omega) h2]
            exact hjoin_src
          · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
            rw [getElem_congr_idx (show i + 1 - p1.length = (i - p1.length) + 1 by omega) (by omega)]
            exact hspec.1.1.2 (i - p1.length) (by omega)
      · intro i hi
        by_cases h1 : i + 1 < p1.length
        · rw [List.getElem_append_left h1, List.getElem_append_left (Nat.lt_of_succ_lt h1)]
          exact hih.1.2 i h1
        · by_cases h2 : i < p1.length
          · rw [List.getElem_append_right (by omega), List.getElem_append_left h2]
            rw [getElem_congr_idx (show i + 1 - p1.length = 0 by omega) (by omega),
              getElem_congr_idx (show i = p1.length - 1 by omega) h2]
            exact hjoin_imm
          · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
            rw [getElem_congr_idx (show i + 1 - p1.length = (i - p1.length) + 1 by omega) (by omega)]
            exact hspec.1.2 (i - p1.length) (by omega)
      · intro hpos
        rw [List.getElem_append_left hp1_pos]
        exact hih.2.1 hp1_pos
      · intro hpos
        rw [List.getElem_append_right (by omega)]
        rw [getElem_congr_idx (show (p1 ++ p2).length - 1 - p1.length = p2.length - 1 by omega) (by omega)]
        rfl
      · intro hpos
        rw [List.getElem_append_right (by omega)]
        rw [getElem_congr_idx (show (p1 ++ p2).length - 1 - p1.length = p2.length - 1 by omega) (by omega)]
        change p2[p2.length - 1]'(Nat.sub_lt hp2_pos Nat.zero_lt_one) = (trailEndRev E₀ V3 (w.1 ⟨m + 1, hm⟩).1).rev
        unfold trailEndRev
        rw [OrientedEdge.rev_rev]
  have hexpand_ne : expand w₁.1 ≠ expand w₂.1 := by
    intro heq
    apply hne_w
    apply Subtype.ext; apply Subtype.ext; funext i
    suffices h : ∀ (m : ℕ) (hm : m < k + 1),
        w₁.1.1 ⟨m, hm⟩ = w₂.1.1 ⟨m, hm⟩ ∧
        ((List.finRange (k + 1)).drop (m + 1)).flatMap (fun j => trailTo E₀ V3 (w₁.1.1 j).1) =
        ((List.finRange (k + 1)).drop (m + 1)).flatMap (fun j => trailTo E₀ V3 (w₂.1.1 j).1) by
      exact (h i.1 i.2).1
    intro m
    induction m with
    | zero =>
      intro hm
      have hfr : List.finRange (k + 1) = ⟨0, hm⟩ :: (List.finRange (k + 1)).drop 1 := by
        simpa using List.drop_eq_getElem_cons (l := List.finRange (k + 1)) (i := 0) (by simp)
      have heq' := heq
      dsimp only [expand] at heq'
      rw [hfr, List.flatMap_cons, List.flatMap_cons] at heq'
      have hp1 := trailTo_spec E₀ V3 hrev0 hdeg2_V3 (Finset.mem_filter.mp (w₁.1.1 ⟨0, hm⟩).2).1
        (Finset.mem_filter.mp (w₁.1.1 ⟨0, hm⟩).2).2
      have hp2 := trailTo_spec E₀ V3 hrev0 hdeg2_V3 (Finset.mem_filter.mp (w₂.1.1 ⟨0, hm⟩).2).1
        (Finset.mem_filter.mp (w₂.1.1 ⟨0, hm⟩).2).2
      have hpos1 := trailTo_length_pos E₀ V3 (w₁.1.1 ⟨0, hm⟩).1
      have hpos2 := trailTo_length_pos E₀ V3 (w₂.1.1 ⟨0, hm⟩).1
      have h0 : (w₁.1.1 ⟨0, hm⟩).1 = (w₂.1.1 ⟨0, hm⟩).1 := by
        have hget0 := congrArg (fun l => l[0]?) heq'
        rw [List.getElem?_append_left hpos1, List.getElem?_append_left hpos2,
          List.getElem?_eq_getElem hpos1, List.getElem?_eq_getElem hpos2, Option.some.injEq,
          hp1.2.2.1 hpos1, hp2.2.2.1 hpos2] at hget0
        exact hget0
      have hw0 : w₁.1.1 ⟨0, hm⟩ = w₂.1.1 ⟨0, hm⟩ := Subtype.ext h0
      rw [hw0] at heq'
      exact ⟨hw0, List.append_cancel_left heq'⟩
    | succ m ih =>
      intro hm
      have hih := ih (by omega)
      have hfr : (List.finRange (k + 1)).drop (m + 1) =
          ⟨m + 1, hm⟩ :: (List.finRange (k + 1)).drop (m + 1 + 1) := by
        rw [List.drop_eq_getElem_cons (by simp; omega)]
        simp
      have heq' := hih.2
      rw [hfr, List.flatMap_cons, List.flatMap_cons] at heq'
      have hp1 := trailTo_spec E₀ V3 hrev0 hdeg2_V3 (Finset.mem_filter.mp (w₁.1.1 ⟨m + 1, hm⟩).2).1
        (Finset.mem_filter.mp (w₁.1.1 ⟨m + 1, hm⟩).2).2
      have hp2 := trailTo_spec E₀ V3 hrev0 hdeg2_V3 (Finset.mem_filter.mp (w₂.1.1 ⟨m + 1, hm⟩).2).1
        (Finset.mem_filter.mp (w₂.1.1 ⟨m + 1, hm⟩).2).2
      have hpos1 := trailTo_length_pos E₀ V3 (w₁.1.1 ⟨m + 1, hm⟩).1
      have hpos2 := trailTo_length_pos E₀ V3 (w₂.1.1 ⟨m + 1, hm⟩).1
      have h0 : (w₁.1.1 ⟨m + 1, hm⟩).1 = (w₂.1.1 ⟨m + 1, hm⟩).1 := by
        have hget0 := congrArg (fun l => l[0]?) heq'
        rw [List.getElem?_append_left hpos1, List.getElem?_append_left hpos2,
          List.getElem?_eq_getElem hpos1, List.getElem?_eq_getElem hpos2, Option.some.injEq,
          hp1.2.2.1 hpos1, hp2.2.2.1 hpos2] at hget0
        exact hget0
      have hwm : w₁.1.1 ⟨m + 1, hm⟩ = w₂.1.1 ⟨m + 1, hm⟩ := Subtype.ext h0
      rw [hwm] at heq'
      exact ⟨hwm, List.append_cancel_left heq'⟩
  have hi1 := hexpand_imm w₁.1
  have hi2 := hexpand_imm w₂.1
  obtain ⟨γ, hγcyc, hγlen⟩ := cyclicallyImmersed_of_two_immersed
    ((expand w₁.1).length + (expand w₂.1).length) (expand w₁.1) (expand w₂.1) le_rfl
    hi1.1 hi2.1 hexpand_ne
    (fun h1 h2 => by
      rw [hi1.2.1 h1, hi2.2.1 h2]
      exact congrArg (fun p : X.V × X.V => p.1.1) hend_eq)
    (fun h1 h2 => by
      rw [hi1.2.2 h1, hi2.2.2 h2]
      exact congrArg (fun p : X.V × X.V => p.2.1) hend_eq)
  have hL_le : L ≤ γ.length := hG γ hγcyc
  have hw1_le : (wLen w₁.1 : ℝ) ≤ B := (Finset.mem_filter.mp w₁.2).2
  have hw2_le : (wLen w₂.1 : ℝ) ≤ B := (Finset.mem_filter.mp w₂.2).2
  have hL_le_2B : (L : ℝ) ≤ 2 * B := by
    have hlen_nat : L ≤ wLen w₁.1 + wLen w₂.1 := by
      rw [← hexpand_len w₁.1, ← hexpand_len w₂.1]
      exact le_trans hL_le hγlen
    have hlen_r : (L : ℝ) ≤ (wLen w₁.1 : ℝ) + (wLen w₂.1 : ℝ) := by exact_mod_cast hlen_nat
    linarith
  have hq_le : q ≤ 4 * C_nat * (Nat.log 2 q + 2) := by
    have hq_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
    have hL_r : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    have hreal : (q : ℝ) ≤ 4 * (C_nat : ℝ) * ((k + 1 : ℕ) : ℝ) := by
      have hmul : (L : ℝ) * (q : ℝ) ≤ 2 * B * (q : ℝ) :=
        mul_le_mul_of_nonneg_right hL_le_2B (le_of_lt hq_r)
      have h2B : 2 * B * (q : ℝ) = 4 * ((k + 1 : ℕ) : ℝ) * (C_nat : ℝ) * (L : ℝ) := by
        dsimp only [B]; field_simp; ring
      rw [h2B] at hmul
      nlinarith
    have hk1 : k + 1 = Nat.log 2 q + 2 := rfl
    rw [hk1] at hreal
    exact_mod_cast hreal
  have hq_lt := nat_moore_q_lt C_nat q hC hq_le
  rw [hD3_2q]
  omega

end MooreTheorem

end Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M6PatternBound
