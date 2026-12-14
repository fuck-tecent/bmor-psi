import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound.DworkFrobeniusSplittingSeries

/- Adapted from Google DeepMind formal-papers under Apache-2.0.
   https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/NumberTheory/LanglandsTrace/DeligneBound/DworkFrobeniusOp.lean
   https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/LICENSE
-/

noncomputable section

namespace Dwork

open Filter Topology
open scoped BigOperators NNReal

section AlphaOps

private def dworkThetaSeriesQStep (p n : ℕ) [Fact p.Prime] (s : ℤˣ) :
    (d : ℕ) → DworkSpace p n (dworkCQ p d) → DworkSpace p n (dworkCQ p (d + 1)) :=
  fun d => Nat.casesOn (motive := fun k =>
      DworkSpace p n (dworkCQ p k) → DworkSpace p n (dworkCQ p (k + 1))) d
    (fun _ => dworkThetaSeries (p := p) (n := n) (ρ := dworkC p) dworkC_lt_inv_sub_one s)
    (fun k previous =>
      let restricted := DworkSpace.restrict (p := p) (n := n)
        (le_of_eq (p_mul_dworkCQ_succ p (Nat.succ_pos k))) previous
      let frobenius := dworkFrob (p := p) (n := n) (ρ := dworkCQ p (k + 2))
        p (Fact.out : p.Prime).pos restricted
      let theta := DworkSpace.restrict (p := p) (n := n) (dworkCQ_le_dworkC p (k + 2))
        (dworkThetaSeries (p := p) (n := n) (ρ := dworkC p) dworkC_lt_inv_sub_one s)
      frobenius * theta)

def dworkThetaSeriesQ (p n : ℕ) [Fact p.Prime] (s : ℤˣ) :
    (d : ℕ) → DworkSpace p n (dworkCQ p d) :=
  Nat.rec (motive := fun d => DworkSpace p n (dworkCQ p d)) 1 (dworkThetaSeriesQStep p n s)

@[simp] lemma dworkThetaSeriesQ_zero (p n : ℕ) [Fact p.Prime] (s : ℤˣ) :
    dworkThetaSeriesQ p n s 0 = 1 := rfl

@[simp] lemma dworkThetaSeriesQ_one (p n : ℕ) [Fact p.Prime] (s : ℤˣ) :
    dworkThetaSeriesQ p n s 1 = dworkThetaSeries dworkC_lt_inv_sub_one s := rfl

lemma dworkThetaSeriesQ_succ (p n : ℕ) [Fact p.Prime] (s : ℤˣ) {d : ℕ} (hd : 1 ≤ d) :
    dworkThetaSeriesQ p n s (d + 1) =
      dworkFrob (p := p) (n := n) (ρ := dworkCQ p (d + 1)) p (Fact.out : p.Prime).pos
          (DworkSpace.restrict (p := p) (n := n) (le_of_eq (p_mul_dworkCQ_succ p hd))
            (dworkThetaSeriesQ p n s d)) *
        DworkSpace.restrict (p := p) (n := n) (dworkCQ_le_dworkC p (d + 1))
          (dworkThetaSeries (p := p) (n := n) (ρ := dworkC p) dworkC_lt_inv_sub_one s) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0); rfl

private lemma eval_dwork_restrict {p n : ℕ} [Fact p.Prime] {ρ₁ ρ₂ : ℝ}
    (h : ρ₁ ≤ ρ₂) (x : Fin n → ℂ_[p])
    (hx₁ : ∀ j, ‖x j‖ ≤ (p : ℝ) ^ ρ₁) (hx₂ : ∀ j, ‖x j‖ ≤ (p : ℝ) ^ ρ₂)
    (f : DworkSpace p n ρ₂) :
    DworkSpace.eval x hx₁ (DworkSpace.restrict h f) = DworkSpace.eval x hx₂ f := rfl

set_option maxHeartbeats 4000000 in
lemma eval_dworkThetaSeriesQ (p n : ℕ) [Fact p.Prime] (s : ℤˣ) (d : ℕ)
    (x : Fin n → ℂ_[p]) (hx : ∀ j, ‖x j‖ ≤ (p : ℝ) ^ (dworkCQ p d)) :
    DworkSpace.eval x hx (dworkThetaSeriesQ p n s d) =
      ∏ r ∈ Finset.range d, ∏ j : Fin n, dworkThetaSigned p s (x j ^ (p ^ r)) := by
  induction d generalizing x with
  | zero => rw [dworkThetaSeriesQ_zero, map_one, Finset.range_zero, Finset.prod_empty]
  | succ d ih =>
      cases d with
      | zero =>
          have hx' : ∀ j, ‖x j‖ ≤ (p : ℝ) ^ dworkC p := hx
          exact (eval_dworkThetaSeries dworkC_lt_inv_sub_one s x hx').trans (by simp)
      | succ d =>
          have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
          have hx' : ∀ j, ‖x j ^ p‖ ≤ (p : ℝ) ^ (dworkCQ p (d + 1)) := fun j => by
            rw [norm_pow, ← p_mul_dworkCQ_succ p (Nat.succ_pos d), mul_comm, Real.rpow_mul hp.le,
              Real.rpow_natCast]
            exact pow_le_pow_left₀ (norm_nonneg _) (hx j) p
          have hx0 : ∀ j, ‖x j‖ ≤ (p : ℝ) ^ (dworkC p) := fun j =>
            (hx j).trans (Real.rpow_le_rpow_of_exponent_le
              (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) (dworkCQ_le_dworkC p (d + 2)))
          rw [dworkThetaSeriesQ_succ p n s (Nat.succ_pos d), map_mul,
            eval_dworkFrob (p := p) (n := n) (ρ := dworkCQ p (d + 2))
              p (Fact.out : p.Prime).pos x hx,
            eval_dwork_restrict (le_of_eq (p_mul_dworkCQ_succ p (Nat.succ_pos d)))
              (fun j => x j ^ p) _ hx' (dworkThetaSeriesQ p n s (d + 1)),
            eval_dwork_restrict (dworkCQ_le_dworkC p (d + 2)) x hx hx0
              (dworkThetaSeries (p := p) (n := n) (ρ := dworkC p) dworkC_lt_inv_sub_one s)]
          rw [ih (fun j => x j ^ p) hx', eval_dworkThetaSeries dworkC_lt_inv_sub_one s x hx0]
          symm
          rw [Finset.prod_range_succ']
          simp only [pow_zero, pow_one, ← pow_mul, ← pow_succ']

def dworkAlphaPShift (p m : ℕ) [Fact p.Prime] (s : ℤˣ) (r : ℕ) :
    DworkSpace p (m + 1) ((p : ℝ) * dworkC p) →L[ℂ_[p]]
      DworkSpace p (m + 1) ((p : ℝ) * dworkC p) :=
  (dworkUpShift p (Fact.out : p.Prime).pos r).comp
    ((DworkSpace.mulLeftCLM (dworkThetaSeries dworkC_lt_inv_sub_one s)).comp
      (DworkSpace.restrictCLM dworkC_le_p_mul_dworkC))

def dworkAlphaP (p m : ℕ) [Fact p.Prime] (s : ℤˣ) :
    DworkSpace p (m + 1) ((p : ℝ) * dworkC p) →L[ℂ_[p]]
      DworkSpace p (m + 1) ((p : ℝ) * dworkC p) :=
  dworkAlphaPShift p m s 0

lemma dworkAlphaP_eq_shift_zero (p m : ℕ) [Fact p.Prime] (s : ℤˣ) :
    dworkAlphaP p m s = dworkAlphaPShift p m s 0 := rfl

@[simp] lemma dworkAlphaPShift_apply (p m : ℕ) [Fact p.Prime] (s : ℤˣ) (r : ℕ)
    (f : DworkSpace p (m + 1) ((p : ℝ) * dworkC p)) :
    dworkAlphaPShift p m s r f =
      dworkUpShift p (Fact.out : p.Prime).pos r
        (dworkThetaSeries dworkC_lt_inv_sub_one s *
          DworkSpace.restrict dworkC_le_p_mul_dworkC f) := rfl

@[simp] lemma dworkAlphaP_apply (p m : ℕ) [Fact p.Prime] (s : ℤˣ)
    (f : DworkSpace p (m + 1) ((p : ℝ) * dworkC p)) :
    dworkAlphaP p m s f =
      dworkUp p (Fact.out : p.Prime).pos
        (dworkThetaSeries dworkC_lt_inv_sub_one s *
          DworkSpace.restrict dworkC_le_p_mul_dworkC f) := rfl

def dworkAlphaQShift (p m : ℕ) [Fact p.Prime] (s : ℤˣ) {d : ℕ} (hd : 1 ≤ d) (r : ℕ) :
    DworkSpace p (m + 1) ((p : ℝ) * dworkC p) →L[ℂ_[p]]
      DworkSpace p (m + 1) ((p : ℝ) * dworkC p) :=
  (DworkSpace.restrictCLM (le_of_eq (pow_mul_dworkCQ p hd).symm)).comp
    ((dworkUpShift (p ^ d) (Nat.pow_pos (Fact.out : p.Prime).pos) r).comp
      ((DworkSpace.mulLeftCLM (dworkThetaSeriesQ p (m + 1) s d)).comp
        (DworkSpace.restrictCLM (dworkCQ_le_p_mul_dworkC p d))))

@[simp] lemma coeff_dworkAlphaQShift (p m : ℕ) [Fact p.Prime] (s : ℤˣ) {d : ℕ} (hd : 1 ≤ d)
    (r : ℕ) (f : DworkSpace p (m + 1) ((p : ℝ) * dworkC p)) (v : Fin (m + 1) → ℕ) :
    (dworkAlphaQShift p m s hd r f).coeff v =
      (dworkThetaSeriesQ p (m + 1) s d *
        DworkSpace.restrict (dworkCQ_le_p_mul_dworkC p d) f).coeff (fun j => p ^ d * v j + r) := rfl

lemma dworkAlphaQShift_one (p m : ℕ) [Fact p.Prime] (s : ℤˣ) (r : ℕ) :
    dworkAlphaQShift p m s (le_refl 1) r = dworkAlphaPShift p m s r := by
  apply ContinuousLinearMap.ext
  intro f
  apply DworkSpace.ext
  intro v
  simp only [coeff_dworkAlphaQShift, dworkAlphaPShift_apply, coeff_dworkUpShift, pow_one,
    dworkThetaSeriesQ_one]
  rfl

private lemma dwork_restrict_mul_comp {p n : ℕ} [Fact p.Prime] {ρ₀ ρ₁ ρ₂ : ℝ}
    (h₀₁ : ρ₀ ≤ ρ₁) (h₁₂ : ρ₁ ≤ ρ₂) (h₀₂ : ρ₀ ≤ ρ₂)
    (a : DworkSpace p n ρ₁) (b : DworkSpace p n ρ₂) :
    DworkSpace.restrict h₀₁ a * DworkSpace.restrict h₀₂ b =
      DworkSpace.restrict h₀₁ (a * DworkSpace.restrict h₁₂ b) := by
  have hcomp : DworkSpace.restrict h₀₁ (DworkSpace.restrict h₁₂ b) =
      DworkSpace.restrict h₀₂ b := DworkSpace.ext fun _ => rfl
  rw [map_mul, hcomp]

private lemma coeff_dwork_mul_upShift_restrict {p n : ℕ} [Fact p.Prime] {ρ ρ' σ : ℝ}
    {k r : ℕ} (hk : 0 < k) (hθ : (k : ℝ) * ρ ≤ σ) (hg : ρ ≤ ρ')
    (ho : σ ≤ (k : ℝ) * ρ') (F : DworkSpace p n σ) (G : DworkSpace p n ρ')
    (z : Fin n → ℕ) :
    (DworkSpace.restrict hθ F * dworkUpShift k hk r (DworkSpace.restrict hg G)).coeff z =
      (F * DworkSpace.restrict ho (dworkUpShift k hk r G)).coeff z := by
  simp only [DworkSpace.coeff_mul, DworkSpace.coeff_restrict, coeff_dworkUpShift]

private lemma coeff_dworkUpShift_mul_dworkFrob {p n : ℕ} [Fact p.Prime] {ρ : ℝ}
    {k r : ℕ} (hk : 0 < k) (hr : r < k)
    (F : DworkSpace p n ((k : ℝ) * ρ)) (G : DworkSpace p n ρ) (z : Fin n → ℕ) :
    (dworkFrob k hk F * G).coeff (fun j => k * z j + r) =
      (F * dworkUpShift k hk r G).coeff z := by
  have h := congrArg (fun a : DworkSpace p n ((k : ℝ) * ρ) => a.coeff z)
    (dworkUpShift_mul_dworkFrob hk hr F G)
  simpa only [coeff_dworkUpShift] using h

private lemma dworkThetaSeriesQ_mul_restrict_succ (p m : ℕ) [Fact p.Prime] (s : ℤˣ)
    {d : ℕ} (hd : 1 ≤ d)
    (f : DworkSpace p (m + 1) ((p : ℝ) * dworkC p)) :
    dworkThetaSeriesQ p (m + 1) s (d + 1) *
        DworkSpace.restrict (dworkCQ_le_p_mul_dworkC p (d + 1)) f =
      dworkFrob p (Fact.out : p.Prime).pos
        (DworkSpace.restrict (le_of_eq (p_mul_dworkCQ_succ p hd))
          (dworkThetaSeriesQ p (m + 1) s d)) *
        DworkSpace.restrict (dworkCQ_le_dworkC p (d + 1))
          (dworkThetaSeries (p := p) (n := m + 1) dworkC_lt_inv_sub_one s *
            DworkSpace.restrict dworkC_le_p_mul_dworkC f) := by
  rw [dworkThetaSeriesQ_succ p (m + 1) s hd, mul_assoc]
  exact congrArg (fun g =>
    dworkFrob p (Fact.out : p.Prime).pos
      (DworkSpace.restrict (le_of_eq (p_mul_dworkCQ_succ p hd))
        (dworkThetaSeriesQ p (m + 1) s d)) * g)
    (dwork_restrict_mul_comp (dworkCQ_le_dworkC p (d + 1)) dworkC_le_p_mul_dworkC
      (dworkCQ_le_p_mul_dworkC p (d + 1)) (dworkThetaSeries dworkC_lt_inv_sub_one s) f)

private lemma dworkShiftIndex_succ {p d v u n : ℕ} (w : Fin n → ℕ) :
    (fun j => p ^ (d + 1) * w j + (p * v + u)) =
      (fun j => p * (p ^ d * w j + v) + u) := by
  funext j
  rw [pow_succ']
  ring

set_option maxHeartbeats 400000 in
private lemma coeff_dworkAlphaQShift_succ_comp (p m : ℕ) [Fact p.Prime] (s : ℤˣ)
    {d : ℕ} (hd : 1 ≤ d) (v : ℕ) {u : ℕ} (hu : u < p)
    (f : DworkSpace p (m + 1) ((p : ℝ) * dworkC p)) (w : Fin (m + 1) → ℕ) :
    (dworkAlphaQShift p m s (Nat.le_succ_of_le hd) (p * v + u) f).coeff w =
      (dworkAlphaQShift p m s hd v (dworkAlphaPShift p m s u f)).coeff w := by
  have hp : p.Prime := Fact.out
  let z : Fin (m + 1) → ℕ := fun j => p ^ d * w j + v
  let index : Fin (m + 1) → ℕ := fun j => p ^ (d + 1) * w j + (p * v + u)
  let Θ : DworkSpace p (m + 1) (dworkCQ p d) := dworkThetaSeriesQ p (m + 1) s d
  let Θ' : DworkSpace p (m + 1) ((p : ℝ) * dworkCQ p (d + 1)) :=
    DworkSpace.restrict (le_of_eq (p_mul_dworkCQ_succ p hd)) Θ
  let g : DworkSpace p (m + 1) (dworkC p) :=
    dworkThetaSeries dworkC_lt_inv_sub_one s * DworkSpace.restrict dworkC_le_p_mul_dworkC f
  let g' : DworkSpace p (m + 1) (dworkCQ p (d + 1)) :=
    DworkSpace.restrict (dworkCQ_le_dworkC p (d + 1)) g
  let product : DworkSpace p (m + 1) (dworkCQ p (d + 1)) :=
    dworkFrob (ρ := dworkCQ p (d + 1)) p hp.pos Θ' * g'
  have hleft : (dworkThetaSeriesQ p (m + 1) s (d + 1) *
      DworkSpace.restrict (dworkCQ_le_p_mul_dworkC p (d + 1)) f) = product :=
    dworkThetaSeriesQ_mul_restrict_succ p m s hd f
  have hright : (Θ' * dworkUpShift p hp.pos u g').coeff z =
      (Θ * DworkSpace.restrict (dworkCQ_le_p_mul_dworkC p d) (dworkAlphaPShift p m s u f)).coeff z :=
    coeff_dwork_mul_upShift_restrict (r := u) hp.pos (le_of_eq (p_mul_dworkCQ_succ p hd))
      (dworkCQ_le_dworkC p (d + 1)) (dworkCQ_le_p_mul_dworkC p d) Θ g z
  calc
    _ = (dworkThetaSeriesQ p (m + 1) s (d + 1) *
        DworkSpace.restrict (dworkCQ_le_p_mul_dworkC p (d + 1)) f).coeff index :=
      coeff_dworkAlphaQShift p m s (Nat.le_succ_of_le hd) (p * v + u) f w
    _ = product.coeff index := congrArg (fun a => a.coeff index) hleft
    _ = product.coeff (fun j => p * z j + u) := congrArg product.coeff (dworkShiftIndex_succ w)
    _ = (Θ' * dworkUpShift p hp.pos u g').coeff z :=
      coeff_dworkUpShift_mul_dworkFrob hp.pos hu Θ' g' z
    _ = (Θ * DworkSpace.restrict (dworkCQ_le_p_mul_dworkC p d)
        (dworkAlphaPShift p m s u f)).coeff z := hright
    _ = _ := (coeff_dworkAlphaQShift p m s hd v (dworkAlphaPShift p m s u f) w).symm

lemma dworkAlphaQShift_succ_comp (p m : ℕ) [Fact p.Prime] (s : ℤˣ) {d : ℕ} (hd : 1 ≤ d)
    (v : ℕ) {u : ℕ} (hu : u < p) :
    dworkAlphaQShift p m s (Nat.le_succ_of_le hd) (p * v + u) =
      (dworkAlphaQShift p m s hd v).comp (dworkAlphaPShift p m s u) :=
  ContinuousLinearMap.ext fun f =>
    DworkSpace.ext fun w => coeff_dworkAlphaQShift_succ_comp p m s hd v hu f w

theorem dworkAlphaPShift_twistedOp (p m : ℕ) [Fact p.Prime] (s : ℤˣ) {r : ℕ} (hr : r < p)
    (j : Fin (m + 1)) (f : DworkSpace p (m + 1) ((p : ℝ) * dworkC p)) :
    dworkAlphaPShift p m s r (DworkSpace.twistedOp DworkSpace.p_mul_dworkC_lt s j f) =
      (p : ℂ_[p]) • DworkSpace.twistedOp DworkSpace.p_mul_dworkC_lt s j
          (dworkAlphaPShift p m s r f) +
        (r : ℂ_[p]) • dworkAlphaPShift p m s r f := by
  have hp : p.Prime := Fact.out
  set Θ := dworkThetaSeries (n := m + 1) (p := p) dworkC_lt_inv_sub_one s
  set f' := DworkSpace.restrict dworkC_le_p_mul_dworkC f
  have hθ_eq : Θ * DworkSpace.twistedOp (rho_lt_p_div_sub_one dworkC_lt_inv_sub_one) s j f' =
      DworkSpace.eulerOp j (Θ * f') +
        (p : ℂ_[p]) • (dworkFrob p hp.pos
          (((s : ℤ) : ℂ_[p]) • DworkSpace.etaElem DworkSpace.p_mul_dworkC_lt j) * (Θ * f')) := by
    have hmul := DworkSpace.eulerOp_mul j Θ f'
    rw [eulerOp_dworkThetaSeries (n := m + 1) (p := p) dworkC_lt_inv_sub_one s j] at hmul
    rw [DworkSpace.twistedOp_apply, mul_add, hmul, map_smul]
    set η₁ : DworkSpace p (m + 1) (dworkC p) :=
      DworkSpace.etaElem (rho_lt_p_div_sub_one dworkC_lt_inv_sub_one) j
    set η₂ : DworkSpace p (m + 1) (dworkC p) :=
      dworkFrob p hp.pos (DworkSpace.etaElem DworkSpace.p_mul_dworkC_lt j)
    have h1 : (((s : ℤ) : ℂ_[p]) • (η₁ - (p : ℂ_[p]) • η₂)) * Θ * f' =
        ((s : ℤ) : ℂ_[p]) • (η₁ * (Θ * f')) -
          ((p : ℂ_[p]) * ((s : ℤ) : ℂ_[p])) • (η₂ * (Θ * f')) := by
      rw [smul_sub, sub_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
        smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_smul, mul_assoc, mul_assoc,
        mul_comm ((s : ℤ) : ℂ_[p])]
    have h2 : Θ * (((s : ℤ) : ℂ_[p]) • η₁ * f') = ((s : ℤ) : ℂ_[p]) • (η₁ * (Θ * f')) := by
      rw [smul_mul_assoc, mul_smul_comm]; congr 1; ring
    have h3 : (p : ℂ_[p]) • ((((s : ℤ) : ℂ_[p]) • η₂) * (Θ * f')) =
        ((p : ℂ_[p]) * ((s : ℤ) : ℂ_[p])) • (η₂ * (Θ * f')) := by
      rw [smul_mul_assoc, smul_smul]
    have h1' : (((s : ℤ) : ℂ_[p]) • (η₁ - (p : ℂ_[p]) •
        dworkFrob p hp.pos
          (DworkSpace.etaElem (p_mul_rho_lt_p_div_sub_one dworkC_lt_inv_sub_one) j))) *
        Θ * f' = ((s : ℤ) : ℂ_[p]) • (η₁ * (Θ * f')) -
          ((p : ℂ_[p]) * ((s : ℤ) : ℂ_[p])) • (η₂ * (Θ * f')) := h1
    rw [h1', h2, h3]; abel
  rw [dworkAlphaPShift_apply, DworkSpace.twistedOp_restrict]
  change dworkUpShift p hp.pos r
      (Θ * DworkSpace.twistedOp (rho_lt_p_div_sub_one dworkC_lt_inv_sub_one) s j f') = _
  rw [hθ_eq, map_add, map_smul, dworkUpShift_eulerOp p hp.pos r j,
    dworkUpShift_mul_dworkFrob hp.pos hr, DworkSpace.twistedOp_apply, smul_add]
  change (p : ℂ_[p]) • DworkSpace.eulerOp j (dworkAlphaPShift p m s r f) +
      (r : ℂ_[p]) • dworkAlphaPShift p m s r f +
      (p : ℂ_[p]) • (((s : ℤ) : ℂ_[p]) • DworkSpace.etaElem DworkSpace.p_mul_dworkC_lt j *
        dworkAlphaPShift p m s r f) = _
  abel

end AlphaOps

end Dwork

end
