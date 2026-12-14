import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.LaurentGrowth
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.BirchRoots

/-!
A square-root bound for a three-variable Laurent family.
The argument using power sums is adapted from
FriedlanderIwaniec1985Tau3Ap58over115/BirchUpper.lean (Apache-2.0),
based on Google DeepMind formal-papers, Apache-2.0.
https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/NumberTheory/LanglandsTrace/DeligneBound/DeligneProof.lean
https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/LICENSE

At parameter one the negative of the sum is a matrix power trace.
Its characteristic-zero transfer uses only the cyclotomic comparison
theorem. Taking all even powers removes both the sign and the single
extra power of p in the moment estimate.
-/

noncomputable section
namespace Dwork.FKM
open LaurentMoment
variable {p n r s : ℕ} [Fact p.Prime] {R : PosReal} {hR : 1 < R.1}

private theorem S_ringEquiv {K K' F : Type*} [Field K] [Field K'] [Fintype Kˣ] [Fintype K'ˣ]
    [Field F] (e : K ≃+* K') (ψ : AddChar K' F) (a b c : K) :
    S (ψ.compAddMonoidHom e.toAddMonoidHom) a b c = S ψ (e a) (e b) (e c) := by
  unfold S
  refine Fintype.sum_equiv (Units.mapEquiv e.toMulEquiv).toEquiv _ _ fun x => ?_
  refine Fintype.sum_equiv (Units.mapEquiv e.toMulEquiv).toEquiv _ _ fun y => ?_
  refine Fintype.sum_equiv (Units.mapEquiv e.toMulEquiv).toEquiv _ _ fun z => ?_
  change ψ (e ((x : K) + (y : K) + (z : K) + a / (x : K) + b / (y : K) +
    c / ((x : K)*(y : K)*(z : K)))) = _
  simp only [map_add, map_div₀, map_mul]
  rfl

private theorem SAt_one_eq_std (r s : ℕ) (a b c : ZMod p) :
    SAt p 1 r s a b c 1 (expTwoPiI p) (expTwoPiI_pow (Fact.out : p.Prime).ne_zero) =
      S ZMod.stdAddChar a b c := by
  let ψ := canonicalAddChar p 1 1 (expTwoPiI p) (expTwoPiI_pow (Fact.out : p.Prime).ne_zero)
  have hp : ψ.compAddMonoidHom (Birch.primeEquiv p).toAddMonoidHom = ZMod.stdAddChar := by
    ext x
    change (expTwoPiI p) ^ ((Birch.primeEquiv p).symm (Birch.primeEquiv p x)).val =
      ZMod.stdAddChar (N := p) x
    rw [RingEquiv.symm_apply_apply, expTwoPiI, ← Complex.exp_nat_mul]
    have h := ZMod.stdAddChar_coe (N := p) (x.val : ℤ)
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_natCast] at h
    rw [h]
    congr 1
    ring
  rw [← hp, S_ringEquiv]
  simp only [SAt, Units.val_one, one_pow, mul_one]
  rfl

private lemma Family.power_trace {a b c : ZMod p} (H : Family p n r s hR a b c)
    (m : ℕ) (hm : 1 ≤ m) :
    Matrix.trace ((H.M.map (TateDisk.eval (1 : ℂ_[p])
      ((norm_one (α := ℂ_[p])).le.trans hR.le))) ^ m) =
      -SAt p m r s a b c 1 (dworkTheta p 1) dworkTheta_one_pow_p := by
  have h0 : ‖(1 : ℂ_[p])‖ ≤ 1 := norm_one.le
  have hpow : ∀ j : ℕ, frobMatIter hR p H.M j 1 h0 =
      (H.M.map (TateDisk.eval (1 : ℂ_[p]) (h0.trans hR.le))) ^ j := by
    intro j
    induction j with
    | zero => rw [frobMatIter_zero, pow_zero]
    | succ j ih =>
      rw [frobMatIter_succ, ih, pow_succ']
      simp only [one_pow]
  have htrace := H.htrace m hm 1
  change Matrix.trace (frobMatIter hR p H.M m (teichLift p 1) _) = _ at htrace
  have hzpow (z : ℂ_[p]) (hz : ‖z‖ ≤ 1) (h : z = 1) :
      frobMatIter hR p H.M m z hz =
      (H.M.map (TateDisk.eval (1 : ℂ_[p]) (h0.trans hR.le))) ^ m := by
    subst z
    exact hpow m
  exact (congrArg Matrix.trace
    (hzpow (teichLift p 1) (norm_teichLift_le_one _) teichLift_one)).symm.trans htrace

private theorem Family.complex_roots {a b c : ZMod p} (H : Family p n r s hR a b c) :
    ∃ α : Fin n → ℂ, ∀ m : ℕ, 1 ≤ m → ∑ i : Fin n, α i ^ m =
      -SAt p m r s a b c 1 (expTwoPiI p) (expTwoPiI_pow (Fact.out : p.Prime).ne_zero) := by
  have hp := (Fact.out : p.Prime)
  refine Birch.cyclotomic_matrix_trace
    (fun {_} _ m ω hω => -SAt p m r s a b c 1 ω hω) ?_
    dworkTheta_one_pow_p dworkTheta_one_ne_one (expTwoPiI_pow hp.ne_zero)
    (expTwoPiI_ne_one hp.one_lt) _ H.power_trace
  intro K F _ _ ι ζ hζ ω hω hιω m
  simp only [SAt, S, map_neg, map_sum, canonicalAddChar_apply, map_pow, hιω]

private lemma norm_le_weight {z : ℂ} {P : ℝ} (hP : 0 < P)
    (hpow : ∀ k : ℕ, 1 ≤ k → ‖z‖ ^ (2*k) ≤ P ^ (3*k + 1)) :
    ‖z‖ ≤ P ^ (3/2 : ℝ) := by
  by_contra! hgt
  let u := ‖z‖ / P ^ (3/2 : ℝ)
  have hδ : 0 < u-1 := sub_pos.mpr ((one_lt_div (Real.rpow_pos_of_pos hP _)).mpr hgt)
  obtain ⟨k,hk⟩ := exists_nat_gt (P / (u - 1))
  have hBk : (P ^ (3/2 : ℝ)) ^ (2 * (k+1)) = P ^ (3 * (k+1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hP.le, ← Real.rpow_natCast P]
    congr 1
    push_cast
    ring
  have huk : u ^ (2 * (k+1)) ≤ P := by
    unfold u
    rw [div_pow, hBk, div_le_iff₀ (pow_pos hP _), ← pow_succ']
    exact hpow (k+1) (Nat.succ_pos k)
  have hbern : 1 + ((2 * (k+1) : ℕ) : ℝ) * (u-1) ≤ u ^ (2 * (k+1)) := by
    simpa only [add_sub_cancel] using
      one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ u-1) (2 * (k+1))
  have hkq : P < (k : ℝ) * (u-1) := (div_lt_iff₀ hδ).mp hk
  push_cast at hbern
  nlinarith

/-- Even moments from a pure weight-three family of rank n bound a single sum. -/
theorem norm_S_of_family (hR : 1 < R.1) (a b c : ZMod p)
    (H : ∀ h : (ZMod p)ˣ, Family p n r s hR
      ((h : ZMod p)^2 * a) ((h : ZMod p)^2 * b) ((h : ZMod p)^4 * c)) :
    ‖S ZMod.stdAddChar a b c‖ ≤ (n : ℝ) * (p : ℝ) ^ (3/2 : ℝ) := by
  have hp : p.Prime := Fact.out
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have H₁ : Family p n r s hR a b c := by
    simpa only [Units.val_one, one_pow, one_mul] using H 1
  obtain ⟨α, hα⟩ := H₁.complex_roots
  have hle : ∀ j : Fin n, ‖α j‖ ≤ (p : ℝ) ^ (3/2 : ℝ) := by
    intro j
    apply norm_le_weight hp'
    intro k hk
    obtain ⟨C, hC, d, hM⟩ := moment_bound a b c H k hk
    let β : (Fin (2*k) → Fin n) → ℂ := fun f => ∏ i, α (f i)
    have hβ : ∀ m : ℕ, 1 ≤ m → ‖∑ f, β f ^ m‖ ≤ (MM p r s a b c k m : ℝ) := by
      intro m hm
      have heq : (∑ f, β f ^ m) = (∑ i, α i ^ m) ^ (2*k) := by
        simp only [β, ← Finset.prod_pow]
        simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
          (Fintype.prod_sum (fun (_ : Fin (2*k)) (i : Fin n) => α i ^ m)).symm
      rw [heq, hα m hm, norm_pow, norm_neg]
      exact norm_SAt_pow_le_MM (expTwoPiI_pow hp.ne_zero) (expTwoPiI_ne_one hp.one_lt) hm 1
    have hh := norm_le_of_sum_pow_le β (pow_pos hp' (3*k+1)) hC (d+1)
      (fun m hm => (hβ m hm).trans (hM m hm)) (fun _ => j)
    simpa only [β, Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_pow] using hh
  have h := hα 1 le_rfl
  simp only [pow_one, SAt_one_eq_std] at h
  rw [← norm_neg, ← h]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hle i).trans_eq (by simp))

end Dwork.FKM
