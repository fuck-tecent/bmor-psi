import Mathlib
import Conjectures.Goldbach.KcTargetThm16Interval.Minor.Contr.PropC1C6
import Conjectures.Goldbach.KcTargetThm16Interval.Minor.Contr.PartialReturns
import Conjectures.Goldbach.KcTargetThm16Interval.Minor.Contr.RawOp
import Conjectures.Goldbach.KcTargetThm16Interval.Minor.Contr.Bridge
import Conjectures.Goldbach.KcTargetThm16Interval.Minor.Red.Common

/-! Uniform choices of parameters for the model bound of Appendix C
and full assembly of `KcThm16.minContrSharpForAllA0 : KcThm16.MinContrSharpForAllA0`. -/

namespace KcThm16.CM

noncomputable section

open ChowlaRUON ChowlaRMC Classical

local instance (P : MomentParams) (q : P.primes) : Fact q.val.Prime := P.primeFact q

/-- Keep the requested major arc exponent in the kernel and absorb the
unlinked term at saving exponent F. -/
theorem unlinked_block_for_level {A F : ℝ} {k : ℕ}
    (hF : 0 < F) (hA : F + 2 ≤ A) (η ψ : ℝ → ℝ)
    (hη : ∀ u, 0 ≤ η u ∧ η u ≤ 1) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ₀ : ∀ u, 5 ≤ |u| → ψ u = 0) :
    ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ {lam : ℕ → ℝ} {H : ℕ}, H₀ ≤ H → ∀ {Jp M N₀ Y D s t r},
      ScaleConditions lam H k Jp M N₀ Y D s t r →
      (∀ j ∈ Jp, (1 : ℝ) / 30 ≤ Vj lam H j) →
      LL H ^ (10 * A) ≤ (Y : ℝ) → Real.log (Y : ℝ) ≤ 2 * LL H →
      ∀ {d}, D ≤ d → ∀ {v : Point}, Int.gcd v.1 v.2 = 1 →
        OpBound (Wgood H M N₀ Y D d s t r v ×ˢ Ad lam H Jp Y d)
          (unlinkKernel lam A H Jp Y d η ψ) (LL H ^ (-F) / 3) := by
  obtain ⟨H₀, hH₀, h⟩ := unlinked_block_contraction (E := A - 2) (k := k)
    (by linarith) η ψ hη hψ hψ₀
  have he : A - 2 + 2 = A := by ring
  rw [he] at h
  refine ⟨H₀, hH₀, ?_⟩
  intro lam H hN Jp M N₀ Y D s t r hsc hv hY hlog d hd v hw
  apply OpBound.mono (h hN hsc hv hY hlog hd hw)
  exact div_le_div_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (VJ_one_lt_log_of_four_le (hH₀.trans hN)).le (by linarith))
    (by norm_num)

/-- Choose a common positive slack in the two strict inequalities. -/
theorem saving_margin {F ι ϱ A : ℝ} {k : ℕ} (hi : 2 * F < ι * k)
    (hj : F + ϱ < ι * k) (hA : F + 2 ≤ A) :
    ∃ t : ℝ, F < t ∧ t + 1 ≤ A ∧ 2 * t < ι * k ∧ t + ϱ < ι * k := by
  let b := min 1 (min (ι * k / 2 - F) (ι * k - ϱ - F))
  have hb : 0 < b := lt_min one_pos (lt_min (by linarith) (by linarith))
  have hb₁ : b ≤ 1 := min_le_left _ _
  have hb₂ : b ≤ ι * k / 2 - F := (min_le_right _ _).trans (min_le_left _ _)
  have hb₃ : b ≤ ι * k - ϱ - F := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨F + b / 2, by linarith, by linarith, by linarith, by linarith⟩

/-- Reduction of the model moment to its raw off-diagonal operator. The
major and diagonal terms use the same level A as the stated model. -/
theorem moment_of_sharp_raw {F A : ℝ} (hF : 0 < F) (hA : F + 2 ≤ A) {k : ℕ}
    (η ψ : ℝ → ℝ) (hηb : ∀ u, 0 ≤ η u ∧ η u ≤ 1) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ₀ : ∀ u, 5 ≤ |u| → ψ u = 0) (hψe : ∀ u, ψ (-u) = ψ u)
    (hψb : ∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1) :
    ∃ N : ℕ, 4 ≤ N ∧ ∀ (lam : ℕ → ℝ) (Jn Rn H : ℕ), N ≤ H → ∀ Jp M N₀ Y D s t r,
      ScaleConditions lam H k Jp M N₀ Y D s t r →
      let P : MomentParams := ⟨lam, Jn, Rn, A, k, η, ψ, H, Jp, M, N₀, Y, D, s, t, r⟩
      let c := 1 + 3 * A + 2 * (k : ℝ)
      (∀ j ∈ Jp, (1 : ℝ) / 30 ≤ Vj lam H j) →
      ((k * (2 * Rn) : ℕ) : ℝ) ≤ LL H →
      2 * Real.exp (-P.firstScale) ≤ LL H ^ (-2 * F - 2 * c - 5) →
      LL H ^ (5 * (2 * F + 2 * c + 5)) ≤ (Y : ℝ) →
      LL H ^ (10 * A) ≤ (Y : ℝ) → Real.log (Y : ℝ) ≤ 2 * LL H → 4 * Y ≤ H →
      weightedBound P.weight (P.offMatrix (rawKernel ψ Y) (k * (2 * Rn))) (LL H ^ (-F) / 3) →
      ‖P.moment (2 * Rn)‖ ≤ LL H ^ (-((2 * Rn : ℕ) : ℝ) * F) := by
  obtain ⟨N, hN, hUn⟩ := unlinked_block_for_level (k := k) hF hA η ψ hηb hψ hψ₀
  have ht : Filter.Tendsto LL Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ H : ℕ in Filter.atTop,
      34 ≤ LL H ∧ 16 * 10 ^ 13 * (180 : ℝ) ^ k ≤ LL H :=
    (ht.eventually_ge_atTop 34).and (ht.eventually_ge_atTop (16 * 10 ^ 13 * (180 : ℝ) ^ k))
  obtain ⟨N₂, hth⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max N N₂, hN.trans (le_max_left _ _), ?_⟩
  intro lam Jn Rn H hH Jp M N₀ Y D s t r sc P c hv hsup he' hY hY10 hlogY hYH hraw
  let m := k * (2 * P.R)
  have hn := (le_max_left N N₂).trans hH
  have h4 := hN.trans hn
  obtain ⟨hl, hC⟩ := hth H ((le_max_right N N₂).trans hH)
  have hJ := sc.card
  have hV : 0 < VV lam H Jp := Finset.prod_pos (fun j hj => lt_of_lt_of_le (by norm_num) (hv j hj))
  have hP : 1 ≤ P.level := Real.one_le_rpow (by change 1 ≤ LL H; linarith) (by change 0 ≤ A; linarith)
  have hmaj := P.numeric_major F c h4 (by change 2 ≤ LL H; linarith) rfl hC m hsup he' hY
  let Q := 16 * 10 ^ 13 * (180 : ℝ) ^ k * P.level ^ 3 * ((m : ℝ) + 1) ^ k
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hMs : 0 ≤ P.majorSaving := by unfold MomentParams.majorSaving; positivity
  have h6 : 6 ≤ LL H := by linarith
  have hdiag := P.global_unlinked_bound m h4 sc.dOne hJ hV (show 0 ≤ LL H ^ (-F) / 3 by positivity)
    (fun _ _ hDd _ _ hvg => hUn hn sc hv hY10 hlogY hDd hvg)
  have hmj := P.off_schur (major_symmetry hψe P.level Y) m h4 (R := Q * P.majorSaving) (C := Q)
    (mul_nonneg hQ hMs) hQ
    (fun x => P.major_rows m x h4 sc hηb hψb hYH hP hv Finset.Nonempty _ hMs
      (Or.inr ⟨fun _ h => h, le_rfl⟩)) (fun x => by
      have hall := P.major_rows m x h4 sc hηb hψb hYH hP hv
        (fun _ => True) 1 zero_le_one (Or.inl le_rfl)
      rw [mul_one] at hall
      refine le_trans ?_ hall
      apply Finset.sum_le_sum
      intro y _
      split
      · exact le_rfl
      · rename_i hf
        exact (hf trivial).elim)
  have hm' := P.weighted_bound_mono _ hmj (schur_absorb h6 (mul_nonneg hQ hMs) hQ hmaj.1 hmaj.2)
  have hstep : weightedBound P.weight (P.matrix m) (LL H ^ (-F)) :=
    P.weighted_bound_mono _ (P.full_from_three m hdiag hraw hm') (by linarith)
  exact P.moment_bound_of_contraction h4 hJ hV F (2 * P.R) hstep

/-! ### Family scale helpers and assembly of `KcThm16.minContrSharpForAllA0` -/

private theorem family_pow_le {N k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ}
    (hF : KcThm16.Family N k lam B₀ θ₂) (d m : ℕ) (hm : 1 ≤ m) (hmd : m + d ≤ k) :
    lam m ≤ (1 / 7 : ℝ) ^ d * lam (m + d) := by
  induction d generalizing m with
  | zero => simp
  | succ d ih =>
    have h7 := hF.2.2 m hm (by omega)
    have hstep := ih (m + 1) (by omega) (by omega)
    have hrew : m + 1 + d = m + (d + 1) := by omega
    rw [hrew] at hstep
    have h1 : lam m ≤ (1 / 7 : ℝ) * lam (m + 1) := by linarith
    calc lam m ≤ (1 / 7 : ℝ) * lam (m + 1) := h1
      _ ≤ (1 / 7 : ℝ) * ((1 / 7 : ℝ) ^ d * lam (m + (d + 1))) :=
          mul_le_mul_of_nonneg_left hstep (by norm_num)
      _ = (1 / 7 : ℝ) ^ (d + 1) * lam (m + (d + 1)) := by rw [pow_succ']; ring

private theorem family_lam_pos {N k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ}
    (hF : KcThm16.Family N k lam B₀ θ₂) (hB : 0 < B₀) (hLL : 0 < Real.log (Real.log (N : ℝ)))
    {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) : 0 < lam i := by
  have h1 : 0 < lam 1 := lt_of_lt_of_le (mul_pos hB hLL) hF.1
  induction i with
  | zero => omega
  | succ j ih =>
    by_cases hj : j = 0
    · subst hj; exact h1
    · have hprev := ih (by omega) (by omega)
      have h7 := hF.2.2 j (by omega) (by omega)
      linarith

private theorem family_lam_mono {N k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ}
    (hF : KcThm16.Family N k lam B₀ θ₂) (hB : 0 < B₀) (hLL : 0 < Real.log (Real.log (N : ℝ)))
    {i j : ℕ} (hi1 : 1 ≤ i) (hij : i ≤ j) (hjk : j ≤ k) : lam i ≤ lam j := by
  induction j with
  | zero => omega
  | succ m ih =>
    by_cases he : i = m + 1
    · subst he; exact le_rfl
    · have hprev := ih (by omega) (by omega)
      have hpos := family_lam_pos hF hB hLL (by omega : 1 ≤ m) (by omega)
      have h7 := hF.2.2 m (by omega) (by omega)
      linarith

private theorem family_goodScale {N k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ}
    (hF : KcThm16.Family N k lam B₀ θ₂) (hB : 0 < B₀) (hN : 4 ≤ N)
    (hLL : 0 < Real.log (Real.log (N : ℝ))) (h2θ : 2 * Real.log (N : ℝ) ^ θ₂ ≤ Real.log (N : ℝ)) :
    GoodScale N k lam := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · unfold sc
    have hcond : ∀ i < j, 2 * lam (i + 1) ≤ lam (j + 1) := by
      intro i hij
      have hpos := family_lam_pos hF hB hLL (by omega : 1 ≤ i + 1) (by omega)
      have hmono := family_lam_mono hF hB hLL (by omega : 1 ≤ i + 1) (by omega : i + 1 ≤ j) (by omega)
      have h7 := hF.2.2 j (by omega) (by omega)
      linarith
    exact ite_eq_left hcond
  · have hmono := family_lam_mono hF hB hLL (by omega : 1 ≤ j + 1) (by omega : j + 1 ≤ k) le_rfl
    have hle : 2 * lam (j + 1) ≤ Real.log (N : ℝ) := by linarith [hF.2.1]
    calc Real.exp (2 * lam (j + 1)) ≤ Real.exp (Real.log (N : ℝ)) := Real.exp_le_exp.mpr hle
      _ = (N : ℝ) := Real.exp_log hNpos

private theorem family_sum_lam_le {N k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ}
    (hk : 1 ≤ k) (hF : KcThm16.Family N k lam B₀ θ₂) (hB : 0 < B₀)
    (hLL : 0 < Real.log (Real.log (N : ℝ))) :
    ∑ i : Fin k, lam ((i : ℕ) + 1) ≤ (3 / 2 : ℝ) * Real.log (N : ℝ) ^ θ₂ := by
  have hlamk_nn : 0 ≤ lam k := (family_lam_pos hF hB hLL hk le_rfl).le
  have hpow : ∀ i : Fin k, lam ((i : ℕ) + 1) ≤ (1 / 7 : ℝ) ^ (k - 1 - (i : ℕ)) * lam k := by
    intro i
    have h1 := family_pow_le hF (k - 1 - (i : ℕ)) ((i : ℕ) + 1) (by omega) (by omega)
    have heq : (i : ℕ) + 1 + (k - 1 - (i : ℕ)) = k := by omega
    rwa [heq] at h1
  have hgeom : ∑ i : Fin k, (1 / 7 : ℝ) ^ (k - 1 - (i : ℕ)) ≤ 3 / 2 := by
    have hbij : ∑ i : Fin k, (1 / 7 : ℝ) ^ (k - 1 - (i : ℕ)) =
        ∑ j ∈ Finset.range k, (1 / 7 : ℝ) ^ j := by
      refine Finset.sum_bij (fun i _ => k - 1 - (i : ℕ)) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_range.mpr (by omega)
      · intro i₁ _ i₂ _ h; ext; omega
      · intro j hj
        have hjk := Finset.mem_range.mp hj
        exact ⟨⟨k - 1 - j, by omega⟩, Finset.mem_univ _, by change k - 1 - (k - 1 - j) = j; omega⟩
      · intro _ _; rfl
    rw [hbij, geom_sum_eq (by norm_num : (1 / 7 : ℝ) ≠ 1), div_le_iff_of_neg (by norm_num)]
    have hnn : 0 ≤ (1 / 7 : ℝ) ^ k := by positivity
    linarith only [hnn]
  calc ∑ i : Fin k, lam ((i : ℕ) + 1)
      ≤ ∑ i : Fin k, (1 / 7 : ℝ) ^ (k - 1 - (i : ℕ)) * lam k := Finset.sum_le_sum fun i _ => hpow i
    _ = (∑ i : Fin k, (1 / 7 : ℝ) ^ (k - 1 - (i : ℕ))) * lam k := (Finset.sum_mul _ _ _).symm
    _ ≤ (3 / 2 : ℝ) * lam k := mul_le_mul_of_nonneg_right hgeom hlamk_nn
    _ ≤ (3 / 2 : ℝ) * Real.log (N : ℝ) ^ θ₂ := mul_le_mul_of_nonneg_left hF.2.1 (by norm_num)

private theorem family_C1_sep {N k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ}
    (hk : 1 ≤ k) (hF : KcThm16.Family N k lam B₀ θ₂) (hB : 0 < B₀) (hN : 4 ≤ N)
    (hLL : 0 < Real.log (Real.log (N : ℝ))) (hg : GoodScale N k lam)
    (hJp : (Finset.range k).Nonempty) (x : ℕ) (hx_sqf : Squarefree x)
    (hx_pf : ∀ p ∈ x.primeFactors,
      ∃ i ∈ (Finset.range k).erase ((Finset.range k).max' hJp), inIntP lam N i p)
    (hx_one : ∀ i ∈ (Finset.range k).erase ((Finset.range k).max' hJp),
      (x.primeFactors.filter (inIntP lam N i)).card ≤ 1) :
    (x : ℝ) ≤ Real.exp (sc lam ((Finset.range k).max' hJp) / 3) := by
  have hmax : (Finset.range k).max' hJp = k - 1 := by
    apply le_antisymm
    · exact Finset.max'_le _ _ _ fun j hj => by have := Finset.mem_range.mp hj; omega
    · exact Finset.le_max' _ _ (Finset.mem_range.mpr (by omega))
  rw [hmax, hg.1 (k - 1) (by omega), show k - 1 + 1 = k by omega]
  have hlamk_nn : 0 ≤ lam k := (family_lam_pos hF hB hLL hk le_rfl).le
  have hsub_er : (Finset.range k).erase (k - 1) = Finset.range (k - 1) := by
    ext j; simp only [Finset.mem_erase, Finset.mem_range]; omega
  rw [hmax, hsub_er] at hx_pf hx_one
  have hdisj : Set.PairwiseDisjoint (Finset.range (k - 1) : Set ℕ)
      (fun i => x.primeFactors.filter (inIntP lam N i)) := by
    intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun p hpi hpj =>
      ADPARAMS_inInt_disjoint hN hij (Finset.mem_filter.mp hpi).2.2.2 (Finset.mem_filter.mp hpj).2.2.2
  have hpf_cov : x.primeFactors = (Finset.range (k - 1)).biUnion
      (fun i => x.primeFactors.filter (inIntP lam N i)) := by
    ext p; simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro hp; obtain ⟨i, hi, hpi⟩ := hx_pf p hp; exact ⟨i, hi, hp, hpi⟩
    · rintro ⟨_, _, hp, _⟩; exact hp
  have hx_prod : (x : ℝ) = ∏ i ∈ Finset.range (k - 1),
      ∏ p ∈ x.primeFactors.filter (inIntP lam N i), (p : ℝ) := by
    have hnat : x = ∏ i ∈ Finset.range (k - 1), ∏ p ∈ x.primeFactors.filter (inIntP lam N i), p := by
      rw [← Finset.prod_biUnion hdisj, ← hpf_cov]
      exact (Nat.prod_primeFactors_of_squarefree hx_sqf).symm
    conv_lhs => rw [hnat]
    push_cast; rfl
  have hper_i : ∀ i ∈ Finset.range (k - 1),
      ∏ p ∈ x.primeFactors.filter (inIntP lam N i), (p : ℝ) ≤ Real.exp (2 * lam (i + 1)) := by
    intro i hi
    have hik : i < k := by have := Finset.mem_range.mp hi; omega
    by_cases hne : (x.primeFactors.filter (inIntP lam N i)).Nonempty
    · have hcard1 : (x.primeFactors.filter (inIntP lam N i)).card = 1 :=
        le_antisymm (hx_one i hi) (Finset.card_pos.mpr hne)
      obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard1
      have hpin : inIntP lam N i p := (Finset.mem_filter.mp (hp ▸ Finset.mem_singleton_self p)).2
      rw [hp, Finset.prod_singleton]
      simpa only [hg.1 i hik] using hpin.2.2.2
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.prod_empty]
      exact Real.one_le_exp (by linarith [family_lam_pos hF hB hLL (by omega : 1 ≤ i + 1) (by omega)])
  have hsum_le : ∑ i ∈ Finset.range (k - 1), 2 * lam (i + 1) ≤ lam k / 3 := by
    have hterm : ∀ i ∈ Finset.range (k - 1),
        2 * lam (i + 1) ≤ (2 * (1 / 7 : ℝ) ^ (k - 1 - i)) * lam k := by
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have h1 := family_pow_le hF (k - 1 - i) (i + 1) (by omega) (by omega)
      have heq : i + 1 + (k - 1 - i) = k := by omega
      rw [heq] at h1
      linarith
    have hgeom : ∑ i ∈ Finset.range (k - 1), (1 / 7 : ℝ) ^ (k - 1 - i) ≤ 1 / 6 := by
      have hbij : ∑ i ∈ Finset.range (k - 1), (1 / 7 : ℝ) ^ (k - 1 - i) =
          ∑ r ∈ Finset.range (k - 1), (1 / 7 : ℝ) * (1 / 7 : ℝ) ^ r := by
        refine Finset.sum_bij (fun i _ => k - 2 - i) ?_ ?_ ?_ ?_
        · intro i hi; have := Finset.mem_range.mp hi; exact Finset.mem_range.mpr (by omega)
        · intro i₁ hi₁ i₂ hi₂ h
          have := Finset.mem_range.mp hi₁; have := Finset.mem_range.mp hi₂; omega
        · intro r hr
          have := Finset.mem_range.mp hr
          exact ⟨k - 2 - r, Finset.mem_range.mpr (by omega), by omega⟩
        · intro i hi
          have := Finset.mem_range.mp hi
          rw [← pow_succ']; congr 1; omega
      rw [hbij, ← Finset.mul_sum, geom_sum_eq (by norm_num : (1 / 7 : ℝ) ≠ 1)]
      have hnn : 0 ≤ (1 / 7 : ℝ) ^ (k - 1) := by positivity
      have hle : ((1 / 7 : ℝ) ^ (k - 1) - 1) / (1 / 7 - 1) ≤ 7 / 6 := by
        rw [div_le_iff_of_neg (by norm_num)]; linarith only [hnn]
      linarith only [hle]
    calc ∑ i ∈ Finset.range (k - 1), 2 * lam (i + 1)
        ≤ ∑ i ∈ Finset.range (k - 1), (2 * (1 / 7 : ℝ) ^ (k - 1 - i)) * lam k :=
          Finset.sum_le_sum hterm
      _ = 2 * (∑ i ∈ Finset.range (k - 1), (1 / 7 : ℝ) ^ (k - 1 - i)) * lam k := by
          rw [← Finset.sum_mul, Finset.mul_sum]
      _ ≤ 2 * (1 / 6 : ℝ) * lam k := by
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgeom (by norm_num : (0 : ℝ) ≤ 2)) hlamk_nn
          exact this
      _ = lam k / 3 := by ring
  rw [hx_prod]
  calc ∏ i ∈ Finset.range (k - 1), ∏ p ∈ x.primeFactors.filter (inIntP lam N i), (p : ℝ)
      ≤ ∏ i ∈ Finset.range (k - 1), Real.exp (2 * lam (i + 1)) :=
        Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) hper_i
    _ = Real.exp (∑ i ∈ Finset.range (k - 1), 2 * lam (i + 1)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (lam k / 3) := Real.exp_le_exp.mpr hsum_le

private theorem tendsto_rpow_le_atTop {a b c : ℝ} (hab : a < b) :
    ∀ᶠ x : ℝ in Filter.atTop, c * x ^ a ≤ x ^ b := by
  have h1 := (tendsto_rpow_atTop (sub_pos.mpr hab)).eventually (Filter.eventually_ge_atTop (max c 0))
  filter_upwards [h1, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hxpos : 0 < x := by linarith
  have hle : c ≤ x ^ (b - a) := (le_max_left c 0).trans hx
  calc c * x ^ a ≤ x ^ (b - a) * x ^ a := mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hxpos.le a)
    _ = x ^ b := by rw [← Real.rpow_add hxpos, sub_add_cancel]

end

end KcThm16.CM

namespace KcThm16

noncomputable section

open ChowlaRUON Classical KcThm16.CM KcThm16.MinRed
open ChowlaRMC hiding MomentParams

local instance (P : CM.MomentParams) (q : P.primes) : Fact q.val.Prime := P.primeFact q

set_option maxHeartbeats 2400000 in
/-- **Proposition C.7 / Appendix C sharp model contraction** for all `A₀ ≥ F + 2`
under `2 * F < ι * k` and `F + ϱ < ι * k`. -/
theorem minContrSharpForAllA0 : KcThm16.MinContrSharpForAllA0 := by
  classical
  intro θ₂ ζ ι ϱ hθ₂0 hθ₂half hθ₂ζ hζ1 hι0 hθιϱ hϱ1 F hF k hk h2F hFϱ η ψ hη hψ A₀ hA₀
  let c : ℝ := 1 + 3 * A₀ + 2 * (k : ℝ)
  let B₁ : ℝ := max 2 (200 * (2 * F + 2 * c + (k : ℝ) * (ϱ + ι) + 20 * A₀ + 20))
  refine ⟨B₁, ?_⟩
  intro B₀ hB₀2 hB₁le δ hδ0 hδhalf
  have hB₀_big : 200 * (2 * F + 2 * c + (k : ℝ) * (ϱ + ι) + 20 * A₀ + 20) ≤ B₀ :=
    (le_max_right _ _).trans hB₁le
  have hA₀_pos : 0 < A₀ := by linarith
  have hc_pos : 0 < c := by unfold c; positivity
  have hϱ_pos : 0 < ϱ := by linarith
  have hϱ_lt1 : ϱ < 1 := by linarith
  have hθ₂_lt1 : θ₂ < 1 := by linarith
  have hkϱι : 0 ≤ (k : ℝ) * (ϱ + ι) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  obtain ⟨N_mom, hN_mom, hmom⟩ :=
    moment_of_sharp_raw hF hA₀ η ψ hη.2.2 hψ.1 hψ.2.2.1 hψ.2.2.2.1 hψ.2.2.2.2
  obtain ⟨Y₀, hY₀_106, C_raw, hCraw_pos, hraw_op⟩ := CM.MomentParams.raw_off_bound_sharp hk
  have hL_tend : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hLL_tend : Filter.Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hL_tend
  -- All asymptotic thresholds in L = log N (every net exponent is strictly negative!)
  have hev_base : ∀ᶠ N : ℕ in Filter.atTop,
      N_mom ≤ N ∧ 4 ≤ N ∧ 20 ≤ Real.log (Real.log (N : ℝ)) ∧ 240 ≤ Real.log (N : ℝ) ∧
      2 * Real.log (N : ℝ) ^ θ₂ ≤ Real.log (N : ℝ) ∧
      3 * Real.log (N : ℝ) ^ θ₂ + Real.log 4 ≤ Real.log (N : ℝ) ∧
      3 * Real.log (N : ℝ) ^ θ₂ ≤ 2 * Real.log (N : ℝ) ∧
      2 * (k : ℝ) * Real.log (N : ℝ) ^ ϱ ≤ Real.log (N : ℝ) ∧
      (1 : ℝ) ≤ Real.log (N : ℝ) ^ ι ∧
      (1 : ℝ) ≤ Real.log (N : ℝ) ^ ϱ := by
    filter_upwards [Filter.eventually_ge_atTop N_mom, Filter.eventually_ge_atTop 4,
      hLL_tend.eventually (Filter.eventually_ge_atTop (20 : ℝ)),
      hL_tend.eventually (Filter.eventually_ge_atTop (240 : ℝ)),
      hL_tend.eventually (tendsto_rpow_le_atTop (a := θ₂) (b := 1) (c := 4) hθ₂_lt1),
      hL_tend.eventually (tendsto_rpow_le_atTop (a := ϱ) (b := 1) (c := 2 * (k : ℝ)) hϱ_lt1)]
      with N hNm h4 hLL20 hL240 hθ4 hϱ2k
    have hL1 : 1 ≤ Real.log (N : ℝ) := by linarith
    have hθ_pos : 0 ≤ Real.log (N : ℝ) ^ θ₂ := Real.rpow_nonneg (by linarith) _
    rw [Real.rpow_one] at hθ4 hϱ2k
    have hlog4 : Real.log 4 ≤ 2 := by
      have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith
    exact ⟨hNm, h4, hLL20, hL240, by linarith, by linarith, by linarith, hϱ2k,
      Real.one_le_rpow hL1 hι0.le, Real.one_le_rpow hL1 hϱ_pos.le⟩
  have hev_Y : ∀ᶠ N : ℕ in Filter.atTop,
      Real.log (N : ℝ) ^ (B₀ - 1) ≤ Real.log (N : ℝ) ^ B₀ / 4 ∧
      (Y₀ : ℝ) ≤ Real.log (N : ℝ) ^ (B₀ - 1) ∧
      Real.log (N : ℝ) ^ (10 * A₀) ≤ Real.log (N : ℝ) ^ (B₀ - 1) ∧
      Real.log (N : ℝ) ^ (5 * (2 * F + 2 * c + 5)) ≤ Real.log (N : ℝ) ^ (B₀ - 1) ∧
      2 * Real.log (N : ℝ) ^ (-B₀) ≤ Real.log (N : ℝ) ^ (-2 * F - 2 * c - 5) := by
    have hY₀_ev : ∀ᶠ N : ℕ in Filter.atTop, (Y₀ : ℝ) ≤ Real.log (N : ℝ) ^ (B₀ - 1) :=
      ((tendsto_rpow_atTop (by linarith : (0 : ℝ) < B₀ - 1)).comp hL_tend).eventually
        (Filter.eventually_ge_atTop (Y₀ : ℝ))
    filter_upwards [hL_tend.eventually (Filter.eventually_ge_atTop (4 : ℝ)), hY₀_ev] with N hL4 hY₀'
    have hLpos : 0 < Real.log (N : ℝ) := by linarith
    have hL1 : 1 ≤ Real.log (N : ℝ) := by linarith
    have hB1 : Real.log (N : ℝ) ^ (B₀ - 1) ≤ Real.log (N : ℝ) ^ B₀ / 4 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4),
        show Real.log (N : ℝ) ^ B₀ = Real.log (N : ℝ) ^ (B₀ - 1) * Real.log (N : ℝ) by
          conv_rhs => arg 2; rw [← Real.rpow_one (Real.log (N : ℝ))]
          rw [← Real.rpow_add hLpos, show (B₀ - 1) + 1 = B₀ by ring]]
      exact mul_le_mul_of_nonneg_left hL4 (Real.rpow_nonneg hLpos.le _)
    have h2e : 2 * Real.log (N : ℝ) ^ (-B₀) ≤ Real.log (N : ℝ) ^ (-2 * F - 2 * c - 5) := by
      have hexp : Real.log (N : ℝ) ^ (-B₀ + 1) ≤ Real.log (N : ℝ) ^ (-2 * F - 2 * c - 5) :=
        Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      calc 2 * Real.log (N : ℝ) ^ (-B₀)
          ≤ Real.log (N : ℝ) * Real.log (N : ℝ) ^ (-B₀) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hLpos.le _)
        _ = Real.log (N : ℝ) ^ (-B₀ + 1) := by
            conv_lhs => arg 1; rw [← Real.rpow_one (Real.log (N : ℝ))]
            rw [← Real.rpow_add hLpos, show (1 : ℝ) + (-B₀) = -B₀ + 1 by ring]
        _ ≤ _ := hexp
    exact ⟨hB1, hY₀',
      Real.rpow_le_rpow_of_exponent_le hL1 (by linarith),
      Real.rpow_le_rpow_of_exponent_le hL1 (by linarith), h2e⟩
  have hev_contr : ∀ᶠ N : ℕ in Filter.atTop,
      let L := Real.log (N : ℝ)
      L ^ ι * L ^ (-B₀) ≤ 1 ∧
      ((2 * (k : ℝ) * L ^ ϱ) ^ k) *
        (L ^ (-(B₀ - 1) / 5) + (2 * L ^ ι) ^ k * L ^ (-(B₀ - 1) / 200) + L ^ ι * L ^ (-B₀)) ≤ 1 ∧
      (2 * (k : ℝ) * L ^ (ϱ - ι * (k : ℝ)) +
        100 * (3 * (k : ℝ) * L ^ ϱ) ^ k * L ^ (-B₀ / 4)) ≤ 1 ∧
      C_raw * L ^ (-(ι * (k : ℝ)) / 2) ≤ L ^ (-F) / 9 ∧
      C_raw * (2 * (k : ℝ) * L ^ (ϱ - ι * (k : ℝ)) +
        100 * (3 * (k : ℝ) * L ^ ϱ) ^ k * L ^ (-B₀ / 4)) ≤ L ^ (-F) / 9 ∧
      C_raw * Real.sqrt ((3 * (k : ℝ) * L ^ ϱ) ^ k * (L ^ (-B₀) + L ^ (-(B₀ - 1) / 5))) ≤
        L ^ (-F) / 9 := by
    have he1 := hL_tend.eventually
      (tendsto_rpow_le_atTop (a := -(ι * (k : ℝ)) / 2) (b := -F) (c := 9 * C_raw) (by linarith))
    have he2 := hL_tend.eventually
      (tendsto_rpow_le_atTop (a := ϱ - ι * (k : ℝ)) (b := -F) (c := 36 * C_raw * (k : ℝ)) (by linarith))
    have he3 := hL_tend.eventually
      (tendsto_rpow_le_atTop (a := (k : ℝ) * ϱ - B₀ / 4) (b := -F)
        (c := 1800 * C_raw * (3 * (k : ℝ)) ^ k) (by linarith))
    have he4 := hL_tend.eventually
      (tendsto_rpow_le_atTop (a := (k : ℝ) * ϱ - (B₀ - 1) / 5) (b := -2 * F)
        (c := 162 * C_raw ^ 2 * (3 * (k : ℝ)) ^ k) (by linarith))
    have he5 := hL_tend.eventually
      (tendsto_rpow_le_atTop (a := (k : ℝ) * ϱ + (k : ℝ) * ι - (B₀ - 1) / 200) (b := 0)
        (c := 3 * (2 * (k : ℝ)) ^ k * (2 : ℝ) ^ k) (by linarith))
    have he6 := hL_tend.eventually
      (tendsto_rpow_le_atTop (a := -F) (b := 0) (c := 1 / (9 * C_raw)) (by linarith))
    filter_upwards [hL_tend.eventually (Filter.eventually_ge_atTop (4 : ℝ)),
      he1, he2, he3, he4, he5, he6] with N hL4 h1 h2 h3 h4 h5 h6
    dsimp only
    set L := Real.log (N : ℝ)
    have hLpos : 0 < L := by linarith
    have hL1 : 1 ≤ L := by linarith
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hLι : L ^ ι * L ^ (-B₀) ≤ 1 := by
      rw [← Real.rpow_add hLpos]
      exact Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
    have ht1 : C_raw * L ^ (-(ι * (k : ℝ)) / 2) ≤ L ^ (-F) / 9 := by linarith
    have h2k_term : C_raw * (2 * (k : ℝ) * L ^ (ϱ - ι * (k : ℝ))) ≤ L ^ (-F) / 18 := by linarith
    have h100_term : C_raw * (100 * (3 * (k : ℝ) * L ^ ϱ) ^ k * L ^ (-B₀ / 4)) ≤ L ^ (-F) / 18 := by
      rw [mul_pow, ← Real.rpow_natCast (L ^ ϱ) k, ← Real.rpow_mul hLpos.le, mul_comm ϱ (k : ℝ)]
      have heq : C_raw * (100 * ((3 * (k : ℝ)) ^ k * L ^ ((k : ℝ) * ϱ)) * L ^ (-B₀ / 4)) =
          (1 / 18) * (1800 * C_raw * (3 * (k : ℝ)) ^ k * L ^ ((k : ℝ) * ϱ - B₀ / 4)) := by
        rw [show (k : ℝ) * ϱ - B₀ / 4 = (k : ℝ) * ϱ + (-B₀ / 4) by ring, Real.rpow_add hLpos]; ring
      rw [heq]; linarith
    have ht2 : C_raw * (2 * (k : ℝ) * L ^ (ϱ - ι * (k : ℝ)) +
        100 * (3 * (k : ℝ) * L ^ ϱ) ^ k * L ^ (-B₀ / 4)) ≤ L ^ (-F) / 9 := by
      rw [mul_add]; linarith
    have hraw1 : 2 * (k : ℝ) * L ^ (ϱ - ι * (k : ℝ)) +
        100 * (3 * (k : ℝ) * L ^ ϱ) ^ k * L ^ (-B₀ / 4) ≤ 1 := by
      rw [Real.rpow_zero] at h6
      have hmul := mul_le_mul_of_nonneg_left ht2 (show 0 ≤ C_raw⁻¹ by positivity)
      rw [inv_mul_cancel_left₀ hCraw_pos.ne'] at hmul
      have h9 : C_raw⁻¹ * (L ^ (-F) / 9) = 1 / (9 * C_raw) * L ^ (-F) := by ring
      linarith
    have ht3 : C_raw * Real.sqrt ((3 * (k : ℝ) * L ^ ϱ) ^ k * (L ^ (-B₀) + L ^ (-(B₀ - 1) / 5))) ≤
        L ^ (-F) / 9 := by
      have hle_exp : L ^ (-B₀) ≤ L ^ (-(B₀ - 1) / 5) :=
        Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      have hsq : (C_raw * Real.sqrt ((3 * (k : ℝ) * L ^ ϱ) ^ k *
          (L ^ (-B₀) + L ^ (-(B₀ - 1) / 5)))) ^ 2 ≤ (L ^ (-F) / 9) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), div_pow,
          ← Real.rpow_natCast (L ^ (-F)) 2, ← Real.rpow_mul hLpos.le,
          show (-F) * ((2 : ℕ) : ℝ) = -2 * F by push_cast; ring]
        calc C_raw ^ 2 * ((3 * (k : ℝ) * L ^ ϱ) ^ k * (L ^ (-B₀) + L ^ (-(B₀ - 1) / 5)))
            ≤ C_raw ^ 2 * ((3 * (k : ℝ) * L ^ ϱ) ^ k * (2 * L ^ (-(B₀ - 1) / 5))) := by gcongr; linarith
          _ = (1 / 81) * (162 * C_raw ^ 2 * (3 * (k : ℝ)) ^ k * L ^ ((k : ℝ) * ϱ - (B₀ - 1) / 5)) := by
              rw [mul_pow, ← Real.rpow_natCast (L ^ ϱ) k, ← Real.rpow_mul hLpos.le,
                mul_comm ϱ (k : ℝ),
                show (k : ℝ) * ϱ - (B₀ - 1) / 5 = (k : ℝ) * ϱ + (-(B₀ - 1) / 5) by ring,
                Real.rpow_add hLpos]
              ring
          _ ≤ (1 / 81) * L ^ (-2 * F) := by linarith
          _ = L ^ (-2 * F) / 9 ^ 2 := by norm_num; ring
      nlinarith only [hsq, hCraw_pos,
        Real.sqrt_nonneg ((3 * (k : ℝ) * L ^ ϱ) ^ k * (L ^ (-B₀) + L ^ (-(B₀ - 1) / 5))),
        Real.rpow_nonneg hLpos.le (-F)]
    have hC2_bd : ((2 * (k : ℝ) * L ^ ϱ) ^ k) *
        (L ^ (-(B₀ - 1) / 5) + (2 * L ^ ι) ^ k * L ^ (-(B₀ - 1) / 200) + L ^ ι * L ^ (-B₀)) ≤ 1 := by
      rw [Real.rpow_zero] at h5
      have h1_le : L ^ (-(B₀ - 1) / 5) ≤ (2 * L ^ ι) ^ k * L ^ (-(B₀ - 1) / 200) := by
        have ha : (1 : ℝ) ≤ (2 * L ^ ι) ^ k :=
          one_le_pow₀ (by linarith only [Real.one_le_rpow hL1 hι0.le])
        have hb : L ^ (-(B₀ - 1) / 5) ≤ L ^ (-(B₀ - 1) / 200) :=
          Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
        calc L ^ (-(B₀ - 1) / 5) = 1 * L ^ (-(B₀ - 1) / 5) := (one_mul _).symm
          _ ≤ (2 * L ^ ι) ^ k * L ^ (-(B₀ - 1) / 200) :=
              mul_le_mul ha hb (Real.rpow_nonneg hLpos.le _) (by positivity)
      have h2_le : L ^ ι * L ^ (-B₀) ≤ (2 * L ^ ι) ^ k * L ^ (-(B₀ - 1) / 200) := by
        have ha : (1 : ℝ) ≤ (2 * L ^ ι) ^ k :=
          one_le_pow₀ (by linarith only [Real.one_le_rpow hL1 hι0.le])
        have hb : L ^ (ι + (-B₀)) ≤ L ^ (-(B₀ - 1) / 200) :=
          Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
        rw [← Real.rpow_add hLpos]
        calc L ^ (ι + -B₀) = 1 * L ^ (ι + -B₀) := (one_mul _).symm
          _ ≤ (2 * L ^ ι) ^ k * L ^ (-(B₀ - 1) / 200) :=
              mul_le_mul ha hb (Real.rpow_nonneg hLpos.le _) (by positivity)
      calc ((2 * (k : ℝ) * L ^ ϱ) ^ k) *
              (L ^ (-(B₀ - 1) / 5) + (2 * L ^ ι) ^ k * L ^ (-(B₀ - 1) / 200) + L ^ ι * L ^ (-B₀))
          ≤ ((2 * (k : ℝ) * L ^ ϱ) ^ k) * (3 * ((2 * L ^ ι) ^ k * L ^ (-(B₀ - 1) / 200))) := by
            gcongr; linarith
        _ = 3 * (2 * (k : ℝ)) ^ k * (2 : ℝ) ^ k * L ^ ((k : ℝ) * ϱ + (k : ℝ) * ι - (B₀ - 1) / 200) := by
            rw [mul_pow (2 * (k : ℝ)), mul_pow (2 : ℝ) (L ^ ι), ← Real.rpow_natCast (L ^ ϱ) k, ← Real.rpow_natCast (L ^ ι) k,
              ← Real.rpow_mul hLpos.le, ← Real.rpow_mul hLpos.le,
              mul_comm ϱ (k : ℝ), mul_comm ι (k : ℝ),
              show (k : ℝ) * ϱ + (k : ℝ) * ι - (B₀ - 1) / 200 =
                ((k : ℝ) * ϱ + (k : ℝ) * ι) + (-(B₀ - 1) / 200) by ring,
              Real.rpow_add hLpos, Real.rpow_add hLpos]
            ring
        _ ≤ 1 := h5
    exact ⟨hLι, hC2_bd, hraw1, ht1, ht2, ht3⟩
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hev_base.and (hev_Y.and hev_contr))
  refine ⟨1, one_pos, max 4 N₀, le_max_left _ _, ?_⟩
  intro N hN lam hF
  obtain ⟨⟨hNm, h4, hLL20, hL240, h2θ, h3θ4, h3θ2, h2kϱ, hLι1, hLϱ1⟩,
          ⟨hB1, hY₀_le, hY10A, hY5c, h2eB⟩,
          ⟨hLιB, hC2_num, hraw1_num, ht1, ht2, ht3⟩⟩ := hN₀ N ((le_max_right 4 N₀).trans hN)
  dsimp only
  set L := Real.log (N : ℝ)
  set J := ⌊L ^ ι⌋₊
  set R := 2 ^ ⌊ϱ * Real.log L / Real.log 2⌋₊
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hLL_pos : 0 < Real.log L := by linarith
  have hB₀_pos : 0 < B₀ := by linarith
  have hgs : GoodScale N k lam := family_goodScale hF hB₀_pos h4 hLL_pos h2θ
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSet N k lam i) (markSet N k lam j) :=
    fun i j hij => markSet_disjoint hF (by linarith) (by omega) hij
  -- Vj lower bound for every j in range k
  have hv_all : ∀ j ∈ Finset.range k, (1 : ℝ) / 30 ≤ Vj lam N j := by
    intro j hj
    have hjk : j < k := Finset.mem_range.mp hj
    have hscj : sc lam j = lam (j + 1) := hgs.1 j hjk
    have hlam1_le : lam 1 ≤ lam (j + 1) := family_lam_mono hF hB₀_pos hLL_pos le_rfl (by omega) (by omega)
    have hlamk_le : lam (j + 1) ≤ lam k := family_lam_mono hF hB₀_pos hLL_pos (by omega) (by omega) le_rfl
    have h40 : 40 ≤ sc lam j := by rw [hscj]; nlinarith only [hF.1, hlam1_le, hB₀2, hLL20]
    have h2T : 2 * sc lam j ≤ LL N := by rw [hscj]; change _ ≤ L; linarith [hF.2.1]
    have hsub : 2 * LL N * Real.exp (-(sc lam j)) ≤ 1 / 120 := by
      rw [hscj]
      have hexp : Real.exp (-lam (j + 1)) ≤ L ^ (-B₀) := by
        rw [Real.rpow_def_of_pos hLpos]
        apply Real.exp_le_exp.mpr
        linarith [hF.1]
      have hB2 : L ^ (-B₀) ≤ L ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      have hL2 : L * L ^ (-2 : ℝ) = L⁻¹ := by
        conv_lhs => arg 1; rw [← Real.rpow_one L]
        rw [← Real.rpow_add hLpos, show (1 : ℝ) + -2 = -1 by ring, Real.rpow_neg_one]
      calc 2 * LL N * Real.exp (-lam (j + 1))
          ≤ 2 * L * L ^ (-2 : ℝ) := by
              change 2 * L * Real.exp (-lam (j + 1)) ≤ _
              exact mul_le_mul_of_nonneg_left (hexp.trans hB2) (by linarith only [hLpos])
        _ = 2 * L⁻¹ := by rw [mul_assoc, hL2]
        _ ≤ 1 / 120 := by
            rw [← div_eq_mul_inv, div_le_iff₀ hLpos]; linarith
    exact VJ_Vj_lower h4 h40 h2T hsub
  intro M₁ M₂ Y D _ _ _ hY _ hAY_ne hD _ _ s hs t₀ ht₀ r_tilde hr
  -- Y bounds from AY N k lam Y nonempty
  obtain ⟨a₀, ha₀⟩ := hAY_ne
  obtain ⟨ha₀I, ha₀A⟩ := Finset.mem_filter.mp ha₀
  obtain ⟨f₀, hf₀, ha₀_eq⟩ := (inA_iff_prod hdisj a₀).mp ha₀A
  have hY_lo : L ^ (B₀ - 1) ≤ (Y : ℝ) := by
    have hf0 := mem_markSet.mp (hf₀ ⟨0, hk⟩)
    have hfa : f₀ ⟨0, hk⟩ ≤ a₀ := by
      have hpos : 0 < a₀ := lt_of_lt_of_le (by omega) (Finset.mem_Icc.mp ha₀I).1
      rw [ha₀_eq] at hpos ⊢
      exact Nat.le_of_dvd hpos (Finset.dvd_prod_of_mem f₀ (Finset.mem_univ _))
    have h4Y : (f₀ ⟨0, hk⟩ : ℝ) ≤ 4 * (Y : ℝ) := by
      exact_mod_cast hfa.trans (Finset.mem_Icc.mp ha₀I).2
    have hexp_LB : L ^ B₀ ≤ Real.exp (lam 1) := by
      rw [Real.rpow_def_of_pos hLpos]; exact Real.exp_le_exp.mpr (by linarith [hF.1])
    have hY_div : L ^ B₀ / 4 ≤ (Y : ℝ) := by linarith [hf0.2.2.2.1]
    exact hB1.trans hY_div
  have hY_hi : (Y : ℝ) ≤ Real.exp (3 * L ^ θ₂) := by
    have hYa : (Y : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ha₀I).1
    have ha_le : (a₀ : ℝ) ≤ Real.exp (3 * L ^ θ₂) := by
      rw [ha₀_eq]
      calc ((∏ i : Fin k, f₀ i : ℕ) : ℝ)
          = ∏ i : Fin k, (f₀ i : ℝ) := by push_cast; rfl
        _ ≤ ∏ i : Fin k, Real.exp (2 * lam ((i : ℕ) + 1)) :=
            Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => (mem_markSet.mp (hf₀ i)).2.2.2.2
        _ = Real.exp (2 * ∑ i : Fin k, lam ((i : ℕ) + 1)) := by rw [← Real.exp_sum, Finset.mul_sum]
        _ ≤ Real.exp (3 * L ^ θ₂) :=
            Real.exp_le_exp.mpr (by linarith [family_sum_lam_le hk hF hB₀_pos hLL_pos])
    exact hYa.trans ha_le
  have hlogY : Real.log (Y : ℝ) ≤ 2 * LL N := by
    calc Real.log (Y : ℝ) ≤ Real.log (Real.exp (3 * L ^ θ₂)) :=
          Real.log_le_log (by exact_mod_cast hY) hY_hi
      _ = 3 * L ^ θ₂ := Real.log_exp _
      _ ≤ 2 * L := h3θ2
  have h4YH : 4 * Y ≤ N := by
    have h1 : (4 * Y : ℝ) ≤ (N : ℝ) := by
      calc (4 * Y : ℝ) ≤ 4 * Real.exp (3 * L ^ θ₂) := by linarith
        _ = Real.exp (3 * L ^ θ₂ + Real.log 4) := by
            rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 4), mul_comm]
        _ ≤ Real.exp L := Real.exp_le_exp.mpr h3θ4
        _ = (N : ℝ) := Real.exp_log hNpos
    exact_mod_cast h1
  -- Set up MomentParams P and verify every condition of moment_of_sharp_raw + raw_off_bound_sharp
  let Jp : Finset ℕ := Finset.range k
  let hsc : ScaleConditions lam N k Jp M₁ M₂ Y D s t₀ r_tilde :=
    ⟨Finset.card_range k, hY, hD, hs, ht₀, hr⟩
  let P : CM.MomentParams := ⟨lam, J, R, A₀, k, η, ψ, N, Jp, M₁, M₂, Y, D, s, t₀, r_tilde⟩
  have hJp_ne : Jp.Nonempty := ⟨0, Finset.mem_range.mpr hk⟩
  have hfirst : P.firstScale = lam 1 := by
    unfold CM.MomentParams.firstScale
    rw [dif_pos hJp_ne]
    apply le_antisymm
    · have h0 : P.Jp.inf' hJp_ne P.logScale ≤ P.logScale 0 :=
        Finset.inf'_le P.logScale (Finset.mem_range.mpr hk)
      exact h0.trans_eq (hgs.1 0 hk)
    · apply Finset.le_inf'
      intro j hj
      change lam 1 ≤ sc lam j
      rw [hgs.1 j (Finset.mem_range.mp hj)]
      exact family_lam_mono hF hB₀_pos hLL_pos le_rfl (by omega) (by have := Finset.mem_range.mp hj; omega)
  have hexp_first : Real.exp (-P.firstScale) ≤ L ^ (-B₀) := by
    rw [hfirst, Real.rpow_def_of_pos hLpos]
    exact Real.exp_le_exp.mpr (by linarith [hF.1])
  have h40 : 40 ≤ P.firstScale := by rw [hfirst]; nlinarith only [hF.1, hB₀2, hLL20]
  have hR_le : (R : ℝ) ≤ L ^ ϱ := by
    dsimp only [R]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hnn : 0 ≤ ϱ * Real.log L / Real.log 2 := div_nonneg (mul_nonneg hϱ_pos.le hLL_pos.le) hlog2.le
    calc ((2 ^ ⌊ϱ * Real.log L / Real.log 2⌋₊ : ℕ) : ℝ)
        = (2 : ℝ) ^ (⌊ϱ * Real.log L / Real.log 2⌋₊ : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
      _ ≤ (2 : ℝ) ^ (ϱ * Real.log L / Real.log 2) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le hnn)
      _ = L ^ ϱ := by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hLpos]
          congr 1; field_simp [hlog2.ne']
  have hJ_le : (J : ℝ) ≤ L ^ ι := Nat.floor_le (Real.rpow_nonneg hLpos.le ι)
  have hJ1_ge : L ^ ι ≤ (J : ℝ) + 1 := (Nat.lt_floor_add_one (L ^ ι)).le
  have hJ1_le : (J : ℝ) + 1 ≤ 2 * L ^ ι := by linarith
  have hm_le : ((k * (2 * R) : ℕ) : ℝ) ≤ 2 * (k : ℝ) * L ^ ϱ := by
    push_cast; nlinarith only [hR_le, show (0 : ℝ) ≤ (k : ℝ) by positivity]
  have hm1_le : ((k * (2 * R) : ℕ) : ℝ) + 1 ≤ 3 * (k : ℝ) * L ^ ϱ := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith only [hm_le, hLϱ1, hk1]
  have hslot_ge : L ^ (ι * (k : ℝ)) ≤ (P.slotNumber : ℝ) := by
    change L ^ (ι * (k : ℝ)) ≤ (((J + 1) ^ k : ℕ) : ℝ)
    push_cast
    rw [Real.rpow_mul hLpos.le, Real.rpow_natCast]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hLpos.le ι) hJ1_ge k
  have hY_neg5 : (Y : ℝ) ^ (-(1 : ℝ) / 5) ≤ L ^ (-(B₀ - 1) / 5) := by
    have h1 : (L ^ (B₀ - 1)) ^ (-(1 : ℝ) / 5) = L ^ (-(B₀ - 1) / 5) := by
      rw [← Real.rpow_mul hLpos.le, show (B₀ - 1) * (-(1 : ℝ) / 5) = -(B₀ - 1) / 5 by ring]
    rw [← h1]
    exact Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hLpos _) hY_lo (by norm_num)
  have hY_neg200 : (Y : ℝ) ^ (-(1 : ℝ) / 200) ≤ L ^ (-(B₀ - 1) / 200) := by
    have h1 : (L ^ (B₀ - 1)) ^ (-(1 : ℝ) / 200) = L ^ (-(B₀ - 1) / 200) := by
      rw [← Real.rpow_mul hLpos.le, show (B₀ - 1) * (-(1 : ℝ) / 200) = -(B₀ - 1) / 200 by ring]
    rw [← h1]
    exact Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hLpos _) hY_lo (by norm_num)
  have hrawSav_le : P.rawSaving (k * (2 * R)) ≤
      2 * (k : ℝ) * L ^ (ϱ - ι * (k : ℝ)) + 100 * (3 * (k : ℝ) * L ^ ϱ) ^ k * L ^ (-B₀ / 4) := by
    unfold CM.MomentParams.rawSaving
    have h1 : ((k * (2 * R) : ℕ) : ℝ) / (P.slotNumber : ℝ) ≤ 2 * (k : ℝ) * L ^ (ϱ - ι * (k : ℝ)) := by
      have hsl_pos : (0 : ℝ) < (P.slotNumber : ℝ) := by unfold CM.MomentParams.slotNumber; positivity
      calc ((k * (2 * R) : ℕ) : ℝ) / (P.slotNumber : ℝ)
          ≤ (2 * (k : ℝ) * L ^ ϱ) / L ^ (ι * (k : ℝ)) :=
            div_le_div₀ (by positivity) hm_le (Real.rpow_pos_of_pos hLpos _) hslot_ge
        _ = 2 * (k : ℝ) * L ^ (ϱ - ι * (k : ℝ)) := by
            rw [mul_div_assoc, Real.rpow_sub hLpos]
    have h2 : Real.exp (-P.firstScale / 4) ≤ L ^ (-B₀ / 4) := by
      rw [hfirst, Real.rpow_def_of_pos hLpos]
      exact Real.exp_le_exp.mpr (by linarith [hF.1])
    have h3 : 100 * (((k * (2 * R) : ℕ) : ℝ) + 1) ^ k * Real.exp (-P.firstScale / 4) ≤
        100 * (3 * (k : ℝ) * L ^ ϱ) ^ k * L ^ (-B₀ / 4) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm1_le k) (by norm_num))
        h2 (Real.exp_pos _).le (by positivity)
    linarith
  have hC2_P : ((k * (2 * R) : ℕ) : ℝ) ^ k *
      ((Y : ℝ) ^ (-(1 : ℝ) / 5) + (((J + 1) ^ k : ℕ) : ℝ) * (Y : ℝ) ^ (-(1 : ℝ) / 200) +
        (J : ℝ) * Real.exp (-P.firstScale)) ≤ 1 := by
    have hpow_m : ((k * (2 * R) : ℕ) : ℝ) ^ k ≤ (2 * (k : ℝ) * L ^ ϱ) ^ k :=
      pow_le_pow_left₀ (by positivity) hm_le k
    have hpow_J : (((J + 1) ^ k : ℕ) : ℝ) ≤ (2 * L ^ ι) ^ k := by
      push_cast; exact pow_le_pow_left₀ (by positivity) hJ1_le k
    have hJexp : (J : ℝ) * Real.exp (-P.firstScale) ≤ L ^ ι * L ^ (-B₀) :=
      mul_le_mul hJ_le hexp_first (Real.exp_pos _).le (Real.rpow_nonneg hLpos.le _)
    have hterm2 : (((J + 1) ^ k : ℕ) : ℝ) * (Y : ℝ) ^ (-(1 : ℝ) / 200) ≤
        (2 * L ^ ι) ^ k * L ^ (-(B₀ - 1) / 200) :=
      mul_le_mul hpow_J hY_neg200 (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
    calc ((k * (2 * R) : ℕ) : ℝ) ^ k *
            ((Y : ℝ) ^ (-(1 : ℝ) / 5) + (((J + 1) ^ k : ℕ) : ℝ) * (Y : ℝ) ^ (-(1 : ℝ) / 200) +
              (J : ℝ) * Real.exp (-P.firstScale))
        ≤ (2 * (k : ℝ) * L ^ ϱ) ^ k *
            (L ^ (-(B₀ - 1) / 5) + (2 * L ^ ι) ^ k * L ^ (-(B₀ - 1) / 200) + L ^ ι * L ^ (-B₀)) :=
          mul_le_mul hpow_m (by linarith) (by positivity) (by positivity)
      _ ≤ 1 := hC2_num
  have hraw_P := hraw_op P (k * (2 * R)) rfl h4 hsc hη.2.2 hψ.2.2.2.2 hψ.2.2.2.1 h4YH h40
    (by exact_mod_cast hY₀_le.trans hY_lo) hv_all
    (fun hJp' x hx_sqf hx_pf hx_one => family_C1_sep hk hF hB₀_pos h4 hLL_pos hgs hJp' x hx_sqf hx_pf hx_one)
    ((mul_le_mul hJ_le hexp_first (Real.exp_pos _).le (Real.rpow_nonneg hLpos.le _)).trans hLιB)
    hC2_P (hrawSav_le.trans hraw1_num)
  have hraw_third : weightedBound P.weight (P.offMatrix (rawKernel ψ Y) (k * (2 * R))) (LL N ^ (-F) / 3) := by
    refine P.weighted_bound_mono _ hraw_P ?_
    have hsqrt_slot : 1 / Real.sqrt (P.slotNumber : ℝ) ≤ L ^ (-(ι * (k : ℝ)) / 2) := by
      have hge : L ^ (ι * (k : ℝ) / 2) ≤ Real.sqrt (P.slotNumber : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        calc L ^ (ι * (k : ℝ) / 2) = (L ^ (ι * (k : ℝ))) ^ ((1 : ℝ) / 2) := by
              rw [← Real.rpow_mul hLpos.le, show ι * (k : ℝ) * ((1 : ℝ) / 2) = ι * (k : ℝ) / 2 by ring]
          _ ≤ (P.slotNumber : ℝ) ^ ((1 : ℝ) / 2) :=
              Real.rpow_le_rpow (Real.rpow_nonneg hLpos.le _) hslot_ge (by norm_num)
      rw [show -(ι * (k : ℝ)) / 2 = -(ι * (k : ℝ) / 2) by ring, Real.rpow_neg hLpos.le, one_div]
      exact inv_anti₀ (Real.rpow_pos_of_pos hLpos _) hge
    have hsqrt_part : Real.sqrt ((((k * (2 * R) : ℕ) : ℝ) + 1) ^ k *
          (Real.exp (-P.firstScale) + (Y : ℝ) ^ (-(1 : ℝ) / 5))) ≤
        Real.sqrt ((3 * (k : ℝ) * L ^ ϱ) ^ k * (L ^ (-B₀) + L ^ (-(B₀ - 1) / 5))) :=
      Real.sqrt_le_sqrt (mul_le_mul (pow_le_pow_left₀ (by positivity) hm1_le k)
        (add_le_add hexp_first hY_neg5) (by positivity) (by positivity))
    have hc1 := mul_le_mul_of_nonneg_left hsqrt_slot hCraw_pos.le
    have hc2 := mul_le_mul_of_nonneg_left hrawSav_le hCraw_pos.le
    have hc3 := mul_le_mul_of_nonneg_left hsqrt_part hCraw_pos.le
    change C_raw * _ ≤ L ^ (-F) / 3
    rw [mul_add, mul_add]
    linarith only [hc1, hc2, hc3, ht1, ht2, ht3]
  have hmom_bd := hmom lam J R N hNm Jp M₁ M₂ Y D s t₀ r_tilde hsc hv_all
    (hm_le.trans h2kϱ)
    ((mul_le_mul_of_nonneg_left hexp_first (by norm_num : (0 : ℝ) ≤ 2)).trans h2eB)
    (hY5c.trans hY_lo) (hY10A.trans hY_lo) hlogY h4YH hraw_third
  -- Bridge P.moment (2 * R) to the Fin-k-indexed M_R of MinContrSharpForAllA0
  have hAY : KcThm16.AY N k lam Y = P.active := AY_eq hgs hdisj Y
  have hVV : Vmass N k lam = VV lam N Jp := (VV_eq hgs).symm
  have hκ : ((Nat.factorial (J + 1) : ℝ) ^ k) / (Vmass N k lam ^ (J + 1)) = P.κ := by
    unfold CM.MomentParams.κ; rw [hVV]
  have hMin (u : ℤ) (a b : ℕ) :
      ((ψ ((u : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
        MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1 \ majorArcs (Real.log (N : ℝ)) A₀ Y))
          (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
            (((u - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ))) = Hrel P.ψ P.level P.Y u a b := rfl
  have hCset : (Finset.Icc 1 (8 * D * Y)).filter (fun c : ℕ => ∃ S : Fin k → Finset ℕ,
      (∀ i, S i ∈ (markSet N k lam i).powersetCard (J + 1)) ∧ c = ∏ i, ∏ p ∈ S i, p) = P.cset := by
    ext c
    simp only [CM.MomentParams.cset, Finset.mem_filter]
    exact and_congr_right fun _ => prodCard_iff hgs (J + 1) c
  have hG : (fun (c : ℕ) (r : ℝ) =>
      (∀ b ∈ c.divisors.filter (fun b => b ∈ KcThm16.AY N k lam Y ∧ D ≤ c / b ∧ c / b < 2 * D),
        ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((49 : ℝ) / 100)⌋₊,
          (Y : ℝ) ^ (-(51 : ℝ) / 100) < |(l : ℝ) * ((c / b : ℕ) : ℝ) * r - (round ((l : ℝ) * ((c / b : ℕ) : ℝ) * r) : ℝ)|) ∧
      (∀ I : Finset (Fin k), ∀ hI : I.Nonempty,
        let i_star := I.max' hI
        let lam_star := lam ((i_star : ℕ) + 1)
        let Z_set := (Finset.Icc 1 N).filter (fun n => ∃ f : Fin k → ℕ, (∀ i ∈ I.erase i_star, f i ∈ markSet N k lam i) ∧ n = ∏ i ∈ I.erase i_star, f i)
        let T_set := (Finset.Icc 1 N).filter (fun n => ∃ f : Fin k → ℕ, (∀ i ∈ Finset.univ \ I, f i ∈ markSet N k lam i) ∧ n = ∏ i ∈ Finset.univ \ I, f i)
        let V_out := ∏ i ∈ Finset.univ \ I, ∑ p ∈ markSet N k lam i, (1 : ℝ) / (p : ℝ)
        let D_sub := (c.divisors.filter (fun b => b ∈ KcThm16.AY N k lam Y ∧ D ≤ c / b ∧ c / b < 2 * D)).image (fun b => c / b)
        let badT := fun (Tf : ℕ) =>
          ∃ d₁ ∈ D_sub, ∃ d₂ ∈ D_sub, ∃ Z₁ ∈ Z_set, ∃ Z₂ ∈ Z_set,
            d₁ * Z₁ ≠ d₂ * Z₂ ∧
            |((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (Tf : ℝ) * r) -
              (round ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (Tf : ℝ) * r) : ℝ)| <
              100 * Real.exp (-lam_star)
        ∑ Tf ∈ T_set.filter badT, (1 : ℝ) / ((Tf : ℝ) * V_out) ≤ Real.exp (-lam_star / 4))) = P.good := by
    funext c ρ
    apply propext
    have hdiv_eq :
        c.divisors.filter (fun b => b ∈ KcThm16.AY N k lam Y ∧ D ≤ c / b ∧ c / b < 2 * D) =
        P.divisors c := by
      ext b; simp only [CM.MomentParams.divisors, Finset.mem_filter, hAY]; rfl
    have hcof_eq :
        (c.divisors.filter (fun b => b ∈ KcThm16.AY N k lam Y ∧ D ≤ c / b ∧ c / b < 2 * D)).image
          (fun b => c / b) = P.cofactors c := by
      unfold CM.MomentParams.cofactors; rw [hdiv_eq]
    unfold CM.MomentParams.good
    refine and_congr ?_ ?_
    · rw [hdiv_eq]; rfl
    · rw [← forall_fin_subsets]
      refine forall_congr' fun I => forall_congr' fun hI => ?_
      have hmax_eq : (I.map Fin.valEmbedding).max' hI.map = (I.max' hI : ℕ) :=
        max'_map_val I hI hI.map
      have hsc_eq : sc lam ((I.map Fin.valEmbedding).max' hI.map) = lam ((I.max' hI : ℕ) + 1) := by
        rw [hmax_eq]; exact hgs.1 (I.max' hI) (I.max' hI).2
      have hV_eq : VV lam N (Jp \ I.map Fin.valEmbedding) =
          ∏ i ∈ Finset.univ \ I, ∑ p ∈ markSet N k lam i, (1 : ℝ) / (p : ℝ) := by
        rw [← sdiff_map I, VV_map hgs]
      have hT_mem (Tf : ℕ) : (Tf ∈ Finset.Icc 1 N ∧ ∃ f : Fin k → ℕ,
            (∀ i ∈ Finset.univ \ I, f i ∈ markSet N k lam i) ∧ Tf = ∏ i ∈ Finset.univ \ I, f i) ↔
          (Tf ∈ Finset.Icc 1 N ∧ IsActiveProd lam N (Jp \ I.map Fin.valEmbedding) Tf) :=
        and_congr_right fun _ => by rw [← sdiff_map I]; exact prodOn_iff hgs (Finset.univ \ I) Tf
      have hZ_mem (Z : ℕ) : (Z ∈ Finset.Icc 1 N ∧ ∃ f : Fin k → ℕ,
            (∀ i ∈ I.erase (I.max' hI), f i ∈ markSet N k lam i) ∧ Z = ∏ i ∈ I.erase (I.max' hI), f i) ↔
          (Z ∈ Finset.Icc 1 N ∧ IsActiveProd lam N ((I.map Fin.valEmbedding).erase ((I.map Fin.valEmbedding).max' hI.map)) Z) :=
        and_congr_right fun _ => by rw [hmax_eq, ← erase_map I (I.max' hI)]; exact prodOn_iff hgs _ Z
      dsimp only
      unfold CM.MomentParams.logScale
      rw [hV_eq, hsc_eq]
      refine Iff.of_eq (congrArg (· ≤ Real.exp (-lam ((I.max' hI : ℕ) + 1) / 4)) ?_)
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext Tf
      unfold CM.MomentParams.exceptional CM.MomentParams.productsOn CM.MomentParams.logScale distInt
      simp only [Finset.mem_filter]
      rw [hcof_eq, hsc_eq]
      simp only [hT_mem, hZ_mem]
      rfl
  rw [one_mul]
  refine le_trans (le_of_eq (congrArg norm ?_))
    (by
      change ‖P.moment (2 * R)‖ ≤ LL N ^ (-(2 * (R : ℝ)) * F)
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hmom_bd)
  unfold CM.MomentParams.moment
  refine Finset.sum_congr ?_ ?_
  · ext γ
    rw [Finset.mem_filter, Finset.mem_filter, Fintype.mem_piFinset, Fintype.mem_piFinset]
    refine and_congr ?_ ?_
    · refine forall_congr' fun j => ?_
      unfold CM.MomentParams.states
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product, Finset.mem_product, hCset, ← hG]
      refine and_congr (and_congr ?_ Iff.rfl) Iff.rfl
      unfold CM.MomentParams.wbox Wbd tau
      dsimp only
      constructor
      · intro h; exact Finset.mem_filter.mpr (Finset.mem_filter.mp h)
      · intro h; exact Finset.mem_filter.mpr (Finset.mem_filter.mp h)
    · have hzero : (⟨0, Nat.succ_pos _⟩ : Fin (2 * R + 1)) = 0 := Fin.ext rfl
      have hlast : (⟨2 * R, Nat.lt_succ_self _⟩ : Fin (2 * R + 1)) = Fin.last (2 * R) := Fin.ext rfl
      rw [hzero, hlast]
      simp only [CM.MomentParams.allowed, hAY, agreeLines, det]
      rfl
  · intro γ _
    rw [hκ]
    refine congrArg (fun a : ℂ => (P.κ : ℂ) * (∏ p ∈ pathPrimes γ, (((1 : ℝ) / ((p : ℝ) + 1)) : ℂ)) * a) ?_
    refine Finset.prod_congr rfl fun j _ => ?_
    dsimp only [CM.MomentParams.edge]
    rw [← hVV, ← hMin]
    dsimp only [P, det]
    push_cast
    rfl

end

end KcThm16
