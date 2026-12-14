import Conjectures.Oeis.A167604.AxisBridge

/- Private A167604. Exact reduction through two logarithmic derivative inputs.
   GPT-6 (OpenAI Codex), model user seafire (@Ununi1). -/
namespace ChuaRows
open ChuaTransfer ChuaHad ChuaPoint
noncomputable section

theorem K_eq (m : ℕ) (w : ℂ) : ChuaTransfer.K w m = ChuaHad.moment m w := by
  simp only [ChuaTransfer.K,ChuaHad.moment,z,one_div,add_comm (2*(m:ℂ)) 1]

theorem diff_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (m : ℕ) (g : ℝ) :
    diffTerm χ m g = (M χ g:ℂ) * ChuaTransfer.K (-(g:ℂ)*Complex.I) m := by
  rw [K_eq]
  simp only [diffTerm,ChuaHad.moment,neg_mul,sub_eq_add_neg]

theorem from_row {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hr : Row χ) :
    Rows q 0 (if χ (-1) = 1 then 0 else 1) (fun n => χ (n:ZMod q)) := by
  obtain ⟨hs,hz⟩ := zero_row hr
  obtain ⟨hi,hs',he⟩ := mult hs
  refine ⟨Idx (M χ), hi, ordinate (M χ), hs', ?_, ?_⟩
  · rw [he]
    linarith only [hz]
  intro m
  obtain ⟨_,hm,hh⟩ := infinite_axis hr m
  have hy : Summable fun g => (M χ g:ℂ) * ChuaTransfer.K (-(g:ℂ)*Complex.I) m := by
    exact hm.congr (diff_eq χ m)
  have ht := (collapse (M χ) (fun g => ChuaTransfer.K (-(g:ℂ)*Complex.I) m) hy).2
  have hg (j : ℕ) : (height 0 (if χ (-1) = 1 then 0 else 1) j : ℂ) = lambda χ j := by
    unfold height lambda parity
    split <;> push_cast <;> ring
  have hz' : D χ (1/2 + z m) =
      -Dsum (PrimeMoments.coeff (fun n => χ (n:ZMod q))) m := dirichlet_moment χ m
  rw [hz',log_derivative_at_three_halves] at hh
  simp only [diff_eq] at hh
  unfold axis ordinate
  rw [ht]
  simp only [hg,Nat.cast_zero,zero_mul,add_zero]
  have he' (j : ℕ) : ChuaTransfer.K (lambda χ j) m = ChuaHad.moment m (lambda χ j) :=
    K_eq m _
  simp_rw [he']
  linear_combination -hh

theorem from_zeta {ρ : ℕ → ℂ} {B : ℂ} (hz : ZetaFractions ρ B)
    (hr : ∀ n, (ρ n).re = 1/2) (hρ : Summable (fun n => ‖ρ n‖ ^ (-2:ℝ)))
    (ha : ZetaAnchor ρ) : Rows 1 1 0 (fun _ => 1) := by
  obtain ⟨hs,hb⟩ := zeta_zero_row hr hρ ha
  refine ⟨ℕ,inferInstance, fun n => (ρ n).im,hs,?_,?_⟩
  · rw [Nat.cast_one,Real.log_one]
    linarith only [hb]
  intro m
  obtain ⟨_,_,hh⟩ := infinite_zeta hz hr hρ m
  have he : DZ (1/2 + z m) = -Dsum (PrimeMoments.coeff (fun _ => 1)) m := by
    simpa only [Dsum,PrimeMoments.coeff,mul_one] using zeta_moment m
  rw [he,zeta_three_halves] at hh
  have hg (j : ℕ) : (height 1 0 j : ℂ) = shift 2 j := by
    unfold height shift
    push_cast
    ring
  simp only [axis, hg, K_eq,Nat.cast_one,one_mul]
  simp only [zterm] at hh
  linear_combination -hh

theorem three_le {q : ℕ} (hq : 0 < q) (χ : DirichletCharacter ℂ q) (hne : χ ≠ 1) :
    3 ≤ q := by
  have : NeZero q := ⟨hq.ne'⟩
  have hc := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  have htwo : 1 < Nat.card (DirichletCharacter ℂ q) :=
    by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card_iff.mpr ⟨χ,1,hne⟩
  rw [hc] at htwo
  by_contra h
  have : q = 1 ∨ q = 2 := by omega
  rcases this with e|e <;> rw [e] at htwo <;> revert htwo <;> decide

theorem original_of_partial_fractions (ho : Official) (hgrh : CriticalLine)
    {ρ : ℕ → ℂ} {B : ℂ} (hz : ZetaFractions ρ B)
    (hr : ∀ n, (ρ n).re = 1/2) (hρ : Summable (fun n => ‖ρ n‖ ^ (-2:ℝ)))
    (ha : ZetaAnchor ρ) :
  open scoped Classical in
  letI := Classical.propDecidable;
  let next (n : ℕ) : ℕ := Nat.minFac (∏ d ∈ n.divisors, (d + n / d))
  let rec product : ℕ → ℕ
  | 0 => 1
  | n + 1 => product n * next (product n)
  let a : ℕ → ℕ
  | 0 => 1
  | n + 1 => next (product n)
  ∀ p : ℕ, p.Prime → ∃ n ≥ 1, a n = p := by
  refine original_of_rows ⟨from_zeta hz hr hρ ha, ?_⟩
  intro f hf χ hp hn
  have : NeZero f := ⟨hf.ne'⟩
  exact from_row χ (ho hgrh f (three_le hf χ hn) χ hp)
end
end ChuaRows
