import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Zero046
import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Actual063
import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Center041

-- Fixed-residue adaptation of ZeroVariance.
noncomputable section
open Finset Filter Real TwinSwitch.Disp TwinSwitch.ETwo
open scoped Classical

namespace Pascal.Zero

def varianceSWCut (A J B : ℕ) : ℕ := swCut (A+1) J B

private theorem variance_row {a M N q : ℕ} {β : ℕ → ℂ} {F : ℕ → ℝ}
    (T : Finset ℕ) (E : ℝ)
    (hcenter :
      ‖smooth M (count a N T β F q) (center N T β F q) - mean M N T β F q‖ +
      ‖smooth M (center N T β F q) (center N T β F q) - mean M N T β F q‖ ≤ E) :
    variance a M N T β F q ≤
      ‖smooth M (count a N T β F q) (count a N T β F q) -
        weightedPairs N T β F q (pairCount a M)‖ +
      ‖weightedPairs N T β F q (pairCount a M) - goodZero M N T β F q‖ +
      (goodZero M N T β F q - mean M N T β F q).re + 2*E := by
  rw [Pascal.variance_expand]
  have hA := Complex.re_le_norm
    (smooth M (count a N T β F q) (count a N T β F q) - weightedPairs N T β F q (pairCount a M))
  have hB := Complex.re_le_norm (weightedPairs N T β F q (pairCount a M) - goodZero M N T β F q)
  have hC := Complex.re_le_norm
    (-(smooth M (count a N T β F q) (center N T β F q) - mean M N T β F q))
  have hD := Complex.re_le_norm
    (smooth M (center N T β F q) (center N T β F q) - mean M N T β F q)
  have hnn := norm_nonneg (smooth M (center N T β F q) (center N T β F q) - mean M N T β F q)
  simp only [Complex.sub_re,Complex.neg_re,norm_neg] at *
  linarith only [hA,hB,hC,hD,hcenter,hnn]

private theorem sum_centers_le {ι : Type} [DecidableEq ι] {H M N Q A B : ℕ} {δ : ℝ}
    (I : Finset ι) (mods : ι → Finset ℕ)
    (hH : 0 < H) (hl : 5 ≤ log H) (hQ : 0 < Q) (hQH : Q ≤ H)
    (hW : ∀ b ∈ I, mods b ⊆ Icc Q (2*Q))
    (hmult : ∀ q ∈ Icc Q (2*Q), ((I.filter (fun b => q ∈ mods b)).card:ℝ) ≤
      (q.divisors.card:ℝ)^B)
    (hpow : log H^(A+2*2^B+1) ≤ (H:ℝ)^δ) :
    (∑ b ∈ I,∑ _q ∈ mods b, 2*((M:ℝ)*N^2/((Q:ℝ)^2*(H:ℝ)^δ))) ≤
      (M:ℝ)*N^2/(Q*log H^A) := by
  have h₁ : 4 ≤ log H := by linarith
  have hp : (4:ℝ)*log H^(A+2*2^B) ≤ (H:ℝ)^δ := by
    rw [pow_succ'] at hpow
    exact (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans hpow
  calc
    _ = (∑ b ∈ I, ((mods b).card:ℝ))*(2*((M:ℝ)*N^2/((Q:ℝ)^2*(H:ℝ)^δ))) := by
      simp [sum_mul,nsmul_eq_mul]
    _ ≤ (2*(Q:ℝ)*log H^(2*2^B:ℕ))*(2*((M:ℝ)*N^2/((Q:ℝ)^2*(H:ℝ)^δ))) :=
      mul_le_mul_of_nonneg_right (count_moduli_le hH hl hQ hQH I mods hW hmult) (by positivity)
    _ = ((M:ℝ)*N^2/(Q*log H^A))*((4*log H^(A+2*2^B))/(H:ℝ)^δ) := by
      rw [pow_add]
      field_simp
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr hp)

private theorem sum_spectral_le {ι : Type} [DecidableEq ι] {H M N Q A : ℕ} {δ : ℝ}
    (I : Finset ι) (mods : ι → Finset ℕ) (f : ι → ℕ → ℝ)
    (hH : 0 < H) (hl : 1 ≤ log H) (hQ : 0 < Q)
    (hI : (I.card:ℝ) ≤ (H:ℝ)^(δ/2))
    (hpow : log H^A ≤ (H:ℝ)^(δ/2))
    (hf : ∀ b ∈ I, (∑ q ∈ mods b,f b q) ≤ (M:ℝ)*N^2/(Q*(H:ℝ)^δ)) :
    (∑ b ∈ I,∑ q ∈ mods b, f b q) ≤ (M:ℝ)*N^2/(Q*log H^A) := by
  have hx : (0:ℝ) < H := Nat.cast_pos.mpr hH
  have he : (H:ℝ)^δ = (H:ℝ)^(δ/2)*(H:ℝ)^(δ/2) := by
    rw [← rpow_add hx]
    congr 1
    ring
  calc
    _ ≤ ∑ _b ∈ I,(M:ℝ)*N^2/(Q*(H:ℝ)^δ) := sum_le_sum hf
    _ = (I.card:ℝ)*((M:ℝ)*N^2/(Q*(H:ℝ)^δ)) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (H:ℝ)^(δ/2)*((M:ℝ)*N^2/(Q*(H:ℝ)^δ)) :=
      mul_le_mul_of_nonneg_right hI (by positivity)
    _ = (M:ℝ)*N^2/(Q*(H:ℝ)^(δ/2)) := by rw [he]; field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg Q))

 
theorem eventually_variance (A J B : ℕ) {a : ℕ} (ha : 0 < a) {η δ : ℝ}
    (hη : 0 < η) (hδ : 0 < δ) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∀ᶠ H : ℕ in atTop,
    ∀ M N Q R S : ℕ, 0 < M → 0 < N → M*N ≤ H → 0 < Q → 0 < R → 0 < S →
    4*(R*S) ≤ H → (Q:ℝ)*(H:ℝ)^η ≤ N → (Q:ℝ)*R*S*(H:ℝ)^(10*δ) ≤ M →
    ∀ {ι : Type} [DecidableEq ι] (I : Finset ι) (mods : ι → Finset ℕ),
    (I.card:ℝ) ≤ (H:ℝ)^(δ/2) →
    (∀ b ∈ I, mods b ⊆ Icc Q (2*Q)) →
    (∀ b ∈ I, ∀ q ∈ mods b, q.Coprime a) →
    (∀ q ∈ Icc Q (2*Q), ((I.filter (fun b => q ∈ mods b)).card:ℝ) ≤
      (q.divisors.card:ℝ)^B) →
    ∀ (β : ι → ℕ → ℂ) (F : ℕ → ℝ), (∀ b ∈ I, ColumnWeight H R S J K (β b)) →
    (∀ b ∈ I, ∀ t ∈ bulkT R S, β b t ≠ 0 → t.Coprime a) → ShortWeight H N K F →
    Prime.SW H N (varianceSWCut A J B) 2 (varianceSWCut A J B) F →
    (∀ b ∈ I, (∑ q ∈ mods b,
      ‖weightedPairs N (bulkT R S) (β b) F q (pairCount a M) -
        goodZero M N (bulkT R S) (β b) F q‖) ≤ (M:ℝ)*N^2/(Q*(H:ℝ)^δ)) →
    (∑ b ∈ I,∑ q ∈ mods b, variance a M N (bulkT R S) (β b) F q) ≤
      (M:ℝ)*N^2/(Q*log H^A) := by
  obtain ⟨Kact,hact⟩ := Pascal.actual_error (A+1) J B ha hη
  refine ⟨max Kact (trimCut (A+1+1) J B),?_⟩
  intro K hK
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hact K ((le_max_left ..).trans hK),eventually_zero_error (A+1) J B hη,
    Pascal.Center.center_errors J K δ hδ, hlog.eventually_ge_atTop (5:ℝ),
    log_le_power (A+1+2*2^B+1:ℕ) δ hδ,log_le_power (A+1:ℕ) (δ/2) (by positivity)]
    with H hact hzero hcenter hl hpowC hpowS
  change 5 ≤ log H at hl
  rw [Real.rpow_natCast] at hpowC hpowS
  intro M N Q R S hM hN hMN hQ hR hS hRSH hgeom hsep ι _ I mods hI hW hqa hmult β F hβ hβa hF hSW hspec
  have hNH := (Nat.le_mul_of_pos_left N hM).trans hMN
  have hH := hN.trans_le hNH
  have hQH : Q ≤ H := by
    have hone := one_le_rpow (Nat.one_le_cast.mpr hH) hη.le
    exact (Nat.cast_le.mp ((le_mul_of_one_le_right (Nat.cast_nonneg Q) hone).trans hgeom)).trans hNH
  let T := bulkT R S
  let E := (M:ℝ)*N^2/((Q:ℝ)^2*(H:ℝ)^δ)
  let act (b : ι) (q : ℕ) :=
    ‖smooth M (count a N T (β b) F q) (count a N T (β b) F q) -
      weightedPairs N T (β b) F q (pairCount a M)‖
  let spec (b : ι) (q : ℕ) :=
    ‖weightedPairs N T (β b) F q (pairCount a M) - goodZero M N T (β b) F q‖
  let z (b : ι) (q : ℕ) := (goodZero M N T (β b) F q - mean M N T (β b) F q).re
  have hA := hact M N Q R S hM hMN hQ hgeom I mods hW hqa hmult β F hβ hβa hF
  have hZ := hzero M N Q R S K hN hNH hQ (Nat.mul_pos hR hS) hRSH ((le_max_right ..).trans hK)
    hgeom I mods hW hmult β F hβ hF hSW
  have hC := sum_centers_le (M:=M) (N:=N) I mods hH hl hQ hQH hW hmult hpowC
  have hS' := sum_spectral_le I mods spec hH (by linarith) hQ hI hpowS hspec
  let budget := (M:ℝ)*N^2/(Q*log H^(A+1))
  calc
    _ ≤ ∑ b ∈ I,∑ q ∈ mods b, (act b q + spec b q + z b q + 2*E) := by
      refine sum_le_sum fun b hb => sum_le_sum fun q hq => ?_
      exact variance_row T E (hcenter M N Q R S T (β b) F a q hQ hN hR hS hMN hsep
        Subset.rfl (hβ b hb) hF (hβa b hb) (hW b hb hq) (hqa b hb q hq))
    _ ≤ budget+budget+budget+budget := by
      simp only [sum_add_distrib]
      exact add_le_add (add_le_add (add_le_add hA hS') hZ) hC
    _ = 4*((M:ℝ)*N^2/(Q*log H^A*log H)) := by dsimp [budget]; rw [pow_succ]; ring
    _ ≤ _ := by
      rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
      have hnonneg : 0 ≤ (M:ℝ)*(N:ℝ)^2*(Q*log H^A) := by positivity
      nlinarith only [mul_le_mul_of_nonneg_right (show (4:ℝ) ≤ log H by linarith) hnonneg]

end Pascal.Zero
end
