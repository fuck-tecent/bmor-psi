import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Sieve062
import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Actual061
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispScales

-- Fixed-residue adaptation of ActualMoment, ActualFinal.
section SourceActualMoment

noncomputable section
open Finset Real DistributionSieve.High
open scoped Classical
namespace Pascal.Actual

theorem shifted_single (k d : ℕ) {H L : ℕ} (hH : 1 ≤ H) (hl : 24576 ≤ log H)
    (hL : 0 < L) (hL' : L ≤ H) (hk : 0 < k) :
    (∑ z ∈ Icc 1 (6*L), ((z-d).divisors.card:ℝ)^k) ≤
      8*L * log H ^ (2 * 2^k) := by
  let S := (Icc 1 (6*L)).filter (fun z => d < z)
  have heq : ∑ z ∈ S, ((z-d).divisors.card:ℝ)^k =
      ∑ z ∈ Icc 1 (6*L), ((z-d).divisors.card:ℝ)^k := by
    refine sum_subset (filter_subset _ _) fun z hz h => ?_
    have hzd : z ≤ d := not_lt.mp (fun hd => h (mem_filter.mpr ⟨hz,hd⟩))
    simp [Nat.sub_eq_zero_of_le hzd,zero_pow hk.ne']
  rw [← heq]
  have hsub : S.image (fun z => z-d) ⊆ Icc 1 (8*L) := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨ha,hda⟩ := mem_filter.mp ha
    obtain ⟨_,_⟩ := mem_Icc.mp ha
    exact mem_Icc.mpr (by omega)
  have hlog : 1 + log (↑(8*L:ℕ):ℝ) ≤ log H ^ 2 := by
    have h₁ := log_le_log (by positivity : 0 < (↑(8*L:ℕ):ℝ))
      (Nat.cast_le.mpr (Nat.mul_le_mul_left 8 hL'))
    push_cast at h₁ ⊢
    rw [log_mul (by norm_num : (8:ℝ) ≠ 0) (by positivity : (H:ℝ) ≠ 0)] at h₁
    nlinarith only [h₁,hl,log_le_sub_one_of_pos (by norm_num : 0 < (8:ℝ))]
  refine le_trans ?_ ((divisor_moment k (by omega : 0 < 8*L)).trans ?_)
  · refine sum_le_sum_of_injOn (fun z => z-d) ?_ hsub (fun _ _ => le_rfl)
      (fun _ _ _ => by positivity)
    intro x hx y hy he
    have hx' := (mem_filter.mp hx).2
    have hy' := (mem_filter.mp hy).2
    change x-d = y-d at he
    omega
  · rw [pow_mul,Nat.cast_mul,Nat.cast_ofNat]
    have hnn : 0 ≤ 1 + log (↑(8*L:ℕ):ℝ) := add_nonneg zero_le_one (log_natCast_nonneg _)
    push_cast at hnn hlog
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hlog _) (by positivity)

theorem shift_moment (a b d : ℕ) (hb : 0 < b) {H M N : ℕ} (hH : 1 ≤ H) (hl : 24576 ≤ log H)
    (hM : 0 < M) (hN : 0 < N) (hmn : M*N ≤ H) :
    (∑ m ∈ Icc 1 (3*M), ∑ i ∈ Ioc N (2*N),
        ((m*i).divisors.card:ℝ)^a * ((m*i-d).divisors.card:ℝ)^b) ≤
      (M:ℝ)*N*log H ^ shiftCost a b := by
  let D := max (2 * 2^((a+1)*2)) (2 * 2^(b*2))
  have hl' : 1 ≤ log H := by linarith
  have hL := Nat.mul_pos hM hN
  have h₁ := (shifted_single ((a+1)*2) 0 hH hl hL hmn (by omega)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl' (le_max_left _ (2*2^(b*2)))) (by positivity))
  have h₂ := (shifted_single (b*2) d hH hl hL hmn (by omega)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl' (le_max_right (2*2^((a+1)*2)) _)) (by positivity))
  refine (rectangle_by_product M N
    (fun z => (z.divisors.card:ℝ)^a * ((z-d).divisors.card:ℝ)^b) (fun _ => by positivity)).trans ?_
  refine le_trans ?_ ((add_le_add h₁ h₂).trans ?_)
  · rw [← sum_add_distrib]
    apply sum_le_sum
    intro z hz
    rw [Nat.sub_zero z,← mul_assoc,← pow_succ',pow_mul,pow_mul]
    nlinarith only [sq_nonneg ((z.divisors.card:ℝ)^(a+1) - ((z-d).divisors.card:ℝ)^b),
      sq_nonneg ((z.divisors.card:ℝ)^(a+1)),sq_nonneg (((z-d).divisors.card:ℝ)^b)]
  · change 8 * (↑(M*N:ℕ):ℝ) * log H ^ D + 8 * (↑(M*N:ℕ):ℝ) * log H ^ D ≤
      (M:ℝ)*N*log H ^ (D+1)
    rw [pow_succ,Nat.cast_mul]
    have p : 0 ≤ log H := zero_le_one.trans hl'
    linarith only [mul_le_mul_of_nonneg_right (by linarith : (16:ℝ) ≤ log H)
      (by positivity : 0 ≤ (M:ℝ)*N * log H ^ D)]

end Pascal.Actual
end

end SourceActualMoment

section SourceActualFinal

noncomputable section
open Finset Real Filter TwinSwitch.Disp
open scoped Classical
namespace Pascal

def Actual.threshold (A J B : ℕ) := 12+DistributionSieve.High.shiftCost 13 (2*J+B+4)+1+A

lemma Actual.absorb {L m n q : ℝ} (hl : 24576 ≤ L) (hm : 0 ≤ m)
    (hq : 0 < q) (D A : ℕ) :
    2 * (3*n/(q*L^(12+D+1+A)) * L^12 * (m*n*L^D)) ≤ m*n^2/(q*L^A) := by
  have h : 0 < L := by linarith
  have hc : 6 ≤ L := by linarith
  calc
    _ = 6*(m*n^2) / (q*L^A*L) := by
      rw [pow_add L (12+D+1),pow_succ L (12+D),pow_add L 12]
      field_simp
      ring
    _ ≤ L*(m*n^2) / (q*L^A*L) := by gcongr
    _ = _ := by field_simp

theorem actual_error (A J B : ℕ) {a : ℕ} (ha : 0 < a) {η : ℝ} (hη : 0 < η) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∀ᶠ H : ℕ in atTop,
    ∀ M N Q R S : ℕ, 0 < M → M*N ≤ H → 0 < Q → (Q:ℝ)*(H:ℝ)^η ≤ N →
    ∀ {ι : Type} [DecidableEq ι] (I : Finset ι) (mods : ι → Finset ℕ),
    (∀ b ∈ I, mods b ⊆ Icc Q (2*Q)) →
    (∀ b ∈ I, ∀ q ∈ mods b, q.Coprime a) →
    (∀ q ∈ Icc Q (2*Q), ((I.filter (fun b => q ∈ mods b)).card:ℝ) ≤
      (q.divisors.card:ℝ)^B) →
    ∀ (β : ι → ℕ → ℂ) (F : ℕ → ℝ), (∀ b ∈ I, ColumnWeight H R S J K (β b)) →
    (∀ b ∈ I, ∀ t ∈ bulkT R S, β b t ≠ 0 → t.Coprime a) → ShortWeight H N K F →
    (∑ b ∈ I, ∑ q ∈ mods b,
      ‖smooth M (count a N (bulkT R S) (β b) F q) (count a N (bulkT R S) (β b) F q) -
        weightedPairs N (bulkT R S) (β b) F q (pairCount a M)‖) ≤
        (M:ℝ)*(N:ℝ)^2/(Q*log H ^ A) := by
  let D := DistributionSieve.High.shiftCost 13 (2*J+B+4)
  let K₀ := Actual.threshold A J B
  refine ⟨K₀,?_⟩
  intro K hK
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (24576:ℝ),
    ((tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (a:ℝ),
    log_le_power K₀ η hη] with H hH hl hpow hb
  change 24576 ≤ log H at hl
  change (a:ℝ) ≤ (H:ℝ)^η at hpow
  rw [Real.rpow_natCast] at hb
  intro M N Q R S hM hmn hQ hgeom ι _ I mods hW hq hmult β F hβ hat hF
  have haN : a ≤ N := Nat.cast_le.mp (hpow.trans ((le_mul_of_one_le_left (by positivity)
    (Nat.one_le_cast.mpr hQ)).trans hgeom))
  have hN := ha.trans_le haN
  have hl₁ : 1 ≤ log H := by linarith
  have hl' : 0 < log H := zero_lt_one.trans_le hl₁
  have hw : 0 < log H ^ K₀ := by positivity
  have hf : log H ^ K₀ ≤ log H ^ K := pow_le_pow_right₀ hl₁ hK
  have hr := Actual.shift_moment 13 (2*J+B+4) a (by omega) hH hl hM hN hmn
  exact (Actual.all_moduli (M:=M) I mods hW hq hmult β F hβ hat hF hf hN haN hQ hw
    ((mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg Q)).trans hgeom)).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr (by positivity))
      (by norm_num)).trans (Actual.absorb hl (Nat.cast_nonneg _) (Nat.cast_pos.mpr hQ) D A))

end Pascal
end

end SourceActualFinal
