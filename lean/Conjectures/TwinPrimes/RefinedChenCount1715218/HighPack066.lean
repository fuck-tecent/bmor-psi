import Conjectures.TwinPrimes.RefinedChenCount1715218.ZeroPack057
import Conjectures.TwinPrimes.RefinedChenCount1715218.HighPack064
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispDyad
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispPower

open TwinSwitch.Disp

section ReboundZeroPack065

noncomputable section
open Finset Real
open scoped Classical
namespace Chen1715.High

def shiftCost (a b : ℕ) : ℕ := max (2 * 2^((a+1)*2)) (2 * 2^(b*2)) + 1

theorem rectangle_by_product (M N : ℕ) (f : ℕ → ℝ) (hf : ∀ z, 0 ≤ f z) :
    (∑ m ∈ Icc 1 (3*M), ∑ i ∈ Ioc N (2*N), f (m*i)) ≤
      ∑ z ∈ Icc 1 (6*(M*N)), (z.divisors.card:ℝ) * f z := by
  let P := Icc 1 (3*M) ×ˢ Ioc N (2*N)
  let g (x : ℕ × ℕ) := x.1*x.2
  have hsub (x : ℕ × ℕ) (hx : x ∈ P) : g x ∈ Icc 1 (6*(M*N)) := by
    obtain ⟨hm,hi⟩ := mem_product.mp hx
    obtain ⟨hm,hm'⟩ := mem_Icc.mp hm
    obtain ⟨hi,hi'⟩ := mem_Ioc.mp hi
    exact mem_Icc.mpr ⟨Nat.mul_pos hm (Nat.zero_lt_of_lt hi),
      (Nat.mul_le_mul hm' hi').trans_eq (by ring)⟩
  have heq : (∑ m ∈ Icc 1 (3*M), ∑ i ∈ Ioc N (2*N), f (m*i)) =
      ∑ x ∈ P, f (g x) := by rw [sum_product]
  rw [heq,← sum_fiberwise_of_maps_to hsub]
  apply sum_le_sum
  intro z hz
  let S := P.filter (fun x => g x = z)
  have hcard : S.card ≤ z.divisors.card := by
    apply card_le_card_of_injOn Prod.fst
    · intro x hx
      have he := (mem_filter.mp hx).2
      exact Nat.mem_divisors.mpr ⟨he ▸ dvd_mul_right x.1 x.2,Nat.ne_of_gt (mem_Icc.mp hz).1⟩
    · intro x hx y hy he
      have hx' := mem_filter.mp hx
      have hy' := mem_filter.mp hy
      have hp : 0 < x.1 := (mem_Icc.mp (mem_product.mp hx'.1).1).1
      have h : x.1*x.2 = y.1*y.2 := hx'.2.trans hy'.2.symm
      rw [← he] at h
      exact Prod.ext he (Nat.eq_of_mul_eq_mul_left hp h)
  calc
    _ = ∑ _x ∈ S, f z := sum_congr rfl fun x hx => congrArg f (mem_filter.mp hx).2
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right
                  (Nat.cast_le.mpr hcard) (hf z)

private theorem shifted_single (k d : ℕ) {H L : ℕ} (hH : 1 ≤ H) (hl : 24576 ≤ log H)
    (hL : 0 < L) (hL' : L ≤ H) (hd : d ≤ 2) :
    (∑ z ∈ Icc 1 (6*L), ((z+d).divisors.card:ℝ)^k) ≤
      8*L * log H ^ (2 * 2^k) := by
  have hsub : (Icc 1 (6*L)).image (fun z => z+d) ⊆ Icc 1 (8*L) := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨_,_⟩ := mem_Icc.mp ha
    exact mem_Icc.mpr (by omega)
  have hlog : 1 + log (↑(8*L:ℕ):ℝ) ≤ log H ^ 2 := by
    have h₁ := log_le_log (by positivity : 0 < (↑(8*L:ℕ):ℝ))
      (Nat.cast_le.mpr (Nat.mul_le_mul_left 8 hL'))
    push_cast at h₁ ⊢
    rw [log_mul (by norm_num : (8:ℝ) ≠ 0) (by positivity : (H:ℝ) ≠ 0)] at h₁
    nlinarith only [h₁,hl,log_le_sub_one_of_pos (by norm_num : 0 < (8:ℝ))]
  refine le_trans ?_ ((divisor_moment k (by omega : 0 < 8*L)).trans ?_)
  · exact sum_le_sum_of_injOn (fun z => z+d) (fun _ _ _ _ h => Nat.add_right_cancel h)
      hsub (fun _ _ => le_rfl) (fun _ _ _ => by positivity)
  · rw [pow_mul,Nat.cast_mul,Nat.cast_ofNat]
    have hnn : 0 ≤ 1 + log (↑(8*L:ℕ):ℝ) := add_nonneg zero_le_one (log_natCast_nonneg _)
    push_cast at hnn hlog
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hlog _) (by positivity)

theorem shift_moment (a b : ℕ) {H M N : ℕ} (hH : 1 ≤ H) (hl : 24576 ≤ log H)
    (hM : 0 < M) (hN : 0 < N) (hmn : M*N ≤ H) :
    (∑ m ∈ Icc 1 (3*M), ∑ i ∈ Ioc N (2*N),
        ((m*i).divisors.card:ℝ)^a * ((m*i+2).divisors.card:ℝ)^b) ≤
      (M:ℝ)*N*log H ^ shiftCost a b := by
  let D := max (2 * 2^((a+1)*2)) (2 * 2^(b*2))
  have hl' : 1 ≤ log H := by linarith
  have hL := Nat.mul_pos hM hN
  have h₁ := (shifted_single ((a+1)*2) 0 hH hl hL hmn (by decide)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl' (le_max_left _ (2*2^(b*2)))) (by positivity))
  have h₂ := (shifted_single (b*2) 2 hH hl hL hmn (by decide)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl' (le_max_right (2*2^((a+1)*2)) _)) (by positivity))
  refine (rectangle_by_product M N
    (fun z => (z.divisors.card:ℝ)^a * ((z+2).divisors.card:ℝ)^b) (fun _ => by positivity)).trans ?_
  refine le_trans ?_ ((add_le_add h₁ h₂).trans ?_)
  · rw [← sum_add_distrib]
    apply sum_le_sum
    intro z hz
    rw [Nat.add_zero z,← mul_assoc,← pow_succ',pow_mul,pow_mul]
    nlinarith only [sq_nonneg ((z.divisors.card:ℝ)^(a+1) - ((z+2).divisors.card:ℝ)^b),
      sq_nonneg ((z.divisors.card:ℝ)^(a+1)),sq_nonneg (((z+2).divisors.card:ℝ)^b)]
  · change 8 * (↑(M*N:ℕ):ℝ) * log H ^ D + 8 * (↑(M*N:ℕ):ℝ) * log H ^ D ≤
      (M:ℝ)*N*log H ^ (D+1)
    rw [pow_succ,Nat.cast_mul]
    have p : 0 ≤ log H := zero_le_one.trans hl'
    linarith only [mul_le_mul_of_nonneg_right (by linarith : (16:ℝ) ≤ log H)
      (by positivity : 0 ≤ (M:ℝ)*N * log H ^ D)]

end Chen1715.High
end

end ReboundZeroPack065

section ReboundHighPack066

noncomputable section
open Finset Real Filter TwinSwitch.RChenDisp
open scoped Classical
namespace Chen1715.High

lemma Actual.absorb {L m n q e : ℝ} (hl : 24576 ≤ L) (hm : 0 ≤ m)
    (hq : 0 < q) (he : 0 < e) (D A : ℕ) :
    2*e * (2 * (6*n/(q*e*L^(8+D+1+A)) * L^8 * (m*n*L^D))) ≤
      m*n^2/(q*L^A) := by
  have h : 0 < L := by linarith
  have hc : 24 ≤ L := by linarith
  calc
    _ = 24*(m*n^2) / (q*L^A*L) := by
      rw [pow_add L (8+D+1),pow_succ L (8+D),pow_add L 8]
      field_simp
      <;> ring
    _ ≤ L*(m*n^2) / (q*L^A*L) := by gcongr
    _ = _ := by field_simp

theorem actual_error (A B : ℕ) {u : ℝ} (hu : 0 < u) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∀ᶠ H : ℕ in atTop,
    ∀ M N Q R S E : ℕ, 0 < M → M*N ≤ H → 0 < N → N ≤ H →
      0 < Q → 0 < R → R ≤ H → 0 < S → S ≤ H →
      0 < E → (Q:ℝ)*(H:ℝ)^(1/10^7:ℝ) ≤ N → (E:ℝ) ≤ (H:ℝ)^(1/10^9:ℝ) →
      ∀ (β : ℕ → ℂ) (F : ℕ → ℝ), ColumnWeight H R S B u β → ShortWeight H N K F →
        ∑ e ∈ aux E, ‖smooth M Q e (count N (bulkT R S) β F e) (count N (bulkT R S) β F e) -
          weightedPairs N Q (bulkT R S) β F e (pairCount M)‖ ≤
        (M:ℝ)*(N:ℝ)^2/(Q*log H ^ A) := by
  let D := shiftCost 9 (2*B+4)
  let K₀ := 8+D+1+A
  refine ⟨K₀,?_⟩
  intro K hK
  filter_upwards [Zero.eventual_room K₀ hu] with H h
  obtain ⟨hH,hl,hb',hd⟩ := h
  intro M N Q R S E hM hmn hN _ hQ _ _ _ _ hE hQ' hE' β F hb hf
  have hl₁ : 1 ≤ log H := by linarith
  have hl' : 0 < log H := zero_lt_one.trans_le hl₁
  have hw : 0 < log H ^ K₀ := by positivity
  have hf' : log H ^ K₀ ≤ log H ^ K := pow_le_pow_right₀ hl₁ hK
  have hr := shift_moment 9 (2*B+4) hH hl hM hN hmn
  refine (sum_le_sum fun e he => (Actual.one_modulus (M := M) hf hb hf' hb' hw hN hQ hE he
    (fun _ hq => Zero.moduli_room hw hd hq he hQ' hE')).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr (by positivity))
        (by norm_num))).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hcard : ((aux E).card:ℝ) ≤ 2*E := by exact_mod_cast Zero.aux_card hE
  exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans
    (Actual.absorb hl (Nat.cast_nonneg _) (Nat.cast_pos.mpr hQ) (Nat.cast_pos.mpr hE) D A)

end Chen1715.High
end

end ReboundHighPack066
