import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispBulkDefs
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispS3
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.ETwo

section PartDispBulkRaw

open Finset SwitchSqrt TwinSwitch.ETwo
open scoped Classical ComplexConjugate

namespace TwinSwitch.Disp
noncomputable section

lemma bulk_sum_sub (I : Finset ℕ) (β : ℕ → ℂ) (Q R S : ℕ)
    (g f k : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) (c : ℂ) :
    bulkSum I β Q R S g - (bulkSum I β Q R S f + c * bulkSum I β Q R S k) =
      bulkSum I β Q R S
        (fun q t u i j => g q t u i j - (f q t u i j + c * k q t u i j)) := by
  simp only [bulkSum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun q _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : i ≠ j ∧ i ≡ j [MOD q]
  · simp only [ite_eq_left h, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun t _ => sum_congr rfl fun u _ => ?_
    split_ifs <;> ring
  · simp [h]

lemma jointNZ_eq_rawInner {I : Finset ℕ} {N Q R S : ℕ} (m : BulkRange I N Q R S)
    (β : ℕ → ℂ) (M H q : ℕ) {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) :
    (∑ t ∈ bulkT R S, ∑ u ∈ bulkT R S, if t.Coprime u then
        β t * conj (β u) * jointNZ M H q t u i j else 0) =
    rawInner β M H (R*S) 0 q i j := by
  simp only [bulkT, sum_filter, rawInner]
  refine sum_congr rfl fun t ht => ?_
  by_cases ht' : Odd t
  · rw [ite_eq_left ht']
    refine sum_congr rfl fun u hu => ?_
    have hit := m.coprime_t hi ht
    have hju := m.coprime_t hj hu
    by_cases hc : t.Coprime u
    · by_cases hu' : Odd u
      · rw [ite_eq_left hu', ite_eq_left hc, ite_eq_left ⟨hc,ht',hu',hit,hju⟩]
        unfold jointNZ
        ring
      · simp [modCond, hu']
    · simp [modCond, hc]
  · simp [modCond, ht']

lemma bulk_jointNZ_eq_raw {I : Finset ℕ} {N Q R S : ℕ} (m : BulkRange I N Q R S)
    (β : ℕ → ℂ) (M H : ℕ) :
    bulkSum I β Q R S (jointNZ M H) =
      raw (shortMarker I) β M N Q R S H 0 := by
  simp only [bulkSum, raw, mul_sum]
  refine sum_congr rfl fun q _ => ?_
  symm
  have hz (i j : ℕ) (h : i ∉ I ∨ j ∉ I) :
      (if pairCond q i j then
        (bumpFun ((q:ℝ)/Q):ℂ) * shortMarker I i * conj (shortMarker I j) *
          rawInner β M H (R*S) 0 q i j else 0) = 0 := by
    rcases h with h|h <;> simp [shortMarker, h]
  refine Eq.trans (sum_subset m.hsub (fun i _ hi => sum_eq_zero fun j _ => hz i j (Or.inl hi))).symm ?_
  refine sum_congr rfl fun i hi => ?_
  refine Eq.trans (sum_subset m.hsub (fun j _ hj => hz i j (Or.inr hj))).symm ?_
  refine sum_congr rfl fun j hj => ?_
  have hc : pairCond q i j ↔ i ≠ j ∧ i ≡ j [MOD q] :=
    ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1, m.coprime_pair hi hj h.1, h.2⟩⟩
  by_cases h : i ≠ j ∧ i ≡ j [MOD q]
  · rw [ite_eq_left (hc.mpr h), ite_eq_left h, jointNZ_eq_rawInner m β M H q hi hj]
    simp [shortMarker,hi,hj,bumpC]
  · rw [ite_eq_right (mt hc.mp h), ite_eq_right h, mul_zero]

end
end TwinSwitch.Disp

end PartDispBulkRaw

section PartDispBulkNorm

open Finset SwitchSqrt TwinSwitch.ETwo
open scoped Classical ComplexConjugate

namespace TwinSwitch.Disp
noncomputable section

private lemma norm_sum_budget {I : Finset ℕ} {f : ℕ → ℂ} {B D : ℝ}
    (hD : (I.card:ℝ) ≤ D) (hB : 0 ≤ B) (hf : ∀ i ∈ I, ‖f i‖ ≤ B) :
    ‖∑ i ∈ I, f i‖ ≤ D*B := by
  refine (norm_sum_le _ _).trans ((sum_le_sum hf).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hD hB

lemma bulkSum_norm {I : Finset ℕ} {N Q R S : ℕ} {β : ℕ → ℂ} {B E : ℝ}
    {g : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ}
    (m : BulkRange I N Q R S) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hβ : ∀ t ∈ bulkT R S, ‖β t‖ ≤ B)
    (hg : ∀ q ∈ qWindow Q, ∀ i ∈ I, ∀ j ∈ I, i ≠ j → i ≡ j [MOD q] →
      ∀ t ∈ bulkT R S, ∀ u ∈ bulkT R S, t.Coprime u → ‖g q t u i j‖ ≤ E) :
    ‖bulkSum I β Q R S g‖ ≤ 192*B^2*Q*(N:ℝ)^2*((R*S:ℕ):ℝ)^2*E := by
  have hi : (I.card:ℝ) ≤ 2*(N:ℝ) := by
    have hn : 0 < N := lt_of_le_of_lt (Nat.zero_le _) m.ht
    exact_mod_cast (card_le_card m.hsub).trans (show (Icc N (2*N)).card ≤ 2*N by
      rw [Nat.card_Icc]; omega)
  have ht : ((bulkT R S).card:ℝ) ≤ 4*((R*S:ℕ):ℝ) := by
    have hm := m.ht0
    exact_mod_cast (card_filter_le _ _).trans
      (show (Icc (R*S) (4*(R*S))).card ≤ 4*(R*S) by rw [Nat.card_Icc]; omega)
  have hq : ((qWindow Q).card:ℝ) ≤ 3*Q := by
    exact_mod_cast (card_filter_le _ _).trans
      (show (Icc 1 (3*Q)).card ≤ 3*Q by rw [Nat.card_Icc]; omega)
  let E₁ := 4*((R*S:ℕ):ℝ) * (4*((R*S:ℕ):ℝ) * (B*B*E))
  let E₂ := 2*(N:ℝ) * (2*N*E₁)
  have h₁ : 0 ≤ E₁ := by unfold E₁; positivity
  have h₂ : 0 ≤ E₂ := by unfold E₂; positivity
  have he : 192*B^2*Q*(N:ℝ)^2*((R*S:ℕ):ℝ)^2*E = 3*Q*E₂ := by
    unfold E₂ E₁
    ring
  rw [he, bulkSum]
  refine norm_sum_budget hq h₂ fun q hq' => ?_
  rw [norm_mul]
  have hb : ‖bumpC ((q:ℝ)/Q)‖ ≤ 1 := by
    rw [bumpC, Complex.norm_real, Real.norm_of_nonneg (bumpFun_nonneg _)]
    exact bumpFun_le_one _
  refine (mul_le_of_le_one_left (norm_nonneg _) hb).trans ?_
  refine norm_sum_budget hi (by positivity : 0 ≤ 2*(N:ℝ)*E₁) fun i hi' => ?_
  refine norm_sum_budget hi h₁ fun j hj' => ?_
  split_ifs with h
  · refine norm_sum_budget ht (by positivity : 0 ≤ 4*((R*S:ℕ):ℝ) * (B*B*E)) fun t ht' => ?_
    refine norm_sum_budget ht (by positivity : 0 ≤ B*B*E) fun u hu' => ?_
    split_ifs with hc
    · rw [norm_mul, norm_mul, RCLike.norm_conj]
      exact mul_le_mul (mul_le_mul (hβ t ht') (hβ u hu') (norm_nonneg _) hB)
        (hg q hq' i hi' j hj' h.1 h.2 t ht' u hu' hc) (norm_nonneg _) (by positivity)
    · rw [norm_zero]
      positivity
  · rwa [norm_zero]

def bulkModulus (Q R S : ℕ) : ℝ := 48*Q*((R*S:ℕ):ℝ)^2

lemma le_bulkModulus {q t u Q R S : ℕ} (hq : q ∈ qWindow Q)
    (ht : t ∈ bulkT R S) (hu : u ∈ bulkT R S) :
    ((q*t*u:ℕ):ℝ) ≤ bulkModulus Q R S := by
  have hq' := (mem_Icc.mp (mem_filter.mp hq).1).2
  have ht' := (mem_Icc.mp (mem_filter.mp ht).1).2
  have hu' := (mem_Icc.mp (mem_filter.mp hu).1).2
  unfold bulkModulus
  exact_mod_cast (Nat.mul_le_mul (Nat.mul_le_mul hq' ht') hu').trans_eq
    (show 3*Q*(4*(R*S))*(4*(R*S)) = 48*Q*(R*S)^2 by ring)

end
end TwinSwitch.Disp

end PartDispBulkNorm

section PartDispBulk

open Finset SwitchSqrt TwinSwitch.ETwo
open scoped Classical

namespace TwinSwitch.Disp

noncomputable section

/-- The part of the third sum whose secondary moduli are coprime and whose
two distinct short primes agree modulo the common factor. -/
def bulk3 (I : Finset ℕ) (β : ℕ → ℂ) (K M Q R S : ℕ) : ℂ :=
  bulkSum I β Q R S (jointCount K M)

/-- Uniform truncation in the common modulus and both product moduli. -/
theorem bulk3_poisson (P : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {I : Finset ℕ} {N Q R S : ℕ}, BulkRange I N Q R S →
      ∀ {K M H : ℕ} {β : ℕ → ℂ} {B : ℝ}, 1 ≤ M → 3*M ≤ K → 0 ≤ B →
      (∀ t ∈ bulkT R S, ‖β t‖ ≤ B) →
      ‖bulk3 I β K M Q R S - (zero3bulk I β M Q R S +
        (M:ℂ) * raw (shortMarker I) β M N Q R S H 0)‖ ≤
        C*B^2*Q*(N:ℝ)^2*((R*S:ℕ):ℝ)^2 * (bulkModulus Q R S/M) *
          (bulkModulus Q R S / (((H+1:ℕ):ℝ)*M))^P := by
  obtain ⟨C,hC,hP⟩ := joint_poisson_bump P
  refine ⟨192*C,by positivity,?_⟩
  intro I N Q R S m K M H β B hM hK hB hβ
  rw [bulk3, zero3bulk, ← bulk_jointNZ_eq_raw m β M H, bulk_sum_sub]
  let E := C * (bulkModulus Q R S/M) * (bulkModulus Q R S / (((H+1:ℕ):ℝ)*M))^P
  have hD : 0 ≤ bulkModulus Q R S := by unfold bulkModulus; positivity
  have hE : 0 ≤ E := by unfold E; positivity
  refine le_trans (bulkSum_norm m hB hE hβ ?_) (le_of_eq ?_)
  · intro q hq i hi j hj hne he t ht u hu htu
    have hq' : 0 < q := (mem_Icc.mp (mem_filter.mp hq).1).1
    have ht' : 0 < t := m.ht0.trans (mem_Icc.mp (mem_filter.mp ht).1).1
    have hu' : 0 < u := m.ht0.trans (mem_Icc.mp (mem_filter.mp hu).1).1
    have hi' := Nat.coprime_mul_iff_right.mpr ⟨m.coprime_q hi hq,
      m.coprime_t hi (mem_filter.mp ht).1⟩
    have hj' := Nat.coprime_mul_iff_right.mpr ⟨m.coprime_q hj hq,
      m.coprime_t hj (mem_filter.mp hu).1⟩
    have hi₀ : 0 < i := (m.hprime i hi).pos
    have hj₀ : 0 < j := (m.hprime j hj).pos
    have h := hP q t u i j K H 0 M hq' ht' hu' hi₀ hj₀ (m.coprime_pair hi hj hne)
      htu hi' hj' he le_rfl (by exact_mod_cast hM) (by rw [zero_add]; exact_mod_cast hK)
    rw [← joint_poisson_split]
    simp only [sub_zero] at h
    refine h.trans ?_
    have hd := le_bulkModulus hq ht hu
    unfold E
    gcongr
  · unfold E
    ring

end
end TwinSwitch.Disp

end PartDispBulk

section PartDispBulkBound

open Finset Filter TwinSwitch.ETwo
open scoped Classical

namespace TwinSwitch.Disp

lemma bulk_ratio {M Q R S H : ℕ} {Y : ℝ} (hm : 1 ≤ M) (hy : 1 ≤ Y)
    (hcut : Y*Q*((R*S:ℕ):ℝ)^2 < ((H+1:ℕ):ℝ)*M) :
    bulkModulus Q R S / (((H+1:ℕ):ℝ)*M) ≤ 48/Y := by
  rw [div_le_div_iff₀ (by positivity) (by positivity), bulkModulus]
  exact le_trans (le_of_eq (show 48*Q*((R*S:ℕ):ℝ)^2*Y = 48*(Y*Q*((R*S:ℕ):ℝ)^2) by ring))
    (mul_le_mul_of_nonneg_left hcut.le (by norm_num))

private lemma bulk_combine {M N Q T C D B Y E : ℝ} {P : ℕ} (hm : 0 < M) (hq : 0 < Q) :
    M*(1^2*B^2*N^2/Q*E) +
      C*(D*B)^2*Q*N^2*T^2*(48*Q*T^2/M)*(48/Y)^P =
    M*N^2/Q*B^2*(E + 48*C*D^2*Q^3*T^4/M^2*(48/Y)^P) := by
  field_simp

theorem bulk3_le (hspec : SpectralInput) (P : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      ∀ {I : Finset ℕ} {Y Z : ℝ} {K M N Q R S H : ℕ} {D B : ℝ} {w : ℕ → ℕ → ℂ},
      BulkRange I N Q R S → Ranges x Y Z M N Q R S H → 3*M ≤ K →
      Y*Q*((R*S:ℕ):ℝ)^2 < ((H+1:ℕ):ℝ)*M → 0 ≤ D → 0 ≤ B →
      (∀ t ∈ bulkT R S, (t.divisors.card:ℝ) ≤ D) →
      (∀ r ∈ Icc R (2*R), ∀ s ∈ Icc S (2*S), ‖w r s‖ ≤ B) →
      ‖bulk3 I (splitWeight R S w) K M Q R S - zero3bulk I (splitWeight R S w) M Q R S‖ ≤
        (M:ℝ)*(N:ℝ)^2/Q*B^2*(x^(1/10^10:ℝ)*Real.sqrt (Y/Z) +
          C*D^2*(Q:ℝ)^3*((R*S:ℕ):ℝ)^4/(M:ℝ)^2*(48/Y)^P) := by
  obtain ⟨C,hC,hp⟩ := bulk3_poisson P
  refine ⟨48*C,by positivity,?_⟩
  filter_upwards [raw_le hspec] with x he
  intro I Y Z K M N Q R S H D B w b m hK hcut hD hB hd hw
  have hb (t : ℕ) (ht : t ∈ bulkT R S) : ‖splitWeight R S w t‖ ≤ D*B :=
    (norm_splitWeight_le w m.hs (m.tpos.trans (mem_Icc.mp (mem_filter.mp ht).1).1) hB hw).trans
      (mul_le_mul_of_nonneg_right (hd _ ht) hB)
  have hp' := hp (H := H) b m.hm hK (mul_nonneg hD hB) hb
  have hα (n : ℕ) (_ : n ∈ Icc N (2*N)) : ‖shortMarker I n‖ ≤ 1 := by
    unfold shortMarker
    split_ifs <;> simp
  have he' := he m (M₀ := 0) (by rw [abs_zero]; positivity) hB hα hw
  have hratio := bulk_ratio m.hm m.hy hcut
  have hm : 0 < (M:ℝ) := by exact_mod_cast m.hm
  have hq : 0 < (Q:ℝ) := by exact_mod_cast m.hq
  have hmod : 0 ≤ bulkModulus Q R S := by unfold bulkModulus; positivity
  let z := (M:ℂ) * raw (shortMarker I) (splitWeight R S w) M N Q R S H 0
  let a := bulk3 I (splitWeight R S w) K M Q R S
  let c := zero3bulk I (splitWeight R S w) M Q R S
  have hz : a - c = z + (a - (c + z)) := by ring
  change ‖a-c‖ ≤ _
  rw [hz, ← bulk_combine hm hq]
  refine (norm_add_le _ _).trans (add_le_add ?_ (hp'.trans ?_))
  · unfold z
    rw [norm_mul, Complex.norm_natCast, ← mul_assoc _ _ (Real.sqrt _)]
    exact mul_le_mul_of_nonneg_left he' hm.le
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio P) (by positivity)

end TwinSwitch.Disp

end PartDispBulkBound
