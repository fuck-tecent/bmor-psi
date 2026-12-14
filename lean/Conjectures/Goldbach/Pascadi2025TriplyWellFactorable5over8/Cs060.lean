import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Cs058
import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Sieve059
import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Center041

-- Fixed-residue adaptation of CsCorrection, CsCompare, CsGap, CsCauchy, CsFinal.
section SourceCsCorrection

noncomputable section
open Finset Real DistributionSieve.High
open scoped Classical

namespace Pascal.CS

lemma gap_sq {q t m i : ℕ} (hq : 0 < q) (ht : 0 < t) :
    |exactMain q t m i - rowMain q t m i| ^ 2 ≤
    (1:ℝ)/(q*t).totient * |(if m.Coprime t then (1:ℝ)/((q*t).totient) else 0) -
      1/((q.totient:ℝ)*t)| := by
  let x : ℝ := 1/((q*t).totient:ℝ)
  let y : ℝ := 1/((q.totient:ℝ)*t)
  have hxy : y ≤ x := sub_nonneg.mp (reciprocal_totient_loss hq ht).1
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : 0 ≤ y := by unfold y; positivity
  have h : |(if m.Coprime t then x else 0)-y| ≤ x := by
    split <;> exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [pow_two]
  exact mul_le_mul (exactMain_sub_rowMain.trans h) exactMain_sub_rowMain (abs_nonneg _) hx

lemma gap_total {H M q t W K : ℕ} (hl : 24576 ≤ log H)
    (hq : 0 < q) (ht : 0 < t) (hK : 2*W ≤ K)
    (hr : Pascal.RoughAt (log H ^ K) t) (i : ℕ) :
    (∑ m ∈ Ioc M (2*M), |exactMain q t m i - rowMain q t m i| ^ 2) ≤
      M * (2*(t.divisors.card:ℝ)/((q*t).totient * log H ^ W))^2 := by
  have hl₁ : 1 ≤ log H := by linarith
  have hl₀ : 0 < log H := zero_lt_one.trans_le hl₁
  have ht₁ : (1:ℝ) ≤ t.divisors.card := by
    exact_mod_cast card_pos.mpr ⟨t,Nat.mem_divisors_self _ ht.ne'⟩
  have hs : Ioc M (2*M) ⊆ Icc 1 (2*M) := fun m hm =>
    mem_Icc.mpr ⟨Nat.zero_lt_of_lt (mem_Ioc.mp hm).1,(mem_Ioc.mp hm).2⟩
  have hpm : primeMass t ≤ (t.divisors.card:ℝ)^2/(log H ^ W)^2 := by
    refine (primeMass_le_card_divisors (t:=t) (W:=log H ^ K) (by positivity)
      (fun p hp => hr p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))).trans ?_
    refine div_le_div₀ (by positivity) (le_self_pow₀ ht₁ (by decide : (2:ℕ) ≠ 0)) (by positivity) ?_
    rw [← pow_mul,mul_comm W]
    exact pow_le_pow_right₀ hl₁ hK
  refine (sum_le_sum fun m _ => gap_sq (i:=i) (m:=m) hq ht).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_center_loss _ hs hq ht) (by positivity)).trans ?_
  rw [Nat.cast_mul,Nat.cast_ofNat]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpm (by positivity)) (Nat.cast_nonneg _)) (by positivity)).trans_eq ?_
  ring

lemma weighted_gap {H M q t W K : ℕ} (hl : 24576 ≤ log H) (hM : 0 < M) (hMH : M ≤ H)
    (hq : 0 < q) (ht : 0 < t) (hK : 2*W ≤ K)
    (hr : Pascal.RoughAt (log H ^ K) t) (G : ℕ → ℝ)
    (hG : ∀ m ∈ Ioc M (2*M), |G m| ≤ (log H*(m.divisors.card:ℝ))^6) (i : ℕ) :
    (∑ m ∈ Ioc M (2*M), |G m| * |exactMain q t m i - rowMain q t m i|) ≤
      M * log H ^ longCost * (2*(t.divisors.card:ℝ)/((q*t).totient * log H ^ W)) := by
  have hn := log_natCast_nonneg H
  refine le_of_sq_le_sq ((sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_) (by positivity)
  refine (mul_le_mul (weight_sq hl hM hMH G hG) (gap_total (M:=M) hl hq ht hK hr i)
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_pow,mul_pow]
  ring

lemma totient_inverse {q t : ℕ} (hq : 0 < q) (ht : 0 < t) :
    (1:ℝ)/(q*t).totient ≤ ((q.divisors.card:ℝ)/q) * ((t.divisors.card:ℝ)/t) := by
  have htau : ((q*t).divisors.card:ℝ) ≤ (q.divisors.card:ℝ) * t.divisors.card := by
    rw [← Nat.cast_mul,Nat.divisors_mul]
    exact Nat.cast_le.mpr card_mul_le
  have h := (totient_ratio_le_divisors (Nat.mul_pos hq ht)).trans htau
  rw [Nat.cast_mul] at h
  rw [div_mul_div_comm,le_div_iff₀ (by positivity),div_mul_eq_mul_div,one_mul]
  exact h

end Pascal.CS
end

end SourceCsCorrection

section SourceCsCompare

noncomputable section
open Finset Real TwinSwitch.Disp
open scoped Classical

namespace Pascal.CS

def base (M N : ℕ) (L : ℝ) (W : ℕ) : ℝ :=
  2 * M * N * L ^ (longCost+longCost) / L ^ W

lemma base_nonneg (M N H W : ℕ) : 0 ≤ base M N (log H) W := by
  have h := log_natCast_nonneg H
  unfold base
  positivity

lemma rectangle_gap {H M N q t W K : ℕ} (hl : 24576 ≤ log H)
    (hM : 0 < M) (hN : 0 < N) (hmn : M*N ≤ H)
    (hq : 0 < q) (ht : 0 < t) (hK : 2*W ≤ K) (hr : RoughAt (log H ^ K) t)
    (a : ℕ) (G F : ℕ → ℝ)
    (hG : ∀ m ∈ Ioc M (2*M), |G m| ≤ (log H*(m.divisors.card:ℝ))^6)
    (hF : ∀ i ∈ Ioc N (2*N), |F i| ≤ (log H*(i.divisors.card:ℝ))^6) :
    |Prime.rectangle a (q*t) M N G F - rowRect a q t M N G F| ≤
      base M N (log H) W * ((q.divisors.card:ℝ)/q) * ((t.divisors.card:ℝ)^2/t) := by
  have hn := log_natCast_nonneg H
  have h₁ := (Nat.le_mul_of_pos_right M hN).trans hmn
  have h₂ := (Nat.le_mul_of_pos_left N hM).trans hmn
  refine (rectangle_diff a q t M N G F).trans ?_
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (weighted_gap hl hM h₁ hq ht hK hr G hG i) (abs_nonneg (F i))).trans ?_
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right (weight_sum hl hN h₂ F hF) (by positivity)).trans ?_
  calc
    _ = (base M N (log H) W * t.divisors.card) * ((1:ℝ)/(q*t).totient) := by
      unfold base
      rw [pow_add]
      ring
    _ ≤ (base M N (log H) W * t.divisors.card) *
        (((q.divisors.card:ℝ)/q) * ((t.divisors.card:ℝ)/t)) :=
      mul_le_mul_of_nonneg_left (totient_inverse hq ht)
        (mul_nonneg (base_nonneg ..) (Nat.cast_nonneg _))
    _ = _ := by ring

lemma column_gap {H M N R S q W K J : ℕ} (hl : 24576 ≤ log H)
    (hM : 0 < M) (hN : 0 < N) (hmn : M*N ≤ H) (htop : 4*(R*S) ≤ H)
    (hq : 0 < q) (hK : 2*W ≤ K) (a : ℕ) (β : ℕ → ℂ) (G F : ℕ → ℝ)
    (hβ : ColumnWeight H R S J K β)
    (hG : ∀ m ∈ Ioc M (2*M), |G m| ≤ (log H*(m.divisors.card:ℝ))^6)
    (hF : ∀ i ∈ Ioc N (2*N), |F i| ≤ (log H*(i.divisors.card:ℝ))^6) :
    ‖(∑ t ∈ bulkT R S, β t * (Prime.rectangle a (q*t) M N G F:ℂ)) -
      rowValue a M N (bulkT R S) β G F q‖ ≤
      (base M N (log H) W * log H ^ cost (J+2)) * ((q.divisors.card:ℝ)/q) := by
  have hn := log_natCast_nonneg H
  have hbn := base_nonneg M N H W
  have hs : bulkT R S ⊆ Icc 1 (2*H) := by
    intro t ht
    obtain ⟨h₁,h₂⟩ := mem_filter.mp ht
    exact mem_Icc.mpr ⟨h₂.pos,(mem_Icc.mp h₁).2.trans (by omega)⟩
  rw [row_eq,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ t ∈ bulkT R S, (base M N (log H) W * ((q.divisors.card:ℝ)/q)) *
          ((t.divisors.card:ℝ)^(J+2)/t) := by
      refine sum_le_sum fun t ht => ?_
      by_cases hb : β t = 0
      · rw [hb,zero_mul,zero_mul,sub_zero,norm_zero]
        positivity
      rw [← mul_sub,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      refine (mul_le_mul (hβ.size t ht)
        (rectangle_gap hl hM hN hmn hq (mem_filter.mp ht).2.pos hK (hβ.rough t ht hb) a G F hG hF)
        (abs_nonneg _) (by positivity)).trans_eq ?_
      rw [pow_add]
      ring
    _ ≤ _ := by
      rw [← mul_sum,mul_right_comm (base M N (log H) W) (log H ^ cost (J+2))]
      exact mul_le_mul_of_nonneg_left
        (divisor_ratio_sum hl ((Nat.mul_pos hM hN).trans_le hmn) _ hs (J+2)) (by positivity)

end Pascal.CS
end

end SourceCsCompare

section SourceCsGap

noncomputable section
open Finset Real TwinSwitch.Disp
open scoped Classical

namespace Pascal.CS

def gapCost (A J B : ℕ) := longCost + longCost + cost (J+2) + cost (B+1) + 1 + A

lemma gap_save {M N H : ℕ} (hl : 24576 ≤ log H) (hmn : M*N ≤ H) (A J B : ℕ) :
    base M N (log H) (gapCost A J B) * log H ^ cost (J+2) * log H ^ cost (B+1) ≤
      (H:ℝ)/log H ^ A := by
  have hp : 0 < log H := by linarith
  have h₂ : (2:ℝ) ≤ log H := by linarith
  have hm : (M:ℝ)*N ≤ H := by exact_mod_cast hmn
  calc
    _ = (2:ℝ) * ((M:ℝ)*N) / (log H * log H ^ A) := by
      unfold base gapCost
      simp only [pow_add,pow_one]
      field_simp
    _ ≤ log H * H / (log H * log H ^ A) := by gcongr
    _ = _ := by field_simp

lemma gap_group {ι : Type} [DecidableEq ι] {H M N Q R S K A J B : ℕ}
    (hl : 24576 ≤ log H) (hM : 0 < M) (hN : 0 < N) (hmn : M*N ≤ H)
    (hQ : 0 < Q) (hQH : Q ≤ H) (htop : 4*(R*S) ≤ H)
    (hK : 2*gapCost A J B ≤ K) (a : ℕ)
    (I : Finset ι) (mods : ι → Finset ℕ) (hW : ∀ b ∈ I, mods b ⊆ Icc Q (2*Q))
    (hmult : ∀ q ∈ Icc Q (2*Q), ((I.filter (fun b => q ∈ mods b)).card:ℝ) ≤
      (q.divisors.card:ℝ)^B)
    (β : ι → ℕ → ℂ) (G F : ℕ → ℝ)
    (hβ : ∀ b ∈ I, ColumnWeight H R S J K (β b))
    (hG : ∀ m ∈ Ioc M (2*M), |G m| ≤ (log H*(m.divisors.card:ℝ))^6)
    (hF : ∀ i ∈ Ioc N (2*N), |F i| ≤ (log H*(i.divisors.card:ℝ))^6) :
    (∑ b ∈ I,∑ q ∈ mods b,
      ‖(∑ t ∈ bulkT R S, β b t * (Prime.rectangle a (q*t) M N G F:ℂ)) -
        rowValue a M N (bulkT R S) (β b) G F q‖) ≤ (H:ℝ)/log H ^ A := by
  refine (sum_le_sum fun b hb => sum_le_sum fun q hq =>
    column_gap hl hM hN hmn htop (hQ.trans_le (mem_Icc.mp (hW b hb hq)).1)
      hK a (β b) G F (hβ b hb) hG hF).trans ?_
  simp only [← mul_sum]
  have hn := log_natCast_nonneg H
  exact (mul_le_mul_of_nonneg_left (group_ratio_sum hl hQ hQH I mods hW hmult)
    (mul_nonneg (base_nonneg ..) (by positivity))).trans (gap_save hl hmn A J B)

end Pascal.CS
end

end SourceCsGap

section SourceCsCauchy

noncomputable section
open Finset Real TwinSwitch.Disp SwitchSqrt
open scoped Classical

namespace Pascal.CS

lemma bump_on_row {m M : ℕ} (hM : 0 < M) (hm : m ∈ Ioc M (2*M)) :
    bumpFun ((m:ℝ)/M) = 1 := by
  have h : 0 < (M:ℝ) := Nat.cast_pos.mpr hM
  apply bumpFun_eq_one
  · rw [le_div_iff₀ h,one_mul]
    exact Nat.cast_le.mpr (mem_Ioc.mp hm).1.le
  · exact (div_le_iff₀ h).mpr (by exact_mod_cast (mem_Ioc.mp hm).2)

lemma row_cauchy {H M : ℕ} (hl : 24576 ≤ log H) (hM : 0 < M) (hMH : M ≤ H)
    (a N : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (G F : ℕ → ℝ) (q : ℕ)
    (hG : ∀ m ∈ Ioc M (2*M), |G m| ≤ (log H*(m.divisors.card:ℝ))^6) :
    ‖rowValue a M N T β G F q‖^2 ≤
      M * (log H ^ longCost)^2 * variance a M N T β F q := by
  let D := fun m => count a N T β F q m - center N T β F q m
  have hd : (∑ m ∈ Ioc M (2*M), ‖D m‖^2) ≤ variance a M N T β F q := by
    have hs : Ioc M (2*M) ⊆ Icc 1 (3*M) := by
      intro m hm
      obtain ⟨_,_⟩ := mem_Ioc.mp hm
      exact mem_Icc.mpr (by omega)
    calc
      _ = ∑ m ∈ Ioc M (2*M), bumpFun ((m:ℝ)/M) * ‖D m‖^2 := by
        exact sum_congr rfl fun m hm => by rw [bump_on_row hM hm,one_mul]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs
        (fun m _ _ => mul_nonneg (bumpFun_nonneg _) (sq_nonneg _))
  unfold rowValue
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_mul (weight_sq hl hM hMH G hG) hd (sum_nonneg fun _ _ => sq_nonneg _)
      (by positivity))

lemma cauchy_group {ι : Type} [DecidableEq ι] {H M Q B : ℕ} (hl : 24576 ≤ log H)
    (hM : 0 < M) (hMH : M ≤ H) (hQ : 0 < Q) (hQH : Q ≤ H)
    (I : Finset ι) (mods : ι → Finset ℕ) (hW : ∀ b ∈ I, mods b ⊆ Icc Q (2*Q))
    (hmult : ∀ q ∈ Icc Q (2*Q), ((I.filter (fun b => q ∈ mods b)).card:ℝ) ≤
      (q.divisors.card:ℝ)^B) (a N : ℕ) (T : Finset ℕ) (β : ι → ℕ → ℂ) (G F : ℕ → ℝ)
    (hG : ∀ m ∈ Ioc M (2*M), |G m| ≤ (log H*(m.divisors.card:ℝ))^6) :
    (∑ b ∈ I,∑ q ∈ mods b,‖rowValue a M N T (β b) G F q‖)^2 ≤
      (2*Q * log H ^ cost B) * (M * (log H ^ longCost)^2 *
        ∑ b ∈ I, ∑ q ∈ mods b, variance a M N T (β b) F q) := by
  have hn := log_natCast_nonneg H
  rw [sum_sigma']
  refine sq_sum_le_card_mul_sum_sq.trans (mul_le_mul (group_card hl hQ hQH I mods hW hmult)
    ?_ (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  rw [sum_sigma,mul_sum]
  refine sum_le_sum fun b _ => ?_
  rw [mul_sum]
  exact sum_le_sum fun q _ => row_cauchy hl hM hMH a N T (β b) G F q hG

def varianceCost (A B : ℕ) := cost B + 2*longCost + 1 + 2*A

lemma cauchy_save {H M N Q A B : ℕ} (hl : 24576 ≤ log H)
    (hQ : 0 < Q) (hmn : M*N ≤ H) :
    (2*Q * log H ^ cost B) * (M * (log H ^ longCost)^2 *
      ((M:ℝ)*(N:ℝ)^2/(Q*log H ^ varianceCost A B))) ≤ ((H:ℝ)/log H ^ A)^2 := by
  have hp : 0 < log H := by linarith
  have h₂ : (2:ℝ) ≤ log H := by linarith
  have hm : (M:ℝ)*N ≤ H := by exact_mod_cast hmn
  calc
    _ = (2:ℝ) * ((M:ℝ)*N)^2 / (log H * (log H ^ A)^2) := by
      rw [varianceCost,pow_add (log H) (cost B+2*longCost+1),pow_succ (log H) (cost B+2*longCost),
        pow_add (log H) (cost B),Nat.mul_comm 2 longCost,Nat.mul_comm 2 A,
        pow_mul (log H) longCost,pow_mul (log H) A]
      field_simp
    _ ≤ log H * (H:ℝ)^2 / (log H * (log H ^ A)^2) := by gcongr
    _ = _ := by field_simp

end Pascal.CS
end

end SourceCsCauchy

section SourceCsFinal

noncomputable section
open Finset Real Filter TwinSwitch.Disp
open scoped Classical

namespace Pascal

theorem rectangle_of_variance (A J B : ℕ) :
    ∃ K₀ V : ℕ, ∀ K : ℕ, K₀ ≤ K → ∀ᶠ H : ℕ in atTop,
    ∀ a M N Q R S : ℕ, 0 < M → 0 < N → M*N ≤ H → 0 < Q → Q ≤ H → 4*(R*S) ≤ H →
    ∀ {ι : Type} [DecidableEq ι] (I : Finset ι) (mods : ι → Finset ℕ),
    (∀ b ∈ I, mods b ⊆ Icc Q (2*Q)) →
    (∀ q ∈ Icc Q (2*Q), ((I.filter (fun b => q ∈ mods b)).card:ℝ) ≤
      (q.divisors.card:ℝ)^B) →
    ∀ (β : ι → ℕ → ℂ) (G F : ℕ → ℝ), (∀ b ∈ I, ColumnWeight H R S J K (β b)) →
    (∀ m ∈ Ioc M (2*M), |G m| ≤ (log H*(m.divisors.card:ℝ))^6) →
    (∀ i ∈ Ioc N (2*N), |F i| ≤ (log H*(i.divisors.card:ℝ))^6) →
    (∑ b ∈ I,∑ q ∈ mods b, variance a M N (bulkT R S) (β b) F q) ≤
      (M:ℝ)*(N:ℝ)^2/(Q*log H ^ V) →
    (∑ b ∈ I,∑ q ∈ mods b, ‖∑ t ∈ bulkT R S,
      β b t * (Prime.rectangle a (q*t) M N G F:ℂ)‖) ≤ (H:ℝ)/log H ^ A := by
  refine ⟨2*CS.gapCost (A+1) J B, CS.varianceCost (A+1) B, ?_⟩
  intro K hK
  filter_upwards [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (24576:ℝ)] with H hl
  change 24576 ≤ log H at hl
  intro a M N Q R S hM hN hmn hQ hQH htop ι _ I mods hW hmult β G F hβ hG hF hV
  have hp : 0 < log H := by linarith
  have hMH := (Nat.le_mul_of_pos_right M hN).trans hmn
  have he := CS.gap_group hl hM hN hmn hQ hQH htop hK a I mods hW hmult β G F hβ hG hF
  have hc : (∑ b ∈ I,∑ q ∈ mods b,‖CS.rowValue a M N (bulkT R S) (β b) G F q‖) ≤
      (H:ℝ)/log H ^ (A+1) := by
    refine le_of_sq_le_sq ((CS.cauchy_group hl hM hMH hQ hQH I mods hW hmult a N
      (bulkT R S) β G F hG).trans ?_) (by positivity)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hV (by positivity))
      (by positivity)).trans (CS.cauchy_save hl hQ hmn)
  refine le_trans ?_ ((add_le_add he hc).trans ?_)
  · simp only [← sum_add_distrib]
    exact sum_le_sum fun b _ => sum_le_sum fun q _ => norm_le_norm_sub_add _ _
  · rw [← add_div,pow_succ,div_le_div_iff₀ (by positivity) (by positivity)]
    have h₂ : (2:ℝ) ≤ log H := by linarith
    linarith only [mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ (H:ℝ)*log H^A)]

end Pascal
end

end SourceCsFinal
