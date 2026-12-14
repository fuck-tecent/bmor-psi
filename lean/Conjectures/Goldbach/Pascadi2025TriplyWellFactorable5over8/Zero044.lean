import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Zero035
import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Sieve043
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispScales

-- Fixed-residue adaptation of ZeroAggregate, ZeroTrim.
section SourceZeroAggregate

noncomputable section
open Finset Filter Real
open Goldbach.Dyadic2k.HighModulus
open scoped Classical

namespace Pascal.Zero

private theorem link_eq (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (n : ℕ) :
    Pascal.link T β F n =
      ∑ t ∈ T, β t/(t:ℂ)*hbMasked t (fun i => (F i:ℂ)) n := rfl

private theorem variance_row_le {J N q : ℕ} (T : Finset ℕ)
    (β : ℕ → ℂ) (F : ℕ → ℝ) (hβ : ∀ t ∈ T, ‖β t‖ ≤ (t.divisors.card:ℝ)^J) :
    let w := fun t : ℕ => (t.divisors.card:ℝ)^J / t
    hbClassVar q (Ioc N (2*N)) (Pascal.link T β F) ≤
      (∑ t ∈ T,w t) * ∑ t ∈ T,w t*hbClassVar q (Ioc N (2*N)) (hbMasked t (fun i => (F i:ℂ))) := by
  let w := fun t : ℕ => (t.divisors.card:ℝ)^J / t
  let V := fun t : ℕ => hbClassVar q (Ioc N (2*N)) (hbMasked t (fun i => (F i:ℂ)))
  have hu (t : ℕ) (ht : t ∈ T) : ‖β t/(t:ℂ)‖ ≤ w t := by
    rw [norm_div,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (hβ t ht) (Nat.cast_nonneg t)
  change hbClassVar q (Ioc N (2*N)) (Pascal.link T β F) ≤ _
  rw [show Pascal.link T β F =
    (fun n => ∑ t ∈ T, β t/(t:ℂ)*hbMasked t (fun i => (F i:ℂ)) n) from funext (link_eq T β F)]
  refine (DistributionSieve.BD.variance_sum_le T (Ioc N (2*N)) q (fun t => β t/(t:ℂ))
    (fun t => hbMasked t (fun i => (F i:ℂ)))).trans ?_
  change (∑ t ∈ T, ‖β t/(t:ℂ)‖)*(∑ t ∈ T, ‖β t/(t:ℂ)‖*V t) ≤ _
  exact mul_le_mul (sum_le_sum hu)
    (sum_le_sum fun t ht => mul_le_mul_of_nonneg_right (hu t ht) (DistributionSieve.BD.hbClassVar_nonneg ..))
    (sum_nonneg fun t _ => mul_nonneg (norm_nonneg _) (DistributionSieve.BD.hbClassVar_nonneg ..))
    (sum_nonneg fun t _ => by positivity)

private theorem grouped_bound {ι : Type} [DecidableEq ι] {H N Q A J B : ℕ} {η : ℝ}
    (I : Finset ι) (mods : ι → Finset ℕ)
    (hQ : 0 < Q) (hW : ∀ b ∈ I, mods b ⊆ Icc Q (2*Q))
    (hmult : ∀ q ∈ Icc Q (2*Q), ((I.filter (fun b => q ∈ mods b)).card:ℝ) ≤
      (q.divisors.card:ℝ)^B)
    (hgeom : (Q:ℝ)*(H:ℝ)^η ≤ N) (F : ℕ → ℝ)
    (hBDH : R4BDHAt H N 2 B A η (fun n => (F n:ℂ)))
    (T : Finset ℕ) (hT : T ⊆ Ioc 0 H) (β : ι → ℕ → ℂ)
    (hβ : ∀ b ∈ I, ∀ t ∈ T, ‖β b t‖ ≤ (t.divisors.card:ℝ)^J) :
    let w := fun t : ℕ => (t.divisors.card:ℝ)^J / t
    (∑ b ∈ I,∑ q ∈ mods b,hbClassVar q (Ioc N (2*N)) (Pascal.link T (β b) F)) ≤
      (∑ t ∈ T,w t)^2 * ((N:ℝ)^2/(log H)^A) := by
  let w := fun t : ℕ => (t.divisors.card:ℝ)^J / t
  let W := ∑ t ∈ T,w t
  let V (q t : ℕ) := hbClassVar q (Ioc N (2*N)) (hbMasked t (fun i => (F i:ℂ)))
  change _ ≤ W^2 * ((N:ℝ)^2/(log H)^A)
  have hW₀ : 0 ≤ W := sum_nonneg fun t _ => by positivity
  have hV (q t : ℕ) : 0 ≤ V q t := DistributionSieve.BD.hbClassVar_nonneg _ _ _
  have hmerge (t : ℕ) (ht : t ∈ T) :
      (∑ b ∈ I,∑ q ∈ mods b,V q t) ≤ (N:ℝ)^2/(log H)^A := by
    calc
      _ = ∑ b ∈ I,∑ q ∈ Icc Q (2*Q),if q ∈ mods b then V q t else 0 := by
        apply sum_congr rfl
        intro b hb
        rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (hW b hb)]
      _ = ∑ q ∈ Icc Q (2*Q), ((I.filter (fun b => q ∈ mods b)).card:ℝ)*V q t := by
        rw [sum_comm]
        exact sum_congr rfl fun q _ => by rw [← sum_filter,sum_const,nsmul_eq_mul]
      _ ≤ ∑ q ∈ Icc Q (2*Q), (q.divisors.card:ℝ)^B*V q t :=
        sum_le_sum fun q hq => mul_le_mul_of_nonneg_right (hmult q hq) (hV q t)
      _ ≤ _ := hBDH Q t hQ hgeom (mem_Ioc.mp (hT ht)).1 (mem_Ioc.mp (hT ht)).2 _
        (fun q hq => mem_Icc.mp hq)
  calc
    _ ≤ ∑ b ∈ I,∑ q ∈ mods b,W*∑ t ∈ T,w t*V q t :=
      sum_le_sum fun b hb => sum_le_sum fun q _ => variance_row_le T (β b) F (hβ b hb)
    _ = W * ∑ t ∈ T,w t * ∑ b ∈ I,∑ q ∈ mods b,V q t := by
      have hswap (b : ι) :
          (∑ q ∈ mods b,∑ t ∈ T,w t*V q t) =
            ∑ t ∈ T,∑ q ∈ mods b,w t*V q t := sum_comm
      simp only [← mul_sum]
      congr 1
      simp_rw [hswap]
      rw [sum_comm (s:=I) (t:=T)]
      simp only [← mul_sum]
    _ ≤ W*∑ t ∈ T,w t*((N:ℝ)^2/(log H)^A) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun t ht =>
        mul_le_mul_of_nonneg_left (hmerge t ht) (by positivity)) hW₀
    _ = _ := by rw [← sum_mul,pow_two]; dsimp [W]; ring

theorem sum_full_mean_le {ι : Type} [DecidableEq ι] {H M N Q A J B : ℕ} {η : ℝ}
    (I : Finset ι) (mods : ι → Finset ℕ)
    (hH : 0 < H) (hQ : 0 < Q) (hW : ∀ b ∈ I, mods b ⊆ Icc Q (2*Q))
    (hmult : ∀ q ∈ Icc Q (2*Q), ((I.filter (fun b => q ∈ mods b)).card:ℝ) ≤
      (q.divisors.card:ℝ)^B)
    (hgeom : (Q:ℝ)*(H:ℝ)^η ≤ N) (F : ℕ → ℝ)
    (hBDH : R4BDHAt H N 2 B (A+2*2^J+1) η (fun n => (F n:ℂ)))
    (hlog : (2:ℝ)^(2*2^J : ℕ) ≤ Real.log H)
    (T : Finset ℕ) (hT : T ⊆ Ioc 0 H) (β : ι → ℕ → ℂ)
    (hβ : ∀ b ∈ I, ∀ t ∈ T, ‖β b t‖ ≤ (t.divisors.card:ℝ)^J) :
    (∑ b ∈ I,∑ q ∈ mods b,(fullZero M N T (β b) F q - mean M N T (β b) F q).re) ≤
      (2*(M:ℝ)/Q)*((N:ℝ)^2/(log H)^A) := by
  let w := fun t : ℕ => (t.divisors.card:ℝ)^J / t
  let W := ∑ t ∈ T,w t
  have hW₀ : 0 ≤ W := sum_nonneg fun t _ => by positivity
  have hl : 1 ≤ log H := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans hlog
  have hw : W ≤ (1+log H)^(2^J) := by
    have he : ∀ t : ℕ, w t = ‖(((t.divisors.card:ℝ)^J:ℝ):ℂ)/(t:ℂ)‖ := by
      intro t
      rw [norm_div,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ (t.divisors.card:ℝ)^J)]
    simp_rw [W,he]
    apply DistributionSieve.BD.divisor_reciprocal_budget hH T hT
    intro t _
    rw [Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ (t.divisors.card:ℝ)^J)]
  have hh := (pow_le_pow_left₀ hW₀ (hw.trans (pow_le_pow_left₀ (by positivity)
    (by linarith : 1+log H ≤ 2*log H) (2^J))) 2)
  rw [← pow_mul,Nat.mul_comm (2^J) 2,mul_pow] at hh
  have hh' := hh.trans (mul_le_mul_of_nonneg_right hlog (by positivity :
    0 ≤ log H^(2*2^J:ℕ)))
  have hbd := grouped_bound I mods hQ hW hmult hgeom F hBDH T hT β hβ
  change _ ≤ W^2*((N:ℝ)^2/(log H)^(A+2*2^J+1)) at hbd
  have hrows : (∑ b ∈ I,∑ q ∈ mods b,
      (fullZero M N T (β b) F q - mean M N T (β b) F q).re) ≤
        (2*(M:ℝ)/Q)*∑ b ∈ I,∑ q ∈ mods b,hbClassVar q (Ioc N (2*N)) (Pascal.link T (β b) F) := by
    simp only [mul_sum]
    refine sum_le_sum fun b hb => sum_le_sum fun q hq => ?_
    have hq' := (mem_Icc.mp (hW b hb hq)).1
    have hf : (2*(M:ℝ)/q) ≤ 2*(M:ℝ)/Q := div_le_div_of_nonneg_left (by positivity)
      (Nat.cast_pos.mpr hQ) (Nat.cast_le.mpr hq')
    exact (full_sub_mean_le (hQ.trans_le hq') M N T (β b) F).trans
      (mul_le_mul_of_nonneg_right hf (DistributionSieve.BD.hbClassVar_nonneg ..))
  refine hrows.trans (mul_le_mul_of_nonneg_left (hbd.trans ?_) (by positivity))
  refine (mul_le_mul_of_nonneg_right hh' (by positivity)).trans_eq ?_
  simp only [pow_add,pow_one]
  field_simp [show log H ≠ 0 by linarith]

end Pascal.Zero
end

end SourceZeroAggregate

section SourceZeroTrim

noncomputable section
open Finset Filter Real TwinSwitch.Disp
open scoped Classical

namespace Pascal.Zero

open DistributionSieve.High.Zero

def shortLogCost : ℕ := 12 + logCost 6

theorem left_energy_six {H N K : ℕ} {F : ℕ → ℝ}
    (hH : 0 < H) (hl : 5 ≤ log H) (hN : 0 < N) (hNH : N ≤ H) (hF : Pascal.ShortWeight H N K F) :
    energy (Ioc N (2*N)) (left F) ≤ 2*N * log H ^ shortLogCost := by
  have hs : Ioc N (2*N) ⊆ Icc 1 (2*N) := fun i hi =>
    mem_Icc.mpr ⟨(show 1 ≤ N from hN).trans (mem_Ioc.mp hi).1.le,(mem_Ioc.mp hi).2⟩
  have h := energy_estimate (f := left F) 6 (log H ^ 6) hH hl (by omega : 0 < 2*N)
    (by nlinarith) hs (fun i hi => ⟨left_nonneg _ _,by rw [← mul_pow]; exact hF.size i hi⟩)
  refine h.trans_eq ?_
  rw [shortLogCost,pow_add]
  push_cast
  ring

private theorem right_energy_general {H D J : ℕ} {T : Finset ℕ} {β : ℕ → ℂ}
    (hH : 0 < H) (hl : 5 ≤ log H) (hD : 0 < D) (hDH : D ≤ H*H)
    (hT : T ⊆ Icc D (4*D)) (hβ : ∀ t ∈ T, ‖β t‖ ≤ (t.divisors.card:ℝ)^J) :
    energy T (right β) ≤ 4 * log H ^ logCost J / D := by
  have h := energy_estimate (I:=T) (f:=right β) J (1/(D:ℝ))
    hH hl (by omega : 0 < 4*D) (by omega)
    (fun t ht => mem_Icc.mpr ⟨hD.trans_le (mem_Icc.mp (hT ht)).1,(mem_Icc.mp (hT ht)).2⟩)
    (fun t ht => ⟨right_nonneg _ _,by
      rw [one_div,inv_mul_eq_div]
      exact div_le_div₀ (by positivity) (hβ t ht)
        (Nat.cast_pos.mpr hD) (Nat.cast_le.mpr (mem_Icc.mp (hT ht)).1)⟩)
  refine h.trans_eq ?_
  push_cast
  field_simp

theorem trim_row_le {H M N D q J K L : ℕ} {T : Finset ℕ} {β : ℕ → ℂ} {F : ℕ → ℝ}
    (hH : 0 < H) (hl : 5 ≤ log H) (hN : 0 < N) (hNH : N ≤ H)
    (hD : 0 < D) (hDH : D ≤ H*H) (hq : 0 < q) (hQL : (q:ℝ)*log H^L ≤ N)
    (hL : 0 < L) (hK : L ≤ K) (hT : T ⊆ Icc D (4*D))
    (hβ : ∀ t ∈ T, ‖β t‖ ≤ (t.divisors.card:ℝ)^J)
    (hβR : ∀ t ∈ T, β t ≠ 0 → Pascal.RoughAt (log H^K) t)
    (hF : Pascal.ShortWeight H N K F) :
    ‖fullZero M N T β F q - goodZero M N T β F q‖ ≤
      1024*(M:ℝ)*(N:ℝ)^2*log H^(shortLogCost+logCost J)/((q:ℝ)^2*log H^L) := by
  have hlog : 1 ≤ log H := by linarith
  have hw : 0 < log H^L := by positivity
  have hw1 := one_le_pow₀ hlog (n:=L)
  have hwK := pow_le_pow_right₀ hlog hK
  have hI (i : ℕ) (hi : i ∈ Ioc N (2*N)) : 0 < i ∧ i ≤ 2*N :=
    ⟨hN.trans (mem_Ioc.mp hi).1,(mem_Ioc.mp hi).2⟩
  have hJ (t : ℕ) (ht : t ∈ T) : 0 < t ∧ t ≤ 4*D :=
    ⟨hD.trans_le (mem_Icc.mp (hT ht)).1,(mem_Icc.mp (hT ht)).2⟩
  have hdn : (q:ℝ)*log H^L ≤ (↑(2*N:ℕ):ℝ) :=
    hQL.trans (Nat.cast_le.mpr (by omega))
  have hdn' : q ≤ 2*N :=
    Nat.cast_le.mp ((le_mul_of_one_le_right (Nat.cast_nonneg _) hw1).trans hdn)
  have hleft : ∀ i ∈ Ioc N (2*N), left F i ≠ 0 → DistributionSieve.High.RoughAt (log H^L) i := by
    intro i hi hv p hp hd
    exact hwK.trans (hF.rough i hi (fun h => hv (by simp [left,h])) p hp hd)
  have hright : ∀ t ∈ T, right β t ≠ 0 → DistributionSieve.High.RoughAt (log H^L) t := by
    intro t ht hv p hp hd
    exact hwK.trans (hβR t ht (fun h => hv (by simp [right,h])) p hp hd)
  have hOdd : ∀ t ∈ T, β t ≠ 0 → Odd t := by
    intro t ht hn
    by_contra he
    have hd : 2 ∣ t := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp he)
    have hh : log H^K ≤ (2:ℝ) := hβR t ht hn 2 Nat.prime_two hd
    have hh' : log H ≤ log H^K := by
      simpa only [pow_one] using pow_le_pow_right₀ hlog (show 1 ≤ K by omega)
    linarith
  have he₁ := left_energy_six hH hl hN hNH hF
  have he₂ := right_energy_general hH hl hD hDH hT hβ
  have h₁ := (mass_bad hq hw (Or.inl hdn) hI hleft).trans
    (mul_le_mul_of_nonneg_right he₁ (by positivity))
  have h₂ := (mass_all (Nat.zero_lt_one) (by omega : 1 ≤ 4*D) hJ).trans
    (mul_le_mul_of_nonneg_right he₂ (by positivity))
  have h₃ := (mass_all hq hdn' hI).trans
    (mul_le_mul_of_nonneg_right he₁ (by positivity))
  have h₄ := (mass_bad Nat.zero_lt_one hw (Or.inr rfl) hJ hright).trans
    (mul_le_mul_of_nonneg_right he₂ (by positivity))
  refine (trim_le hN M T β F q hOdd).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul h₁ h₂ (rowMass_nonneg _ _ (right_nonneg β)) (by positivity))
    (mul_le_mul h₃ h₄ (rowMass_nonneg _ _ (right_nonneg β)) (by positivity))) (by positivity)).trans_eq ?_
  rw [pow_add]
  push_cast
  field_simp
  ring

end Pascal.Zero
end

end SourceZeroTrim
