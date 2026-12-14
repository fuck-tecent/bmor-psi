import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispConductors

open Finset BigOperators
open scoped Classical

namespace TwinSwitch.Disp

noncomputable section

/-- Energy of the short sequence in primitive characters of a fixed conductor. -/
def primEnergy (I : Finset ℕ) (f : ℕ) : ℝ :=
  ∑ χ : DirichletCharacter ℂ f,
    if χ.IsPrimitive then ‖∑ n ∈ I, χ (n : ZMod f)‖ ^ 2 else 0

lemma primEnergy_nonneg (I : Finset ℕ) (f : ℕ) : 0 ≤ primEnergy I f := by
  unfold primEnergy
  exact Finset.sum_nonneg fun χ _ => by split_ifs <;> positivity

lemma primEnergy_largeSieve (I : Finset ℕ) {a b : ℕ} (hab : a ≤ b)
    (hI : I ⊆ Ioc a b) (F : ℕ) :
    ∑ f ∈ Icc 1 F, primEnergy I f ≤
      (Real.pi * ((b-a : ℕ) : ℝ) + (F : ℝ)^2) * I.card := by
  classical
  let c : ℕ → ℂ := fun n => if n ∈ I then 1 else 0
  have hc (f : ℕ) (χ : DirichletCharacter ℂ f) :
      (∑ n ∈ Ioc a b, c n * χ (n : ZMod f)) = ∑ n ∈ I, χ (n : ZMod f) := by
    simp only [c, ite_mul, zero_mul, one_mul, ← Finset.sum_filter]
    congr 1
    ext n
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun hn => ⟨hI hn, hn⟩⟩
  have hcn : (∑ n ∈ Ioc a b, ‖c n‖^2) = (I.card : ℝ) := by
    simp only [c, apply_ite (fun z : ℂ => ‖z‖ ^ 2), norm_zero, norm_one, one_pow, zero_pow
      (by decide : (2 : ℕ) ≠ 0), ← Finset.sum_filter]
    have hs : (Ioc a b).filter (fun n => n ∈ I) = I := by
      ext n
      simp only [Finset.mem_filter]
      exact ⟨And.right, fun hn => ⟨hI hn, hn⟩⟩
    rw [hs]
    simp
  simpa only [primEnergy, hc, hcn] using SwitchSqrt.mult_large_sieve_Ioc F a b hab c

/-- Summing the reciprocal totient over multiples of a fixed conductor. -/
lemma sum_inv_totient_multiples {f D : ℕ} (hf : 1 ≤ f) (hD : 1 ≤ D) :
    (∑ q ∈ (Icc 1 D).filter (fun q => f ∣ q), 1 / (q.totient : ℝ)) ≤
      (1 / (f.totient : ℝ)) * ((2*Real.log (D : ℝ)+1)*(Real.log (D : ℝ)+1)) := by
  classical
  let S := (Icc 1 D).filter (fun q => f ∣ q)
  have hp (q : ℕ) (hq : q ∈ S) : q = f*(q/f) :=
    (Nat.mul_div_cancel' (Finset.mem_filter.mp hq).2).symm
  have hmaps : ∀ q ∈ S, q/f ∈ Icc 1 D := by
    intro q hq
    have hqI := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
    have hfq : f ≤ q := Nat.le_of_dvd hqI.1 (Finset.mem_filter.mp hq).2
    exact Finset.mem_Icc.mpr ⟨Nat.div_pos hfq hf, (Nat.div_le_self _ _).trans hqI.2⟩
  change (∑ q ∈ S, _) ≤ _
  calc
    _ ≤ ∑ q ∈ S, (1 / (f.totient : ℝ)) * (1 / ((q/f).totient : ℝ)) := by
      apply Finset.sum_le_sum
      intro q hq
      have hprod : (f.totient : ℝ) * ((q/f).totient : ℝ) ≤ (q.totient : ℝ) := by
        exact_mod_cast (show f.totient * (q/f).totient ≤ q.totient from
          (Nat.totient_super_multiplicative f (q/f)).trans_eq (congrArg Nat.totient (hp q hq).symm))
      have hp0 : (0 : ℝ) < (f.totient : ℝ) * ((q/f).totient : ℝ) := by
        have hf0 : (0 : ℝ) < (f.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hf
        have hq0 : (0 : ℝ) < ((q/f).totient : ℝ) := by
          exact_mod_cast Nat.totient_pos.mpr (Finset.mem_Icc.mp (hmaps q hq)).1
        positivity
      rw [one_div_mul_one_div]
      exact one_div_le_one_div_of_le hp0 hprod
    _ ≤ (1 / (f.totient : ℝ)) * ∑ q ∈ Icc 1 D, 1 / (q.totient : ℝ) := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine Finset.sum_le_sum_of_injOn (fun q => q/f) ?_ ?_ (fun _ _ => le_rfl) ?_
      · intro p hp' q hq he
        change p/f = q/f at he
        exact (hp p hp').trans ((congrArg (fun z : ℕ => f*z) he).trans (hp q hq).symm)
      · intro q hq
        obtain ⟨p,hp',rfl⟩ := Finset.mem_image.mp hq
        exact hmaps p hp'
      · intro q _ _
        positivity
    _ ≤ _ := mul_le_mul_of_nonneg_left (SwitchSqrt.sum_inv_totient_Icc_le D hD) (by positivity)

/-- The high-conductor variance, extended by zero at modulus zero. -/
def highVariance (I : Finset ℕ) (L d : ℕ) : ℝ :=
  if h : d = 0 then 0 else
    letI : NeZero d := ⟨h⟩
    ∑ b : ZMod d, ‖classPartial I (L < ·) b‖ ^ 2

lemma highVariance_primitive (I : Finset ℕ) {d L : ℕ} (hd : 1 ≤ d)
    (hI : ∀ n ∈ I, Nat.Prime n ∧ d < n) :
    highVariance I L d = (1 / (d.totient : ℝ)) *
      ∑ f ∈ d.divisors.filter (L < ·), primEnergy I f := by
  classical
  have hd0 : d ≠ 0 := by omega
  let : NeZero d := ⟨hd0⟩
  rw [highVariance, dite_eq_right hd0, highClass_variance, sum_by_conductor]
  congr 1
  apply Finset.sum_congr rfl
  intro f hf
  have hfd := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hf).1
  unfold primEnergy
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro χ _
  split_ifs with hp
  · rw [induced, dite_eq_left hfd]
    congr 2
    exact Finset.sum_congr rfl fun n hn => changeLevel_apply_nat hfd χ
      ((hI n hn).1.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd (hI n hn).2))
  · rfl

lemma highVariance_mean_le (I : Finset ℕ) {L D : ℕ} (hD : 1 ≤ D)
    (hI : ∀ n ∈ I, Nat.Prime n ∧ D < n) :
    (∑ d ∈ Icc 1 D, highVariance I L d) ≤
      ((2*Real.log (D : ℝ)+1)*(Real.log (D : ℝ)+1)) *
        ∑ f ∈ Ioc L D, (1 / (f.totient : ℝ)) * primEnergy I f := by
  classical
  have hg (d : ℕ) (hd : d ∈ Icc 1 D) : highVariance I L d =
      ∑ f ∈ (Ioc L D).filter (fun f => f ∣ d), (1 / (d.totient : ℝ)) * primEnergy I f := by
    obtain ⟨hd1,hdD⟩ := Finset.mem_Icc.mp hd
    rw [highVariance_primitive I hd1 (fun n hn => ⟨(hI n hn).1, hdD.trans_lt (hI n hn).2⟩), Finset.mul_sum]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext f
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hfd, _⟩, hLf⟩
      exact ⟨⟨hLf, (Nat.le_of_dvd hd1 hfd).trans hdD⟩, hfd⟩
    · rintro ⟨⟨hLf, _⟩, hfd⟩
      exact ⟨⟨hfd, by omega⟩, hLf⟩
  rw [Finset.sum_congr rfl hg]
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro f hf
  have hf1 : 1 ≤ f := by have := (Finset.mem_Ioc.mp hf).1; omega
  calc
    _ = (∑ d ∈ (Icc 1 D).filter (fun d => f ∣ d), (1 / (d.totient : ℝ))) * primEnergy I f := by
      rw [Finset.sum_mul, Finset.sum_filter]
    _ ≤ ((1 / (f.totient : ℝ)) * ((2*Real.log (D : ℝ)+1)*(Real.log (D : ℝ)+1))) * primEnergy I f :=
      mul_le_mul_of_nonneg_right (sum_inv_totient_multiples hf1 hD) (primEnergy_nonneg I f)
    _ = _ := by ring

lemma primEnergy_tail (I : Finset ℕ) {a b L D : ℕ} (hab : a ≤ b)
    (hI : I ⊆ Ioc a b) (hL : 1 ≤ L) (hD : L ≤ D) :
    (∑ f ∈ Ioc L D, (1 / (f.totient : ℝ)) * primEnergy I f) ≤
      ((Nat.log 2 D + 1 : ℕ) : ℝ) * (2*Real.log (D : ℝ)+1) * (I.card : ℝ) *
        (Real.pi * ((b-a : ℕ) : ℝ) / L + 4*(D : ℝ)) := by
  classical
  let C : ℝ := 2*Real.log (D : ℝ)+1
  let g (f : ℕ) : ℝ := if f ≤ D then (1 / (f.totient : ℝ)) * primEnergy I f else 0
  have hg (f : ℕ) : 0 ≤ g f := by unfold g; split_ifs; exact mul_nonneg (by positivity) (primEnergy_nonneg I f); rfl
  have hD1 : 1 ≤ D := hL.trans hD
  have hC0 : 0 ≤ C := by
    have hh : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD1)
    dsimp [C]; positivity
  have hblock (F : ℕ) (hF : L ≤ F) : (∑ f ∈ Ioc F (2*F), g f) ≤
      C * (I.card : ℝ) * (Real.pi * ((b-a : ℕ) : ℝ) / L + 4*(D : ℝ)) := by
    by_cases hFD : F ≤ D
    · have hpos : (0 : ℝ) < F := by exact_mod_cast hL.trans hF
      have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
      have hbound (f : ℕ) (hf : f ∈ Ioc F (2*F)) : g f ≤ (C / F) * primEnergy I f := by
        unfold g
        split_ifs with hfd
        · have hfp : (0 : ℝ) < f := by exact_mod_cast (Nat.zero_lt_of_lt (Finset.mem_Ioc.mp hf).1)
          have hf_nat : 1 ≤ f := by have := (Finset.mem_Ioc.mp hf).1; omega
          have hh := SwitchSqrt.div_totient_le_two_log_add_one f hf_nat
          have hlog := Real.log_le_log hfp (show (f : ℝ) ≤ D by exact_mod_cast hfd)
          have ht : (f : ℝ) / (f.totient : ℝ) ≤ C := by dsimp [C]; linarith
          apply mul_le_mul_of_nonneg_right _ (primEnergy_nonneg I f)
          calc (1 : ℝ) / (f.totient : ℝ) = ((f : ℝ) / f.totient) / (f : ℝ) := by field_simp [hfp.ne']
            _ ≤ C / (f : ℝ) := div_le_div_of_nonneg_right ht hfp.le
            _ ≤ C / (F : ℝ) := div_le_div_of_nonneg_left hC0 hpos
              (by exact_mod_cast (Finset.mem_Ioc.mp hf).1.le)
        · exact mul_nonneg (by positivity) (primEnergy_nonneg I f)
      have hsubset : Ioc F (2*F) ⊆ Icc 1 (2*F) := by
        intro n hn
        have hh := Finset.mem_Ioc.mp hn
        exact Finset.mem_Icc.mpr ⟨by omega, hh.2⟩
      calc
        _ ≤ ∑ f ∈ Ioc F (2*F), (C / F) * primEnergy I f := Finset.sum_le_sum hbound
        _ ≤ (C / F) * ∑ f ∈ Icc 1 (2*F), primEnergy I f := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun f _ _ => primEnergy_nonneg I f)) (by positivity)
        _ ≤ (C / F) * ((Real.pi * ((b-a : ℕ) : ℝ) + ((2*F : ℕ) : ℝ)^2) * I.card) :=
          mul_le_mul_of_nonneg_left (primEnergy_largeSieve I hab hI (2*F)) (by positivity)
        _ = C * (I.card : ℝ) * (Real.pi * ((b-a : ℕ) : ℝ) / F + 4*(F : ℝ)) := by
          push_cast
          field_simp [hpos.ne']
          ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply add_le_add
          · exact div_le_div_of_nonneg_left (by positivity) hLpos (by exact_mod_cast hF)
          · exact mul_le_mul_of_nonneg_left (by exact_mod_cast hFD) (by norm_num)
    · have hz (f : ℕ) (hf : f ∈ Ioc F (2*F)) : g f = 0 := by
        have hh := (Finset.mem_Ioc.mp hf).1
        simp [g, show ¬ f ≤ D by omega]
      rw [Finset.sum_eq_zero hz]
      positivity
  have hh (f : ℕ) (hf : f ∈ Ioc L D) : (1 / (f.totient : ℝ)) * primEnergy I f = g f := by
    simp [g, (Finset.mem_Ioc.mp hf).2]
  rw [Finset.sum_congr rfl hh]
  refine (SwitchSqrt.sum_Ioc_le_dyadic L D hL hD g hg).trans ?_
  calc
    _ ≤ ∑ _j ∈ Finset.range (Nat.log 2 D + 1),
        C * (I.card : ℝ) * (Real.pi * ((b-a : ℕ) : ℝ) / L + 4*(D : ℝ)) := by
      apply Finset.sum_le_sum
      intro j _
      apply hblock
      calc L = 1 * L := by simp
        _ ≤ 2 ^ j * L := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (pow_pos (by decide : (0 : ℕ) < 2) _))
    _ = _ := by simp [C]; ring

/-- Elementary mean-square high-conductor bound, uniform in the marked subset. -/
lemma highVariance_mean_bound (I : Finset ℕ) {a b L D : ℕ} (hab : a ≤ b)
    (hI : I ⊆ Ioc a b) (hI' : ∀ n ∈ I, Nat.Prime n ∧ D < n)
    (hL : 1 ≤ L) (hD : L ≤ D) :
    (∑ d ∈ Icc 1 D, highVariance I L d) ≤
      ((2*Real.log (D : ℝ)+1)*(Real.log (D : ℝ)+1)) *
        (((Nat.log 2 D + 1 : ℕ) : ℝ) * (2*Real.log (D : ℝ)+1) * (I.card : ℝ) *
          (Real.pi * ((b-a : ℕ) : ℝ) / L + 4*(D : ℝ))) := by
  refine (highVariance_mean_le I (hL.trans hD) hI').trans ?_
  apply mul_le_mul_of_nonneg_left (primEnergy_tail I hab hI hL hD)
  have hD1 : 1 ≤ D := hL.trans hD
  have : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD1)
  positivity

end
end TwinSwitch.Disp
