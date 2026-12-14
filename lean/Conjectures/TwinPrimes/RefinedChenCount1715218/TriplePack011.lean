import Conjectures.TwinPrimes.RefinedChenCount1715218.TailPack010
import Conjectures.TwinPrimes.RefinedChenCount1715218.SwitchSieveColumn
import Conjectures.TwinPrimes.RefinedChenCount1715218.IssuedPhase
import Conjectures.TwinPrimes.RefinedChenCount1715218.TriplePack002
import Conjectures.TwinPrimes.RefinedChenCount1715218.SwitchSievePlan
import Conjectures.TwinPrimes.RefinedChenCount1715218.TriplePack009
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispDyad
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispPower

open TwinSwitch.Disp

section PartTripleDistribution

open Finset Filter Real TwinSwitch.RChenDisp Dyadic2k.RI
open scoped Classical

namespace Chen1715.Triple

private noncomputable def keep (H : Finset ℕ) (D : ℕ) (a : ℕ → ℂ) (d : ℕ) :=
  if d ∈ oddModuli D ∧ ChenTriangle.boxAllowed H d then a d else 0

private theorem keep_bound (H : Finset ℕ) (D B : ℕ) {a : ℕ → ℂ}
    (h : ∀ d ∈ oddModuli D, ‖a d‖ ≤ (d.divisors.card : ℝ)^B) :
    ∀ d, ‖keep H D a d‖ ≤ (d.divisors.card : ℝ)^B := by
  intro d
  unfold keep
  split
  · rename_i hd
    exact h d hd.1
  · simp

private theorem keep_ne_zero {H : Finset ℕ} {D d : ℕ} {a : ℕ → ℂ}
    (h : keep H D a d ≠ 0) :
    d ∈ oddModuli D ∧ ChenTriangle.boxAllowed H d ∧ a d ≠ 0 := by
  by_cases hd : d ∈ oddModuli D ∧ ChenTriangle.boxAllowed H d
  · exact ⟨hd.1, hd.2, by simpa [keep, hd] using h⟩
  · exact (h (ite_eq_right hd)).elim

set_option maxHeartbeats 2200000 in

 
theorem eventually_li_columnTest (A B : ℕ) {u : ℝ} (hu : 0 < u) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ∀ {t q r s : ℝ} {N M V : ℕ} {J : Finset ℕ},
        41697/100000 ≤ t → t ≤ 49999/100000 →
        TwinSwitch.Sieve.AnalyticShape (TwinSwitch.Sieve.binSlack/2) t q r s →
        t + q + (TwinSwitch.Sieve.binSlack/2)/100 ≤ 9839/10000 →
        (X:ℝ)^t/2 ≤ N → (N:ℝ) ≤ 2*(X:ℝ)^t →
        (X:ℝ)/3 ≤ (N:ℝ)*M → (N:ℝ)*M ≤ 2*(X:ℝ) →
        N ≤ V → V ≤ 2*N → J ⊆ Icc M (2*M) →
        ChenTriangle.ColumnTest (ChenTriangle.boxDisc ((Ioc N V).filter Nat.Prime) J)
          ⌊(X:ℝ)^q⌋₊ ⌊(X:ℝ)^r⌋₊ ⌊(X:ℝ)^s⌋₊ B ((X:ℝ)^u) (C*X/(log X)^A) := by
  obtain ⟨Ch, hCh, hhigh⟩ := Chen1715.Tail.wide_high_global
    (Chen1715.Tail.wide_dyadicHighDistribution TwinSwitch.RChenETwo.spectralInput) u hu A (2*B)
  let Clog := blockCutoffPower (A+4) (2*B)
  obtain ⟨Cl, hCl, hlow⟩ := ChenTriangle.eventually_linked_lowRect A (2*B) Clog
  refine ⟨Ch + Cl, by positivity, ?_⟩
  have hnabs := (tendsto_rpow_atTop (show 0 < (1/10:ℝ) by norm_num)).eventually
    (eventually_ge_atTop (2:ℝ))
  filter_upwards [hhigh, tendsto_natCast_atTop_atTop.eventually hlow,
    tendsto_natCast_atTop_atTop.eventually hnabs, eventually_ge_atTop (1:ℕ)] with X hhigh hlow habs hx
  intro t q r s N M V J ht ht' hshape hqrange hn hn' hNM hNM' hNV hV hJ
  let I := (Ioc N V).filter Nat.Prime
  let H := I ∪ J
  let D₁ := ⌊(X:ℝ)^q⌋₊
  let D₂ := ⌊(X:ℝ)^r⌋₊
  let D₃ := ⌊(X:ℝ)^s⌋₊
  let L := blockCutoff X (A+4) (2*B)
  have hx' : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  have hx0 : 0 < (X:ℝ) := zero_lt_one.trans_le hx'
  have hi : ∀ p ∈ I, p.Prime ∧ N < p ∧ p ≤ 2*N := by
    intro p hp
    obtain ⟨hm, hpr⟩ := mem_filter.mp hp
    exact ⟨hpr, (mem_Ioc.mp hm).1, (mem_Ioc.mp hm).2.trans hV⟩
  have hNM₀ : X ≤ 3*(N*M) := by
    exact_mod_cast (show (X:ℝ) ≤ (3:ℝ)*((N:ℝ)*M) by linarith)
  have hNM₁ : N*M ≤ 2*X := by exact_mod_cast hNM'
  intro a b c ha hb hc hrough
  let a' := keep H D₁ a
  let b' := keep H D₂ b
  let c' := keep H D₃ c
  let w := fun v z => b' v * c' z
  have ha' : ∀ n, ‖a' n‖ ≤ (n.divisors.card:ℝ)^(2*B) := by
    intro n
    by_cases hn : a' n = 0
    · simp [hn]
    have hp := (mem_filter.mp (keep_ne_zero hn).1).2.pos
    have hc' : (1:ℝ) ≤ n.divisors.card := by
      exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, hp.ne'⟩⟩)
    exact (keep_bound H D₁ B ha n).trans (pow_le_pow_right₀ hc' (by omega))
  have hwb : ∀ v z, ‖w v z‖ ≤ ((v*z).divisors.card:ℝ)^(2*B) := by
    intro v z
    by_cases hn : w v z = 0
    · simp [hn]
    obtain ⟨hv, hz⟩ := mul_ne_zero_iff.mp hn
    exact ChenTriangle.norm_product_divisors (mem_filter.mp (keep_ne_zero hv).1).2.pos.ne'
      (mem_filter.mp (keep_ne_zero hz).1).2.pos.ne'
      (keep_bound H D₂ B hb v) (keep_bound H D₃ B hc z)
  have hwr : ∀ v z, w v z ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ v*z → (X:ℝ)^u ≤ p := by
    intro v z h p hpr hpd
    obtain ⟨hv, hz⟩ := mul_ne_zero_iff.mp h
    obtain ⟨hv', _, hb₀⟩ := keep_ne_zero hv
    obtain ⟨hz', _, hc₀⟩ := keep_ne_zero hz
    exact hrough v hv' z hz' (mul_ne_zero hb₀ hc₀) p hpr hpd
  have hcop : ∀ p ∈ oddModuli D₁, ∀ v ∈ oddModuli D₂, ∀ z ∈ oddModuli D₃,
      a' p*w v z ≠ 0 → ∀ n ∈ I, Nat.Coprime n (p*v*z) := by
    intro p _ v _ z _ h n hn
    obtain ⟨hp, hvz⟩ := mul_ne_zero_iff.mp h
    obtain ⟨hv, hz⟩ := mul_ne_zero_iff.mp hvz
    have hn' : n ∈ H := mem_union_left _ hn
    exact Nat.coprime_mul_iff_right.mpr
      ⟨Nat.coprime_mul_iff_right.mpr
        ⟨(keep_ne_zero hp).2.1 n hn', (keep_ne_zero hv).2.1 n hn'⟩,
        (keep_ne_zero hz).2.1 n hn'⟩
  have hhigh' :
      ‖∑ p ∈ oddModuli D₁, ∑ v ∈ oddModuli D₂, ∑ z ∈ oddModuli D₃,
        a' p*w v z*highRect I J (p*v*z) L‖ ≤ Ch*X/(log X)^A := by
    have hm : Chen1715.Tail.tailSlack/2 ≤ TwinSwitch.Sieve.binSlack/2 := by
      norm_num [Chen1715.Tail.tailSlack, TwinSwitch.Sieve.binSlack]
    have hs' : TwinSwitch.Sieve.AnalyticShape (Chen1715.Tail.tailSlack/2) t q r s :=
      ⟨hshape.q_nonneg, hshape.r_nonneg, hshape.s_nonneg,
        by linarith [hshape.short], by linarith [hshape.third],
        by linarith [hshape.firstSpectral], by linarith [hshape.secondSpectral]⟩
    exact hhigh t q r s N M I J ht (by linarith) hs' (by linarith) hn hn' hNM₀ hNM₁ hJ hi
      a' w ha' hwb hwr
  have hNj : (X:ℝ)^(1/4:ℝ) ≤ N := by
    refine le_trans ?_ hn
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    calc
      _ ≤ (X:ℝ)^(1/4:ℝ)*((X:ℝ)^(1/10:ℝ)) := by gcongr
      _ = (X:ℝ)^(7/20:ℝ) := by rw [← Real.rpow_add hx0]; congr 1; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx' (by linarith)
  have hM : 0 < M := by
    by_contra! hh
    have hzero : M = 0 := by omega
    rw [hzero] at hNM
    push_cast at hNM
    linarith
  have hcard : J.card ≤ 2*M := (Finset.card_le_card hJ).trans (by
    rw [Nat.card_Icc]
    omega)
  have hJV : (J.card:ℝ)*V ≤ 8*(X:ℝ) := by
    have hh : J.card*V ≤ (2*M)*(2*N) := Nat.mul_le_mul hcard hV
    have hh' : (J.card:ℝ)*V ≤ (2*M:ℝ)*(2*N:ℝ) := by exact_mod_cast hh
    nlinarith [hNM']
  have hprod : ∀ p ∈ oddModuli D₁, ∀ v ∈ oddModuli D₂, ∀ z ∈ oddModuli D₃,
      p*v*z ∈ Icc 1 X := by
    intro p hp v hv z hz
    obtain ⟨hp₀, hp₁⟩ := mem_Icc.mp (mem_filter.mp hp).1
    obtain ⟨hv₀, hv₁⟩ := mem_Icc.mp (mem_filter.mp hv).1
    obtain ⟨hz₀, hz₁⟩ := mem_Icc.mp (mem_filter.mp hz).1
    apply mem_Icc.mpr
    refine ⟨Nat.mul_pos (Nat.mul_pos hp₀ hv₀) hz₀, ?_⟩
    have hp' : (p:ℝ) ≤ (X:ℝ)^q := (Nat.cast_le.mpr hp₁).trans (Nat.floor_le (by positivity))
    have hv' : (v:ℝ) ≤ (X:ℝ)^r := (Nat.cast_le.mpr hv₁).trans (Nat.floor_le (by positivity))
    have hz' : (z:ℝ) ≤ (X:ℝ)^s := (Nat.cast_le.mpr hz₁).trans (Nat.floor_le (by positivity))
    have hqr : q+r+s ≤ 1 := by
      have hmargin : 0 ≤ TwinSwitch.Sieve.binSlack/2 := by norm_num [TwinSwitch.Sieve.binSlack]
      linarith [hshape.short, hshape.secondSpectral, hshape.r_nonneg, hshape.s_nonneg]
    have hh : (p:ℝ)*v*z ≤ (X:ℝ) := by
      calc
        _ ≤ (X:ℝ)^q*(X:ℝ)^r*(X:ℝ)^s := by gcongr
        _ = (X:ℝ)^(q+r+s) := by rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
        _ ≤ (X:ℝ)^1 := Real.rpow_le_rpow_of_exponent_le hx' hqr
        _ = _ := Real.rpow_one _
    exact_mod_cast hh
  have hL : (L:ℝ) ≤ (Real.log (X:ℝ))^Clog := Nat.floor_le (by positivity)
  have hlow' := hlow (D := X) hx le_rfl hNj hNV hV hJV hL hprod ha' hwb hcop
  have hid (p : ℕ) (hp : p ∈ oddModuli D₁) (v : ℕ) (hv : v ∈ oddModuli D₂)
      (z : ℕ) (hz : z ∈ oddModuli D₃) :
      a p*b v*c z*ChenTriangle.boxDisc I J (p*v*z) = a' p*w v z*(discPrimeRect I J (p*v*z):ℂ) := by
    unfold ChenTriangle.boxDisc
    rw [ChenTriangle.boxAllowed_mul, ChenTriangle.boxAllowed_mul]
    by_cases hp' : ChenTriangle.boxAllowed H p <;> by_cases hv' : ChenTriangle.boxAllowed H v <;>
      by_cases hz' : ChenTriangle.boxAllowed H z <;>
        simp [H, a', b', c', w, keep, hp, hv, hz, hp', hv', hz', mul_assoc]
  have he (d : ℕ) :
      (discPrimeRect I J d : ℂ) = highRect I J d L + lowRect I J d L :=
    (sub_add_cancel _ _).symm
  have hsum : ‖∑ p ∈ oddModuli D₁, ∑ v ∈ oddModuli D₂, ∑ z ∈ oddModuli D₃,
      a' p*w v z*(discPrimeRect I J (p*v*z):ℂ)‖ ≤ (Ch+Cl)*X/(log X)^A := by
    simp only [he, mul_add, sum_add_distrib]
    refine (norm_add_le _ _).trans (add_le_add hhigh' hlow' |>.trans_eq ?_)
    ring
  have heq :
      (∑ p ∈ oddModuli D₁, ∑ v ∈ oddModuli D₂, ∑ z ∈ oddModuli D₃,
        a p*b v*c z*ChenTriangle.boxDisc I J (p*v*z)) =
      ∑ p ∈ oddModuli D₁, ∑ v ∈ oddModuli D₂, ∑ z ∈ oddModuli D₃,
        a' p*w v z*(discPrimeRect I J (p*v*z):ℂ) :=
    sum_congr rfl (fun p hp => sum_congr rfl (fun v hv => sum_congr rfl (hid p hp v hv)))
  change ‖∑ p ∈ oddModuli D₁, ∑ v ∈ oddModuli D₂, ∑ z ∈ oddModuli D₃,
    a p*b v*c z*ChenTriangle.boxDisc I J (p*v*z)‖ ≤ (Ch+Cl)*X/(log X)^A
  rw [heq]
  exact hsum

end Chen1715.Triple

end PartTripleDistribution

section PartTripleCaps

open Finset Filter Real TwinSwitch.Sieve Dyadic2k.RI
open scoped Classical

namespace Chen1715.Triple

noncomputable def slack : ℝ := 1/1000000

noncomputable def firstCap (t : ℝ) : ℝ := t-3*slack

noncomputable def secondCap (t : ℝ) : ℝ := paidLevel t-t+6*slack

theorem paidLevel_bounds {t : ℝ} (ht : 33/100 ≤ t) (ht' : t ≤ 56/125) :
    4/7-1/100000 ≤ paidLevel t ∧ paidLevel t ≤ 5/8 := by
  unfold paidLevel tripleLevel
  split
  · rename_i h
    unfold pascadiLevel
    constructor
    · apply (le_sub_iff_add_le).mpr
      exact le_min (by linarith) (by linarith)
    · by_cases hh : t ≤ 3/8
      · linarith [min_le_right (1-t) ((2+3*t)/5)]
      · linarith [min_le_left (1-t) ((2+3*t)/5)]
  · rename_i h
    unfold liLevel
    constructor
    · apply (le_sub_iff_add_le).mpr
      exact le_min (by linarith) (by linarith)
    · linarith [min_le_right ((1+3*t)/4) ((2+2*t)/5)]

private theorem pascadi_shape {t : ℝ} (ht : 33/100 ≤ t) (hb : t ≤ 3/7) :
    ChenTriangle.TripleShape slack t (firstCap t) slack (secondCap t) := by
  have hd := (paidLevel_bounds ht (hb.trans (by norm_num))).1
  have hlow₁ : paidLevel t + 10*slack ≤ 1-t := by
    simp only [paidLevel, tripleLevel, ite_eq_left hb, pascadiLevel]
    norm_num [slack]
  have hlow₂ : paidLevel t + 10*slack ≤ (2+3*t)/5 := by
    simp only [paidLevel, tripleLevel, ite_eq_left hb, pascadiLevel]
    norm_num [slack]
  refine ⟨?_, by norm_num [slack], ?_, ?_, ?_, ?_⟩ <;>
    norm_num [firstCap, secondCap, slack] at hlow₁ hlow₂ ⊢ <;> linarith

private theorem li_shape {t : ℝ} (ht : 3/7 < t) (ht' : t ≤ 56/125) :
    AnalyticShape (binSlack/2) t (firstCap t) (secondCap t) slack := by
  have hd := (paidLevel_bounds (by linarith : (33:ℝ)/100 ≤ t) ht').1
  have hhi₁ : paidLevel t + 10*slack ≤ (1+3*t)/4 := by
    simp only [paidLevel, tripleLevel, ite_eq_right ht.not_ge, liLevel]
    norm_num [slack]
  have hhi₂ : paidLevel t + 10*slack ≤ (2+2*t)/5 := by
    simp only [paidLevel, tripleLevel, ite_eq_right ht.not_ge, liLevel]
    norm_num [slack]
  refine ⟨?_, ?_, by norm_num [slack], ?_, ?_, ?_, ?_⟩ <;>
    norm_num [firstCap, secondCap, slack, binSlack] at hhi₁ hhi₂ ⊢ <;> linarith

private theorem column_swap {E : ℕ → ℂ} {P Q R B : ℕ} {z err : ℝ}
    (h : ChenTriangle.ColumnTest E P Q R B z err) : ChenTriangle.ColumnTest E P R Q B z err := by
  intro a b c ha hb hc hr
  have h' := h a c b ha hc hb (by
    intro v hv w hw hne p hp hd
    exact hr w hw v hv (by simpa only [mul_comm] using hne) p hp
      (by simpa only [mul_comm] using hd))
  have heq (p : ℕ) :
      (∑ v ∈ oddModuli R, ∑ w ∈ oddModuli Q, a p*b v*c w*E (p*v*w)) =
      ∑ w ∈ oddModuli Q, ∑ v ∈ oddModuli R, a p*c w*b v*E (p*w*v) := by
    rw [sum_comm]
    exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by
      rw [mul_right_comm (a p), mul_right_comm p]))
  simpa only [heq] using h'

set_option maxHeartbeats 1300000 in
theorem eventually_fixedColumnTest (A B : ℕ) {u : ℝ} (hu : 0 < u) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ∀ {t : ℝ} {N M V : ℕ} {J : Finset ℕ},
        33/100 ≤ t → t ≤ 56/125 →
        (X:ℝ)^t/2 ≤ N → (N:ℝ) ≤ 2*(X:ℝ)^t →
        (X:ℝ)/3 ≤ (N:ℝ)*M → (N:ℝ)*M ≤ 2*(X:ℝ) →
        N ≤ V → V ≤ 2*N → J ⊆ Icc M (2*M) →
        ChenTriangle.ColumnTest (ChenTriangle.boxDisc ((Ioc N V).filter Nat.Prime) J)
          ⌊(X:ℝ)^(firstCap t)⌋₊ ⌊(X:ℝ)^(secondCap t)⌋₊ ⌊(X:ℝ)^slack⌋₊
          B ((X:ℝ)^u) (C*X/(log X)^A) := by
  obtain ⟨Cp,hCp,hp⟩ := ChenTriangle.eventually_columnTest A B (margin := slack) (u := u)
    (by norm_num [slack]) (by norm_num [slack]) hu
  obtain ⟨Cl,hCl,hl⟩ := eventually_li_columnTest A B hu
  refine ⟨Cp+Cl, by positivity, ?_⟩
  filter_upwards [hp, hl, eventually_ge_atTop (1:ℕ)] with X hp hl hx
  intro t N M V J ht ht' hn hn' hNM hNM' hNV hV hJ
  have hx₀ : (0:ℝ) ≤ X := Nat.cast_nonneg _
  have hlogX : 0 ≤ log (X:ℝ) := Real.log_nonneg (by exact_mod_cast hx)
  by_cases hb : t ≤ 3/7
  · have he (a : ℝ) : (⌊(X:ℝ)^a⌋₊ : ℝ) ≤ 2*(X:ℝ)^a :=
      (Nat.floor_le (by positivity)).trans (by
        have h := Real.rpow_nonneg hx₀ a
        linarith)
    have h := hp (D₁ := ⌊(X:ℝ)^(firstCap t)⌋₊) (D₂ := ⌊(X:ℝ)^slack⌋₊)
      (D₃ := ⌊(X:ℝ)^(secondCap t)⌋₊) (by linarith) (by linarith)
      (pascadi_shape ht hb) hn hn' hNM hNM' hNV hV hJ (he _) (he _) (he _)
    exact (column_swap h).mono le_rfl le_rfl
      (by gcongr; linarith)
  · have hcap : t+firstCap t+(binSlack/2)/100 ≤ 9839/10000 := by
      unfold firstCap slack binSlack
      linarith
    have h := hl (by linarith) (by linarith) (li_shape (lt_of_not_ge hb) ht') hcap
      hn hn' hNM hNM' hNV hV hJ
    exact h.mono le_rfl le_rfl (by gcongr; linarith)

end Chen1715.Triple

end PartTripleCaps

section PartTripleRosser

open Finset Filter Real ChenCore BuchstabSwitching TwinSwitch.Sieve Dyadic2k.RI
open scoped Classical

namespace Chen1715.Triple

set_option maxHeartbeats 1500000 in
private theorem rosser_capacity {X k n D U B : ℕ} {t z err : ℝ}
    {E : ℕ → ℂ} {x : Fin n → ℕ} (hx : 1 < (X:ℝ)) (hn : n ≤ k)
    (ht : 33/100 ≤ t) (ht' : t ≤ 56/125)
    (hD : 2 ≤ D) (hD' : (D:ℝ) ≤ (X:ℝ)^(paidLevel t+slack/2))
    (hU : (U:ℝ) ≤ (X:ℝ)^slack) (hk : (2:ℝ)^k ≤ (X:ℝ)^(slack/2))
    (hpos : ∀ i, 0 < x i) (hs : StrictAnti x)
    (hr : riCond true (D:ℝ) 1 (List.ofFn x))
    (hcol : ChenTriangle.ColumnTest E ⌊(X:ℝ)^(firstCap t)⌋₊ ⌊(X:ℝ)^(secondCap t)⌋₊
      ⌊(X:ℝ)^slack⌋₊ B z err) :
    ChenTriangle.TupleCapacity E U B z err x := by
  let P := (List.ofFn x).toFinset
  let a := t-5*slack
  let b := paidLevel t-t+5*slack+slack/2
  have hl := (paidLevel_bounds ht ht').1
  have ha : 0 ≤ a := by dsimp [a, slack]; linarith
  have hb : 0 ≤ b := by dsimp [b, slack]; linarith
  have hP : ∀ p ∈ P, 0 < p := by
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp hp)
    exact hpos i
  have hnd : (List.ofFn x).Nodup := List.pairwise_ofFn.mpr fun _ _ hij => (hs hij).ne'
  have hord : (List.ofFn x).Pairwise (· ≥ ·) :=
    List.pairwise_ofFn.mpr fun _ _ hij => (hs hij).le
  have hsup : DPlus (D:ℝ) P := by
    unfold DPlus descPrimes P
    rw [(List.toFinset_sort (r := (· ≥ ·)) hnd).mpr hord]
    exact hr
  obtain ⟨L,R,hLR,hdis,hL,hR⟩ := split_prime_two hx hD hD' hP hsup ha hb
    (show paidLevel t+slack/2 ≤ a+b by dsimp [a,b]; linarith)
  let A := (univ : Finset (Fin n)).filter fun i => x i ∈ L
  let C := (univ : Finset (Fin n)).filter fun i => x i ∈ R
  have hAC : A ∪ C = univ := by
    apply eq_univ_of_forall
    intro i
    have hi : x i ∈ L ∪ R := by
      rw [hLR]
      exact List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩)
    exact (mem_union.mp hi).elim
      (fun hi => mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hi⟩))
      (fun hi => mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hi⟩))
  have hdisAC : Disjoint A C := disjoint_left.mpr fun _ hi hj =>
    disjoint_left.mp hdis (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have image (T : Finset ℕ) (hT : T ⊆ P) :
      ((univ : Finset (Fin n)).filter fun i => x i ∈ T).image x = T := by
    ext p
    constructor
    · rintro hp
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
      exact (mem_filter.mp hi).2
    · intro hp
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp (hT hp))
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hp⟩,rfl⟩
  have hA : (∏ i ∈ A, x i) = ∏ p ∈ L, p := by
    rw [← image L (fun p hp => hLR ▸ mem_union_left _ hp)]
    exact (Finset.prod_image (f := fun p : ℕ => p) fun _ _ _ _ h => hs.injective h).symm
  have hC : (∏ i ∈ C, x i) = ∏ p ∈ R, p := by
    rw [← image R (fun p hp => hLR ▸ mem_union_right _ hp)]
    exact (Finset.prod_image (f := fun p : ℕ => p) fun _ _ _ _ h => hs.injective h).symm
  have hpow : (2:ℝ)^n ≤ (X:ℝ)^(slack/2) :=
    (pow_le_pow_right₀ (by norm_num) hn).trans hk
  have hx0 := zero_lt_one.trans hx
  have hfirst : U*2^n*(∏ i ∈ A, x i) ≤ ⌊(X:ℝ)^(firstCap t)⌋₊ := by
    apply Nat.le_floor
    push_cast
    calc
      _ ≤ (X:ℝ)^slack*(X:ℝ)^(slack/2)*(X:ℝ)^a := by
        have h := hL
        rw [← hA] at h
        push_cast at h
        gcongr
      _ = (X:ℝ)^(slack+slack/2+a) := by rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx.le (by
        unfold firstCap a
        have h : 0 ≤ slack := by norm_num [slack]
        linarith)
  have hsecond : 2^n*(∏ i ∈ C, x i) ≤ ⌊(X:ℝ)^(secondCap t)⌋₊ := by
    apply Nat.le_floor
    push_cast
    calc
      _ ≤ (X:ℝ)^(slack/2)*(X:ℝ)^b := by
        have h := hR
        rw [← hC] at h
        push_cast at h
        gcongr
      _ = _ := by rw [← Real.rpow_add hx0]; congr 1; unfold secondCap b; ring
  have hthird : 2^n*(∏ i ∈ (∅ : Finset (Fin n)), x i) ≤ ⌊(X:ℝ)^slack⌋₊ := by
    apply Nat.le_floor
    simpa using hpow.trans (Real.rpow_le_rpow_of_exponent_le hx.le
      (by norm_num [slack] : slack/2 ≤ slack))
  exact ⟨A,C,∅,_,_,_,by simpa using hAC,by simpa using hdisAC,by simp,
    hfirst,hsecond,hthird,hcol⟩

set_option maxHeartbeats 1400000 in

 
theorem rectangle_from_leaf {X N V D U k : ℕ} {t z err W C : ℝ}
    {P Q J : Finset ℕ} {seed : ArithmeticFunction ℝ}
    (hx : 1 < X) (ht : 33/100 ≤ t) (ht' : t ≤ 56/125)
    (hD : 2 ≤ D) (hDX : D ≤ X) (hD' : (D:ℝ) ≤ (X:ℝ)^(paidLevel t+slack/2))
    (hU : (U:ℝ) ≤ (X:ℝ)^slack) (hk : (2:ℝ)^k ≤ (X:ℝ)^(slack/2))
    (hz : 0 < z) (hsize : (D:ℝ) ≤ z^k) (herr : 0 ≤ err)
    (hP : ∀ p ∈ P, p.Prime ∧ 2 < p ∧ z ≤ p ∧ p ≤ X)
    (hQ : ∀ p ∈ Q, p.Prime) (hdis : Disjoint Q P)
    (hmin : ∀ n ∈ (Ioc N V).filter Nat.Prime, ∀ m ∈ J,
      2 < n*m ∧ ∀ p ∈ Q ∪ P, p < n*m-2)
    (hcop : ∀ p ∈ Q ∪ P, ChenTriangle.boxAllowed (((Ioc N V).filter Nat.Prime) ∪ J) p)
    (hseedP : HasPrimeSupport Q seed)
    (hseed : ∀ d, ¬ (Odd d ∧ d ≤ U) → seed d = 0)
    (hbseed : ∀ d, |seed d| ≤ 1)
    (hpts : ∀ n, n ≠ 0 → sieveSetIndicator Q n ≤ divisorSum seed n)
    (hmain : oddTotientMass U seed * WPlus chenG D P ≤ W)
    (hcost : ∀ {ι : Type} (S : Finset ι) (f : ι → ℕ), S.card ≤ k+1 →
      (∀ i ∈ S, f i ≤ k) → ∑ i ∈ S, rosserExpansionCost X (f i) ≤ C)
    (hcol : ChenTriangle.ColumnTest (ChenTriangle.boxDisc ((Ioc N V).filter Nat.Prime) J)
      ⌊(X:ℝ)^(firstCap t)⌋₊ ⌊(X:ℝ)^(secondCap t)⌋₊
      ⌊(X:ℝ)^slack⌋₊ (k+1) z err) :
    (((((Ioc N V).filter Nat.Prime) ×ˢ J).filter
      (fun y => (y.1*y.2-2).Prime)).card:ℝ) ≤
      ((Ioc N V).filter Nat.Prime).card * (J.card:ℝ) * W + C*err := by
  let F := ChenTriangle.PathFamily.leaf k true D P
  have hv : F.Valid X k (k+1) P := ChenTriangle.PathFamily.leaf_valid ⟨hD,hDX⟩ P k true
  have hrep : F.Represents (ChenTriangle.SieveTree.rosser (D:ℝ)) P := by
    intro g
    rw [← hv.atValue_one]
    simpa [ChenTriangle.SieveTree.eval, ChenTriangle.SieveTree.base, F] using
      (ChenTriangle.PathFamily.leaf_atValue hz P D g (k := k) (A := 1) (b := true)
        (by norm_num) Subset.rfl (fun p hp => ⟨(hP p hp).1.one_le,(hP p hp).2.2.1⟩)
        (by simpa using hsize) (by intro h; cases h))
  have hmain' : oddTotientMass U seed * F.value chenG ≤ W := by
    rw [hrep chenG]
    simpa [ChenTriangle.SieveTree.eval, ChenTriangle.SieveTree.base] using hmain
  have hpack (j : F.index) (hj : j ∈ F.terms) (x : Fin (F.row j).rank → ℕ)
      (hxj : x ∈ (F.row j).live) :
      ChenTriangle.TupleCapacity (ChenTriangle.boxDisc ((Ioc N V).filter Nat.Prime) J) U (k+1) z err x := by
    have hxt : x ∈ (F.row j).liveAt 1 P := by
      rw [ChenTriangle.SievePath.liveAt_one _ (hv.primes j hj)]
      exact hxj
    have ho : F.Occurs 1 P (List.ofFn x) := ⟨j,hj,x,hxt,rfl⟩
    have hs := (ho.leaf).2
    have hanti : StrictAnti x := (mem_filter.mp hxj).2.1
    exact rosser_capacity (by exact_mod_cast hx) (hv.rank j hj) ht ht' hD hD' hU hk
      (fun i => (hP _ ((ho.leaf).1 _ (List.mem_ofFn.mpr ⟨i,rfl⟩))).1.pos)
      hanti (by simpa using hs) hcol
  have h := ChenTriangle.PathFamily.prime_card_le hv hx herr le_rfl hP hQ hdis hmin hcop hseedP
    hseed hbseed hpts (hrep.upper_hits (fun _ hp => (hP _ hp).1.one_le)) hmain'
    (hcost F.terms (fun j => (F.row j).rank) hv.length hv.rank) hpack
  simpa [Finset.card_product, Nat.cast_mul] using h

end Chen1715.Triple

end PartTripleRosser

section PartTripleUpper

open Finset Filter Real ChenCore BuchstabSwitching TwinSwitch.Sieve
  TwinSwitch.Sieve.Cost Dyadic2k.RI
open scoped Classical Topology

namespace Chen1715.Triple

private theorem prime_boxAllowed {p : ℕ} (hp : p.Prime) {n : ℕ}
    (hn : n.Prime) (hne : p ≠ n) : Nat.Coprime n p :=
  (hn.coprime_iff_not_dvd.mpr fun h =>
    hne ((Nat.prime_dvd_prime_iff_eq hn hp).mp h).symm)

set_option maxHeartbeats 2400000 in

 
theorem eventually_triple_rectangle (A : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ∀ {t : ℝ} {N M V R : ℕ} {J : Finset ℕ},
        33/100 ≤ t → t ≤ 56/125 →
        (X:ℝ)^t/2 ≤ N → (N:ℝ) ≤ 2*(X:ℝ)^t →
        (X:ℝ)/3 ≤ (N:ℝ)*M → (N:ℝ)*M ≤ 2*(X:ℝ) →
        N ≤ V → V ≤ 2*N → J ⊆ Icc M (2*M) →
        (X:ℝ)^(1/10:ℝ) ≤ R →
        (∀ m ∈ J, ∃ l v : ℕ, l.Prime ∧ v.Prime ∧ R ≤ l ∧ l ≤ 2*R ∧
          (X:ℝ)^(1/4:ℝ) ≤ v ∧ m=l*v) →
        (((((Ioc N V).filter Nat.Prime) ×ˢ J).filter
          (fun y => (y.1*y.2-2).Prime)).card:ℝ) ≤
          ((Ioc N V).filter Nat.Prime).card * (J.card:ℝ) *
            ((2/paidLevel t+η)*(2*twinConst)/log X) + C*X/(log X)^A := by
  let e := min (1:ℝ) (η/20)
  have he : 0 < e := lt_min zero_lt_one (by positivity)
  have he₁ : e ≤ 1 := min_le_left _ _
  have heη : 20*e ≤ η := by linarith [min_le_right (1:ℝ) (η/20)]
  have hslack : 0 < slack := by norm_num [slack]
  obtain ⟨u₀,hu₀,hseed⟩ := ChenTriangle.eventually_smallPair (qCap := slack) hslack he
  obtain ⟨u,hu,hu'⟩ := exists_between (lt_min hu₀ (by norm_num : (0:ℝ) < 1/20))
  have hu₁ : u < 1/20 := hu'.trans_le (min_le_right _ _)
  let k := ⌈1/u⌉₊
  have hk : 1 ≤ k := Nat.ceil_pos.mpr (by positivity)
  have hku : 1 ≤ u*(k:ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hu).mp (Nat.le_ceil _)
  let H := (k+1)^2+1
  obtain ⟨C,hC,hcol⟩ := eventually_fixedColumnTest (A+H) (k+1) hu
  have hmass := eventually_pruned_upper_main (a := 1/6) (u := u) (η := e)
    (by norm_num) hu (by linarith) he
  have powerLarge (a K : ℝ) (ha : 0 < a) :
      ∀ᶠ X : ℕ in atTop, K ≤ (X:ℝ)^a :=
    ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop K)
  refine ⟨(k+1)*C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (12:ℕ), hcol, hseed u ⟨hu,hu'.trans_le (min_le_left _ _)⟩,
    hmass, ChenTriangle.eventually_rosserExpansionCost_sum k (k+1),
    powerLarge (slack/2) ((2:ℝ)^k) (half_pos hslack),
    powerLarge (2/25) 2 (by norm_num), powerLarge (3/4) 6 (by norm_num)]
    with X hX hcol hseed hmass hcost hpow hpowN hpowZ
  intro t N M V R J ht ht' hn hn' hNM hNM' hNV hV hJ hR hlong
  let θ := paidLevel t
  let D := ⌈(X:ℝ)^θ⌉₊
  let z := (D:ℝ)^(1/3:ℝ)
  let Q := siftPrimes 2 1 ((X:ℝ)^u)
  let P := withoutBand (largePrimes X u z) R
  let U := ⌊(X:ℝ)^slack⌋₊
  have hx : 1 < (X:ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hx0 := zero_lt_one.trans hx
  have hlog := Real.log_pos hx
  have hθ := paidLevel_bounds ht ht'
  have hθ₀ : (1/2:ℝ) ≤ θ := by dsimp [θ]; linarith [hθ.1]
  have hd₀ : (X:ℝ)^θ ≤ D := Nat.le_ceil _
  have hd₁ : 2 ≤ D := by
    have h : 1 < (X:ℝ)^θ := Real.one_lt_rpow hx (by linarith)
    by_contra! hh
    have hd' : (D:ℝ) ≤ 1 := by exact_mod_cast (show D ≤ 1 by omega)
    exact h.not_ge (hd₀.trans hd')
  have hdpos : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by omega)
  have h2 : (2:ℝ) ≤ (X:ℝ)^(slack/2) := by
    have hk' : (2:ℝ) ≤ 2^k := by
      exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
    exact hk'.trans hpow
  have hd : (D:ℝ) ≤ (X:ℝ)^(θ+slack/2) := by
    calc
      _ ≤ (X:ℝ)^θ+1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ (X:ℝ)^θ*2 := by linarith [Real.one_le_rpow hx.le (by linarith : 0 ≤ θ)]
      _ ≤ (X:ℝ)^θ*(X:ℝ)^(slack/2) := by gcongr
      _ = _ := (Real.rpow_add hx0 _ _).symm
  have hd₃ : (D:ℝ) ≤ (X:ℝ)^(3/4:ℝ) := hd.trans
    (Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num [slack, θ]; linarith [hθ.2]))
  have hdX : D ≤ X := by
    exact_mod_cast (hd₃.trans ((Real.rpow_le_rpow_of_exponent_le hx.le
      (show (3/4:ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _)))
  have hz₀ : 0 < z := Real.rpow_pos_of_pos hdpos _
  have hz₁ : 1 < z :=
    Real.one_lt_rpow (by exact_mod_cast (show 1 < D by omega)) (by norm_num)
  have hZcube : z^3 = (D:ℝ) := by
    dsimp [z]
    rw [← Real.rpow_mul_natCast hdpos.le]
    norm_num
  have hzlog : log z = log (D:ℝ)/3 := by
    dsimp [z]
    rw [Real.log_rpow hdpos]
    ring
  have hzmin : (X:ℝ)^(1/6:ℝ) ≤ z := by
    have h : (X:ℝ)^(1/2:ℝ) ≤ D :=
      (Real.rpow_le_rpow_of_exponent_le hx.le hθ₀).trans hd₀
    have hh := Real.rpow_le_rpow (Real.rpow_nonneg hx0.le _) h (show 0 ≤ (1/3:ℝ) by norm_num)
    rw [← Real.rpow_mul hx0.le] at hh
    norm_num at hh
    exact hh
  have hzmax : z ≤ (X:ℝ)^(1/4:ℝ) := by
    have hh := Real.rpow_le_rpow hdpos.le hd₃ (show 0 ≤ (1/3:ℝ) by norm_num)
    rw [← Real.rpow_mul hx0.le] at hh
    norm_num at hh
    exact hh
  have hN : (X:ℝ)^(1/4:ℝ) ≤ N := by
    apply le_trans _ hn
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    calc
      _ ≤ (X:ℝ)^(1/4:ℝ)*(X:ℝ)^(2/25:ℝ) := by gcongr
      _ = (X:ℝ)^(33/100:ℝ) := by rw [← Real.rpow_add hx0]; congr 1; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx.le ht
  have hzX : z ≤ (X:ℝ)/6 := by
    apply hzmax.trans
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 6)).mpr
    calc
      _ ≤ (X:ℝ)^(1/4:ℝ)*(X:ℝ)^(3/4:ℝ) := by gcongr
      _ = _ := by rw [← Real.rpow_add hx0, show (1/4:ℝ)+3/4=1 by norm_num, Real.rpow_one]
  have hU : (U:ℝ) ≤ (X:ℝ)^slack := Nat.floor_le (by positivity)
  have hsize : (D:ℝ) ≤ ((X:ℝ)^u)^k := by
    have hb : (X:ℝ) ≤ ((X:ℝ)^u)^k := by
      rw [← Real.rpow_mul_natCast hx0.le]
      exact (Real.rpow_one (X:ℝ)).symm.le.trans
        (Real.rpow_le_rpow_of_exponent_le hx.le hku)
    exact (Nat.cast_le.mpr hdX).trans hb
  have hP (p : ℕ) (hp : p ∈ P) :
      p.Prime ∧ 2 < p ∧ (X:ℝ)^u ≤ p ∧ p ≤ X := by
    have hm := (mem_filter.mp hp).1
    obtain ⟨hpr,hp₂,hpz⟩ := large_spec hm
    refine ⟨hpr,hp₂,(mem_filter.mp hm).2,?_⟩
    have hpX : (p:ℝ) ≤ (X:ℝ) := hpz.le.trans (hzX.trans (by linarith))
    exact_mod_cast hpX
  have hQL : (X:ℝ)^u ≤ z := (Real.rpow_le_rpow_of_exponent_le hx.le (by linarith : u ≤ 1/6)).trans hzmin
  have hcut (p : ℕ) (hp : p ∈ Q ∪ P) : p.Prime ∧ (p:ℝ) < z := by
    rcases mem_union.mp hp with hp | hp
    · have hp' := ChenTriangle.Boundary.siftPrimes_spec hp
      exact ⟨(mem_filter.mp hp).2.1, hp'.2.trans_le hQL⟩
    · obtain ⟨hpr,_,hpz⟩ := large_spec (mem_filter.mp hp).1
      exact ⟨hpr,hpz⟩
  have hcop (p : ℕ) (hp : p ∈ Q ∪ P) :
      ChenTriangle.boxAllowed (((Ioc N V).filter Nat.Prime) ∪ J) p := by
    obtain ⟨hpr,hpz⟩ := hcut p hp
    intro m hm
    rcases mem_union.mp hm with hm | hm
    · obtain ⟨hm,hmpr⟩ := mem_filter.mp hm
      exact prime_boxAllowed hpr hmpr (ne_of_lt (by
        exact_mod_cast hpz.trans_le (hzmax.trans (hN.trans (Nat.cast_le.mpr (mem_Ioc.mp hm).1.le)))))
    · obtain ⟨l,v,hl,hv,hl₁,hl₂,hv₁,rfl⟩ := hlong m hm
      have hneq : p ≠ l := by
        intro heq
        subst l
        rcases mem_union.mp hp with hp | hp
        · have hh := (ChenTriangle.Boundary.siftPrimes_spec hp).2
          have huR : (X:ℝ)^u ≤ R :=
            (Real.rpow_le_rpow_of_exponent_le hx.le (by linarith : u ≤ 1/10)).trans hR
          exact hh.not_ge (huR.trans (Nat.cast_le.mpr hl₁))
        · have hb := (mem_filter.mp hp).2
          omega
      exact Nat.coprime_mul_iff_left.mpr
        ⟨prime_boxAllowed hpr hl hneq, prime_boxAllowed hpr hv
          (ne_of_lt (by exact_mod_cast hpz.trans_le (hzmax.trans hv₁)))⟩
  have hmin (n : ℕ) (hn : n ∈ (Ioc N V).filter Nat.Prime) (m : ℕ) (hm : m ∈ J) :
      2 < n*m ∧ ∀ p ∈ Q ∪ P, p < n*m-2 := by
    have hn' := (mem_Ioc.mp (mem_filter.mp hn).1).1.le
    have hm' := (mem_Icc.mp (hJ hm)).1
    have hprod : (X:ℝ)/3 ≤ (n:ℝ)*m :=
      hNM.trans (by exact_mod_cast (Nat.mul_le_mul hn' hm'))
    have hh : (12:ℝ) ≤ X := by exact_mod_cast hX
    refine ⟨by exact_mod_cast (show (2:ℝ) < (n:ℝ)*m by linarith),?_⟩
    intro p hp
    have hb : (p:ℝ)+2 < (n:ℝ)*m := by linarith [(hcut p hp).2, hzX]
    have hb' : p+2 < n*m := by exact_mod_cast hb
    omega
  obtain ⟨lo,seed,hseed⟩ := hseed
  have hmain₀ := hmass hz₁ hzmin hR hZcube
  dsimp only at hmain₀
  have hW : 0 ≤ WPlus chenG D P :=
    (V_pos P).le.trans (ChenTriangle.signed_main_bounds _ P _ (fun p hp => (hP p hp).1.one_le)
      (fun p _ => ⟨(chenG_range p).1,(chenG_range p).2.le⟩)).1
  have hzLog : θ*log (X:ℝ)/3 ≤ log z := by
    have hh := Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hd₀
    rw [Real.log_rpow hx0] at hh
    rw [hzlog]
    linarith
  have hbound : ((1+e)*(2/3+e))*3/θ ≤ 2/θ+η := by
    have hθp : 0 < θ := by linarith
    rw [show 2/θ+η = (2+η*θ)/θ by field_simp]
    apply (div_le_div_iff_of_pos_right hθp).mpr
    have he2 : e^2 ≤ e := by nlinarith [mul_nonneg he.le (sub_nonneg.mpr he₁)]
    have hh := mul_le_mul_of_nonneg_left hθ₀ hη.le
    nlinarith
  let W := (2/θ+η)*(2*twinConst)/log X
  have hmain : oddTotientMass U seed * WPlus chenG D P ≤ W := by
    have hm := hseed.mass.2.1
    have hc : 0 < 2*twinConst := by positivity [twinConst_pos]
    have hcz : 0 < θ*log (X:ℝ)/3 := by positivity [show 0 < θ by linarith]
    calc
      _ ≤ (sieveV chenG Q*(1+e))*WPlus chenG D P := mul_le_mul_of_nonneg_right hm hW
      _ = (1+e)*(sieveV chenG Q*WPlus chenG D P) := by ring
      _ ≤ (1+e)*((2/3+e)*(2*twinConst)/log z) :=
        mul_le_mul_of_nonneg_left hmain₀ (by positivity)
      _ ≤ (1+e)*((2/3+e)*(2*twinConst)/(θ*log (X:ℝ)/3)) := by
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (by positivity) hcz hzLog) (by positivity)
      _ = (((1+e)*(2/3+e))*3/θ)*((2*twinConst)/log X) := by ring
      _ ≤ W := by
        calc
          _ ≤ (2/θ+η)*((2*twinConst)/log X) := mul_le_mul_of_nonneg_right hbound
            (div_nonneg (mul_nonneg (by norm_num) twinConst_pos.le) hlog.le)
          _ = W := by unfold W; ring
  let err := C*X/(log X)^(A+H)
  have h := rectangle_from_leaf (X := X) (t := t)
    (by omega : 1 < X) ht ht' hd₁ hdX hd hU hpow (Real.rpow_pos_of_pos hx0 u) hsize
    (by dsimp [err]; positivity : 0 ≤ err) hP
    (fun p hp => (hcut p (mem_union_left _ hp)).1)
    ((ChenTriangle.small_large_disjoint X u z).mono Subset.rfl (filter_subset _ _))
    hmin hcop hseed.upperPrimes (fun d hd => (hseed.support d hd).2)
    (fun d => (hseed.bounded d).2) (fun n hn => (hseed.pointwise n hn).2)
    hmain (fun S f hf hdeg => hcost S f hf hdeg)
    (hcol ht ht' hn hn' hNM hNM' hNV hV hJ)
  have hErr : ((k+1:ℕ):ℝ)*(log (X:ℝ))^H*err = (k+1)*C*X/(log X)^A := by
    change ((k+1:ℕ):ℝ)*(log (X:ℝ))^H*(C*X/(log X)^(A+H)) = (k+1)*C*X/(log X)^A
    rw [pow_add (log (X:ℝ)) A H]
    push_cast
    field_simp [hlog.ne']
  rw [hErr] at h
  exact h

end Chen1715.Triple

end PartTripleUpper
