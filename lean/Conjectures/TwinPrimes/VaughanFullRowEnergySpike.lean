import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic

open Filter
open Finset
open scoped Classical

private theorem spikeAsymp (D : ℝ) (_hD : 0 < D) :
    ∃ p₀ : ℕ, 5 ≤ p₀ ∧ ∀ p ≥ p₀,
      let N : ℕ := 9*p^2
      let Q := ⌊(N : ℝ)^(4/5 : ℝ)⌋₊
      let σ := 1/Real.log (N : ℝ)
      p<Q ∧ 16≤Q ∧ 1/4≤(p : ℝ)^(-σ) ∧ (p : ℝ)^(-σ)≤1 ∧
        (p : ℝ)*D*(Q : ℝ)^(1/3 : ℝ)≤(Q : ℝ)/16 ∧
        Real.log (p : ℝ)≤Real.log (N : ℝ) := by
  have ht := (tendsto_rpow_atTop (y := (1/15:ℝ)) (by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨P, hP⟩ := eventually_atTop.1 (ht.eventually_ge_atTop (16*D))
  refine ⟨max 16 P, (by omega), ?_⟩
  intro p hp N Q σ
  have hp16 : 16 ≤ p := (le_max_left _ _).trans hp
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hp0 : 0 < (p : ℝ) := by linarith
  have hbig : 16*D ≤ (p : ℝ)^(1/15:ℝ) := hP p ((le_max_right _ _).trans hp)
  have hN : (N : ℝ) = 9*(p : ℝ)^2 := by simp [N]
  have hple : (p : ℝ) ≤ (N : ℝ) := by rw [hN]; nlinarith [sq_nonneg ((p:ℝ)-1)]
  have hlogN := Real.log_pos (hp1.trans_le hple)
  have hlog := Real.log_le_log hp0 hple
  have h9 : 2 ≤ (9:ℝ)^(4/5:ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤9)
      (by norm_num : (1/2:ℝ) ≤ 4/5)
    rw [← Real.sqrt_eq_rpow] at h
    norm_num at h
    linarith
  have hex : (N : ℝ)^(4/5:ℝ) = (9:ℝ)^(4/5:ℝ) * (p:ℝ)^(8/5:ℝ) := by
    rw [hN, Real.mul_rpow (by norm_num) (by positivity),
      ← Real.rpow_natCast (p:ℝ) 2, ← Real.rpow_mul hp0.le]
    norm_num
  have hppow : (p : ℝ) < (p : ℝ)^(8/5:ℝ) := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt hp1 (by norm_num : (1:ℝ)<8/5)
  have hQ : (p : ℝ)^(8/5:ℝ) ≤ (Q : ℝ) := by
    have hfloor := Nat.lt_floor_add_one ((N:ℝ)^(4/5:ℝ))
    change (N:ℝ)^(4/5:ℝ) < (Q:ℝ)+1 at hfloor
    rw [hex] at hfloor
    nlinarith only [hp1,hppow,hfloor,mul_le_mul_of_nonneg_right h9 (hp0.trans hppow).le]
  have hpQ : p < Q := by exact_mod_cast hppow.trans_le hQ
  refine ⟨hpQ, by omega, ?_, ?_, ?_, hlog⟩
  · have he : -1 ≤ Real.log (p:ℝ)*(-σ) := by
      have hu := (div_le_one hlogN).mpr hlog
      dsimp [σ]
      linarith only [show Real.log (p:ℝ) * -(1 / Real.log (N:ℝ)) =
        -(Real.log (p:ℝ)/Real.log (N:ℝ)) by ring, hu]
    rw [Real.rpow_def_of_pos hp0]
    refine le_trans ?_ (Real.exp_le_exp.mpr he)
    rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (by norm_num) (Real.exp_pos _)]
    linarith [Real.exp_one_lt_three]
  · apply Real.rpow_le_one_of_one_le_of_nonpos hp1.le
    exact neg_nonpos.mpr (one_div_nonneg.mpr hlogN.le)
  · have hexp : (p:ℝ) * (p:ℝ)^(1/15:ℝ) ≤ (Q:ℝ)^(2/3:ℝ) := by
      calc
        _ = (p:ℝ)^(1 + 1/15 : ℝ) := by rw [Real.rpow_add hp0, Real.rpow_one]
        _ = ((p:ℝ)^(8/5:ℝ))^(2/3:ℝ) := by rw [← Real.rpow_mul hp0.le]; norm_num
        _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hp0.le _) hQ (by norm_num)
    have hmul := (mul_le_mul_of_nonneg_left hbig hp0.le).trans hexp
    have hQ0 : 0 < (Q:ℝ) := hp0.trans (by exact_mod_cast hpQ)
    have hv := mul_le_mul_of_nonneg_right hmul (Real.rpow_pos_of_pos hQ0 (1/3:ℝ)).le
    rw [← Real.rpow_add hQ0, show (2/3+1/3:ℝ)=1 by norm_num, Real.rpow_one] at hv
    linarith only [hv]

private lemma spikeTotientPower {n : ℕ} (hn : 0 < n) : n^2 ≤ 8*n.totient^3 := by
  let e (p : ℕ) := (if p = 2 then 4 else 1) * (if p = 3 then 2 else 1)
  have hloc {p : ℕ} (hp : p.Prime) : p^2 ≤ e p * (p-1)^3 := by
    obtain h2 | h2 := eq_or_ne p 2
    · subst p; decide
    obtain h3 | h3 := eq_or_ne p 3
    · subst p; decide
    obtain ⟨d, hd⟩ : ∃ d, p = 4+d := ⟨p-4, by have := hp.two_le; omega⟩
    simp only [e, ite_eq_right h2, ite_eq_right h3, one_mul]
    rw [hd, show 4+d-1 = 3+d by omega]
    nlinarith
  have hprodE : (∏ p ∈ n.primeFactors, e p) ≤ 8 := by
    simp only [e, prod_mul_distrib, prod_ite_eq']
    split_ifs <;> norm_num
  have hloc' (p : ℕ) (hp : p ∈ n.primeFactors) :
      (p ^ n.factorization p)^2 ≤ e p * (p^(n.factorization p-1)*(p-1))^3 := by
    have hprime := Nat.prime_of_mem_primeFactors hp
    obtain ⟨j, hj⟩ : ∃ j, n.factorization p = j+1 := by
      have hne : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
      exact ⟨n.factorization p - 1, by omega⟩
    rw [hj, Nat.add_sub_cancel, pow_succ p j, mul_pow, mul_pow]
    calc
      _ ≤ (p^j)^3 * (e p * (p-1)^3) := Nat.mul_le_mul
        (Nat.pow_le_pow_right (Nat.pow_pos hprime.pos) (by decide : 2 ≤ 3)) (hloc hprime)
      _ = _ := by ring
  have hmain := Finset.prod_le_prod hloc'
  rw [Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_pow] at hmain
  have hN : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n :=
    Nat.prod_factorization_pow_eq_self hn.ne'
  have hT : n.totient = ∏ p ∈ n.primeFactors, p ^ (n.factorization p-1) * (p-1) :=
    Nat.totient_eq_prod_factorization hn.ne'
  rw [hN, ← hT] at hmain
  calc
    _ ≤ _ := hmain
    _ ≤ _ := Nat.mul_le_mul_right _ hprodE

private theorem spikeTotientSum {Q : ℕ} (hQ : 1 ≤ Q) :
    (∑ q ∈ Finset.Ioc Q (2*Q), (1:ℝ)/(q.totient:ℝ)) ≤ 2*(Q:ℝ)^(1/3:ℝ) := by
  have hQpos : (0:ℝ) < Q := by exact_mod_cast hQ
  have hterm (q : ℕ) (hq : q ∈ Ioc Q (2*Q)) :
      (1:ℝ)/(q.totient:ℝ) ≤ 2 / ((Q:ℝ)^(2/3:ℝ)) := by
    have hqq := (mem_Ioc.mp hq).1
    have hpos : 0 < q := by omega
    have ht : (0:ℝ) < q.totient := by exact_mod_cast (Nat.totient_pos.mpr hpos)
    have hpower : (q:ℝ)^2 ≤ 8*(q.totient:ℝ)^3 := by exact_mod_cast spikeTotientPower hpos
    have hQq : (Q:ℝ) ≤ q := by exact_mod_cast hqq.le
    have hr : ((Q:ℝ)^(2/3:ℝ))^3 = (Q:ℝ)^2 := by
      rw [← Real.rpow_mul_natCast hQpos.le]
      norm_num
    have hcube : (Q:ℝ)^(2/3:ℝ) ≤ 2*q.totient := by
      apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
      rw [hr]
      calc
        _ ≤ (q:ℝ)^2 := by gcongr
        _ ≤ _ := by nlinarith only [hpower]
    apply (div_le_div_iff₀ ht (Real.rpow_pos_of_pos hQpos _)).mpr
    simpa using hcube
  calc
    _ ≤ ∑ _q ∈ Ioc Q (2*Q), (2:ℝ) / ((Q:ℝ)^(2/3:ℝ)) := sum_le_sum hterm
    _ = (Q:ℝ) * (2 / ((Q:ℝ)^(2/3:ℝ))) := by simp [show 2*Q-Q=Q by omega]
    _ = _ := by
      have hp := Real.rpow_pos_of_pos hQpos (2/3:ℝ)
      field_simp [hp.ne']
      rw [← Real.rpow_add hQpos]
      norm_num

private theorem spikeModsCard {p Q : ℕ} (hp5 : 5 ≤ p) :
    let mods := (Finset.Ioc Q (2*Q)).filter (fun q => ¬p ∣ q)
    Q ≤ 2*mods.card ∧ mods.card ≤ Q := by
  classical
  intro mods
  let J := Finset.Ioc Q (2*Q)
  let bad := J.filter (fun q => p ∣ q)
  have hJ : J.card = Q := by simp [J]; omega
  have hcount : bad.card + mods.card = Q := by
    change (J.filter _).card + (J.filter _).card = Q
    rw [Finset.card_filter_add_card_filter_not, hJ]
  have hsub : bad ⊆ (Finset.range ((2*Q).succ)).filter (fun q => q ≠ 0 ∧ p ∣ q) := by
    intro q hq
    obtain ⟨hq,hd⟩ := Finset.mem_filter.mp hq
    obtain ⟨hlo,hhi⟩ := Finset.mem_Ioc.mp hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hd⟩
  have hbad := (Finset.card_le_card hsub).trans_eq (Nat.card_multiples' (2*Q) p)
  have hm := (Nat.mul_le_mul_right p hbad).trans (Nat.div_mul_le_self (2*Q) p)
  have ht := Nat.mul_le_mul_left bad.card hp5
  omega

private theorem spikeRow {p Q : ℕ} {σ : ℝ} (hp5 : 5 ≤ p) (hp : p.Prime) (hQ : p < Q) (hσ : 0 ≤ σ) :
    let I := Finset.Ioc (p-1) (2*p-2)
    let mods := (Finset.Ioc Q (2*Q)).filter (fun q => ¬p ∣ q)
    let W := fun r : ℕ => ∑ m ∈ I, (ArithmeticFunction.moebius m : ℝ)*(m : ℝ)^(-σ)*
        ∑ q ∈ mods, ((if (m*r) % q = (p^2) % q then (1 : ℝ) else 0) -
                     (if (m*r).Coprime q then (1 : ℝ)/q.totient else 0))
    |W p + (p:ℝ)^(-σ)*(mods.card:ℝ)| ≤ (p:ℝ)*∑ q ∈ Finset.Ioc Q (2*Q), 1/(q.totient:ℝ) := by
  classical
  intro I mods W
  let w (m : ℕ) := (ArithmeticFunction.moebius m : ℝ)*(m:ℝ)^(-σ)
  let C (m : ℕ) := ∑ q ∈ mods, if (m*p).Coprime q then (1:ℝ)/q.totient else 0
  let S := ∑ q ∈ Finset.Ioc Q (2*Q), 1/(q.totient:ℝ)
  have hI : p ∈ I := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  have hhit {m q : ℕ} (hm : m ∈ I) (hq : q ∈ mods) : (m*p) % q = (p^2) % q ↔ m=p := by
    obtain ⟨hm1,hm2⟩ := Finset.mem_Ioc.mp hm
    obtain ⟨hq1,hn⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq2,_⟩ := Finset.mem_Ioc.mp hq1
    constructor
    · intro he
      have hcon : m*p ≡ p*p [MOD q] := by simpa only [Nat.ModEq, pow_two] using he
      apply (Nat.ModEq.cancel_right_of_coprime ((hp.coprime_iff_not_dvd.mpr hn).symm) hcon).eq_of_abs_lt
      rw [abs_lt]
      omega
    · rintro rfl
      rw [pow_two]
  have hmain : (∑ m ∈ I, w m * ∑ q ∈ mods, if (m*p) % q = (p^2) % q then (1:ℝ) else 0)
      = -(p:ℝ)^(-σ)*(mods.card:ℝ) := by
    rw [Finset.sum_eq_single p]
    · simp [pow_two, w, ArithmeticFunction.moebius_apply_prime hp]
    · intro m hm hne
      have : (∑ q ∈ mods, if (m*p) % q = (p^2) % q then (1:ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun q hq => ite_eq_right (fun h => hne ((hhit hm hq).mp h))
      rw [this, mul_zero]
    · simp [hI]
  have hsplt : W p = -(p:ℝ)^(-σ)*(mods.card:ℝ) - ∑ m ∈ I, w m*C m := by
    dsimp only [W, C, w] at *
    simp only [Finset.sum_sub_distrib, mul_sub, hmain]
  have hnon : 0 ≤ S := Finset.sum_nonneg (fun _ _ => by positivity)
  have hCb (m : ℕ) : 0 ≤ C m ∧ C m ≤ S := by
    constructor
    · exact Finset.sum_nonneg (fun _ _ => by split <;> positivity)
    · calc
        C m ≤ ∑ q ∈ mods, 1/(q.totient:ℝ) := Finset.sum_le_sum (fun _ _ => by split; exact le_rfl; positivity)
        _ ≤ S := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
  rw [hsplt, show -(p:ℝ)^(-σ)*(mods.card:ℝ) - (∑ m ∈ I, w m*C m) + (p:ℝ)^(-σ)*(mods.card:ℝ) = -(∑ m ∈ I, w m*C m) by ring, abs_neg]
  calc
    _ ≤ ∑ m ∈ I, |w m*C m| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ I, S := by
      apply Finset.sum_le_sum
      intro m hm
      have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by have := (Finset.mem_Ioc.mp hm).1; omega)
      have hmu : |(ArithmeticFunction.moebius m : ℝ)| ≤ 1 := by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := m))
      have hw : |w m| ≤ 1 := by
        dsimp only [w]
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
        exact (mul_le_mul hmu (Real.rpow_le_one_of_one_le_of_nonpos hm' (neg_nonpos.mpr hσ))
          (Real.rpow_nonneg (Nat.cast_nonneg _) _) zero_le_one).trans_eq (one_mul 1)
      rw [abs_mul, abs_of_nonneg (hCb m).1]
      exact (mul_le_of_le_one_left (hCb m).1 hw).trans (hCb m).2
    _ ≤ (p:ℝ)*S := by
      rw [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hnon
      exact_mod_cast (show I.card ≤ p by dsimp [I]; rw [Nat.card_Ioc]; omega)

private theorem spikeNumeric {W a m Q : ℝ} (hQ : 0 ≤ Q)
    (ha : 1/4 ≤ a) (ha' : a ≤ 1) (hm : Q ≤ 2*m) (hm' : m ≤ Q)
    (he : |W + a*m| ≤ Q/16) : Q/16 ≤ |W| ∧ |W| ≤ 2*Q := by
  have hm0 : 0 ≤ m := by linarith
  have hb := (abs_le.mp he)
  have hl := mul_le_mul_of_nonneg_right ha hm0
  have hu := mul_le_mul_of_nonneg_right ha' hm0
  constructor
  · linarith [neg_le_abs W]
  · exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem Conjectures.TwinPrimes.VaughanFullRowEnergySpike : (by
  classical
  exact
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∃ p₀ : ℕ, 5≤p₀ ∧ ∀ p≥p₀, p.Prime →
        let N : ℕ := 9*p^2
        let Q := ⌊(N : ℝ)^(4/5 : ℝ)⌋₊
        let σ := 1/Real.log (N : ℝ)
        let I := Finset.Ioc (p-1) (2*p-2)
        let mods := (Finset.Ioc Q (2*Q)).filter (fun q => ¬p ∣ q)
        let W := fun r : ℕ => ∑ m ∈ I, (ArithmeticFunction.moebius m : ℝ)*(m : ℝ)^(-σ)*
          ∑ q ∈ mods, ((if (m*r) % q = (p^2) % q then (1 : ℝ) else 0) -
                       (if (m*r).Coprime q then (1 : ℝ)/q.totient else 0))
        c*(Q : ℝ) ≤ |W p| ∧ (c*(Q : ℝ))^2 ≤ ∑ r ∈ I, (W r)^2 ∧
          |Real.log (p : ℝ)*(p : ℝ)^(-σ)*W p| ≤ C*(Q : ℝ)*Real.log (N : ℝ)) := by
  classical
  obtain ⟨p₀, hp₀, hasymp⟩ := spikeAsymp 2 (by norm_num)
  refine ⟨1/16, 2, by norm_num, by norm_num, p₀, hp₀, ?_⟩
  intro p hp hprime N Q σ I mods W
  have hp5 : 5 ≤ p := hp₀.trans hp
  obtain ⟨hpQ, hQ, ha, ha', hsmall, hlog⟩ := hasymp p hp
  have hpp : 0 < p := by omega
  have hn : 0 < N := by dsimp [N]; positivity
  have hσ : 0 ≤ σ := one_div_nonneg.mpr (Real.log_nonneg (by exact_mod_cast hn))
  have hrow : |W p + (p:ℝ)^(-σ)*(mods.card:ℝ)| ≤
      (p:ℝ)*∑ q ∈ Finset.Ioc Q (2*Q), 1/(q.totient:ℝ) := spikeRow hp5 hprime hpQ hσ
  have htail : |W p + (p:ℝ)^(-σ)*(mods.card:ℝ)| ≤ (Q:ℝ)/16 := by
    apply hrow.trans
    have h := mul_le_mul_of_nonneg_left (spikeTotientSum (Q := Q) ((by norm_num : 1 ≤ 16).trans hQ)) (Nat.cast_nonneg p : 0 ≤ (p:ℝ))
    exact h.trans (by simpa only [mul_assoc] using hsmall)
  obtain ⟨hm, hm'⟩ := spikeModsCard (Q := Q) hp5
  have hm₁ : (Q:ℝ) ≤ 2*(mods.card:ℝ) := by exact_mod_cast hm
  have hm₂ : (mods.card:ℝ) ≤ Q := by exact_mod_cast hm'
  obtain ⟨hl,hu⟩ := spikeNumeric (Nat.cast_nonneg Q) ha ha' hm₁ hm₂ htail
  have hl' : (1/16:ℝ)*(Q:ℝ) ≤ |W p| := by linarith
  refine ⟨hl', ?_, ?_⟩
  · have hmI : p ∈ I := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    calc
      _ ≤ |W p|^2 := pow_le_pow_left₀ (by positivity) hl' 2
      _ = (W p)^2 := sq_abs _
      _ ≤ _ := Finset.single_le_sum (f := fun r => (W r)^2) (fun r _ => sq_nonneg _) hmI
  · have hpLog : 0 ≤ Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))
    have ha₀ : 0 ≤ (p:ℝ)^(-σ) := by positivity
    rw [abs_mul, abs_mul, abs_of_nonneg hpLog, abs_of_nonneg ha₀]
    calc
      _ ≤ Real.log (N:ℝ)*(2*(Q:ℝ)) :=
        mul_le_mul ((mul_le_of_le_one_right hpLog ha').trans hlog) hu (abs_nonneg _) (hpLog.trans hlog)
      _ = _ := by ring
