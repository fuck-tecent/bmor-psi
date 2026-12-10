import Conjectures.Goldbach.BinaryShiftShortMixedEnergy
import Conjectures.Goldbach.KcTargetThm113Powers.Sources.Dyadic2kLitRiNarrowStripSieveRIBrunBlocks
import Conjectures.Goldbach.KcTargetThm113Powers.Sources.ChenProgressionsNThirtiethExceptionalModuli

open Finset Filter ErdosStraus.PrimeEstimates.Mertens
open Dyadic2k.RI.ErdosStraus.RoughEstimates

namespace GoldbachPreparation.TypeIBrun
noncomputable section
open scoped Classical

def primes (N a Z : ℕ) := (primesUpTo Z).filter (fun p => ¬ p ∣ a*N)
def divisor (s : Finset ℕ) := ∏ p ∈ s, p
def layer (P : Finset ℕ) (f : ℕ → ℝ) (j : ℕ) :=
  ∑ s ∈ P.powersetCard j, f (divisor s)
def trunc (P : Finset ℕ) (f : ℕ → ℝ) (R : ℕ) :=
  ∑ j ∈ range (R+1), layer P (fun e => (ArithmeticFunction.moebius e : ℝ)*f e) j

lemma coprime_rest {p : ℕ} {s : Finset ℕ} (hp : p.Prime) (hs : ∀ r ∈ s, Nat.Prime r)
    (h : p ∉ s) : p.Coprime (divisor s) :=
  Nat.Coprime.prod_right fun r hr => (Nat.coprime_primes hp (hs r hr)).mpr fun e => h (e ▸ hr)

theorem arithmetic {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) :
    0 < divisor s ∧ (divisor s).primeFactors = s ∧
    (ArithmeticFunction.moebius (divisor s) : ℝ) = (-1:ℝ)^s.card ∧
    (divisor s).totient = ∏ p ∈ s, (p-1) := by
  refine ⟨Finset.prod_pos (fun p hp => (hs p hp).pos),Nat.primeFactors_prod hs,?_⟩
  induction s using Finset.induction_on with
  | empty => simp [divisor]
  | @insert p s h ih =>
    have hp := hs p (Finset.mem_insert_self ..)
    have rest : ∀ r ∈ s, Nat.Prime r := fun r hr => hs r (Finset.mem_insert_of_mem hr)
    have hc := coprime_rest hp rest h
    rcases ih rest with ⟨hm,ht⟩
    simp only [divisor, Finset.prod_insert h] at *
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc,
        ArithmeticFunction.moebius_apply_prime hp,Int.cast_mul,Int.cast_neg,Int.cast_one,hm,
        Nat.totient_mul hc,Nat.totient_prime hp,ht,Finset.card_insert_of_notMem h,pow_succ]
    constructor <;> ring

lemma dvd_iff {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) (v : ℕ) :
    divisor s ∣ v ↔ ∀ p ∈ s, p ∣ v := by
  induction s using Finset.induction_on with
  | empty => simp [divisor]
  | @insert p s h ih =>
    have hp := hs p (Finset.mem_insert_self ..)
    have rest : ∀ r ∈ s, Nat.Prime r := fun r hr => hs r (Finset.mem_insert_of_mem hr)
    have hcop := coprime_rest hp rest h
    change (∏ r ∈ insert p s, r) ∣ v ↔ _
    rw [Finset.prod_insert h, Finset.forall_mem_insert]
    change p * divisor s ∣ v ↔ _
    rw [← ih rest]
    exact ⟨fun t => ⟨(dvd_mul_right ..).trans t,(dvd_mul_left ..).trans t⟩,
      fun t => hcop.mul_dvd_of_dvd_of_dvd t.1 t.2⟩

lemma trunc_eq {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    (w f : ℕ → ℝ) (h : ∀ s ⊆ P, f (divisor s) = ∏ p ∈ s, w p) (R : ℕ) :
    trunc P f R = truncation P w R := by
  unfold trunc truncation
  apply Finset.sum_congr rfl
  intro j _
  unfold layer elementary
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hs
  dsimp only
  rw [h s hsub,(arithmetic (fun p hp => hP p (hsub hp))).2.2.1,hcard]

lemma abs_bonferroni (P : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ 1) (R : ℕ) :
    |truncation P w R - ∏ p ∈ P, (1-w p)| ≤ elementary P w (R+1) := by
  have hb := bonferroni P w hw R
  simpa only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] using
    (show |(-1:ℝ)^R * (truncation P w R - ∏ p ∈ P, (1-w p))| ≤ _ by
      rw [abs_of_nonneg hb.1]; exact hb.2)

def hit (v p : ℕ) : ℝ := if p ∣ v then 1 else 0
def avoid (P : Finset ℕ) (v : ℕ) : ℝ := if ∀ p ∈ P, ¬p ∣ v then 1 else 0

lemma hit_prod {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) (v : ℕ) :
    hit v (divisor s) = ∏ p ∈ s, hit v p := by
  unfold hit
  by_cases hb : ∀ p ∈ s, p ∣ v
  · rw [ite_eq_left ((dvd_iff hs _).mpr hb)]
    exact (Finset.prod_eq_one (fun p hp => ite_eq_left (hb p hp))).symm
  · rw [ite_eq_right (fun hd => hb ((dvd_iff hs _).mp hd))]; symm
    push Not at hb
    obtain ⟨p,hp,hn⟩ := hb
    exact Finset.prod_eq_zero hp (ite_eq_right hn)

/-- Pointwise Brun remainder as the first omitted divisor layer, with the actual
Möbius coefficient at every retained divisor. -/
theorem brun_indicator {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) (v R : ℕ) :
    |trunc P (hit v) R - avoid P v| ≤ layer P (hit v) (R+1) := by
  have hprod (s : Finset ℕ) (hs : s ⊆ P) := hit_prod (fun p hp => hP p (hs hp)) v
  rw [trunc_eq hP _ _ hprod]
  have hmain : (∏ p ∈ P, (1-hit v p)) = avoid P v := by
    unfold hit avoid
    split_ifs with h
    · exact Finset.prod_eq_one fun p hp => by rw [ite_eq_right (h p hp)]; ring
    · push Not at h
      obtain ⟨p,hp,hd⟩ := h
      exact Finset.prod_eq_zero hp (by simp [hd])
  rw [← hmain]
  apply (abs_bonferroni _ _ (fun p _ => by unfold hit; split <;> norm_num) _).trans_eq
  exact Finset.sum_congr rfl fun s hs => (hprod s (Finset.mem_powersetCard.mp hs).1).symm

def kernel (e : ℕ) : ℝ := 1 / (e.totient:ℝ)
def density (p : ℕ) : ℝ := 1 / ((p:ℝ)-1)

lemma kernel_prod {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) :
    kernel (divisor s) = ∏ p ∈ s, density p := by
  rw [kernel,(arithmetic hs).2.2.2,Nat.cast_prod,one_div,← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl (fun p hp => ?_)
  rw [Nat.cast_sub (hs p hp).one_le, Nat.cast_one, density, one_div]

/-- The local principal progression term, after Brun truncation, is precisely
the Euler factor product up to its first omitted elementary symmetric sum. -/
theorem local_kernel {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) (R : ℕ) :
    |trunc P kernel R - ∏ p ∈ P, (1-density p)| ≤ elementary P density (R+1) := by
  rw [trunc_eq hP _ _ (fun s hs => kernel_prod (fun p hp => hP p (hs hp)))]
  apply abs_bonferroni
  intro p hp
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
  unfold density
  exact ⟨div_nonneg zero_le_one (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩

def Rough (Z n : ℕ) := ∀ p : ℕ, p.Prime → p ≤ Z → ¬ p ∣ n

theorem avoid_is_rough {N a q h g Z : ℕ} (hs : N = h*g + a*q) (hq : q.Prime)
    (hqZ : Z < q) (ha : a.Coprime N) (hh : Rough Z h) :
    avoid (primes N a Z) (h*g) = (if Rough Z g then 1 else 0) := by
  have iff : (∀ p ∈ primes N a Z, ¬ p ∣ h*g) ↔ Rough Z g := by
    constructor
    · intro hall p hp hZ hpg
      have hv := dvd_mul_of_dvd_right hpg h
      have nh : ¬ p ∣ a*N := by
        intro hbad
        have both : ¬ (p ∣ a ∧ p ∣ N) := fun h => (Nat.Prime.not_coprime_iff_dvd.mpr
          ⟨p,hp,h.1,h.2⟩) ha
        rcases hp.dvd_mul.mp hbad with hpa | hpn
        · exact both ⟨hpa,hs ▸ dvd_add hv (dvd_mul_of_dvd_left hpa q)⟩
        · have hd : p ∣ a*q := (Nat.dvd_add_iff_right hv).mpr (hs ▸ hpn)
          rcases hp.dvd_mul.mp hd with h1 | h2
          · exact both ⟨h1,hpn⟩
          · have := (Nat.prime_dvd_prime_iff_eq hp hq).mp h2
            omega
      exact hall p (Finset.mem_filter.mpr ⟨mem_primesUpTo.mpr ⟨hp,hZ⟩,nh⟩) hv
    · intro hr p hP hd
      have hp := mem_primesUpTo.mp (Finset.mem_filter.mp hP).1
      exact (hp.1.dvd_mul.mp hd).elim (hh p hp.1 hp.2) (hr p hp.1 hp.2)
  simp only [avoid,iff]

theorem truncated_rough {N a q h g Z : ℕ} (hs : N = h*g + a*q) (hq : q.Prime)
    (hqZ : Z < q) (ha : a.Coprime N) (hh : Rough Z h) (R : ℕ) :
    |trunc (primes N a Z) (hit (h*g)) R - (if Rough Z g then (1:ℝ) else 0)| ≤
      layer (primes N a Z) (hit (h*g)) (R+1) := by
  rw [← avoid_is_rough hs hq hqZ ha hh]
  exact brun_indicator (fun p hp => (mem_primesUpTo.mp (Finset.mem_filter.mp hp).1).1) _ _

/-- Every subset index has a distinct squarefree divisor with exactly these
prime factors. Its product with h is a reduced progression modulus. -/
theorem divisor_support {N a Z h : ℕ} {s : Finset ℕ} (hS : s ⊆ primes N a Z)
    (hr : Rough Z h) (ha : h.Coprime a) (hN : h.Coprime N) :
    0 < divisor s ∧ (divisor s).primeFactors = s ∧ (h*divisor s).Coprime a ∧
      (h*divisor s).Coprime N ∧ h.Coprime (divisor s) ∧ divisor s ≤ Z^s.card := by
  have hp (p) (hs : p ∈ s) := mem_primesUpTo.mp (Finset.mem_filter.mp (hS hs)).1
  have hpn (p) (hs : p ∈ s) := (Finset.mem_filter.mp (hS hs)).2
  have har := arithmetic (fun p hs => (hp p hs).1)
  refine ⟨har.1,har.2.1,ha.mul_left ?_,hN.mul_left ?_,Nat.Coprime.prod_right ?_,?_⟩
  · exact Nat.Coprime.prod_left fun p hs => (hp p hs).1.coprime_iff_not_dvd.mpr fun hd =>
      hpn p hs (dvd_mul_of_dvd_left hd N)
  · exact Nat.Coprime.prod_left fun p hs => (hp p hs).1.coprime_iff_not_dvd.mpr fun hd =>
      hpn p hs (dvd_mul_of_dvd_right hd a)
  · exact fun p hs => ((hp p hs).1.coprime_iff_not_dvd.mpr (hr p (hp p hs).1 (hp p hs).2)).symm
  · simpa only [divisor,Finset.prod_const] using Finset.prod_le_prod (fun p hs => (hp p hs).2)

lemma density_sum {P : Finset ℕ} {Z : ℕ} (hP : P ⊆ primesUpTo Z) :
    ∑ p ∈ P, density p ≤ 2 * primeReciprocalSum Z := by
  calc _ ≤ ∑ p ∈ P, 2*(1/(p:ℝ)) := by
          apply Finset.sum_le_sum
          intro p hp
          have h2 : (2:ℝ) ≤ p := by exact_mod_cast (mem_primesUpTo.mp (hP hp)).1.two_le
          unfold density
          rw [mul_one_div,div_le_div_iff₀ (by linarith) (by linarith)]
          linarith
       _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hP
            (by intros; positivity)) (by norm_num)

theorem eventually_density (ζ : ℝ) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) :
    ∀ᶠ L : ℝ in atTop, ∀ N a : ℕ,
      ∑ p ∈ primes N a ⌊Real.exp (L^ζ)⌋₊, density p ≤ 4*Real.log L := by
  obtain ⟨B,hB,hm⟩ := mertensSecond
  filter_upwards [eventually_ge_atTop (2:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (mertensSecondConstant+B)] with L hL hC N a
  have lp : 0 < L := by linarith
  have t1 : 1 ≤ L^ζ := Real.one_le_rpow (by linarith) hζ.le
  have x2 : 2 ≤ Real.exp (L^ζ) := by linarith [Real.add_one_le_exp (L^ζ)]
  have h := (abs_le.mp (hm _ x2)).2
  rw [Real.log_exp,Real.log_rpow lp] at h
  have hh := density_sum (Finset.filter_subset (fun p => ¬p ∣ a*N) (primesUpTo ⌊Real.exp (L^ζ)⌋₊))
  have hdiv := div_le_self hB.le t1
  have hl := Real.log_nonneg (by linarith : 1 ≤ L)
  apply hh.trans
  nlinarith [mul_le_mul_of_nonneg_right hζ1 hl]

def depth (C L : ℝ) := ⌈C*Real.log L⌉₊

theorem eventually_divisor_cutoff (C ζ : ℝ) (hC : 0 ≤ C) (hζ : ζ < 1) :
    ∀ᶠ L : ℝ in atTop, ∀ N a : ℕ, ∀ s ⊆ primes N a ⌊Real.exp (L^ζ)⌋₊,
      s.card ≤ depth C L + 1 → (divisor s:ℝ) ≤ Real.exp (L/50) := by
  have low := (isLittleO_log_rpow_atTop (sub_pos.mpr hζ)).bound
    (by positivity : 0 < 1/(50*(C+2)))
  filter_upwards [low,eventually_ge_atTop (2:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with L hB hL hlog N a s hs hcard
  have lp : 0 < L := by linarith
  have hl : 0 ≤ Real.log L := by linarith
  simp only [Real.norm_eq_abs,abs_of_nonneg hl,abs_of_pos (Real.rpow_pos_of_pos lp _)] at hB
  have hd : (s.card:ℝ) ≤ (C+2)*Real.log L := by
    have hc : (s.card:ℝ) ≤ (depth C L:ℝ)+1 := by exact_mod_cast hcard
    have hc' := Nat.ceil_lt_add_one (mul_nonneg hC hl)
    change (⌈C*Real.log L⌉₊:ℝ)+1 ≥ (s.card:ℝ) at hc
    linarith
  have hsmall : (C+2)*Real.log L ≤ L^(1-ζ)/50 := by
    have hh : Real.log L ≤ L^(1-ζ)/(50*(C+2)) := by
      simpa only [one_div,div_eq_mul_inv,one_mul,mul_comm] using hB
    have hb := (le_div_iff₀ (show 0 < 50*(C+2) by positivity)).mp hh
    nlinarith
  have hpow : L^ζ * L^(1-ζ) = L := by rw [← Real.rpow_add lp]; simp
  calc (divisor s:ℝ) = ∏ p ∈ s, (p:ℝ) := by simp [divisor]
       _ ≤ ∏ _p ∈ s, Real.exp (L^ζ) := by
         apply Finset.prod_le_prod₀ (by intros; positivity)
         intro p hp
         have hu := (mem_primesUpTo.mp (Finset.mem_filter.mp (hs hp)).1).2
         exact (show (p:ℝ) ≤ ⌊Real.exp (L^ζ)⌋₊ by exact_mod_cast hu).trans
           (Nat.floor_le (Real.exp_pos _).le)
       _ = Real.exp (s.card * L^ζ) := by rw [Finset.prod_const, Real.exp_nat_mul]
       _ ≤ Real.exp (L/50) := by
         apply Real.exp_le_exp.mpr
         calc _ ≤ (L^(1-ζ)/50)*L^ζ := mul_le_mul_of_nonneg_right (hd.trans hsmall) (by positivity)
              _ = _ := by linarith only [hpow]

lemma exponential_tail {P : Finset ℕ} {w : ℕ → ℝ} (hw : ∀ p ∈ P, 0 ≤ w p) (r : ℕ) :
    elementary P w r ≤ Real.exp (2 * (∑ p ∈ P, w p) - r * Real.log 2) := by
  let H := ∑ p ∈ P, w p
  have hH : 0 ≤ H := Finset.sum_nonneg hw
  apply (elementary_le_sum_pow_div_factorial P w hw r).trans
  change H^r / _ ≤ Real.exp (2*H - r*Real.log 2)
  rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<2),le_div_iff₀ (by positivity)]
  have hb := Real.pow_div_factorial_le_exp (2*H) (by positivity) r
  rwa [mul_pow, mul_div_assoc, mul_comm] at hb

/-- Uniformly in a and N, the first omitted intersection layer and the local
principal density polynomial differ from their respective targets by log-power
savings, with the paper's rank and with all moduli e on the required scale. -/
theorem effective_brun (A ζ : ℝ) (hA : 0 < A) (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop, ∀ N a : ℕ,
      let P := primes N a ⌊Real.exp (L^ζ)⌋₊
      let R := depth C L
      |trunc P kernel R - ∏ p ∈ P, (1-density p)| ≤ L^(-A) ∧
      layer P (fun e => 1/(e:ℝ)) (R+1) ≤ L^(-A) ∧
      ∀ s ⊆ P, s.card ≤ R+1 → (divisor s:ℝ) ≤ Real.exp (L/50) := by
  let C := (A+8)/Real.log 2
  have log2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_density ζ hζ hζ1.le,eventually_divisor_cutoff C ζ hC.le hζ1,
    eventually_ge_atTop (2:ℝ)] with L hD hS hL N a
  dsimp only
  let P := primes N a ⌊Real.exp (L^ζ)⌋₊
  let R := depth C L
  have hp (p) (hs : p ∈ P) := (mem_primesUpTo.mp (Finset.mem_filter.mp hs).1).1
  have pos (p) (hs : p ∈ P) : 0 ≤ density p := div_nonneg zero_le_one (by
    have : (2:ℝ) ≤ p := by exact_mod_cast (hp p hs).two_le
    linarith)
  have tail : elementary P density (R+1) ≤ L^(-A) := by
    apply (exponential_tail pos _).trans
    rw [Real.rpow_def_of_pos (by linarith : 0 < L)]
    apply Real.exp_le_exp.mpr
    have hx : C*Real.log L ≤ R := Nat.le_ceil _
    have hh := mul_le_mul_of_nonneg_right hx log2.le
    have eqn : C * Real.log L * Real.log 2 = (A+8)*Real.log L := by
      dsimp [C]; field_simp
    rw [eqn] at hh
    have hd := hD N a
    change ∑ p ∈ P, density p ≤ _ at hd
    push_cast
    linarith
  refine ⟨(local_kernel hp R).trans tail,?_,hS N a⟩
  apply le_trans _ tail
  apply Finset.sum_le_sum
  intro s hs
  change 1 / ((∏ p ∈ s, p:ℕ):ℝ) ≤ ∏ p ∈ s, density p
  rw [Nat.cast_prod,one_div,← Finset.prod_inv_distrib]
  refine Finset.prod_le_prod₀ (by intros; positivity) ?_
  intro p hps
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast (hp p ((Finset.mem_powersetCard.mp hs).1 hps)).two_le
  rw [← one_div,density]
  exact div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith)

/-- Elementary counting in a *single* reduced multiplier progression, including
the integer-endpoint +1 term. Subtraction is only used on its proper domain. -/
lemma progression_card {N a m X : ℕ} (T : Finset ℕ) (hc : m.Coprime a)
    (hT : ∀ q ∈ T, q ≤ X ∧ a*q ≤ N ∧ m ∣ N-a*q) :
    (T.card:ℝ) ≤ (X:ℝ)/m + 1 := by
  have hin : T.card ≤ X/m+1 := by
    apply (Finset.card_le_card_of_injOn (s := T) (t := Finset.range (X/m+1)) (fun q => q/m)
      (fun q hq => Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hT q hq).1))) ?_).trans_eq
      (Finset.card_range _)
    intro q hq r hr eq
    change q/m = r/m at eq
    have hq' := (Nat.modEq_iff_dvd' (hT q hq).2.1).mpr (hT q hq).2.2
    have hr' := (Nat.modEq_iff_dvd' (hT r hr).2.1).mpr (hT r hr).2.2
    have same : Nat.mod q m = Nat.mod r m := Nat.ModEq.cancel_left_of_coprime hc (hq'.trans hr'.symm)
    calc q = (Nat.mod q m)+m*(q/m) := (Nat.mod_add_div ..).symm
         _ = (Nat.mod r m)+m*(r/m) := by rw [same,eq]
         _ = r := Nat.mod_add_div ..
  have hcast : (T.card:ℝ) ≤ ((X/m:ℕ):ℝ)+1 := by exact_mod_cast hin
  exact hcast.trans (add_le_add_left (Nat.cast_div_le : ((X/m:ℕ):ℝ) ≤ (X:ℝ)/m) _)

lemma layer_card_le {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) (j E : ℕ)
    (hE : ∀ s ∈ P.powersetCard j, divisor s ≤ E) : (P.powersetCard j).card ≤ E := by
  apply (Finset.card_le_card_of_injOn (s := P.powersetCard j) (t := Icc 1 E) divisor ?_ ?_).trans_eq
    (by simp)
  · intro s hs
    exact Finset.mem_Icc.mpr ⟨(arithmetic (fun p hp => hP p ((Finset.mem_powersetCard.mp hs).1 hp))).1,hE s hs⟩
  · intro s hs t ht eq
    have a := (arithmetic (fun p hp => hP p ((Finset.mem_powersetCard.mp hs).1 hp))).2.1
    have b := (arithmetic (fun p hp => hP p ((Finset.mem_powersetCard.mp ht).1 hp))).2.1
    exact a.symm.trans ((congrArg Nat.primeFactors eq).trans b)

theorem omitted_progressions {N a Z h X E j : ℕ} (Q : Finset ℕ)
    (hr : Rough Z h) (hc : h.Coprime a) (hcN : h.Coprime N)
    (hQ : ∀ q ∈ Q, q ≤ X ∧ a*q ≤ N ∧ h ∣ N-a*q)
    (hE : ∀ s ∈ (primes N a Z).powersetCard j, divisor s ≤ E) :
    ∑ q ∈ Q, layer (primes N a Z) (hit (N-a*q)) j ≤
      ((X:ℝ)/h) * layer (primes N a Z) (fun e => 1/(e:ℝ)) j + E := by
  let P := primes N a Z
  let S := P.powersetCard j
  have hp (p) (hs : p ∈ P) := (mem_primesUpTo.mp (Finset.mem_filter.mp hs).1).1
  unfold layer
  rw [Finset.sum_comm]
  change (∑ s ∈ S, ∑ q ∈ Q, hit (N-a*q) (divisor s)) ≤ _
  calc _ ≤ ∑ s ∈ S, (((X:ℝ)/h)*(1/(divisor s:ℝ)) + 1) := by
          apply Finset.sum_le_sum
          intro s hs
          let T := Q.filter (fun q => divisor s ∣ N-a*q)
          have data := divisor_support (Finset.mem_powersetCard.mp hs).1 hr hc hcN
          have hb := progression_card (N := N) (X := X) T data.2.2.1 (fun q hq => by
            obtain ⟨hqQ,he⟩ := Finset.mem_filter.mp hq
            obtain ⟨h1,h2,hh⟩ := hQ q hqQ
            exact ⟨h1,h2,data.2.2.2.2.1.mul_dvd_of_dvd_of_dvd hh he⟩)
          rw [Nat.cast_mul] at hb
          have id : (∑ q ∈ Q, hit (N-a*q) (divisor s)) = T.card := by
            simp [T,hit,Finset.sum_boole]
          rw [id]
          convert hb using 1; ring
       _ ≤ _ := by
         rw [Finset.sum_add_distrib, ← Finset.mul_sum]
         simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
         exact add_le_add le_rfl (show (S.card:ℝ) ≤ E by exact_mod_cast layer_card_le hp j E hE)

/-- Sum of the actual per-prime Brun errors, uniformly over arbitrary
nonnegative or signed bounded weights and restricted prime intervals.
Harmonic averaging over the original Type I moduli keeps the +1 contribution. -/
theorem rough_replacement {N a Z X H E R : ℕ} (hH : 1 ≤ H)
    (U : Finset ℕ) (Q : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) (W δ : ℝ)
    (hw : 0 ≤ W) (hU : U ⊆ Icc 1 H)
    (hh : ∀ h ∈ U, Rough Z h ∧ h.Coprime a ∧ h.Coprime N)
    (hq : ∀ h ∈ U, ∀ q ∈ Q h, q ≤ X ∧ a*q ≤ N ∧ h ∣ N-a*q ∧ |w h q| ≤ W)
    (hE : ∀ s ∈ (primes N a Z).powersetCard (R+1), divisor s ≤ E)
    (hδ : layer (primes N a Z) (fun e => 1/(e:ℝ)) (R+1) ≤ δ) :
    ∑ h ∈ U, |∑ q ∈ Q h, w h q * (trunc (primes N a Z) (hit (N-a*q)) R -
      avoid (primes N a Z) (N-a*q))| ≤ W*((X:ℝ)*δ*(1+Real.log H) + (H:ℝ)*E) := by
  let P := primes N a Z
  have hδ0 : 0 ≤ δ := (Finset.sum_nonneg (fun _ _ => by positivity) :
    0 ≤ layer P (fun e => 1/(e:ℝ)) (R+1)).trans hδ
  have one (h) (hm : h ∈ U) : |∑ q ∈ Q h, w h q * (trunc P (hit (N-a*q)) R - avoid P (N-a*q))| ≤
      W * (((X:ℝ)*δ)*(1/(h:ℝ)) + E) := by
    apply (Finset.abs_sum_le_sum_abs ..).trans
    calc _ ≤ ∑ q ∈ Q h, W*layer P (hit (N-a*q)) (R+1) := by
            apply Finset.sum_le_sum
            intro q hq'
            rw [abs_mul]
            exact mul_le_mul (hq h hm q hq').2.2.2
              (brun_indicator (fun p hp => (mem_primesUpTo.mp (Finset.mem_filter.mp hp).1).1) _ _)
              (abs_nonneg _) hw
         _ ≤ _ := by
           rw [← Finset.mul_sum]
           apply mul_le_mul_of_nonneg_left _ hw
           apply (omitted_progressions (Q h) (hh h hm).1 (hh h hm).2.1 (hh h hm).2.2
             (fun q t => ⟨(hq h hm q t).1,(hq h hm q t).2.1,(hq h hm q t).2.2.1⟩) hE).trans
           have := mul_le_mul_of_nonneg_left hδ (by positivity : 0 ≤ (X:ℝ)/h)
           exact add_le_add (this.trans_eq (by ring)) le_rfl
  have hsum : (∑ h ∈ U, 1/(h:ℝ)) ≤ 1+Real.log H :=
    (Finset.sum_le_sum_of_subset_of_nonneg hU (by intros; positivity)).trans
      (ExceptionalModuli.sum_inv_nat_le_one_add_log H hH)
  have card : (U.card:ℝ) ≤ H := by exact_mod_cast ((Finset.card_le_card hU).trans_eq (by simp) : U.card ≤ H)
  apply (Finset.sum_le_sum one).trans
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum]
  simp only [Finset.sum_const,nsmul_eq_mul]
  gcongr

/-- With the precise cutoffs of Lemma 16.9(ii), summing the first omitted
intersection over all eligible prime endpoints and Type I moduli costs at most
3 (N/a) (log N)^(-A), independently of the fixed multiplier. -/
theorem effective_rough_replacement (A ζ : ℝ) (hA : 0 < A) (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      let L := Real.log (N:ℝ)
      let H := ⌊(N:ℝ)^(23/50:ℝ)⌋₊
      let Z := ⌊Real.exp (L^ζ)⌋₊
      let R := depth C L
      ∀ (a : ℕ) (U : Finset ℕ) (Q : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ),
        0 < a → (a:ℝ) ≤ (N:ℝ)^(1/100:ℝ) → U ⊆ Icc 1 H →
        (∀ h ∈ U, Rough Z h ∧ h.Coprime a ∧ h.Coprime N) →
        (∀ h ∈ U, ∀ q ∈ Q h, a*q ≤ N ∧ h ∣ N-a*q ∧ |w h q| ≤ L^2) →
        ∑ h ∈ U, |∑ q ∈ Q h, w h q * (trunc (primes N a Z) (hit (N-a*q)) R -
          avoid (primes N a Z) (N-a*q))| ≤ 3*((N:ℝ)/a)*L^(-A) ∧
        |trunc (primes N a Z) kernel R - ∏ p ∈ primes N a Z, (1-density p)| ≤ L^(-(A+3)) ∧
        ∀ s ⊆ primes N a Z, s.card ≤ R+1 → (divisor s:ℝ) ≤ (N:ℝ)^(1/50:ℝ) := by
  obtain ⟨C,hC,hB⟩ := effective_brun (A+3) ζ (by linarith) hζ hζ1
  refine ⟨C,hC,?_⟩
  have tL := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have saving := (isLittleO_log_rpow_rpow_atTop (A+2) (by norm_num : (0:ℝ)<1/2)).bound zero_lt_one
  filter_upwards [tL.eventually hB, tL.eventually_ge_atTop 1, eventually_ge_atTop (1:ℕ),
    tendsto_natCast_atTop_atTop.eventually saving] with N hb hl hN hs
  dsimp only
  intro a U Q w ha haN hu hh hq
  let L := Real.log (N:ℝ)
  let n := (N:ℝ)
  let H := ⌊n^(23/50:ℝ)⌋₊
  let E := ⌊n^(1/50:ℝ)⌋₊
  have n1 : 1 ≤ n := by dsimp [n]; exact_mod_cast hN
  have np : 0 < n := by linarith
  have ap : (0:ℝ) < a := by exact_mod_cast ha
  have l1 : 1 ≤ L := hl
  have lp : 0 < L := by linarith
  have hb' := hb N a
  refine ⟨?_,hb'.1,fun s hs hc => (hb'.2.2 s hs hc).trans_eq ?_⟩
  swap
  · rw [Real.rpow_def_of_pos np]
    change Real.exp (Real.log n/50) = Real.exp (Real.log n*(1/50))
    congr 1; ring
  have hH : 1 ≤ H := Nat.le_floor (Real.one_le_rpow n1 (by norm_num))
  have hHn : (H:ℝ) ≤ n^(23/50:ℝ) := Nat.floor_le (by positivity)
  have hEn : (E:ℝ) ≤ n^(1/50:ℝ) := Nat.floor_le (by positivity)
  have hES (s) (hs' : s ∈ (primes N a ⌊Real.exp (L^ζ)⌋₊).powersetCard (depth C L+1)) :
      divisor s ≤ E := by
    apply Nat.le_floor
    have := hb'.2.2 s (Finset.mem_powersetCard.mp hs').1 (Finset.mem_powersetCard.mp hs').2.le
    apply this.trans_eq
    rw [Real.rpow_def_of_pos np]; change Real.exp (Real.log n/50) = Real.exp (Real.log n*(1/50))
    congr 1; ring
  have bound := rough_replacement (X := N/a) hH U Q w (L^2) (L^(-(A+3))) (sq_nonneg _) hu hh
    (fun h ht q hqt => by
      have data := hq h ht q hqt
      exact ⟨(Nat.le_div_iff_mul_le ha).mpr (by simpa [mul_comm] using data.1),data⟩) hES hb'.2.1
  apply bound.trans
  have hlogH : 1+Real.log H ≤ 2*L := by
    have := Real.log_le_log (by exact_mod_cast hH : 0 < (H:ℝ))
      (hHn.trans (Real.rpow_le_self_of_one_le n1 (by norm_num)))
    change Real.log H ≤ L at this; linarith
  have power : L^2 * (L^(-(A+3)) * L) = L^(-A) := by
    rw [← Real.rpow_two, ← Real.rpow_add_one lp.ne', ← Real.rpow_add lp]
    congr 1; ring
  have first : L^2 * (((N/a:ℕ):ℝ)*L^(-(A+3))*(1+Real.log H)) ≤ 2*(n/a)*L^(-A) := by
    have hx : ((N/a:ℕ):ℝ) ≤ n/a := Nat.cast_div_le
    calc _ ≤ L^2 * ((n/a)*L^(-(A+3))*(2*L)) := by gcongr
         _ = _ := by rw [← power]; ring
  have hsav : L^(A+2) ≤ n^(1/2:ℝ) := by
    change ‖L^(A+2)‖ ≤ 1 * ‖n^(1/2:ℝ)‖ at hs
    simpa only [Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos lp _),
      abs_of_pos (Real.rpow_pos_of_pos np _),one_mul] using hs
  have second : L^2 * ((H:ℝ)*E) ≤ (n/a)*L^(-A) := by
    have key : L^(A+2) * ((H:ℝ)*E)*(a:ℝ) ≤ n := calc
      _ ≤ n^(1/2:ℝ)*(n^(23/50:ℝ)*n^(1/50:ℝ))*n^(1/100:ℝ) := by gcongr
      _ ≤ n := by
        rw [← Real.rpow_add np,← Real.rpow_add np,← Real.rpow_add np]
        exact Real.rpow_le_self_of_one_le n1 (by norm_num)
    rw [Real.rpow_neg lp.le,← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos lp _),
      le_div_iff₀ ap]
    rw [Real.rpow_add lp,Real.rpow_two] at key
    linarith only [key]
  rw [mul_add]
  linarith

/-- Rearranging a retained Type I row produces the progression moduli h*e,
with exactly one term of coefficient μ(e) per squarefree divisor. -/
theorem retained_row {N a Z h R : ℕ} (Q : Finset ℕ) (w : ℕ → ℝ)
    (hr : Rough Z h) (hc : h.Coprime a) (hcN : h.Coprime N)
    (hq : ∀ q ∈ Q, h ∣ N-a*q) :
    ∑ q ∈ Q, w q * trunc (primes N a Z) (hit (N-a*q)) R =
      ∑ j ∈ range (R+1), ∑ s ∈ (primes N a Z).powersetCard j,
      (ArithmeticFunction.moebius (divisor s):ℝ) *
        ∑ q ∈ Q, (if h*divisor s ∣ N-a*q then w q else 0) := by
  unfold trunc layer
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.sum_congr rfl
  intro q hq'
  have data := divisor_support (Finset.mem_powersetCard.mp hs).1 hr hc hcN
  have hd : h*divisor s ∣ N-a*q ↔ divisor s ∣ N-a*q :=
    ⟨fun hds => (dvd_mul_left ..).trans hds,fun hds => data.2.2.2.2.1.mul_dvd_of_dvd_of_dvd (hq q hq') hds⟩
  simp only [hd,hit]
  split <;> ring

theorem retained_principal_eq {N a Z h R : ℕ} (hr : Rough Z h)
    (ha : h.Coprime a) (hN : h.Coprime N) :
    (∑ j ∈ range (R+1), ∑ s ∈ (primes N a Z).powersetCard j,
      (ArithmeticFunction.moebius (divisor s) : ℝ) / ((h*divisor s).totient:ℝ)) =
      kernel h * trunc (primes N a Z) kernel R := by
  let P := primes N a Z
  unfold trunc layer
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun s hs => ?_)
  have data := divisor_support (Finset.mem_powersetCard.mp hs).1 hr ha hN
  rw [Nat.totient_mul data.2.2.2.2.1,Nat.cast_mul]
  unfold kernel
  dsimp only
  ring

/-- The principal 1/φ(he) term in the same row factors by 1/φ(h).
The value V_a is exactly the finite local product of the paper. -/
theorem retained_principal {N a Z h R : ℕ} (hr : Rough Z h)
    (ha : h.Coprime a) (hN : h.Coprime N) :
    |(∑ j ∈ range (R+1), ∑ s ∈ (primes N a Z).powersetCard j,
      (ArithmeticFunction.moebius (divisor s) : ℝ) / ((h*divisor s).totient:ℝ)) -
      kernel h * (∏ p ∈ primes N a Z, (1-density p))| ≤
      kernel h * elementary (primes N a Z) density (R+1) := by
  rw [retained_principal_eq hr ha hN,← mul_sub,abs_mul,
    abs_of_nonneg (show 0 ≤ kernel h by unfold kernel; positivity)]
  exact mul_le_mul_of_nonneg_left (local_kernel
    (fun p hp => (mem_primesUpTo.mp (Finset.mem_filter.mp hp).1).1) R) (by unfold kernel; positivity)

theorem local_product_pos {N a Z : ℕ} (heven : 2 ∣ N) :
    0 < ∏ p ∈ primes N a Z, (1-density p) := by
  apply Finset.prod_pos
  intro p hp
  obtain ⟨hP,hd⟩ := Finset.mem_filter.mp hp
  have pp := (mem_primesUpTo.mp hP).1
  have ne : p ≠ 2 := fun eq => hd (eq ▸ dvd_mul_of_dvd_right heven a)
  have more : (2:ℝ) < p := by exact_mod_cast (lt_of_le_of_ne pp.two_le ne.symm)
  unfold density
  exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))

end
end GoldbachPreparation.TypeIBrun
