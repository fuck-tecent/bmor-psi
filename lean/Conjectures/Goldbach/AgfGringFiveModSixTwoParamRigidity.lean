import Mathlib
import Main
import Conjectures.Goldbach.Shao2014Density5over8VinogradovAndSharpness.Sharpness
import Conjectures.Goldbach.Shao2014Density5over8VinogradovAndSharpness.MajorantFourier
import Conjectures.Goldbach.Shao2014Density5over8VinogradovAndSharpness.PrimeRestriction
import Conjectures.Goldbach.Shao2014Density5over8VinogradovAndSharpness.PollardTransference

section
open Finset Filter
open scoped Topology
noncomputable section
namespace SixRig
def pr (n : ℕ) := n.Prime ∧ Odd n ∧ n % 3 = 2
def cls (W b : ℕ) := 0 < b ∧ b < W ∧ b.Coprime W ∧ b % 6 = 5
def moduli (w : ℕ) := (Icc 1 w).filter Nat.Prime
def wheel (w : ℕ) := ∏ p ∈ moduli w, p
def wt (W n : ℕ) := ((W.totient : ℝ) / W) * Real.log n
def mass (W : ℕ) (A : Finset ℕ) := ∑ n ∈ A, wt W n
def box (W b M : ℕ) := (Icc 1 (W*M)).filter (fun n => n.Prime ∧ n % W = b ∧ 16*M < n^2)
def mini (W b M : ℕ) := (box W b M).filter (fun n => 4*n ≤ W*M)
lemma wt0 (W n : ℕ) : 0 ≤ wt W n := by
  unfold wt
  exact mul_nonneg (by positivity) (Real.log_natCast_nonneg _)
lemma mono {W : ℕ} {A B : Finset ℕ} (h : A ⊆ B) : mass W A ≤ mass W B :=
  sum_le_sum_of_subset_of_nonneg h fun n _ _ => wt0 W n
lemma msplit (W : ℕ) (A : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    mass W (A.filter P) + mass W (A.filter fun i => ¬ P i) = mass W A :=
  sum_filter_add_sum_filter_not A P _
lemma inB {W b M x : ℕ} (h : x ∈ box W b M) :
    (1 ≤ x ∧ x ≤ W*M) ∧ x.Prime ∧ x % W = b ∧ 16*M < x^2 := by
  simpa only [box, mem_filter, mem_Icc] using h
lemma div6 {w : ℕ} (hw : 5 ≤ w) : 6 ∣ wheel w := by
  have h2 : 2 ∣ wheel w := dvd_prod_of_mem _ (show 2 ∈ moduli w by
    simp [moduli, Nat.prime_two]; omega)
  have h3 : 3 ∣ wheel w := dvd_prod_of_mem _ (show 3 ∈ moduli w by
    simp [moduli, Nat.prime_three]; omega)
  omega
lemma wpos (w : ℕ) : 0 < wheel w :=
  prod_pos fun _ hp => (mem_filter.mp hp).2.pos
lemma pB {W b M x : ℕ} (hW : 6 ∣ W) (hb : cls W b) (hx : x ∈ box W b M) : pr x := by
  obtain ⟨_, hp, hm, _⟩ := inB hx
  have h : x % 6 = 5 := by rw [← Nat.mod_mod_of_dvd x hW, hm, hb.2.2.2]
  exact ⟨hp, ⟨x/2, by omega⟩, by omega⟩

lemma avoid {w A B : ℕ} (hw : 5 ≤ w) (ha : A % 6 = 4 ∨ A % 6 = 0) (hb : B % 6 = 4 ∨ B % 6 = 0) :
    ∃ c, cls (wheel w) c ∧
      ∀ t ∈ moduli w, A % t ≠ c % t ∧ B % t ≠ c % t := by
  have hp (t) (ht : t ∈ moduli w) := (mem_filter.mp ht).2
  have ex (t : ℕ) : ∃ d : ℕ, t ∈ moduli w →
      d % t ≠ 0 ∧ A % t ≠ d % t ∧ B % t ≠ d % t ∧ (t ≤ 3 → 5 % t = d % t) := by
    by_cases ht : t ∈ moduli w
    · have h := (hp t ht).two_le
      by_cases h3 : t ≤ 3
      · interval_cases t <;> exact ⟨5, by omega⟩
      have h1 : 1 % t = 1 := Nat.mod_eq_of_lt (by omega)
      have h2 : 2 % t = 2 := Nat.mod_eq_of_lt (by omega)
      have h4 : 3 % t = 3 := Nat.mod_eq_of_lt (by omega)
      by_cases e : A % t = 1 ∨ B % t = 1
      · by_cases f : A % t = 2 ∨ B % t = 2
        · exact ⟨3, by omega⟩
        · exact ⟨2, by omega⟩
      · exact ⟨1, by omega⟩
    · exact ⟨1, by simp [ht]⟩
  choose d hd using ex
  have hn : ∀ t ∈ moduli w, t ≠ 0 := fun t ht => (hp t ht).ne_zero
  have hpp : Set.Pairwise (moduli w : Set ℕ) (fun a b => Nat.Coprime a b) := by
    intro a ha b hb h
    exact (Nat.coprime_primes (hp a ha) (hp b hb)).mpr h
  let c := Nat.chineseRemainderOfFinset d id (moduli w) hn hpp
  have hc (t) (ht : t ∈ moduli w) : c.val % t = d t % t := c.property t ht
  have h2 : 2 ∈ moduli w := mem_filter.mpr ⟨mem_Icc.mpr (by omega),Nat.prime_two⟩
  have h3 : 3 ∈ moduli w := mem_filter.mpr ⟨mem_Icc.mpr (by omega),Nat.prime_three⟩
  have hc6 : c.val % 6 = 5 := by
    have e2 := (hc 2 h2).trans ((hd 2 h2).2.2.2 (by decide)).symm
    have e3 := (hc 3 h3).trans ((hd 3 h3).2.2.2 (by decide)).symm
    omega
  refine ⟨c.val, ⟨by omega, Nat.chineseRemainderOfFinset_lt_prod d id hn hpp, ?_, hc6⟩, ?_⟩
  · apply Nat.coprime_prod_right_iff.mpr
    intro t ht
    apply Nat.Coprime.symm
    rw [(hp t ht).coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero, hc t ht]
    exact (hd t ht).1
  · intro t ht
    rw [hc t ht]
    exact ⟨(hd t ht).2.1,(hd t ht).2.2.1⟩

lemma mkcls {w n : ℕ} (hw : 5 ≤ w) (h : n % 6 = 5)
    (hn : ∀ t ∈ moduli w, ¬t ∣ n) : cls (wheel w) (n % wheel w) := by
  have he : n % wheel w % 6 = 5 := by rwa [Nat.mod_mod_of_dvd _ (div6 hw)]
  refine ⟨by omega, Nat.mod_lt _ (wpos w), ?_, he⟩
  apply Nat.coprime_prod_right_iff.mpr
  intro t ht
  have hd : t ∣ wheel w := dvd_prod_of_mem _ ht
  apply Nat.Coprime.symm
  rw [(mem_filter.mp ht).2.coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero,
    Nat.mod_mod_of_dvd _ hd, ← Nat.dvd_iff_mod_eq_zero]
  exact hn t ht

lemma mixcls {w S a b : ℕ} (hw : 5 ≤ w) (ha : cls (wheel w) a)
    (hb : cls (wheel w) b) (hs : S % 6 = 3) (hbig : 2 * wheel w ≤ S) :
    ∃ c, cls (wheel w) c ∧ cls (wheel w) ((S-a-c) % wheel w) ∧
      cls (wheel w) ((S-b-c) % wheel w) := by
  obtain ⟨_,ha',_,ha6⟩ := ha
  obtain ⟨_,hb',_,hb6⟩ := hb
  obtain ⟨c,hc,h⟩ := avoid (A:=S-a) (B:=S-b) hw (by omega) (by omega)
  have hc' := hc.2.1
  have hc6 := hc.2.2.2
  refine ⟨c,hc,mkcls hw (by omega) ?_,mkcls hw (by omega) ?_⟩
  · intro t ht hdiv
    exact (h t ht).1 (Nat.ModEq.symm ((Nat.modEq_iff_dvd' (by omega : c ≤ S-a)).mpr hdiv))
  · intro t ht hdiv
    exact (h t ht).2 (Nat.ModEq.symm ((Nat.modEq_iff_dvd' (by omega : c ≤ S-b)).mpr hdiv))

lemma signedcls {w p : ℕ} (hw : 5 ≤ w) (hp : pr p) :
    ∃ a b c, cls (wheel w) a ∧ cls (wheel w) b ∧ cls (wheel w) c ∧
        (a+b) % wheel w = (p+c) % wheel w := by
  have h6 := div6 hw
  have hp6 : p % 6 = 5 := by obtain ⟨_,⟨k,hk⟩,h⟩ := hp; omega
  obtain ⟨a,ha,_⟩ := avoid (A:=0) (B:=0) hw (by decide) (by decide)
  have ha6 := ha.2.2.2
  have ha' := ha.2.1
  let u := p + wheel w - a
  obtain ⟨b,hb,h⟩ := avoid (A:=u) (B:=0) hw (by dsimp [u]; omega) (by decide)
  let v := (p+2) * wheel w
  have hv : wheel w ∣ v := dvd_mul_left _ _
  have hv6 := dvd_trans h6 hv
  have hv' : u ≤ v := by
    have h0 := wpos w
    have hx := Nat.le_mul_of_pos_right p h0
    dsimp [v,u]; rw [add_mul]; omega
  have hu : u % 6 = 0 := by dsimp [u]; omega
  have hb6 := hb.2.2.2
  refine ⟨a,b,(v+b-u) % wheel w,ha,hb,mkcls hw (by omega) ?_,?_⟩
  · intro t ht hd
    have htv := dvd_trans (show t ∣ wheel w from dvd_prod_of_mem _ ht) hv
    have ee : u ≡ v+b [MOD t] := (Nat.modEq_iff_dvd' (by omega : u ≤ v+b)).mpr hd
    apply (h t ht).1
    exact ee.trans (by simp [Nat.ModEq,Nat.add_mod,Nat.mod_eq_zero_of_dvd htv])
  · rw [Nat.add_mod_mod]
    have eq : p+(v+b-u)+wheel w = v+(a+b) := by dsimp [u]; omega
    have := congrArg (fun n => n % wheel w) eq
    simpa only [Nat.add_mod_right, Nat.add_mod_left, Nat.mod_eq_zero_of_dvd hv,
      Nat.zero_add, Nat.mod_mod] using (show (p+(v+b-u)+wheel w) % wheel w =
      (a+b) % wheel w by rw [eq, Nat.add_mod, Nat.mod_eq_zero_of_dvd hv, zero_add,Nat.mod_mod]).symm

structure Model (W M : ℕ) (δ : ℝ) : Prop where
  small : ∀ b, cls W b → (M:ℝ)/8 ≤ mass W (mini W b M)
  large : ∀ b, cls W b → (1-δ)*(M:ℝ) ≤ mass W (box W b M)
  plus : ∀ a b s, cls W a → cls W b → cls W ((s-a-b) % W) →
    3*(W*M) ≤ s → s ≤ 7*(W*M) →
    ∀ A B, A ⊆ box W a M → B ⊆ box W b M →
    32*δ*M ≤ mass W A → 32*δ*M ≤ mass W B →
    ∃ x ∈ A, ∃ y ∈ B, ∃ z, pr z ∧ x+y+z=s
  minus : ∀ a b c p, cls W a → cls W b → cls W c →
    (a+b) % W = (p+c) % W → p^2 < M →
    ∀ A B D, A ⊆ mini W a M → B ⊆ mini W b M → D ⊆ box W c M →
    (M:ℝ)/10 ≤ mass W A → (M:ℝ)/10 ≤ mass W B →
    (9:ℝ)/10*M ≤ mass W D →
    ∃ x ∈ A, ∃ y ∈ B, ∃ z ∈ D, x+y=p+z

end SixRig
end
end

section
open Finset Filter Conjectures.Goldbach.Shao2014Density5over8VinogradovAndSharpness
open scoped Topology
noncomputable section
namespace SixRig
-- The theta estimate below is extracted from the proof of tendsto_piAP_div_x_div_log
-- in Conjectures.Goldbach.Shao2014Density5over8VinogradovAndSharpness.Sharpness.
lemma thetaLimit (q a : ℕ) (hq : 0 < q) (hcop : Nat.Coprime a q) :
    Tendsto (fun X : ℕ => thetaAP q a X / (X : ℝ))
      atTop (nhds (1 / (Nat.totient q : ℝ))) := by
  obtain ⟨C, hC, hgrh⟩ := grh_psiAP_error
  have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hq
  -- First show thetaAP q a X / X tends to 1 / phi(q).
  have htheta_lim : Tendsto (fun X : ℕ => thetaAP q a X / (X : ℝ))
      atTop (nhds (1 / (Nat.totient q : ℝ))) := by
    have hlog_pow : Tendsto (fun X : ℕ => (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 / Real.sqrt (X : ℝ))
        atTop (nhds 0) := by
      have h1 : Tendsto (fun x : ℝ => (Real.log x) ^ (2 : ℝ) / x ^ ((1 : ℝ) / 2)) atTop (nhds 0) := by
        simpa [div_eq_mul_inv] using isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)
          |>.tendsto_div_nhds_zero
      have h2 : Tendsto (fun X : ℕ => 2 * (q : ℝ) * (X : ℝ)) atTop atTop :=
        Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
      have h3 := h1.comp h2
      have h4 : Tendsto (fun X : ℕ =>
          Real.sqrt (2 * (q : ℝ)) * ((Real.log (2 * (q : ℝ) * (X : ℝ))) ^ (2 : ℝ) /
            (2 * (q : ℝ) * (X : ℝ)) ^ ((1 : ℝ) / 2))) atTop (nhds 0) := by
        simpa using h3.const_mul (Real.sqrt (2 * (q : ℝ)))
      refine h4.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with X hX
      have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
      have hqpos : (0 : ℝ) < 2 * (q : ℝ) := by positivity
      have hsq : (2 * (q : ℝ) * (X : ℝ)) ^ ((1 : ℝ) / 2) =
          Real.sqrt (2 * (q : ℝ)) * Real.sqrt (X : ℝ) := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_mul hqpos.le]
      rw [hsq, Real.rpow_two]
      have hsq_ne : Real.sqrt (2 * (q : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hqpos).ne'
      field_simp [hsq_ne]
    have hlog_pow2 : Tendsto (fun X : ℕ =>
        ((Nat.sqrt X + 1 : ℕ) : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ) / (X : ℝ))
        atTop (nhds 0) := by
      have hbase : Tendsto (fun X : ℕ => (6 : ℝ) * ((Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 / Real.sqrt (X : ℝ)))
          atTop (nhds 0) := by simpa using hlog_pow.const_mul (6 : ℝ)
      refine squeeze_zero' ?_ ?_ hbase
      · filter_upwards [eventually_ge_atTop 2] with X hX
        have hlognn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
        positivity
      · filter_upwards [eventually_ge_atTop 16] with X hX
        have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
        have hsqX_pos : 0 < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr hXpos
        have hsqrt_le : ((Nat.sqrt X + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (X : ℝ) := by
          have h1 : (Nat.sqrt X : ℝ) ≤ Real.sqrt (X : ℝ) := by
            rw [Real.le_sqrt (Nat.cast_nonneg _) hXpos.le, sq]
            exact_mod_cast Nat.sqrt_le X
          have h2 : (1 : ℝ) ≤ Real.sqrt (X : ℝ) := by
            rw [Real.le_sqrt zero_le_one hXpos.le]
            exact_mod_cast (by omega : 1 ≤ X)
          push_cast
          linarith
        have hlog2_le : ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤ 3 * Real.log (X : ℝ) := by
          have hpow : (2 : ℝ) ^ (Nat.log 2 X) ≤ (X : ℝ) := by
            exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0)
          have hlogp : (Nat.log 2 X : ℝ) * Real.log 2 ≤ Real.log (X : ℝ) := by
            have := Real.log_le_log (by positivity) hpow
            rwa [Real.log_pow] at this
          have hlog2_gt : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
          have hlogX_ge : (1 : ℝ) ≤ Real.log (X : ℝ) := by
            have h16 : Real.exp 1 ≤ (X : ℝ) := by
              have : (16 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
              linarith [Real.exp_one_lt_d9]
            simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h16
          have hnl : (Nat.log 2 X : ℝ) ≤ 2 * Real.log (X : ℝ) := by nlinarith
          push_cast
          linarith
        have hlog_mono : Real.log (X : ℝ) ≤ Real.log (2 * (q : ℝ) * (X : ℝ)) := by
          refine Real.log_le_log hXpos ?_
          have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
          nlinarith
        have hlognn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
        have hnum : ((Nat.sqrt X + 1 : ℕ) : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ) ≤
            6 * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 := by
          calc ((Nat.sqrt X + 1 : ℕ) : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ)
              ≤ (2 * Real.sqrt (X : ℝ)) * (3 * Real.log (X : ℝ)) * Real.log (X : ℝ) := by
                gcongr
            _ = 6 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by ring
            _ ≤ 6 * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 := by
                gcongr
        have hdiv : (6 * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2) / (X : ℝ) =
            6 * ((Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 / Real.sqrt (X : ℝ)) := by
          have hsq2 : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt hXpos.le
          rw [div_eq_iff hXpos.ne']
          calc 6 * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2
              = 6 * ((Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 / Real.sqrt (X : ℝ)) *
                  (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) := by
                field_simp [hsqX_pos.ne']
            _ = 6 * ((Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 / Real.sqrt (X : ℝ)) * (X : ℝ) := by
                rw [hsq2]
        rw [← hdiv]
        exact div_le_div_of_nonneg_right hnum hXpos.le
    -- Combine GRH error and prime-power error
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h1 := Metric.tendsto_nhds.mp (hlog_pow.const_mul C) (ε / 2) (by linarith)
    have h2 := Metric.tendsto_nhds.mp hlog_pow2 (ε / 2) (by linarith)
    filter_upwards [h1, h2, eventually_ge_atTop 2] with X hX1 hX2 hXge
    rw [Real.dist_eq] at hX1 hX2 ⊢
    simp only [mul_zero, sub_zero] at hX1 hX2
    have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hsqX_pos : 0 < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr hXpos
    have hgrhX := hgrh q a X hq hcop hXge
    have hdiff := psiAP_sub_thetaAP_bounds q a X hXge
    have htri : |thetaAP q a X - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        |psiAP q a X - (X : ℝ) / (Nat.totient q : ℝ)| + |psiAP q a X - thetaAP q a X| := by
      have heq : thetaAP q a X - (X : ℝ) / (Nat.totient q : ℝ) =
          (psiAP q a X - (X : ℝ) / (Nat.totient q : ℝ)) - (psiAP q a X - thetaAP q a X) := by ring
      rw [heq]
      exact abs_sub _ _
    have hdiv_eq : thetaAP q a X / (X : ℝ) - 1 / (Nat.totient q : ℝ) =
        (thetaAP q a X - (X : ℝ) / (Nat.totient q : ℝ)) / (X : ℝ) := by
      field_simp [hXpos.ne', hphi_pos.ne']
    rw [hdiv_eq, abs_div, abs_of_pos hXpos]
    have hgrh_div : |psiAP q a X - (X : ℝ) / (Nat.totient q : ℝ)| / (X : ℝ) ≤
        C * ((Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 / Real.sqrt (X : ℝ)) := by
      have hsq2 : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt hXpos.le
      calc |psiAP q a X - (X : ℝ) / (Nat.totient q : ℝ)| / (X : ℝ)
          ≤ (C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2) / (X : ℝ) :=
            div_le_div_of_nonneg_right hgrhX hXpos.le
        _ = C * ((Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 / Real.sqrt (X : ℝ)) := by
            rw [div_eq_iff hXpos.ne']
            calc C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2
                = C * ((Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 / Real.sqrt (X : ℝ)) *
                    (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) := by
                  field_simp [hsqX_pos.ne']
              _ = C * ((Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 / Real.sqrt (X : ℝ)) * (X : ℝ) := by
                  rw [hsq2]
    have hpp_div : |psiAP q a X - thetaAP q a X| / (X : ℝ) ≤
        ((Nat.sqrt X + 1 : ℕ) : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ) / (X : ℝ) := by
      rw [abs_of_nonneg hdiff.1]
      exact div_le_div_of_nonneg_right hdiff.2 hXpos.le
    have h1' : C * ((Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 / Real.sqrt (X : ℝ)) < ε / 2 :=
      lt_of_le_of_lt (le_abs_self _) hX1
    have h2' : ((Nat.sqrt X + 1 : ℕ) : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ) / (X : ℝ) < ε / 2 :=
      lt_of_le_of_lt (le_abs_self _) hX2
    have hsum : |thetaAP q a X - (X : ℝ) / (Nat.totient q : ℝ)| / (X : ℝ) ≤
        |psiAP q a X - (X : ℝ) / (Nat.totient q : ℝ)| / (X : ℝ) +
          |psiAP q a X - thetaAP q a X| / (X : ℝ) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right htri hXpos.le
    linarith
  exact htheta_lim

def allP (W b X : ℕ) := (Icc 1 X).filter (fun p => p.Prime ∧ p % W = b)

lemma allLimit {W b : ℕ} (hb : cls W b) :
    Tendsto (fun X : ℕ => mass W (allP W b X) / (X:ℝ))
      atTop (𝓝 (1 / (W:ℝ))) := by
  have hw : 0 < W := hb.1.trans hb.2.1
  have ht : (W.totient:ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hw).ne'
  have h := (thetaLimit W b hw hb.2.2.1).const_mul ((W.totient:ℝ)/W)
  rw [show ((W.totient:ℝ)/W) * (1/W.totient) = 1/(W:ℝ) by field_simp] at h
  simpa only [mass,allP,wt,← mul_sum,thetaAP,Nat.mod_eq_of_lt hb.2.1,mul_div_assoc] using h

set_option maxHeartbeats 1200000 in
lemma sizeBound {W b : ℕ} (hb : cls W b) {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1/100) :
    ∀ᶠ M : ℕ in atTop, (1-δ)*(M:ℝ) ≤ mass W (box W b M) ∧
      (M:ℝ)/8 ≤ mass W (mini W b M) := by
  have hw : 0 < W := hb.1.trans hb.2.1
  have hwr : 0 < (W:ℝ) := by positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((allLimit hb).eventually
    (Ioo_mem_nhds (show (1-δ/4)/(W:ℝ) < 1/W by gcongr; linarith)
      (show 1/(W:ℝ) < 2 by
        rw [div_lt_iff₀ hwr]
        have hh : (1:ℝ) ≤ W := by exact_mod_cast hw
        linarith)))
  obtain ⟨K,hK⟩ := exists_nat_gt (16/δ)
  filter_upwards [eventually_ge_atTop (max (max (N*N) (4*N)) (max (16*K*K) 100))] with M hm
  let R := Nat.sqrt (16*M)
  have hR : R*R ≤ 16*M := Nat.sqrt_le _
  have hNR : N ≤ R := Nat.le_sqrt.mpr (by omega)
  have hKR : K*R ≤ M := by
    have h1 : 16*K*K ≤ M := by omega
    have h2 : (K*R)^2 ≤ M^2 := by
      calc
        _ = K*K*(R*R) := by ring
        _ ≤ K*K*(16*M) := Nat.mul_le_mul_left _ hR
        _ = 16*K*K*M := by ring
        _ ≤ M^2 := by rw [sq]; exact Nat.mul_le_mul_right _ h1
    nlinarith
  have hRpos : 0 < R := Nat.le_sqrt.mpr (by omega)
  have hr := (div_lt_iff₀ (show (0:ℝ)<R by positivity)).mp (hN R hNR).2
  have hcut : mass W (allP W b R) ≤ δ/4*M := by
    have hr1 : (K:ℝ)*R ≤ M := by exact_mod_cast hKR
    have hr2 := mul_le_mul_of_nonneg_left hr1 hδ.le
    have hr3 := mul_lt_mul_of_pos_right ((div_lt_iff₀ hδ).mp hK) (show (0:ℝ)<R by positivity)
    linarith
  have hmW := Nat.le_mul_of_pos_left M hw
  have low (X : ℕ) (hx : N ≤ X) (hx' : 0 < X) :
      (1-δ/4)*(X:ℝ) / W ≤ mass W (allP W b X) := by
    rw [mul_div_right_comm]
    exact ((lt_div_iff₀ (by positivity : (0:ℝ)<X)).mp (hN X hx).1).le
  have rem (A : Finset ℕ) (X : ℕ) (h : allP W b X ⊆ A ∪ allP W b R) :
      mass W (allP W b X) ≤ mass W A + δ/4*M := by
    refine (mono h).trans (le_trans ?_ (add_le_add le_rfl hcut))
    unfold mass
    have hu : (∑ x ∈ A ∪ allP W b R, wt W x) + ∑ x ∈ A ∩ allP W b R, wt W x = mass W A + mass W (allP W b R) := sum_union_inter
    exact (le_add_of_nonneg_right (sum_nonneg (fun x _ => wt0 W x) : 0 ≤ ∑ x ∈ A ∩ allP W b R, wt W x)).trans_eq hu
  constructor
  · have h := rem (box W b M) (W*M) (by
      intro n hn
      simp only [allP,box,mem_filter,mem_Icc,mem_union] at hn ⊢
      by_cases he : 16*M < n^2
      · exact Or.inl ⟨hn.1,hn.2.1,hn.2.2,he⟩
      · exact Or.inr ⟨⟨hn.1.1,Nat.le_sqrt'.mpr (le_of_not_gt he)⟩,hn.2⟩)
    have hl := low (W*M) (by omega) (by omega)
    rw [Nat.cast_mul,show (1-δ/4)*((W:ℝ)*M)/W = (1-δ/4)*M by field_simp] at hl
    linarith [mul_nonneg hδ.le (Nat.cast_nonneg (α:=ℝ) M)]
  · have h := rem (mini W b M) (W*(M/4)) (by
      intro n hn
      simp only [allP,mini,box,mem_filter,mem_Icc,mem_union] at hn ⊢
      have hx : 4*n ≤ W*M := by
        calc
          _ ≤ 4*(W*(M/4)) := Nat.mul_le_mul_left _ hn.1.2
          _ = W*(4*(M/4)) := by ring
          _ ≤ W*M := Nat.mul_le_mul_left _ (by omega)
      by_cases he : 16*M < n^2
      · exact Or.inl ⟨⟨⟨hn.1.1,by omega⟩,hn.2.1,hn.2.2,he⟩,hx⟩
      · exact Or.inr ⟨⟨hn.1.1,Nat.le_sqrt'.mpr (le_of_not_gt he)⟩,hn.2⟩)
    have hy := Nat.le_mul_of_pos_left (M/4) hw
    have hl := low (W*(M/4)) (by omega) (by omega)
    rw [Nat.cast_mul,show (1-δ/4)*((W:ℝ)*↑(M/4:ℕ))/W = (1-δ/4)*↑(M/4:ℕ) by field_simp] at hl
    have hz : (M:ℝ) ≤ 5 * ↑(M/4:ℕ) := by exact_mod_cast (show M ≤ 5*(M/4) by omega)
    nlinarith [Nat.cast_nonneg (α:=ℝ) (M/4), Nat.cast_nonneg (α:=ℝ) M]
end SixRig
end
end

section
open Finset Filter Conjectures.Goldbach.Shao2014Density5over8VinogradovAndSharpness
open scoped Topology
noncomputable section
namespace SixRig
variable {M W b : ℕ} [NeZero M]

def coord (W b : ℕ) (x : ZMod M) := W*x.val+b
def slice (W b M : ℕ) (A : Finset ℕ) (x : ZMod M) : ℝ :=
  if coord W b x ∈ A then wt W (coord W b x) else 0

def valid (W b M : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ (Icc 1 (W*M)).filter (fun n => n.Prime ∧ n % W = b ∧ M < n^2)

lemma integral (hb : cls W b) {A : Finset ℕ} (ha : valid W b M A) :
    E (slice W b M A) = mass W A / M := by
  unfold E slice mass
  rw [← sum_filter]
  congr 1
  apply sum_bij (fun x _ => coord W b x)
  · exact fun _ hx => (mem_filter.mp hx).2
  · intro x _ y _ h
    exact ZMod.val_injective M (Nat.eq_of_mul_eq_mul_left (hb.1.trans hb.2.1) (Nat.add_right_cancel h))
  · intro n hn
    obtain ⟨⟨_,hn1⟩,_,hn2,_⟩ := show (1 ≤ n ∧ n ≤ W*M) ∧ n.Prime ∧ n % W=b ∧ M<n^2 by
      simpa only [mem_filter,mem_Icc] using ha hn
    have he : W*(n/W)+b = n := by rw [← hn2,add_comm,Nat.mod_add_div]
    have hl : n/W < M := by
      by_contra! hh
      have := Nat.mul_le_mul_left W hh
      have := hb.1
      omega
    have hcoord : coord W b (↑(n/W) : ZMod M) = n := by
      rw [coord,ZMod.val_natCast,Nat.mod_eq_of_lt hl,he]
    exact ⟨↑(n/W),mem_filter.mpr ⟨mem_univ _,hcoord.symm ▸ hn⟩,hcoord⟩
  · intros; rfl

structure Good (M : ℕ) [NeZero M] (K ε : ℝ) (f u : ZMod M → ℝ) : Prop where
  dom : ∀ x, 0 ≤ f x ∧ f x ≤ u x
  bound : (∑ r, ‖F f r‖ ^ ((5:ℝ)/2)) ≤ K ^ ((5:ℝ)/2)
  approx : ∀ r, ‖F (fun x => u x - 1) r‖ ≤ ε

lemma negF (f : ZMod M → ℝ) (r : ZMod M) : F (fun x => f (-x)) r = F f (-r) := by
  unfold F C
  rw [← Equiv.sum_comp (Equiv.neg (ZMod M)) (fun x => (f x : ℂ) * ch (-r) x)]
  simp [ch]

lemma negE (f : ZMod M → ℝ) : E (fun x => f (-x)) = E f := by
  simpa using Eshift f 0

lemma Good.neg {K ε : ℝ} {f u : ZMod M → ℝ} (h : Good M K ε f u) :
    Good M K ε (fun x => f (-x)) (fun x => u (-x)) := by
  refine ⟨fun x => h.dom (-x),?_,?_⟩
  · simp_rw [negF]
    exact (Equiv.sum_comp (Equiv.neg (ZMod M)) (fun r => ‖F f r‖ ^ ((5:ℝ)/2))).trans_le h.bound
  · intro r
    rw [negF (fun x => u x - 1)]
    exact h.approx (-r)

def Ready (W M : ℕ) [NeZero M] (K ε : ℝ) :=
  ∀ b, cls W b → ∀ A, valid W b M A → Good M K ε (slice W b M A) (wtrickedLambda W b M)

lemma ready {K ε : ℝ}
    (hr : ∀ (f : G M → ℝ), (∀ x, 0 ≤ f x) →
      (∀ x, f x ≤ wt W (coord W b x)) →
      (∀ x, f x ≠ 0 → (coord W b x).Prime ∧ Real.sqrt M < (coord W b x:ℝ)) →
      (∑ r, ‖F f r‖ ^ ((5:ℝ)/2)) ≤ K ^ ((5:ℝ)/2))
    (he : ∀ r : G M, ‖F (fun x => wtrickedLambda W b M x - 1) r‖ ≤ ε)
    {A} (ha : valid W b M A) : Good M K ε (slice W b M A) (wtrickedLambda W b M) := by
  have hn (x : ZMod M) : 0 ≤ slice W b M A x := by
    unfold slice; split; exact wt0 _ _; exact le_rfl
  refine ⟨fun x => ⟨hn x,?_⟩,hr _ hn ?_ ?_,he⟩
  · unfold slice wtrickedLambda
    split
    next hx =>
      have hp := (mem_filter.mp (ha hx)).2.1
      change wt W (coord W b x) ≤ _ * ArithmeticFunction.vonMangoldt (coord W b x)
      rw [ArithmeticFunction.vonMangoldt_apply_prime hp]; exact le_rfl
    · exact mul_nonneg (by positivity) ArithmeticFunction.vonMangoldt_nonneg
  · intro x
    unfold slice; split; exact le_rfl; exact wt0 _ _
  · intro x hx
    unfold slice at hx
    split at hx
    next he =>
      obtain ⟨hp,_,hs⟩ := (mem_filter.mp (ha he)).2
      refine ⟨hp,(Real.sqrt_lt (by positivity) (by positivity)).mpr ?_⟩
      exact_mod_cast hs
    · contradiction

def Rich (W M : ℕ) [NeZero M] (δ : ℝ) :=
  ∀ a b c, cls W a → cls W b → cls W c →
  ∀ A B D, valid W a M A → valid W b M B → valid W c M D →
  δ*M ≤ mass W A → δ*M ≤ mass W B → δ*M ≤ mass W D →
  (1+δ)*M ≤ mass W A + mass W B + mass W D →
  ∀ (s : ZMod M) (e : Bool), ∃ x y z : ZMod M,
    coord W a x ∈ A ∧ coord W b y ∈ B ∧ coord W c z ∈ D ∧
    x + y + (if e then -z else z) = s

lemma conv_pos {f g h : ZMod M → ℝ} {s} (hp : 0 < conv3 f g h s) :
    ∃ x y z, f x ≠ 0 ∧ g y ≠ 0 ∧ h z ≠ 0 ∧ x+y+z=s := by
  by_contra! hn
  have hz : conv3 f g h s = 0 := by
    unfold conv3 E
    rw [sum_eq_zero,zero_div]
    intro x _
    by_cases hf : f x = 0
    · simp [hf]
    unfold conv2 E
    rw [sum_eq_zero,zero_div,mul_zero]
    intro y _
    by_cases hg : g y = 0
    · simp [hg]
    by_cases hh : h (s-x-y) = 0
    · simp [hh]
    exact absurd (by abel) (hn x y (s-x-y) hf hg hh)
  exact hp.ne hz.symm

lemma rich_limit {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1/100) :
    ∃ w : ℕ, 5 ≤ w ∧ ∀ᶠ M : ℕ in atTop, ∀ [Fact M.Prime] [NeZero M],
      Rich (wheel w) M δ ∧ ∀ b, cls (wheel w) b →
        (1-δ)*(M:ℝ) ≤ mass (wheel w) (box (wheel w) b M) ∧
        (M:ℝ)/8 ≤ mass (wheel w) (mini (wheel w) b M) := by
  obtain ⟨K,hK,hR⟩ := wtricked_prime_restriction_5over2
  obtain ⟨ε,hε,hT⟩ := ternary_transference_shao (5/2) K δ (by norm_num) (by norm_num) hK hδ (by linarith)
  obtain ⟨w,hw,hF⟩ := wtricked_lambda_fourier_small ε hε
  let W := wheel w
  have hw0 : 0 < W := wpos _
  have hall : ∀ᶠ M : ℕ in atTop, ∀ b ∈ range W, cls W b →
      ((1-δ)*(M:ℝ) ≤ mass W (box W b M) ∧ (M:ℝ)/8 ≤ mass W (mini W b M)) ∧
      ∀ [NeZero M], ∀ A, valid W b M A → Good M K ε (slice W b M A) (wtrickedLambda W b M) := by
    rw [eventually_all_finset]
    intro b _
    by_cases hb : cls W b
    · obtain ⟨n,hn⟩ := hF b hb.1 hb.2.1 hb.2.2.1
      obtain ⟨m,hm⟩ := hR W b hw0 hb.2.1 hb.2.2.1
      filter_upwards [eventually_ge_atTop n,eventually_ge_atTop m,sizeBound hb hδ hd] with M h1 h2 h3
      exact fun _ => ⟨h3,fun {_} _ ha => ready (hm M h2) (hn M h1) ha⟩
    · exact Eventually.of_forall fun _ h => (hb h).elim
  refine ⟨w,hw,?_⟩
  filter_upwards [hall,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (8/δ))]
    with M hm hm'
  intro hpr hz
  have hr : Ready W M K ε := fun b hb => (hm b (mem_range.mpr hb.2.1) hb).2
  refine ⟨?_,fun b hb => (hm b (mem_range.mpr hb.2.1) hb).1⟩
  intro a b c ha hb hc A B D hA hB hD hl1 hl2 hl3 hsum s e
  have r1 := hr a ha A hA
  have r2 := hr b hb B hB
  have r3 := hr c hc D hD
  have hm0 : (0:ℝ) < M := by exact_mod_cast hpr.out.pos
  have get (f u : ZMod M → ℝ) (hg : Good M K ε f u) (hf : E f = mass W D / M) :
      ∃ x y z, coord W a x ∈ A ∧ coord W b y ∈ B ∧ f z ≠ 0 ∧ x+y+z=s := by
    have h := hT M hm' _ _ _ _ _ _
      (fun x => ⟨(r1.dom x).1,(r1.dom x).2,(r2.dom x).1,(r2.dom x).2,hg.dom x⟩)
      (by rw [integral ha hA]; exact (le_div_iff₀ hm0).mpr hl1)
      (by rw [integral hb hB]; exact (le_div_iff₀ hm0).mpr hl2)
      (by rw [hf]; exact (le_div_iff₀ hm0).mpr hl3)
      (by rw [integral ha hA,integral hb hB,hf,← add_div,← add_div]; exact (le_div_iff₀ hm0).mpr hsum)
      r1.bound r2.bound hg.bound (fun r => ⟨r1.approx r,r2.approx r,hg.approx r⟩) s
    obtain ⟨x,y,z,hx,hy,hz,he⟩ := conv_pos h
    exact ⟨x,y,z,by by_contra hh; simp [slice,hh] at hx,by by_contra hh; simp [slice,hh] at hy,hz,he⟩
  cases e
  · obtain ⟨x,y,z,hx,hy,hz,he⟩ := get _ _ r3 (integral hc hD)
    exact ⟨x,y,z,hx,hy,by by_contra hh; change coord W c z ∉ D at hh; simp [slice,hh] at hz,he⟩
  · obtain ⟨x,y,z,hx,hy,hz,he⟩ := get _ _ r3.neg ((negE _).trans (integral hc hD))
    exact ⟨x,y,-z,hx,hy,by by_contra hh; change coord W c (-z) ∉ D at hh; simp [slice,hh] at hz,by simpa using he⟩

end SixRig
end
end

section
open Finset Filter
noncomputable section
namespace SixRig
lemma unique_small {a b n : ℕ} (he : a ≡ b [MOD n]) (h1 : a < b+n) (h2 : b < a+n) :
    a=b := by
  rcases le_total a b with h|h
  · have d := (Nat.modEq_iff_dvd' h).mp he
    by_contra! hne
    have := Nat.le_of_dvd (by omega : 0 < b-a) d
    omega
  · have d := (Nat.modEq_iff_dvd' h).mp he.symm
    by_contra! hne
    have := Nat.le_of_dvd (by omega : 0 < a-b) d
    omega

lemma vb {A : Finset ℕ} {W b M J : ℕ} (h : A ⊆ box W b M) (hl : M ≤ J) (hu : J ≤ 16*M) :
    valid W b J A := by
  intro n hn
  obtain ⟨⟨h1,h2⟩,hp,he,hh⟩ := inB (h hn)
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h1,h2.trans (Nat.mul_le_mul_left _ hl)⟩,hp,he,hu.trans_lt hh⟩

set_option maxHeartbeats 900000 in
lemma assemble {δ : ℝ} (hd : 0 < δ) (hδ : δ ≤ 1/100) (L : ℕ) :
    ∃ w M, 5 ≤ w ∧ L < M ∧ Model (wheel w) M δ := by
  obtain ⟨w,hw,h⟩ := rich_limit hd hδ
  obtain ⟨n,hn⟩ := eventually_atTop.mp h
  obtain ⟨M,hml,hM⟩ := Nat.exists_infinite_primes (n+L+1)
  obtain ⟨J,hJ,hj,hj'⟩ := Nat.exists_prime_lt_and_le_two_mul (8*M) (by have := hM.pos; omega)
  letI : Fact M.Prime := ⟨hM⟩
  letI : Fact J.Prime := ⟨hJ⟩
  have hm0 := hM.pos
  have hj0 := hJ.pos
  have m := @hn M (by omega) inferInstance inferInstance
  have j := @hn J (by omega) inferInstance inferInstance
  have hw0 : 0 < (wheel w) := wpos _
  have hw1 := Nat.le_mul_of_pos_left M hw0
  have hj1 : 8*((wheel w)*M) < (wheel w)*J := by
    rw [mul_left_comm]; exact Nat.mul_lt_mul_of_pos_left hj hw0
  have hmR : (0:ℝ) < M := by positivity
  have hjR : (J:ℝ) ≤ 16*M := by exact_mod_cast (show J ≤ 16*M by omega)
  refine ⟨w,M,hw,by omega,fun b hb => (m.2 b hb).2,fun b hb => (m.2 b hb).1,?_,?_⟩
  · intro a b s ha hb hc hs hs' A B hA hB h1 h2
    let c := (s-a-b) % (wheel w)
    let D := box (wheel w) c J
    have h3 : (1-δ)*J ≤ mass (wheel w) D := (j.2 c hc).1
    have h4 : δ*J ≤ 32*δ*M := by nlinarith
    have h5 : δ*J ≤ mass (wheel w) D := by nlinarith [Nat.cast_nonneg (α:=ℝ) J]
    let k := (s-a-b)/(wheel w)
    have heq : (wheel w)*k+c+a+b=s := by
      have ha' : a<(wheel w) := ha.2.1
      have hb' : b<(wheel w) := hb.2.1
      have hwm := Nat.le_mul_of_pos_right (wheel w) hm0
      have e : (wheel w)*k+c=s-a-b := Nat.div_add_mod (s-a-b) (wheel w)
      omega
    obtain ⟨x,y,z,hx,hy,hz,he⟩ := j.1 a b c ha hb hc A B D
      (vb hA (by omega) (by omega)) (vb hB (by omega) (by omega))
      (vb (by exact Subset.rfl) le_rfl (by omega))
      (h4.trans h1) (h4.trans h2) h5 (by linarith) k false
    refine ⟨_,hx,_,hy,_,pB (div6 hw) hc hz,?_⟩
    have hcon : x.val+y.val+z.val ≡ k [MOD J] := by
      rw [← ZMod.natCast_eq_natCast_iff]; simp only [Nat.cast_add,ZMod.natCast_zmod_val]; exact he
    have hu : coord (wheel w) a x + coord (wheel w) b y + coord (wheel w) c z ≡ s [MOD (wheel w)*J] := by
      rw [show coord (wheel w) a x+coord (wheel w) b y+coord (wheel w) c z = (wheel w)*(x.val+y.val+z.val)+(c+a+b)
        by unfold coord; ring,← heq,show (wheel w)*k+c+a+b = (wheel w)*k+(c+a+b) by ring]
      exact (hcon.mul_left' (wheel w)).add_right _
    have hxa : coord (wheel w) a x ≤ (wheel w)*M := (inB (hA hx)).1.2
    have hyb : coord (wheel w) b y ≤ (wheel w)*M := (inB (hB hy)).1.2
    have hzc : coord (wheel w) c z ≤ (wheel w)*J := (inB hz).1.2
    exact unique_small hu (by omega) (by omega)
  · intro a b c p ha hb hc he hp A B D hA hB hD h1 h2 h3
    have hA' : A ⊆ box (wheel w) a M := hA.trans (filter_subset _ _)
    have hB' : B ⊆ box (wheel w) b M := hB.trans (filter_subset _ _)
    let i := (p+c)/(wheel w)
    let k := (a+b)/(wheel w)
    have eq : a+b+(wheel w)*i = p+c+(wheel w)*k := by
      have e1 : (wheel w)*i+(p+c) % (wheel w)=p+c := Nat.div_add_mod _ _
      have e2 : (wheel w)*k+(a+b) % (wheel w)=a+b := Nat.div_add_mod _ _
      omega
    have h4 : δ*M ≤ (M:ℝ)/10 := by nlinarith
    obtain ⟨x,y,z,hx,hy,hz,es⟩ := m.1 a b c ha hb hc A B D
      (vb hA' le_rfl (by omega)) (vb hB' le_rfl (by omega)) (vb hD le_rfl (by omega))
      (h4.trans h1) (h4.trans h2) (by linarith) (by linarith) (i-k) true
    refine ⟨_,hx,_,hy,_,hz,?_⟩
    have hcon : x.val+y.val+k ≡ z.val+i [MOD M] := by
      rw [← ZMod.natCast_eq_natCast_iff]; simp only [Nat.cast_add,ZMod.natCast_zmod_val]
      change x+y+ -z = (i:ZMod M)-k at es
      linear_combination (norm := abel) es
    have hu : coord (wheel w) a x + coord (wheel w) b y ≡ p + coord (wheel w) c z [MOD (wheel w)*M] := by
      have eh := (hcon.mul_left' (wheel w)).add_right (a+b)
      rw [show (wheel w)*(x.val+y.val+k)+(a+b) = coord (wheel w) a x + coord (wheel w) b y + (wheel w)*k by unfold coord; ring,
          show (wheel w)*(z.val+i)+(a+b) = p+coord (wheel w) c z + (wheel w)*k by unfold coord; linarith] at eh
      exact Nat.ModEq.add_right_cancel' _ eh
    have hxa : 4*coord (wheel w) a x ≤ (wheel w)*M := (mem_filter.mp (hA hx)).2
    have hyb : 4*coord (wheel w) b y ≤ (wheel w)*M := (mem_filter.mp (hB hy)).2
    have hzc : coord (wheel w) c z ≤ (wheel w)*M := (inB (hD hz)).1.2
    have hx2 : 16*M < (coord (wheel w) a x)^2 := (inB (hA' hx)).2.2.2
    have hp' : p < coord (wheel w) a x := by nlinarith
    exact unique_small hu (by omega) (by omega)
end SixRig
end
end

section
open Finset
noncomputable section
namespace SixRig

variable {H : Type} [AddCommGroup H] {W w M : ℕ} {δ : ℝ}

def law (g : ℕ → H) := ∀ a b c d, pr a → pr b → pr c → pr d →
    a+b=c+d → g a+g b=g c+g d

def pair (g : ℕ → H) (s : ℕ) : H := by
  classical
  exact if h : ∃ v, ∃ a b, pr a ∧ pr b ∧ a+b=s ∧ g a+g b=v then h.choose else 0

lemma pair_eq {g : ℕ → H} (hg : law g) {s a b : ℕ} (ha : pr a) (hb : pr b) (e : a+b=s) :
    pair g s = g a+g b := by
  classical
  have h : ∃ v, ∃ x y, pr x ∧ pr y ∧ x+y=s ∧ g x+g y=v := ⟨_,a,b,ha,hb,e,rfl⟩
  rw [pair,dif_pos h]
  obtain ⟨x,y,hx,hy,he,hv⟩ := h.choose_spec
  exact hv.symm.trans (hg _ _ _ _ hx hy ha hb (he.trans e.symm))

def color (g : ℕ → H) (s x : ℕ) := g x + pair g (s-x)

def hit (W : ℕ) (d : ℝ) (f : ℕ → H) (X Y : Finset ℕ) :=
  ∀ A B, A ⊆ X → B ⊆ Y → d ≤ mass W A → d ≤ mass W B →
    ∃ a ∈ A, ∃ b ∈ B, f a = f b

lemma bridge {d : ℝ} {f : ℕ → H} {X Y Z : Finset ℕ}
    (hx : hit W d f X Z) (hy : hit W d f Y Z) (hz : 2*d ≤ mass W Z) :
    hit W d f X Y := by
  classical
  intro A B hA hB ha hb
  let P (z : ℕ) := ∃ a ∈ A, f a = f z
  have h : mass W (Z.filter (fun z => ¬ P z)) < d := by
    by_contra! he
    obtain ⟨a,h1,z,h2,h3⟩ := hx _ _ hA (filter_subset _ _) ha he
    exact (mem_filter.mp h2).2 ⟨a,h1,h3⟩
  have h' : d ≤ mass W (Z.filter P) := by linarith [msplit W Z P]
  obtain ⟨b,h1,z,h2,h3⟩ := hy _ _ hB (filter_subset _ _) hb h'
  obtain ⟨a,ha,he⟩ := (mem_filter.mp h2).2
  exact ⟨a,ha,b,h1,he.trans h3.symm⟩

open scoped Classical in
lemma dominant {d : ℝ} {f : ℕ → H} {X : Finset ℕ} (hd : 0 < d)
    (hx : hit W d f X X) (hm : 3*d ≤ mass W X) :
    ∃ v : H, d ≤ mass W (X.filter fun x => f x = v) := by
  classical
  let S := X.powerset.filter (fun A => d ≤ mass W A)
  have hh : S.Nonempty := ⟨X,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,by linarith⟩⟩
  obtain ⟨A,hA,hmin⟩ := S.exists_min_image (fun A => (A.image f).card) hh
  obtain ⟨hsub,hma⟩ := mem_filter.mp hA
  have hsub' := mem_powerset.mp hsub
  have hne : (A.image f).Nonempty := by
    apply Nonempty.image
    by_contra! h
    simp [h,mass] at hma
    linarith
  obtain ⟨v,hv⟩ := hne
  let P := fun n => f n ∈ A.image f
  let Q := fun n => f n = v
  have he : mass W (X.filter (fun n => ¬ P n)) < d := by
    by_contra! he
    obtain ⟨a,ha,b,hb,heq⟩ := hx _ _ hsub' (filter_subset _ _) hma he
    exact (mem_filter.mp hb).2 (mem_image.mpr ⟨a,ha,heq⟩)
  have he' : mass W ((X.filter P).filter (fun n => ¬ Q n)) < d := by
    by_contra! he'
    have hmi := hmin _ (mem_filter.mpr ⟨mem_powerset.mpr
      ((filter_subset _ _).trans (filter_subset _ _)),he'⟩)
    apply (not_lt_of_ge hmi)
    apply card_lt_card
    constructor
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp (mem_filter.mp hx).1).2
    · intro hs
      obtain ⟨x,hx,hxv⟩ := mem_image.mp (hs hv)
      exact (mem_filter.mp hx).2 hxv
  have hle : mass W ((X.filter P).filter Q) ≤ mass W (X.filter Q) := by
    apply mono
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩
  exact ⟨v,show d ≤ mass W (X.filter Q) by linarith [msplit W X P,msplit W (X.filter P) Q]⟩
end SixRig
end
end

section
open Finset
open scoped Classical
noncomputable section
namespace SixRig
variable {H : Type} [AddCommGroup H] {w M : ℕ} {δ : ℝ} {g : ℕ → H}

lemma common (hw : 5 ≤ w) (hm : 0 < M) (hd : 0 < δ) (hδ : δ ≤ 1/1000)
    (mod : Model (wheel w) M δ) (hg : law g) (s : ℕ) (hs : s % 6 = 3)
    (hl : 3*(wheel w*M) ≤ s) (hu : s ≤ 7*(wheel w*M)) :
    ∃ v : H, ∀ b, cls (wheel w) b →
      mass (wheel w) ((box (wheel w) b M).filter fun x => color g s x ≠ v) < 32*δ*M := by
  let W := wheel w
  let d : ℝ := 32*δ*M
  have hd0 : 0 < d := by unfold d; positivity
  have heavy (b : ℕ) (hb : cls W b) : 3*d ≤ mass W (box W b M) := by
    apply le_trans _ (mod.large b hb)
    unfold d
    nlinarith [Nat.cast_nonneg (α:=ℝ) M]
  have step (a b : ℕ) (ha : cls W a) (hb : cls W b) (hc : cls W ((s-a-b) % W)) :
      hit W d (color g s) (box W a M) (box W b M) := by
    intro A B hA hB h1 h2
    obtain ⟨x,hx,y,hy,z,hz,e⟩ := mod.plus a b s ha hb hc hl hu A B hA hB h1 h2
    have px := pB (div6 hw) ha (hA hx)
    have py := pB (div6 hw) hb (hB hy)
    refine ⟨x,hx,y,hy,?_⟩
    unfold color
    rw [pair_eq hg py hz (by omega : y+z=s-x),pair_eq hg px hz (by omega : x+z=s-y)]
    abel
  have all (a b : ℕ) (ha : cls W a) (hb : cls W b) :
      hit W d (color g s) (box W a M) (box W b M) := by
    have hw' := Nat.le_mul_of_pos_right (wheel w) hm
    obtain ⟨c,hc,h1,h2⟩ := mixcls hw ha hb hs (by omega)
    exact bridge (step a c ha hc h1) (step b c hb hc h2) (by linarith [heavy c hc])
  obtain ⟨a,ha,_⟩ := avoid (A:=0) (B:=0) hw (by decide) (by decide)
  obtain ⟨v,hv⟩ := dominant hd0 (all a a ha ha) (heavy a ha)
  refine ⟨v,?_⟩
  intro b hb
  by_contra! he
  obtain ⟨x,hx,y,hy,hxy⟩ := all a b ha hb _ _ (filter_subset _ _) (filter_subset _ _) hv he
  exact (mem_filter.mp hy).2 (hxy.symm.trans (mem_filter.mp hx).2)

def totals (N : ℕ) := (Icc (3*N) (7*N)).filter fun s => s % 6=3
lemma totals_size (N : ℕ) : (totals N).card ≤ 8*N+1 :=
  le_trans (card_le_card (show totals N ⊆ range (8*N+1) from by
    intro s hs
    have h := mem_Icc.mp (mem_filter.mp hs).1
    exact mem_range.mpr (by omega))) (card_range _).le

def miss (g : ℕ → H) (f : ℕ → H) (N x : ℕ) :=
  (totals N).filter fun s => color g s x ≠ f s

lemma few {W N b : ℕ} {f : ℕ → H} (hn : 0 < N) {η d : ℝ} (hη : 0 < η) (hd : 0 ≤ d)
    (hf : ∀ s ∈ totals N,
      mass W ((box W b M).filter fun x => color g s x ≠ f s) ≤ d) :
    η * mass W ((box W b M).filter fun x => η*N < ((miss g f N x).card : ℝ)) ≤ 9*d := by
  let A := box W b M
  let B := A.filter fun x => η*N < ((miss g f N x).card : ℝ)
  have sub : B ⊆ A := filter_subset _ _
  have h1 : (η*N) * mass W B ≤ ∑ x ∈ A, ((miss g f N x).card : ℝ)*wt W x := by
    rw [mass,mul_sum]
    refine (sum_le_sum (s:=B) (g:=fun x => ((miss g f N x).card:ℝ)*wt W x) ?_).trans ?_
    · intro x hx
      exact mul_le_mul_of_nonneg_right (mem_filter.mp hx).2.le (wt0 _ _)
    · exact sum_le_sum_of_subset_of_nonneg sub fun x _ _ => mul_nonneg (by positivity) (wt0 _ _)
  have h2 : (∑ x ∈ A, ((miss g f N x).card : ℝ)*wt W x) =
      ∑ s ∈ totals N, mass W (A.filter fun x => color g s x ≠ f s) := by
    simp only [mass,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    rfl
  have h3 := sum_le_sum hf
  rw [sum_const,nsmul_eq_mul] at h3
  have h4 : ((totals N).card:ℝ) ≤ 9*N := by
    exact_mod_cast (show (totals N).card ≤ 9*N by have := totals_size N; omega)
  have h5 := h1.trans (h2.le.trans (h3.trans (mul_le_mul_of_nonneg_right h4 hd)))
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<N by positivity)
  change η * mass W B * N ≤ _
  linarith
end SixRig
end
end

section
open Finset
open scoped Classical
noncomputable section
namespace SixRig
variable {H : Type} [AddCommGroup H] {w M N : ℕ} {δ η : ℝ} {g f : ℕ → H}

def good (g f : ℕ → H) (N : ℕ) (η : ℝ) (x : ℕ) :=
  ¬ η*N < ((miss g f N x).card:ℝ)

lemma find_f (hw : 5 ≤ w) (hm : 0 < M) (hd : 0 < δ) (hδ : δ ≤ 1/1000)
    (mod : Model (wheel w) M δ) (hg : law g) (hη : 0 < η) (hηδ : 30000*δ ≤ η) :
    ∃ f : ℕ → H, ∀ b, cls (wheel w) b →
      mass (wheel w) ((box (wheel w) b M).filter (fun x => ¬good g f (wheel w*M) η x)) ≤ (M:ℝ)/100 := by
  let W := wheel w
  let N := W*M
  have hh (s : ℕ) : ∃ v : H, s ∈ totals N → ∀ b, cls W b →
      mass W ((box W b M).filter fun x => color g s x ≠ v) ≤ 32*δ*M := by
    by_cases h : s ∈ totals N
    · obtain ⟨hh,hs⟩ := mem_filter.mp h
      obtain ⟨v,hv⟩ := common hw hm hd hδ mod hg s hs (mem_Icc.mp hh).1 (mem_Icc.mp hh).2
      exact ⟨v,fun _ b hb => (hv b hb).le⟩
    · exact ⟨0,fun hs => (h hs).elim⟩
  choose f hf using hh
  refine ⟨f,?_⟩
  intro b hb
  have hN : 0 < N := Nat.mul_pos (wpos _) hm
  have ht := few (M:=M) (W:=W) (g:=g) (f:=f) (b:=b) (d:=32*δ*M) hN hη
    (by positivity) (fun s hs => hf s hs b hb)
  simp only [good,not_not]
  apply le_of_mul_le_mul_left _ hη
  refine ht.trans ?_
  have hi := mul_le_mul_of_nonneg_right hηδ (Nat.cast_nonneg (α:=ℝ) M)
  linarith [mul_nonneg hd.le (Nat.cast_nonneg (α:=ℝ) M)]

def shiftbad (g f : ℕ → H) (N q : ℕ) :=
  ((Icc (4*N) (5*N)).filter fun t => t % 6=4).filter fun t => pair g t + g q ≠ f (t+q)

lemma six {q : ℕ} (hq : pr q) : q % 6=5 := by
  obtain ⟨_,⟨k,h⟩,e⟩ := hq
  omega

lemma shift_bound {q : ℕ} (hq : pr q) (hg : law g) (hqN : q ≤ N)
    {x y z : ℕ} (px : pr x) (py : pr y) (pz : pr z)
    (hx : x ≤ N) (hy : y ≤ N) (hz : z ≤ N)
    (gx : good g f N η x) (gy : good g f N η y) (gz : good g f N η z)
    (e : x+y=q+z) : ((shiftbad g f N q).card : ℝ) ≤ 3*η*N := by
  let B := shiftbad g f N q
  let U := B.filter fun t => t+q ∈ miss g f N x
  let V := B.filter fun t => t+y ∈ miss g f N y
  let Z := B.filter fun t => t+y ∈ miss g f N z
  have hsub : B ⊆ U ∪ V ∪ Z := by
    intro t ht
    obtain ⟨h1,h2⟩ := mem_filter.mp ht
    obtain ⟨h1,h3⟩ := mem_filter.mp h1
    obtain ⟨h4,h5⟩ := mem_Icc.mp h1
    have sq := six hq
    have sy := six py
    have hq' : t+q ∈ totals N := mem_filter.mpr ⟨mem_Icc.mpr (by omega),by omega⟩
    have hy' : t+y ∈ totals N := mem_filter.mpr ⟨mem_Icc.mpr (by omega),by omega⟩
    by_cases ex : color g (t+q) x = f (t+q)
    · by_cases ey : color g (t+y) y = f (t+y)
      · by_cases ez : color g (t+y) z = f (t+y)
        · exfalso
          apply h2
          have h := hg _ _ _ _ px py hq pz e
          unfold color at ex ey ez
          rw [Nat.add_sub_cancel] at ey
          rw [show t+y-z=t+q-x by omega] at ez
          rw [← ex, show g q = g x + g y - g z from eq_sub_of_add_eq h.symm,
            show pair g t = g z + pair g (t+q-x) - g y by rw [ez,← ey]; abel]
          abel
        · exact mem_union_right _ (mem_filter.mpr ⟨ht,mem_filter.mpr ⟨hy',ez⟩⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ht,mem_filter.mpr ⟨hy',ey⟩⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ht,mem_filter.mpr ⟨hq',ex⟩⟩))
  have aux (a b : ℕ) (h : good g f N η a) :
      ((B.filter fun t => t+b ∈ miss g f N a).card:ℝ) ≤ η*N := by
    refine le_trans ?_ (le_of_not_gt h)
    exact_mod_cast card_le_card_of_injOn (fun t : ℕ => t+b)
      (show Set.MapsTo (fun t : ℕ => t+b) (↑(B.filter fun t => t+b ∈ miss g f N a)) (↑(miss g f N a))
        from fun _ ht => (mem_filter.mp ht).2)
      (fun _ _ _ _ he => Nat.add_right_cancel he)
  have hc : B.card ≤ U.card+V.card+Z.card :=
    (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have hc' : (B.card:ℝ) ≤ U.card+V.card+Z.card := by exact_mod_cast hc
  change (B.card:ℝ) ≤ _
  linarith [show (U.card:ℝ) ≤ η*N from aux x q gx,show (V.card:ℝ) ≤ η*N from aux y y gy,
    show (Z.card:ℝ) ≤ η*N from aux z y gz]

lemma shifted (hw : 5 ≤ w) (hm : 0 < M) (hδ : δ ≤ 1/1000)
    (mod : Model (wheel w) M δ) (hg : law g)
    (hf : ∀ b, cls (wheel w) b →
      mass (wheel w) ((box (wheel w) b M).filter (fun x => ¬good g f (wheel w*M) η x)) ≤ (M:ℝ)/100)
    {q : ℕ} (hq : pr q) (hqM : q^2 < M) :
    ((shiftbad g f (wheel w*M) q).card:ℝ) ≤ 3*η*(wheel w*M:ℕ) := by
  let W := wheel w
  let P := good g f (W*M) η
  obtain ⟨a,b,c,ha,hb,hc,he⟩ := signedcls hw hq
  have sm (t : ℕ) (ht : cls W t) : (M:ℝ)/10 ≤ mass W ((mini W t M).filter P) := by
    have hle : mass W ((mini W t M).filter fun x => ¬ P x) ≤ (M:ℝ)/100 := by
      refine le_trans (mono ?_) (hf t ht)
      intro x hx
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩
    have hmin : (M:ℝ)/8 ≤ mass W (mini W t M) := mod.small t ht
    linarith [msplit W (mini W t M) P,Nat.cast_nonneg (α:=ℝ) M]
  have bg : (9:ℝ)/10*M ≤ mass W ((box W c M).filter P) := by
    have hl : (1-δ)*M ≤ mass W (box W c M) := mod.large c hc
    have hl' : mass W ((box W c M).filter fun x => ¬ P x) ≤ (M:ℝ)/100 := hf c hc
    nlinarith [msplit W (box W c M) P,Nat.cast_nonneg (α:=ℝ) M]
  obtain ⟨x,hx,y,hy,z,hz,e⟩ := mod.minus a b c q ha hb hc he hqM _ _ _
    (filter_subset _ _) (filter_subset _ _) (filter_subset _ _) (sm a ha) (sm b hb) bg
  have xB := (mem_filter.mp (mem_filter.mp hx).1).1
  have yB := (mem_filter.mp (mem_filter.mp hy).1).1
  have zB := (mem_filter.mp hz).1
  have hub : q ≤ wheel w*M := by
    have := Nat.le_mul_of_pos_left M (wpos w)
    have : q ≤ q^2 := Nat.le_self_pow (by decide) _
    omega
  exact shift_bound hq hg hub (pB (div6 hw) ha xB) (pB (div6 hw) hb yB) (pB (div6 hw) hc zB)
    (inB xB).1.2 (inB yB).1.2 (inB zB).1.2
    (mem_filter.mp hx).2 (mem_filter.mp hy).2 (mem_filter.mp hz).2 e
end SixRig
end
end

section
open Finset
open scoped Classical
noncomputable section
namespace SixRig
variable {H : Type} [AddCommGroup H] {N p : ℕ} {g f : ℕ → H}

lemma align (hp : pr p) (hn : 100*(p+1) < N) (h6 : 6 ∣ N)
    (η : ℝ) (hη : ((p:ℝ)+1)*η = 1/1000)
    (h : ∀ q, q = 5 ∨ q = 11 ∨ q = p → ((shiftbad g f N q).card:ℝ) ≤ 3*η*N) :
    g p = g 5 + ((p-5)/6) • (g 11 - g 5) := by
  let U := shiftbad g f N 5 ∪ shiftbad g f N 11 ∪ shiftbad g f N p
  have hU : (U.card:ℝ) ≤ 9*η*N := by
    have h1 : U.card ≤ (shiftbad g f N 5).card + (shiftbad g f N 11).card + (shiftbad g f N p).card :=
      (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    have h2 : (U.card:ℝ) ≤ (shiftbad g f N 5).card + (shiftbad g f N 11).card +
        (shiftbad g f N p).card := by exact_mod_cast h1
    linarith [h 5 (by simp),h 11 (by simp),h p (by simp)]
  let t (i j : ℕ) := 4*N+4+6*i+6*j
  let A (j : ℕ) := (range (N/12)).filter fun i => t i j ∈ U
  have ha (j : ℕ) : (A j).card ≤ U.card := by
    apply card_le_card_of_injOn (fun i => t i j)
    · exact fun _ hi => (mem_filter.mp hi).2
    · intro i _ i' _ he
      dsimp [t] at he
      omega
  have hc : ((range (p+1)).biUnion A).card < (range (N/12)).card := by
    apply lt_of_le_of_lt card_biUnion_le
    apply lt_of_le_of_lt (sum_le_sum (s:=range (p+1)) (fun j _ => ha j))
    rw [sum_const,smul_eq_mul,card_range,card_range]
    have h1 : (N:ℝ) ≤ 24*↑(N/12:ℕ) := by exact_mod_cast (show N ≤ 24*(N/12) by omega)
    have h2 := mul_le_mul_of_nonneg_left hU (show 0 ≤ (p:ℝ)+1 by positivity)
    have h3 := congrArg (fun r : ℝ => 9*r*N) hη
    have h4 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
    have h5 : ((p:ℝ)+1)*U.card < ↑(N/12:ℕ) := by linarith
    exact_mod_cast h5
  obtain ⟨i,hi,ho⟩ := exists_mem_notMem_of_card_lt_card hc
  have hi' := mem_range.mp hi
  have ok (j) (hj : j ≤ p) (q : ℕ) (hq : q = 5 ∨ q = 11 ∨ q = p) :
      pair g (t i j) + g q = f (t i j + q) := by
    by_contra he
    have hb : t i j ∈ shiftbad g f N q := by
      apply mem_filter.mpr
      refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ?_,?_⟩,he⟩ <;> dsimp [t] <;> omega
    apply ho
    refine mem_biUnion.mpr ⟨j,mem_range.mpr (by omega),mem_filter.mpr ⟨hi,?_⟩⟩
    rcases hq with rfl|rfl|rfl
    · exact mem_union_left _ (mem_union_left _ hb)
    · exact mem_union_left _ (mem_union_right _ hb)
    · exact mem_union_right _ hb
  have step (j : ℕ) (hj : j ≤ p) :
      pair g (t i j) = pair g (t i 0) + j • (g 11 - g 5) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have e := ok (j+1) hj 5 (by simp)
      rw [show t i (j+1)+5=t i j+11 by dsimp [t]; omega,
        ← ok j (by omega) 11 (by simp),ih (by omega)] at e
      rw [succ_nsmul,← add_left_inj (g 5),e]
      abel
  have hp' := six hp
  have e := ok 0 (by omega) p (by simp)
  rw [show t i 0+p = t i ((p-5)/6)+5 by dsimp [t]; omega,
    ← ok _ (by omega) 5 (by simp),step ((p-5)/6) (by omega)] at e
  apply add_left_cancel (a:=pair g (t i 0))
  rw [e]
  abel

theorem rigidity (g : ℕ → H) (hg : law g) (p : ℕ) (hp : pr p) :
    g p = g 5 + ((p-5)/6) • (g 11 - g 5) := by
  let η := 1 / (1000*((p:ℝ)+1))
  let δ := η/30000
  have hη : 0 < η := by unfold η; positivity
  have hd : 0 < δ := by unfold δ; positivity
  have hη1 : η ≤ 1 := by unfold η; rw [div_le_iff₀ (by positivity)]; linarith [Nat.cast_nonneg (α:=ℝ) p]
  have hδ : δ ≤ 1/1000 := by unfold δ; linarith
  obtain ⟨w,M,hw,hM,mod⟩ := assemble hd (by linarith) (100*(p+1)+p^2+121)
  obtain ⟨f,hf⟩ := find_f hw (by omega) hd hδ mod hg hη (by unfold δ; linarith)
  have hN := Nat.le_mul_of_pos_left M (wpos w)
  apply align (g:=g) (f:=f) (N:=wheel w*M) hp (by omega) (dvd_mul_of_dvd_left (div6 hw) M) η
    (by unfold η; field_simp)
  intro q hq
  apply shifted hw (by omega) hδ mod hg hf
  · rcases hq with rfl|rfl|rfl
    · exact ⟨by decide,⟨2,rfl⟩,rfl⟩
    · exact ⟨by decide,⟨5,rfl⟩,rfl⟩
    · exact hp
  · rcases hq with rfl|rfl|rfl <;> omega
end SixRig
end
end

theorem Conjectures.Goldbach.AgfGringFiveModSixTwoParamRigidity : (by
  classical
  exact ∀ (H : Type) [AddCommGroup H] (g : ℕ → H),
    (∀ p₁ q₁ p₂ q₂ : ℕ,
      p₁.Prime → q₁.Prime → p₂.Prime → q₂.Prime →
      Odd p₁ → Odd q₁ → Odd p₂ → Odd q₂ →
      p₁ % 3 = 2 → q₁ % 3 = 2 → p₂ % 3 = 2 → q₂ % 3 = 2 →
      p₁ + q₁ = p₂ + q₂ →
      g p₁ + g q₁ = g p₂ + g q₂) →
    ∀ p : ℕ, p.Prime → Odd p → p % 3 = 2 →
      g p = g 5 + ((p - 5) / 6) • (g 11 - g 5)) := by
  intro H inst g h p hp ho he
  apply SixRig.rigidity g _ p ⟨hp,ho,he⟩
  intro a b c d ha hb hc hd
  exact h a b c d ha.1 hb.1 hc.1 hd.1 ha.2.1 hb.2.1 hc.2.1 hd.2.1
    ha.2.2 hb.2.2 hc.2.2 hd.2.2
