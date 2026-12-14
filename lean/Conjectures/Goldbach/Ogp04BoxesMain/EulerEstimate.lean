import Conjectures.Goldbach.Ogp04BoxesMain.SpectralEstimate

/- Deck -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical


def deck (P : Finset G) (r : ℕ) := gDivisors (∏ p ∈ P, p^r)

lemma deck_mem {P : Finset G} (hp : ∀ p ∈ P, IsPrimaryPrime p) {d : G} {r : ℕ} :
    d ∈ deck P r ↔ IsPrimary d ∧ gPrimeFactors d ⊆ P ∧ ∀ p ∈ P, gVal d p ≤ r := by
  let u := ∏ p ∈ P, p^r
  have hu : u ≠ 0 := prod_ne_zero_iff.mpr fun p h => pow_ne_zero _ (hp p h).2.ne_zero
  rw [deck,mem_gDivisors]
  constructor
  · rintro ⟨_,hd,hdiv⟩
    have hd0 := isPrimary_ne_zero hd
    have hb (p : G) (hq : IsPrimaryPrime p) : gVal d p ≤ if p ∈ P then r else 0 := by
      have h := (pow_dvd_iff_le_gVal hu hq.2 _).mp ((pow_gVal_dvd hd0 hq.2).trans hdiv)
      unfold u at h
      rwa [gVal_prod_prime_pows hp (fun _ => r) hq] at h
    refine ⟨hd,?_,fun p h => by simpa only [ite_eq_left h] using hb p (hp p h)⟩
    intro p h
    obtain ⟨_,hq,hd⟩ := mem_gPrimeFactors.mp h
    have hh := ((gVal_pos_iff hd0 hq.2).mpr hd).trans_le (hb p hq)
    split at hh
    · assumption
    · omega
  · rintro ⟨hd,hs,hv⟩
    have hd0 := isPrimary_ne_zero hd
    refine ⟨hu,hd,(associated_prod_gPrimeFactors _ hd0).dvd.trans ?_⟩
    refine Dvd.dvd.trans ?_ (prod_dvd_prod_of_subset _ _ (fun p => p^r) hs)
    exact prod_dvd_prod_of_dvd _ _ fun p h => pow_dvd_pow p (hv p (hs h))

lemma deck_covers {P : Finset G} (hp : ∀ p ∈ P, IsPrimaryPrime p) (Y : ℝ) :
    Covers (deck P (⌊2*Y⌋₊+1)) P Y := by
  constructor
  · intro d hd
    obtain ⟨hd,hs,_⟩ := (deck_mem hp).mp hd
    exact ⟨hd,hs⟩
  intro d hd
  obtain ⟨hd,hs⟩ := mem_filter.mp hd
  obtain ⟨hd,hb⟩ := mem_gPrimaryBall.mp hd
  refine (deck_mem hp).mpr ⟨hd,hs,?_⟩
  intro p h
  have h0 := isPrimary_ne_zero hd
  have h1 := gnorm_le_of_dvd h0 (pow_gVal_dvd h0 (hp p h).2)
  rw [gnorm_pow] at h1
  exact (Nat.lt_two_pow_self (n:=gVal d p)).le.trans
    ((Nat.pow_le_pow_left (gnorm_prime_ge_two (hp p h).2) _).trans (h1.trans (hb.trans (Nat.le_succ _))))

lemma deck_empty (r : ℕ) : deck ∅ r = {1} := by rw [deck,prod_empty,gDivisors_one]

lemma deck_copy {P : Finset G} (hP : ∀ p ∈ P, IsPrimaryPrime p)
    {p : G} (hp : IsPrimaryPrime p) (hn : p ∉ P) {r : ℕ} {d : G} (hd : d ∈ deck P r)
    (i : ℕ) :
    IsCoprime (p^i) d ∧ gVal (primary (p^i*d)) p = i := by
  obtain ⟨hd,hs,_⟩ := (deck_mem hP).mp hd
  have h0 := isPrimary_ne_zero hd
  have hv := gVal_eq_zero_of_not_mem h0 hp (fun h => hn (hs h))
  constructor
  · have hcp : gCoprime p d := by
      refine ⟨hp.2.ne_zero,h0,disjoint_left.mpr ?_⟩
      intro q hq h
      rw [gPrimeFactors_prime hp,mem_singleton] at hq
      exact hn (hq ▸ hs h)
    exact ((gCoprime_iff_isCoprime hp.2.ne_zero h0).mp hcp).pow_left
  rw [gVal_primary (mul_ne_zero (pow_ne_zero _ hp.2.ne_zero) h0) hp.2,
    gVal_mul (pow_ne_zero _ hp.2.ne_zero) h0 hp.2,hv,gVal_pow hp.2.ne_zero hp.2,gVal_self_of_prime hp.2]
  simp

lemma deck_sum {P : Finset G} (hP : ∀ p ∈ P, IsPrimaryPrime p)
    {p : G} (hp : IsPrimaryPrime p) (hn : p ∉ P) (r : ℕ) (f : G → ℂ) :
    (∑ z ∈ deck (insert p P) r, f z) =
      ∑ i ∈ range (r+1), ∑ d ∈ deck P r, f (primary (p^i*d)) := by
  let Q := insert p P
  have hQ : ∀ q ∈ Q, IsPrimaryPrime q := by
    intro q h
    rcases mem_insert.mp h with rfl|h
    · exact hp
    · exact hP _ h
  have h0 {d : G} (h : d ∈ deck P r) := isPrimary_ne_zero ((deck_mem hP).mp h).1
  rw [← sum_product']
  symm
  apply sum_bij (fun a _ => primary (p^a.1*a.2))
  · rintro ⟨i,d⟩ h
    obtain ⟨hi,hd⟩ := mem_product.mp h
    have hd' := (mem_gDivisors.mp hd).2.2
    rw [deck,mem_gDivisors,prod_insert hn]
    exact ⟨mul_ne_zero (pow_ne_zero _ hp.2.ne_zero) (mem_gDivisors.mp hd).1,
      isPrimary_primary (mul_ne_zero (pow_ne_zero _ hp.2.ne_zero) (h0 hd)),
      (primary_associated _).dvd.trans (mul_dvd_mul (pow_dvd_pow p
        (Nat.le_of_lt_succ (mem_range.mp hi))) hd')⟩
  · rintro ⟨i,d⟩ h ⟨j,e⟩ h' he
    have hd : d ∈ deck P r := (mem_product.mp h).2
    have he' : e ∈ deck P r := (mem_product.mp h').2
    change primary (p^i*d) = primary (p^j*e) at he
    have hij := (deck_copy hP hp hn hd i).2
    rw [he,(deck_copy hP hp hn he' j).2] at hij
    subst j
    obtain ⟨u,hu⟩ := associated_iff_primary_eq.mpr he
    rw [mul_assoc] at hu
    have hde := primary_unique ((deck_mem hP).mp hd).1 ((deck_mem hP).mp he').1
      ⟨u,mul_left_cancel₀ (pow_ne_zero _ hp.2.ne_zero) hu⟩
    rw [hde]
  · intro a ha
    obtain ⟨hd,hs,hv⟩ := (deck_mem hQ).mp ha
    have hd0 := isPrimary_ne_zero hd
    let i := gVal a p
    have hi : i ≤ r := hv p (mem_insert_self _ _)
    obtain ⟨b,hb⟩ := pow_gVal_dvd hd0 hp.2
    have hb0 : b ≠ 0 := right_ne_zero_of_mul (show p^i*b ≠ 0 by rw [← hb]; exact hd0)
    have hpi := pow_ne_zero i hp.2.ne_zero
    have hmul (q : G) (hq : IsPrimaryPrime q) :
        gVal a q = i*gVal p q + gVal b q := by
      have he := gVal_mul hpi hb0 hq.2
      rw [← hb,gVal_pow hp.2.ne_zero hq.2] at he
      exact he
    have hv0 : gVal b p = 0 := by
      have he := hmul p hp
      rw [gVal_self_of_prime hp.2] at he
      unfold i at he
      omega
    have hb' : primary b ∈ deck P r := by
      refine (deck_mem hP).mpr ⟨isPrimary_primary hb0,?_,?_⟩
      · rw [gPrimeFactors_primary]
        intro q hq
        have ha' : q ∈ gPrimeFactors a := by
          rw [hb,gPrimeFactors_mul hpi hb0]
          exact mem_union_right _ hq
        rcases mem_insert.mp (hs ha') with rfl|hh
        · have hh := (gVal_pos_iff hb0 hp.2).mpr (mem_gPrimeFactors.mp hq).2.2
          omega
        · exact hh
      · intro q hq
        rw [gVal_primary hb0 (hP q hq).2]
        exact (Nat.le_add_left _ _).trans ((hmul q (hP q hq)).symm.le.trans (hv q (mem_insert_of_mem hq)))
    exact ⟨(i,primary b),mem_product.mpr ⟨mem_range.mpr (by omega),hb'⟩,by
      change primary (p^i*primary b) = a
      rw [primary_mul_primary_right,← hb,primary_eq_self hd]⟩
  · exact fun _ _ => rfl

end B2.Polar
end

/- Euler -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical


def atom (F : G → ℂ) (t : ℝ) (d : G) := F d * sig t d / (N d:ℂ)
def moment (F : G → ℂ) (t : ℝ) (d : G) := atom F t d * (log (N d):ℂ)
def mainP (F : G → ℂ) (t : ℝ) (P : Finset G) := ∑ p ∈ P, moment F t p
def series (F : G → ℂ) (t : ℝ) (r : ℕ) (P : Finset G) := ∑ d ∈ deck P r, atom F t d
def derivS (F : G → ℂ) (t : ℝ) (r : ℕ) (P : Finset G) := ∑ d ∈ deck P r, moment F t d
def errS (F : G → ℂ) (t : ℝ) (r : ℕ) (P : Finset G) :=
  derivS F t r P - series F t r P * mainP F t P
def factorS (F : G → ℂ) (t : ℝ) (r : ℕ) (p : G) :=
  ∑ i ∈ range (r+1), atom F t (p^i)
def factorD (F : G → ℂ) (t : ℝ) (r : ℕ) (p : G) :=
  ∑ i ∈ range (r+1), moment F t (p^i)

lemma moment_eq (F : G → ℂ) (t : ℝ) (S : Finset G) :
    ∑ z ∈ S, moment F t z = sp S (logCoeff F) t := by
  unfold sp
  exact sum_congr rfl fun z _ => by unfold logCoeff moment atom; push_cast; ring

lemma atom_one {F : G → ℂ} (hu : ∀ u, IsUnit u → F u = 1) (t : ℝ) : atom F t 1 = 1 := by
  simp [atom,hu 1 isUnit_one,sig,norm_nat,gnorm_one]

lemma atom_size {F : G → ℂ} (hf : Mult F) (t : ℝ) {p : G} (hp : p ≠ 0) (i : ℕ) :
    ‖atom F t (p^i)‖ ≤ (1/N p)^i := by
  have hn : N (p^i) = N p ^ i := by rw [norm_nat,norm_nat,gnorm_pow,Nat.cast_pow]
  rw [atom,norm_div,norm_mul,sig_one,mul_one,Complex.norm_real,
    Real.norm_of_nonneg (npos (pow_ne_zero _ hp)).le,hn,div_pow,one_pow]
  exact div_le_div_of_nonneg_right (hf.2.1 _) (pow_nonneg (npos hp).le _)

lemma atom_mul {F : G → ℂ} (hf : Mult F) (hu : ∀ u, IsUnit u → F u = 1)
    (t : ℝ) {p d : G} (hp : p ≠ 0) (hd : d ≠ 0) (hc : IsCoprime p d) :
    atom F t (primary (p*d)) = atom F t p * atom F t d ∧
    moment F t (primary (p*d)) = atom F t p * moment F t d + moment F t p * atom F t d := by
  have he : N (primary (p*d)) = N p * N d := by rw [norm_nat,gnorm_primary,← norm_nat,nmul]
  have he' : sig t (primary (p*d)) = sig t p * sig t d := by
    unfold sig
    rw [he,log_mul (npos hp).ne' (npos hd).ne',← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hh : F (primary (p*d)) = F p * F d :=
    (invariant hf hu (primaryUnit_isUnit _) _).trans (hf.2.2 p d hp hd hc)
  have ha : atom F t (primary (p*d)) = atom F t p * atom F t d := by
    unfold atom
    rw [he,he',hh,Complex.ofReal_mul]
    ring
  refine ⟨ha,?_⟩
  unfold moment
  rw [he,ha,log_mul (npos hp).ne' (npos hd).ne',Complex.ofReal_add]
  ring

lemma series_step {F : G → ℂ} (hf : Mult F) (hu : ∀ u, IsUnit u → F u = 1)
    (t : ℝ) (r : ℕ) {P : Finset G} (hP : ∀ q ∈ P, IsPrimaryPrime q)
    {p : G} (hp : IsPrimaryPrime p) (hn : p ∉ P) :
    series F t r (insert p P) = factorS F t r p * series F t r P ∧
    errS F t r (insert p P) = factorS F t r p * errS F t r P +
      (factorD F t r p - factorS F t r p * moment F t p) * series F t r P := by
  have hi (i : ℕ) (d : G) (hd : d ∈ deck P r) := atom_mul hf hu t
    (pow_ne_zero i hp.2.ne_zero) (isPrimary_ne_zero ((deck_mem hP).mp hd).1)
    (deck_copy hP hp hn hd i).1
  have he : series F t r (insert p P) = factorS F t r p * series F t r P := by
    unfold series factorS
    rw [deck_sum hP hp hn,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun d hd => (hi i d hd).1
  have hd : derivS F t r (insert p P) = factorS F t r p * derivS F t r P +
      factorD F t r p * series F t r P := by
    unfold derivS factorS factorD series
    rw [deck_sum hP hp hn,sum_mul,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun d hd => (hi i d hd).2
  refine ⟨he,?_⟩
  unfold errS mainP
  rw [hd,he,sum_insert hn]
  ring

end B2.Polar
end

/- Factors -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical


lemma power_tail {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1/2) (r : ℕ) :
    (∑ j ∈ range r, ((j:ℝ)+2)*q^(j+2)) + (2*(r:ℝ)+6)*q^(r+2) ≤ 6*q^2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ,show r+1+2 = r+2+1 by omega,pow_succ q (r+2)]
    push_cast
    have h1 := mul_le_mul_of_nonneg_right hq' (show 0 ≤ (2*((r:ℝ)+1)+6)*q^(r+2) by positivity)
    linarith only [ih,h1]

lemma factor_tails {F : G → ℂ} (hf : Mult F) (hu : ∀ u, IsUnit u → F u = 1)
    (t : ℝ) {p : G} (hp : Prime p) {r : ℕ} (hr : 1 ≤ r) :
    ‖factorS F t r p - (1+atom F t p)‖ ≤ 6*(1/N p)^2 ∧
    ‖factorD F t r p - moment F t p‖ ≤ 6*(1/N p)^2*log (N p) := by
  have hn := p_two hp
  have hn0 := npos hp.ne_zero
  have hl := log_nonneg (by linarith : 1 ≤ N p)
  let q := 1/N p
  have hq : 0 ≤ q := by unfold q; positivity
  have hq' : q ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hn
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hs : ∑ j ∈ range n, ((j:ℝ)+2)*q^(j+2) ≤ 6*q^2 :=
    (le_add_of_nonneg_right (by positivity)).trans (power_tail hq hq' n)
  have ht (a : G → ℂ) :
      ∑ i ∈ range (n.succ+1), a (p^i) =
      (∑ j ∈ range n, a (p^(j+2))) + (a 1 + a p) := by
    rw [sum_range_succ',sum_range_succ']
    simp only [pow_zero, Nat.zero_add, pow_one]
    ring_nf
  have h0 : moment F t 1 = 0 := by simp [moment,norm_nat,gnorm_one]
  unfold factorS factorD
  rw [ht,ht,atom_one hu,h0,zero_add,add_sub_cancel_right,add_sub_cancel_right]
  constructor
  · refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans hs)
    intro j _
    exact (atom_size hf t hp.ne_zero _).trans
      (le_mul_of_one_le_left (pow_nonneg hq _) (by linarith [Nat.cast_nonneg (α:=ℝ) j]))
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hs hl))
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  have he : N (p^(j+2)) = N p ^ (j+2) := by rw [norm_nat,norm_nat,gnorm_pow,Nat.cast_pow]
  rw [moment,norm_mul,Complex.norm_real,he,log_pow,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_right (atom_size hf t hp.ne_zero _)
    (by positivity : 0 ≤ (↑(j+2:ℕ):ℝ)*log (N p))).trans_eq ?_
  push_cast
  unfold q
  ring_nf

lemma factor_norm {F : G → ℂ} (hf : Mult F) (hu : ∀ u, IsUnit u → F u = 1)
    (t : ℝ) {p : G} (hp : Prime p) {r : ℕ} (hr : 1 ≤ r) :
    ‖factorS F t r p‖ ≤ exp ((atom F t p).re + 7*(1/N p)^2) ∧
    ‖factorD F t r p - factorS F t r p * moment F t p‖ ≤
      exp ((atom F t p).re + 7*(1/N p)^2) * (40*(1/N p)^2*log (N p)) := by
  obtain ⟨ha,hb⟩ := factor_tails hf hu t hp hr
  let q := 1/N p
  have hq0 := npos hp.ne_zero
  have hq : 0 ≤ q := by unfold q; positivity
  have hq' : q ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (p_two hp)
  have hl := log_nonneg (by linarith [p_two hp] : 1 ≤ N p)
  let x := atom F t p
  let y := factorS F t r p
  have hx : ‖x‖ ≤ q := by simpa [x,q] using atom_size hf t hp.ne_zero 1
  have ht : ‖y-1‖ ≤ 4*q := by
    have h := norm_sub_le (y-(1+x)) (-x)
    rw [sub_neg_eq_add,show y-(1+x)+x = y-1 by ring,norm_neg] at h
    exact (h.trans (add_le_add ha hx)).trans (by change 6*q^2+q ≤ _; nlinarith)
  have h1 : ‖1+x‖^2 = 1+2*x.re+‖x‖^2 := by
    rw [sq_norm_add]
    simp
    ring_nf
  have hh : ‖1+x‖ ≤ 1+x.re+q^2 := by
    nlinarith only [h1,pow_le_pow_left₀ (norm_nonneg _) hx 2,sq_nonneg (‖1+x‖-1),sq_nonneg q]
  constructor
  · have h := norm_sub_le (y-(1+x)) (-(1+x))
    rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at h
    exact (h.trans (add_le_add ha hh)).trans (by
      change 6*q^2+(1+x.re+q^2) ≤ exp (x.re+7*q^2)
      linarith only [add_one_le_exp (x.re+7*q^2)])
  have he : 1/2 ≤ exp (x.re+7*q^2) := by
    have hx' := (abs_le.mp ((Complex.abs_re_le_norm x).trans hx)).1
    linarith [add_one_le_exp (x.re+7*q^2),sq_nonneg q]
  have hm : ‖moment F t p‖ ≤ q*log (N p) := by
    rw [moment,norm_mul,Complex.norm_real,Real.norm_of_nonneg hl]
    exact mul_le_mul_of_nonneg_right hx hl
  rw [show factorD F t r p - factorS F t r p * moment F t p =
    factorD F t r p - moment F t p - (y-1)*moment F t p by unfold y; ring]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  refine (add_le_add hb (mul_le_mul ht hm (norm_nonneg _) (by positivity))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he
    (by positivity : 0 ≤ 40*q^2*log (N p)))
  change 6*q^2*log (N p) + 4*q*(q*log (N p)) ≤ _
  linarith only [mul_nonneg (sq_nonneg q) hl]

end B2.Polar
end

/- Total -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical


def slope (P : Finset G) := ∑ p ∈ P, 40*(1/N p)^2*log (N p)
def logBound (F : G → ℂ) (t : ℝ) (P : Finset G) :=
  ∑ p ∈ P, ((atom F t p).re + 7*(1/N p)^2)

lemma slope_nn {P : Finset G} (hP : ∀ p ∈ P, IsPrimaryPrime p) : 0 ≤ slope P := by
  exact sum_nonneg fun p hp => mul_nonneg (by positivity)
    (log_nonneg (by linarith [p_two (hP p hp).2]))

lemma series_norm {F : G → ℂ} (hf : Mult F) (hu : ∀ u, IsUnit u → F u = 1)
    (t : ℝ) {r : ℕ} (hr : 1 ≤ r) (P : Finset G) (hP : ∀ p ∈ P, IsPrimaryPrime p) :
    ‖series F t r P‖ ≤ exp (logBound F t P) ∧
    ‖errS F t r P‖ ≤ exp (logBound F t P) * slope P := by
  induction P using Finset.induction_on with
  | empty =>
    simp [series,deck_empty,errS,derivS,mainP,slope,logBound,atom_one hu,moment,norm_nat,gnorm_one]
  | @insert p P hn ih =>
    have hp := hP _ (mem_insert_self p P)
    have hh (q) (hq : q ∈ P) := hP q (mem_insert_of_mem hq)
    obtain ⟨ha,hb⟩ := ih hh
    obtain ⟨he,hf'⟩ := series_step hf hu t r hh hp hn
    obtain ⟨hs,hd⟩ := factor_norm hf hu t hp.2 hr
    have ht := slope_nn hh
    have hl := log_nonneg (show 1 ≤ N p by linarith [p_two hp.2])
    have h1 : logBound F t (insert p P) =
        (atom F t p).re + 7*(1/N p)^2 + logBound F t P := sum_insert hn
    have h2 : slope (insert p P) = 40*(1/N p)^2*log (N p) + slope P := sum_insert hn
    rw [he,hf',h1,h2,exp_add,norm_mul]
    refine ⟨mul_le_mul hs ha (norm_nonneg _) (exp_pos _).le,(norm_add_le _ _).trans ?_⟩
    rw [norm_mul,norm_mul]
    exact (add_le_add (mul_le_mul hs hb (norm_nonneg _) (by positivity))
      (mul_le_mul hd ha (norm_nonneg _) (by positivity))).trans_eq (by ring)

lemma deriv_norm {F : G → ℂ} (hf : Mult F) (hu : ∀ u, IsUnit u → F u = 1)
    (t : ℝ) {r : ℕ} (hr : 1 ≤ r) (P : Finset G) (hP : ∀ p ∈ P, IsPrimaryPrime p) :
    ‖sp (deck P r) (logCoeff F) t‖ ≤
      exp (logBound F t P) * (slope P + ‖sp P (logCoeff F) t‖) := by
  obtain ⟨hs,he⟩ := series_norm hf hu t hr P hP
  rw [← moment_eq,← moment_eq,mul_add]
  have hb := norm_sub_le (errS F t r P) (-(series F t r P * mainP F t P))
  rw [errS,sub_neg_eq_add,sub_add_cancel,norm_neg,norm_mul] at hb
  exact hb.trans (add_le_add he (mul_le_mul_of_nonneg_right hs (norm_nonneg _)))

lemma slope_bound : ∃ K : ℝ, 0 < K ∧ ∀ z : ℝ, 5 ≤ z → slope (primesAt z) ≤ K := by
  obtain ⟨C,hC,ht⟩ := theta_bound
  refine ⟨160*C,by positivity,?_⟩
  have aux (n : ℕ) (x : ℝ) (hx : 1 ≤ x) (hn : x ≤ (2:ℝ)^n) :
      slope (primesAt x) ≤ 160*C*(1-1/x) := by
    induction n generalizing x with
    | zero =>
      have h1 : x = 1 := le_antisymm (by simpa using hn) hx
      have he : primesAt x = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro p hp
        have hb : N p ≤ x := by
          rw [norm_nat]
          exact (Nat.le_floor_iff (by linarith)).mp (mem_gPrimaryPrimes.mp hp).2
        linarith [p_two (primary_at hp).2]
      rw [he,h1]
      simp [slope]
    | succ n ih =>
      have hx0 : 0 < x := by linarith
      by_cases hx' : 2 ≤ x
      · rw [pow_succ] at hn
        have hs : primesAt (x/2) ⊆ primesAt x := fun p hp =>
          mem_gPrimaryPrimes.mpr ⟨primary_at hp,(mem_gPrimaryPrimes.mp hp).2.trans
            (Nat.floor_mono (by linarith))⟩
        let V := primesAt x \ primesAt (x/2)
        have hh : (∑ p ∈ V, log (N p)) ≤ C*x :=
          (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun p hp _ =>
            log_nonneg (by linarith [p_two (primary_at hp).2]))).trans (ht x hx')
        have hb : slope V ≤ 40*(2/x)^2*(C*x) := by
          refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 40*(2/x)^2))
          rw [mul_sum]
          refine sum_le_sum fun p hp => ?_
          obtain ⟨hp,hp'⟩ := mem_sdiff.mp hp
          have hne : x/2 ≤ N p := le_of_not_gt fun h => hp' (mem_gPrimaryPrimes.mpr
            ⟨primary_at hp,Nat.le_floor (by rw [← norm_nat]; exact h.le)⟩)
          have hpos := p_two (primary_at hp).2
          have h0 : 0 < N p := by linarith
          have h1 : 1/N p ≤ 2/x := (div_le_div_iff₀ h0 hx0).mpr (by linarith)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) h1 2) (by norm_num))
            (log_nonneg (by linarith))
        have he : slope (primesAt x) = slope V + slope (primesAt (x/2)) := (sum_sdiff hs).symm
        rw [he]
        refine (add_le_add hb (ih (x/2) (by linarith) (by linarith))).trans_eq ?_
        field_simp
        ring
      have he : primesAt x = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro p hp
        have hb : N p ≤ x := by
          rw [norm_nat]
          exact (Nat.le_floor_iff hx0.le).mp (mem_gPrimaryPrimes.mp hp).2
        linarith [p_two (primary_at hp).2]
      rw [he,slope,sum_empty]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr (div_le_one_of_le₀ hx hx0.le))
  intro z hz
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt z (by norm_num : (1:ℝ)<2)
  exact (aux n z (by linarith) hn.le).trans
    (mul_le_of_le_one_right (by positivity) (sub_le_self _ (div_nonneg zero_le_one (by linarith))))

end B2.Polar
end

/- LogLoss -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical


lemma mass_cost :
    ∃ C : ℝ, 0 < C ∧ ∀ {X z L : ℝ}, 5 ≤ z → z ≤ X → 0 < L → log z = log X/L →
      (∑ p ∈ primesAt X, 1/N p) ≤ log (log X)+C ∧
      (∑ p ∈ primesAt X \ primesAt z, 1/N p) ≤ log L + C := by
  obtain ⟨K,hK,h⟩ := gMertens_sum_inv_error
  have h2 : 0 < log 2 := by linarith [log_two_rng.1]
  refine ⟨2+K/log 2,by positivity,?_⟩
  intro X z L hz hzx hl he
  have hx : 0 < X := by linarith
  have hlog : 0 < log X := log_pos (by linarith)
  have hx1 : (⌊X⌋₊:ℝ) ≤ X := Nat.floor_le hx.le
  let n := ⌊X⌋₊+1
  let m := ⌊z⌋₊+1
  have hn : X < (n:ℝ) := by unfold n; push_cast; exact Nat.lt_floor_add_one _
  have hm : z < (m:ℝ) := by unfold m; push_cast; exact Nat.lt_floor_add_one _
  have hn' : log n ≤ 2*log X := by
    have h1 : (n:ℝ) ≤ X^2 := by unfold n; push_cast; nlinarith
    simpa [log_pow] using log_le_log (hx.trans hn) h1
  have hb (w : ℕ) (hw : 2 ≤ w) (hwn : w ≤ n) {R : ℝ} (hr : 0 < R)
      (hw' : log n ≤ 4*R*log w) :
      (∑ p ∈ gPrimeAnnulus w n, (1:ℝ)/gnorm p) ≤ log R + (2+K/log 2) := by
    have hw2 := log_le_log (by norm_num : (0:ℝ) < 2)
      (show (2:ℝ) ≤ w by exact_mod_cast hw)
    have hwp := h2.trans_le hw2
    have hnp : 0 < log n := log_pos (by linarith)
    have ht := log_le_log (div_pos hnp hwp) ((div_le_iff₀ hwp).mpr hw')
    rw [log_mul (by norm_num) hr.ne',show (4:ℝ) = 2^2 by norm_num,log_pow] at ht
    push_cast at ht
    have h1 := (abs_le.mp (h w n hw hwn)).2
    linarith only [ht,h1,log_two_rng.2,div_le_div_of_nonneg_left hK.le h2 hw2]
  have hm2 : 2 ≤ m := by exact_mod_cast (show (2:ℝ) ≤ m by linarith)
  have hmn : m ≤ n := Nat.succ_le_succ (Nat.floor_mono hzx)
  constructor
  · have hu : primesAt X = gPrimeAnnulus 2 n := by
      ext p
      exact ⟨fun h => mem_filter.mpr ⟨h,gnorm_prime_ge_two (primary_at h).2⟩,fun h => (mem_filter.mp h).1⟩
    rw [hu]
    simp only [norm_nat]
    apply hb 2 le_rfl (hm2.trans hmn) hlog
    push_cast
    nlinarith [log_two_rng.1]
  have hu : primesAt X \ primesAt z = gPrimeAnnulus m n := by
    ext p
    simp only [primesAt,m,n,gPrimeAnnulus,mem_sdiff,mem_filter,mem_gPrimaryPrimes,Nat.add_sub_cancel,
      Nat.succ_le_iff,not_and,not_le]
    tauto
  rw [hu]
  simp only [norm_nat]
  apply hb m hm2 hmn hl
  have h3 := log_le_log (by linarith : 0 < z) hm.le
  rw [he,div_le_iff₀ hl] at h3
  linarith only [hn',h3,hlog]

lemma atom_real {F : G → ℂ} (hf : Mult F) (t : ℝ) {p : G} (hp : p ≠ 0) :
    |(atom F t p).re| ≤ 1/N p := by
  refine (Complex.abs_re_le_norm _).trans ?_
  simpa using atom_size hf t hp 1

lemma split_log {X z L C K : ℝ} (hzx : z ≤ X)
    (hm : (∑ p ∈ primesAt X, 1/N p) ≤ log (log X)+C)
    (ht : (∑ p ∈ primesAt X \ primesAt z, 1/N p) ≤ log L+C)
    (hs : slope (primesAt z) ≤ K)
    {F : G → ℂ} (hf : Mult F) (t : ℝ) :
    logBound F t (primesAt z) ≤ log (log X) + C + K ∧
    logBound F t (primesAt z) ≤ log (log X) + 2*C + K + log L - idealLoss X F (2*π*t) := by
  let P := primesAt z
  let Q := primesAt X
  have hsub : P ⊆ Q := fun p h => mem_gPrimaryPrimes.mpr
    ⟨primary_at h,(mem_gPrimaryPrimes.mp h).2.trans (Nat.floor_mono hzx)⟩
  have hc : ∑ p ∈ P, 7*(1/N p)^2 ≤ K := by
    refine le_trans (sum_le_sum ?_) hs
    intro p hp
    have h2 := p_two (primary_at hp).2
    have hl := log_two_rng.1.trans (log_le_log (by norm_num) h2)
    nlinarith only [sq_nonneg (1/N p),mul_le_mul_of_nonneg_left hl (sq_nonneg (1/N p))]
  have hu : ∑ p ∈ P, (atom F t p).re ≤ log (log X)+C := by
    refine le_trans ?_ hm
    refine le_trans (sum_le_sum (s:=P) (fun p hp =>
      (abs_le.mp (atom_real hf t (primary_at hp).2.ne_zero)).2)) ?_
    exact sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ =>
      one_div_nonneg.mpr (npos (primary_at hp).2.ne_zero).le)
  have he : idealLoss X F (2*π*t) =
      (∑ p ∈ Q, 1/N p) - (∑ p ∈ Q, (atom F t p).re) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun p _ => by
      rw [atom,sig_eq,Complex.div_ofReal_re,norm_nat,sub_div]
  have hh : -(∑ p ∈ Q \ P, (atom F t p).re) ≤ log L+C := by
    rw [← sum_neg_distrib]
    exact le_trans (sum_le_sum (fun p hp => neg_le.mp
      (abs_le.mp (atom_real hf t (primary_at (mem_sdiff.mp hp).1).2.ne_zero)).1)) ht
  rw [logBound,sum_add_distrib]
  constructor
  · exact add_le_add hu hc
  rw [he,← sum_sdiff hsub (f:=fun p => (atom F t p).re)]
  change (∑ p ∈ P, (atom F t p).re) + _ ≤ _
  change (∑ p ∈ Q, 1/N p) ≤ _ at hm
  linarith only [hh,hm,hc]

end B2.Polar
end

/- Budget -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical


open MeasureTheory

lemma kernel_compare {U t : ℝ} (hu : 0 < U) (ht : U ≤ |2*π*t|) :
    kernel 2 t ≤ (4/U)*kernel U t := by
  unfold kernel
  have hh := pow_le_pow_left₀ hu.le ht 2
  rw [sq_abs] at hh
  field_simp
  linarith

lemma integral_budget {U V K H J : ℝ} (hu : 2 ≤ U) (_hv : 0 < V) (_hk : 0 < K)
    {F : G → ℂ} {S P : Finset G}
    (hm : ∀ r : ℝ, 1 ≤ r →
      (∫ t, kernel r t * ‖sp P (logCoeff F) t‖^2) ≤ J*U)
    (h1 : ∀ t : ℝ, ‖sp S (logCoeff F) t‖ ≤ V*(K + ‖sp P (logCoeff F) t‖))
    (h2 : ∀ t : ℝ, |2*π*t| ≤ U →
      ‖sp S (logCoeff F) t‖ ≤ H*(K + ‖sp P (logCoeff F) t‖)) :
    (∫ t, kernel 2 t * ‖sp S (logCoeff F) t‖^2) ≤
      (2*H^2+8*V^2/U)*((K^2+J)*U) := by
  have hu0 : 0 < U := by linarith
  have hu1 : 1 ≤ U := by linarith
  have htwo : (1:ℝ) ≤ 2 := by norm_num
  let L (r t : ℝ) := kernel r t*K^2 + kernel r t * ‖sp P (logCoeff F) t‖^2
  have hi (r : ℝ) (hr : 1 ≤ r) : Integrable (L r) :=
    ((kernel_int hr).mul_const _).add (sp_int hr _ _)
  have he (r : ℝ) (hr : 1 ≤ r) : (∫ t, L r t) ≤ (K^2+J)*U := by
    unfold L
    rw [integral_add ((kernel_int hr).mul_const _) (sp_int hr _ _),
      integral_mul_const,kernel_mass hr]
    linarith only [hm r hr,mul_le_mul_of_nonneg_left hu1 (sq_nonneg K)]
  have hn (r t : ℝ) (hr : 0 < r) : 0 ≤ L r t := add_nonneg (mul_nonneg (kernel_pos hr t).le (sq_nonneg _))
      (mul_nonneg (kernel_pos hr t).le (sq_nonneg _))
  have hh (t : ℝ) : kernel 2 t * ‖sp S (logCoeff F) t‖^2 ≤
      2*H^2*L 2 t + (8*V^2/U)*L U t := by
    have hkp := kernel_pos (by norm_num : (0:ℝ)<2) t
    have haux (B : ℝ) (hb : ‖sp S (logCoeff F) t‖ ≤ B*(K+‖sp P (logCoeff F) t‖)) :
        kernel 2 t * ‖sp S (logCoeff F) t‖^2 ≤ 2*B^2*L 2 t := by
      have hw := pow_le_pow_left₀ (norm_nonneg _) hb 2
      have he' : (K+‖sp P (logCoeff F) t‖)^2 ≤ 2*(K^2+‖sp P (logCoeff F) t‖^2) := by
        nlinarith only [sq_nonneg (K-‖sp P (logCoeff F) t‖)]
      rw [mul_pow] at hw
      exact (mul_le_mul_of_nonneg_left (hw.trans (mul_le_mul_of_nonneg_left he' (sq_nonneg _)))
        hkp.le).trans_eq (by unfold L; ring)
    rcases le_total |2*π*t| U with ht|ht
    · exact le_add_of_le_of_nonneg (haux H (h2 t ht))
        (mul_nonneg (by positivity) (hn U t hu0))
    refine le_add_of_nonneg_of_le (mul_nonneg (by positivity) (hn _ t (by norm_num)))
      ((haux V (h1 t)).trans ?_)
    unfold L
    rw [← mul_add,← mul_add (kernel U t)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (kernel_compare hu0 ht)
      (by positivity : 0 ≤ K^2+‖sp P (logCoeff F) t‖^2))
      (by positivity : 0 ≤ 2*V^2)).trans_eq ?_
    ring
  have hle := integral_mono (sp_int htwo S (logCoeff F)) (((hi 2 htwo).const_mul (2*H^2)).add
    ((hi U hu1).const_mul (8*V^2/U))) (show (fun t => kernel 2 t * ‖sp S (logCoeff F) t‖^2) ≤
      (fun t => 2*H^2*L 2 t) + (fun t => (8*V^2/U)*L U t) from hh)
  simp only [Pi.add_apply] at hle
  rw [integral_add ((hi 2 htwo).const_mul _) ((hi U hu1).const_mul _),
    integral_const_mul,integral_const_mul] at hle
  rw [add_mul]
  exact hle.trans (add_le_add (mul_le_mul_of_nonneg_left (he _ htwo) (by positivity))
    (mul_le_mul_of_nonneg_left (he _ hu1) (by positivity)))

end B2.Polar
end

/- Finish -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical


open MeasureTheory

lemma budget_arith {U L K J D : ℝ} (hu : 0 < U) (hl : 1 ≤ L)
    (hxl : L^100000 ≤ U) (hj : 0 < J) :
    (2*(D*U/L^37)^2+8*(D*U)^2/U)*((K^2+J)*U) ≤
    (10*D^2*(K^2+J))*U^3/L^44 := by
  have h0 : 0 < L := by linarith
  have h1 : L^44 ≤ U := (pow_le_pow_right₀ hl (by norm_num : 44 ≤ 100000)).trans hxl
  have h2 : L^44 ≤ (L^37)^2 := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hl (by norm_num)
  have h3 : (D*U/L^37)^2 ≤ (D*U)^2/L^44 := by
    rw [div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) h2
  have h4 := div_le_div_of_nonneg_left (sq_nonneg (D*U)) (by positivity) h1
  have hh : 2*(D*U/L^37)^2+8*(D*U)^2/U ≤ 10*((D*U)^2/L^44) := by
    rw [mul_div_assoc (8:ℝ) ((D*U)^2) U]
    linarith only [h3,h4]
  exact (mul_le_mul_of_nonneg_right hh
    (by positivity : 0 ≤ (K^2+J)*U)).trans_eq (by ring)

theorem spectral_rms : SpectralRMS := by
  obtain ⟨K,hK,hs⟩ := slope_bound
  obtain ⟨C,hC,hm⟩ := mass_cost
  obtain ⟨J,hJ,hp⟩ := prime_sp
  let D := exp (2*C+K)
  have hD : 0 < D := exp_pos _
  refine ⟨10*D^2*(K^2+J),exp 1000000,by positivity,?_⟩
  intro X L hX hL hxl F hf hu hd
  let U := log X
  let z := smallZ X L
  let P := primesAt z
  let r := ⌊2*topY X⌋₊+1
  have hL' := large hL
  have h1 : 1 ≤ L := by linarith
  have h0 : 0 < L := by linarith
  have hU' : L^2 ≤ U :=
    (pow_le_pow_right₀ h1 (by norm_num : 2 ≤ 100000)).trans hxl
  have hU : 2 ≤ U := by nlinarith
  have hu0 : 0 < U := by linarith
  have hz : 5 ≤ z := by
    have hh : 5 ≤ U/L := (le_div_iff₀ h0).mpr (by nlinarith)
    exact hh.trans (by unfold z smallZ; unfold U; linarith [add_one_le_exp (log X/L)])
  have he : log z = U/L := log_exp _
  have he' : log z ≤ U := he.trans_le (div_le_self hu0.le h1)
  have hzx : z ≤ X := (log_le_log_iff (by linarith) (by linarith)).mp he'
  have hP : ∀ p ∈ P, IsPrimaryPrime p := fun _ h => primary_at h
  have hcov := deck_covers hP (topY X)
  refine ⟨deck P r,hcov,?_⟩
  have hh := hs z hz
  obtain ⟨h₁,h₂⟩ := hm hz hzx h0 he
  have h₃ (t : ℝ) := split_log hzx h₁ h₂ hh hf t
  have hi (t : ℝ) : ‖sp (deck P r) (logCoeff F) t‖ ≤
      exp (logBound F t P)*(K+‖sp P (logCoeff F) t‖) :=
    (deriv_norm hf hu t (show 1 ≤ r by unfold r; omega) P hP).trans
      (mul_le_mul_of_nonneg_left (add_le_add hh le_rfl) (exp_pos _).le)
  have ha (t : ℝ) : ‖sp (deck P r) (logCoeff F) t‖ ≤ D*U*(K+‖sp P (logCoeff F) t‖) := by
    refine (hi t).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have ha' : logBound F t P ≤ (2*C+K)+log U := by
      unfold U P
      linarith only [(h₃ t).1,hC]
    exact (exp_le_exp.mpr ha').trans_eq (by rw [exp_add,exp_log hu0])
  have hb (t : ℝ) (ht : |2*π*t| ≤ U) : ‖sp (deck P r) (logCoeff F) t‖ ≤
      D*U/L^37*(K+‖sp P (logCoeff F) t‖) := by
    refine (hi t).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have hb' : logBound F t P ≤ (2*C+K)+log U-↑(37:ℕ)*log L := by
      unfold U P
      push_cast
      linarith only [(h₃ t).2,hd _ ht]
    exact (exp_le_exp.mpr hb').trans_eq (by rw [exp_sub,exp_add,exp_nat_mul,exp_log hu0,exp_log h0])
  have hpri (w : ℝ) (hw : 1 ≤ w) :
      (∫ t, kernel w t * ‖sp P (logCoeff F) t‖^2) ≤ J*U :=
    (hp hz hw hf).trans (mul_le_mul_of_nonneg_left he' hJ.le)
  exact (integral_budget hU (mul_pos hD hu0) hK hpri ha hb).trans
    (budget_arith hu0 h1 hxl hJ)

theorem smooth_rms : SmoothRMS := rms_of_spectral spectral_rms

end B2.Polar
end
