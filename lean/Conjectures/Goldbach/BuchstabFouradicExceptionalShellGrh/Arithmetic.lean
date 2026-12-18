import Conjectures.Goldbach.BuchstabFouradicExceptionalShellGrh.Origin

/- Explicit finite sieve certificate for odd local factors. The inequalities
   are evaluated on natural numbers by the kernel. -/
namespace PrimePairSieve.Shell
open Finset GoldbachDensity
noncomputable section

def keep (n k : ℕ) : Bool := n == k || n % k != 0

def test (n : ℕ) : Bool :=
  keep n 2 &&
  keep n 3 &&
  keep n 5 &&
  keep n 7 &&
  keep n 11 &&
  keep n 13 &&
  keep n 17 &&
  keep n 19 &&
  keep n 23 &&
  keep n 29 &&
  keep n 31 &&
  keep n 37

def numerator (n : ℕ) : ℕ := if test n then (n-1)^2-1 else 1
def denominator (n : ℕ) : ℕ := if test n then (n-1)^2 else 1

def block (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, j => f j
  | k+1, j => block f k j * block f k (j+2^k)

set_option maxHeartbeats 8000000 in
theorem small_certificate :
    66 * 4098 * block denominator 12 3 ≤ 100 * 4097 * block numerator 12 3 := by
  decide +kernel

theorem test_prime {p : ℕ} (hp : Nat.Prime p) : test p = true := by
  have h (k : ℕ) (hk : 2 ≤ k) : keep p k = true := by
    by_cases h : p = k
    · simp [keep,h]
    have hn : p % k ≠ 0 := by
      intro he
      rcases hp.eq_one_or_self_of_dvd k (Nat.dvd_of_mod_eq_zero he) with h1|h1
      · omega
      · exact h h1.symm
    simp [keep, hn]
  simp only [test, Bool.and_eq_true]
  repeat' first | apply And.intro | exact h _ (by decide)

theorem block_prod (f : ℕ → ℕ) (k j : ℕ) :
    block f k j = ∏ i ∈ Ico j (j + 2^k), f i := by
  induction k generalizing j with
  | zero => simp [block]
  | succ k ih =>
    rw [block,ih,ih,prod_Ico_consecutive f (Nat.le_add_right ..) (Nat.le_add_right ..)]
    rw [pow_succ]
    congr 2
    omega

end
end PrimePairSieve.Shell

namespace PrimePairSieve.Shell
open Finset GoldbachDensity 
open scoped Classical
noncomputable section

def w (p : ℕ) : ℝ := 1 / ((p:ℝ)-1)^2

lemma w_bounds {p : ℕ} (hp : 3 ≤ p) : 0 ≤ w p ∧ w p ≤ 1/4 := by
  have h : 3 ≤ (p:ℝ) := by exact_mod_cast hp
  refine ⟨by unfold w; positivity,?_⟩
  unfold w
  exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)

def unitFactor (p : ℕ) : ℝ := (numerator p : ℝ) / denominator p

lemma unit_eq {p : ℕ} (hp : 3 ≤ p) :
    unitFactor p = if test p then 1-w p else 1 := by
  have h : 3 ≤ (p:ℝ) := by exact_mod_cast hp
  have h1 : 1 ≤ (p-1)^2 := pow_pos (by omega : 0 < p-1) 2
  unfold unitFactor numerator denominator w
  split
  · rw [Nat.cast_sub h1,Nat.cast_pow,Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one,
      sub_div,div_self (by exact pow_ne_zero 2 (by linarith) : ((p:ℝ)-1)^2 ≠ 0)]
  · norm_num

lemma unit_transfer (T : Finset ℕ) (ht : ∀ i ∈ T, 3 ≤ i)
    (h : 66 * 4098 * (∏ i ∈ T, denominator i) ≤ 100 * 4097 * (∏ i ∈ T, numerator i)) :
    66/100 * (4098/4097) ≤ ∏ p ∈ T, unitFactor p := by
  have hp : (0:ℝ) < ∏ i ∈ T, (denominator i:ℝ) := by
    apply prod_pos
    intro i hi
    have := ht i hi
    unfold denominator
    split
    · exact_mod_cast (pow_pos (by omega : 0 < i-1) 2)
    · norm_num
  simp only [unitFactor,prod_div_distrib]
  apply (le_div_iff₀ hp).mpr
  have hh : (66:ℝ) * 4098 * (∏ i ∈ T, (denominator i:ℝ)) ≤
    100 * 4097 * (∏ i ∈ T, (numerator i:ℝ)) := by exact_mod_cast h
  linarith only [hh]

lemma unit_start :
    66/100 * (4098/4097) ≤ ∏ p ∈ Ico 3 4099, unitFactor p := by
  have h := small_certificate
  rw [block_prod, block_prod] at h
  rw [show (3:ℕ)+2^12 = 4099 from by decide] at h
  exact unit_transfer _ (fun _ hi => (mem_Ico.mp hi).1) h

lemma unit_floor (N : ℕ) (hn : 4098 ≤ N) :
    66/100 * (N/((N:ℝ)-1)) ≤ ∏ p ∈ Ico 3 (N+1), unitFactor p := by
  induction N, hn using Nat.le_induction with
  | base => convert unit_start using 1; norm_num
  | succ n hn ih =>
    have hn' : 4098 ≤ (n:ℝ) := by exact_mod_cast hn
    have hp : (0:ℝ) < n := by linarith
    have hm : 0 < (n:ℝ)-1 := by linarith
    have h : 1-1/(n:ℝ)^2 ≤ unitFactor (n+1) := by
      rw [unit_eq (by omega)]
      unfold w
      push_cast
      rw [add_sub_cancel_right]
      split
      · exact le_rfl
      · exact sub_le_self _ (by positivity)
    rw [prod_Ico_succ_top (by omega : 3 ≤ n+1)]
    apply le_trans _ (mul_le_mul ih h (by rw [sub_nonneg,div_le_iff₀ (by positivity)]; nlinarith)
      (le_trans (by positivity) ih))
    push_cast
    rw [add_sub_cancel_right]
    apply le_of_eq
    field_simp
    ring

def oddSet (S : Finset ℕ) := ∀ p ∈ S, Nat.Prime p ∧ 3 ≤ p

lemma odd_sub {S T : Finset ℕ} (hs : oddSet S) (ht : T ⊆ S) : oddSet T :=
  fun p h => hs p (ht h)

theorem odd_floor (S : Finset ℕ) (hs : oddSet S) :
    66/100 ≤ ∏ p ∈ S, (1-w p) := by
  let N := max 4098 (S.sup id)
  let U := Ico 3 (N+1)
  have hn : 4098 ≤ N := le_max_left .. 
  have hss : S ⊆ U := fun p h => mem_Ico.mpr ⟨(hs p h).2, Nat.lt_succ_of_le
    ((show p ≤ S.sup id from le_sup (f:=id) h).trans (le_max_right ..))⟩
  have hr : 4098 ≤ (N:ℝ) := by exact_mod_cast hn
  have hf : 1 ≤ (N:ℝ)/((N:ℝ)-1) := (one_le_div (by linarith)).mpr (by linarith)
  have hu : 66/100 ≤ ∏ p ∈ U, unitFactor p :=
    (le_mul_of_one_le_right (by norm_num) hf).trans (unit_floor N hn)
  apply hu.trans
  rw [show S = U.filter (· ∈ S) from (filter_mem_eq_inter .. |>.trans
    (inter_eq_right.mpr hss)).symm,prod_filter]
  apply prod_le_prod₀
  · intro p hp
    have ht := (mem_Ico.mp hp).1
    rw [unit_eq ht]
    split <;> linarith [(w_bounds ht).2]
  intro p hp
  rw [unit_eq (mem_Ico.mp hp).1]
  by_cases h : p ∈ S
  · simp [test_prime (hs p h).1, h]
  · simp only [ite_eq_right h]; split <;> linarith [(w_bounds (mem_Ico.mp hp).1).1]

end
end PrimePairSieve.Shell

namespace PrimePairSieve.Shell
open Finset GoldbachDensity 
open scoped Classical
noncomputable section

def primeSet (S : Finset ℕ) := ∀ p ∈ S, Nat.Prime p

lemma mod_pos {S : Finset ℕ} (hs : primeSet S) {s : Finset ℕ} (h : s ∈ S.powerset) :
    0 < modulusOf s :=
  prod_pos fun p hp => (hs p (mem_powerset.mp h hp)).pos

lemma mod_inj {S : Finset ℕ} (hs : primeSet S) : Set.InjOn modulusOf S.powerset := by
  have H (s : Finset ℕ) (h : s ∈ S.powerset) : (modulusOf s).primeFactors = s :=
    Nat.primeFactors_prod fun p hp => hs p (mem_powerset.mp h hp)
  intro s h t k he
  exact (H _ h).symm.trans ((congrArg Nat.primeFactors he).trans (H _ k))

/-- An elementary positive divisor expansion. Each fiber is majorized by a
    sum over positive integers after dividing by its forced factor. -/
theorem divisor_lift (S : Finset ℕ) (hs : primeSet S) (U : Finset (Finset ℕ))
    (hu : U ⊆ S.powerset) (v : ℕ → ℝ) (hv : ∀ p ∈ S, 0 ≤ v p)
    (f : ℕ → ℝ) (B : ℝ)
    (hb : ∀ (D : ℕ), 0 < D → ∀ K : Finset ℕ,
      (∀ k ∈ K, 0 < k ∧ ∃ s ∈ U, k*D = modulusOf s) →
        ∑ k ∈ K, f (k*D) ≤ B/D) :
    ∑ s ∈ U, ((∏ p ∈ s, (1+v p)) * f (modulusOf s)) ≤
      B * ∏ p ∈ S, (1 + v p/p) := by
  have hsub (s : Finset ℕ) (h : s ∈ U) :
      (∏ p ∈ s, (1+v p)) * f (modulusOf s) =
        ∑ t ∈ S.powerset, if t ⊆ s then (∏ p ∈ t, v p)*f (modulusOf s) else 0 := by
    rw [prod_one_add,sum_mul,← sum_filter]
    have he : S.powerset.filter (· ⊆ s) = s.powerset := by
      ext t
      simp only [mem_filter,mem_powerset]
      exact ⟨And.right, fun k => ⟨k.trans (mem_powerset.mp (hu h)),k⟩⟩
    rw [he]
  rw [sum_congr rfl hsub,sum_comm,prod_one_add,mul_sum]
  apply sum_le_sum
  intro t ht
  let D := modulusOf t
  let T := U.filter (fun s => t ⊆ s)
  let g := fun s => modulusOf s / D
  have hf (s : Finset ℕ) (h : s ∈ T) : g s * D = modulusOf s :=
    Nat.div_mul_cancel (prod_dvd_prod_of_subset _ _ (fun p => p) (mem_filter.mp h).2)
  have hi : Set.InjOn g T := by
    intro s hs' r hr he
    apply mod_inj hs (hu (mem_filter.mp hs').1) (hu (mem_filter.mp hr).1)
    rw [← hf _ hs',← hf _ hr,he]
  have hk : ∀ k ∈ T.image g, 0 < k ∧ ∃ s ∈ U, k*D = modulusOf s := by
    intro k h'
    obtain ⟨s,h,rfl⟩ := mem_image.mp h'
    have hu' := (mem_filter.mp h).1
    refine ⟨Nat.pos_of_ne_zero ?_,s,hu',hf s h⟩
    intro e
    have h0 := mod_pos hs (hu hu')
    rw [← hf _ h,e,zero_mul] at h0
    omega
  have he := hb D (mod_pos hs ht) _ hk
  rw [sum_image hi,sum_congr rfl (fun s h => congrArg f (hf s h))] at he
  rw [← sum_filter,← mul_sum,prod_div_distrib,← Nat.cast_prod]
  apply (mul_le_mul_of_nonneg_left he (prod_nonneg
    (fun p h => hv p (mem_powerset.mp ht h)))).trans_eq
  change _ = B * ((∏ p ∈ t, v p)/(D:ℝ))
  ring

end
end PrimePairSieve.Shell

namespace PrimePairSieve.Shell
open Finset GoldbachDensity 
open scoped Classical
noncomputable section

lemma odd_prime {S : Finset ℕ} (hs : oddSet S) : primeSet S :=
  fun p hp => (hs p hp).1

lemma odd_abs (S : Finset ℕ) (hs : oddSet S) :
    (∏ p ∈ S, (1 + w p)) ≤ 100/66 := by
  have hu := odd_floor S hs
  have h := mul_le_mul_of_nonneg_right hu (prod_nonneg (fun p h =>
    show 0 ≤ 1+w p by linarith [(w_bounds (hs p h).2).1]))
  have hk : (∏ p ∈ S, (1-w p)) * (∏ p ∈ S, (1+w p)) ≤ 1 := by
    rw [← prod_mul_distrib]
    apply prod_le_one₀
    · intro p hp
      have hh := w_bounds (hs p hp).2
      exact mul_nonneg (by linarith [hh.2]) (by linarith [hh.1])
    intro p _
    nlinarith [sq_nonneg (w p)]
  linarith

def extra (p : ℕ) := (2*(p:ℝ)-1)*w p

lemma extra_nonneg {p : ℕ} (h : 3 ≤ p) : 0 ≤ extra p := by
  have ht : 3 ≤ (p:ℝ) := by exact_mod_cast h
  exact mul_nonneg (by linarith) (w_bounds h).1

lemma extra_prod (S : Finset ℕ) (hs : oddSet S) :
    (∏ p ∈ S, (1 + extra p/p)) ≤ 5/2 := by
  apply le_trans _ (show (∏ p ∈ S, (1 + w p))^2 ≤ 5/2 from
    (pow_le_pow_left₀ (prod_nonneg (fun p h => by linarith [(w_bounds (hs p h).2).1]))
      (odd_abs S hs) 2).trans (by norm_num))
  rw [← prod_pow]
  apply prod_le_prod₀
  · intro p h
    have := extra_nonneg (hs p h).2
    positivity
  intro p h
  have ht : 0 < (p:ℝ) := Nat.cast_pos.mpr (hs p h).1.pos
  have he : extra p / p ≤ 2*w p := by
    rw [div_le_iff₀ ht,extra]
    nlinarith [(w_bounds (hs p h).2).1]
  nlinarith [sq_nonneg (w p)]

lemma odd_weight (s : Finset ℕ) (h : oddSet s) :
    (∏ p ∈ s, w p) =
      (∏ p ∈ s, (1+extra p)) * ((modulusOf s:ℝ)^2)⁻¹ := by
  rw [modulusOf,Nat.cast_prod,← prod_pow,← prod_inv_distrib,← prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  have ht : 3 ≤ (p:ℝ) := by exact_mod_cast (h p hp).2
  have hp' : 0 < (p:ℝ) := by linarith
  have hm : 0 < (p:ℝ)-1 := by linarith
  unfold extra w
  field_simp
  ring

/-- Uniform finite tail for the odd squarefree weights. -/
theorem odd_tail (S : Finset ℕ) (hs : oddSet S) {Q : ℕ} (hq : 0 < Q) :
    ∑ s ∈ S.powerset.filter (fun t => Q < modulusOf t), (∏ p ∈ s, w p) ≤ 5/Q := by
  let U := S.powerset.filter (fun t => Q < modulusOf t)
  have hh : 0 < (Q:ℝ) := Nat.cast_pos.mpr hq
  have he : ∀ s ∈ U, (∏ p ∈ s, w p) = (∏ p ∈ s, (1+extra p)) * ((modulusOf s:ℝ)^2)⁻¹ :=
    fun _ h => odd_weight _ (odd_sub hs (mem_powerset.mp (mem_filter.mp h).1))
  rw [sum_congr rfl he]
  apply le_trans (divisor_lift S (odd_prime hs) U (filter_subset ..) extra
    (fun p hp => extra_nonneg (hs p hp).2) (fun d => ((d:ℝ)^2)⁻¹) (2/Q) ?_)
  · apply (mul_le_mul_of_nonneg_left (extra_prod S hs) (by positivity)).trans_eq
    ring
  intro D hD K hk
  have hd : 0 < (D:ℝ) := Nat.cast_pos.mpr hD
  have hsub : K ⊆ Ioo (Q/D) (K.sup id + 1) := by
    intro k h
    obtain ⟨s,hs',e⟩ := (hk k h).2
    refine mem_Ioo.mpr ⟨(Nat.div_lt_iff_lt_mul hD).mpr ?_,Nat.lt_succ_of_le (le_sup (f:=id) h)⟩
    rw [e]
    exact (mem_filter.mp hs').2
  simp only [Nat.cast_mul,mul_pow,mul_inv,← sum_mul]
  have ht : (∑ k ∈ K, ((k:ℝ)^2)⁻¹) ≤ 2 / ((↑(Q/D:ℕ):ℝ) + 1) :=
    (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans (sum_Ioo_inv_sq_le ..)
  have ha : (Q:ℝ) / D < (↑(Q/D:ℕ):ℝ) + 1 := by
    simpa only [Nat.floor_div_natCast,Nat.floor_natCast,Nat.cast_succ] using
      Nat.lt_succ_floor ((Q:ℝ)/D)
  apply (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ ((D:ℝ)^2)⁻¹)).trans
  apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left
    (by norm_num : (0:ℝ) ≤ 2) (by positivity) ha.le) (by positivity : 0 ≤ ((D:ℝ)^2)⁻¹)).trans_eq
  field_simp

end
end PrimePairSieve.Shell

namespace PrimePairSieve.Shell
open Finset GoldbachDensity 
open scoped Classical
noncomputable section

def partialSeries (n : ℕ) (S : Finset ℕ) (Q : ℕ) : ℝ :=
  ∑ s ∈ S.powerset, if modulusOf s ≤ Q then localProduct n s else 0

lemma partial_insert {n p Q : ℕ} {S : Finset ℕ} (hp : 0 < p) (h : p ∉ S) :
    partialSeries n (insert p S) Q = partialSeries n S Q +
      GoldbachDensity.localTerm n p * partialSeries n S (Q/p) := by
  unfold partialSeries
  rw [sum_powerset_insert h,mul_sum]
  congr 1
  apply sum_congr rfl
  intro s hs
  have hh : p ∉ s := fun he => h (mem_powerset.mp hs he)
  unfold modulusOf localProduct
  simp only [prod_insert hh,Nat.le_div_iff_mul_le hp,mul_comm (∏ i ∈ s, i) p,mul_ite,mul_zero]

lemma abs_away {n : ℕ} {S : Finset ℕ} (ha : ∀ p ∈ S, ¬ p ∣ n)
    {s : Finset ℕ} (hs : s ∈ S.powerset) :
    |localProduct n s| = ∏ p ∈ s, w p := by
  rw [localProduct,abs_prod]
  apply prod_congr rfl
  intro p hp
  rw [GoldbachDensity.localTerm,ite_eq_right (ha p (mem_powerset.mp hs hp)),neg_div,
    abs_neg,w,abs_of_nonneg (by positivity)]

lemma away_nonneg {n Q : ℕ} {S : Finset ℕ} (hs : oddSet S)
    (ha : ∀ p ∈ S, ¬ p ∣ n) : 0 ≤ partialSeries n S Q := by
  by_cases hq : Q = 0
  · apply sum_nonneg
    intro s h
    rw [ite_eq_right (not_le.mpr (hq ▸ mod_pos (odd_prime hs) h : Q < modulusOf s))]
  have hh : 2 - ∏ p ∈ S, (1+w p) ≤ partialSeries n S Q := by
    have hid : (2:ℝ) = ∑ s ∈ S.powerset, if s = ∅ then (2:ℝ) else 0 := by simp
    rw [hid,prod_one_add,← sum_sub_distrib]
    apply sum_le_sum
    intro s h
    by_cases he : s = ∅
    · have hq' : 1 ≤ Q := Nat.pos_of_ne_zero hq
      norm_num [he,modulusOf,localProduct,hq']
    rw [ite_eq_right he,zero_sub,← abs_away ha h]
    split
    · exact neg_abs_le _
    · exact neg_nonpos.mpr (abs_nonneg _)
  linarith [odd_abs S hs]

lemma away_bound {n Q : ℕ} {S : Finset ℕ} (hs : oddSet S)
    (ha : ∀ p ∈ S, ¬ p ∣ n) (hq : 0 < Q) :
    66/100 - 5/(Q:ℝ) ≤ partialSeries n S Q := by
  have he : (∏ p ∈ S, (1-w p)) = ∑ s ∈ S.powerset, localProduct n s := by
    have ht : (∏ p ∈ S, (1-w p)) = ∏ p ∈ S, (1+GoldbachDensity.localTerm n p) := by
      apply prod_congr rfl
      intro p hp
      rw [GoldbachDensity.localTerm,ite_eq_right (ha p hp),neg_div,sub_eq_add_neg,w]
    rw [ht,prod_one_add]
    rfl
  have hh : (∏ p ∈ S, (1-w p)) - partialSeries n S Q ≤ 5/Q := by
    rw [he,partialSeries,← sum_sub_distrib]
    apply le_trans _ (odd_tail S hs hq)
    rw [sum_filter]
    apply sum_le_sum
    intro s h
    rcases le_or_gt (modulusOf s) Q with ht|ht
    · simp [ht,not_lt.mpr ht]
    · rw [ite_eq_right (not_le.mpr ht),ite_eq_left ht,sub_zero,← abs_away ha h]
      exact le_abs_self _
  linarith [odd_floor S hs]

theorem odd_partial (S : Finset ℕ) (hs : oddSet S) (n Q : ℕ) :
    0 ≤ partialSeries n S Q ∧ (0 < Q → 66/100 - 5/(Q:ℝ) ≤ partialSeries n S Q) := by
  induction S using Finset.strongInductionOn generalizing Q with
  | _ S ih =>
    by_cases ha : ∀ p ∈ S, ¬ p ∣ n
    · exact ⟨away_nonneg hs ha,away_bound hs ha⟩
    push Not at ha
    obtain ⟨p,hp,hd⟩ := ha
    have hpr := (hs p hp).1
    have ht := odd_sub hs (erase_subset p S)
    have h0 := ih (S.erase p) (erase_ssubset hp) ht Q
    have h1 := ih (S.erase p) (erase_ssubset hp) ht (Q/p)
    have he : 0 ≤ GoldbachDensity.localTerm n p := by
      have hr : 3 ≤ (p:ℝ) := by exact_mod_cast (hs p hp).2
      rw [GoldbachDensity.localTerm,ite_eq_left hd]
      exact div_nonneg (by norm_num) (by linarith)
    have hh := partial_insert (n:=n) (Q:=Q) hpr.pos (notMem_erase p S)
    rw [insert_erase hp] at hh
    rw [hh]
    have h' := mul_nonneg he h1.1
    exact ⟨add_nonneg h0.1 h',fun h => (h0.2 h).trans (le_add_of_nonneg_right h')⟩

/-- A lower bound uniform in the even index, without an index-dependent loss. -/
theorem singular_floor {n Q : ℕ} (hn : Even n) (hq : 2 ≤ Q) :
    132/100 - 5/(Q:ℝ) - 5/((Q/2:ℕ):ℝ) ≤ truncatedSingular n Q := by
  let S := (primesThrough Q).erase 2
  have hs : oddSet S := by
    intro p hp
    obtain ⟨hne,h⟩ := mem_erase.mp hp
    have hh := (mem_filter.mp h).2
    exact ⟨hh,by have := hh.two_le; omega⟩
  have h2 : 2 ∈ primesThrough Q := mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.prime_two⟩
  have ht := partial_insert (n:=n) (Q:=Q) (by decide : 0 < 2) (notMem_erase 2 (primesThrough Q))
  rw [insert_erase h2] at ht
  have he : GoldbachDensity.localTerm n 2 = 1 := by norm_num [GoldbachDensity.localTerm,even_iff_two_dvd.mp hn]
  change _ ≤ partialSeries n (primesThrough Q) Q
  rw [ht,he,one_mul]
  have hu := (odd_partial S hs n Q).2 (by omega)
  have hv := (odd_partial S hs n (Q/2)).2 (by omega)
  change _ ≤ partialSeries n S Q + partialSeries n S (Q/2)
  linarith

theorem singular_numeric {n Q : ℕ} (hn : Even n) (hq : 38000 ≤ Q) :
    13195/10000 ≤ truncatedSingular n Q := by
  have h1 : 38000 ≤ (Q:ℝ) := by exact_mod_cast hq
  have h2 : 19000 ≤ ((Q/2:ℕ):ℝ) := by exact_mod_cast (by omega : 19000 ≤ Q/2)
  apply le_trans _ (singular_floor hn (by omega : 2 ≤ Q))
  linarith [div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 5) (by norm_num) h1,
    div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 5) (by norm_num) h2]

end
end PrimePairSieve.Shell

namespace PrimePairSieve.Shell
open Finset GoldbachDensity 
open scoped Classical
noncomputable section

def smallV (p : ℕ) : ℝ := 1/((p:ℝ)-1)

lemma v_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ smallV p := by
  have h : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  exact div_nonneg (by norm_num) (by linarith)

lemma harmonic_product {Q : ℕ} (hq : 3 ≤ Q) :
    (∏ p ∈ primesThrough Q, (1+smallV p/p)) ≤ 2 := by
  let S := (primesThrough Q).erase 2
  have h2 : 2 ∈ primesThrough Q := mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.prime_two⟩
  have h3 : 3 ∈ S := mem_erase.mpr ⟨by decide,mem_filter.mpr
    ⟨mem_range.mpr (by omega),Nat.prime_three⟩⟩
  have hs : oddSet S := by
    intro p h
    obtain ⟨he,hp⟩ := mem_erase.mp h
    have hpr := (mem_filter.mp hp).2
    exact ⟨hpr,by have := hpr.two_le; omega⟩
  let f := fun p : ℕ => 1+smallV p/p
  have hf (p : ℕ) (h : p ∈ S) : 0 ≤ f p := by
    have := v_nonneg (hs p h).1
    unfold f
    positivity
  have hu : ∏ p ∈ S.erase 3, ((1-w p)*f p) ≤ 1 := by
    apply prod_le_one₀
    · intro p hp
      have h := (mem_erase.mp hp).2
      exact mul_nonneg (by linarith [(w_bounds (hs p h).2).2]) (hf p h)
    intro p hp
    have h := (mem_erase.mp hp).2
    have he : 3 ≤ (p:ℝ) := by exact_mod_cast (hs p h).2
    have hd : 0 < (p:ℝ)-1 := by linarith
    have ht : f p ≤ 1+w p := by
      unfold f smallV w
      apply add_le_add_right
      have hp : 0 < (p:ℝ) := by linarith
      field_simp
      nlinarith
    apply (mul_le_mul_of_nonneg_left ht (by linarith [(w_bounds (hs p h).2).2] :
      0 ≤ 1-w p)).trans
    nlinarith [sq_nonneg (w p)]
  have h0 := mul_le_mul_of_nonneg_right (odd_floor _ hs) (prod_nonneg hf)
  rw [← prod_mul_distrib,← mul_prod_erase S (fun p => (1-w p)*f p) h3] at h0
  have he : (1-w 3)*f 3 = 7/8 := by norm_num [w,f,smallV]
  rw [he] at h0
  change ∏ p ∈ primesThrough Q, f p ≤ 2
  rw [← mul_prod_erase _ _ h2,show f 2 = 3/2 by norm_num [f,smallV]]
  change 3/2 * (∏ p ∈ S, f p) ≤ 2
  linarith

lemma local_major (n : ℕ) {p : ℕ} (hp : Nat.Prime p) :
    |GoldbachDensity.localTerm n p| ≤ smallV p := by
  have he : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  rw [GoldbachDensity.localTerm]
  split
  · exact (abs_of_nonneg (v_nonneg hp)).le
  rw [neg_div,abs_neg,abs_of_nonneg (by positivity)]
  unfold smallV
  exact one_div_le_one_div_of_le (by linarith) (by nlinarith)

lemma local_major_prod (n : ℕ) (s : Finset ℕ) (hs : primeSet s) :
    |localProduct n s| ≤ (∏ p ∈ s, (1+smallV p)) * (modulusOf s:ℝ)⁻¹ := by
  rw [localProduct,abs_prod,modulusOf,Nat.cast_prod,← prod_inv_distrib,← prod_mul_distrib]
  apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
  intro p hp
  apply (local_major n (hs p hp)).trans_eq
  have he : 2 ≤ (p:ℝ) := by exact_mod_cast (hs p hp).two_le
  have h : 0 < (p:ℝ) := by linarith
  have hm : 0 < (p:ℝ)-1 := by linarith
  unfold smallV
  field_simp
  ring

def supports (Q : ℕ) := (primesThrough Q).powerset.filter (fun s => modulusOf s ≤ Q)

theorem ramanujan_abs (n : ℕ) {Q : ℕ} (hq : 3 ≤ Q) :
    (∑ s ∈ supports Q, |localProduct n s|) ≤ 2 * (Real.log Q + 1) := by
  have hs : primeSet (primesThrough Q) := fun p h => (mem_filter.mp h).2
  have hh : 1 ≤ (Q:ℝ) := by exact_mod_cast (by omega : 1 ≤ Q)
  have hl := Real.log_nonneg hh
  apply le_trans _ ((divisor_lift (primesThrough Q) hs (supports Q) (filter_subset ..) smallV
    (fun p h => v_nonneg (hs p h)) (fun d => (d:ℝ)⁻¹) (Real.log Q+1) ?_).trans
    ((mul_le_mul_of_nonneg_left (harmonic_product hq) (by linarith)).trans_eq (mul_comm ..)))
  · exact sum_le_sum fun s h => local_major_prod n s (fun p hp =>
      hs p (mem_powerset.mp (mem_filter.mp h).1 hp))
  intro D hD K hk
  have hsub : K ⊆ Icc 1 Q := by
    intro k h
    obtain ⟨hp,s,hs',he⟩ := hk k h
    refine mem_Icc.mpr ⟨hp,(Nat.le_mul_of_pos_right k hD).trans ?_⟩
    rw [he]
    exact (mem_filter.mp hs').2
  simp only [Nat.cast_mul,mul_inv,← sum_mul,div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
  have ht := harmonic_le_one_add_log Q
  rw [harmonic_eq_sum_Icc] at ht
  push_cast at ht
  linarith

end
end PrimePairSieve.Shell
