import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.EmberEdisonNumberTheory.LixiangAdditiveNumberTheory.AnalyticNumberTheory.AdditiveNumberTheory.GoldbachUniformBinaryUpper
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open Finset ArithmeticFunction
noncomputable section
private def zFac (p : ℕ) : ℝ := ((p:ℝ)-1)*p/(((p:ℝ)-2)*(p+1))
private def zProd (k : ℕ) := ∏ p ∈ k.primeFactors.filter (fun p => 2 < p), (1 + 1/((p:ℝ)-2))
private lemma zFac_lb (p : ℕ) (hp : 3 ≤ p) : 1 ≤ zFac p := by
  have h : (3:ℝ) ≤ p := by exact_mod_cast hp
  unfold zFac
  rw [le_div_iff₀ (mul_pos (by linarith) (by positivity))]
  linarith
private lemma zTel (n : ℕ) : ∏ p ∈ Icc 3 (n+2), zFac p = 3*((n:ℝ)+1)/(n+3) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show Icc 3 (n.succ+2) = insert (n+3) (Icc 3 (n+2)) by
        ext k;simp only [mem_insert,mem_Icc];omega,
      prod_insert (by simp),ih]
    unfold zFac
    push_cast
    rw [show (n:ℝ)+3-2 = n+1 by ring]
    field_simp
    ring
private lemma zProd_ge (k : ℕ) : 1 ≤ zProd k := by
  apply one_le_prod₀
  intro p hp
  have h : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
  exact le_add_of_nonneg_right (div_nonneg zero_le_one (by linarith))

private lemma zProd_le (k : ℕ) (hk : 0 < k) :
    zProd k ≤ 3*∑ d ∈ k.divisors,1/(d:ℝ) := by
  let s := k.primeFactors.filter (fun p => 2 < p)
  have sub : s ⊆ Icc 3 (k+2) := by
    intro p hp
    have e := Nat.le_of_dvd hk (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).2.1
    exact mem_Icc.mpr ⟨(mem_filter.mp hp).2,by omega⟩
  have m : (∏ p ∈ s, zFac p) ≤ 3 := by
    refine (prod_le_prod_of_subset_of_one_le₀ sub
      (fun p hp => zero_le_one.trans (zFac_lb p (mem_filter.mp hp).2))
      (fun p hp _ => zFac_lb p (mem_Icc.mp hp).1)).trans ?_
    rw [zTel,div_le_iff₀ (by positivity)]
    linarith
  have e : zProd k = (∏ p ∈ s,zFac p) * (∏ p ∈ s,(1+1/(p:ℝ))) := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    have h : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
    have a : 0 < (p:ℝ)-2 := by linarith
    have b : 0 < (p:ℝ) := by linarith
    unfold zFac
    field_simp
    ring
  rw [e]
  refine (mul_le_mul_of_nonneg_right m (by positivity : 0 ≤ ∏ p ∈ s,(1+1/(p:ℝ)))).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [prod_one_add]
  let f := fun t : Finset ℕ => ∏ p ∈ t,p
  have pf (t) (ht : t ∈ s.powerset) : (f t).primeFactors = t :=
    Nat.primeFactors_prod (fun _ h => (Nat.mem_primeFactors.mp
      (mem_filter.mp (mem_powerset.mp ht h)).1).1)
  have inj : Set.InjOn f s.powerset := by
    intro i hi j hj eq
    rw [← pf i hi,← pf j hj,eq]
  have ds : s.powerset.image f ⊆ k.divisors := by
    intro d hd
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hd
    exact Nat.mem_divisors.mpr ⟨dvd_trans (prod_dvd_prod_of_subset _ _ _
      ((mem_powerset.mp ht).trans (filter_subset _ _))) k.prod_primeFactors_dvd,hk.ne'⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg ds (f:=fun d : ℕ => 1/(d:ℝ)) (fun d _ _ => div_nonneg zero_le_one (Nat.cast_nonneg d)))
  rw [sum_image inj]
  apply sum_le_sum
  intro t _
  simp [f,one_div,prod_inv_distrib]

private lemma zCard (N H d : ℕ) (hd : 0 < d) (hh : H ≤ N) :
    (((Ioc (N-H) N).filter (fun k => d ∣ k)).card:ℝ) ≤ (H:ℝ)/d+1 := by
  let I := (Ioc (N-H) N).filter (fun k => d ∣ k)
  have inj : Set.InjOn (fun k => k/d) I := by
    intro i hi j hj e
    exact (Nat.div_mul_cancel (mem_filter.mp hi).2).symm.trans
      ((congrArg (· * d) e).trans (Nat.div_mul_cancel (mem_filter.mp hj).2))
  have sub : I.image (· / d) ⊆ Ioc ((N-H)/d) (N/d) := by
    intro q hq
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hq
    obtain ⟨hk,dk⟩ := mem_filter.mp hk
    obtain ⟨a,b⟩ := mem_Ioc.mp hk
    exact mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mpr (by rw [Nat.div_mul_cancel dk];exact a),
      Nat.div_le_div_right b⟩
  have h := card_le_card sub
  rw [card_image_of_injOn inj,Nat.card_Ioc] at h
  have hm : I.card*d ≤ H+d := by
    have lt : N-H < (N-H)/d*d+d := by
      have a := Nat.mod_add_div (N-H) d
      rw [mul_comm d] at a
      have b := Nat.mod_lt (N-H) hd
      omega
    have hn := Nat.div_mul_le_self N d
    have r := Nat.mul_le_mul_right d h
    rw [Nat.sub_mul] at r
    omega
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  rw [← sub_le_iff_le_add,le_div_iff₀ dp,sub_mul,one_mul,sub_le_iff_le_add]
  exact_mod_cast hm

private def zA := ∑' n : ℕ, 1/(n:ℝ)^2

private lemma zSum (N H : ℕ) (hh : H ≤ N) :
    (∑ k ∈ Ioc (N-H) N, zProd k) ≤ 3*(H*zA+(1+Real.log N)) := by
  let I := Ioc (N-H) N
  let J := Icc 1 N
  have b (k) (hk : k ∈ I) : zProd k ≤ 3*∑ d ∈ J, if d ∣ k then 1/(d:ℝ) else 0 := by
    have kn := mem_Ioc.mp hk
    refine (zProd_le k (by omega)).trans ?_
    rw [← sum_filter]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
    intro d hd
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
      (Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hd).1).trans kn.2⟩,(Nat.mem_divisors.mp hd).1⟩
  refine (sum_le_sum b).trans ?_
  rw [← mul_sum,sum_comm]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have v (d) (hd : d ∈ J) : (∑ k ∈ I,if d ∣ k then 1/(d:ℝ) else 0) ≤
      (H:ℝ)*(1/(d:ℝ)^2)+1/(d:ℝ) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (zCard N H d (mem_Icc.mp hd).1 hh) (by positivity)).trans ?_
    exact le_of_eq (by ring)
  refine (sum_le_sum v).trans ?_
  rw [sum_add_distrib,← mul_sum]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (Summable.sum_le_tsum J (fun _ _ => by positivity)
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))) (by positivity)
  · simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div,J] using harmonic_le_one_add_log N

private def zErr (n : ℕ) : ℝ := if ¬n.Prime then vonMangoldt n else 0
private lemma err_nn (n) : 0 ≤ zErr n := by
  unfold zErr
  split <;> simp [vonMangoldt_nonneg]
private lemma zErr_bound : ∃ B : ℝ, 0 < B ∧ ∀ (k : ℕ), 1 ≤ k →
    (∑ a ∈ Icc 1 (k-1), (zErr a+zErr (k-a))) ≤ 2*B*Real.sqrt k := by
  obtain ⟨C,h⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let B := |C|+1
  refine ⟨B,by unfold B;positivity,?_⟩
  intro k hk
  let I := Icc 1 (k-1)
  have h1 : (∑ a ∈ I,zErr a) ≤ B*Real.sqrt k := by
    have e := h k
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast,sum_filter] at e
    refine le_trans ?_ (e.trans (mul_le_mul_of_nonneg_right
      (show C ≤ B by unfold B; linarith [le_abs_self C]) (Real.sqrt_nonneg _)))
    exact sum_le_sum_of_subset_of_nonneg (f:=zErr) (by
      intro a ha
      simp only [I,mem_Icc,mem_Ioc] at *
      omega) (fun a _ _ => err_nn a)
  have inj : Set.InjOn (fun a => k-a) I := by
    intro i hi j hj e
    simp only [I,mem_coe,mem_Icc] at hi hj
    dsimp at e
    omega
  have h2 : (∑ a ∈ I,zErr (k-a)) ≤ B*Real.sqrt k := by
    rw [← sum_image (f:=zErr) inj]
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => err_nn i)) h1
    intro a ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    simp only [I,mem_Icc] at *
    omega
  rw [sum_add_distrib]
  change (∑ a ∈ I,zErr a) + (∑ a ∈ I,zErr (k-a)) ≤ _
  linarith only [h1,h2]

open Filter

private def aaCount (k : ℕ) := ((Icc 1 k).filter (fun p => p.Prime ∧ (k-p).Prime)).card
private def aaUpper : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ k ≤ N,
    (aaCount k:ℝ) ≤ C*((N:ℝ)/(Real.log N)^2)*zProd k
private def aaRh : Prop := (∀ s : ℂ, 1/2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) →
  ∀ x : ℝ, (73.2:ℝ) ≤ x →
  |(∑ n ∈ Icc 1 ⌊x⌋₊, vonMangoldt n) - x| ≤ Real.sqrt x * Real.log x^2 / (8*Real.pi)
private def aaP (n : ℕ) := if n.Prime then Real.log n else 0
private def aaV (f : ℕ → ℝ) (k : ℕ) := ∑ n ∈ Ico 1 k, f n*f (k-n)
private def aaZ (n : ℕ) := vonMangoldt n - 1
private def aaC := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p:ℝ)-1)^2 else 1
private def aaW (n : ℕ) := ∏ p ∈ n.primeFactors, if 2 < p then 1+1/((p:ℝ)-2) else 1
private def aaS (k : ℕ) := if 2 ∣ k then 2*aaC*aaW k else 0
private def aaB (k : ℕ) := if 2 ∣ k then aaV aaP k - ((k:ℝ)-1)*aaS k else 0
private def aaD (k : ℕ) := aaV aaZ k - ((k:ℝ)-1)*(aaS k-1)
private def aaL (F : ℕ → ℝ) (N h : ℕ) :=
  ∑ t ∈ Icc 1 (2*h), (min t (2*h-t) : ℝ)/(2*(h:ℝ)) * F (N+1-t)
private def aaI (N h : ℕ) :=
  ∑ t ∈ Ioc (h/2) h, ((t:ℝ)/(h:ℝ)-1/2)*aaB (N+1-t)
private def aaO (N h : ℕ) :=
  ∑ t ∈ Ioc h (2*h), (1-(t:ℝ)/(2*(h:ℝ)))*aaB (N+1-t)
private def aaBudget (N : ℕ) := (N:ℝ)^2 * Real.log N^3
private def aaU (N : ℕ) := Real.log N ^ ((3:ℝ)/2)
private def aaIdx (N : ℕ) := (range (N+1)).filter (fun i : ℕ =>
    2*2^i ≤ N ∧ aaU N < (2:ℝ)^i ∧ (2:ℝ)^i ≤ Real.sqrt N/Real.log N)
private lemma aaAux {N : ℕ} (hn : 100 ≤ N) : 1 ≤ Real.log N := by
  have h : (4:ℝ) ≤ N := by exact_mod_cast (show 4 ≤ N by omega)
  have h₂ := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
  have ht := Real.log_le_log (show (0:ℝ) < 2^2 by norm_num) (show (2:ℝ)^2 ≤ N by linarith)
  rw [Real.log_pow] at ht
  norm_num at ht;linarith
private lemma aaUSq {N : ℕ} (hn : 100 ≤ N) : aaU N ^ 2 = Real.log N^3 := by
  have hl := aaAux hn
  unfold aaU
  rw [← Real.rpow_natCast,← Real.rpow_mul (by linarith : 0 ≤ Real.log N)]
  norm_num
private lemma aaUL {N : ℕ} (hn : 100 ≤ N) : Real.log N ≤ aaU N := by
  have h := Real.rpow_le_rpow_of_exponent_le (aaAux hn) (by norm_num : (1:ℝ) ≤ 3/2)
  rwa [Real.rpow_one] at h

private lemma aaPsi (H : aaRh) (rh : RiemannHypothesis) {N k : ℕ}
    (hn : 100 ≤ N) (hk : 75 ≤ k) (hkn : k ≤ N) :
    |(∑ n ∈ Ico 1 k, vonMangoldt n) - ((k:ℝ)-1)| ≤ Real.sqrt N*Real.log N^2 := by
  have hr : ∀ s : ℂ, 1/2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
    intro s hs ht he
    have hz : ¬∃ n : ℕ, s = -2 * (n+1) := by
      rintro ⟨n,rfl⟩
      norm_num at hs
      linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    exact hs.ne (rh s he hz ht).symm
  have hl : (74:ℝ) ≤ ((k-1:ℕ):ℝ) := by exact_mod_cast (show 74 ≤ k-1 by omega)
  have hh := H hr (k-1:ℕ) (by linarith)
  rw [Nat.floor_natCast,show Icc 1 (k-1) = Ico 1 k by
    ext n;simp only [mem_Icc,mem_Ico];omega] at hh
  have he : ((k-1:ℕ):ℝ) = (k:ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  rw [← he]
  refine hh.trans ((div_le_self (by positivity) (by linarith [Real.pi_gt_three])).trans ?_)
  have hp : 0 < ((k-1:ℕ):ℝ) := by linarith
  have hm : ((k-1:ℕ):ℝ) ≤ N := by exact_mod_cast (show k-1 ≤ N by omega)
  exact mul_le_mul (Real.sqrt_le_sqrt hm) (pow_le_pow_left₀ (Real.log_nonneg (by linarith))
    (Real.log_le_log hp hm) 2) (sq_nonneg _) (Real.sqrt_nonneg _)

private lemma aaCenter {k : ℕ} (hk : 1 ≤ k) :
    aaV aaZ k = aaV vonMangoldt k - 2*(∑ n ∈ Ico 1 k, vonMangoldt n) + ((k:ℝ)-1) := by
  have he : (∑ n ∈ Ico 1 k, vonMangoldt (k-n)) = ∑ n ∈ Ico 1 k, vonMangoldt n := by
    refine sum_bij' (fun n _ => k-n) (fun n _ => k-n) ?_ ?_ ?_ ?_ ?_ <;>
      intros <;> simp only [mem_Ico] at * <;> first | omega | rfl
  have ho : (∑ _n ∈ Ico 1 k, (1:ℝ)) = (k:ℝ)-1 := by
    rw [sum_const,Nat.card_Ico,nsmul_eq_mul,mul_one,Nat.cast_sub hk,Nat.cast_one]
  unfold aaV aaZ
  simp_rw [show ∀ x y : ℝ, (x-1)*(y-1) = x*y-x-y+1 by intros;ring]
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,he,ho]
  ring

private lemma aaPP (n : ℕ) : 0 ≤ aaP n ∧ aaP n ≤ vonMangoldt n ∧ vonMangoldt n = aaP n + zErr n := by
  by_cases hp : n.Prime
  · have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
    simp [aaP,zErr,hp,vonMangoldt_apply_prime hp,hl]
  · simp [aaP,zErr,hp,vonMangoldt_nonneg]

private lemma aaPrimeErr {k N : ℕ} (hkn : k ≤ N) (hk : 75 ≤ k) (hn : 100 ≤ N) :
    |aaV vonMangoldt k - aaV aaP k| ≤ Real.log N *
      ∑ n ∈ Icc 1 (k-1), (zErr n+zErr (k-n)) := by
  have rh : Icc 1 (k-1) = Ico 1 k := by ext i;simp only [mem_Icc,mem_Ico];omega
  rw [aaV,aaV,← sum_sub_distrib,rh,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn' => ?_)
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hn'
  have hu (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ N) : vonMangoldt i ≤ Real.log N :=
    vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hi) (by exact_mod_cast hi'))
  rw [abs_of_nonneg (sub_nonneg.mpr (mul_le_mul (aaPP n).2.1 (aaPP (k-n)).2.1
    (aaPP _).1 vonMangoldt_nonneg))]
  have he : vonMangoldt n * vonMangoldt (k-n) - aaP n * aaP (k-n) =
      vonMangoldt (k-n)*zErr n + aaP n*zErr (k-n) := by
    rw [(aaPP n).2.2,(aaPP (k-n)).2.2];ring
  rw [he,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (hu _ (by omega) (by omega)) (err_nn _))
    (mul_le_mul_of_nonneg_right ((aaPP n).2.1.trans (hu n h₁ (by omega))) (err_nn _))

private lemma aaOdd {k N : ℕ} (hkn : k ≤ N) (hk : 75 ≤ k) (hn : 100 ≤ N)
    (ho : ¬2 ∣ k) : |aaV aaP k| ≤ 2*Real.log N^2 := by
  let s := (Ico 1 k).filter fun n => n.Prime ∧ (k-n).Prime
  have hsub : s ⊆ {2,k-2} := by
    intro n hn'
    obtain ⟨hi,hp,hq⟩ := mem_filter.mp hn'
    rw [mem_Ico] at hi
    simp only [mem_insert,mem_singleton]
    rcases hp.eq_two_or_odd with h|h <;> rcases hq.eq_two_or_odd with h'|h' <;> omega
  have hc : (s.card:ℝ) ≤ 2 := by
    exact_mod_cast ((card_le_card hsub).trans ((card_insert_le _ _).trans_eq (by simp)))
  have he : aaV aaP k = ∑ n ∈ s, aaP n * aaP (k-n) := by
    symm
    refine sum_filter_of_ne ?_
    intro n hn' h
    by_contra hm
    unfold aaP at h
    split_ifs at h <;> simp_all only [mul_zero,zero_mul,ne_eq,not_true_eq_false] <;> tauto
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun _ => Real.log N^2) ?_).trans ?_
  · intro n hni
    obtain ⟨hi,hp,hq⟩ := mem_filter.mp hni
    rw [mem_Ico] at hi
    rw [abs_mul,abs_of_nonneg (aaPP _).1,abs_of_nonneg (aaPP _).1,sq]
    have hl := aaAux hn
    have hu (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ N) : aaP i ≤ Real.log N :=
      (aaPP i).2.1.trans (vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hi)
        (by exact_mod_cast hi')))
    exact mul_le_mul (hu n hi.1 (by omega)) (hu (k-n) (by omega) (by omega)) (aaPP _).1 (by linarith)
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)

private lemma aaPoint (H : aaRh) (rh : RiemannHypothesis) :
    ∃ A : ℝ, 0 < A ∧ ∀ N k : ℕ, 100 ≤ N → 75 ≤ k → k ≤ N →
      |aaD k - aaB k| ≤ A*Real.sqrt N*Real.log N^2 := by
  obtain ⟨B,hb,h⟩ := zErr_bound
  refine ⟨2*B+4,by positivity,?_⟩
  intro N k hn hk hkn
  have hl := aaAux hn
  have hu : 1 ≤ Real.sqrt N := by
    exact Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ N by omega))
  have hv := aaPrimeErr hkn hk hn
  have hg := (h k (by omega)).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (Nat.cast_le.mpr hkn)) (by positivity))
  have he : |aaV vonMangoldt k - aaV aaP k| ≤ 2*B*Real.sqrt N*Real.log N^2 := by
    refine hv.trans ((mul_le_mul_of_nonneg_left hg (by linarith : 0 ≤ Real.log N)).trans ?_)
    rw [mul_comm (Real.log N)]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have hp := aaPsi H rh hn hk hkn
  have hz : |aaV aaP k - ((k:ℝ)-1)*aaS k - aaB k| ≤ 2*Real.sqrt N*Real.log N^2 := by
    by_cases hd : 2 ∣ k
    · rw [aaB,if_pos hd,sub_self,abs_zero];positivity
    · rw [aaB,if_neg hd,aaS,if_neg hd,mul_zero,sub_zero,sub_zero]
      exact (aaOdd hkn hk hn hd).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  unfold aaD
  rw [aaCenter (by omega),abs_le]
  rw [abs_le] at he hp hz
  constructor <;> linarith

private lemma aaSieve (u : aaUpper) :
    ∃ A : ℝ, 0 < A ∧ ∀ N k : ℕ, 100 ≤ N → k ≤ N → |aaB k| ≤ A*N*zProd k := by
  obtain ⟨C,hc,h⟩ := u
  obtain ⟨N₀,h₀⟩ := eventually_atTop.1 h
  refine ⟨C*(N₀+1)+2*|aaC|,by positivity,?_⟩
  intro N k hn hk
  let M := max N N₀
  have hm : N ≤ M := le_max_left _ _
  have hp : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hl : 1 ≤ Real.log M := aaAux (hn.trans hm)
  have hg : 0 ≤ zProd k := zero_le_one.trans (zProd_ge k)
  have hN : (M:ℝ) ≤ ((N₀:ℝ)+1)*N := by
    unfold M;rw [Nat.cast_max];apply max_le <;> nlinarith [Nat.cast_nonneg (α := ℝ) N₀]
  have ht : |aaV aaP k| ≤ C*(N₀+1)*N*zProd k := by
    let I := (Icc 1 k).filter (fun p => p.Prime ∧ (k-p).Prime)
    have he : aaV aaP k = ∑ n ∈ I, aaP n*aaP (k-n) := by
      unfold aaV
      have hh : (Ico 1 k).filter (fun p => p.Prime ∧ (k-p).Prime) = I := by
        ext n; simp only [I,mem_filter,mem_Icc,mem_Ico]
        constructor
        · rintro ⟨⟨a,b⟩,c,d⟩;exact ⟨⟨a,b.le⟩,c,d⟩
        · rintro ⟨⟨a,b⟩,c,d⟩;have := d.two_le;exact ⟨⟨a,by omega⟩,c,d⟩
      rw [← hh]
      symm
      refine sum_filter_of_ne ?_
      intro n _ hne
      by_contra hnot
      unfold aaP at hne
      split_ifs at hne <;> simp_all only [mul_zero,zero_mul,ne_eq,not_true_eq_false] <;> tauto
    rw [he]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _n ∈ I, Real.log M^2 := by
        refine sum_le_sum fun n hi => ?_
        obtain ⟨hni,hp,hq⟩ := mem_filter.mp hi
        rw [mem_Icc] at hni
        have hu (i) (hi : Nat.Prime i) (hh : i ≤ M) : aaP i ≤ Real.log M := by
          rw [aaP,if_pos hi]
          exact Real.log_le_log (by exact_mod_cast hi.pos) (by exact_mod_cast hh)
        rw [abs_mul,abs_of_nonneg (aaPP _).1,abs_of_nonneg (aaPP _).1,sq]
        exact mul_le_mul (hu n hp (by omega)) (hu _ hq (by omega)) (aaPP _).1 (by linarith)
      _ ≤ C*(M/(Real.log M)^2)*zProd k * Real.log M^2 := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (h₀ M (le_max_right _ _) k (hk.trans hm)) (sq_nonneg _)
      _ = C*M*zProd k := by field_simp
      _ ≤ _ := by
        rw [mul_assoc C ((N₀:ℝ)+1)]
        gcongr
  by_cases hd : 2 ∣ k
  · rw [aaB,if_pos hd]
    refine (abs_sub _ _).trans ?_
    have he : aaW k = zProd k := by rw [zProd,prod_filter];rfl
    have hw : |(k:ℝ)-1| ≤ N := abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) k],
      by linarith [show (k:ℝ) ≤ N by exact_mod_cast hk]⟩
    rw [aaS,if_pos hd,he,abs_mul,abs_mul,abs_mul,abs_of_nonneg hg,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (add_le_add ht (mul_le_mul_of_nonneg_right hw (by positivity :
      0 ≤ 2*|aaC| *zProd k))).trans_eq (by ring)
  · rw [aaB,if_neg hd,abs_zero]; positivity

private lemma aaWeight (h t : ℕ) (ht : t ∈ Icc 1 (2*h)) :
    |(min t (2*h-t) : ℝ)/(2*(h:ℝ))| ≤ 1 := by
  obtain ⟨ht₁,ht₂⟩ := mem_Icc.mp ht
  have h₁ : 0 < h := by omega
  have ht' : (t:ℝ) ≤ 2*h := by exact_mod_cast ht₂
  rw [abs_of_nonneg (div_nonneg (le_min (Nat.cast_nonneg _) (sub_nonneg.mpr ht')) (by positivity)),
    div_le_iff₀ (by positivity),one_mul]
  exact (min_le_left _ _).trans ht'

private lemma aaSmall (u : aaUpper) :
    ∃ K : ℝ, 0 < K ∧ ∀ N h : ℕ, 100 ≤ N → 2*h ≤ N → (h:ℝ) ≤ aaU N →
      |aaL aaB N h| ≤ K*N*aaU N := by
  obtain ⟨A,ha,hA⟩ := aaSieve u
  have hz : 0 ≤ zA := tsum_nonneg fun n => by positivity
  refine ⟨3*A*(2*zA+2),by positivity,?_⟩
  intro N h hn hh hu
  have hl := aaAux hn
  have hl' := aaUL hn
  have hr : (Icc 1 (2*h)).image (fun t => N+1-t) = Ioc (N-2*h) N := by
    ext n
    simp only [mem_image,mem_Icc,mem_Ioc]
    constructor
    · rintro ⟨t,ht,rfl⟩; omega
    · intro h';exact ⟨N+1-n,by omega⟩
  have hi : Set.InjOn (fun t => N+1-t) (Icc 1 (2*h)) := by
    intro i hi j hj hij
    simp only [mem_coe,mem_Icc] at hi hj; dsimp at hij;omega
  unfold aaL
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ t ∈ Icc 1 (2*h), A*N*zProd (N+1-t) := by
      refine sum_le_sum fun t ht => ?_
      rw [abs_mul]
      have h₁ := (mem_Icc.mp ht).1
      exact (mul_le_of_le_one_left (abs_nonneg _) (aaWeight _ _ ht)).trans (hA N _ hn (by omega))
    _ ≤ _ := by
      rw [← mul_sum,← sum_image (f := zProd) hi,hr]
      refine (mul_le_mul_of_nonneg_left (zSum N (2*h) hh) (by positivity : 0 ≤ A*N)).trans ?_
      push_cast
      have hc : 2*h*zA+(1+Real.log N) ≤ (2*zA+2)*aaU N := by nlinarith
      rw [← mul_assoc (A*(N:ℝ)) 3]
      exact (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ A*N*3)).trans_eq (by ring)

private lemma aaWindow {N h : ℕ} (hn : 100 ≤ N) (hu : (h:ℝ) ≤ Real.sqrt N/Real.log N)
    (t : ℕ) (ht : t ∈ Icc 1 (2*h)) : 75 ≤ N+1-t ∧ N+1-t ≤ N := by
  have hl := aaAux hn
  have hn' : (100:ℝ) ≤ N := by exact_mod_cast hn
  have hh := hu.trans (div_le_self (Real.sqrt_nonneg _) hl)
  have he : 2*(h:ℝ)+75 ≤ N := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg N : (0:ℝ) ≤ N),sq_nonneg (Real.sqrt N-10)]
  have he' : 2*h+75 ≤ N := by exact_mod_cast he
  rw [mem_Icc] at ht
  omega

private lemma aaLdiff (H : aaRh) (rh : RiemannHypothesis) :
    ∃ A : ℝ, 0 < A ∧ ∀ N h : ℕ, 100 ≤ N → (h:ℝ) ≤ Real.sqrt N/Real.log N →
      |aaL aaD N h - aaL aaB N h| ≤ A*N*Real.log N := by
  obtain ⟨A,ha,hA⟩ := aaPoint H rh
  refine ⟨2*A,by positivity,?_⟩
  intro N h hn hu
  have hl : 0 < Real.log N := by linarith [aaAux hn]
  unfold aaL
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _t ∈ Icc 1 (2*h), A*Real.sqrt N*Real.log N^2 := by
      refine sum_le_sum fun t ht => ?_
      rw [← mul_sub,abs_mul]
      obtain ⟨h₁,h₂⟩ := aaWindow hn hu t ht
      exact (mul_le_of_le_one_left (abs_nonneg _) (aaWeight _ _ ht)).trans (hA N _ hn h₁ h₂)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_mul,Nat.cast_ofNat]
      have h₁ := (le_div_iff₀ hl).mp hu
      have h₂ := mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ 2*A*Real.sqrt N*Real.log N)
      calc
        _ = (h:ℝ)*Real.log N*(2*A*Real.sqrt N*Real.log N) := by ring
        _ ≤ _ := h₂.trans_eq (by nlinarith only [congrArg (fun t : ℝ => 2*A*t*Real.log N) (Real.sq_sqrt (Nat.cast_nonneg N : (0:ℝ) ≤ N))])

private lemma aaDyad (N h : ℕ) (hh : 0 < h) :
    aaI N (2*h) + aaO N (2*h) = aaL aaB N (2*h) - (1/2)*aaL aaB N h := by
  have he : Icc 1 (2*(2*h)) = Icc 1 (2*h) ∪ Ioc (2*h) (2*(2*h)) := by
    ext n;simp only [mem_union,mem_Icc,mem_Ioc];omega
  have he' : Icc 1 (2*h) = Icc 1 h ∪ Ioc h (2*h) := by
    ext n;simp only [mem_union,mem_Icc,mem_Ioc];omega
  unfold aaI aaO aaL
  rw [Nat.mul_div_cancel_left _ (by norm_num : 0 < 2),he,sum_union
    (by simp only [disjoint_left,mem_Icc,mem_Ioc];omega),mul_sum,add_sub_right_comm,
    ← sum_sub_distrib,he',sum_union (by simp only [disjoint_left,mem_Icc,mem_Ioc];omega)]
  have hp : (0:ℝ) < h := by positivity
  rw [sum_eq_zero (s := Icc 1 h) (by
    intro n hn
    rw [mem_Icc] at hn
    have ht : (n:ℝ) ≤ h := by exact_mod_cast hn.2
    push_cast
    rw [min_eq_left (by linarith : (n:ℝ) ≤ 2*(2*h)-n),min_eq_left (by linarith : (n:ℝ) ≤ 2*h-n)]
    field_simp <;> ring),zero_add]
  congr 1
  · refine sum_congr rfl fun n hn => ?_
    rw [mem_Ioc] at hn
    have ht : (n:ℝ) ≤ 2*h := by exact_mod_cast hn.2
    have hu : (h:ℝ) < n := by exact_mod_cast hn.1
    push_cast
    rw [min_eq_left (by linarith : (n:ℝ) ≤ 2*(2*h)-n),min_eq_right (by linarith : 2*(h:ℝ)-n ≤ n)]
    field_simp <;> ring
  · refine sum_congr rfl fun n hn => ?_
    rw [mem_Ioc] at hn
    have ht : 2*(h:ℝ) < n := by exact_mod_cast hn.1
    push_cast
    rw [min_eq_right (by linarith : 2*(2*(h:ℝ))-n ≤ n)]
    field_simp <;> ring

private lemma aaCard (N : ℕ) (hn : 100 ≤ N) :
    ((aaIdx N).card:ℝ) ≤ 3*Real.log N := by
  have hl := aaAux hn
  have hsub : aaIdx N ⊆ range (⌊2*Real.log N⌋₊+1) := by
    intro i hi
    have h := (mem_filter.mp hi).2.1
    rw [mem_range,Nat.lt_succ_iff]
    apply Nat.le_floor
    have hm : (2:ℝ)^i ≤ N := by exact_mod_cast (show 2^i ≤ N by omega)
    have hu := Real.log_le_log (by positivity) hm
    rw [Real.log_pow] at hu
    have hb := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
    nlinarith [Nat.cast_nonneg (α := ℝ) i]
  have h := card_le_card hsub
  rw [card_range] at h
  refine (Nat.cast_le.mpr h).trans ?_
  push_cast;linarith [Nat.floor_le (show 0 ≤ 2*Real.log N by linarith)]

private lemma aaPrev {N i : ℕ} (hn : 100 ≤ N) (hi : i ∈ aaIdx N) :
    0 < i ∧ (i-1 ∈ aaIdx N ∨ ((2:ℝ)^(i-1) ≤ aaU N ∧ 2*2^(i-1) ≤ N)) := by
  obtain ⟨hr,h₁,h₂,h₃⟩ := mem_filter.mp hi
  have hp : 0 < i := by
    by_contra! h
    have : i = 0 := by omega
    rw [this,pow_zero] at h₂
    linarith [aaUL hn,aaAux hn]
  have he : i-1 ≤ i := by omega
  have hle : 2 * 2^(i-1) ≤ N := (Nat.mul_le_mul_left 2
    (Nat.pow_le_pow_right (by norm_num : 0 < 2) he)).trans h₁
  refine ⟨hp,?_⟩
  by_cases h : (2:ℝ)^(i-1) ≤ aaU N
  · exact Or.inr ⟨h,hle⟩
  exact Or.inl (mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_lt he (mem_range.mp hr)),
    hle,lt_of_not_ge h,(pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) he).trans h₃⟩)

private lemma aaShift (N : ℕ) (hn : 100 ≤ N) (K : ℝ)
    (hb : ∀ h : ℕ, 2*h ≤ N → (h:ℝ) ≤ aaU N → |aaL aaB N h| ≤ K*N*aaU N) :
    ∑ i ∈ aaIdx N, aaL aaB N (2^(i-1))^2 ≤
      (∑ i ∈ aaIdx N, aaL aaB N (2^i)^2) + K^2*aaBudget N := by
  let s := (aaIdx N).image (fun i => i-1)
  have hi : Set.InjOn (fun i => i-1) (aaIdx N) := by
    intro i hi j hj he
    have := (aaPrev hn hi).1
    have := (aaPrev hn hj).1
    dsimp at he;omega
  let f (j : ℕ) := aaL aaB N (2^j)^2
  rw [← sum_image (f := f) hi]
  have hbnd (j : ℕ) (hj : j ∈ s \ aaIdx N) : f j ≤ K^2*aaBudget N := by
    obtain ⟨hs,hnj⟩ := mem_sdiff.mp hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
    have he := (aaPrev hn hi).2.resolve_left hnj
    have ht := pow_le_pow_left₀ (abs_nonneg _) (hb _ he.2 (by exact_mod_cast he.1)) 2
    rw [sq_abs,mul_pow,mul_pow,aaUSq hn] at ht
    exact ht.trans_eq (by unfold aaBudget;ring)
  have hcard : (s \ aaIdx N).card ≤ 1 := by
    rw [card_le_one]
    intro j hj k hk
    obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
    obtain ⟨hk,hk'⟩ := mem_sdiff.mp hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hk
    have he := (aaPrev hn hi).2.resolve_left hj'
    have hg := (aaPrev hn hl).2.resolve_left hk'
    have hi' := (mem_filter.mp hi).2.2.1
    have hl' := (mem_filter.mp hl).2.2.1
    have hc : l-1 < i := lt_of_not_ge fun hh =>
      (not_le.mpr hi') ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hh).trans hg.1)
    have hd : i-1 < l := lt_of_not_ge fun hh =>
      (not_le.mpr hl') ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hh).trans he.1)
    omega
  have hle : 0 ≤ K^2*aaBudget N := by have := aaAux hn;unfold aaBudget; positivity
  calc
    _ ≤ ∑ i ∈ (s \ aaIdx N) ∪ aaIdx N, f i := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => sq_nonneg _)
      intro i hi
      by_cases h : i ∈ aaIdx N
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,h⟩)
    _ ≤ _ := by
      rw [sum_union sdiff_disjoint,add_comm]
      apply add_le_add_right
      refine (sum_le_sum hbnd).trans ?_
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_of_le_one_left hle (by exact_mod_cast hcard)

private def aaGood (F : ℕ → ℕ → ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 100 ≤ N →
   ∑ i ∈ aaIdx N, F N (2^i)^2 ≤ C*aaBudget N

private lemma aaClose (F G : ℕ → ℕ → ℝ) {A : ℝ} (ha : 0 < A)
    (h : ∀ N i : ℕ, 100 ≤ N → i ∈ aaIdx N →
      |F N (2^i)-G N (2^i)| ≤ A*N*Real.log N) :
    aaGood F → aaGood G := by
  rintro ⟨C,hc,hF⟩
  refine ⟨2*C+6*A^2,by positivity,?_⟩
  intro N hn
  calc
    _ ≤ ∑ i ∈ aaIdx N, (2*F N (2^i)^2 + 2*(A*N*Real.log N)^2) := by
      refine sum_le_sum fun i hi => ?_
      have he := pow_le_pow_left₀ (abs_nonneg _) (h N i hn hi) 2
      rw [sq_abs] at he
      nlinarith [sq_nonneg (2*F N (2^i)-G N (2^i))]
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
      exact (add_le_add (mul_le_mul_of_nonneg_left (hF N hn) (by norm_num : (0:ℝ) ≤ 2))
        (mul_le_mul_of_nonneg_right (aaCard N hn) (by positivity :
          0 ≤ 2*(A*N*Real.log N)^2))).trans_eq (by unfold aaBudget;ring)

private def aaIO (N h : ℕ) := aaI N h + aaO N h
private lemma aaCompare (u : aaUpper) : aaGood (aaL aaB) ↔ aaGood aaIO := by
  obtain ⟨K,hk,hK⟩ := aaSmall u
  have hp (N : ℕ) (hn : 100 ≤ N) (i : ℕ) (hi : i ∈ aaIdx N) :
      aaIO N (2^i) = aaL aaB N (2^i) - 1/2*aaL aaB N (2^(i-1)) := by
    have ht := (aaPrev hn hi).1
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    rw [aaIO,pow_succ',Nat.succ_sub_one]
    exact aaDyad N _ (by positivity)
  constructor
  · rintro ⟨C,hc,h⟩
    refine ⟨3*C+K^2,by positivity,?_⟩
    intro N hn
    have hs := aaShift N hn K (hK N · hn)
    have hv := h N hn
    have hl := aaAux hn
    have hb : 0 ≤ K^2*aaBudget N := by unfold aaBudget;positivity
    have he : 0 ≤ C*aaBudget N := by unfold aaBudget;positivity
    calc
      _ ≤ ∑ i ∈ aaIdx N, (2*aaL aaB N (2^i)^2 + 1/2*aaL aaB N (2^(i-1))^2) := by
        refine sum_le_sum fun i hi => ?_
        rw [hp N hn i hi]
        nlinarith [sq_nonneg (aaL aaB N (2^i)+1/2*aaL aaB N (2^(i-1)))]
      _ ≤ _ := by
        rw [sum_add_distrib,← mul_sum,← mul_sum]
        linarith
  · rintro ⟨C,hc,h⟩
    refine ⟨4*C+K^2,by positivity,?_⟩
    intro N hn
    have hs := aaShift N hn K (hK N · hn)
    have hv := h N hn
    have he : (∑ i ∈ aaIdx N, aaL aaB N (2^i)^2) ≤
        ∑ i ∈ aaIdx N, (2*aaIO N (2^i)^2 + 1/2*aaL aaB N (2^(i-1))^2) := by
      refine sum_le_sum fun i hi => ?_
      rw [hp N hn i hi]
      nlinarith [sq_nonneg (aaL aaB N (2^i)-aaL aaB N (2^(i-1)))]
    rw [sum_add_distrib,← mul_sum,← mul_sum] at he
    linarith

private lemma aaFinish (H : aaRh) (u : aaUpper) (rh : RiemannHypothesis) :
    aaGood (aaL aaD) ↔ aaGood aaIO := by
  obtain ⟨A,ha,h⟩ := aaLdiff H rh
  have he (N i : ℕ) (hn : 100 ≤ N) (hi : i ∈ aaIdx N) :=
    h N (2^i) hn (by exact_mod_cast (mem_filter.mp hi).2.2.2)
  refine Iff.trans ⟨aaClose _ _ ha he,aaClose _ _ ha ?_⟩ (aaCompare u)
  intro N i hn hi
  rw [abs_sub_comm]
  exact he N i hn hi


set_option maxHeartbeats 1500000 in
theorem Conjectures.TriangleLogSaving.SA2 : (RiemannHypothesis →
let idx : ℕ → ℕ → Finset ℕ := fun N long =>
  let u := (Real.log N)^((3:ℝ)/2)
  let v := Real.sqrt N/Real.log N
  (Finset.range (N+1)).filter (fun i : ℕ =>
    2*2^i ≤ N ∧ (if long = 1 then v < (2:ℝ)^i ∧ (2:ℝ)^i ≤ (N:ℝ)/u
      else u < (2:ℝ)^i ∧ (2:ℝ)^i ≤ v))
let budget : ℕ → ℝ := fun N => (N:ℝ)^2 * Real.log N^3
let C₂ : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p:ℝ)-1)^2 else 1
let W : ℕ → ℝ := fun n => ∏ p ∈ n.primeFactors, if 2 < p then 1 + 1 / ((p:ℝ)-2) else 1
let S : ℕ → ℝ := fun n => if 2 ∣ n then 2*C₂*W n else 0
let R : (ℕ → ℝ) → ℕ → ℝ := fun f k => ∑ n ∈ Finset.Ico 1 k, f n * f (k-n)
let B : ℕ → ℕ → ℝ := fun N t =>
  let k := N+1-t
  if 2 ∣ k then R (fun n => if n.Prime then Real.log n else 0) k - ((k:ℝ)-1)*S k else 0
let I : ℕ → ℕ → ℝ := fun N h => ∑ t ∈ Finset.Ioc (h/2) h, ((t:ℝ)/(h:ℝ) - 1/2)*B N t
let O : ℕ → ℕ → ℝ := fun N h => ∑ t ∈ Finset.Ioc h (2*h), (1 - (t:ℝ)/(2*(h:ℝ)))*B N t
let z : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n - 1
let layer : (ℕ → ℝ) → ℕ → ℕ → ℝ := fun f N h =>
  ∑ t ∈ Finset.Icc 1 (2*h), (min t (2*h-t) : ℝ)/(2*(h:ℝ)) * f (N+1-t)
let Rz : ℕ → ℝ := fun k => ∑ n ∈ Finset.Ico 1 k, z n*z (k-n)

let D : ℕ → ℕ → ℝ := layer (fun k => Rz k - ((k:ℝ)-1)*(S k - 1))
(∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 100 ≤ N →
  (∑ i ∈ idx N 0, (D N (2^i))^2) ≤ C*budget N) ↔
(∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 100 ≤ N →
  (∑ i ∈ idx N 0, (I N (2^i) + O N (2^i))^2) ≤ C*budget N)) := by
  intro rh idx budget C₂ W S R B I O z layer Rz D
  exact aaFinish Conjectures.Goldbach.RhSchoenfeldPsi LixiangAnalyticNumberTheory.AdditiveNumberTheory.goldbachRepCount_uniform_upper rh
