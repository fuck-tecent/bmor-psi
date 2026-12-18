import Mathlib
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.CommonGoodPage
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.AnalyticErrorScales

/- We count ordered pairs of comparable primes with a common value of
   (p-1)(q-1), following the strategy of P. Erdős, On the integers which
   are the totient of a product of two primes (1936),
   https://ftp.renyi.hu/~p_erdos/1936-08.pdf .
   Here the moduli are powers of a fixed integer. A prescribed residue
   class enforces the exact part supported on its prime factors.
   The Page estimates are imported from the verified proof 63694cc02. -/
open Finset Function Filter
open scoped Classical
noncomputable section
namespace DasFour

def step (k x : ℕ) := if x.Prime then x+k else x.primeFactors.sup id
def orbit (k p : ℕ) := Set.range (fun i : ℕ => (step k)^[i] p)
def loops (k : ℕ) : Set (Set ℕ) :=
  {C | ∃ x, 2 ≤ x ∧ x ∈ periodicPts (step k) ∧ C = orbit k x}

lemma jump {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (h : 5 ≤ p)
    (hlt : p < 2*q) (he : k+1 = (p-1)*(q-1)) : (step k)^[2] p = q := by
  have e : p+k = (p-1)*q := by
    rw [Nat.mul_sub, Nat.mul_one] at he
    omega
  have hd : 2 ∣ p-1 := by
    obtain ⟨a,ha⟩ := hp.odd_of_ne_two (by omega)
    exact ⟨a, by omega⟩
  obtain ⟨a,ha⟩ := hd
  have hn : (p-1)*q ≠ 0 := (Nat.mul_pos (by omega) hq.pos).ne'
  change step k (step k p) = q
  have sp : step k p = p+k := ite_eq_left hp
  rw [sp, e, step, ite_eq_right (Nat.not_prime_mul (by omega) hq.ne_one)]
  apply le_antisymm
  · apply Finset.sup_le
    intro r hr
    obtain ⟨hrp,hrd,_⟩ := Nat.mem_primeFactors.mp hr
    change r ≤ q
    rcases hrp.dvd_mul.mp hrd with hd|hd
    · rw [ha] at hd
      rcases hrp.dvd_mul.mp hd with hd|hd
      · exact (Nat.le_of_dvd (by decide : 0 < 2) hd).trans hq.two_le
      · have := Nat.le_of_dvd (by omega : 0 < a) hd
        omega
    · exact Nat.le_of_dvd hq.pos hd
  · exact Finset.le_sup (f := id) (Nat.mem_primeFactors.mpr ⟨hq,dvd_mul_left _ _,hn⟩)

def bank (N d a : ℕ) := (Ioc (N/2) N).filter fun p => p.Prime ∧ p ≡ a [MOD d]
def value (z : ℕ × ℕ) := (z.1-1)*(z.2-1)

lemma loop_cap (N k m : ℕ) (hN : 10 ≤ N) (hc : (loops k).encard ≤ (m : ENat))
    (S : Finset (ℕ × ℕ))
    (hS : ∀ z ∈ S, z.1 ∈ Ioc (N/2) N ∧ z.2 ∈ Ioc (N/2) N ∧
      z.1.Prime ∧ z.2.Prime ∧ value z = k+1) :
    S.card ≤ m*4 := by
  let f := fun z : ℕ × ℕ => orbit k z.1
  have flip (z : ℕ × ℕ) (hz : z ∈ S) :
      (step k)^[2] z.1 = z.2 ∧ IsPeriodicPt (step k) 4 z.1 := by
    obtain ⟨ha,hb,hp,hq,he⟩ := hS z hz
    rw [mem_Ioc] at ha hb
    unfold value at he
    have h1 := jump hp hq (by omega) (by omega) he.symm
    have h2 := jump hq hp (by omega) (by omega) (he.symm.trans (Nat.mul_comm ..))
    exact ⟨h1, show (step k)^[2] ((step k)^[2] z.1) = z.1 by rw [h1,h2]⟩
  have hc' : (S.image f).card ≤ m := by
    have hs : ↑(S.image f) ⊆ loops k := by
      intro C hC
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hC
      exact ⟨z.1,(hS z hz).2.2.1.two_le, mk_mem_periodicPts (by decide : 0 < 4)
        (flip z hz).2,rfl⟩
    have hu := (Set.encard_mono hs).trans hc
    rw [Set.encard_coe_eq_coe_finsetCard] at hu
    exact_mod_cast hu
  rw [card_eq_sum_card_fiberwise (f := f) (t := S.image f) (s := S)
    (fun _ h => mem_image_of_mem f h)]
  calc
    _ ≤ ∑ _C ∈ S.image f, 4 := by
      refine sum_le_sum fun C hC => ?_
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hC
      let g := fun i : ℕ => let p := (step k)^[i] z.1; (p, (step k)^[2] p)
      have sub : (S.filter fun w => f w = f z) ⊆ (range 4).image g := by
        intro w hw
        obtain ⟨hw,he⟩ := mem_filter.mp hw
        have hm : w.1 ∈ f z := by rw [← he]; exact ⟨0,rfl⟩
        obtain ⟨i,hi⟩ := hm
        refine mem_image.mpr ⟨i % 4, mem_range.mpr (Nat.mod_lt _ (by decide)), ?_⟩
        change (step k)^[i] z.1 = w.1 at hi
        dsimp only [g]
        rw [(flip z hz).2.iterate_mod_apply i, hi, (flip w hw).1]
      exact (card_le_card sub).trans (card_image_le.trans (by simp))
    _ ≤ m * 4 := by simpa using Nat.mul_le_mul_right 4 hc'


def box (N P n d : ℕ) : Finset (ℕ × ℕ) :=
  bank N (P*d*P) (1+P*d) ×ˢ bank N (P^n/d) 1

lemma left_form {N P d p : ℕ} (hP : 3 ≤ P) (hd : 0 < d)
    (hp : p ∈ bank N (P*d*P) (1+P*d)) :
    ∃ t, p-1 = P*d*t ∧ P.Coprime t := by
  have eq : p % (P*d*P) = (1+P*d) % (P*d*P) := (mem_filter.mp hp).2.2
  have e : 1+P*d < P*d*P := by
    have := Nat.mul_le_mul_left (P*d) hP
    have := Nat.mul_le_mul_left P hd
    nlinarith
  rw [Nat.mod_eq_of_lt e] at eq
  have le := Nat.mod_le p (P*d*P)
  rw [eq] at le
  obtain ⟨u,hu⟩ := (Nat.modEq_iff_exists_eq_add le).mp (mem_filter.mp hp).2.2.symm
  refine ⟨1+P*u,?_,(Nat.coprime_add_mul_left_right ..).2 (by simp)⟩
  rw [hu, add_assoc, Nat.add_sub_cancel_left]
  ring

lemma box_disjoint (N P n : ℕ) (hP : 3 ≤ P) :
    Set.PairwiseDisjoint (↑(P^n).divisors : Set ℕ) (box N P n) := by
  intro d hd e he hne
  refine Finset.disjoint_left.mpr fun z hz hw => ?_
  obtain ⟨t,ht,hct⟩ := left_form hP (Nat.pos_of_mem_divisors hd) (mem_product.mp hz).1
  obtain ⟨u,hu,hcu⟩ := left_form hP (Nat.pos_of_mem_divisors he) (mem_product.mp hw).1
  have eq : d*t = e*u := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < P)
    rw [← mul_assoc, ← mul_assoc, ← ht, ← hu]
  have dc : Nat.Coprime d u := Nat.Coprime.of_dvd_left (Nat.mem_divisors.mp hd).1 (hcu.pow_left n)
  have ec : Nat.Coprime e t := Nat.Coprime.of_dvd_left (Nat.mem_divisors.mp he).1 (hct.pow_left n)
  exact hne (Nat.dvd_antisymm (dc.dvd_mul_right.mp (eq ▸ dvd_mul_right d t : d ∣ e*u))
    (ec.dvd_mul_right.mp (eq.symm ▸ dvd_mul_right e u : e ∣ d*t)))

lemma cap (N P n m : ℕ) (hN : 10 ≤ N) (hP : 3 ≤ P)
    (hc : ∀ k : ℕ, 0 < k → (loops k).encard ≤ (m : ENat)) :
    (∑ d ∈ (P^n).divisors, (box N P n d).card) * (P*P^n) ≤ N*N*(m*4) := by
  let M := P*P^n
  let S := (P^n).divisors.biUnion (box N P n)
  have hM : 0 < M := by unfold M; positivity
  have valid (z : ℕ × ℕ) (hz : z ∈ S) :
      z.1 ∈ Ioc (N/2) N ∧ z.2 ∈ Ioc (N/2) N ∧ z.1.Prime ∧ z.2.Prime ∧
      2 ≤ value z ∧ value z ≤ N*N ∧ M ∣ value z := by
    obtain ⟨d,hd,hb⟩ := mem_biUnion.mp hz
    obtain ⟨hp,hq⟩ := mem_product.mp hb
    obtain ⟨t,ht,_⟩ := left_form hP (Nat.pos_of_mem_divisors hd) hp
    obtain ⟨ha,hpr,_⟩ := mem_filter.mp hp
    obtain ⟨hc,hqr,hmod⟩ := mem_filter.mp hq
    refine ⟨ha,hc,hpr,hqr,?_,?_,?_⟩
    · rw [mem_Ioc] at ha hc
      exact le_trans (by decide : 2 ≤ 2*2) (Nat.mul_le_mul (by omega : 2 ≤ z.1-1) (by omega : 2 ≤ z.2-1))
    · rw [mem_Ioc] at ha hc
      exact Nat.mul_le_mul (by omega : z.1-1 ≤ N) (by omega : z.2-1 ≤ N)
    · have hdq : P^n/d ∣ z.2-1 := (Nat.modEq_iff_dvd' hqr.one_lt.le).mp hmod.symm
      have hm : M = P*d*(P^n/d) := by
        rw [mul_assoc, Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1]
      rw [hm, value, ht]
      exact mul_dvd_mul (dvd_mul_right _ _) hdq
  let f := fun z => value z / M
  have he (z : ℕ × ℕ) (hz : z ∈ S) : value z = f z * M :=
    (Nat.div_mul_cancel (valid z hz).2.2.2.2.2.2).symm
  have hr : Set.MapsTo f S (Icc 1 (N*N/M) : Finset ℕ) := by
    intro z hz
    obtain ⟨_,_,_,_,hl,hu,_⟩ := valid z hz
    refine mem_Icc.mpr ⟨?_,Nat.div_le_div_right hu⟩
    rw [he z hz] at hl
    by_contra! h
    rw [show f z = 0 by omega,zero_mul] at hl
    omega
  have bound : S.card ≤ N*N/M*(m*4) := by
    rw [card_eq_sum_card_fiberwise hr]
    calc
      _ ≤ ∑ _j ∈ Icc 1 (N*N/M), m*4 := by
        refine sum_le_sum fun j hj => ?_
        by_cases ht : 2 ≤ j*M
        · refine loop_cap N (j*M-1) m hN (hc _ (by omega)) _ ?_
          intro z hz
          obtain ⟨hs,hf⟩ := mem_filter.mp hz
          obtain ⟨a,b,c,d,_⟩ := valid z hs
          exact ⟨a,b,c,d,by rw [he z hs,hf]; omega⟩
        · have emp : (S.filter fun z => f z = j) = ∅ := by
            apply eq_empty_iff_forall_notMem.mpr
            intro z hz
            obtain ⟨hs,hf⟩ := mem_filter.mp hz
            have := (valid z hs).2.2.2.2.1
            rw [he z hs,hf] at this
            contradiction
          simp [emp]
      _ = _ := by simp
  rw [← card_biUnion (box_disjoint N P n hP)]
  exact (Nat.mul_le_mul_right M bound).trans (by
    rw [Nat.mul_right_comm]; exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _))


lemma many_divisors {P n : ℕ} (hp : 3 ≤ P) (hn : 0 < n) (hc : 11 ≤ P.primeFactors.card) :
    n^11 ≤ (P^n).divisors.card := by
  rw [Nat.card_divisors (by positivity), Nat.primeFactors_pow P hn.ne']
  refine (Nat.pow_le_pow_right hn hc).trans ?_
  rw [← Finset.prod_const]
  apply Finset.prod_le_prod 
  intro p h
  obtain ⟨h1,h2,h3⟩ := Nat.mem_primeFactors.mp h
  have hf := h1.factorization_pos_of_dvd h3 h2
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  exact le_trans (Nat.le_mul_of_pos_right n hf) (Nat.le_succ _)

lemma modulus_exists : ∃ P : ℕ, 3 ≤ P ∧ 11 ≤ P.primeFactors.card := by
  let s : Finset ℕ := {2,3,5,7,11,13,17,19,23,29,31}
  have h : s ⊆ Nat.primeFactors 200560490130 := by
    intro p hp
    rw [Nat.mem_primeFactors]
    simp only [s,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  exact ⟨_,by decide,le_trans (by decide : 11 ≤ s.card) (card_le_card h)⟩

def rich (N : ℕ) (K : ℝ) := ∀ q a : ℕ, 1 ≤ q → a.Coprime q → (q:ℝ) ≤ K →
    (N:ℝ) ≤ 4 * q * (bank N q a).card * Real.log N

lemma enough (m N P n : ℕ) (K : ℝ) (hN : 10 ≤ N) (hP : 3 ≤ P) (hn : 0 < n)
    (hp : 11 ≤ P.primeFactors.card)
    (hk : ((P:ℝ) * P^n * P) ≤ K) (hr : rich N K)
    (hlarge : 64*m*(P:ℝ)*(Real.log N)^2 < (n:ℝ)^11) :
    ∃ k : ℕ, 0 < k ∧ (m : ENat) < (loops k).encard := by
  by_contra! h
  have hPP : 0 < P := by omega
  have bound := cap N P n m hN hP h
  let L := Real.log N
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  let S := (P^n).divisors
  have hq : (N:ℝ)*N*S.card ≤
      (16*P*L^2)*(((∑ d ∈ S, (box N P n d).card : ℕ):ℝ)*((P:ℝ)*P^n)) := by
    push_cast
    rw [mul_comm ((N:ℝ)*N), ← nsmul_eq_mul, ← sum_const, sum_mul, mul_sum]
    refine sum_le_sum fun d hd => ?_
    obtain ⟨hdv,hne⟩ := Nat.mem_divisors.mp hd
    have hd0 := Nat.pos_of_mem_divisors hd
    have hd1 := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdv
    have hcop : Nat.Coprime (1+P*d) (P*d*P) := by
      apply Nat.Coprime.mul_right
      · simp
      · simp [Nat.coprime_add_mul_left_left]
    have a := hr (P*d*P) (1+P*d) (show 0 < P*d*P by positivity) hcop (by
      refine le_trans ?_ hk
      exact_mod_cast Nat.mul_le_mul_right P (Nat.mul_le_mul_left P hd1))
    have hdiv : P^n/d * d = P^n := Nat.div_mul_cancel hdv
    have b := hr (P^n/d) 1 (Nat.div_pos hd1 hd0) (by simp) (by
      refine le_trans ?_ hk
      have h0 : P^n / d ≤ P*P^n*P :=
        (Nat.div_le_self _ _).trans ((Nat.le_mul_of_pos_left _ hPP).trans (Nat.le_mul_of_pos_right _ hPP))
      exact_mod_cast h0)
    have e : ((P^n/d : ℕ) : ℝ) * d = (P:ℝ)^n := by exact_mod_cast hdiv
    change (N:ℝ) ≤ 4 * ↑(P*d*P) * _ * L at a
    change (N:ℝ) ≤ 4 * ↑(P^n/d) * _ * L at b
    unfold box
    rw [card_product, Nat.cast_mul]
    apply (mul_le_mul a b (by positivity) (by positivity)).trans
    push_cast
    apply le_of_eq
    linear_combination 16 * (P:ℝ)^2 * (bank N (P*d*P) (1+P*d)).card *
      (bank N (P^n/d) 1).card * L^2 * e
  have ub : ((∑ d ∈ S, (box N P n d).card : ℕ):ℝ)*((P:ℝ)*P^n) ≤ (N:ℝ)*N*(m*4) :=
    by exact_mod_cast bound
  have hc : (n:ℝ)^11 ≤ S.card := by exact_mod_cast many_divisors hP hn hp
  have hi := hq.trans (mul_le_mul_of_nonneg_left ub (by positivity))
  have hl : (64*m*(P:ℝ)*L^2) * (N*N:ℝ) < S.card * (N*N:ℝ) :=
    mul_lt_mul_of_pos_right (hlarge.trans_le hc) (by positivity)
  linarith only [hl,hi]


open Real AnalyticNumberTheory.PrimeDistribution SignedArcs

lemma theta_diff (N q a : ℕ) :
    thetaAP N q a - thetaAP (N/2 : ℕ) q a ≤ (bank N q a).card * log N := by
  unfold thetaAP
  rw [Nat.floor_natCast, Nat.floor_natCast]
  have he : Icc 1 N = Icc 1 (N/2) ∪ Ioc (N/2) N := by
    ext p
    simp only [mem_Icc,mem_Ioc,mem_union]
    omega
  have hd : Disjoint (Icc 1 (N/2)) (Ioc (N/2) N) := by
    exact Finset.disjoint_left.mpr fun p h₁ h₂ => (mem_Ioc.mp h₂).1.not_ge (mem_Icc.mp h₁).2
  rw [he, filter_union, sum_union (hd.mono (filter_subset ..) (filter_subset ..)), add_sub_cancel_left]
  refine (sum_le_sum (g := fun _ => log N) ?_).trans (by simp [bank])
  intro p hp
  exact log_le_log (by exact_mod_cast (mem_filter.mp hp).2.1.pos)
    (by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).2)

lemma obtain_rich {N : ℕ} {K U : ℝ} (hN : 10 ≤ N)
    (hK : K ≤ N) (hU : 7*sqrt N ≤ U) (hsmall : 100*K*U ≤ N)
    (hl : log N / log 2 * log N ≤ sqrt N)
    (hd : ∀ k ∈ Icc 1 N, ∀ {q : ℕ} [NeZero q], (q:ℝ)≤K →
          ∀ χ : DirichletCharacter ℂ q, χ≠1 → ‖psiChar k χ‖≤U)
    (ht : ∀ k ∈ Icc 1 N, |Chebyshev.psi k-k|≤U) : rich N K := by
  intro q a hq ha hqK
  haveI : NeZero q := ⟨by omega⟩
  have hφ : (1:ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hU0 : 0 ≤ U := le_trans (by positivity) hU
  have estimate (k : ℕ) (hk : k ∈ Icc 1 N) :
      |thetaAP k q a - k/q.totient| ≤ 6*U := by
    obtain ⟨hk1,hkN⟩ := mem_Icc.mp hk
    have hk1' : (1:ℝ) ≤ k := by exact_mod_cast hk1
    have hkN' : (k:ℝ) ≤ N := by exact_mod_cast hkN
    have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
    have hc := abs_psiAP_sub_main_le_of_uniform_char hk1' hU0 hq ha (hd k hk hqK)
    have hh : log q / log 2 * log k ≤ sqrt N :=
      le_trans (mul_le_mul
        (div_le_div_of_nonneg_right (log_le_log (by linarith) (hqK.trans hK)) (by positivity))
        (log_le_log (by linarith) hkN') (log_nonneg hk1')
        (div_nonneg (log_nonneg (hk1'.trans hkN')) (by positivity))) hl
    have hu : (|Chebyshev.psi k-k| + log q/log 2*log k) / q.totient ≤ 2*U := by
      apply (div_le_iff₀ (by linarith : (0:ℝ) < q.totient)).mpr
      nlinarith [ht k hk, Real.sqrt_nonneg (N:ℝ)]
    have he := abs_psiAP_sub_thetaAP_le k q a
    have hs := Real.sqrt_le_sqrt hkN'
    have hl4 : log 4 ≤ 3 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
    have hv : (log 4 + 4) * 3 * sqrt k ≤ 3*U := by
      nlinarith [mul_le_mul_of_nonneg_right hl4 (Real.sqrt_nonneg (k:ℝ))]
    rw [abs_le] at he hc ⊢
    constructor <;> linarith
  have h1 := (abs_le.mp (estimate N (mem_Icc.mpr ⟨by omega,le_rfl⟩))).1
  have h2 := (abs_le.mp (estimate (N/2) (mem_Icc.mpr ⟨by omega,by omega⟩))).2
  have hf : (↑(N/2 : ℕ) : ℝ)*2 ≤ N := by exact_mod_cast Nat.div_mul_le_self N 2
  have lower : (N:ℝ)/(2*q.totient) ≤ (bank N q a).card * log N + 12*U := by
    have hs : (N:ℝ)/(2*q.totient) ≤ (N:ℝ)/q.totient - ↑(N/2 : ℕ)/q.totient := by
      rw [← sub_div, ← div_div]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith [theta_diff N q a]
  have hφq : (q.totient:ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  have low := (div_le_iff₀ (by positivity : (0:ℝ) < 2*q.totient)).mp lower
  have hsm : 100*(q.totient:ℝ)*U ≤ N :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hφq.trans hqK) (by norm_num)) hU0) hsmall
  have ln := log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast (by omega : 1 ≤ N))
  linarith only [low,hsm,mul_le_mul_of_nonneg_right hφq
    (show 0 ≤ (bank N q a).card * log N by positivity), hU0, Nat.cast_nonneg (α := ℝ) N]


lemma choose_n (P m : ℕ) (hP : 3 ≤ P) :
    ∀ᶠ N : ℕ in atTop, ∃ n : ℕ, 0 < n ∧
      (P:ℝ)*P^n*P ≤ exp ((log N)^(1/5:ℝ)/2) ∧
      64*m*(P:ℝ)*(log N)^2 < (n:ℝ)^11 := by
  let D := 4 * log P
  have hp : (1:ℝ) < P := by exact_mod_cast (by omega : 1 < P)
  have hd : 0 < D := mul_pos (by norm_num) (log_pos hp)
  have ht : Tendsto (fun N : ℕ => (log N)^(1/5:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/5)).comp
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [ht.eventually_gt_atTop (2*D),
    ht.eventually_gt_atTop (64*m*P*(2*D)^11), eventually_ge_atTop 1] with N h1 h2 h3
  let t := (log N)^(1/5:ℝ)
  change 2*D < t at h1
  change 64*m*P*(2*D)^11 < t at h2
  have ht0 : 0 < t := by linarith
  let n := ⌊t/D⌋₊
  have hn : (n:ℝ)*D ≤ t := (le_div_iff₀ hd).mp (Nat.floor_le (by positivity))
  have hlt : t < ((n:ℝ)+1)*D := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
  have hn2 : t ≤ (n:ℝ)*(2*D) := by linarith
  have hn0 : 0 < n := by
    by_contra! h
    rw [show n = 0 by omega,Nat.cast_zero,zero_mul] at hn2
    linarith
  refine ⟨n,hn0,?_,?_⟩
  · apply (log_le_iff_le_exp (by positivity : 0 < (P:ℝ)*P^n*P)).mp
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_pow]
    change log P + (n:ℝ)*log P + log P ≤ t/2
    unfold D at hn h1
    linarith
  · have hpow : t^10 = (log N)^2 := by
      unfold t
      rw [← Real.rpow_mul_natCast (log_nonneg (by exact_mod_cast h3))]
      norm_num
    have hlt' := mul_lt_mul_of_pos_right h2 (pow_pos ht0 10)
    have hb := pow_le_pow_left₀ ht0.le hn2 11
    rw [mul_pow] at hb
    apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ (2*D)^11)
    rw [← hpow]
    linarith only [hlt', hb]


lemma scales (A b : ℝ) (ha : 0 < A) (hb : 0 < b) :
    ∀ᶠ N : ℕ in atTop, ∀ K : ℝ, 2 ≤ K → K ≤ exp ((log N)^(1/5:ℝ)) →
      K ≤ N ∧ log N / log 2 * log N ≤ sqrt N ∧
      100*K*max (7*sqrt N) (A*N*exp (-b*sqrt (log (sqrt N)))) ≤ N := by
  have ht : Tendsto (fun N : ℕ => log N) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_stretched_exp_lt_power (1/5) 1 (1/2) 700 (by norm_num) (by norm_num) (by norm_num))
  have h2 := ht.eventually (eventual_power_le_stretched_exp 2 1 (1/2) (1/log 2)
    (by norm_num) (by norm_num) (by positivity))
  have h3 := ht.eventually (eventual_exp_dominates_mixed_cutoff (100*A) (b/2) 1 0 1
    (by positivity) (by positivity) (by norm_num))
  filter_upwards [h1,h2,h3,eventually_ge_atTop 2] with N hr hs ht' hn
  intro K hk hK
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hn0 : (0:ℝ) < N := by linarith
  have hL := log_nonneg hn'
  have r : 700*K ≤ sqrt N := by
    rw [sqrt_eq_rpow]
    exact le_trans (mul_le_mul_of_nonneg_left hK (by norm_num)) (by simpa only [one_mul] using hr.le)
  have sr := sq_sqrt hn0.le
  refine ⟨by nlinarith,?_,?_⟩
  · have he : exp (1/2*log N) = sqrt N := by
      rw [mul_comm, ← Real.rpow_def_of_pos hn0, sqrt_eq_rpow]
    change 1/log 2 * (log N)^(2:ℝ) < exp (1/2*(log N)^(1:ℝ)) at hs
    rw [Real.rpow_one, he, Real.rpow_two] at hs
    apply le_trans _ hs.le
    apply le_of_eq
    ring
  · rw [mul_max_of_nonneg _ _ (by linarith : 0 ≤ 100*K)]
    apply max_le
    · linarith only [sr, mul_le_mul_of_nonneg_right r (sqrt_nonneg (N:ℝ))]
    · have hsq : sqrt (log N)/2 ≤ sqrt (log (sqrt N)) := by
        rw [log_sqrt hn0.le, Real.le_sqrt (by positivity) (by positivity)]
        nlinarith [sq_sqrt hL]
      have hex : K * exp (-b*sqrt (log (sqrt N))) ≤
          exp ((log N)^(1/5:ℝ) - b/2 * sqrt (log N)) := by
        apply le_trans (mul_le_mul_of_nonneg_right hK (exp_pos _).le)
        rw [← exp_add, exp_le_exp]
        nlinarith
      change 100*A*(log N)^(0:ℝ) * exp (1*(log N)^(1/5:ℝ)-b/2*sqrt (log N)) < 1 at ht'
      rw [Real.rpow_zero, mul_one, one_mul] at ht'
      have hh := (mul_le_mul_of_nonneg_left hex (show 0 ≤ 100*A by positivity)).trans ht'.le
      linarith only [mul_le_mul_of_nonneg_right hh hn0.le]

theorem result (m : ℕ) : ∃ k : ℕ, 0 < k ∧ (m : ENat) < (loops k).encard := by
  obtain ⟨P,hP,hp⟩ := modulus_exists
  obtain ⟨_,A,b,_,_,ha,hb,H⟩ := cofinal_integer_page_choice
  obtain ⟨N,⟨K,hk,_,hkl,hku,hd,ht⟩,hs,⟨n,hn,hfit,hbig⟩,hN⟩ :=
    (H.and_eventually ((scales A b ha hb).and ((choose_n P m hP).and (eventually_ge_atTop 10)))).exists
  obtain ⟨hK,hl,hsmall⟩ := hs K hk hku
  have hr := obtain_rich hN hK (le_max_left _ _) hsmall hl hd ht
  exact enough m N P n K hN hP hn hp (hfit.trans hkl) hr hbig

end DasFour
end

theorem Conjectures.ArxivProblems.DasLoops : (by
  classical
  exact
    let T := fun k x : ℕ => if x.Prime then x+k else x.primeFactors.sup id
    ∀ m : ℕ, ∃ k : ℕ, 0 < k ∧ (m : ENat) < {C : Set ℕ | ∃ x : ℕ, 2 ≤ x ∧ x ∈ Function.periodicPts (T k) ∧ C = Set.range (fun i : ℕ => (T k)^[i] x)}.encard) := by
  exact DasFour.result

