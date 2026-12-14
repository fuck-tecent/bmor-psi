import Conjectures.Goldbach.Ogp04BoxesMain.RoughEstimate

/- Factor -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical


def primesAt (z : ℝ) := gPrimaryPrimes ⌊z⌋₊

def part (P : Finset G) (a : G) := primary (∏ p ∈ P, p ^ gVal a p)

def soft (P : Finset G) (y : ℝ) :=
  (gPrimaryBall ⌊y⌋₊).filter (fun d => gPrimeFactors d ⊆ P)

lemma norm_nat (p : G) : N p = (gnorm p:ℝ) := (normG p).trans (B2S.norm_g p).symm

lemma primary_at {z : ℝ} {p : G} (h : p ∈ primesAt z) : IsPrimaryPrime p :=
  (mem_gPrimaryPrimes.mp h).1

lemma part_raw {P : Finset G} (hP : ∀ p ∈ P, IsPrimaryPrime p) (a : G) :
    ∏ p ∈ P, p ^ gVal a p ≠ 0 :=
  prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hP p hp).2.ne_zero

lemma part_prime {P : Finset G} (hP : ∀ p ∈ P, IsPrimaryPrime p) (a : G) :
    IsPrimary (part P a) := isPrimary_primary (part_raw hP a)

lemma part_dvd {P : Finset G} (hP : ∀ p ∈ P, IsPrimaryPrime p) {a : G} (ha : a ≠ 0) :
    part P a ∣ a := by
  let S := P ∩ gPrimeFactors a
  have hsub : S ⊆ P := inter_subset_left
  have he : (∏ p ∈ S, p ^ gVal a p) = ∏ p ∈ P, p ^ gVal a p := by
    refine prod_subset hsub fun p hp hps => ?_
    rw [gVal_eq_zero_of_not_mem ha (hP p hp) (fun h => hps (mem_inter.mpr ⟨hp,h⟩)),pow_zero]
  rw [part,← he]
  exact (primary_associated _).dvd.trans ((prod_dvd_prod_of_subset _ _ _ (inter_subset_right
    (s₁:=P))).trans (associated_prod_gPrimeFactors _ ha).dvd')

lemma part_val {P : Finset G} (hP : ∀ p ∈ P, IsPrimaryPrime p) (a : G)
    {p : G} (hp : IsPrimaryPrime p) :
    gVal (part P a) p = if p ∈ P then gVal a p else 0 := by
  rw [part,gVal_primary (part_raw hP a) hp.2,gVal_prod_prime_pows hP _ hp]

lemma part_spec {P : Finset G} (hP : ∀ p ∈ P, IsPrimaryPrime p) {a : G} (ha : a ≠ 0) :
    gPrimeFactors (part P a) ⊆ P ∧
    ∃ m : G, a = m * part P a ∧ hits P m = ∅ := by
  have hd := isPrimary_ne_zero (part_prime hP a)
  constructor
  · intro p hp
    obtain ⟨_,hp,hdiv⟩ := mem_gPrimeFactors.mp hp
    have hv := (gVal_pos_iff hd hp.2).mpr hdiv
    rw [part_val hP a hp] at hv
    split at hv
    · assumption
    · omega
  obtain ⟨m,hm⟩ := part_dvd hP ha
  have hm0 : m ≠ 0 := right_ne_zero_of_mul (show part P a * m ≠ 0 by rw [← hm]; exact ha)
  refine ⟨m,hm.trans (mul_comm _ _),eq_empty_iff_forall_notMem.mpr ?_⟩
  intro p hp
  obtain ⟨hp,hdiv⟩ := mem_filter.mp hp
  have hv := (gVal_pos_iff hm0 (hP p hp).2).mpr hdiv
  have h1 := gVal_mul hd hm0 (hP p hp).2
  rw [← hm,part_val hP a (hP p hp),ite_eq_left hp] at h1
  omega

lemma part_mul {P : Finset G} (hP : ∀ p ∈ P, IsPrimaryPrime p) {m d : G}
    (hm : m ≠ 0) (hr : hits P m = ∅) (hd : IsPrimary d) (hs : gPrimeFactors d ⊆ P) :
    part P (m*d) = d ∧ IsCoprime m d := by
  have hd0 := isPrimary_ne_zero hd
  have hno (p : G) (hp : p ∈ P) : ¬ p ∣ m := by
    intro h
    have he : p ∈ hits P m := mem_filter.mpr ⟨hp,h⟩
    rw [hr] at he
    exact notMem_empty p he
  constructor
  · have he : (∏ p ∈ P, p ^ gVal (m*d) p) = ∏ p ∈ gPrimeFactors d, p ^ gVal d p := by
      rw [prod_subset hs (f:=fun p => p ^ gVal d p) (fun p hp hps => by
        rw [gVal_eq_zero_of_not_mem hd0 (hP p hp) hps,pow_zero])]
      apply prod_congr rfl
      intro p hp
      have hv := (gVal_pos_iff hm (hP p hp).2).not.mpr (hno _ hp)
      rw [gVal_mul hm hd0 (hP p hp).2,Nat.eq_zero_of_not_pos hv,zero_add]
    unfold part
    rw [he,← associated_iff_primary_eq.mp (associated_prod_gPrimeFactors d hd0),primary_eq_self hd]
  · refine (gCoprime_iff_isCoprime hm hd0).mp ⟨hm,hd0,disjoint_left.mpr ?_⟩
    exact fun p hp hpd => hno p (hs hpd) (mem_gPrimeFactors.mp hp).2.2

lemma part_norm {P : Finset G} (a : G) :
    N (part P a) = ∏ p ∈ P, (N p)^gVal a p := by
  simp only [norm_nat,part,gnorm_primary,gnorm_prod,gnorm_pow,Nat.cast_prod,Nat.cast_pow]

lemma part_log {P : Finset G} (hP : ∀ p ∈ P, IsPrimaryPrime p) (a : G) :
    log (N (part P a)) = ∑ p ∈ P, (gVal a p:ℝ) * log (N p) := by
  rw [part_norm,log_prod (fun p hp => pow_ne_zero _ (npos (hP p hp).2.ne_zero).ne')]
  simp only [log_pow]

end B2.Polar
end

/- Moment -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical


def nzDisc (y : ℝ) := (disc y).erase 0

lemma nz_mem {a : G} {y : ℝ} (hy : 0 ≤ y) : a ∈ nzDisc y ↔ a ≠ 0 ∧ N a ≤ y := by
  rw [nzDisc,mem_erase,disc_mem hy]

lemma nz_empty {y : ℝ} (hy : 0 < y) (h : y < 1) : nzDisc y = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro a ha
  obtain ⟨ha,hb⟩ := (nz_mem hy.le).mp ha
  rw [norm_nat] at hb
  exact h.not_ge ((show (1:ℝ) ≤ gnorm a by exact_mod_cast (gnorm_pos_iff a).mpr ha).trans hb)

lemma nz_bound {y : ℝ} (hy : 0 < y) : ((nzDisc y).card:ℝ) ≤ 16*y := by
  rcases lt_or_ge y 1 with h|h
  · rw [nz_empty hy h,card_empty,Nat.cast_zero]; positivity
  refine (Nat.cast_le.mpr (card_le_card (erase_subset _ _))).trans ((card_ball (one_le_sqrt.mpr h)).trans_eq ?_)
  rw [sq_sqrt hy.le]

lemma p_two {p : G} (hp : Prime p) : 2 ≤ N p := by
  rw [norm_nat]
  exact_mod_cast gnorm_prime_ge_two hp

def inflation (P : Finset G) (z : ℝ) (a : G) := exp (log (N (part P a))/(4*log z))

lemma inflate_step {P : Finset G} (hP : ∀ q ∈ P, IsPrimaryPrime q)
    {p : G} (hp : IsPrimaryPrime p) (hn : p ∉ P) {y : ℝ} (hy : 0 < y) (z : ℝ) :
    (∑ a ∈ nzDisc y, inflation (insert p P) z a) =
      (∑ a ∈ nzDisc y, inflation P z a) +
        exp (log (N p)/(4*log z))*(∑ a ∈ nzDisc (y/N p), inflation (insert p P) z a) -
        (∑ a ∈ nzDisc (y/N p), inflation P z a) := by
  let Q := insert p P
  have hQ : ∀ q ∈ Q, IsPrimaryPrime q := by
    intro q hq
    rcases mem_insert.mp hq with rfl|h
    · exact hp
    · exact hP _ h
  have hp0 := hp.2.ne_zero
  have hN := npos hp0
  rw [add_sub_assoc,← sub_eq_iff_eq_add',← sum_sub_distrib]
  have hs : (nzDisc y).filter (p ∣ ·) ⊆ nzDisc y := filter_subset _ _
  rw [← sum_subset hs]
  · rw [mul_sum,← sum_sub_distrib]
    symm
    apply sum_bij (fun a _ => p*a)
    · intro a ha
      obtain ⟨ha,hb⟩ := (nz_mem (by positivity : 0 ≤ y/N p)).mp ha
      refine mem_filter.mpr ⟨(nz_mem hy.le).mpr ⟨mul_ne_zero hp0 ha,?_⟩,dvd_mul_right _ _⟩
      rw [nmul,mul_comm]; exact (le_div_iff₀ hN).mp hb
    · exact fun a _ b _ h => mul_left_cancel₀ hp0 h
    · intro b hb
      obtain ⟨hb,⟨a,rfl⟩⟩ := mem_filter.mp hb
      obtain ⟨ha,hb⟩ := (nz_mem hy.le).mp hb
      rw [nmul,mul_comm] at hb
      exact ⟨a,(nz_mem (by positivity)).mpr ⟨right_ne_zero_of_mul ha,(le_div_iff₀ hN).mpr hb⟩,rfl⟩
    · intro a ha
      have ha' := (mem_erase.mp ha).1
      have he (q : G) (hq : q ∈ P) : gVal (p*a) q = gVal a q := by
        have hq' := hP q hq
        have hne : q ≠ p := by rintro rfl; contradiction
        have hd := primaryPrime_not_dvd_of_ne hq' hp hne
        have h0 := Nat.eq_zero_of_not_pos ((gVal_pos_iff hp0 hq'.2).not.mpr hd)
        rw [gVal_mul hp0 ha' hq'.2,h0,zero_add]
      have he' : log (N (part P (p*a))) = log (N (part P a)) := by
        rw [part_log hP,part_log hP]
        exact sum_congr rfl fun q hq => by rw [he q hq]
      have hh (b : G) : log (N (part Q b)) =
          (gVal b p:ℝ)*log (N p)+log (N (part P b)) := by
        rw [part_log hQ,part_log hP,show Q = insert p P from rfl,sum_insert hn]
      have h1 : log (N (part Q (p*a))) = log (N p)+log (N (part Q a)) := by
        rw [hh,hh,he',gVal_mul hp0 ha' hp.2,gVal_self_of_prime hp.2]
        push_cast
        ring
      unfold inflation
      rw [h1,add_div,exp_add,he']
  · intro a ha ha'
    have hnd : ¬ p ∣ a := fun h => ha' (mem_filter.mpr ⟨ha,h⟩)
    have h0 := Nat.eq_zero_of_not_pos ((gVal_pos_iff (mem_erase.mp ha).1 hp.2).not.mpr hnd)
    unfold inflation
    rw [part_log hQ,part_log hP,sum_insert hn,h0]
    simp

end B2.Polar
end

/- Rankin -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical


lemma rankin_aux {a p C : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/4) (hp : 2 ≤ p)
    (hc : 0 < C) (A B : ℝ → ℝ) (hA : ∀ y : ℝ, 0 < y → A y ≤ C*y)
    (h0 : ∀ y : ℝ, 0 < y → y < 1 → B y = A y)
    (h : ∀ y : ℝ, 0 < y → B y = A y + exp a * B (y/p) - A (y/p))
    (y : ℝ) (hy : 0 < y) :
    B y ≤ C*exp (8*a/p)*y := by
  have hp0 : 0 < p := by linarith
  have hu : exp a ≤ 1+2*a := by
    refine (exp_bound_div_one_sub_of_interval ha (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hb : (exp a - 1)*p + exp a * (8*a) ≤ 8*a*p := by
    nlinarith only [mul_le_mul_of_nonneg_right hu hp0.le,mul_le_mul_of_nonneg_right hu ha,
      mul_le_mul_of_nonneg_left hp ha,mul_le_mul_of_nonneg_left ha' ha]
  have aux (n : ℕ) (v : ℝ) (hv : 0 < v) (hn : v < n) :
      B v - A v ≤ (8*a/p)*(C*v) := by
    induction n generalizing v with
    | zero => simp at hn; linarith
    | succ n ih =>
      by_cases hv1 : v < 1
      · rw [h0 _ hv hv1,sub_self]
        positivity
      have hn' : v/p < n := by
        push_cast at hn
        have hnpos : (0:ℝ) < n := by linarith
        have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (Nat.cast_pos.mp hnpos)
        rw [div_lt_iff₀ hp0]
        nlinarith [mul_le_mul_of_nonneg_left hp hnpos.le]
      have hi := ih _ (by positivity) hn'
      have he : 0 ≤ exp a - 1 := by linarith [add_one_le_exp a]
      rw [h v hv,show A v + exp a * B (v/p) - A (v/p) - A v =
        (exp a - 1)*A (v/p) + exp a * (B (v/p) - A (v/p)) by ring]
      refine (add_le_add (mul_le_mul_of_nonneg_left (hA _ (by positivity)) he)
        (mul_le_mul_of_nonneg_left hi (exp_pos _).le)).trans ?_
      field_simp
      linarith only [hb]
  have hh := aux (⌊y⌋₊+1) y hy (by push_cast; exact Nat.lt_floor_add_one y)
  have h1 := mul_le_mul_of_nonneg_right (add_one_le_exp (8*a/p)) (by positivity : 0 ≤ C*y)
  linarith only [hh,h1,hA y hy]

lemma rankin_sum {z : ℝ} (hz : 5 ≤ z) (P : Finset G) (hP : P ⊆ primesAt z) (y : ℝ) (hy : 0 < y) :
    (∑ a ∈ nzDisc y, inflation P z a) ≤
      (16*exp (∑ p ∈ P, 8*(log (N p)/(4*log z))/N p))*y := by
  induction P using Finset.induction_on generalizing y with
  | empty =>
    simpa [inflation,part,primary_eq_self isPrimary_one,N,Zsqrtd.norm_one] using nz_bound hy
  | @insert p P hn ih =>
    have hp := primary_at (hP (mem_insert_self _ _))
    have hs : P ⊆ primesAt z := (subset_insert _ _).trans hP
    have hpn := p_two hp.2
    have hnz : N p ≤ z := by
      rw [norm_nat]
      exact (Nat.le_floor_iff (by linarith)).mp
        (mem_gPrimaryPrimes.mp (hP (mem_insert_self _ _))).2
    have hl := log_pos (by linarith : 1 < z)
    have ha := log_nonneg (by linarith : 1 ≤ N p)
    rw [sum_insert hn,add_comm,exp_add,← mul_assoc]
    apply rankin_aux (A:=fun v => ∑ a ∈ nzDisc v, inflation P z a)
      (B:=fun v => ∑ a ∈ nzDisc v, inflation (insert p P) z a)
      (by positivity) _ hpn (by positivity) (fun v hv => ih hs v hv) _ _ y hy
    · rw [div_le_iff₀ (by positivity)]
      linarith [log_le_log (by linarith) hnz]
    · intro v hv hv'
      rw [nz_empty hv hv']
      simp
    · exact fun _ hv => inflate_step (fun _ hh => primary_at (hs hh)) hp hn hv z

lemma theta_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → (∑ p ∈ primesAt x, log (N p)) ≤ C*x := by
  obtain ⟨C,hc,he⟩ := theta_uniform
  refine ⟨C,hc,?_⟩
  intro x hx
  have hx0 : 0 < x := by linarith
  have hb := he x hx
  have heq : poly2 (primesTo x) (fun p => (primeWeight x p:ℂ)) 0 = ((gTheta ⌊x⌋₊ / x:ℝ):ℂ) := by
    have hp (p : G) : phase2 p 0 = 1 := by simp [phase2,arch]
    simp only [poly2,hp,mul_one,primeWeight,norm_nat,gTheta,primesTo,← Complex.ofReal_sum,← sum_div]
  rw [heq,Complex.norm_real,Real.norm_of_nonneg (div_nonneg (gTheta_nonneg _) hx0.le),
    div_le_iff₀ hx0] at hb
  simpa only [primesAt,norm_nat,gTheta] using hb

end B2.Polar
end

/- Tail -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical


lemma theta_cost : ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, 5 ≤ z →
    (∑ p ∈ primesAt z, log (N p)/N p) ≤ C*log z := by
  obtain ⟨C,hC,h⟩ := theta_bound
  refine ⟨6*C,by positivity,?_⟩
  have aux (n : ℕ) (z : ℝ) (hz : 0 < z) (hn : z ≤ (2:ℝ)^n) :
      (∑ p ∈ primesAt z, log (N p)/N p) ≤ 2*C*n := by
    induction n generalizing z with
    | zero =>
      have he : primesAt z = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro p hp
        have hn' : N p ≤ z := by
          rw [norm_nat]
          exact (Nat.le_floor_iff hz.le).mp (mem_gPrimaryPrimes.mp hp).2
        linarith [p_two (primary_at hp).2]
      simp [he]
    | succ n ih =>
      rw [pow_succ] at hn
      have hi := ih (z/2) (by positivity) (by linarith)
      have hs : primesAt (z/2) ⊆ primesAt z := by
        intro p hp
        exact mem_gPrimaryPrimes.mpr ⟨primary_at hp,(mem_gPrimaryPrimes.mp hp).2.trans
          (Nat.floor_mono (by linarith))⟩
      let S := primesAt z \ primesAt (z/2)
      have hb : (∑ p ∈ S, log (N p)/N p) ≤ 2*C := by
        by_cases hz' : 2 ≤ z
        · have hh : ∑ p ∈ S, log (N p) ≤ C*z := by
            refine (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun p hp _ =>
              log_nonneg (by linarith [p_two (primary_at hp).2]))).trans (h z hz')
          refine le_trans (b:=(∑ p ∈ S, log (N p))/(z/2)) ?_ ((div_le_iff₀ (by positivity)).mpr
            (by linarith only [hh]))
          rw [sum_div]
          apply sum_le_sum
          intro p hp
          obtain ⟨hp,hq⟩ := mem_sdiff.mp hp
          have hu : z/2 ≤ N p := le_of_not_gt fun hh => hq (mem_gPrimaryPrimes.mpr
            ⟨primary_at hp,Nat.le_floor (by rw [← norm_nat]; exact hh.le)⟩)
          exact div_le_div_of_nonneg_left (log_nonneg (by linarith [p_two (primary_at hp).2]))
            (by positivity) hu
        have he : S = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro p hp
          have hp' := (mem_sdiff.mp hp).1
          have hn' : N p ≤ z := by
            rw [norm_nat]
            exact (Nat.le_floor_iff hz.le).mp (mem_gPrimaryPrimes.mp hp').2
          linarith [p_two (primary_at hp').2]
        rw [he,sum_empty]
        positivity
      rw [← sum_sdiff hs,Nat.cast_succ]
      unfold S at hb
      linarith only [hi,hb]
  intro z hz
  have hz0 : 0 < z := by linarith
  have hl : 1 ≤ log z := (le_log_iff_exp_le hz0).mpr (by linarith [exp_one_lt_d9])
  let n := ⌈2*log z⌉₊
  have hn : z ≤ (2:ℝ)^n := by
    rw [← log_le_log_iff hz0 (by positivity),log_pow]
    have hnn : 2*log z ≤ n := Nat.le_ceil _
    nlinarith [log_two_rng.1]
  have hn' : (n:ℝ) ≤ 2*log z+1 := (Nat.ceil_lt_add_one (by linarith)).le
  refine (aux n z hz0 hn).trans ?_
  nlinarith

def heavy (z D : ℝ) (a : G) := D ≤ log (N (part (primesAt z) a))

lemma thick_count : ∃ C : ℝ, 0 < C ∧ ∀ z y D : ℝ, 5 ≤ z → 0 < y →
    (((nzDisc y).filter (heavy z D)).card:ℝ) * exp (D/(4*log z)) ≤ C*y := by
  obtain ⟨C,hC,h⟩ := theta_cost
  refine ⟨16*exp (2*C),by positivity,?_⟩
  intro z y D hz hy
  have hl : 0 < log z := log_pos (by linarith)
  have hb : ∑ p ∈ primesAt z, 8*(log (N p)/(4*log z))/N p ≤ 2*C := by
    have he : ∑ p ∈ primesAt z, 8*(log (N p)/(4*log z))/N p =
        2*(∑ p ∈ primesAt z, log (N p)/N p)/log z := by
      rw [mul_sum,sum_div]
      exact sum_congr rfl fun _ _ => by ring
    rw [he,div_le_iff₀ hl]
    linarith only [h z hz]
  rw [← nsmul_eq_mul,← sum_const]
  have hi := rankin_sum hz _ (Subset.refl (primesAt z)) y hy
  refine le_trans ?_ (hi.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hb) (by norm_num)) hy.le))
  refine (sum_le_sum (s:=(nzDisc y).filter (heavy z D)) (g:=inflation (primesAt z) z)
    (fun a ha => ?_)).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => (exp_pos _).le))
  exact exp_le_exp.mpr (div_le_div_of_nonneg_right (mem_filter.mp ha).2 (by positivity))

end B2.Polar
end

/- Join -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical


def thick (x Y z : ℝ) :=
  (ringSet x).filter (fun a => Y < N (part (primesAt z) a))

def thin (x Y z : ℝ) :=
  (ringSet x).filter (fun a => N (part (primesAt z) a) ≤ Y)

def hard (x z : ℝ) := roughOn z (nzDisc (2*x)) id

lemma ring_num {x : ℝ} (hx : 0 < x) {a : G} :
    a ∈ ringSet x ↔ x/2 ≤ N a ∧ N a ≤ 2*x := by
  rw [ring_iff hx,shell,N,normG]

lemma ring_in {x : ℝ} (hx : 0 < x) {a : G} (ha : a ∈ ringSet x) : a ∈ nzDisc (2*x) := by
  obtain ⟨h1,h2⟩ := (ring_num hx).mp ha
  exact (nz_mem (by positivity)).mpr ⟨nzN (by linarith),h2⟩

lemma soft_mem {Y : ℝ} (hy : 0 ≤ Y) {P : Finset G} {d : G} :
    d ∈ soft P Y ↔ (IsPrimary d ∧ N d ≤ Y) ∧ gPrimeFactors d ⊆ P := by
  rw [soft,mem_filter,mem_gPrimaryBall,norm_nat,Nat.le_floor_iff hy]

lemma hard_mul {x Y z : ℝ} (hy : 0 ≤ Y) {m d : G}
    (hm : m ∈ hard x z) (hd : d ∈ soft (primesAt z) Y) :
    part (primesAt z) (m*d) = d ∧ IsCoprime m d := by
  obtain ⟨hm,hr⟩ := mem_filter.mp hm
  obtain ⟨⟨hd,_⟩,hsub⟩ := (soft_mem hy).mp hd
  exact part_mul (fun _ h => primary_at h) (mem_erase.mp hm).1 hr hd hsub

lemma hard_join {x Y : ℝ} (hx : 0 < x) (hy : 0 ≤ Y) (z : ℝ)
    {F : G → ℂ} (hf : Mult F) :
    (∑ a ∈ thin x Y z, F a * phi bump x a) =
      ∑ m ∈ hard x z, ∑ d ∈ soft (primesAt z) Y, F m * F d * phi bump x (m*d) := by
  symm
  rw [← sum_product']
  let U := hard x z ×ˢ soft (primesAt z) Y
  let V := U.filter (fun a => a.1*a.2 ∈ ringSet x)
  have hv : V ⊆ U := filter_subset _ _
  rw [← sum_subset hv]
  · refine sum_bij (fun a _ => a.1*a.2) ?_ ?_ ?_ ?_
    · rintro ⟨m,d⟩ h
      obtain ⟨h,hr⟩ := mem_filter.mp h
      obtain ⟨hm,hd⟩ := mem_product.mp h
      refine mem_filter.mpr ⟨hr,?_⟩
      rw [(hard_mul hy hm hd).1]
      exact ((soft_mem hy).mp hd).1.2
    · rintro ⟨m,d⟩ h ⟨m',d'⟩ h' he
      obtain ⟨hm,hd⟩ := mem_product.mp (hv h)
      obtain ⟨hm',hd'⟩ := mem_product.mp (hv h')
      have h1 := (hard_mul hy hm hd).1
      change m*d = m'*d' at he
      rw [he,(hard_mul hy hm' hd').1] at h1
      change d' = d at h1
      subst d'
      have hd0 := isPrimary_ne_zero ((soft_mem hy).mp hd).1.1
      exact Prod.ext (mul_right_cancel₀ hd0 he) rfl
    · intro a ha
      obtain ⟨hr,hu⟩ := mem_filter.mp ha
      obtain ⟨ha0,ha2⟩ := (nz_mem (by positivity)).mp (ring_in hx hr)
      obtain ⟨hd,m,hm,hr'⟩ := part_spec (P:=primesAt z) (fun _ h => primary_at h) ha0
      have hm0 : m ≠ 0 := left_ne_zero_of_mul (show m*part (primesAt z) a ≠ 0 by rw [← hm]; exact ha0)
      have hm1 : N m ≤ N a := by
        rw [norm_nat,norm_nat]
        exact Nat.cast_le.mpr (gnorm_le_of_dvd ha0 ⟨_,hm⟩)
      have hmh : m ∈ hard x z :=
        mem_filter.mpr ⟨(nz_mem (by positivity)).mpr ⟨hm0,hm1.trans ha2⟩,hr'⟩
      have hds : part (primesAt z) a ∈ soft (primesAt z) Y :=
        (soft_mem hy).mpr ⟨⟨part_prime (fun _ h => primary_at h) _,hu⟩,hd⟩
      refine ⟨(m,part (primesAt z) a),mem_filter.mpr ⟨mem_product.mpr ⟨hmh,hds⟩,?_⟩,hm.symm⟩
      change m*part (primesAt z) a ∈ ringSet x
      rwa [← hm]
    · intro a ha
      obtain ⟨hm,hd⟩ := mem_product.mp (hv ha)
      rw [hf.2.2 _ _ (mem_erase.mp (mem_filter.mp hm).1).1
        (isPrimary_ne_zero ((soft_mem hy).mp hd).1.1) (hard_mul hy hm hd).2]
  · intro a ha hb
    have h : ¬ shell x (a.1*a.2) := fun h => hb (mem_filter.mpr ⟨ha,(ring_iff hx).mpr h⟩)
    rw [phi_zero hx cutoff h,mul_zero]

end B2.Polar
end
