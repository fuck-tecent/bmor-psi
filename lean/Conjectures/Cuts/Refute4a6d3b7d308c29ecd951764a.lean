import Mathlib

open Finset Filter
namespace CutGainRefutation

theorem thin : ∃ d : ℕ, 0 < d ∧ 200000 * (2*d).totient < d := by
  by_contra! bad
  have h (n : ℕ) : n ≤ 400000 * n.totient := by
    by_cases hn : n = 0
    · simp [hn]
    have b := bad n (by omega)
    rcases Nat.even_or_odd n with he|ho
    · rw [Nat.totient_two_mul_of_even he] at b
      omega
    · rw [Nat.totient_two_mul_of_odd ho] at b
      omega
  obtain ⟨t,ht⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
    (eventually_gt_atTop 400000)).exists
  let n := t.factorial
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.factorial_pos t
  have hs : (∑ i ∈ range t, n / (i+1)) ≤ 400000*n := by
    calc
      _ ≤ ∑ i ∈ range t, 400000 * (n / (i+1)).totient := sum_le_sum fun i _ => h _
      _ = 400000 * ∑ i ∈ range t, (n / (i+1)).totient := (mul_sum ..).symm
      _ ≤ 400000 * ∑ d ∈ n.divisors, (n / d).totient := by
        gcongr
        let f := fun d : ℕ => (n / d).totient
        have sub : (range t).image Nat.succ ⊆ n.divisors := by
          intro d hd
          obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
          exact Nat.mem_divisors.mpr ⟨Nat.dvd_factorial (Nat.succ_pos i) (mem_range.mp hi),
            (Nat.factorial_pos _).ne'⟩
        have s := sum_le_sum_of_subset_of_nonneg (f := f) sub (fun _ _ _ => Nat.zero_le _)
        rw [sum_image (fun _ _ _ _ he => Nat.succ.inj he)] at s
        exact s
      _ = _ := by rw [Nat.sum_div_divisors n Nat.totient, Nat.sum_totient]
  have hlt := mul_lt_mul_of_pos_left ht hn
  apply (not_le_of_gt hlt)
  rw [mul_sum, mul_comm (n : ℝ) 400000]
  have hc : (↑(∑ i ∈ range t, n / (i+1)) : ℝ) ≤ 400000 * n := by exact_mod_cast hs
  rw [Nat.cast_sum] at hc
  refine le_trans (le_of_eq (sum_congr rfl ?_)) hc
  intro i hi
  rw [Nat.cast_div (Nat.dvd_factorial (Nat.succ_pos i) (mem_range.mp hi)) (by positivity),
    Nat.cast_succ, mul_one_div]

def primes (x m a : ℕ) := (Ioc 0 x).filter (fun p => p.Prime ∧ p ≡ a [MOD m])

theorem density (m a : ℕ) (hm : 0 < m) (ha : a.Coprime m) :
    ∀ᶠ k : ℕ in atTop, 5 * 2^k ≤ 4 * k * (primes (2^k) m a).card * m.totient ∧
      k * (primes (2^k) m a).card * m.totient ≤ 2 * 2^k := by
  let : NeZero m := ⟨hm.ne'⟩
  have ht := (Nat.tendsto_card_prime_modEq_mul_log_div_atTop ha).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  have hm' : (0:ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr hm
  have h := ht.mul_const (m.totient : ℝ)
  rw [inv_mul_cancel₀ hm'.ne'] at h
  filter_upwards [h.eventually (lt_mem_nhds (show (9:ℝ)/10 < 1 by norm_num)),
    h.eventually (gt_mem_nhds (show (1:ℝ) < 6/5 by norm_num))] with k hl hu
  have fl : ⌊(2:ℝ)^k⌋₊ = 2^k := by exact_mod_cast Nat.floor_natCast (2^k)
  simp only [Function.comp_apply, fl, Real.log_pow, div_mul_eq_mul_div] at hl hu
  have l := (lt_div_iff₀ (by positivity : (0:ℝ) < 2^k)).mp hl
  have u := (div_lt_iff₀ (by positivity : (0:ℝ) < 2^k)).mp hu
  have z : 0 ≤ (k:ℝ) * (primes (2^k) m a).card * m.totient := by positivity
  constructor
  · have e := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le z
    suffices 5 * (2:ℝ)^k ≤ 4 * (k:ℝ) * (primes (2^k) m a).card * m.totient by exact_mod_cast this
    unfold primes at *; linarith
  · have e := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le z
    suffices (k:ℝ) * (primes (2^k) m a).card * m.totient ≤ 2 * (2:ℝ)^k by exact_mod_cast this
    unfold primes at *; linarith

def block (x m a : ℕ) := primes (16*x) m a \ primes x m a

theorem many (m a : ℕ) (hm : 0 < m) (ha : a.Coprime m) :
    ∀ᶠ k : ℕ in atTop, 14 * 2^k ≤ k * (block (2^k) m a).card * m.totient := by
  have h := density m a hm ha
  filter_upwards [h, (tendsto_add_atTop_nat 4).eventually h, eventually_ge_atTop 16]
    with k hk hl hk16
  have l := hl.1
  rw [pow_add, mul_comm (2^k) (2^4), show (2:ℕ)^4 = 16 by rfl] at l
  let b := (primes (16*2^k) m a).card
  have u := hk.2
  have z : 4 * (k+4) * b * m.totient ≤ 5 * k * b * m.totient := by exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have t : b ≤ (block (2^k) m a).card + (primes (2^k) m a).card := by
    exact card_le_card_sdiff_add_card
  have y := Nat.mul_le_mul_right m.totient (Nat.mul_le_mul_left k t)
  dsimp [b] at *
  linarith

theorem upper :
    ∀ᶠ k : ℕ in atTop, k * (primes (64*2^k) 1 0).card ≤ 128 * 2^k := by
  filter_upwards [(tendsto_add_atTop_nat 6).eventually (density 1 0 (by decide) (by simp))]
    with k hk
  have h := hk.2
  rw [pow_add, mul_comm (2^k) (2^6), show (2:ℕ)^6 = 64 by rfl, Nat.totient_one, mul_one] at h
  linarith

theorem block_mem {x m a p : ℕ} (h : p ∈ block x m a) :
    x < p ∧ p ≤ 16*x ∧ p.Prime ∧ p ≡ a [MOD m] := by
  obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp h
  obtain ⟨h3,h4⟩ := mem_filter.mp h1
  obtain ⟨h5,h6⟩ := mem_Ioc.mp h3
  exact ⟨lt_of_not_ge (fun hp => h2 (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h5,hp⟩,h4⟩)), h6, h4⟩

def close (k q : ℕ) := ∃ i ∈ range k, 0 < i ∧ (q+2*i).Prime

open Classical in
noncomputable def good (x k : ℕ) := (block x 1 0).filter (close k)

theorem packed {x k : ℕ} (hk : k ≤ x) (hx : 2 ≤ x)
    (h : 14*x ≤ k * (block x 1 0).card) : x ≤ k * (good x k).card := by
  classical
  let B := (block x 1 0).filter (fun p => ¬ close k p)
  have sep (q r : ℕ) (hq : q ∈ B) (hr : r ∈ B) (hlt : q < r) : q+2*k ≤ r := by
    obtain ⟨hq',hn⟩ := mem_filter.mp hq
    obtain ⟨hq1,_,hp,_⟩ := block_mem hq'
    obtain ⟨hr1,_,hp',_⟩ := block_mem (mem_filter.mp hr).1
    obtain ⟨a,ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b,hb⟩ := hp'.odd_of_ne_two (by omega)
    by_contra! hc
    apply hn
    refine ⟨b-a,mem_range.mpr (by omega),by omega,?_⟩
    rwa [show q+2*(b-a) = r by omega]
  have bd : (B ×ˢ range (2*k)).card ≤ (range (18*x)).card := by
    apply card_le_card_of_injOn (fun v => v.1 + v.2)
    · rintro ⟨q,i⟩ hv
      obtain ⟨hq,hi⟩ := mem_product.mp hv
      have := (block_mem (mem_filter.mp hq).1).2.1
      change q+i ∈ range (18*x)
      simp only [mem_range] at hi ⊢
      omega
    · rintro ⟨q,i⟩ hv ⟨r,j⟩ hw e
      obtain ⟨hq,hi⟩ := mem_product.mp hv
      obtain ⟨hr,hj⟩ := mem_product.mp hw
      simp only [mem_range] at hi hj
      change q+i = r+j at e
      rcases lt_trichotomy q r with hl|he|hg
      · have := sep q r hq hr hl
        omega
      · exact Prod.ext he (by dsimp; omega)
      · have := sep r q hr hq hg
        omega
  rw [card_product, card_range, card_range] at bd
  have eq : (good x k).card + B.card = (block x 1 0).card :=
    card_filter_add_card_filter_not _
  rw [← eq] at h
  linarith

def rows (n i : ℕ) :=
  ((Ico 3 n).filter Nat.Prime).filter (fun p => Nat.Prime (n+2*i-p))

def inds (n : ℕ) := range (Nat.log 2 n)

def labels (n : ℕ) := rows n 0 ∩ ((inds n \ {0}).biUnion (rows n))

def value (n : ℕ) (S : Finset ℕ) := (S.biUnion (rows n)).card

def cut (n : ℕ) (S : Finset ℕ) := value n S + value n (inds n \ S) - value n (inds n)

theorem row_bound (n j : ℕ) (h0 : 0 ∈ inds n)
    (h : 10 * cut n {0,j} > 11 * cut n {0}) :
    (labels n).card ≤ 10 * (rows n j).card := by
  have eq : rows n 0 ∪ ((inds n \ {0}).biUnion (rows n)) = (inds n).biUnion (rows n) := by
    rw [← singleton_biUnion (t := rows n) (a := 0), ← union_biUnion, union_sdiff_of_subset (singleton_subset_iff.mpr h0)]
  have e := card_union_add_card_inter (rows n 0) ((inds n \ {0}).biUnion (rows n))
  rw [eq] at e
  have b : ((inds n \ {0,j}).biUnion (rows n)).card ≤
      ((inds n \ {0}).biUnion (rows n)).card := by
    apply card_le_card
    intro p hp
    obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hp
    exact mem_biUnion.mpr ⟨i, by simp at hi ⊢; tauto, hp⟩
  simp only [cut, value, biUnion_insert, singleton_biUnion] at h
  unfold labels
  have u := card_union_le (rows n 0) (rows n j)
  omega

def base (x d : ℕ) := (Ioc x (32*x)).filter (fun n => 2*d ∣ n)

def residue (m q : ℕ) := m - q % m

theorem fits {x m q p : ℕ} (hm : 0 < m) (hp : p ∈ block x m (residue m q)) :
    m ∣ p+q := by
  have t := (block_mem hp).2.2.2
  have e := t.add (Nat.mod_modEq q m).symm
  unfold residue at e
  rw [Nat.sub_add_cancel (Nat.mod_lt q hm).le] at e
  exact (e.dvd_iff (dvd_refl m)).mpr (dvd_refl m)

theorem copr {m q : ℕ} (hm : 0 < m) (hq : q.Prime) (hlt : m < q) :
    (residue m q).Coprime m := by
  unfold residue
  rw [Nat.coprime_self_sub_left (Nat.mod_lt q hm).le]
  have t := hq.coprime_iff_not_dvd.mpr (fun h => (Nat.le_of_dvd hm h).not_gt hlt)
  rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec m q]
  exact t.symm

theorem lowerCount {x k d : ℕ} (hd : 0 < d) (hx : 2 ≤ x) (hk : 2^k ≤ x)
    (hg : x ≤ k * (good x k).card)
    (hm : ∀ q ∈ good x k, x ≤ k * (block x (2*d) (residue (2*d) q)).card * (2*d).totient) :
    x*x ≤ k*k*(2*d).totient * ∑ n ∈ base x d, (labels n).card := by
  classical
  let P := fun q => block x (2*d) (residue (2*d) q)
  have bound : ((good x k).sigma P).card ≤ ((base x d).sigma labels).card := by
    apply card_le_card_of_injOn (fun v => ⟨v.2+v.1,v.2⟩)
    · rintro ⟨q,p⟩ hv
      simp only [Finset.mem_coe, Finset.mem_sigma] at hv
      obtain ⟨hq,hp⟩ := hv
      obtain ⟨hq',i,hi,hi0,hip⟩ := mem_filter.mp hq
      obtain ⟨lq,uq,pq,_⟩ := block_mem hq'
      obtain ⟨lp,up,pp,_⟩ := block_mem hp
      have li := mem_range.mp hi
      have logb : k ≤ Nat.log 2 (p+q) := Nat.le_log_of_pow_le (by decide) (by omega)
      change Sigma.mk (p+q) p ∈ (base x d).sigma labels
      simp only [mem_sigma]
      refine ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,
        fits (by omega) hp⟩, mem_inter.mpr ⟨?_,mem_biUnion.mpr ⟨i,?_,?_⟩⟩⟩
      · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,pp⟩,
          by rwa [show p+q+2*0-p = q by omega]⟩
      · exact Finset.mem_sdiff.mpr ⟨mem_range.mpr (by omega),by simp [hi0.ne']⟩
      · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,pp⟩,
          by rwa [show p+q+2*i-p = q+2*i by omega]⟩
    · rintro ⟨q,p⟩ _ ⟨r,s⟩ _ e
      have h1 : p+q = s+r := congrArg Sigma.fst e
      have h2 : p = s := congrArg (fun v : Σ _ : ℕ, ℕ => v.2) e
      have h3 : q = r := by omega
      subst s r
      rfl
  rw [card_sigma, card_sigma] at bound
  calc
    x*x ≤ k * (good x k).card * x := Nat.mul_le_mul_right _ hg
    _ = k * ∑ _q ∈ good x k, x := by simp [mul_assoc]
    _ ≤ k * ∑ q ∈ good x k, k * (P q).card * (2*d).totient :=
      Nat.mul_le_mul_left _ (sum_le_sum hm)
    _ = k*k*(2*d).totient * ∑ q ∈ good x k, (P q).card := by
      rw [← sum_mul, ← mul_sum]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ bound

theorem uniqueShift {n n' i j d : ℕ} (hn : 2*d ∣ n) (hn' : 2*d ∣ n') (hi : i < d)
    (hj : j < d) (e : n+2*(i+1) = n'+2*(j+1)) : n = n' ∧ i = j := by
  have l := Nat.modEq_zero_iff_dvd.mpr hn
  have r := Nat.modEq_zero_iff_dvd.mpr hn'
  have he : n+2*i = n'+2*j := by omega
  have he' : n+2*i ≡ n'+2*j [MOD 2*d] := he ▸ Nat.ModEq.refl _
  have h := Nat.ModEq.add_left_cancel (l.trans r.symm) he'
  have t := (Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0) h).eq_of_lt_of_lt hi hj
  omega

theorem upperCount {x d : ℕ} (hd : d ≤ x)
    (hb : ∀ n ∈ base x d, ∀ i ∈ range d, (labels n).card ≤ 10 * (rows n (i+1)).card) :
    d * (∑ n ∈ base x d, (labels n).card) ≤ 10 * (primes (64*x) 1 0).card ^ 2 := by
  let U := primes (64*x) 1 0
  let T := fun n => (range d).sigma (fun i => rows n (i+1))
  have h : ((base x d).sigma T).card ≤ (U ×ˢ U).card := by
    apply card_le_card_of_injOn (fun v => (v.2.2, v.1+2*(v.2.1+1)-v.2.2))
    · rintro ⟨n,⟨i,p⟩⟩ hv
      simp only [Finset.mem_coe, T, Finset.mem_sigma] at hv
      obtain ⟨hn,hi,hp⟩ := hv
      have hu := (mem_Ioc.mp (mem_filter.mp hn).1).2
      have hil := mem_range.mp hi
      obtain ⟨hp',hq⟩ := mem_filter.mp hp
      obtain ⟨hp'',pp⟩ := mem_filter.mp hp'
      obtain ⟨lp,up⟩ := mem_Ico.mp hp''
      change (p,n+2*(i+1)-p) ∈ U ×ˢ U
      simp only [mem_product]
      exact ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,pp,Nat.modEq_one⟩,
        mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,hq,Nat.modEq_one⟩⟩
    · rintro ⟨n,⟨i,p⟩⟩ hv ⟨m,⟨j,q⟩⟩ hw he
      simp only [Finset.mem_coe, T, Finset.mem_sigma] at hv hw
      obtain ⟨hn,hi,hp⟩ := hv
      obtain ⟨hm,hj,hq⟩ := hw
      have lp := (mem_Ico.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
      have lq := (mem_Ico.mp (mem_filter.mp (mem_filter.mp hq).1).1).2
      change (p,n+2*(i+1)-p) = (q,m+2*(j+1)-q) at he
      obtain ⟨rfl,eq⟩ := Prod.mk.inj he
      obtain ⟨rfl,rfl⟩ := uniqueShift (mem_filter.mp hn).2 (mem_filter.mp hm).2
        (mem_range.mp hi) (mem_range.mp hj) (by omega)
      rfl
  rw [card_sigma, card_product] at h
  rw [pow_two, mul_sum]
  refine le_trans ?_ (Nat.mul_le_mul_left 10 h)
  rw [mul_sum]
  apply sum_le_sum
  intro n hn
  unfold T
  rw [card_sigma, mul_sum]
  simpa using sum_le_sum (s := range d) (hb n hn)

theorem impossible {x k d z w : ℕ} (hx : 0 < x)
    (hd : 200000 * (2*d).totient < d) (hl : x*x ≤ k*k*(2*d).totient*z)
    (hu : d*z ≤ 10*w^2) (hp : k*w ≤ 128*x) : False := by
  have b : d*(x*x) ≤ 163840*(2*d).totient*(x*x) := by
    calc
      _ ≤ d*(k*k*(2*d).totient*z) := Nat.mul_le_mul_left _ hl
      _ = k*k*(2*d).totient*(d*z) := by ring
      _ ≤ k*k*(2*d).totient*(10*w^2) := Nat.mul_le_mul_left _ hu
      _ = 10*(2*d).totient*(k*w)^2 := by ring
      _ ≤ 10*(2*d).totient*(128*x)^2 := by gcongr
      _ = _ := by ring
  exact (Nat.not_le_of_lt (show 163840*(2*d).totient < d by omega))
    (Nat.le_of_mul_le_mul_right b (by positivity))

end CutGainRefutation

open CutGainRefutation

theorem Conjectures.Cuts.Refute4a6d3b7d308c29ecd951764a : ¬ (by
  classical
  exact
    ∀ n : ℕ, 65536 ≤ n → Even n →
      let k := Nat.log 2 n
      let I := Finset.range (k)
      let P := (Finset.Ico 3 n).filter Nat.Prime
      let A := fun i : ℕ => P.filter (fun p => Nat.Prime (n+2*i-p))
      let v := fun S : Finset ℕ => (S.biUnion A).card
      let c := fun S : Finset ℕ => v S + v (I \ S) - v I
      ∀ i ∈ I, ∀ j ∈ I, i ≠ j → 10*c {i,j} > 11*c {i}) := by
  classical
  intro claim
  obtain ⟨d,hd,thinD⟩ := thin
  have ha : ∀ᶠ k : ℕ in atTop, ∀ a ∈ range (2*d+1), a.Coprime (2*d) →
      14 * 2^k ≤ k * (block (2^k) (2*d) a).card * (2*d).totient := by
    rw [eventually_all_finset]
    intro a _
    by_cases h : a.Coprime (2*d)
    · exact (many _ _ (by omega) h).mono (fun _ b _ => b)
    · exact Eventually.of_forall (fun _ u => (h u).elim)
  obtain ⟨k,hk,ap,pr,cap⟩ := ((eventually_ge_atTop (65536+2*d)).and
    (ha.and ((many 1 0 (by decide) (by simp)).and upper))).exists
  let x := 2^k
  have xk : k < x := Nat.lt_two_pow_self
  rw [Nat.totient_one, mul_one] at pr
  have hg := packed (x := x) xk.le (by omega) pr
  have lo := lowerCount hd (by omega) (le_refl x) hg (by
    intro q hq
    obtain ⟨lq,_,pq,_⟩ := block_mem (mem_filter.mp hq).1
    have b := ap (residue (2*d) q) (mem_range.mpr (by unfold residue; omega))
      (copr (by omega) pq (by omega))
    exact le_trans (show x ≤ 14 * 2^k by unfold x; omega) b)
  have up := upperCount (x := x) (d := d) (by omega) (by
    intro n hn i hi
    obtain ⟨hn1,hn2⟩ := mem_filter.mp hn
    have nx := (mem_Ioc.mp hn1).1
    have ln : k ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) nx.le
    have ev : Even n := even_iff_two_dvd.mpr (dvd_trans (dvd_mul_right 2 d) hn2)
    have h0 : 0 ∈ inds n := mem_range.mpr (by omega)
    have hj : i+1 ∈ inds n := mem_range.mpr (by have := mem_range.mp hi; omega)
    apply row_bound n (i+1) h0
    exact claim n (by omega) ev 0 h0 (i+1) hj (by omega))
  exact impossible (by omega) thinD lo up cap
