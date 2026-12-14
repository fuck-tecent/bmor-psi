import Mathlib
/- Reusing local CoinRoot11/Base and Euler up to the difference expansion, and CenteredJordanProof/Euler, Terms and Singular for the elementary prime sums and the normalization. Unneeded tails omitted. -/

open Real Finset
open scoped Classical
noncomputable section
namespace RootPrime
variable {p q n : ℕ} {s t : Finset ℕ} {x : ℝ}

def V (s : Finset ℕ) := ∀ p ∈ s, Nat.Prime p ∧ 5≤p
def D (s : Finset ℕ) := ∏ p ∈ s, p
def w (s : Finset ℕ) := ∏ p ∈ s, 5/(p:ℝ)
def fac (n : ℕ) := n.primeFactors.filter (fun l => 5≤l)
def H (n : ℕ) := ∏ p ∈ fac n, (1+5/(p:ℝ))
def P (x : ℝ) := ⌊x⌋₊.primesLE.filter (fun p => 5≤p)
def A (x : ℝ) := (Icc 2 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ x/4 < (p:ℝ))

lemma V.mono (hs : V s) (ht : t ⊆ s) : V t := fun _ hp => hs _ (ht hp)
lemma valid (x : ℝ) : V (P x) := fun _ h =>
  ⟨(Nat.mem_primesLE.mp (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩
lemma dpos (hs : V s) : 0<D s := prod_pos fun _ h => (hs _ h).1.pos
lemma wn (s : Finset ℕ) : 0≤w s := prod_nonneg fun _ _ => by positivity

lemma expand (n : ℕ) : H n = ∑ t ∈ (fac n).powerset, w t := by
  rw [H,prod_one_add];rfl

lemma divides (ht : t ⊆ fac n) : D t ∣ n :=
  (prod_dvd_prod_of_subset _ _ _ (ht.trans (filter_subset _ _))).trans n.prod_primeFactors_dvd

lemma local_valid (hn : 0<n) (hx : (n:ℝ)≤x) : fac n ⊆ P x := by
  intro p hp
  obtain ⟨hp,h5⟩ := mem_filter.mp hp
  have hu := Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
  exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr
    ⟨hu.trans (Nat.le_floor hx),Nat.prime_of_mem_primeFactors hp⟩,h5⟩

lemma base_bound (hs : V s) : (6:ℝ)^s.card ≤ 6^36*√(D s) := by
  let u := s.filter (fun p => p<36)
  let v := s.filter (fun p => ¬p<36)
  have hu : u.card ≤ 36 := by
    have hg : u ⊆ range 36 := fun _ h => mem_range.mpr (mem_filter.mp h).2
    exact (card_le_card hg).trans (card_range _).le
  have hv : (6:ℝ)^v.card ≤ √(D s) := by
    apply Real.le_sqrt_of_sq_le
    have h : 36^v.card ≤ D s := by
      apply le_trans (b:=D v)
      · unfold D
        rw [←prod_const]
        exact Finset.prod_le_prod (fun _ hp => le_of_not_gt (mem_filter.mp hp).2)
      exact Nat.le_of_dvd (dpos hs) (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _))
    rw [←pow_mul,mul_comm, pow_mul]
    exact_mod_cast h
  have he : u.card+v.card=s.card := card_filter_add_card_filter_not _
  rw [←he,pow_add]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hu) hv (by positivity) (by positivity)

lemma total_mark (hs : V s) :
    (∑ t ∈ s.powerset, w t*(D t:ℝ)) = (6:ℝ)^s.card := by
  have h : (6:ℝ)^s.card = ∏ _p ∈ s, (1+(5:ℝ)) := by norm_num
  rw [h,prod_one_add]
  refine sum_congr rfl fun t ht => ?_
  rw [w,D,Nat.cast_prod,←prod_mul_distrib]
  exact prod_congr rfl fun p hp =>
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (hs p (mem_powerset.mp ht hp)).1.ne_zero)

end RootPrime

end
open Real Finset
open scoped Classical
noncomputable section
namespace RootPrime
variable {p q n : ℕ} {s t : Finset ℕ} {x : ℝ}

def small (x : ℝ) := (P x).powerset.filter (fun t => (D t:ℝ)≤√x)
def K : ℝ := 6^36
def J : ℝ := exp (10 * ∑' p : ℕ, 1/(p:ℝ)^2)

lemma control (hn : 0<n) (hx : (n:ℝ)≤x) :
    H n ≤ K + ∑ t ∈ small x, if D t ∣ n then w t else 0 := by
  have hs := local_valid hn hx
  have hv := (valid x).mono hs
  have hd := Nat.le_of_dvd hn (divides (n:=n) (t:=fac n) Subset.rfl)
  have hp := lt_of_lt_of_le (Nat.cast_pos.mpr hn : (0:ℝ)<n) hx
  rw [expand,←sum_filter_add_sum_filter_not (fac n).powerset (fun t => (D t:ℝ)≤√x),add_comm,←sum_filter]
  apply add_le_add
  · apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hp)
    rw [sum_mul]
    apply le_trans (b:=∑ t ∈ (fac n).powerset, w t*(D t:ℝ))
    · apply le_trans (b:=∑ t ∈ (fac n).powerset.filter (fun t => ¬(D t:ℝ)≤√x), w t*(D t:ℝ))
      · exact sum_le_sum fun t ht => mul_le_mul_of_nonneg_left
          (le_of_not_ge (mem_filter.mp ht).2) (wn t)
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun t _ _ =>
        mul_nonneg (wn t) (Nat.cast_nonneg _))
    rw [total_mark hv]
    exact (base_bound hv).trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt ((Nat.cast_le.mpr hd).trans hx)) (by positivity))
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => wn _)
  intro t ht
  obtain ⟨ht,hu⟩ := mem_filter.mp ht
  have ht' := mem_powerset.mp ht
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (ht'.trans hs),hu⟩,divides ht'⟩


end RootPrime
end

namespace JordanPeel
open Finset Real
variable {n x p: ℕ}
lemma prime_sum (hn : 0<n) : (∑ p ∈ n.primeFactors, log (p:ℝ)) ≤ log (n:ℝ) := by
  have ha : ∀ p ∈ n.primeFactors, (p:ℝ) ≠ 0 := fun p hp =>
    Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
  rw [←Real.log_prod ha,←Nat.cast_prod]
  exact log_le_log (Nat.cast_pos.mpr (prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos))
    (Nat.cast_le.mpr (Nat.le_of_dvd hn n.prod_primeFactors_dvd))

lemma divisor_count (hp : p.Prime) (hx : p≤x) :
    (x:ℝ)*(log p/p) ≤ 2*(∑ n ∈ Ioc 0 x, if p∣n then log (p:ℝ) else 0) := by
  have hp' : (0:ℝ)<p := Nat.cast_pos.mpr hp.pos
  have h : (x:ℝ) ≤ 2*((x/p:ℕ):ℝ)*p := by
    have h1 := Nat.div_add_mod x p
    have h2 := Nat.mod_lt x hp.pos
    have h3 := Nat.le_mul_of_pos_right p (Nat.div_pos hx hp.pos)
    have h4 : x ≤ 2*(x/p)*p := by
      rw [mul_assoc,Nat.mul_comm (x/p)]
      omega
    exact_mod_cast h4
  rw [←sum_filter,sum_const,nsmul_eq_mul,Nat.Ioc_filter_dvd_card_eq_div,
    ←mul_div_assoc,div_le_iff₀ hp']
  linarith only [mul_le_mul_of_nonneg_right h (log_natCast_nonneg p)]

lemma harmonic (hx : 0<x) :
    (∑ p ∈ x.primesLE, log p/(p:ℝ)) ≤ 2*log (x:ℝ) := by
  have h1 := sum_le_sum (s:=x.primesLE) (fun p hp => divisor_count
    (Nat.mem_primesLE.mp hp).2 (Nat.mem_primesLE.mp hp).1)
  rw [←mul_sum,←mul_sum,sum_comm] at h1
  have h2 : (∑ n ∈ Ioc 0 x, ∑ p ∈ x.primesLE, if p∣n then log (p:ℝ) else 0) ≤
      (x:ℝ)*log x := by
    have h3 : (x:ℝ)*log x = ∑ _n ∈ Ioc 0 x, log (x:ℝ) := by simp
    rw [h3]
    refine sum_le_sum fun n hn => ?_
    obtain ⟨ha,hb⟩ := mem_Ioc.mp hn
    rw [←sum_filter]
    apply le_trans _ ((prime_sum ha).trans (log_le_log (by positivity) (Nat.cast_le.mpr hb)))
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨ht,hd⟩ := mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primesLE.mp ht).2,hd,ha.ne'⟩
    exact fun _ _ _ => log_natCast_nonneg _
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hx : (0:ℝ)<x)
  linarith only [h1,h2]


end JordanPeel

open Real Finset Filter
open scoped Classical
noncomputable section
namespace JordanPeel
variable {x r p : ℕ}

def t (x p : ℕ) := log p / log x

def ν : ℝ := 1663/10000
def N (x : ℕ) := 2*x
def S (x : ℕ) :=
  2 * (∏' l : ℕ, if l.Prime ∧ 2 < l then
    1 - 1 / ((l : ℝ)-1)^2 else 1) *
    ∏ l ∈ (N x).primeFactors.filter (fun l => 2 < l), ((l : ℝ)-1)/((l : ℝ)-2)
def a (x n : ℕ) := if (N x-n).Prime then log (N x-n : ℕ) / S x else 0
def X (x r : ℕ) := (x : ℝ) / r
def u (x r : ℕ) := log (X x r) / log x
def R (x : ℕ) := (Icc 1 x).filter (fun r => 0 < u x r ∧ u x r ≤ ν)
def P (x r : ℕ) := (Icc (2 : ℕ) x).filter
        (fun (p : ℕ) => p.Prime ∧ X x r / 2 < (p : ℝ) ∧ (p : ℝ) ≤ X x r)
def D (v : ℝ) := 1 - exp (-(1:ℝ)*v)
def W (x r : ℕ) := D (u x r) * ∏ l ∈ r.primeFactors, D (t x l)
def m (x r : ℕ) := ((P x r).card : ℝ)
def F (x r : ℕ) := ∑ p ∈ P x r, a x (p*r)
def B (x r : ℕ) := (∑ p ∈ P x r, ∑ q ∈ (P x r).erase p,
  a x (p*r)*a x (q*r)) / m x r
def C (x r : ℕ) := W x r * (B x r-2*F x r+m x r)
def piX (x : ℕ) := (x:ℝ)/(2*log x)
def raw (x : ℕ) := (∑ r ∈ R x, C x r) / piX x
def units (x : ℕ) := (R x).filter (fun r => Nat.Coprime r (N x))
def others (x : ℕ) := (R x).filter (fun r => ¬Nat.Coprime r (N x))
def restricted (x : ℕ) := (∑ r ∈ units x, C x r) / piX x
def Limits (v : ℕ → ℝ) := ∀ ε : ℝ, 0<ε → ∃ x₀ : ℕ, 2≤x₀ ∧ ∀ x≥x₀, v x≤ε

lemma rmem (hr : r ∈ R x) : 1≤r ∧ r≤x := mem_Icc.mp (mem_filter.mp hr).1
lemma prime_mem (hp : p ∈ P x r) : p.Prime ∧ X x r / 2 < (p : ℝ) ∧ (p : ℝ) ≤ X x r :=
  (mem_filter.mp hp).2

lemma positive_pi (hx : 2≤x) : 0<piX x := by
  have hl := log_pos (show 1<(x:ℝ) by exact_mod_cast hx)
  unfold piX
  positivity

lemma log_price (hp : p ∈ P x r) : log (X x r) ≤ 2*log p := by
  obtain ⟨h,h1,h2⟩ := prime_mem hp
  have h3 : (2:ℝ)≤p := by exact_mod_cast h.two_le
  have h4 : X x r ≤ (p:ℝ)^2 := by nlinarith
  have ht := log_le_log (show 0<X x r by linarith) h4
  rw [log_pow,Nat.cast_ofNat] at ht
  exact ht

lemma count (x r : ℕ) : m x r * log (X x r) ≤ (2*log 4)*X x r := by
  have h : 0≤X x r := by unfold X;positivity
  have h1 : P x r ⊆ ⌊X x r⌋₊.primesLE := fun p hp =>
    Nat.mem_primesLE.mpr ⟨Nat.le_floor (prime_mem hp).2.2,(prime_mem hp).1⟩
  have h2 : (∑ p ∈ P x r, log p) ≤ Chebyshev.theta (X x r) := by
    rw [Chebyshev.theta_eq_theta_coe_floor,Chebyshev.theta_eq_sum_primesLE_log]
    exact sum_le_sum_of_subset_of_nonneg h1 (fun _ _ _ => log_natCast_nonneg _)
  have h3 := sum_le_sum (s:=P x r) (fun _ hp => log_price hp)
  rw [sum_const,nsmul_eq_mul,←mul_sum] at h3
  unfold m
  linarith only [h2,h3,Chebyshev.theta_le_log4_mul_x h]


end JordanPeel
end

open Real Finset Filter
open scoped Classical
noncomputable section
namespace JordanPeel
variable {x p n : ℕ}

def rho (p : ℕ) : ℝ := if p.Prime ∧ 2<p then 1-1/((p:ℝ)-1)^2 else 1
lemma rho_nn (p : ℕ) : 0≤rho p ∧ rho p≤1 := by
  unfold rho
  split
  · rename_i hp
    have h : (2:ℝ)<p := by exact_mod_cast hp.2
    have h1 : 1<((p:ℝ)-1)^2 := by nlinarith
    exact ⟨sub_nonneg.mpr ((div_le_one (by linarith)).mpr h1.le),
      sub_le_self _ (by positivity)⟩
  exact ⟨zero_le_one,le_rfl⟩

lemma rho_at (n : ℕ) :
    1-1/((n:ℝ)+2)^2 ≤ rho (n+3) := by
  unfold rho
  split
  · push_cast
    rw [show (n:ℝ)+3-1=n+2 by ring]
  exact sub_le_self _ (by positivity)

lemma finite_lower (n : ℕ) :
    ((n:ℝ)+2)/(2*(n+1)) ≤ ∏ p ∈ range (n+3), rho p := by
  induction n with
  | zero => norm_num [prod_range_succ,rho]
  | succ n ih =>
    rw [show n.succ+3=n+3+1 by omega,prod_range_succ]
    have h : 0≤1-1/((n:ℝ)+2)^2 := by
      rw [sub_nonneg,div_le_one (by positivity)]
      nlinarith [Nat.cast_nonneg (α:=ℝ) n]
    apply le_trans _ (mul_le_mul ih (rho_at n) h (prod_nonneg (fun p _ => (rho_nn p).1)))
    push_cast
    apply le_of_eq
    field_simp
    ring

lemma monotone_rho : Antitone (fun s : Finset ℕ => ∏ p ∈ s, rho p) := by
  intro s s' hs
  exact prod_le_prod_of_subset_of_le_one₀ hs (fun p _ => (rho_nn p).1)
    (fun p _ _ => (rho_nn p).2)

theorem twin : (1:ℝ)/2 ≤ ∏' p, rho p := by
  have h (s : Finset ℕ) : (1:ℝ)/2 ≤ ∏ p ∈ s, rho p := by
    let n := s.sup id
    have hs : s ⊆ range (n+3) := by
      intro p hp
      have h1 : p≤n := le_sup (f:=id) hp
      exact mem_range.mpr (by omega)
    apply le_trans _ ((finite_lower n).trans (monotone_rho hs))
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have hh : BddBelow (Set.range fun s : Finset ℕ => ∏ p ∈ s, rho p) := by
    refine ⟨1/2,?_⟩
    rintro _ ⟨s,rfl⟩
    exact h s
  have hprod : HasProd rho (⨅ s : Finset ℕ, ∏ p ∈ s, rho p) :=
    tendsto_atTop_ciInf monotone_rho hh
  rw [hprod.tprod_eq]
  exact le_ciInf h

theorem series (x : ℕ) : 1≤S x := by
  have h0 : 1 ≤ 2*∏' p, rho p := by linarith only [twin]
  apply le_trans h0
  unfold S
  apply le_mul_of_one_le_right (zero_le_one.trans h0)
  refine one_le_prod₀ (fun p hp => ?_)
  have ht : (2:ℝ)<p := by exact_mod_cast (mem_filter.mp hp).2
  exact (one_le_div (by linarith)).mpr (by linarith)

theorem term_bounds (x n : ℕ) : 0≤a x n ∧ a x n≤log (N x) := by
  have hs := series x
  have hl := log_natCast_nonneg (N x)
  unfold a
  split
  · rename_i h
    have h1 := log_natCast_nonneg (N x-n)
    have h2 := log_le_log (Nat.cast_pos.mpr h.pos : (0:ℝ)<(N x-n:ℕ))
      (Nat.cast_le.mpr (Nat.sub_le (N x) n))
    exact ⟨div_nonneg h1 (zero_le_one.trans hs),(div_le_self h1 hs).trans h2⟩
  exact ⟨le_rfl,hl⟩

end JordanPeel
