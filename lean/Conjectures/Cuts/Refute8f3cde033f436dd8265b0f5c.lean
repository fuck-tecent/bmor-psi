import Mathlib

open PowerSeries

namespace Gaussian573Aux

-- Solve H + w H² = T by substituting -w T in the Catalan identity.
-- This gives a direct formal lift for any two coprime constant terms.
private lemma solve {R : Type} [CommRing R] (w T : PowerSeries R) (hT : constantCoeff T = 0) :
    ∃ H : PowerSeries R, constantCoeff H = 0 ∧ H + w * H^2 = T := by
  let D : PowerSeries R := PowerSeries.map (Nat.castRingHom R) catalanSeries
  have hD : D ^ 2 * X + 1 = D := by
    have h := congrArg (PowerSeries.map (Nat.castRingHom R)) catalanSeries_sq_mul_X_add_one
    simpa only [map_add, map_mul, map_pow, PowerSeries.map_X, map_one] using h
  have ha : PowerSeries.HasSubst (-w * T) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by rw [map_mul, hT, mul_zero])
  let φ : PowerSeries R →ₐ[R] PowerSeries R := PowerSeries.substAlgHom ha
  have hφ : φ X = -w * T := PowerSeries.substAlgHom_X (R:=R) ha
  have h := congrArg φ hD
  rw [map_add, map_mul, map_pow, hφ, map_one] at h
  refine ⟨T * φ D, by rw [map_mul, hT, zero_mul], ?_⟩
  linear_combination -T * h

private lemma hensel {R : Type} [CommRing R] (g : PowerSeries R) {a b : R}
    (h0 : constantCoeff g = a*b) (hc : IsCoprime a b) (hg : Irreducible g) :
    IsUnit a ∨ IsUnit b := by
  obtain ⟨u,v,huv⟩ := hc
  obtain ⟨H,hH,he⟩ := solve (C u * C v) (g - C (a*b)) (by simp [h0])
  have hu : C u * C a + C v * C b = (1 : PowerSeries R) := by
    rw [← map_mul, ← map_mul, ← map_add, huv, map_one]
  have hmul : g = (C a + C v*H) * (C b + C u*H) := by
    rw [map_mul] at he
    linear_combination -he - H * hu
  have h := hg.isUnit_or_isUnit hmul
  simpa only [PowerSeries.isUnit_iff_constantCoeff, map_add, map_mul, constantCoeff_C,
    hH, mul_zero, add_zero] using h

theorem prime_one_add_i : Prime (⟨1,1⟩ : GaussianInt) := by
  let p : GaussianInt := ⟨1,1⟩
  have hnorm : p.norm = 2 := by decide
  apply Irreducible.prime
  constructor
  · rw [← Zsqrtd.norm_eq_one_iff' (by decide)]
    decide
  · intro x y h
    change p = x * y at h
    have hprod : x.norm * y.norm = 2 := by rw [← Zsqrtd.norm_mul, ← h, hnorm]
    rw [← Zsqrtd.norm_eq_one_iff' (by decide), ← Zsqrtd.norm_eq_one_iff' (by decide)]
    have hx := Zsqrtd.norm_nonneg (by decide) x
    have hy := Zsqrtd.norm_nonneg (by decide) y
    have hx0 : x.norm ≠ 0 := by intro hz; rw [hz, zero_mul] at hprod; contradiction
    have hy0 : y.norm ≠ 0 := by intro hz; rw [hz, mul_zero] at hprod; contradiction
    by_contra! hn
    have hx2 : 2 ≤ x.norm := by omega
    have hy2 : 2 ≤ y.norm := by omega
    nlinarith

private lemma small (z : GaussianInt) (hz : z.norm ≤ 2) :
    z.re.natAbs ≤ 1 ∧ z.im.natAbs ≤ 1 := by
  rw [Zsqrtd.norm_def] at hz
  have bound (r s : ℤ) (he : r * r + s * s ≤ 2) : r.natAbs ≤ 1 := by
    by_contra h
    rcases (show r ≤ -2 ∨ 2 ≤ r by omega) with h'|h' <;> nlinarith [mul_self_nonneg s]
  exact ⟨bound _ z.im (by linarith), bound _ z.re (by linarith)⟩

end Gaussian573Aux

open Gaussian573Aux

theorem fixed573 (g : PowerSeries GaussianInt) (hg : Irreducible g)
    (hn : PowerSeries.constantCoeff g ≠ 0) (p : GaussianInt) (hp : Prime p)
    (hd : p ∣ PowerSeries.constantCoeff g) :
    ∃ u : GaussianInt, ∃ n : ℕ, IsUnit u ∧ 0 < n ∧ PowerSeries.constantCoeff g = u * p ^ n := by
  have hf := hp.finiteMultiplicity_iff_ne_zero.mpr hn
  obtain ⟨u,he,hu⟩ := hf.exists_eq_pow_mul_and_not_dvd
  let n := multiplicity p (constantCoeff g)
  have hn' : 0 < n := hf.pow_dvd_iff_le_multiplicity.mp (by simpa using hd : p^1 ∣ constantCoeff g)
  have hc : IsCoprime (p ^ n) u := (hp.coprime_iff_not_dvd.mpr hu).pow_left
  have hpn : ¬ IsUnit (p ^ n) := mt (isUnit_pow_iff hn'.ne').mp hp.not_isUnit
  exact ⟨u, n, (hensel g he hc hg).resolve_left hpn, hn', he.trans (mul_comm _ _)⟩

theorem gaussian573 (g : PowerSeries GaussianInt) (hg : Irreducible g) :
    PowerSeries.constantCoeff g = 0 ∨ ∃ p u : GaussianInt, ∃ n : ℕ,
      Prime p ∧ IsUnit u ∧ 0 < n ∧ PowerSeries.constantCoeff g = u * p ^ n := by
  by_cases hn : PowerSeries.constantCoeff g = 0
  · exact Or.inl hn
  have hu : ¬ IsUnit (constantCoeff g) := mt PowerSeries.isUnit_iff_constantCoeff.mpr hg.not_isUnit
  obtain ⟨p,hp,hd⟩ := WfDvdMonoid.exists_irreducible_factor hu hn
  obtain ⟨u,n,hu,hn,he⟩ := fixed573 g hg hn p hp.prime hd
  exact Or.inr ⟨p,u,n,hp.prime,hu,hn,he⟩

theorem directions573 (g : PowerSeries GaussianInt) (hg : Irreducible g)
    (hn : PowerSeries.constantCoeff g ≠ 0) (hd : (⟨1,1⟩ : GaussianInt) ∣ PowerSeries.constantCoeff g) :
    ∃ z : GaussianInt, ∃ t : ℕ, z.re.natAbs ≤ 1 ∧ z.im.natAbs ≤ 1 ∧ z ≠ 0 ∧
      PowerSeries.constantCoeff g = z * 2 ^ t := by
  let p : GaussianInt := ⟨1,1⟩
  let i : GaussianInt := ⟨0,1⟩
  have hpi : p^2 = i * 2 := by decide
  have hi : IsUnit i := (Zsqrtd.norm_eq_one_iff' (by decide) i).mp (by decide)
  obtain ⟨u,n,hu,_,he⟩ := fixed573 g hg hn p prime_one_add_i hd
  let t := n/2
  let z := u * i ^ t * p ^ (n  %  2)
  have hz : constantCoeff g = z * 2 ^ t := by
    rw [he, show n = 2*t+n % 2 by unfold t; omega, pow_add, pow_mul, hpi, mul_pow]
    unfold z
    ring
  have hnz : z ≠ 0 := fun e => hn (by rw [hz, e, zero_mul])
  have hnorm : z.norm ≤ 2 := by
    have hu' := (Zsqrtd.norm_eq_one_iff' (by decide) _).mpr (hu.mul (hi.pow t))
    unfold z
    rw [Zsqrtd.norm_mul, hu', one_mul]
    rcases (show n % 2=0 ∨ n % 2=1 by omega) with h|h <;> rw [h] <;> decide
  exact ⟨z,t,(small z hnorm).1,(small z hnorm).2,hnz,hz⟩

namespace Gaussian573Aux

-- A Gaussian prime divides the product of the rational prime factors
-- of its norm. Its own norm must then divide the square of one such prime.
private lemma pp_norm (w : GaussianInt) (hw : Prime w) :
    ∃ q r : ℕ, q.Prime ∧ w.norm.natAbs = q ^ r := by
  let N := w.norm.natAbs
  have hN : N ≠ 0 := Int.natAbs_ne_zero.mpr
    (mt (Zsqrtd.norm_eq_zero_iff (by decide) w).mp hw.ne_zero)
  have hcast : (N : ℤ) = w.norm := Int.natAbs_of_nonneg (Zsqrtd.norm_nonneg (by decide) w)
  let ι := Nat.castRingHom GaussianInt
  have hp : w ∣ (N.primeFactorsList.map ι).prod := by
    rw [← map_list_prod, Nat.prod_primeFactorsList hN]
    change w ∣ (N : GaussianInt)
    have he : (N : GaussianInt) = (w.norm : GaussianInt) := by
      exact_mod_cast congrArg (fun x : ℤ => (x : GaussianInt)) hcast
    rw [he, Zsqrtd.norm_eq_mul_conj]
    exact dvd_mul_right _ _
  obtain ⟨v, hv, hwd⟩ := hw.dvd_prod_iff.mp hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hv
  have hqp := Nat.prime_of_mem_primeFactorsList hq
  have hdiv : w.norm.natAbs ∣ q ^ 2 := by
    obtain ⟨x, hx⟩ := hwd
    change (q : GaussianInt) = w * x at hx
    refine ⟨x.norm.natAbs, ?_⟩
    have he := congrArg (fun z : GaussianInt => z.norm.natAbs) hx
    simpa only [Zsqrtd.norm_natCast, Zsqrtd.norm_mul, Int.natAbs_mul, Int.natAbs_natCast,
        pow_two] using he
  obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow hqp).mp hdiv
  exact ⟨q,r,hqp,hr⟩

private lemma constant_norm (g : PowerSeries GaussianInt) (hg : Irreducible g)
    (hn : constantCoeff g ≠ 0) :
    ∃ q r : ℕ, q.Prime ∧ (constantCoeff g).norm.natAbs = q ^ r := by
  obtain h0|⟨p,u,n,hp,hu,_,he⟩ := gaussian573 g hg
  · exact (hn h0).elim
  obtain ⟨q,k,hq,hk⟩ := pp_norm p hp
  have hpow : (p^n).norm = p.norm ^ n := map_pow Zsqrtd.normMonoidHom p n
  refine ⟨q,k*n,hq,?_⟩
  rw [he, Zsqrtd.norm_mul, hpow, Int.natAbs_mul, Int.natAbs_pow,
    Zsqrtd.norm_eq_one_iff.mpr hu, one_mul, hk, pow_mul]

private lemma even_div (a : GaussianInt) :
    Even (a.re+a.im) ↔ (⟨1,1⟩ : GaussianInt) ∣ a := by
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨⟨k,a.im-k⟩, ?_⟩
    apply Zsqrtd.ext
    · simp; omega
    · simp
  · rintro ⟨w,rfl⟩
    exact ⟨w.re, by simp⟩

private lemma no_pair (z : GaussianInt) (hz : Odd (z.re + z.im))
    (hcover : ∀ d : GaussianInt, ∀ t : ℕ, d.re.natAbs ≤ 1 → d.im.natAbs ≤ 1 →
      ¬ ∃ p n : ℕ, p.Prime ∧ (z - d * 2 ^ t).norm.natAbs = p ^ n)
    (g h : PowerSeries GaussianInt) (hg : Irreducible g) (hh : Irreducible h)
    (hs : constantCoeff g + constantCoeff h = z)
    (he : Even ((constantCoeff g).re + (constantCoeff g).im)) : False := by
  have hh0 : constantCoeff h ≠ 0 := by
    intro h0
    rw [h0, add_zero] at hs
    rw [hs] at he
    obtain ⟨k,hk⟩ := hz
    obtain ⟨l,hl⟩ := he
    omega
  have hw : ∃ d : GaussianInt, ∃ t : ℕ, d.re.natAbs ≤ 1 ∧ d.im.natAbs ≤ 1 ∧
      constantCoeff g = d * 2^t := by
    by_cases h0 : constantCoeff g = 0
    · exact ⟨0,0,by decide,by decide,by simpa using h0⟩
    obtain ⟨d,t,hd,hd',_,hdt⟩ := directions573 g hg h0 ((even_div _).mp he)
    exact ⟨d,t,hd,hd',hdt⟩
  obtain ⟨d,t,hd,hd',hdt⟩ := hw
  apply hcover d t hd hd'
  rw [← hdt, ← hs, add_sub_cancel_left]
  exact constant_norm h hh hh0

end Gaussian573Aux

theorem refute573 (z : GaussianInt) (hz : Odd (z.re + z.im))
    (hcover : ∀ d : GaussianInt, ∀ t : ℕ, d.re.natAbs ≤ 1 → d.im.natAbs ≤ 1 →
      ¬ ∃ p n : ℕ, p.Prime ∧ (z - d * 2 ^ t).norm.natAbs = p ^ n) :
    ¬ (∀ f : PowerSeries GaussianInt, ∃ g h : PowerSeries GaussianInt,
      Irreducible g ∧ Irreducible h ∧ g + h = f) := by
  intro h
  obtain ⟨a,b,ha,hb,hab⟩ := h (C z)
  have hs := congrArg (constantCoeff (R := GaussianInt)) hab
  rw [map_add, constantCoeff_C] at hs
  by_cases he : Even ((constantCoeff a).re + (constantCoeff a).im)
  · exact Gaussian573Aux.no_pair z hz hcover a b ha hb hs he
  · apply Gaussian573Aux.no_pair z hz hcover b a hb ha (by rw [add_comm, hs])
    rw [← hs, Zsqrtd.re_add, Zsqrtd.im_add] at hz
    rw [Int.even_iff] at he ⊢
    obtain ⟨k,hk⟩ := hz
    omega

namespace GaussianTable573

-- A list of periodic residue classes is checked as bitsets in the kernel.
structure Line where
  q : ℕ
  m : ℕ
  j : ℕ
  r : ℕ
  e : ℕ

def rep (L m : ℕ) : ℕ := (2^L - 1) / (2^m - 1)
def mask (L : ℕ) (c : Line) : ℕ := (rep L c.m) <<< c.j
def union (L : ℕ) : List Line → ℕ
  | [] => 0
  | c::s => mask L c ||| union L s

def period (L : ℕ) (c : Line) : Bool :=
  0 < c.m && L  %  c.m == 0 && 2 ^ c.m  %  c.q == 1 &&
    ((rep L c.m ||| (2^L)) == ((rep L c.m <<< c.m) ||| 1))

lemma rep_dvd {L m : ℕ} (hm : 0 < m)
    (he : rep L m ||| (2^L) = (rep L m <<< m) ||| 1)
    (t : ℕ) (ht : t < L) (hb : (rep L m).testBit t = true) : m ∣ t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases h0 : t = 0
    · rw [h0]; exact dvd_zero _
    have hx := congrArg (fun v : ℕ => v.testBit t) he
    simp only [Nat.testBit_or,hb,Bool.true_or,Nat.testBit_shiftLeft] at hx
    have h1 : (1:ℕ).testBit t = false := by
      simpa using (show ((2:ℕ)^0).testBit t = false by
        rw [Nat.testBit_two_pow]; simp [Ne.symm h0])
    rw [h1,Bool.or_false,eq_comm,Bool.and_eq_true,decide_eq_true_eq] at hx
    have hd := ih (t-m) (by omega) (by omega) hx.2
    simpa [Nat.sub_add_cancel hx.1] using Nat.dvd_add hd (dvd_refl m)

lemma union_hit {L t : ℕ} {s : List Line} (he : union L s = 2^L-1)
    (ht : t < L) : ∃ c ∈ s, (mask L c).testBit t = true := by
  have hv : (union L s).testBit t = true := by
    rw [he,Nat.testBit_two_pow_sub_one];simp [ht]
  clear he
  induction s with
  | nil => simp [union] at hv
  | cons c cs ih =>
    rw [union,Nat.testBit_or,Bool.or_eq_true] at hv
    rcases hv with h|h
    · exact ⟨c,List.mem_cons_self,h⟩
    · obtain ⟨d,hd,hm⟩ := ih h
      exact ⟨d,List.mem_cons_of_mem _ hd,hm⟩

lemma period_sound {L t : ℕ} {c : Line} (hL : 0<L)
    (hp : period L c = true) (hb : (mask L c).testBit (t % L) = true) :
    (2:ℕ)^t ≡ 2^c.j [MOD c.q] := by
  simp only [period,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hp
  obtain ⟨⟨⟨hm,hdiv⟩,hq⟩,he⟩ := hp
  rw [mask,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hb
  have ht := Nat.mod_lt t hL
  have hd := rep_dvd hm he (t % L-c.j) (by omega) hb.2
  have hh := Nat.dvd_add hd (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hdiv) (t/L))
  obtain ⟨a,ha⟩ := hh
  have eq : t = c.j + c.m*a := by have := Nat.mod_add_div t L; omega
  have heq : (2:ℕ)^c.m ≡ 1 [MOD c.q] := by
    unfold Nat.ModEq
    conv => rhs; rw [← hq,Nat.mod_mod]
  rw [eq,pow_add,pow_mul]
  simpa using (heq.pow a).mul_left ((2:ℕ)^c.j)

-- If N is a prime power which is 5 modulo 8, it has odd exponent.
-- For every divisor q of N, the same odd power of q is then a power of N.
lemma reject {N q r e : ℕ} (hN : N  %  8 = 5)
    (hq : q ∣ N) (hr : 2 < r)
    (hqe : (q^e+1) % r = 0) (hNe : N^e ≡ 1 [MOD r]) :
    ¬ ∃ p n : ℕ, p.Prime ∧ N = p^n := by
  rintro ⟨p,n,hp,hn⟩
  have hod : Odd n := by
    rcases Nat.even_or_odd n with he|he
    · obtain ⟨k,hk⟩ := he
      have little : ∀ x : Fin 8, x.val^2  %  8 ≠ 5 := by decide
      rw [hn,hk,pow_add,←pow_two,Nat.pow_mod (p^k)] at hN
      exact (little ⟨p^k % 8,Nat.mod_lt _ (by decide)⟩ hN).elim
    · exact he
  obtain ⟨k,_,h⟩ := (Nat.dvd_prime_pow hp).mp (hn ▸ hq)
  have eq : (q^e)^n = (N^e)^k := by
    rw [h, hn,←pow_mul,←pow_mul,←pow_mul,←pow_mul]
    congr 1; ring
  have v : (q^e)^n ≡ 1 [MOD r] := by rw [eq]; simpa using hNe.pow k
  have hv : (q^e:ℕ) + 1 ≡ 0 [MOD r] := Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mod_eq_zero hqe)
  have hx : (q^e)^2 ≡ 1 [MOD r] := by
    apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl (q^e))
    rw [sq, ←mul_add_one,add_comm 1]
    exact (hv.mul_left _).trans (by simpa only [mul_zero] using hv.symm)
  obtain ⟨j,hj⟩ := hod
  rw [hj,pow_succ,pow_mul] at v
  have he : q^e ≡ 1 [MOD r] := by
    simpa using ((hx.pow j).mul_right (q^e)).symm.trans v
  have u : 1 + 1 ≡ 0 [MOD r] := (he.add_right 1).symm.trans hv
  have := u.eq_of_lt_of_lt (by omega) (by omega)
  omega

def val (a b i j : ℤ) (x : ℕ) : ℕ :=
  ((a-i*(x:ℤ))^2 + (b-j*(x:ℤ))^2).natAbs

lemma val_cast (a b i j : ℤ) (x : ℕ) :
    (val a b i j x : ℤ) = (a-i*(x:ℤ))^2 + (b-j*(x:ℤ))^2 := by
  unfold val
  rw [Int.natCast_natAbs,abs_of_nonneg (by positivity)]

lemma val_congr {a b c d : ℤ} (i j : ℤ) {x y m : ℕ}
    (ha : a ≡ c [ZMOD m]) (hb : b ≡ d [ZMOD m]) (hx : x ≡ y [MOD m]) :
    val a b i j x ≡ val c d i j y [MOD m] := by
  rw [← Int.natCast_modEq_iff, val_cast, val_cast]
  have hy := Int.natCast_modEq_iff.mpr hx
  exact ((ha.sub (hy.mul_left i)).pow 2).add ((hb.sub (hy.mul_left j)).pow 2)

lemma val_zero (i j : ℤ) (x : ℕ) :
    val 0 0 i j x = (i^2+j^2).natAbs * x^2 := by
  rw [←Int.natCast_inj,val_cast,Int.natCast_mul,Int.natCast_pow,Int.natCast_natAbs,
    abs_of_nonneg (by positivity)]
  ring

lemma val_mod8 (a b i j : ℤ) {t : ℕ} (ht : 2 ≤ t) (ha : val a b i j 0  %  8 = 5) :
    val a b i j (2^t)  %  8 = 5 := by
  rcases Nat.exists_eq_add_of_le ht with ⟨k,rfl⟩
  have h : val a b i j (2^(2+k)) ≡ val a b i j 0 [MOD 8] := by
    rw [←Int.natCast_modEq_iff,val_cast,val_cast,Int.modEq_iff_dvd]
    push_cast
    rw [pow_add]
    refine ⟨(a*i+b*j)*2^k-2*(i^2+j^2)*(2^k)^2, ?_⟩
    ring
  exact h.trans (show val a b i j 0 ≡ 5 [MOD 8] from ha)

def valid (L : ℕ) (a b i j : ℤ) (c : Line) : Bool :=
  period L c && val a b i j (2^c.j)  %  c.q == 0 &&
  2 < c.r && (c.q^c.e+1) % c.r == 0 && a % (c.r:ℤ) == 0 && b % (c.r:ℤ) == 0 &&
  2^c.e % c.r == 1 && (i^2 + j^2).natAbs^c.e % c.r == 1

lemma goodPow {b e r : ℕ} (h : b^e % r = 1) : b^e ≡ 1 [MOD r] := by
  unfold Nat.ModEq
  conv => rhs; rw [← h,Nat.mod_mod]

lemma certified {a b i j : ℤ} {L t : ℕ} {s : List Line}
    (hL : 0 < L) (ht : 2 ≤ t) (ha : val a b i j 0  %  8 = 5)
    (all : s.all (valid L a b i j) = true) (cover : union L s = 2^L-1) :
    ¬ ∃ p n : ℕ, p.Prime ∧ val a b i j (2^t) = p^n := by
  obtain ⟨c,hc,hb⟩ := union_hit cover (Nat.mod_lt t hL)
  have hc' := List.all_eq_true.mp all c hc
  simp only [valid,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hc'
  obtain ⟨⟨⟨⟨⟨⟨⟨hp,hd⟩,hr⟩,hq⟩,hx⟩,hy⟩,hu⟩,hv⟩ := hc'
  have h₁ := period_sound hL hp hb
  have h₂ := val_congr i j (Int.ModEq.refl a) (Int.ModEq.refl b) h₁
  refine reject (val_mod8 a b i j ht ha) (Nat.dvd_of_mod_eq_zero (Eq.trans h₂ hd)) hr hq ?_
  have hx' : a ≡ 0 [ZMOD (c.r:ℤ)] := by unfold Int.ModEq; rw [hx,Int.zero_emod]
  have hy' : b ≡ 0 [ZMOD (c.r:ℤ)] := by unfold Int.ModEq; rw [hy,Int.zero_emod]
  have h₃ := val_congr i j hx' hy' (Nat.ModEq.refl ((2:ℕ)^t))
  apply (h₃.pow c.e).trans
  rw [val_zero,mul_pow,←pow_mul,←pow_mul,show t * (2 * c.e) = c.e * (2*t) by ring,pow_mul]
  simpa only [one_pow,one_mul] using (goodPow hv).mul ((goodPow hu).pow (2*t))

lemma small (N p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q)
    (hp' : N % p=0) (hq' : N % q=0) :
    ¬ ∃ r n : ℕ, r.Prime ∧ N = r^n := by
  rintro ⟨r,n,hr,h⟩
  subst N
  have e := (Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero hp'))
  have f := (Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero hq'))
  exact hne (e.trans f.symm)

lemma gnorm (a b i j : ℤ) (t : ℕ) :
    ((⟨a,b⟩ : GaussianInt) - (⟨i,j⟩ : GaussianInt) * 2^t).norm.natAbs =
    val a b i j (2^t) := by
  rw [show (2:GaussianInt)^t = ((2^t : ℕ) : GaussianInt) by push_cast; rfl,Zsqrtd.natCast_val]
  simp only [Zsqrtd.norm_def, Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_mul, Zsqrtd.im_mul, val]
  congr 1;ring

end GaussianTable573

namespace GaussianTable573

-- Coordinates obtained by simultaneous congruences. All arithmetic below
-- is rechecked from the coordinates and the residue classes.
def A : ℤ := 104543900303334701384093474363924409325340233151106283838780163812605916587168631471662257036340489925223454331299254563395004881146056896164616724679882944550910937145617498012578991881590038027037902624614203815390910452385428145786399440758326778433369764874670546315980446965776439548446393381309159121600810482371097920676657961
def B : ℤ := 307677518844161086894494924924125889190660275465308396346889859846067008641356530155746062647516692423938322959013322766448247660672671848084273582420406028913360183575671965741045620568059388929590691101255681663372723363399481166982577587417562322335152967668752915572610475531726811292737491437887159989424129737736329314288758170

def rows0 : List Line :=
  [ ⟨3,2,1,79,39⟩,
    ⟨5,4,0,23,11⟩,
    ⟨17,8,6,23,11⟩,
    ⟨11,10,6,23,11⟩,
    ⟨257,16,10,47,23⟩,
    ⟨241,24,18,23,11⟩,
    ⟨65537,32,18,23,11⟩,
    ⟨109,36,14,23,11⟩,
    ⟨109,36,34,23,11⟩,
    ⟨1321,60,22,23,11⟩,
    ⟨38737,72,26,23,11⟩,
    ⟨433,72,58,23,11⟩,
    ⟨18837001,90,2,71,35⟩,
    ⟨54001,180,154,23,11⟩,
    ⟨54001,180,38,23,11⟩,
    ⟨181,180,74,23,11⟩,
    ⟨209924353,432,226,103,51⟩,
    ⟨209924353,432,370,103,51⟩,
    ⟨8369281,720,370,47,23⟩,
    ⟨170251201,1440,290,47,23⟩,
    ⟨148759201,2160,1378,79,39⟩ ]

theorem row0 (t : ℕ) : ¬ ∃ p n : ℕ, p.Prime ∧ val A B 1 0 (2^t) = p^n := by
  match t with
  | 0 => exact small (val A B 1 0 1) 29 43 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  | 1 => exact small (val A B 1 0 2) 53 59 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  | m+2 =>
    exact certified (L:=4320) (s:=rows0) (by decide) (by omega) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

def rows1 : List Line :=
  [ ⟨3,2,0,79,39⟩,
    ⟨31,5,0,47,23⟩,
    ⟨11,10,1,23,11⟩,
    ⟨151,15,7,47,23⟩,
    ⟨41,20,3,47,23⟩,
    ⟨41,20,19,47,23⟩,
    ⟨331,30,3,71,35⟩,
    ⟨61681,40,29,71,35⟩,
    ⟨23311,45,42,47,23⟩,
    ⟨631,45,12,23,11⟩,
    ⟨61,60,13,23,11⟩,
    ⟨4278255361,80,9,23,11⟩,
    ⟨18837001,90,27,71,35⟩,
    ⟨18837001,90,47,71,35⟩,
    ⟨279073,108,89,23,11⟩,
    ⟨246241,108,71,71,35⟩,
    ⟨4562284561,120,113,23,11⟩,
    ⟨348031,135,107,47,23⟩,
    ⟨271,135,77,79,39⟩,
    ⟨414721,160,129,47,23⟩,
    ⟨414721,160,49,47,23⟩,
    ⟨394783681,240,53,23,11⟩,
    ⟨394783681,240,173,23,11⟩,
    ⟨15121,270,167,23,11⟩,
    ⟨15121,270,257,23,11⟩,
    ⟨49681,540,467,71,35⟩,
    ⟨30241,540,17,23,11⟩ ]

theorem row1 (t : ℕ) : ¬ ∃ p n : ℕ, p.Prime ∧ val A B (-1) 0 (2^t) = p^n := by
  match t with
  | 0 => exact small (val A B (-1) 0 1) 67 83 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  | 1 => exact small (val A B (-1) 0 2) 89 101 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  | m+2 =>
    exact certified (L:=4320) (s:=rows1) (by decide) (by omega) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

def rows2 : List Line :=
  [ ⟨5,4,1,23,11⟩,
    ⟨5,4,3,23,11⟩,
    ⟨17,8,4,23,11⟩,
    ⟨257,16,14,47,23⟩,
    ⟨257,16,6,47,23⟩,
    ⟨41,20,8,47,23⟩,
    ⟨41,20,14,47,23⟩,
    ⟨241,24,0,23,11⟩,
    ⟨65537,32,26,23,11⟩,
    ⟨65537,32,10,23,11⟩,
    ⟨37,36,10,23,11⟩,
    ⟨61,60,58,23,11⟩,
    ⟨38737,72,8,23,11⟩,
    ⟨38737,72,32,23,11⟩,
    ⟨433,72,56,23,11⟩,
    ⟨433,72,40,23,11⟩,
    ⟨22253377,96,66,47,23⟩,
    ⟨22253377,96,18,47,23⟩,
    ⟨193,96,50,47,23⟩,
    ⟨193,96,2,47,23⟩,
    ⟨577,144,136,47,23⟩,
    ⟨33975937,216,88,23,11⟩,
    ⟨33975937,216,16,23,11⟩,
    ⟨811,270,214,103,51⟩,
    ⟨6337,288,64,47,23⟩,
    ⟨6337,288,178,47,23⟩,
    ⟨1153,288,274,71,35⟩,
    ⟨1153,288,208,71,35⟩,
    ⟨23041,480,322,47,23⟩,
    ⟨23041,480,226,47,23⟩,
    ⟨21601,1080,160,71,35⟩,
    ⟨21601,1080,376,71,35⟩,
    ⟨2161,1080,592,23,11⟩,
    ⟨170251201,1440,130,47,23⟩,
    ⟨37441,1440,610,23,11⟩ ]

theorem row2 (t : ℕ) : ¬ ∃ p n : ℕ, p.Prime ∧ val A B 0 1 (2^t) = p^n := by
  match t with
  | 0 => exact small (val A B 0 1 1) 107 113 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  | 1 => exact small (val A B 0 1 2) 127 131 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  | m+2 =>
    exact certified (L:=4320) (s:=rows2) (by decide) (by omega) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

def rows3 : List Line :=
  [ ⟨5,4,3,23,11⟩,
    ⟨5,4,1,23,11⟩,
    ⟨17,8,0,23,11⟩,
    ⟨257,16,6,47,23⟩,
    ⟨257,16,14,47,23⟩,
    ⟨41,20,18,47,23⟩,
    ⟨41,20,4,47,23⟩,
    ⟨241,24,12,23,11⟩,
    ⟨65537,32,10,23,11⟩,
    ⟨65537,32,26,23,11⟩,
    ⟨37,36,28,23,11⟩,
    ⟨61,60,28,23,11⟩,
    ⟨38737,72,44,23,11⟩,
    ⟨38737,72,68,23,11⟩,
    ⟨433,72,20,23,11⟩,
    ⟨433,72,4,23,11⟩,
    ⟨22253377,96,18,47,23⟩,
    ⟨22253377,96,66,47,23⟩,
    ⟨193,96,2,47,23⟩,
    ⟨193,96,50,47,23⟩,
    ⟨577,144,82,47,23⟩,
    ⟨33975937,216,196,23,11⟩,
    ⟨33975937,216,124,23,11⟩,
    ⟨46908728641,240,34,23,11⟩,
    ⟨6337,288,34,47,23⟩,
    ⟨1153,288,130,71,35⟩,
    ⟨23041,480,82,47,23⟩,
    ⟨23041,480,466,47,23⟩,
    ⟨21601,1080,700,71,35⟩,
    ⟨21601,1080,916,71,35⟩,
    ⟨2161,1080,52,23,11⟩,
    ⟨170251201,1440,850,47,23⟩,
    ⟨37441,1440,1330,23,11⟩ ]

theorem row3 (t : ℕ) : ¬ ∃ p n : ℕ, p.Prime ∧ val A B 0 (-1) (2^t) = p^n := by
  match t with
  | 0 => exact small (val A B 0 (-1) 1) 137 139 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  | 1 => exact small (val A B 0 (-1) 2) 149 157 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  | m+2 =>
    exact certified (L:=4320) (s:=rows3) (by decide) (by omega) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

def rows4 : List Line :=
  [ ⟨5,4,2,23,11⟩,
    ⟨5,4,1,23,11⟩,
    ⟨73,9,7,47,23⟩,
    ⟨73,9,4,47,23⟩,
    ⟨13,12,0,47,23⟩,
    ⟨13,12,11,47,23⟩,
    ⟨19,18,10,23,11⟩,
    ⟨41,20,0,47,23⟩,
    ⟨109,36,27,23,11⟩,
    ⟨109,36,20,23,11⟩,
    ⟨61681,40,32,71,35⟩,
    ⟨673,48,7,47,23⟩,
    ⟨673,48,19,47,23⟩,
    ⟨97,48,31,23,11⟩,
    ⟨97,48,43,23,11⟩,
    ⟨1321,60,44,23,11⟩,
    ⟨1321,60,3,23,11⟩,
    ⟨61,60,8,23,11⟩,
    ⟨4278255361,80,52,23,11⟩,
    ⟨279073,108,75,23,11⟩,
    ⟨279073,108,39,23,11⟩,
    ⟨246241,108,3,71,35⟩,
    ⟨29247661,180,87,23,11⟩,
    ⟨29247661,180,152,23,11⟩,
    ⟨54001,180,176,23,11⟩,
    ⟨54001,180,15,23,11⟩,
    ⟨181,180,51,23,11⟩,
    ⟨181,180,116,23,11⟩,
    ⟨49681,540,159,71,35⟩,
    ⟨30241,540,339,23,11⟩,
    ⟨541,540,519,71,35⟩,
    ⟨8369281,720,572,47,23⟩ ]

theorem row4 (t : ℕ) : ¬ ∃ p n : ℕ, p.Prime ∧ val A B 1 1 (2^t) = p^n := by
  match t with
  | 0 => exact small (val A B 1 1 1) 163 167 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  | 1 => exact small (val A B 1 1 2) 173 179 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  | m+2 =>
    exact certified (L:=4320) (s:=rows4) (by decide) (by omega) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

def rows5 : List Line :=
  [ ⟨5,4,0,23,11⟩,
    ⟨5,4,3,23,11⟩,
    ⟨17,8,2,23,11⟩,
    ⟨13,12,6,47,23⟩,
    ⟨13,12,5,47,23⟩,
    ⟨19,18,1,23,11⟩,
    ⟨41,20,10,47,23⟩,
    ⟨241,24,22,23,11⟩,
    ⟨262657,27,7,23,11⟩,
    ⟨262657,27,16,23,11⟩,
    ⟨109,36,9,23,11⟩,
    ⟨109,36,2,23,11⟩,
    ⟨37,36,13,23,11⟩,
    ⟨87211,54,25,47,23⟩,
    ⟨1321,60,14,23,11⟩,
    ⟨1321,60,33,23,11⟩,
    ⟨61,60,38,23,11⟩,
    ⟨279073,108,21,23,11⟩,
    ⟨279073,108,93,23,11⟩,
    ⟨246241,108,57,71,35⟩,
    ⟨4562284561,120,62,23,11⟩,
    ⟨29247661,180,177,23,11⟩,
    ⟨54001,180,86,23,11⟩,
    ⟨54001,180,105,23,11⟩,
    ⟨181,180,141,23,11⟩,
    ⟨181,180,26,23,11⟩,
    ⟨49681,540,429,71,35⟩,
    ⟨30241,540,69,23,11⟩,
    ⟨541,540,249,71,35⟩ ]

theorem row5 (t : ℕ) : ¬ ∃ p n : ℕ, p.Prime ∧ val A B (-1) (-1) (2^t) = p^n := by
  match t with
  | 0 => exact small (val A B (-1) (-1) 1) 191 197 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  | 1 => exact small (val A B (-1) (-1) 2) 199 211 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  | m+2 =>
    exact certified (L:=4320) (s:=rows5) (by decide) (by omega) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

def rows6 : List Line :=
  [ ⟨5,4,1,23,11⟩,
    ⟨5,4,2,23,11⟩,
    ⟨17,8,4,23,11⟩,
    ⟨13,12,3,47,23⟩,
    ⟨13,12,8,47,23⟩,
    ⟨41,20,16,47,23⟩,
    ⟨241,24,16,23,11⟩,
    ⟨109,36,0,23,11⟩,
    ⟨109,36,11,23,11⟩,
    ⟨37,36,23,23,11⟩,
    ⟨673,48,43,47,23⟩,
    ⟨673,48,31,47,23⟩,
    ⟨97,48,19,23,11⟩,
    ⟨97,48,7,23,11⟩,
    ⟨1321,60,59,23,11⟩,
    ⟨1321,60,48,23,11⟩,
    ⟨61,60,35,23,11⟩,
    ⟨61,60,23,23,11⟩,
    ⟨279073,108,12,23,11⟩,
    ⟨246241,108,48,71,35⟩,
    ⟨29247661,180,132,23,11⟩,
    ⟨29247661,180,107,23,11⟩,
    ⟨54001,180,60,23,11⟩,
    ⟨181,180,71,23,11⟩,
    ⟨49681,540,24,71,35⟩,
    ⟨30241,540,204,23,11⟩,
    ⟨30241,540,84,23,11⟩,
    ⟨541,540,384,71,35⟩,
    ⟨541,540,300,71,35⟩,
    ⟨2161,1080,192,23,11⟩ ]

theorem row6 (t : ℕ) : ¬ ∃ p n : ℕ, p.Prime ∧ val A B 1 (-1) (2^t) = p^n := by
  match t with
  | 0 => exact small (val A B 1 (-1) 1) 223 227 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  | 1 => exact small (val A B 1 (-1) 2) 229 233 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  | m+2 =>
    exact certified (L:=4320) (s:=rows6) (by decide) (by omega) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

def rows7 : List Line :=
  [ ⟨7,3,1,23,11⟩,
    ⟨5,4,3,23,11⟩,
    ⟨5,4,0,23,11⟩,
    ⟨13,12,9,47,23⟩,
    ⟨13,12,2,47,23⟩,
    ⟨41,20,6,47,23⟩,
    ⟨109,36,18,23,11⟩,
    ⟨109,36,29,23,11⟩,
    ⟨37,36,5,23,11⟩,
    ⟨61681,40,2,71,35⟩,
    ⟨1321,60,29,23,11⟩,
    ⟨1321,60,18,23,11⟩,
    ⟨61,60,5,23,11⟩,
    ⟨61,60,53,23,11⟩,
    ⟨279073,108,66,23,11⟩,
    ⟨246241,108,102,71,35⟩,
    ⟨29247661,180,42,23,11⟩,
    ⟨29247661,180,17,23,11⟩,
    ⟨54001,180,150,23,11⟩,
    ⟨181,180,161,23,11⟩,
    ⟨46908728641,240,222,23,11⟩,
    ⟨49681,540,294,71,35⟩,
    ⟨30241,540,474,23,11⟩,
    ⟨30241,540,354,23,11⟩,
    ⟨541,540,114,71,35⟩,
    ⟨541,540,30,71,35⟩,
    ⟨6281281,2160,1542,47,23⟩ ]

theorem row7 (t : ℕ) : ¬ ∃ p n : ℕ, p.Prime ∧ val A B (-1) 1 (2^t) = p^n := by
  match t with
  | 0 => exact small (val A B (-1) 1 1) 239 251 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  | 1 => exact small (val A B (-1) 1 2) 263 269 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  | m+2 =>
    exact certified (L:=4320) (s:=rows7) (by decide) (by omega) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

theorem center (t : ℕ) : ¬ ∃ p n : ℕ, p.Prime ∧ val A B 0 0 (2^t) = p^n := by
  have h := small (val A B 0 0 0) 47 23 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  simpa only [val,zero_mul,sub_zero] using h

end GaussianTable573
open GaussianTable573

theorem Conjectures.Cuts.Refute8f3cde033f436dd8265b0f5c : ¬ (by
  classical
  exact ∀ f : PowerSeries GaussianInt,
    ∃ g h : PowerSeries GaussianInt, Irreducible g ∧ Irreducible h ∧ g + h = f) := by
  apply refute573 ⟨A,B⟩
  · rw [Int.odd_iff]; decide +kernel
  rintro ⟨i,j⟩ t hi hj
  rw [gnorm]
  change i.natAbs ≤ 1 at hi
  change j.natAbs ≤ 1 at hj
  have ii : i = -1 ∨ i = 0 ∨ i = 1 := by omega
  have jj : j = -1 ∨ j = 0 ∨ j = 1 := by omega
  rcases ii with rfl | rfl | rfl <;> rcases jj with rfl | rfl | rfl
  · exact row5 t
  · exact row1 t
  · exact row7 t
  · exact row3 t
  · exact center t
  · exact row2 t
  · exact row6 t
  · exact row0 t
  · exact row4 t
