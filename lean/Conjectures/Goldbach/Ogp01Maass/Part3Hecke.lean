import Conjectures.Goldbach.Ogp01Maass.Part1Core
import Conjectures.Goldbach.Ms01SatakeDivisorEnvelopeAndSatoTateCmMeans

-- Hecke operator calculations from local Maass worker 1536.

noncomputable section
namespace Maass
open Finset

def pt (r d j : ℕ) (z : ℂ) := (r : ℂ)*z/d+(j : ℂ)/d

lemma pt_pos {r d : ℕ} (hr : 0 < r) (hd : 0 < d) (j : ℕ) {z : ℂ} (hz : 0 < z.im) :
    0 < (pt r d j z).im := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  simp only [pt, Complex.add_im, ← Complex.ofReal_natCast, Complex.div_ofReal_im,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, zero_div]
  positivity

lemma collapse {α β : Type} (s : Finset α) (t : Finset β) (i : α → β)
    (hi : Set.MapsTo i ↑s ↑t) (hinj : Set.InjOn i ↑s) (hc : t.card = s.card)
    (F : α → ℂ) (G : β → ℂ) (h : ∀ x ∈ s, F x = G (i x)) :
    ∑ x ∈ s, F x = ∑ y ∈ t, G y :=
  sum_nbij i hi hinj (surjOn_of_injOn_of_card_le i hi hinj hc.le) h

lemma divs {m n : ℕ} (hc : m.Coprime n) (F : ℕ → ℕ → ℂ) (G : ℕ → ℂ)
    (h : ∀ d ∈ m.divisors, ∀ e ∈ n.divisors, F d e = G (d*e)) :
    ∑ d ∈ m.divisors, ∑ e ∈ n.divisors, F d e = ∑ D ∈ (m*n).divisors, G D := by
  rw [← sum_product']
  apply collapse _ _ (fun p : ℕ × ℕ => p.1*p.2)
  · rintro ⟨d,e⟩ hx
    obtain ⟨hd,he⟩ := mem_product.mp hx
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (Nat.dvd_of_mem_divisors hd)
      (Nat.dvd_of_mem_divisors he), mul_ne_zero (Nat.mem_divisors.mp hd).2
        (Nat.mem_divisors.mp he).2⟩
  · rintro ⟨d,e⟩ hx ⟨d',e'⟩ hy hh
    obtain ⟨hd,he⟩ := mem_product.mp hx
    obtain ⟨hd',he'⟩ := mem_product.mp hy
    change d*e = d'*e' at hh
    have h1 := Nat.Coprime.of_dvd (Nat.dvd_of_mem_divisors hd) (Nat.dvd_of_mem_divisors he') hc
    have h2 := Nat.Coprime.of_dvd (Nat.dvd_of_mem_divisors hd') (Nat.dvd_of_mem_divisors he) hc
    have heq : d = d' := Nat.dvd_antisymm
      (h1.dvd_of_dvd_mul_right (hh ▸ dvd_mul_right d e : d ∣ d'*e'))
      (h2.dvd_of_dvd_mul_right (hh.symm ▸ dvd_mul_right d' e' : d' ∣ d*e))
    subst d'
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors hd) hh)
  · rw [card_product, hc.card_divisors_mul]
  · intro p hp
    exact h _ (mem_product.mp hp).1 _ (mem_product.mp hp).2

def Trans (f : ℂ → ℂ) := ∀ (z : ℂ), 0 < z.im → ∀ l : ℕ, f (z+l) = f z

lemma shifts {f : ℂ → ℂ} (hf : Trans f) {r d s e : ℕ} (hr : 0 < r) (hd : 0 < d)
    (hs : 0 < s) (he : 0 < e) (hc : d.Coprime s) {z : ℂ} (hz : 0 < z.im) :
    ∑ j ∈ range d, ∑ k ∈ range e, f (pt s e k (pt r d j z)) =
    ∑ l ∈ range (d*e), f (pt (r*s) (d*e) l z) := by
  rw [← sum_product']
  apply collapse _ _ (fun p : ℕ × ℕ => Nat.mod (s*p.1+d*p.2) (d*e))
  · intro x _
    exact mem_range.mpr (Nat.mod_lt _ (mul_pos hd he))
  · rintro ⟨j,k⟩ hx ⟨j',k'⟩ hy hh
    simp only [mem_coe,mem_product,mem_range] at hx hy
    change s*j + d*k ≡ s*j' + d*k' [MOD d*e] at hh
    have hh' := hh.of_mul_right e
    have heq : s*j ≡ s*j' [MOD d] := by
      simpa only [Nat.ModEq, Nat.add_mul_mod_self_left] using hh'
    have hj := (Nat.ModEq.cancel_left_of_coprime hc heq).eq_of_lt_of_lt hx.1 hy.1
    subst j'
    have hk : k ≡ k' [MOD e] :=
      Nat.ModEq.mul_left_cancel' hd.ne' (Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) hh)
    exact Prod.ext rfl (hk.eq_of_lt_of_lt hx.2 hy.2)
  · simp only [card_product, card_range]
  · rintro ⟨j,k⟩ _
    let v := s*j+d*k
    let l := Nat.mod v (d*e)
    have hv : ((d : ℂ)*e)*((v/(d*e) : ℕ) : ℂ) + l = (s:ℂ)*j + d*k := by
      exact_mod_cast Nat.div_add_mod v (d*e)
    have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    have he' : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
    have heq : pt s e k (pt r d j z) = pt (r*s) (d*e) l z + ((v/(d*e) : ℕ) : ℂ) := by
      unfold pt
      rw [Nat.cast_mul, Nat.cast_mul]
      field_simp
      linear_combination -hv
    exact (congrArg f heq).trans (hf _ (pt_pos (mul_pos hr hs) (mul_pos hd he) l hz) _)

variable {N : ℕ} (χ : DirichletCharacter ℂ N) (f : ℂ → ℂ) (a : ℕ → ℂ)
def T (n : ℕ) (z : ℂ) := ∑ d ∈ n.divisors, χ (n/d : ℕ) *
  ∑ j ∈ range d, f (pt (n/d) d j z)

def Eig := ∀ n : ℕ, 1 ≤ n → ∀ z : ℂ, 0 < z.im →
    Real.sqrt n * a n * f z = T χ f n z

lemma one (hf : ∃ z, 0 < z.im ∧ f z ≠ 0) (he : Eig χ f a) : a 1 = 1 := by
  obtain ⟨z,hz,hn⟩ := hf
  have h := he 1 le_rfl z hz
  simp [T, pt] at h
  exact mul_right_cancel₀ hn (h.trans (one_mul _).symm)

lemma compose (hf : Trans f) (ha : Eig χ f a) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hc : m.Coprime n) {z : ℂ} (hz : 0 < z.im) :
    Real.sqrt n * a n * T χ f m z = T χ f (m*n) z := by
  let F := fun d e : ℕ => χ (m/d : ℕ) * (χ (n/e : ℕ) *
    ∑ j ∈ range d, ∑ k ∈ range e, f (pt (n/e) e k (pt (m/d) d j z)))
  have pos {l u : ℕ} (hl : 0 < l) (hu : u ∈ l.divisors) : 0 < l/u :=
    Nat.div_pos (Nat.le_of_dvd hl (Nat.dvd_of_mem_divisors hu)) (Nat.pos_of_mem_divisors hu)
  trans ∑ d ∈ m.divisors, ∑ e ∈ n.divisors, F d e
  · unfold T
    rw [mul_sum]
    refine sum_congr rfl fun d hd => ?_
    unfold F
    rw [mul_left_comm, ← mul_sum, mul_sum]
    apply congrArg (χ (m/d : ℕ) * ·)
    trans ∑ j ∈ range d, T χ f n (pt (m/d) d j z)
    · exact sum_congr rfl fun j _ => ha n hn _ (pt_pos (pos hm hd) (Nat.pos_of_mem_divisors hd) j hz)
    unfold T
    rw [sum_comm]
    exact sum_congr rfl fun e _ => (mul_sum _ _ _).symm
  · unfold T
    refine divs hc F _ fun d hd e he => ?_
    have hd' := Nat.dvd_of_mem_divisors hd
    have he' := Nat.dvd_of_mem_divisors he
    have hde : d.Coprime (n/e) := Nat.Coprime.of_dvd hd' (Nat.div_dvd_of_dvd he') hc
    unfold F
    rw [Nat.mul_div_mul_comm hd' he', Nat.cast_mul, map_mul, mul_assoc,
      shifts hf (pos hm hd) (Nat.pos_of_mem_divisors hd) (pos hn he)
        (Nat.pos_of_mem_divisors he) hde hz]

lemma mult (hf : Trans f) (ha : Eig χ f a) (hf0 : ∃ z, 0 < z.im ∧ f z ≠ 0)
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n) :
    a (m*n) = a m * a n := by
  obtain ⟨z,hz,hnz⟩ := hf0
  have h := compose χ f a hf ha hm hn hc hz
  rw [← ha m hm z hz, ← ha (m*n) (mul_pos hm hn) z hz,
    Nat.cast_mul, Real.sqrt_mul (by positivity), Complex.ofReal_mul] at h
  have hr : (↑(Real.sqrt m) : ℂ) * ↑(Real.sqrt n) ≠ 0 := by
    apply mul_ne_zero
    · exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos (by exact_mod_cast hm)).ne'
    · exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos (by exact_mod_cast hn)).ne'
  apply mul_left_cancel₀ hr
  apply mul_right_cancel₀ hnz
  exact h.symm.trans (by ring)

end Maass
end

noncomputable section
namespace Maass
open Finset
variable {N : ℕ} (χ : DirichletCharacter ℂ N) (f : ℂ → ℂ) (a : ℕ → ℂ)
variable {p : ℕ}

def U (d : ℕ) (z : ℂ) := ∑ j ∈ range d, f (pt 1 d j z)

lemma Tsucc (hp : p.Prime) (k : ℕ) (z : ℂ) :
    T χ f (p^(k+1)) z = χ p * T χ f (p^k) (p*z) + U f (p^(k+1)) z := by
  unfold T U
  rw [Nat.sum_divisors_prime_pow hp, Nat.sum_divisors_prime_pow hp, sum_range_succ, mul_sum _ _ (χ p)]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    have h : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
    have hq : p^(k+1)/p^i = p*(p^k/p^i) := by
      rw [Nat.pow_div (by omega) hp.pos, Nat.pow_div h hp.pos, show k+1-i=k-i+1 by omega,
        pow_succ']
    rw [hq, Nat.cast_mul, map_mul, mul_assoc]
    congr 2
    refine sum_congr rfl fun j _ => ?_
    unfold pt
    rw [Nat.cast_mul, mul_assoc, mul_left_comm]
  · rw [Nat.div_self (pow_pos hp.pos _), Nat.cast_one, map_one, one_mul]

def R (p k : ℕ) : ℂ := (↑(Real.sqrt p) : ℂ)^k * a (p^k)

lemma R_eq (_hp : p.Prime) (k : ℕ) :
    R a p k = (Real.sqrt ↑(p^k : ℕ) : ℂ) * a (p^k) := by
  unfold R
  rw [Nat.cast_pow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast_mul (by positivity : (0:ℝ) ≤ p), mul_comm (k:ℝ),
    Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ p), Complex.ofReal_pow]

lemma step (ha : Eig χ f a) (hp : p.Prime) (k : ℕ) {z : ℂ} (hz : 0 < z.im) :
    R a p (k+1) * f z = χ p * (R a p k * f (p*z)) + U f (p^(k+1)) z := by
  have hpz : 0 < ((p:ℂ)*z).im := by
    simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    exact mul_pos (by exact_mod_cast hp.pos) hz
  rw [R_eq a hp, R_eq a hp, ha _ (pow_pos hp.pos _) _ hz, ha _ (pow_pos hp.pos _) _ hpz,
    Tsucc χ f hp]

lemma combine (ha : Eig χ f a) (ht : Trans f) (hp : p.Prime) (k : ℕ)
    {z : ℂ} (hz : 0 < z.im) :
    R a p (k+1) * U f p z = χ p * (R a p k * (p * f z)) + U f (p^(k+2)) z := by
  unfold U
  rw [mul_sum]
  have hh (j : ℕ) : R a p (k+1) * f (pt 1 p j z) =
      χ p * (R a p k * f z) + U f (p^(k+1)) (pt 1 p j z) := by
    have h : (p:ℂ)*pt 1 p j z = z+j := by
      have hp' : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
      simp [pt, mul_add, mul_div_cancel₀ _ hp']
    rw [step χ f a ha hp k (pt_pos one_pos hp.pos _ hz), h, ht z hz j]
  simp_rw [hh]
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  unfold U
  rw [shifts ht one_pos hp.pos one_pos (pow_pos hp.pos _) (Nat.coprime_one_right _) hz,
    one_mul, ← pow_succ']
  ring

lemma recurrence (ha : Eig χ f a) (ht : Trans f) (hf : ∃ z, 0 < z.im ∧ f z ≠ 0)
    (hp : p.Prime) (k : ℕ) :
    a (p^(k+2)) = a p * a (p^(k+1)) - χ p * a (p^k) := by
  have hone := one χ f a hf ha
  obtain ⟨z,hz,hnz⟩ := hf
  have h0 := step χ f a ha hp 0 hz
  rw [show R a p 0 = 1 by simp [R, hone], one_mul, pow_one] at h0
  have h1 := step χ f a ha hp (k+1) hz
  have h2 := combine χ f a ha ht hp k hz
  have h : R a p (k+2) = R a p 1 * R a p (k+1) - χ p * p * R a p k := by
    apply mul_right_cancel₀ hnz
    linear_combination h1 - R a p (k+1) * h0 - h2
  have hp' : (Real.sqrt p : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos (by exact_mod_cast hp.pos)).ne'
  have sq : (Real.sqrt p : ℂ)^2 = p := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast]
  unfold R at h
  simp only [pow_one] at h
  apply mul_left_cancel₀ (pow_ne_zero (k+2) hp')
  rw [h, ← sq]
  ring

end Maass
end
namespace Maass
open Finset
lemma roots (a : ℕ → ℂ) (p : ℕ) (α β : ℂ) (h1 : a 1 = 1)
    (hadd : α + β = a p)
    (hrec : ∀ k : ℕ, a (p^(k+2)) = a p * a (p^(k+1)) - α * β * a (p^k))
    (k : ℕ) : a (p^k) = ∑ j ∈ Icc 0 k, α^j * β^(k-j) := by
  have step (r : ℕ) : a (p^(r+1)) = β * a (p^r) + α^(r+1) := by
    induction r with
    | zero => simp [h1, ← hadd, add_comm]
    | succ r ih =>
      rw [hrec r, ← hadd, pow_succ α (r+1)]
      linear_combination α * ih
  have hr (n : ℕ) : Icc 0 n = range (n+1) := by ext j; simp
  simp_rw [hr]
  induction k with
  | zero => simp [h1]
  | succ k ih =>
    rw [step k, ih, mul_sum, sum_range_succ _ (k+1), Nat.sub_self, pow_zero, mul_one]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    rw [show k+1-j=k-j+1 by omega, pow_succ]
    ring


lemma split (x y : ℂ) : ∃ u v : ℂ, u+v = x ∧ u*v = y := by
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq (x^2-4*y) (by decide : 0 < (2:ℕ))
  refine ⟨(x+d)/2,(x-d)/2,by ring,?_⟩
  linear_combination -hd/4

theorem localData : (by
  classical
  exact
    ∀ (N : ℕ) (χ : DirichletCharacter ℂ N) (f : ℂ → ℂ) (a : ℕ → ℂ), 0 < N →
    (∃ z, 0 < z.im ∧ f z ≠ 0) →
    ContDiffOn ℝ 2 f {z : ℂ | 0 < z.im} →
    (∃ t : ℝ, ∀ z : ℂ, 0 < z.im →
     -(z.im^2 : ℂ) * (iteratedDeriv 2 (fun x : ℝ => f (z+x)) 0 + iteratedDeriv 2 (fun y : ℝ => f (z+Complex.I*y)) 0) = t*f z) →
    (∀ u v w d : ℤ, u*d-v*w=1 →
      ((N : ℤ) ∣ w → ∀ z : ℂ, 0 < z.im → f ((u*z+v)/(w*z+d)) = χ (d : ZMod N)*f z) ∧
      ∀ s : ℕ, ∃ C : ℝ, ∀ z : ℂ, 1 ≤ z.im → z.im^s * ‖f ((u*z+v)/(w*z+d))‖ ≤ C) →
    (∀ n : ℕ, 1 ≤ n → ∀ z : ℂ, 0 < z.im →
      Real.sqrt n * a n * f z = ∑ d ∈ n.divisors, χ (n/d : ℕ) * ∑ j ∈ Finset.range d, f (((n/d : ℕ) : ℂ)*z/d+(j : ℂ)/d)) →
    a 1 = 1 ∧
    (∀ m n : ℕ, 0 < m → 0 < n → Nat.Coprime m n → a (m*n) = a m * a n) ∧
    (∀ p k : ℕ, p.Prime → a (p^(k+2)) = a p * a (p^(k+1)) - χ p * a (p^k)) ∧
    ∃ α β : ℕ → ℂ, ∀ p : ℕ, p.Prime →
      α p + β p = a p ∧ α p * β p = χ p ∧
      ∀ r : ℕ, a (p^r) = ∑ j ∈ Finset.Icc 0 r, (α p)^j * (β p)^(r-j)) := by
  intro N χ f a _ hf _ _ hmod he
  have ht : Trans f := by
    intro z hz l
    have h := (hmod 1 l 0 1 (by ring)).1 (dvd_zero _) z hz
    simpa using h
  have h1 := one χ f a hf he
  have hrec := fun (p k : ℕ) (hp : p.Prime) => recurrence χ f a he ht hf hp k
  choose α β hs ht' using fun p : ℕ => split (a p) (χ p)
  refine ⟨h1, mult χ f a ht he hf, hrec, α, β, fun p hp => ⟨hs p, ht' p, ?_⟩⟩
  apply roots a p _ _ h1 (hs p)
  intro k
  rw [ht' p]
  exact hrec p k hp

end Maass

namespace MaassReduction
open Finset
noncomputable section

variable {N : ℕ} {χ : DirichletCharacter ℂ N} {f : ℂ → ℂ} {a : ℕ → ℂ}

-- At primes dividing the level, include the zero root of the U operator.
def RootInput : Prop :=
  ∀ {N : ℕ} {χ : DirichletCharacter ℂ N} {f : ℂ → ℂ} {a : ℕ → ℂ},
  Form χ f a → ∀ p : ℕ, p.Prime → ∀ u v : ℂ, u+v = a p → u*v = χ p →
    ‖u‖ ≤ (p:ℝ)^(7/64:ℝ) ∧ ‖v‖ ≤ (p:ℝ)^(7/64:ℝ)

namespace Oldspace

open scoped UpperHalfPlane
open Maass

-- A finite product of factors T - c kills g, with none of the c equal to x.
-- This is stable under finite sums even when the factors differ.
section
variable {V : Type} [AddCommGroup V] [Module ℂ V]

def diff (T : Module.End ℂ V) (c : ℂ) : Module.End ℂ V :=
  T - c • LinearMap.id

lemma diff_apply (T : Module.End ℂ V) (c : ℂ) (g : V) :
    diff T c g = T g - c • g := rfl

inductive Away (T : Module.End ℂ V) (x : ℂ) : V → Prop
  | zero : Away T x 0
  | step {c : ℂ} {g : V} : c ≠ x → Away T x (diff T c g) → Away T x g

variable {T : Module.End ℂ V} {x : ℂ} {g h : V}

lemma Away.mapDiff (hg : Away T x g) (d : ℂ) : Away T x (diff T d g) := by
  induction hg with
  | zero => rw [map_zero]; exact .zero
  | @step c g hc _ ih =>
    apply Away.step hc
    rw [show diff T c (diff T d g) = diff T d (diff T c g) by
      simp only [diff_apply, map_sub, map_smul, smul_sub, smul_smul, mul_comm c d]
      abel]
    exact ih

lemma Away.add (hg : Away T x g) (hh : Away T x h) : Away T x (g+h) := by
  induction hg generalizing h with
  | zero => simpa using hh
  | step hc _ ih =>
    apply Away.step hc
    rw [map_add]
    exact ih (hh.mapDiff _)

lemma Away.smul (hg : Away T x g) (d : ℂ) : Away T x (d • g) := by
  induction hg with
  | zero => rw [smul_zero]; exact .zero
  | step hc _ ih => apply Away.step hc; rw [map_smul]; exact ih

lemma Away.eq_zero (hg : Away T x g) (he : T g = x • g) : g = 0 := by
  induction hg with
  | zero => rfl
  | @step c g hc _ ih =>
    have hd : diff T c g = (x-c) • g := by rw [diff_apply, he, sub_smul]
    rw [hd] at ih
    have hh := ih (by rw [map_smul, he, smul_comm])
    exact (smul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hc.symm)

end

variable {p : ℕ}

def dilate (d : ℕ) (g : ℂ → ℂ) (z : ℍ) : ℂ := g (d * (z : ℂ))

lemma pos_mul {z : ℂ} (hz : 0 < z.im) {d : ℕ} (hd : 0 < d) :
    0 < ((d : ℂ) * z).im := by
  simpa using mul_pos (show (0:ℝ) < d by exact_mod_cast hd) hz

def op (hp : p.Prime) (w : ℂ) : Module.End ℂ (ℍ → ℂ) where
  toFun g z := w * g ⟨p * (z : ℂ), pos_mul z.im_pos hp.pos⟩ +
    ∑ j ∈ range p, g ⟨pt 1 p j z, pt_pos one_pos hp.pos j z.im_pos⟩
  map_add' g h := by
    funext z
    simp only [Pi.add_apply, sum_add_distrib, mul_add]
    abel
  map_smul' c g := by
    funext z
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, mul_sum, mul_left_comm w c]

lemma form_step (H : Form χ f a) (hp : p.Prime) {z : ℂ} (hz : 0 < z.im) :
    χ p * f (p*z) + U f p z = (Real.sqrt p : ℂ) * a p * f z := by
  have h := Maass.step χ f a H.eigen hp 0 hz
  simpa [R, Maass.one χ f a H.nonzero H.eigen] using h.symm

lemma form_trans (H : Form χ f a) : Trans f := by
  intro z hz l
  simpa using (H.modular 1 l 0 1 (by ring)).1 (dvd_zero _) z hz

-- A dilation prime to p permutes the residue classes in U.
lemma op_coprime (H : Form χ f a) (hp : p.Prime) (w : ℂ)
    {d : ℕ} (hd : 0 < d) (hc : p.Coprime d) :
    op hp w (dilate d f) = ((Real.sqrt p : ℂ) * a p) • dilate d f +
      (w - χ p) • dilate (p*d) f := by
  funext z
  have h := Maass.shifts (form_trans H) one_pos hp.pos hd one_pos hc z.im_pos
  simp only [range_one, sum_singleton, one_mul, mul_one] at h
  have hU : (∑ j ∈ range p, f (d * pt 1 p j z)) = U f p (d * (z:ℂ)) := by
    simpa [U, pt] using h
  change w * f (d * (p * (z:ℂ))) + (∑ j ∈ range p, f (d * pt 1 p j z)) =
    (Real.sqrt p : ℂ) * a p * f (d * (z:ℂ)) + (w - χ p) * f (↑(p*d) * (z:ℂ))
  rw [hU, ← form_step H hp (pos_mul z.im_pos hd), Nat.cast_mul, mul_assoc,
    mul_left_comm (d:ℂ) (p:ℂ)]
  ring

-- At a level prime U lowers the power of p in a dilation.
lemma op_multiple (H : Form χ f a) (hp : p.Prime) {d : ℕ} (hd : 0 < d) :
    op hp 0 (dilate (p*d) f) = (p:ℂ) • dilate d f := by
  funext z
  have hp' : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hh (j : ℕ) : f (↑(p*d) * pt 1 p j z) = f (d * (z:ℂ)) := by
    rw [show (↑(p*d) : ℂ) * pt 1 p j z = d * (z:ℂ) + ↑(d*j) by
      unfold pt
      push_cast
      field_simp]
    exact form_trans H _ (pos_mul z.im_pos hd) _
  change 0 * _ + (∑ j ∈ range p, f (↑(p*d) * pt 1 p j z)) = (p:ℂ) * f (d * (z:ℂ))
  simp only [zero_mul, zero_add, hh, sum_const, card_range, nsmul_eq_mul]

def BoundedRoots (p : ℕ) (w t : ℂ) : Prop :=
  ∀ u v : ℂ, u + v = t → u * v = w →
    ‖u‖ ≤ (p:ℝ)^(7/64:ℝ) ∧ ‖v‖ ≤ (p:ℝ)^(7/64:ℝ)

lemma zero_det {t : ℂ} (ht : ‖t‖ ≤ (p:ℝ)^(7/64:ℝ)) : BoundedRoots p 0 t := by
  intro u v hs hm
  have hz : ‖(0:ℂ)‖ ≤ (p:ℝ)^(7/64:ℝ) := by rw [norm_zero]; positivity
  rcases mul_eq_zero.mp hm with rfl | rfl
  · rw [zero_add] at hs
    exact ⟨hz, hs.symm ▸ ht⟩
  · rw [add_zero] at hs
    exact ⟨hs.symm ▸ ht, hz⟩

lemma at_level (hp : p.Prime) (hd : p ∣ N) : χ p = 0 := by
  apply χ.map_nonunit
  rw [ZMod.isUnit_iff_coprime, hp.coprime_iff_not_dvd]
  exact not_not.mpr hd

lemma root_ne (hp : p.Prime) {u x : ℂ}
    (hu : ‖u‖ ≤ (p:ℝ)^(7/64:ℝ)) (hx : ¬ BoundedRoots p 0 x) :
    (Real.sqrt p : ℂ) * u ≠ (Real.sqrt p : ℂ) * x := by
  have hr : (Real.sqrt p : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos (by exact_mod_cast hp.pos)).ne'
  intro h
  exact hx (zero_det ((mul_left_cancel₀ hr h : u = x) ▸ hu))

-- On a coprime dilation the two stabilization factors kill the vector.
-- The second root may already be zero at the lower level.
lemma stabilization (H : Form χ f a) (hp : p.Prime) {d : ℕ} (hd : 0 < d)
    (hc : p.Coprime d) {u v : ℂ} (hs : u + v = a p) (hm : u*v = χ p) :
    diff (op hp 0) ((Real.sqrt p : ℂ) * v)
      (diff (op hp 0) ((Real.sqrt p : ℂ) * u) (dilate d f)) = 0 := by
  have hsquare : (Real.sqrt p : ℂ)^2 = p := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast]
  rw [diff_apply, diff_apply, op_coprime H hp 0 hd hc, map_sub, map_add, map_smul,
    map_smul, map_smul, op_coprime H hp 0 hd hc, op_multiple H hp hd, ← hs, ← hm]
  funext z
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  linear_combination u * v * dilate d f z * hsquare

lemma old_U (H : Form χ f a) (hp : p.Prime)
    (hb : BoundedRoots p (χ p) (a p)) {x : ℂ} (hx : ¬ BoundedRoots p 0 x)
    {d : ℕ} (hd : 0 < d) :
    Away (op hp 0) ((Real.sqrt p : ℂ) * x) (dilate d f) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases hpd : p ∣ d
    · obtain ⟨m,rfl⟩ := hpd
      have hm : 0 < m := Nat.pos_of_mul_pos_left hd
      have hzero : (0:ℂ) ≠ (Real.sqrt p : ℂ) * x := by
        simpa using root_ne hp (u := 0) (by rw [norm_zero]; positivity) hx
      apply Away.step hzero
      rw [diff_apply, op_multiple H hp hm, zero_smul, sub_zero]
      exact (ih m (by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hm) hm).smul _
    · obtain ⟨u,v,hs,hm⟩ := Maass.split (a p) (χ p)
      obtain ⟨hu,hv⟩ := hb u v hs hm
      apply Away.step (root_ne hp hu hx)
      apply Away.step (root_ne hp hv hx)
      rw [stabilization H hp hd (hp.coprime_iff_not_dvd.mpr hpd) hs hm]
      exact .zero

-- At a fixed prime only compatibility of the two character values is needed
-- away from the higher level. Work with restrictions to the upper half plane.
def lowerSpace (N p : ℕ) (w : ℂ) : Submodule ℂ (ℍ → ℂ) :=
  Submodule.span ℂ {g | ∃ (M : ℕ) (ψ : DirichletCharacter ℂ M)
      (F : ℂ → ℂ) (b : ℕ → ℂ) (d : ℕ),
    M < N ∧ M*d ∣ N ∧ (¬ p ∣ N → w = ψ p) ∧ Form ψ F b ∧ g = dilate d F}

lemma from_lower (H : Form χ f a) (hp : p.Prime)
    (ih : ∀ {M : ℕ} {ψ : DirichletCharacter ℂ M} {F : ℂ → ℂ} {b : ℕ → ℂ},
      M < N → Form ψ F b → BoundedRoots p (ψ p) (b p))
    (hold : dilate 1 f ∈ lowerSpace N p (χ p)) : BoundedRoots p (χ p) (a p) := by
  by_contra hx
  let r : ℂ := Real.sqrt p
  have ha : Away (op hp (χ p)) (r * a p) (dilate 1 f) := by
    unfold lowerSpace at hold
    generalize dilate 1 f = G at hold ⊢
    induction hold using Submodule.span_induction with
    | zero => exact .zero
    | add g h _ _ hg hh => exact hg.add hh
    | smul c g _ hg => exact hg.smul c
    | mem g hg =>
      obtain ⟨M,ψ,F,b,d,hM,hdiv,hchar,hF,rfl⟩ := hg
      have hdN : d ∣ N := dvd_trans (dvd_mul_left d M) hdiv
      have hd := Nat.pos_of_dvd_of_pos hdN H.level
      have hb := ih hM hF
      by_cases hpd : p ∣ N
      · rw [at_level hp hpd] at hx ⊢
        exact old_U hF hp hb hx hd
      · have hc := hp.coprime_iff_not_dvd.mpr (fun h => hpd (dvd_trans h hdN))
        rw [hchar hpd] at hx ⊢
        have hr : r ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos (by exact_mod_cast hp.pos)).ne'
        have hne : r * b p ≠ r * a p := fun he => hx ((mul_left_cancel₀ hr he : b p = a p) ▸ hb)
        apply Away.step hne
        rw [diff_apply, op_coprime hF hp _ hd hc, sub_self, zero_smul, add_zero]
        change Away _ _ ((r * b p) • dilate d F - (r * b p) • dilate d F)
        rw [sub_self]
        exact .zero
  have hz := ha.eq_zero (by
    rw [op_coprime H hp _ one_pos (Nat.coprime_one_right p), sub_self, zero_smul, add_zero])
  obtain ⟨z,hz',hn⟩ := H.nonzero
  exact hn (by simpa [dilate] using congrFun hz (⟨z,hz'⟩ : ℍ))

end Oldspace

-- The recurrence isolates each root without dividing by the discriminant.
-- This also covers repeated roots and either ordering of a zero root.
lemma Form.root_le_of_growth (H : Form χ f a) {p : ℕ} (hp : p.Prime)
    {u v : ℂ} (hs : u+v = a p) (hm : u*v = χ p)
    {C R : ℝ} (hR : 0 < R) (hg : ∀ n : ℕ, ‖a (p^n)‖ ≤ C * R^n) :
    ‖u‖ ≤ R := by
  obtain ⟨h1,_,hrec,_⟩ := Maass.localData N χ f a H.level H.nonzero H.smooth H.laplace
    H.modular H.eigen
  have step (n : ℕ) : u^(n+1) = a (p^(n+1)) - v*a (p^n) := by
    induction n with
    | zero => simp [h1, ← hs]
    | succ n ih =>
      rw [pow_succ u (n+1), hrec p n hp, ← hm, ← hs]
      linear_combination u * ih
  by_contra! hu
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((C*R + ‖v‖*C) / ‖u‖)
    ((one_lt_div hR).mpr hu)
  rw [div_pow, div_lt_div_iff₀ (hR.trans hu) (pow_pos hR _)] at hn
  refine hn.not_ge ?_
  calc
    ‖u‖^n * ‖u‖ = ‖u^(n+1)‖ := by rw [norm_pow, pow_succ]
    _ ≤ ‖a (p^(n+1))‖ + ‖v‖ * ‖a (p^n)‖ := by
      rw [step, ← norm_mul]
      exact norm_sub_le _ _
    _ ≤ C * R^(n+1) + ‖v‖ * (C * R^n) := by
      exact add_le_add (hg _) (mul_le_mul_of_nonneg_left (hg _) (norm_nonneg _))
    _ = (C*R + ‖v‖*C) * R^n := by ring

-- The unconditional pointwise consequence of the Fourier second moment.
lemma Form.root_le_sqrt (H : Form χ f a) {p : ℕ} (hp : p.Prime)
    {u v : ℂ} (hs : u+v = a p) (hm : u*v = χ p) :
    ‖u‖ ≤ Real.sqrt p := by
  obtain ⟨K,hK,hb⟩ := MaassMode.second H.level H.nonzero H.smooth.continuousOn H.modular H.eigen
  apply H.root_le_of_growth hp hs hm (C := Real.sqrt K)
    (Real.sqrt_pos.mpr (by exact_mod_cast hp.pos))
  intro n
  have h := hb (↑(p^n) : ℝ) (by positivity) {p^n} (by
    intro k hk
    rw [mem_singleton.mp hk]
    exact ⟨pow_pos hp.pos _, le_rfl⟩)
  rw [sum_singleton, Nat.cast_pow] at h
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hK.le, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast_mul (by positivity : (0:ℝ) ≤ p), mul_comm (n:ℝ),
    Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ p)]
    using Real.sqrt_le_sqrt h

namespace Oldspace
open Maass

variable {p M : ℕ}

-- Removing a power of p already present in the smaller modulus does not
-- change the values at nonunits either.
lemma character_descent (hN : N = p*M) (hpM : p ∣ M) (hc : χ.FactorsThrough M)
    (n : ℤ) : χ n = hc.χ₀ n := by
  by_cases hn : IsCoprime n (M:ℤ)
  · have hn' : IsCoprime n (N:ℤ) := by
      rw [hN, Nat.cast_mul]
      exact (hn.of_isCoprime_of_dvd_right (by exact_mod_cast hpM : (p:ℤ) ∣ M)).mul_right hn
    exact (congrArg (fun ψ : DirichletCharacter ℂ N => ψ n) hc.eq_changeLevel).trans
      (DirichletCharacter.changeLevel_eq_cast_of_dvd' _ _ hn')
  · have hn' : ¬ IsCoprime n (N:ℤ) := fun h =>
      hn (h.of_isCoprime_of_dvd_right (by exact_mod_cast hc.dvd : (M:ℤ) ∣ N))
    exact ((χ.apply_eq_zero_iff n).mpr hn').trans ((hc.χ₀.apply_eq_zero_iff n).mpr hn).symm

lemma moebius_pos {u v w d : ℤ} (hdet : u*d-v*w=1) {z : ℂ} (hz : 0 < z.im) :
    0 < (((u:ℂ)*z+v)/(w*z+d)).im := by
  have he : (u:ℝ)*d-v*w = 1 := by exact_mod_cast hdet
  have hnum : ((u:ℂ)*z+v).im * (w*z+d).re - ((u:ℂ)*z+v).re * (w*z+d).im = z.im := by
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.intCast_re, Complex.intCast_im]
    linear_combination z.im * he
  have hd : (w:ℂ)*z+d ≠ 0 := by
    intro h
    rw [h] at hnum
    simp at hnum
    exact hz.ne hnum
  rw [Complex.div_im, ← sub_div, hnum]
  exact div_pos hz (Complex.normSq_pos.mpr hd)

lemma residue_permutation (hp : p.Prime) {u v w d : ℤ} (hdet : u*d-v*w=1)
    (hw : (p:ℤ) ∣ w) :
    ∃ k : ℕ → ℕ, Set.MapsTo k ↑(range p) ↑(range p) ∧ Set.InjOn k ↑(range p) ∧
      ∀ j : ℕ, (p:ℤ) ∣ v + j*d - (u+j*w)*k j := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have hw' := (ZMod.intCast_zmod_eq_zero_iff_dvd w p).mpr hw
  have hud : (u:ZMod p)*d = 1 := by
    simpa [hw'] using congrArg (fun i : ℤ => (i:ZMod p)) hdet
  let k := fun j : ℕ => ((d:ZMod p) * (v + j*d)).val
  have hk (j : ℕ) : (k j:ZMod p) = (d:ZMod p) * (v + j*d) := ZMod.natCast_zmod_val _
  refine ⟨k, fun j _ => mem_range.mpr (ZMod.val_lt _), ?_, ?_⟩
  · intro i hi j hj hij
    have h := congrArg (fun n : ℕ => (n:ZMod p)) hij
    change (k i:ZMod p) = (k j:ZMod p) at h
    have cancel (a b : ZMod p) (hab : (d:ZMod p)*a = d*b) : a = b := by
      simpa only [← mul_assoc, hud, one_mul] using congrArg ((u:ZMod p) * ·) hab
    rw [hk, hk] at h
    have h' := add_left_cancel (cancel _ _ h)
    rw [mul_comm _ (d:ZMod p), mul_comm (j:ZMod p)] at h'
    exact ((ZMod.natCast_eq_natCast_iff i j p).mp (cancel _ _ h')).eq_of_lt_of_lt
      (mem_range.mp hi) (mem_range.mp hj)
  · intro j
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hw', mul_zero, add_zero, hk, ← mul_assoc, hud, one_mul, sub_self]

set_option maxHeartbeats 800000 in
lemma U_transform (H : Form χ f a) (hp : p.Prime) (hN : N = p*M)
    (hpM : p ∣ M) (hc : χ.FactorsThrough M) {u v w d : ℤ} (hdet : u*d-v*w=1)
    (hw : (M:ℤ) ∣ w) {z : ℂ} (hz : 0 < z.im) :
    U f p ((u*z+v)/(w*z+d)) = hc.χ₀ d * U f p z := by
  obtain ⟨k,hk,hi,hdiv⟩ := residue_permutation hp hdet
    (dvd_trans (by exact_mod_cast hpM : (p:ℤ) ∣ M) hw)
  unfold U
  rw [mul_sum]
  refine Maass.collapse _ _ k hk hi rfl _ _ ?_
  intro j _
  obtain ⟨b,hb⟩ := hdiv j
  have hdet' : (u+j*w)*(d-w*k j)-b*(p*w)=1 := by
    linear_combination hdet + w * hb
  have hdvd : (N:ℤ) ∣ p*w := by rw [hN, Nat.cast_mul]; exact mul_dvd_mul_left _ hw
  have h := (H.modular _ _ _ _ hdet').1 hdvd _ (pt_pos one_pos hp.pos (k j) hz)
  have hchi : χ ((d-w*k j : ℤ) : ZMod N) = hc.χ₀ d := by
    rw [character_descent hN hpM hc, Int.cast_sub, Int.cast_mul,
      (ZMod.intCast_zmod_eq_zero_iff_dvd w M).mpr hw, zero_mul, sub_zero]
  rw [hchi] at h
  refine Eq.trans (congrArg f ?_) h
  have hp' : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hd : (w:ℂ)*z+d ≠ 0 := by
    intro h0
    have hpos := moebius_pos hdet hz
    rw [h0, div_zero, Complex.zero_im] at hpos
    exact lt_irrefl _ hpos
  have hb' : (v:ℂ)+j*d-(u+j*w)*k j = p*b := by exact_mod_cast hb
  unfold pt
  push_cast
  rw [show (p:ℂ)*w*(1*z/p+k j/p)+(d-w*k j) = w*z+d by field_simp; ring]
  rw [one_mul, div_right_comm, div_add' _ _ _ hd, div_left_inj₀ hd]
  field_simp
  linear_combination hb'

lemma descend (H : Form χ f a) (hp : p.Prime) (hN : N = p*M)
    (hpM : p ∣ M) (hc : χ.FactorsThrough M) (ha : a p ≠ 0) : Form hc.χ₀ f a := by
  have hM : 0 < M := Nat.pos_of_mul_pos_left (hN ▸ H.level : 0 < p*M)
  refine ⟨hM, H.nonzero, H.smooth, H.laplace, ?_, ?_⟩
  · intro u v w d hdet
    refine ⟨?_, (H.modular u v w d hdet).2⟩
    intro hw z hz
    have he (y : ℂ) (hy : 0 < y.im) :
        Maass.U f p y = (Real.sqrt p : ℂ) * a p * f y := by
      simpa only [at_level (χ := χ) hp (hN.symm ▸ dvd_mul_right p M), zero_mul, zero_add]
        using form_step H hp hy
    have ht := U_transform H hp hN hpM hc hdet hw hz
    rw [he _ (moebius_pos hdet hz), he z hz, mul_left_comm (hc.χ₀ _)] at ht
    exact mul_left_cancel₀ (mul_ne_zero (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos_of_pos (by exact_mod_cast hp.pos)).ne') ha) ht
  · have hχ (n : ℕ) : χ n = hc.χ₀ n := by
      simpa only [Int.cast_natCast] using character_descent hN hpM hc n
    intro n hn z hz
    rw [H.eigen n hn z hz]
    simp_rw [hχ]

-- Thus a vector outside the lower-level span must have zero U eigenvalue
-- whenever one can remove a repeated prime from the level and the character.
lemma zero_of_descent (H : Form χ f a) (hp : p.Prime) (hN : N = p*M)
    (hpM : p ∣ M) (hc : χ.FactorsThrough M)
    (hne : dilate 1 f ∉ lowerSpace N p (χ p)) : a p = 0 := by
  by_contra ha
  have hl := descend H hp hN hpM hc ha
  have hlt : M < N := by rw [hN]; simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hl.level
  have hpd : p ∣ N := by rw [hN]; exact dvd_mul_right _ _
  exact hne (Submodule.subset_span ⟨M, hc.χ₀, f, a, 1, hlt, by simpa using hc.dvd,
    fun h => (h hpd).elim, hl, rfl⟩)

end Oldspace

open Oldspace in
theorem root_of_nonold
    (hnew : ∀ {N : ℕ} {χ : DirichletCharacter ℂ N} {f : ℂ → ℂ} {a : ℕ → ℂ},
      Form χ f a → ∀ p : ℕ, p.Prime → dilate 1 f ∉ lowerSpace N p (χ p) →
      (∀ M : ℕ, N = p*M → p ∣ M → ¬ χ.FactorsThrough M) →
      ∀ u v : ℂ, u+v = a p → u*v = χ p → 1 < ‖u‖ →
        ‖u‖ ≤ Real.sqrt p → ‖u‖ ≤ (p:ℝ)^(7/64:ℝ)) :
    RootInput := by
  unfold RootInput
  intro N χ f a H p hp
  induction N using Nat.strong_induction_on generalizing f a with
  | ind N ih =>
    by_cases hold : dilate 1 f ∈ lowerSpace N p (χ p)
    · exact from_lower H hp (fun {M} {_} {_} {_} hM hF => ih M hM hF) hold
    by_cases hdesc : ∃ M : ℕ, N = p*M ∧ p ∣ M ∧ χ.FactorsThrough M
    · obtain ⟨M,hN,hpM,hc⟩ := hdesc
      have hpd : p ∣ N := by rw [hN]; exact dvd_mul_right _ _
      rw [zero_of_descent H hp hN hpM hc hold, at_level (χ := χ) hp hpd]
      exact zero_det (by rw [norm_zero]; positivity)
    push Not at hdesc
    have hb (u v : ℂ) (hs : u+v = a p) (hm : u*v = χ p) : ‖u‖ ≤ (p:ℝ)^(7/64:ℝ) := by
      rcases le_or_gt ‖u‖ 1 with h | h
      · exact h.trans (Real.one_le_rpow (by exact_mod_cast hp.one_lt.le) (by norm_num))
      exact hnew H p hp hold hdesc u v hs hm h (H.root_le_sqrt hp hs hm)
    intro u v hs hm
    exact ⟨hb u v hs hm, hb v u ((add_comm v u).trans hs) ((mul_comm v u).trans hm)⟩

theorem Form.localBounds (H : Form χ f a) (roots : RootInput) : LocalBounds a := by
  obtain ⟨h1,hm,_,α,β,h⟩ := Maass.localData N χ f a H.level H.nonzero H.smooth H.laplace
    H.modular H.eigen
  refine ⟨h1, hm, ?_⟩
  exact Conjectures.Goldbach.Ms01SatakeDivisorEnvelopeAndSatoTateCmMeans.1 a α β
    (7/64) (by norm_num) h1 hm
    (fun p hp => roots H p hp _ _ (h p hp).1 (h p hp).2.1)
    (fun p r hp _ => (h p hp).2.2 r)

end
end MaassReduction
