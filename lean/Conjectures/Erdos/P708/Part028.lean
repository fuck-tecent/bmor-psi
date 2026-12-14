import Conjectures.Erdos.P708.Part027

-- John Tripodo, Apache-2.0. Modified for P708; see P708.lean.

-- EPLong.lean
section
namespace Erdos708.Elementary
open Finset Erdos708.Double.Problem Erdos708.ProductClock Erdos708.ProductClock.Recip
open scoped Classical
noncomputable section
variable {p n N : ℕ} {x y : ℝ} {L : ℝ → ℝ} {E : ℕ → ℝ}
theorem lost (hp : 3 ≤ p) (N : ℕ) : pc N ≤ (largePrimes p N).card + ((p:ℝ)-1) := by
  have hs : below N ⊆ largePrimes p N ∪ Icc 2 p := by
    intro q hq
    obtain ⟨hq,hm⟩ := (mem_below (by positivity)).mp hq
    have hN : q ≤ N := by exact_mod_cast hm
    rcases le_or_gt q p with h|h
    · exact mem_union_right _ (mem_Icc.mpr ⟨hq.two_le,h⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hq.pos,hN⟩,hq,h⟩)
  have hc := (card_le_card hs).trans (card_union_le _ _)
  rw [Nat.card_Icc,show p+1-2=p-1 by omega] at hc
  have h := Nat.cast_le (α:=ℝ) |>.mpr hc
  rw [Nat.cast_add,Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one] at h
  exact h
theorem loss (D : LogRules L) (hx : 3 ≤ x) (hy : x^3 ≤ y) :
    L y * (x-1) ≤ 27/100*y := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy
  have hm : 0 ≤ x-1 := by linarith
  have h1 := D.tangent (x:=3) (by norm_num) hx0
  have hbase : 3*L x*(x-1) ≤ 27/100*x^3 := by
    have h : 3*L x ≤ x + 3/10 := by linarith [D.three]
    linarith only [mul_le_mul_of_nonneg_right h hm,sq_nonneg (x-3),
      pow_nonneg (sub_nonneg.mpr hx) 3,hx]
  have h := D.tangent (show 0 < x^3 by positivity) hy0
  rw [D.cube hx0] at h
  have hdiff : (y/x^3-1)*(x-1) ≤ 27/100*(y-x^3) := by
    have hx2 : 1 ≤ 27/100*x^2 := by nlinarith
    calc
      _ ≤ (y/x^3-1)*x := mul_le_mul_of_nonneg_left (by linarith)
        (sub_nonneg.mpr ((one_le_div (by positivity)).mpr hy))
      _ = (y-x^3)/x^2 := by field_simp
      _ ≤ _ := by
        rw [div_le_iff₀ (by positivity : 0 < x^2)]
        nlinarith [mul_le_mul_of_nonneg_left hx2 (sub_nonneg.mpr hy)]
  linarith only [hbase,hdiff,mul_le_mul_of_nonneg_right h hm]
theorem Counts.long (H : Counts L E) (D : LogRules L) (hp : 3 ≤ p) (hw : p^3 ≤ N) :
    63/100 ≤ L N * ((largePrimes p N).card/(N:ℝ)) := by
  have hp' : (3:ℝ) ≤ p := by exact_mod_cast hp
  have hw' : (p:ℝ)^3 ≤ N := by exact_mod_cast hw
  have hN : (27:ℝ) ≤ N := by
    have hc : (3:ℝ)^3 ≤ (p:ℝ)^3 := by gcongr
    linarith
  have hL := D.pos (N:ℝ) (by linarith)
  have h0 : 0 < (N:ℝ) := by linarith
  rw [← mul_div_assoc,le_div_iff₀ h0]
  have hh := mul_le_mul_of_nonneg_right (lost hp N) hL.le
  have hpi := H.lower N (by exact_mod_cast hN)
  linarith only [hpi,loss D hp' hw',hh]
end
end Erdos708.Elementary
end

-- VEnvelope.lean
section
namespace Erdos708.ProductClock.Recip
open Finset Erdos708.Double.Problem
open scoped Classical
noncomputable section
variable {p n N : ℕ} {a b x y κ : ℝ} {L : ℝ → ℝ}
structure SmallProducts (κ : ℝ) (L : ℝ → ℝ) : Prop where
  hi : ∀ p : ℕ, p.Prime → 41 ≤ p → p ≤ 600 → density p / κ * L p ≤ 1
  lo : ∀ p : ℕ, p.Prime → 41 ≤ p → p ≤ 600 →
    1 - 1/(L p)^2 ≤ density p / κ * L p
  last : 1 - 1/(2*(L 599)^2) ≤ density 599 / κ * L 599
structure Marks (L : ℝ → ℝ) : Prop where
  l41 : 3 ≤ L 41
  l599 : 6 ≤ L 599
  l300 : L 300 ≤ 57/10 + 1/100
  l600 : L 600 ≤ 32/5
  l30000 : 103/10 ≤ L 30000 ∧ L 30000 ≤ 11
theorem after_prime (n : ℕ) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ density n = density (p-1) := by
  have h : ∃ p : ℕ, n+1 ≤ p ∧ p.Prime := Nat.exists_infinite_primes (n+1)
  let p := Nat.find h
  have hh : n+1 ≤ p ∧ p.Prime := Nat.find_spec h
  refine ⟨p,hh.2,hh.1,?_⟩
  have he : ∀ m : ℕ, n ≤ m → m < p → density n = density m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => intro; rfl
    | succ m hm ih =>
      intro hl
      have hn : ¬ (m+1).Prime := fun hp ↦ Nat.find_min h hl ⟨by omega,hp⟩
      rw [density,ite_eq_right hn]
      exact ih (by omega)
  exact he _ (by omega) (by omega)
theorem mass_identity (D : LogRules L) (hk : 0 < κ) (hx : 0 < x) (n : ℕ) :
    mass L n = L x - L κ - L (density n / κ * x) := by
  rw [D.mul (div_pos (density_pos n) hk) hx,D.div (density_pos n) hk,mass]
  ring
theorem mass_min (D : LogRules L) (hk : 0 < κ) (hx : 0 < x)
    (hu : density n / κ * x ≤ 1 + a) : L x - L κ - a ≤ mass L n := by
  have h := D.tangent (x:=1) (by norm_num) (mul_pos (div_pos (density_pos n) hk) hx)
  rw [one D,div_one] at h
  rw [mass_identity D hk hx]
  linarith only [h,hu]
theorem mass_max (D : LogRules L) (hk : 0 < κ) (hx : 0 < x)
    (hu : 1-a ≤ density n / κ * x) (ha : a < 1) :
    mass L n ≤ L x - L κ + (1/(1-a)-1) := by
  have h := D.tangent (mul_pos (div_pos (density_pos n) hk) hx) (y:=1) (by norm_num)
  rw [one D] at h
  have hl := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1) (sub_pos.mpr ha) hu
  rw [mass_identity D hk hx]
  linarith only [h,hl]
theorem clock_hi (D : LogRules L) (E : Compact.Estimates κ L)
    (hn : 600 ≤ n) : density n / κ * L n ≤ 1 + 1/(2*(L n)^2) := by
  obtain ⟨p,hp,hl,he⟩ := after_prime n
  have hn1 : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hL := D.mono (show 0 < (n:ℝ) by linarith) (show (n:ℝ) ≤ p by exact_mod_cast hl.le)
  have hx := D.pos _ hn1
  have hk := E.pos
  have hv := density_pos (p-1)
  rw [he]
  exact (mul_le_mul_of_nonneg_left hL (by positivity)).trans
    ((E.upper _ (by omega) hp).trans (by gcongr))
end
end Erdos708.ProductClock.Recip
end

-- VRate.lean
section
namespace Erdos708.ProductClock.Recip
open Finset Erdos708.Double.Problem
open scoped Classical
noncomputable section
variable {p n N : ℕ} {a b x y κ : ℝ} {L : ℝ → ℝ}
def lower (L : ℝ → ℝ) (κ x : ℝ) := L x - L κ - 1/(2*x^2)
def upper (L : ℝ → ℝ) (κ x : ℝ) := L x - L κ + 51/100/x^2
theorem sq_diff (hx : 0 < x) (hxy : x ≤ y) :
    1/x^2 - 1/y^2 ≤ (y-x)/y * (2/x^2) := by
  have hy : 0 < y := hx.trans_le hxy
  field_simp
  nlinarith [sq_nonneg (y-x)]
theorem upper_speed (D : LogRules L) (hx : 6 ≤ x) (hxy : x ≤ y) :
    97/100 * ((y-x)/y) ≤ upper L κ y - upper L κ x := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := hx0.trans_le hxy
  have hd : 2/x^2 ≤ 1/18 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have hs := (sq_diff hx0 hxy).trans
    (mul_le_mul_of_nonneg_left hd (div_nonneg (sub_nonneg.mpr hxy) hy0.le))
  unfold upper
  rw [div_right_comm (51:ℝ) 100 (y^2),div_right_comm (51:ℝ) 100 (x^2),
    show 51/y^2 = 51*(1/y^2) by ring,show 51/x^2 = 51*(1/x^2) by ring]
  linarith only [hs,(contrast D hx0 hy0).1,div_nonneg (sub_nonneg.mpr hxy) hy0.le]
theorem lower_speed (D : LogRules L) (hx : 10 ≤ x) (hxy : x ≤ y) :
    lower L κ y - lower L κ x ≤ 101/100*((y-x)/x) := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := hx0.trans_le hxy
  have hd : 2/x^2 ≤ 1/50 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have hs := (sq_diff hx0 hxy).trans
    (mul_le_mul (div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) hx0 hxy) hd
      (by positivity) (div_nonneg (sub_nonneg.mpr hxy) hx0.le))
  unfold lower
  rw [show 1/(2*y^2) = (1/y^2)/2 by ring,show 1/(2*x^2) = (1/x^2)/2 by ring]
  linarith only [hs,(contrast D hx0 hy0).2]
theorem lower_rate (D : LogRules L) (hx : 103/10 ≤ x) (hxy : x ≤ y) (ha : 30000 ≤ a)
    (h : y-x ≤ 1/a) :
    (a+1)*(lower L κ y - lower L κ x) ≤ 112/100*((a+1)/y-a/x) := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := hx0.trans_le hxy
  have ha0 : 0 < a := by linarith
  have h1 : (a+1)*(y-x) ≤ 10001/10000 := by
    apply (mul_le_mul_of_nonneg_left h (show 0 ≤ a+1 by linarith)).trans
    rw [← mul_div_assoc,div_le_iff₀ ha0]
    linarith
  have h2 : ((a+1)/y-a/x)*x ≥ 1-10001/10000/(103/10) := by
    have he : ((a+1)/y-a/x)*x = 1-(a+1)*(y-x)/y := by field_simp; ring
    rw [he]
    exact sub_le_sub le_rfl (div_le_div₀ (by norm_num) h1 (by norm_num) (hx.trans hxy))
  apply (mul_le_mul_of_nonneg_left (lower_speed (κ:=κ) D (by linarith) hxy)
    (show 0 ≤ a+1 by linarith)).trans
  apply le_of_mul_le_mul_right _ hx0
  rw [mul_assoc, mul_assoc,div_mul_cancel₀ _ hx0.ne',mul_assoc]
  linarith only [h1,h2]
theorem upper_rate (D : LogRules L) (hx : 103/10 ≤ x) (hxy : x ≤ y) (ha : 30000 ≤ a)
    (h : 1/(a+1) ≤ y-x) :
    95/100*((a+1)/y-a/x) ≤ a*(upper L κ y - upper L κ x) := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := hx0.trans_le hxy
  have ha0 : 0 < a := by linarith
  have h1 : 99/100 ≤ a*(y-x) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left h ha0.le)
    rw [← mul_div_assoc,le_div_iff₀ (by positivity : 0 < a+1)]
    linarith
  have h2 : (a+1)/y-a/x ≤ 1/y := by
    have := div_le_div_of_nonneg_left ha0.le hx0 hxy
    rw [add_div]
    linarith
  apply (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 95/100)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (upper_speed (κ:=κ) D (by linarith) hxy) ha0.le)
  apply le_of_mul_le_mul_right _ hy0
  rw [mul_assoc,mul_assoc,mul_assoc,div_mul_cancel₀ _ hy0.ne',div_mul_cancel₀ _ hy0.ne']
  linarith only [h1]
end
end Erdos708.ProductClock.Recip
end

-- VLevels.lean
section
namespace Erdos708.ProductClock.Recip
open Finset Erdos708.Double.Problem
open scoped Classical
noncomputable section
variable {p n N : ℕ} {a b x y κ : ℝ} {L : ℝ → ℝ}
theorem expand_err {a : ℝ} (ha : 6 ≤ a) :
    1/(1-1/(2*a^2))-1 ≤ 51/100/a^2 := by
  have ha0 : 0 < a := by linarith
  have hh : 1/(2*a^2) ≤ 1/72 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have hd : 0 < 1-1/(2*a^2) := by linarith
  rw [sub_le_iff_le_add,div_le_iff₀ hd]
  field_simp
  nlinarith
theorem extend_upper (D : LogRules L) (hx : 6 ≤ x) (hxy : x ≤ y) :
    upper L κ x ≤ upper L κ y :=
  sub_nonneg.mp (le_trans (mul_nonneg (by norm_num)
    (div_nonneg (sub_nonneg.mpr hxy) (by linarith : 0 ≤ y))) (upper_speed D hx hxy))
theorem upper_at (D : LogRules L) (E : Compact.Estimates κ L) (M : Marks L)
    (S : SmallProducts κ L) (hn : 599 ≤ n) : mass L n ≤ upper L κ (L n) := by
  have hh : ∀ r : ℕ, 599 ≤ r → 1-1/(2*(L r)^2) ≤ density r / κ * L r →
      mass L r ≤ upper L κ (L r) := by
    intro r hr h
    have hr6 := M.l599.trans (D.mono (by norm_num)
      (show (599:ℝ) ≤ r by exact_mod_cast hr))
    have hr0 : 0 < L r := by linarith
    have hl : 1/(2*(L r)^2) < 1 := (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
    exact (mass_max D E.pos hr0 h hl).trans (add_le_add_right (expand_err hr6) _)
  induction n, hn using Nat.le_induction with
  | base =>
    apply hh _ le_rfl
    norm_num only [Nat.cast_ofNat]
    exact S.last
  | succ n hn ih =>
    by_cases hp : (n+1).Prime
    · have h : 600 < n+1 := by
        have : n+1 ≠ 600 := by
          intro he
          have h2 : 2 ∣ n+1 := by omega
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2
          omega
        omega
      exact hh _ (by omega) (E.lower _ h hp)
    have he : mass L (n+1) = mass L n := by rw [mass,density,ite_eq_right hp,mass]
    rw [he]
    exact ih.trans (extend_upper D
      (M.l599.trans (D.mono (by norm_num) (by exact_mod_cast hn)))
      (D.mono (by exact_mod_cast (show 0 < n by omega)) (by simp)))
theorem upper_real (D : LogRules L) (E : Compact.Estimates κ L) (M : Marks L)
    (S : SmallProducts κ L) (hy : 599 ≤ y) : mass L ⌊y⌋₊ ≤ upper L κ (L y) := by
  have h : 599 ≤ ⌊y⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by simpa using hy)
  have hb : (599:ℝ) ≤ ⌊y⌋₊ := by exact_mod_cast h
  exact (upper_at D E M S h).trans (extend_upper D
    (M.l599.trans (D.mono (by norm_num) hb))
    (D.mono (by linarith) (Nat.floor_le (by linarith))))
theorem lower_at (D : LogRules L) (E : Compact.Estimates κ L)
    (hn : 600 ≤ n) : lower L κ (L n) ≤ mass L n :=
  mass_min D E.pos (D.pos _ (by exact_mod_cast (show 1 < n by omega))) (clock_hi D E hn)
end
end Erdos708.ProductClock.Recip
end

-- VPi.lean
section
namespace Erdos708.ProductClock.Recip
open Finset Erdos708.Double.Problem
open scoped Classical
noncomputable section
variable {p n N : ℕ} {a b x y κ : ℝ} {L : ℝ → ℝ}
def strong (L : ℝ → ℝ) (κ : ℝ) (n : ℕ) :=
  pc n ≤ 112/100*((n:ℝ)/L n) + n*(mass L n - lower L κ (L n)) ∧
  95/100*((n:ℝ)/L n) + ((n:ℝ)-1)*(mass L n - upper L κ (L n)) ≤ pc n
theorem start (D : LogRules L) (E : Compact.Estimates κ L)
    (M : Marks L) (S : SmallProducts κ L) (C : SmallCounts L) : strong L κ 30000 := by
  have hl := lower_at D E (n:=30000) (by decide)
  have hu := upper_at D E M S (n:=30000) (by decide)
  have hc := C.low 30000 (by decide) le_rfl
  have hb := C.start
  have hv := M.l30000.1
  have hv0 : 0 < L 30000 := by linarith
  unfold strong
  norm_num only [Nat.cast_ofNat] at hl hu hc ⊢
  have h1 : pc 30000 ≤ 112/100*(30000/L 30000) := by
    rw [←mul_div_assoc,le_div_iff₀ hv0]
    exact hb
  have h2 : 30000/L 30000 ≤ pc 30000 := (div_le_iff₀ hv0).mpr hc
  exact ⟨by linarith only [h1,hl],by linarith only [h2,hu,show 0 ≤ (30000:ℝ)/L 30000 by positivity]⟩
theorem advance (D : LogRules L) (E : Compact.Estimates κ L)
    (M : Marks L) (S : SmallProducts κ L) (hn : 30000 ≤ n)
    (ih : strong L κ n) : strong L κ (n+1) := by
  have hl := lower_at D E (show 600 ≤ n by omega)
  have hu := upper_at D E M S (show 599 ≤ n by omega)
  have ha : (30000:ℝ) ≤ n := by exact_mod_cast hn
  have hx := M.l30000.1.trans (D.mono (by norm_num) ha)
  have hn0 : 0 < (n:ℝ) := by linarith
  have hy := D.mono hn0 (show (n:ℝ) ≤ n+1 by linarith)
  obtain ⟨h1,h2⟩ := contrast D hn0 (show (0:ℝ)<n+1 by linarith)
  rw [add_sub_cancel_left] at h1 h2
  have hf := lower_rate (κ:=κ) D hx hy ha h2
  have hg := upper_rate (κ:=κ) D hx hy ha h1
  obtain ⟨hs,ht,_⟩ := step D n
  unfold strong at *
  push_cast
  constructor
  · linarith only [ih.1,ht,hf,hl]
  · linarith only [ih.2,hs,hg,hu]
theorem potentials (D : LogRules L) (E : Compact.Estimates κ L)
    (M : Marks L) (S : SmallProducts κ L) (C : SmallCounts L) (hn : 30000 ≤ n) :
    strong L κ n := by
  induction n, hn using Nat.le_induction with
  | base => exact start D E M S C
  | succ _ h ih => exact advance D E M S h ih
end
end Erdos708.ProductClock.Recip
end

-- VPrices.lean
section
namespace Erdos708.ProductClock.Recip
open Finset Erdos708.Double.Problem
open scoped Classical
noncomputable section
variable {p n N : ℕ} {a b x y κ : ℝ} {L : ℝ → ℝ}
theorem gap (hx : 103/10 ≤ x) :
    upper L κ x - lower L κ x ≤ 1/10 / x := by
  have hx0 : 0 < x := by linarith
  unfold upper lower
  rw [show 1/(2*x^2) = 1/2/x^2 by ring]
  have h : (51/100 + 1/2)/x^2 ≤ 1/10 / x := by
    rw [div_le_div_iff₀ (by positivity) hx0]
    nlinarith
  rw [add_div] at h
  linarith only [h]
theorem price (D : LogRules L) (E : Compact.Estimates κ L)
    (M : Marks L) (S : SmallProducts κ L) (C : SmallCounts L) (hn : 30000 ≤ n) :
    85/100*n ≤ pc n * L n ∧ pc n * L n ≤ 122/100*n := by
  obtain ⟨h1,h2⟩ := potentials D E M S C hn
  have ha : (30000:ℝ) ≤ n := by exact_mod_cast hn
  have hx := M.l30000.1.trans (D.mono (by norm_num) ha)
  have hx0 : 0 < L n := by linarith
  have hn0 : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hlo := lower_at D E (show 600 ≤ n by omega)
  have hhi := upper_at D E M S (show 599 ≤ n by omega)
  have hu := mul_le_mul_of_nonneg_left (gap (L:=L) (κ:=κ) hx) hn0
  rw [show (n:ℝ)*(1/10/L n)=1/10*((n:ℝ)/L n) by ring] at hu
  constructor
  · rw [← div_le_iff₀ hx0,mul_div_assoc]
    linarith only [h2,hhi,hu,mul_le_mul_of_nonneg_left hlo hn0]
  rw [← le_div_iff₀ hx0,mul_div_assoc]
  linarith only [h1,hu,mul_le_mul_of_nonneg_left hhi hn0]
theorem price_floor (D : LogRules L) (hy : 5 ≤ y)
    (hc : pc ⌊y⌋₊ * L ⌊y⌋₊ ≤ a * ⌊y⌋₊) :
    (below y).card * L y ≤ a*y := by
  let n := ⌊y⌋₊
  have hn : (5:ℝ) ≤ n := by
    have : 5 ≤ n := (Nat.le_floor_iff (by linarith)).mpr (by simpa using hy)
    exact_mod_cast this
  have hn0 : 0 < (n:ℝ) := by linarith
  have hn1 : 1 ≤ L n := by
    have h1 := (contrast D (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<2)).1
    have h2 := D.mono (by norm_num : (0:ℝ)<2*2) (show (2:ℝ)*2 ≤ n by linarith)
    rw [D.mul (by norm_num) (by norm_num)] at h2
    linarith only [one D,h1,h2]
  have hle : (n:ℝ) ≤ y := Nat.floor_le (by linarith)
  have hlog : L y ≤ L n * (y/n) := by
    have ht := D.tangent hn0 (show 0 < y by linarith)
    have hf : 1 ≤ y/n := (one_le_div hn0).mpr hle
    nlinarith only [ht,hf,hn1]
  rw [below_floor y]
  change pc n * L y ≤ a*y
  apply (mul_le_mul_of_nonneg_left hlog (show 0 ≤ pc n from Nat.cast_nonneg _)).trans
  rw [←mul_assoc]
  apply (mul_le_mul_of_nonneg_right hc (show 0 ≤ y/n by positivity)).trans
  change a * n * (y/n) ≤ a*y
  rw [mul_assoc,mul_div_cancel₀ _ hn0.ne']
end
end Erdos708.ProductClock.Recip
end

-- EPPoint.lean
section
namespace Erdos708.Elementary
open Finset Erdos708.Double.Problem Erdos708.ProductClock Erdos708.ProductClock.Recip
open scoped Classical
noncomputable section
variable {p n N : ℕ} {x y : ℝ} {L : ℝ → ℝ} {E : ℕ → ℝ}
namespace Counts
variable (H : Counts L E) (D : LogRules L)
include H D
theorem prime_bound (hx : 5 ≤ x) : (below x).card * L x ≤ 13/10*x := by
  apply price_floor D hx
  exact H.upper _ ((Nat.le_floor_iff (by linarith)).mpr (by norm_num; linarith))
theorem at_point {r : ℕ} (hy : 5 ≤ y) (he : y*y = N) (hr : r ∈ below y) :
    L N / N * (below ((N:ℝ)/r)).card ≤ 2*(13/10)*(1/r) := by
  have hy0 : 0 < y := by linarith
  obtain ⟨hr',hry⟩ := (mem_below hy0.le).mp hr
  have hr0 : 0 < (r:ℝ) := by exact_mod_cast hr'.pos
  have hN : 0 < (N:ℝ) := he ▸ mul_pos hy0 hy0
  have hle : y ≤ (N:ℝ)/r := by
    rw [le_div_iff₀ hr0,← he]
    exact mul_le_mul_of_nonneg_left hry hy0.le
  have hlog : L N = L y + L y := by rw [←he,D.mul hy0 hy0]
  have hl : L N ≤ 2*L ((N:ℝ)/r) := by linarith [D.mono hy0 hle]
  have hu := H.prime_bound D (hy.trans hle)
  rw [div_mul_eq_mul_div, div_le_iff₀ hN]
  have heq : 2*(13/10)*(1/r)*N = 2*((13/10)*((N:ℝ)/r)) := by ring
  rw [heq]
  linarith only [hu,mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ)
    (below ((N:ℝ)/r)).card)]
theorem normal (hy : 5 ≤ y) (hle : (p:ℝ) ≤ y) (he : y*y = N) :
    L N * ((pairProducts p N).card / (N:ℝ)) ≤
      2*(13/10)*(harmonic y - harmonic p) := by
  have hy0 : 0 < y := by linarith
  have hN : 1 < (N:ℝ) := by nlinarith
  have hL := D.pos _ hN
  have hc := grid_le (p := p) hy0 he
  rw [← grid_sum hle,Finset.mul_sum]
  calc
    _ = L N / N * (pairProducts p N).card := by ring
    _ ≤ L N / N * (↑(∑ r ∈ below y \ below p, (below ((N:ℝ)/r)).card) : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) (by positivity)
    _ = ∑ r ∈ below y \ below p, L N / N * (below ((N:ℝ)/r)).card :=
      by rw [Nat.cast_sum,Finset.mul_sum]
    _ ≤ _ := sum_le_sum (fun _ hr ↦ H.at_point D hy he (mem_sdiff.mp hr).1)
end Counts
end
end Erdos708.Elementary
end

-- EPPair.lean
section
namespace Erdos708.Elementary
open Finset Erdos708.Double.Problem Erdos708.ProductClock Erdos708.ProductClock.Recip
open scoped Classical
noncomputable section
variable {p n N : ℕ} {x y : ℝ} {L : ℝ → ℝ} {E : ℕ → ℝ}
namespace Counts
variable (H : Counts L E) (D : LogRules L)
include H D
theorem sharp (h41 : 41 ≤ p) (hw : p^2 < N) :
    L N * ((pairProducts p N).card / (N:ℝ)) ≤
      26/10*(L (L N/(2*L p)) + (11/100-E p)/L p) := by
  obtain ⟨y,hle,he,hlog⟩ := D.root_at (by omega : 1 < p) hw
  have h5 : 5 ≤ y := (show (5:ℝ) ≤ p by exact_mod_cast (show 5 ≤ p by omega)).trans hle
  have hh := H.reciprocal D h41 hle
  rw [hlog, show L N/2/L p = L N/(2*L p) by ring] at hh
  apply (H.normal D h5 hle he).trans
  rw [show (2:ℝ)*(13/10) = 26/10 by norm_num]
  exact mul_le_mul_of_nonneg_left hh (by norm_num)
theorem mid (h41 : 41 ≤ p) (hw : p^2 < N) :
    L N * ((pairProducts p N).card / (N:ℝ)) ≤
      26/10*(L (L N/(2*L p)) + (22/100)/L p) := by
  apply (H.sharp D h41 hw).trans
  have hL := D.pos (p:ℝ) (by exact_mod_cast (show 1 < p by omega))
  have hu : 11/100-E p ≤ 22/100 := by linarith [(abs_le.mp (H.bound p h41)).1]
  gcongr
theorem cubic (h41 : 41 ≤ p) (hw : p^2 < N) (hw' : N ≤ p^3) :
    L N * ((pairProducts p N).card / (N:ℝ)) ≤ 26/10*
      ((L N/L p-2)/2-(L N/L p-2)^2/12 + (11/100-E p)/L p) := by
  apply (H.sharp D h41 hw).trans
  have hp0 : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hL := D.pos (p:ℝ) (by exact_mod_cast (show 1 < p by omega))
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hv : 2 ≤ L N/L p := by
    have he := D.mono (show 0 < (p:ℝ)^2 by positivity)
      (show (p:ℝ)^2 ≤ N by exact_mod_cast hw.le)
    rw [sq,D.mul hp0 hp0] at he
    exact (le_div_iff₀ hL).mpr (by linarith)
  have hv' : L N/L p ≤ 3 := by
    have he := D.mono hn (show (N:ℝ) ≤ (p:ℝ)^3 by exact_mod_cast hw')
    rw [D.cube hp0] at he
    exact (div_le_iff₀ hL).mpr he
  let z := L N/L p-2
  have hz : 0 ≤ z := sub_nonneg.mpr hv
  have hz1 : z ≤ 1 := by unfold z;linarith
  have hh := D.cubic (show 0 ≤ z/2 by positivity)
  rw [show 1+z/2 = L N/(2*L p) by unfold z;ring] at hh
  have hm : L (L N/(2*L p)) ≤ z/2-z^2/12 := by
    unfold poly at hh
    linarith only [hh,mul_le_mul_of_nonneg_left hz1 (sq_nonneg z)]
  exact mul_le_mul_of_nonneg_left (add_le_add_left hm _) (by norm_num)
theorem small
    (hp : 5 ≤ p) (hu : p < 41) (hw : p^2 < N) (hw' : N ≤ p^3)
    (j : ℕ) (hj : 4*L N ≤ (j:ℝ)+1) :
    L N * ((pairProducts p N).card / (N:ℝ)) ≤
      26/10*(∑ r ∈ (Icc (p+1) 600).filter
        (fun r : ℕ ↦ r.Prime ∧ 8*L r ≤ (j:ℝ)+1), (1:ℝ)/r) := by
  have hp1 : 1 < p := by omega
  have hp' : (1:ℝ) < p := by exact_mod_cast hp1
  obtain ⟨y,hle,he,hlog⟩ := D.root_at hp1 hw
  have hu' : p^3 ≤ 40^3 := Nat.pow_le_pow_left (by omega) _
  have hN : (N:ℝ) ≤ 40^3 := by exact_mod_cast hw'.trans hu'
  have hy' : y ≤ 600 := by nlinarith
  apply (H.normal D ((show (5:ℝ) ≤ p by exact_mod_cast hp).trans hle) hle he).trans
  rw [show (2:ℝ)*(13/10) = 26/10 by norm_num]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← grid_sum hle]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ ↦ by positivity)
  intro r hr
  obtain ⟨hr,hn⟩ := mem_sdiff.mp hr
  obtain ⟨hrp,hry⟩ := (mem_below (show 0 ≤ y by linarith)).mp hr
  have hgt : (p:ℝ) < r := lt_of_not_ge (fun h ↦
    hn ((mem_below (by positivity)).mpr ⟨hrp,h⟩))
  have hl : p < r := by exact_mod_cast hgt
  have hb : r ≤ 600 := by exact_mod_cast hry.trans hy'
  have hrl := D.mono (show 0 < (r:ℝ) by linarith) hry
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,hb⟩,hrp,by linarith⟩
end Counts
end
end Erdos708.Elementary
end

-- EPFinite.lean
section
namespace Erdos708.Elementary
open Erdos708.Double.Problem Erdos708.ProductClock Erdos708.ProductClock.Recip
open scoped Classical
noncomputable section
variable {p n N : ℕ} {x y : ℝ} {L : ℝ → ℝ} {E : ℕ → ℝ}
open Erdos708.Slim
variable {j z t : ℕ}
theorem alt_sum (r : ℕ) : 26/10*val r ≤ val (up (13*r) 5) := by
  apply le_trans _ (val_up _ (by decide : 0 < 5))
  unfold val
  push_cast
  exact le_of_eq (by ring)
theorem alt_round (hz : 0 < z) (ht : t ≤ z) :
    26/10*(poly ((t:ℝ)/z)+(22/100)/((z:ℝ)/(8*S))) ≤
      val (up (13*(50*t*(6*z*z-3*t*z+2*t*t)+11*8*6*S*z*z)*S) (5*50*6*z^3)) := by
  apply le_trans _ (val_up _ (by positivity : 0 < 5*50*6*z^3))
  have hz0 : 0 < (z:ℝ) := by exact_mod_cast hz
  have hS := S_pos
  have hs : 3*t*z ≤ 6*z*z := by gcongr;omega
  unfold val poly
  push_cast [Nat.cast_sub hs]
  exact le_of_eq (by field_simp; ring)
namespace Counts
variable (H : Counts L E) (D : LogRules L)
include H D
theorem cubicWeak (h41 : 41 ≤ p) (hw : p^2 < N) (hw' : N ≤ p^3) :
    L N * ((pairProducts p N).card / (N:ℝ)) ≤ 26/10*
      ((L N/L p-2)/2-(L N/L p-2)^2/12 + (22/100)/L p) := by
  apply (H.cubic D h41 hw hw').trans
  have hL := D.pos (p:ℝ) (by exact_mod_cast (show 1 < p by omega))
  have hu : 11/100-E p ≤ 22/100 := by linarith [(abs_le.mp (H.bound p h41)).1]
  gcongr
theorem alt_cost_bound
    (hp : p.Prime) (h5 : 5 ≤ p) (h6 : p ≤ 600) (hw : p^2 < N) (hw' : N < p^3)
    (hj : (j:ℝ) ≤ 4*L N) (hj' : 4*L N < (j:ℝ)+1) (hj0 : 0 < j)
    (hs : 8*loLog p ≤ (j+1)*S) (hs' : (j+1)*S-8*loLog p ≤ 8*loLog p)
    (hl : ∀ q : ℕ, q.Prime → 3 ≤ q → q ≤ 600 → val (loLog q) ≤ L q ∧ L q ≤ val (hiLog q)) :
    L N * ((pairProducts p N).card / (N:ℝ)) ≤ val (altCost p j) := by
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hN : 0 < L N := by
    have hjp : 0 < (j:ℝ) := by exact_mod_cast hj0
    linarith
  by_cases h : p < 41
  · rw [altCost,ite_eq_left h]
    refine (H.small D h5 h hw hw'.le j hj'.le).trans ?_
    exact (mul_le_mul_of_nonneg_left (small_fold h5 hl) (by norm_num : (0:ℝ) ≤ 26/10)).trans
      (alt_sum _)
  rw [altCost,ite_eq_right h]
  let z := 8*loLog p
  let t := (j+1)*S-z
  have hz : 0 < z := by
    have hn : 0 < (j+1)*S := Nat.mul_pos (Nat.succ_pos _) (by decide)
    unfold z
    omega
  have hS := S_pos
  have hz0 : 0 < (z:ℝ) := by exact_mod_cast hz
  have hz1 : 0 < (z:ℝ)/(8*S) := by positivity
  have hx : (z:ℝ)/(8*S) ≤ L p := by
    have he : (z:ℝ)/(8*S) = val (loLog p) := by
      unfold val z
      push_cast
      field_simp
    rw [he]
    exact (hl p hp (by omega) h6).1
  have hL := D.pos _ hp1
  have hv : 1 ≤ L N/(2*L p) := by
    obtain ⟨y,hy,_,he⟩ := D.root_at hp.one_lt hw
    rw [le_div_iff₀ (by positivity : 0 < 2*L p)]
    linarith [D.mono (show 0 < (p:ℝ) by linarith) hy]
  have hex := exp_round (t := t) hj' hs rfl hz hx hN
  have hh : L (L N/(2*L p)) ≤ poly ((t:ℝ)/z) := by
    have hc := D.cubic (sub_nonneg.mpr hv)
    rw [show 1+(L N/(2*L p)-1) = L N/(2*L p) by ring] at hc
    exact hc.trans (poly_mono hex)
  have hfrac : (22/100)/(L p) ≤ (22/100)/((z:ℝ)/(8*S)) := by gcongr
  apply (H.mid D (by omega) hw).trans
  exact (mul_le_mul_of_nonneg_left (add_le_add hh hfrac) (by norm_num : (0:ℝ) ≤ 26/10)).trans
    (alt_round hz hs')
end Counts
end
end Erdos708.Elementary
end
