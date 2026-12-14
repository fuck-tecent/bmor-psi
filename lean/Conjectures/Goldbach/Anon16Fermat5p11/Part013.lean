import Mathlib.Tactic

/-!
Let L=2^n. In the square-root halving calculation write S=s+2E, with s odd
and E=aX+bX²+cX³+dX⁴. Reduction of E² modulo a monic quintic changes the
terms of degree at most four by multiples of the products in High.
-/
namespace F511Weighted

def High (a b c d k : ℤ) : Prop :=
  k ∣ a*d ∧ k ∣ b*c ∧ k ∣ b*d ∧ k ∣ c*c ∧ k ∣ c*d ∧ k ∣ d*d

def Low (s a b c d u v k : ℤ) : Prop :=
  k ∣ s*a-u ∧ k ∣ s*b+a*a-v ∧ k ∣ s*c+2*(a*b) ∧ k ∣ s*d+2*(a*c)+b*b

private theorem castDown {i j : ℕ} {a : ℤ} (hi : i ≤ j) (ha : 2^j ∣ a) :
    2^i ∣ a := (pow_dvd_pow (2 : ℤ) hi).trans ha

private theorem prodStep {i j l k : ℕ} {a b : ℤ} (hp : 0 < i) (hq : 0 < j)
    (hk : 0 < k) (hl : l ≤ i+j)
    (a₀ : 2^min k i ∣ a) (b₀ : 2^min k j ∣ b) :
    2^min (k+1) l ∣ a*b := by
  apply castDown (j := min k i + min k j) (by omega)
  rw [pow_add]
  exact mul_dvd_mul a₀ b₀

theorem weighted {s a b c d u v : ℤ} {n : ℕ}
    (hn : 0 < n) (hs : Odd s)
    (ha : 2 ∣ a) (hb : 2 ∣ b) (hc : 2 ∣ c) (hd : 2 ∣ d)
    (hu : 2^n ∣ u) (hv : 2^(2*n) ∣ v)
    (h : ∀ k, High a b c d k → Low s a b c d u v k) :
    2^n ∣ a ∧ 2^(2*n) ∣ b ∧ 2^(3*n) ∣ c ∧ 2^(4*n) ∣ d := by
  have hs2 : IsCoprime (2:ℤ) s := by
    obtain ⟨z,hz⟩ := hs
    exact ⟨-z,1,by rw [hz];ring⟩
  have step (k : ℕ) (hk : 0 < k) :
      2^min k n ∣ a ∧ 2^min k (2*n) ∣ b ∧ 2^min k (3*n) ∣ c ∧
      2^min k (4*n) ∣ d := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst k
        rw [min_eq_left (show 0+1 ≤ n by omega),min_eq_left (show 0+1 ≤ 2*n by omega),
          min_eq_left (show 0+1 ≤ 3*n by omega), min_eq_left (show 0+1 ≤ 4*n by omega)]
        simpa using And.intro ha (And.intro hb (And.intro hc hd))
      have hp : 0 < k := by omega
      obtain ⟨ha₀,hb₀,hc₀,hd₀⟩ := ih hp
      have hH : High a b c d (2^min (k+1) (4*n)) :=
        ⟨prodStep hn (by omega) hp (by omega) ha₀ hd₀,
         prodStep (by omega) (by omega) hp (by omega) hb₀ hc₀,
         prodStep (by omega) (by omega) hp (by omega) hb₀ hd₀,
         prodStep (by omega) (by omega) hp (by omega) hc₀ hc₀,
         prodStep (by omega) (by omega) hp (by omega) hc₀ hd₀,
         prodStep (by omega) (by omega) hp (by omega) hd₀ hd₀⟩
      obtain ⟨h1,h2,h3,h4⟩ := h _ hH
      refine ⟨hs2.pow_left.dvd_of_dvd_mul_left ?_,hs2.pow_left.dvd_of_dvd_mul_left ?_,
        hs2.pow_left.dvd_of_dvd_mul_left ?_,hs2.pow_left.dvd_of_dvd_mul_left ?_⟩
      · rw [←sub_add_cancel (s*a) u]
        exact dvd_add (castDown (by omega) h1) (castDown (by omega) hu)
      · rw [show s*b = (s*b+a*a-v)+v-a*a by ring]
        exact dvd_sub (dvd_add (castDown (by omega) h2) (castDown (by omega) hv))
          (prodStep hn hn hp (by omega) ha₀ ha₀)
      · rw [←add_sub_cancel_right (s*c) (2*(a*b))]
        exact dvd_sub (castDown (by omega) h3)
          (dvd_mul_of_dvd_right (prodStep hn (by omega) hp (by omega) ha₀ hb₀) _)
      · rw [show s*d = (s*d+2*(a*c)+b*b)-b*b-2*(a*c) by ring]
        exact dvd_sub (dvd_sub h4 (prodStep (by omega) (by omega) hp (by omega) hb₀ hb₀))
          (dvd_mul_of_dvd_right (prodStep hn (by omega) hp (by omega) ha₀ hc₀) _)
  have r := step (4*n) (by omega)
  rwa [min_eq_right (show n ≤ 4*n by omega),min_eq_right (show 2*n ≤ 4*n by omega),
    min_eq_right (show 3*n ≤ 4*n by omega), min_self] at r

/-! Reduced coefficient systems after replacing X by T/L. When L=1 the
quintic over the two-element field is T⁵+T⁴+T³+T+1. For even L it is T⁵. -/

abbrev K := ZMod 2

theorem low_one : ∀ a b c d u : K, a+d^2 = u → b+a^2+c^2+d^2 = 0 →
    c+c^2+d^2 = 0 → d+b^2 = 0 → a=u ∧ b=0 ∧ c=u ∧ d=0 := by decide +kernel

theorem low_even : ∀ a b c d : K, a = 1 → b+a^2 = 0 → c = 0 → d+b^2 = 0 →
    a=1 ∧ b=1 ∧ c=0 ∧ d=1 := by decide +kernel

theorem high_one : ∀ x y z : K, ¬ (x=0 ∧ y=0 ∧ z=0) → x+z+z=0 → y+z=0 →
    x=0 ∧ y=1 ∧ z=1 := by decide +kernel

theorem high_even : ∀ x y z : K, ¬ (x=0 ∧ y=0 ∧ z=0) → y+z=0 → x+z=0 →
    x=1 ∧ y=1 ∧ z=1 := by decide +kernel

def quintic (x : ZMod 8) := x^5+25*x^4+175*x^3+500*x^2+625*x+7

theorem square8 : ∀ x y : ZMod 8, quintic x=y^2 → x=2 ∨ x=5 := by decide +kernel

set_option maxHeartbeats 800000 in
theorem quadratic8 : ∀ p q : ZMod 8, p.val % 2 = 1 → q.val % 2 = 0 →
    ∃ x y : ZMod 8, x.val % 2 = 0 ∧ y.val % 2 = 1 ∧
      x^2+p*x+q = 0 ∧ y^2+p*y+q = 0 := by decide +kernel

theorem terminal8 {p q : ZMod 8} (hp : p.val % 2 = 1) (hq : q.val % 2 = 0)
    (hf : ∀ x, x^2+p*x+q = 0 → ∃ y, quintic x=y^2) : p=1 ∧ q=2 := by
  obtain ⟨x,y,hx,hy,fx,fy⟩ := quadratic8 p q hp hq
  obtain ⟨a,ha⟩ := hf x fx
  obtain ⟨b,hb⟩ := hf y fy
  have h2 : x = 2 := (square8 x a ha).resolve_right (by intro h; rw [h] at hx; revert hx; decide)
  have h5 : y = 5 := (square8 y b hb).resolve_left (by intro h; rw [h] at hy; revert hy; decide)
  rw [h2] at fx
  rw [h5] at fy
  have lemma8 : ∀ i j : ZMod 8, 2^2+i*2+j=0 → 5^2+i*5+j=0 → i=1 ∧ j=2 :=
    by decide +kernel
  exact lemma8 p q fx fy

end F511Weighted
