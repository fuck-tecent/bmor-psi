import Conjectures.Goldbach.FctQuartic.Part3Gaussian
import Conjectures.Goldbach.FctCube9.QuadSplit
import Conjectures.Goldbach.FctCube9.AP3Strict
-- Adapted from the earlier fct_quartic team workspace, retaining the small exponent proofs.

namespace FctQuarticProof

theorem gaussian_coprime (w : GaussianInt) (n : ℕ) (hn : 0 < n)
    (hc : IsCoprime (w^n).re (w^n).im) : IsCoprime w.re w.im := by
  let t := w^(n-1)
  have hw : w^n = w*t := by
    unfold t
    rw [← pow_succ', Nat.sub_add_cancel hn]
  rw [hw, Zsqrtd.re_mul, Zsqrtd.im_mul] at hc
  obtain ⟨r, s, h⟩ := hc
  refine ⟨r*t.re+s*t.im, s*t.re-r*t.im, ?_⟩
  refine Eq.trans ?_ h
  ring

theorem fifth_im (w : GaussianInt) :
    (w^5).im = w.im * (5*w.re^4 - 10*w.re^2*w.im^2 + w.im^4) := by
  simp only [pow_succ, pow_zero, one_mul, Zsqrtd.re_mul, Zsqrtd.im_mul]
  ring

theorem im3 (u : GaussianInt) : (u^3).im = u.im * (3*u.re^2-u.im^2) := by
    simp only [pow_succ, pow_zero, one_mul, Zsqrtd.re_mul, Zsqrtd.im_mul]
    ring

theorem re3 (u : GaussianInt) : (u^3).re = u.re * (u.re^2-3*u.im^2) := by
    simp only [pow_succ, pow_zero, one_mul, Zsqrtd.re_mul, Zsqrtd.im_mul]
    ring

theorem ninth_im (w : GaussianInt) :
    (w^9).im = w.im * (3*w.re^2-w.im^2) *
      (3*w.re^2*(w.re^2-3*w.im^2)^2 - w.im^2*(3*w.re^2-w.im^2)^2) := by
  rw [show (9:ℕ) = 3*3 by decide, pow_mul, im3, im3, re3]
  ring

theorem cubic_gcd {u v : ℤ} (hc : IsCoprime u v)
    (d : ℤ) (hd : d ∣ v) (he : d ∣ 3*u^2-v^2) : d ∣ 3 := by
  have hp : IsCoprime d (u^2) := (hc.symm.of_isCoprime_of_dvd_left hd).pow_right
  apply hp.dvd_of_dvd_mul_right
  have hv : d ∣ v^2 := by rw [sq]; exact dvd_mul_of_dvd_left hd _
  simpa using dvd_add he hv

-- Split the two differences of squares in the descent. The whole
-- factor 5*k^2 goes to just one side, even when 5 also divides y.
private theorem pFive : Prime (5 : ℤ) :=
  Int.prime_iff_natAbs_prime.mpr (by decide)

private theorem pow4_split {A B y k : ℤ} (hk : k = 1 ∨ k = 5)
    (hc : IsCoprime A B) (ha : IsCoprime 5 A) (hy : y ≠ 0)
    (h : A * B = 5*k^2*y^4) :
    ∃ u v : ℤ, IsCoprime u v ∧ IsCoprime 5 u ∧ y^2 = (u*v)^2 ∧
      (A+B = u^4+5*k^2*v^4 ∨ A+B = -(u^4+5*k^2*v^4)) := by
  have hak : IsCoprime A (5*k^2) := by
    rcases hk with rfl|rfl
    · simpa using ha.symm
    · exact ha.symm.mul_right ha.symm.pow_right
  obtain ⟨C,hC⟩ := hak.dvd_of_dvd_mul_left (h ▸ dvd_mul_right A B)
  have hA : A ≠ 0 := by
    have hh : 5*k^2*y^4 ≠ 0 := by rcases hk with rfl|rfl <;> positivity
    exact left_ne_zero_of_mul (h.symm ▸ hh : A*B ≠ 0)
  have hB : B = 5*k^2*C := by
    apply mul_left_cancel₀ hA
    rw [h,hC]; ring
  rw [hB] at hc
  obtain ⟨u,hu⟩ := exists_associated_pow_of_mul_eq_pow' hc.of_mul_right_right hC.symm
  obtain ⟨v,hv⟩ := exists_associated_pow_of_mul_eq_pow' hc.of_mul_right_right.symm
    ((mul_comm _ _).trans hC.symm)
  have du : u ∣ A := (dvd_pow_self _ (by decide : 4 ≠ 0)).trans hu.dvd
  have dv : v ∣ C := (dvd_pow_self _ (by decide : 4 ≠ 0)).trans hv.dvd
  refine ⟨u,v,(hc.of_mul_right_right.of_isCoprime_of_dvd_left du).of_isCoprime_of_dvd_right dv,
    ha.of_isCoprime_of_dvd_right du, ?_, ?_⟩
  · have hn : ((u*v)^4).natAbs = (y^4).natAbs := by
      rw [mul_pow, hC, Int.natAbs_mul, Int.natAbs_mul,Int.associated_iff_natAbs.mp hu,Int.associated_iff_natAbs.mp hv]
    rw [Int.natAbs_pow, Int.natAbs_pow] at hn
    have he := Nat.pow_left_injective (by decide : 4 ≠ 0) hn
    rcases Int.natAbs_eq_natAbs_iff.mp he with e|e
    · rw [e]
    · rw [e]; ring
  · rcases Int.associated_iff.mp hu with e|e <;> rcases Int.associated_iff.mp hv with f|f
    · left; rw [e,f,hB]
    · exfalso; nlinarith only [show 0 < y^4 by positivity, show 0 ≤ u^4*v^4 by positivity,
        show y^4 = -(u^4*v^4) by rw [hC,e,f]; ring]
    · exfalso; nlinarith only [show 0 < y^4 by positivity, show 0 ≤ u^4*v^4 by positivity,
        show y^4 = -(u^4*v^4) by rw [hC,e,f]; ring]
    · right; rw [e,f,hB]; ring

private theorem pow4_pair {M A B y k : ℤ} (hk : k = 1 ∨ k = 5)
    (hc : IsCoprime M 5) (hd : IsCoprime M y) (hy : y ≠ 0)
    (hs : A+B = M) (hp : A*B = 5*k^2*y^4) :
    ∃ u v : ℤ, IsCoprime u v ∧ IsCoprime 5 u ∧ y^2 = (u*v)^2 ∧
      (M = u^4+5*k^2*v^4 ∨ M = -(u^4+5*k^2*v^4)) := by
  have h : IsCoprime M (A*B) := by
    rw [hp]
    have hk' : IsCoprime M k := by
      rcases hk with rfl|rfl
      · exact isCoprime_one_right
      · exact hc
    exact (hc.mul_right hk'.pow_right).mul_right hd.pow_right
  have hab : IsCoprime A B := by
    rw [← hs] at h
    exact IsCoprime.of_add_mul_left_left (z := 1) (by simpa using h.of_mul_right_right)
  by_cases h5 : IsCoprime 5 A
  · rw [← hs]; exact pow4_split hk hab h5 hy hp
  have hf := (not_iff_not.mpr pFive.coprime_iff_not_dvd).mp h5
  have hb : IsCoprime 5 B := hab.of_isCoprime_of_dvd_left (not_not.mp hf)
  rw [← hs, add_comm]
  exact pow4_split hk hab.symm hb hy ((mul_comm _ _).trans hp)

theorem odd_sq8 {x : ℤ} (h : x % 2 = 1) : x^2 % 8 = 1 := by
  rw [sq, Int.mul_emod]
  rcases (show x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 by omega)
    with e|e|e|e <;> rw [e] <;> decide

private theorem odd_four8 {x : ℤ} (h : x % 2 = 1) : x^4 % 8 = 1 := by
  rw [show x^4 = (x^2)^2 by ring, sq (x^2), Int.mul_emod, odd_sq8 h]
  decide

theorem even_sq4 {x : ℤ} (h : x % 2 = 0) : x^2 % 4 = 0 := by
  obtain ⟨u,rfl⟩ := (show 2 ∣ x by omega)
  rw [mul_pow]; omega

private theorem even_four8 {x : ℤ} (h : x % 2 = 0) : x^4 % 8 = 0 := by
  obtain ⟨u,rfl⟩ := (show 2 ∣ x by omega)
  rw [mul_pow]; omega

private theorem p5_coprime {x y k c : ℤ} (hc : IsCoprime x y) (h5 : IsCoprime 5 x) :
    IsCoprime (x^2+c*5*k*y^2) 5 ∧ IsCoprime (x^2+c*5*k*y^2) y := by
  constructor
  · convert (h5.symm.pow_left (m:=2)).add_mul_left_left (c*k*y^2) using 1; ring
  · convert (hc.pow_left (m:=2)).add_mul_left_left (c*5*k*y) using 1; ring

theorem sq8 (x : ℤ) : x^2 % 8 = 0 ∨ x^2 % 8 = 1 ∨ x^2 % 8 = 4 := by
  by_cases h : x % 2 = 1
  · exact Or.inr (Or.inl (odd_sq8 h))
  have := even_sq4 (show x % 2 = 0 by omega)
  omega

private theorem fourth8 (x : ℤ) : x^4 % 8 = 0 ∨ x^4 % 8 = 1 := by
  by_cases h : x % 2 = 1
  · exact Or.inr (odd_four8 h)
  exact Or.inl (even_four8 (by omega))

private theorem pair_half {M y k z : ℤ} (hk : k = 1 ∨ k = 5)
    (hc : IsCoprime M 5) (hd : IsCoprime M y) (hy : y ≠ 0)
    (hm : M % 4 = 1) (he : M^2-z^2 = 20*k^2*y^4) :
    ∃ u v : ℤ, IsCoprime u v ∧ IsCoprime 5 u ∧ y^2 = (u*v)^2 ∧
      M = u^4+5*k^2*v^4 := by
  have hz : z % 2 = 1 := by
    by_contra h
    have := even_sq4 (show z % 2 = 0 by omega)
    have := odd_sq8 (show M % 2 = 1 by omega)
    rcases hk with rfl|rfl <;> omega
  obtain ⟨A,hA⟩ := (show 2 ∣ M+z by omega)
  obtain ⟨B,hB⟩ := (show 2 ∣ M-z by omega)
  have hp : A*B = 5*k^2*y^4 := by
    apply mul_left_cancel₀ (show (4:ℤ) ≠ 0 by decide)
    linear_combination he - (M-z)*hA - 2*A*hB
  obtain ⟨u,v,huv,hu,hv,hs⟩ := pow4_pair hk hc hd hy (show A+B=M by omega) hp
  refine ⟨u,v,huv,hu,hv,hs.resolve_right ?_⟩
  have := fourth8 u
  have := fourth8 v
  rcases hk with rfl|rfl <;> omega

private theorem p5_even {k u v x : ℤ} (hk : k = 1 ∨ k = 5)
    (hc : IsCoprime u v) (h5 : IsCoprime 5 u)
    (he : x^2 = u^4+5*k*u^2*v^2+5*k^2*v^4) : 2 ∣ v := by
  by_contra h
  have ho : v % 2 = 1 := by omega
  let M := 4*u^2+10*k*v^2
  have hm : M % 8 = 2 ∨ M % 8 = 6 := by
    have := odd_sq8 ho
    unfold M; rcases hk with rfl|rfl <;> omega
  have h4 : IsCoprime (4:ℤ) 5 := by norm_num [Int.isCoprime_iff_gcd_eq_one]
  have h4' : IsCoprime 4 v := by
    exact (Int.prime_two.coprime_iff_not_dvd.mpr h).pow_left (m:=2)
  have hm5 : IsCoprime M 5 := by
    convert (h4.mul_left (h5.symm.pow_left (m:=2))).add_mul_left_left (2*k*v^2) using 1
    unfold M; ring
  have hmv : IsCoprime M v := by
    convert (h4'.mul_left (hc.pow_left (m:=2))).add_mul_left_left (10*k*v) using 1
    unfold M; ring
  have hp : (2*u^2+5*k*v^2+2*x)*(2*u^2+5*k*v^2-2*x) = 5*k^2*v^4 := by
    linear_combination -4*he
  obtain ⟨s,t,_,_,hst,hs⟩ := pow4_pair hk hm5 hmv (by omega)
    (by unfold M; ring) hp
  have hst' : (s*t)^2 % 8 = 1 := hst ▸ odd_sq8 ho
  have hst'' : (s*t) % 2 = 1 := by
    by_contra hn
    have := even_sq4 (show (s*t) % 2 = 0 by omega)
    omega
  have hs' := odd_four8 (x:=s) (by
    by_contra hn; have : 2 ∣ s*t := dvd_mul_of_dvd_left (show 2 ∣ s by omega) _; omega)
  have ht' := odd_four8 (x:=t) (by
    by_contra hn; have : 2 ∣ s*t := dvd_mul_of_dvd_right (show 2 ∣ t by omega) _; omega)
  have hM : 0 < M := by
    have : v ≠ 0 := by omega
    unfold M; rcases hk with rfl|rfl <;> positivity
  have hu : u % 2 = 0 := by
    by_contra hn
    have hu' := odd_four8 (show u % 2 = 1 by omega)
    have hv' := odd_four8 ho
    have hu2 := odd_sq8 (show u % 2 = 1 by omega)
    have hv2 := odd_sq8 ho
    have hp' : u^2*v^2 % 8 = 1 := by rw [Int.mul_emod,hu2,hv2]; decide
    have := sq8 x
    rw [mul_assoc (5*k)] at he
    rcases hk with rfl|rfl <;> omega
  rcases hs with he'|he'
  · have := even_sq4 hu
    have := odd_sq8 ho
    unfold M at he'
    rcases hk with rfl|rfl <;> omega
  · linarith only [hM,he',show 0 ≤ s^4+5*k^2*t^4 by positivity]

private theorem p5_no_even {x y k z : ℤ} (hk : k = 1 ∨ k = 5)
    (hc : IsCoprime x y) (he : z^2 = x^4-10*k*x^2*y^2+5*k^2*y^4) : x % 2 = 1 := by
  by_contra h
  have h2 : 2 ∣ x := by omega
  have hy := Int.odd_iff.mp (Int.isCoprime_two_left.mp (hc.of_isCoprime_of_dvd_left h2))
  have := odd_four8 hy
  have := even_four8 (show x % 2 = 0 by omega)
  have h4 : 4 ∣ x^2*y^2 := dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h2 2) _
  have := sq8 z
  rw [mul_assoc (10*k)] at he
  rcases hk with rfl|rfl <;> omega

-- The first split gives x^2 = u^4 + 5*k*u^2*v^2 + 5*k^2*v^4.
-- With v = 2*w, the second split recovers the original quartic
-- with a new parameter t satisfying 2*t ∣ y.
private theorem p5_descent (k x y z : ℤ) (hk : k = 1 ∨ k = 5)
    (hc : IsCoprime x y) (h5 : IsCoprime 5 x) (hy : y ≠ 0)
    (h2 : y % 2 = 0) (he : z^2 = x^4-10*k*x^2*y^2+5*k^2*y^4) : False := by
  have hx := odd_sq8 (p5_no_even hk hc he)
  obtain ⟨hM5,hMy⟩ := p5_coprime (k:=k) (c:=-1) hc h5
  have hm : (x^2 + -1*5*k*y^2) % 4 = 1 := by
    have := even_sq4 h2
    rcases hk with rfl|rfl <;> omega
  obtain ⟨u,v,huv,hu5,hyv,hs⟩ := pair_half hk hM5 hMy hy hm (z:=z) (by linear_combination -he)
  have hv : v ≠ 0 := by
    intro h; rw [h,mul_zero,zero_pow (by decide)] at hyv
    exact pow_ne_zero _ hy hyv
  have hu : x^2 = u^4+5*k*u^2*v^2+5*k^2*v^4 := by
    linear_combination hs + 5*k*hyv
  obtain ⟨w,rfl⟩ := p5_even hk huv hu5 hu
  have hw := right_ne_zero_of_mul hv
  have hu2 := Int.odd_iff.mp (Int.isCoprime_two_right.mp huv.of_mul_right_left)
  obtain ⟨hN5,hNw⟩ := p5_coprime (k:=k) (c:=2) huv.of_mul_right_right hu5
  have hn : (u^2 + 2*5*k*w^2) % 4 = 1 := by
    have := odd_sq8 hu2
    have : 2 ∣ w := by
      by_contra h
      have hwo := odd_sq8 (show w % 2 = 1 by omega)
      have hu' := odd_four8 hu2
      have h2' : u^2*w^2 % 8 = 1 := by rw [Int.mul_emod,odd_sq8 hu2,hwo]; decide
      rw [show x^2 = u^4+20*k*(u^2*w^2)+80*k^2*w^4 by linear_combination hu] at hx
      rcases hk with rfl|rfl <;> omega
    have := even_sq4 (x:=w) (by omega)
    rcases hk with rfl|rfl <;> omega
  obtain ⟨s,t,hst,hs5,hwt,he'⟩ := pair_half hk hN5 hNw hw hn (z:=x) (by linear_combination -hu)
  have ht : t ≠ 0 := by
    intro h; rw [h,mul_zero,zero_pow (by decide)] at hwt
    exact pow_ne_zero _ hw hwt
  have hnext : u^2 = s^4-10*k*s^2*t^2+5*k^2*t^4 := by linear_combination he' - 10*k*hwt
  have ht2 : t % 2 = 0 := by
    have := odd_four8 (p5_no_even hk hst hnext)
    by_contra h
    have := odd_four8 (show t % 2 = 1 by omega)
    rcases hk with rfl|rfl <;> omega
  have hlt : t.natAbs < y.natAbs := by
    have hd : 2*t ∣ y := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hyv with e|e <;>
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hwt with f|f <;> rw [e,f] <;>
        first | (use u*s; ring1) | (use -(u*s); ring1)
    have := Int.natAbs_le_of_dvd_ne_zero hd hy
    rw [Int.natAbs_mul,show (2:ℤ).natAbs=2 by decide] at this
    have := Int.natAbs_pos.mpr ht
    omega
  exact p5_descent k s t u hk hst hs5 ht ht2 hnext
termination_by y.natAbs

theorem signed_split {p b F t : ℤ} (hp : Prime p)
    (hg : ∀ d : ℤ, d ∣ b → d ∣ F → d ∣ p)
    (hd : p ∣ b → p ∣ F) (he : b * F = t^2) :
    (IsCoprime p b ∧ ∃ z : ℤ, F = z^2 ∨ F = -z^2) ∨
    (p ∣ b ∧ ∃ z : ℤ, F = p*z^2 ∨ F = -(p*z^2)) := by
  by_cases h : p ∣ b
  · refine Or.inr ⟨h,?_⟩
    have ht := hp.dvd_of_dvd_pow (n:=2) (he ▸ dvd_mul_of_dvd_left h F)
    obtain ⟨c,hc⟩ := h
    obtain ⟨f,hf⟩ := hd ⟨_,hc⟩
    obtain ⟨u,hu⟩ := ht
    have hcf : IsCoprime c f := by
      let g : ℤ := Int.gcd c f
      have hg' := hg (p*g) (hc ▸ mul_dvd_mul_left p (Int.gcd_dvd_left c f))
        (hf ▸ mul_dvd_mul_left p (Int.gcd_dvd_right c f))
      obtain ⟨k,hk⟩ := hg'
      have hu' : IsUnit g := isUnit_of_dvd_one ⟨k,by
        apply mul_left_cancel₀ hp.ne_zero
        rw [← mul_assoc, ← hk, mul_one]⟩
      have := Int.isUnit_iff.mp hu'
      unfold g at this
      rw [Int.isCoprime_iff_gcd_eq_one]; omega
    have hfu : f*c = u^2 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hp.ne_zero)
      rw [hc,hf,hu] at he
      linear_combination he
    obtain ⟨z,hz|hz⟩ := Int.sq_of_isCoprime hcf.symm hfu
    · exact ⟨z,Or.inl (by rw [hf,hz])⟩
    · exact ⟨z,Or.inr (by rw [hf,hz,mul_neg])⟩
  · have hb := hp.coprime_iff_not_dvd.mpr h
    have hc : IsCoprime b F := by
      have h1 := Int.gcd_dvd_left b F
      have h2 := hg _ h1 (Int.gcd_dvd_right b F)
      have := Int.isUnit_iff.mp (hb.isUnit_of_dvd' h2 h1)
      rw [Int.isCoprime_iff_gcd_eq_one]; omega
    exact Or.inl ⟨hb, Int.sq_of_isCoprime hc.symm ((mul_comm _ _).trans he)⟩

theorem coord_nonzero {a b : ℤ} (hc : IsCoprime a b)
    (hz : 1 < a^2+b^2) : a ≠ 0 := by
  rintro rfl
  have := Int.isUnit_iff.mp (hc.symm.isUnit_of_dvd (dvd_zero b))
  rcases this with rfl|rfl <;> norm_num at hz

theorem parity_pair {a b : ℤ} (ho : Odd (a^2+b^2)) :
    (a % 2 = 0 ∧ b % 2 = 1) ∨ (a % 2 = 1 ∧ b % 2 = 0) := by
  rw [Int.odd_iff] at ho
  by_cases ha : a % 2 = 1 <;> by_cases hb : b % 2 = 1
  · have := odd_sq8 ha; have := odd_sq8 hb; omega
  · omega
  · omega
  · have := even_sq4 (x:=a) (by omega); have := even_sq4 (x:=b) (by omega); omega

theorem fifth_form {a b t : ℤ} (hc : IsCoprime a b) (ho : Odd (a^2+b^2))
    (hz : 1 < a^2+b^2) (ht : 1 < t)
    (hg : ∀ d : ℤ, d ∣ b → d ∣ 5*a^4 - 10*a^2*b^2 + b^4 → d ∣ 5)
    (he : b * (5*a^4 - 10*a^2*b^2 + b^4) = t^2) : False := by
  have ha := coord_nonzero hc hz
  have hb : b ≠ 0 := by
    intro h
    apply pow_ne_zero 2 (show t ≠ 0 by omega)
    rw [← he,h]
    ring
  have h8 := parity_pair ho
  have hp : 4 ∣ a^2*b^2 := by
    rw [← mul_pow]
    have : 2 ∣ a*b := by
      rcases h8 with h|h
      · exact dvd_mul_of_dvd_left (by omega) _
      · exact dvd_mul_of_dvd_right (by omega) _
    exact pow_dvd_pow_of_dvd this 2
  have hd : 5 ∣ b → 5 ∣ 5*a^4-10*a^2*b^2+b^4 := by
    intro h
    exact dvd_add (dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (by decide) _) _)) (dvd_pow h (by decide))
  rcases signed_split pFive hg hd he with ⟨h5,z,hz'⟩|⟨⟨c,rfl⟩,z,hz'⟩
  · have := sq8 z
    rw [mul_assoc 10] at hz'
    rcases h8 with ⟨h1,h2⟩|⟨h1,h2⟩
    · have := even_four8 h1
      have := odd_four8 h2
      apply p5_descent 1 b a z (Or.inl rfl) hc.symm h5 ha h1
      rw [mul_assoc (10*1),mul_comm (b^2) (a^2)]
      omega
    · have := odd_four8 h1
      have := even_four8 h2
      omega
  · have := sq8 z
    rw [mul_assoc 10] at hz'
    rcases h8 with ⟨h1,h2⟩|⟨h1,h2⟩
    · have := even_four8 h1
      have := odd_four8 h2
      omega
    · have := odd_four8 h1
      have := even_four8 h2
      have hf := hz'.resolve_right (by omega)
      apply p5_descent 5 a c z (Or.inr rfl) hc.of_mul_right_right
        hc.of_mul_right_left.symm (right_ne_zero_of_mul hb) (by omega)
      apply mul_left_cancel₀ (show (5:ℤ) ≠ 0 by decide)
      linear_combination -hf


-- In each of the two descents the new denominator divides a third of the old one.
end FctQuarticProof
