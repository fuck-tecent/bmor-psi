import Mathlib

noncomputable section
namespace LinEval
open Polynomial

private def lin (u v : ℤ) : Polynomial ℤ := C u * X + C v

private lemma cop (u v : ℤ) (p : ℕ) (hp : p.Prime) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (he : u+v = (p:ℤ)) : IsCoprime u v := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  have hd : (↑(Int.gcd u v) : ℤ) ∣ (p:ℤ) := by
    rw [← he]
    exact dvd_add (Int.gcd_dvd_left u v) (Int.gcd_dvd_right u v)
  have hn : Int.gcd u v ∣ p := by exact_mod_cast hd
  rcases (Nat.dvd_prime hp).mp hn with h | h
  · exact h
  · have hle := Int.le_of_dvd (show 0 < u by omega) (Int.gcd_dvd_left u v)
    omega

private lemma linIrr (u v : ℤ) (hu : 1 ≤ u) (hc : IsCoprime u v) : Irreducible (lin u v) :=
  Polynomial.irreducible_C_mul_X_add_C (by omega : u ≠ 0) hc.isRelPrime

private lemma splitLin (p q : ℕ) (a b : ℤ) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (he : (p:ℤ)+q = a+b) :
    ∃ u v x y : ℤ, 1 ≤ u ∧ 1 ≤ v ∧ 1 ≤ x ∧ 1 ≤ y ∧
      u+v = p ∧ x+y = q ∧ u+x = a ∧ v+y = b := by
  let u := min ((p:ℤ)-1) (a-1)
  exact ⟨u, p-u, a-u, q-(a-u), by omega⟩

private lemma posEval (g : Polynomial ℤ) (hd : g.natDegree = 1) (h1 : 1 ≤ g.coeff 1)
    (h0 : 1 ≤ g.coeff 0) : 2 ≤ Polynomial.eval 1 g := by
  rw [Polynomial.eval_eq_sum_range, hd]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, one_pow, mul_one]
  omega

private lemma linData (u v : ℤ) (p : ℕ) (hp : p.Prime) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (he : u+v = (p:ℤ)) :
    (lin u v).natDegree = 1 ∧ 1 ≤ (lin u v).coeff 1 ∧ 1 ≤ (lin u v).coeff 0 ∧
      (Polynomial.eval 1 (lin u v)).natAbs.Prime := by
  unfold lin
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [natDegree_add_C, natDegree_C_mul_X u (by omega)]
  · rw [coeff_add, coeff_C_mul_X, coeff_C]
    simpa using hu
  · simpa [coeff_C_mul_X, coeff_C] using hv
  · simpa [he] using hp

private lemma odds (m p q : ℕ) (hm : 3 ≤ m) (hp : p.Prime) (hq : q.Prime)
    (he : p+q = 2*m) : Odd p ∧ Odd q := by
  have hp' := hp.eq_two_or_odd
  have hq' := hq.eq_two_or_odd
  exact ⟨hp.eq_two_or_odd'.resolve_left (by omega), hq.eq_two_or_odd'.resolve_left (by omega)⟩

end LinEval
end

open LinEval

theorem Conjectures.Goldbach.AgfPolyPrimeEvalOneLinearGoldbachEquiv : (
by
  classical
  exact ∀ m : ℕ, 3 ≤ m →
    ((∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p + q = 2 * m) ↔
      (∀ a b : ℤ, 2 ≤ a → 2 ≤ b → a + b = 2 * (m : ℤ) →
        ∃ g h : Polynomial ℤ,
          g.natDegree = 1 ∧ h.natDegree = 1 ∧
          1 ≤ g.coeff 1 ∧ 1 ≤ g.coeff 0 ∧ 1 ≤ h.coeff 1 ∧ 1 ≤ h.coeff 0 ∧
          Irreducible g ∧ Irreducible h ∧
          (Polynomial.eval 1 g).natAbs.Prime ∧ (Polynomial.eval 1 h).natAbs.Prime ∧
          g + h = Polynomial.C a * Polynomial.X + Polynomial.C b))
) := by
  intro m hm
  constructor
  · rintro ⟨p,q,hp,hq,_,_,hs⟩ a b ha hb he
    obtain ⟨u,v,x,y,hu,hv,hx,hy,hp',hq',ha',hb'⟩ :=
      splitLin p q a b hp.two_le hq.two_le ha hb (by omega)
    obtain ⟨du,gu,gv,evp⟩ := linData u v p hp hu hv hp'
    obtain ⟨dx,gx,gy,evq⟩ := linData x y q hq hx hy hq'
    refine ⟨lin u v,lin x y,du,dx,gu,gv,gx,gy,
      linIrr u v hu (cop u v p hp hu hv hp'),linIrr x y hx (cop x y q hq hx hy hq'),
      evp,evq,?_⟩
    rw [← ha', ← hb', Polynomial.C_add, Polynomial.C_add]
    unfold lin
    ring
  · intro h
    obtain ⟨g,f,dg,df,g1,g0,f1,f0,_,_,pg,pf,hs⟩ :=
      h 2 (2*(m:ℤ)-2) le_rfl (by omega) (by omega)
    have hg := posEval g dg g1 g0
    have hf := posEval f df f1 f0
    have hsum := congrArg (Polynomial.eval (1:ℤ)) hs
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_one] at hsum
    have he : (Polynomial.eval 1 g).natAbs + (Polynomial.eval 1 f).natAbs = 2*m := by omega
    exact ⟨_,_,pg,pf,(odds m _ _ hm pg pf he).1,(odds m _ _ hm pg pf he).2,he⟩
