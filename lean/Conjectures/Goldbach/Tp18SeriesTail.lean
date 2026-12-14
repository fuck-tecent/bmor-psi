import Mathlib
import Conjectures.Goldbach.Tp18Crt
import Conjectures.Goldbach.Tp18Stability
import Conjectures.Goldbach.Tp18GoodPrimeError
import Conjectures.Goldbach.Tp18FourierDivisors
import Conjectures.Goldbach.DivisorCountSubpower
import Conjectures.Goldbach.Tp18SeriesTail.TpMult
import Conjectures.Goldbach.Tp18SeriesTail.TpPoint
import Conjectures.Goldbach.Tp18SeriesTail.TpSum
import Conjectures.Goldbach.Tp18SeriesTail.TpDecay
import Conjectures.Goldbach.Tp18SeriesTail.TpBound
import Conjectures.Goldbach.Tp18SeriesTail.TpGood

/- OurGoldbachProofs, manuscript 18, section 2, equation (2.1), revision 66d7489e.
Invert the local divisor identity. Group the resulting majorant by gcd with N
after bounding its Euler factors, allowing a loss of q to a small positive power.
Only the final divisor count depends on N. -/
namespace TpT

theorem pp (B : ℕ) (hB : 8 ≤ B) (G : ℕ → Bool → ℤ → ℚ)
    (hper : ∀ m : ℕ, 0 < m → ∀ j N, G m j N = G m j (N % (m:ℤ))) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (j : Bool) (N : ℕ),
      G 1 j N = 1 →
      (∀ p : ℕ, p.Prime → B < p →
        |G p j N-1-(if (p:ℤ) ∣ (N:ℤ) then 1/(p:ℚ) else 0)| ≤ 12/(p:ℚ)^2) →
      (∀ p : ℕ, p.Prime → 2 < p → ∀ e : ℕ, 1 ≤ e → G (p^e) j N = G p j N) →
      (∀ e : ℕ, 3 ≤ e → G (2^e) j N = G 8 j N) →
      ∀ p : ℕ, p.Prime → ∀ k : ℕ,
        ‖(G (p^(k+1)) j N:ℂ)-(G (p^k) j N:ℂ)‖ * ((p^(k+1) : ℕ) : ℝ)^2 ≤
          K * (Nat.gcd (p^(k+1)) N : ℝ) := by
  obtain ⟨L,hL,hb⟩ := bound G hper B
  let K := max (13:ℝ) ((L+L)*(B:ℝ)^2)
  have hk : 13 ≤ K := le_max_left _ _
  refine ⟨K,by linarith,?_⟩
  intro j N h1 herr ho he p hp k
  have hp0 := hp.pos
  have hq : 0 < p^(k+1) := by positivity
  have hg : (1:ℝ) ≤ (Nat.gcd (p^(k+1)) N:ℝ) := by exact_mod_cast Nat.gcd_pos_of_pos_left N hq
  by_cases hsmall : p^(k+1) ≤ B
  · have hn : p^k ≤ B := le_trans (Nat.pow_le_pow_right hp0 (Nat.le_succ k)) hsmall
    have hu : ((p^(k+1) : ℕ):ℝ) ≤ (B:ℝ) := by exact_mod_cast hsmall
    apply le_trans _ (le_mul_of_one_le_right (by linarith : 0 ≤ K) hg)
    apply le_trans _ (le_max_right _ _)
    exact mul_le_mul ((norm_sub_le _ _).trans (add_le_add (hb _ hq hsmall j N)
      (hb _ (by positivity) hn j N))) (pow_le_pow_left₀ (by positivity) hu _) (sq_nonneg _) (by positivity)
  cases k with
  | zero =>
    simp only [zero_add,pow_one,pow_zero,h1,Rat.cast_one] at *
    exact (good p hp N (G p j N) (herr p hp (by omega))).trans
      (mul_le_mul_of_nonneg_right hk (by positivity))
  | succ k =>
    have eq : G (p^(k+1+1)) j N = G (p^(k+1)) j N := by
      rcases hp.eq_two_or_odd with h | h
      · subst p
        have h3 : 3 ≤ k+1 := by
          by_contra! hn
          have hle : 2^(k+1+1) ≤ (2:ℕ)^3 := Nat.pow_le_pow_right (by decide) (by omega)
          exact hsmall (hle.trans hB)
        exact (he _ (by omega)).trans (he _ h3).symm
      have h2 : 2 < p := by have := hp.two_le;omega
      exact (ho p hp h2 _ (by omega)).trans (ho p hp h2 _ (by omega)).symm
    rw [eq,sub_self,norm_zero,zero_mul]
    exact mul_nonneg (by linarith) (by positivity)

end TpT

namespace TpT
open Finset

theorem tail (σ ε δ K : ℝ) (hσ : 0 < σ) (hε : 0 < ε) (hk : 0 < K)
    (hd : 1 < 2-δ-σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : ℕ → ℂ) (N : ℕ), 0 < N →
      (∀ n : ℕ, 0 < n → ‖A n‖ * (n:ℝ)^2 ≤ K * (n:ℝ)^δ * (Nat.gcd n N : ℝ)) →
      ∀ T : ℕ, 1 ≤ T → ∃ L : ℝ, HasSum (fun q : ℕ => if T < q then ‖A q‖ else 0) L ∧
        L ≤ C * (T : ℝ)^(-σ) * (N : ℝ)^ε := by
  obtain ⟨D,hD,hb⟩ := major _ hd
  obtain ⟨R,hR,hr⟩ := Conjectures.Goldbach.DivisorCountSubpower ε hε
  refine ⟨K*D*R,by positivity,?_⟩
  intro A N hn ha T ht
  let u := fun q : ℕ => if T < q then ‖A q‖ else 0
  have h0 : ∀ q, 0 ≤ u q := by intro q;dsimp [u];split <;> positivity
  have h : ∀ S : Finset ℕ, ∑ q ∈ S, u q ≤ (K*D*R)*(T:ℝ)^(-σ)*(N:ℝ)^ε := by
    intro S
    calc
      _ ≤ ∑ q ∈ S, K*(T:ℝ)^(-σ)*((Nat.gcd q N:ℝ)/(q:ℝ)^(2-δ-σ)) := by
        apply sum_le_sum
        intro q _
        dsimp only [u]
        split
        · next hq => exact decay q T ht hq σ δ K _ _ hσ (norm_nonneg _) (ha q (by omega))
        · positivity
      _ ≤ K*(T:ℝ)^(-σ)*(D*(N.divisors.card:ℝ)) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hb N hn S) (by positivity)
      _ ≤ K*(T:ℝ)^(-σ)*(D*(R*(N:ℝ)^ε)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hr N hn) hD.le) (by positivity)
      _ = _ := by ring
  have hs := summable_of_sum_le (f:=u) h0 h
  exact ⟨_,hs.hasSum,hs.tsum_le_of_sum_le h⟩

end TpT

set_option maxHeartbeats 1800000 in
theorem Conjectures.Goldbach.Tp18SeriesTail : (by
  classical
  exact
    ∀ c d : ℤ, 0 < c → 0 < d → Int.gcd c d = 1 →
    let S := fun (m : ℕ) (a : ℤ) =>
      (((Finset.range m) ×ˢ (Finset.range m)).filter (fun x =>
        Nat.Coprime x.1 m ∧ Int.ModEq (m : ℤ) (c*x.1^2 + d*x.2^2) a)).card
    let w := fun (m : ℕ) (a : ℤ) => if Int.gcd a m = 1 then (S m a : ℚ) else 0
    let R := fun (m : ℕ) (a : ℤ) => w m a / (∑ x ∈ Finset.range m, w m x)
    let G := fun (m : ℕ) (j : Bool) (N : ℤ) =>
      (m : ℚ) * ∑ a ∈ Finset.range m, R m a *
        (if j then R m (N-a) else if Int.gcd (N-a) m = 1 then 1/(Nat.totient m : ℚ) else 0)
    let V := fun (q : ℕ) (j : Bool) (a : ℤ) => if j then R q a
      else if Int.gcd a q = 1 then (1 : ℚ)/(Nat.totient q : ℚ) else 0
    let H := fun (q : ℕ) (f : ℤ → ℚ) (b : ℕ) =>
      ∑ a ∈ Finset.range q, (f a : ℂ) * Complex.exp
        (2 * Real.pi * Complex.I * a * b / (q : ℂ))
    let A := fun (q : ℕ) (j : Bool) (N : ℤ) =>
      ∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
        H q (R q) b * H q (V q j) b *
          Complex.exp (-2 * Real.pi * Complex.I * b * N / (q : ℂ))
    ∀ σ ε : ℝ, 0 < σ → σ < 1 → 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ (j : Bool) (N : ℤ), 0 < N → ∀ T : ℕ, 1 ≤ T →
      ∃ L : ℝ, HasSum (fun q : ℕ => if T < q then ‖A q j N‖ else 0) L ∧
        L ≤ C * (T : ℝ)^(-σ) * (N : ℝ)^ε) := by
  intro c d hc hd hcd S w R G V H A σ ε hσ hs hε
  have hper : ∀ m : ℕ, 0 < m → ∀ j N, G m j N = G m j (N % (m:ℤ)) := by
    intro m hm j N
    have hg (a b : ℤ) (h : Int.ModEq m a b) : Int.gcd a m = Int.gcd b m := by
      rw [← Int.gcd_emod a m, ← Int.gcd_emod b m, show a % m = b % m from h]
    have hR (a b : ℤ) (h : Int.ModEq m a b) : R m a = R m b := by
      have hw : w m a = w m b := by
        dsimp only [w,S]
        simp_rw [hg a b h, show ∀ x : ℤ, Int.ModEq m x a ↔ Int.ModEq m x b from
          fun x => ⟨fun H => H.trans h, fun H => H.trans h.symm⟩]
      dsimp only [R]
      rw [hw]
    dsimp only [G]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    have h := (Int.mod_modEq N (m:ℤ)).symm.sub (Int.ModEq.refl (x:ℤ))
    rw [hR _ _ h,hg _ _ h]
  have h1 (j : Bool) (N : ℤ) : G 1 j N = 1 := by
    have hs1 (a : ℤ) : S 1 a = 1 := by
      simp [S,Finset.range_one,Int.ModEq]
    have hw1 (a : ℤ) : w 1 a = 1 := by simp [w,hs1]
    have hr1 (a : ℤ) : R 1 a = 1 := by simp [R,hw1]
    cases j <;> simp [G,hr1]
  let B := (c*d).natAbs + 8
  obtain ⟨K,hK,hpp⟩ := TpT.pp B (by dsimp [B];omega) G hper
  let δ := (1-σ)/2
  have hδ : 0 < δ := by dsimp [δ];linarith
  obtain ⟨P,hP,hpoint⟩ := TpT.point K δ hK hδ
  obtain ⟨C,hC,htail⟩ := TpT.tail σ ε δ P hσ hε hP (by dsimp [δ];linarith)
  refine ⟨C,hC,?_⟩
  intro j N hN
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, N = (n:ℤ) := ⟨N.toNat,by omega⟩
  have hn : 0 < n := by omega
  let f := fun q : ℕ => A q j n
  have h0 : f 0 = 0 := by simp [f,A]
  have hq : ∀ q : ℕ, 0 < q → ∑ m ∈ q.divisors, f m = (G q j n:ℂ) :=
    fun q h => Conjectures.Goldbach.Tp18FourierDivisors c d hc hd hcd q h j n
  have hm : ∀ u v : ℕ, 0 < u → 0 < v → u.Coprime v →
      (G (u*v) j n:ℂ) = (G u j n:ℂ) * (G v j n:ℂ) := by
    intro u v hu hv h
    rw [← Rat.cast_mul]
    exact congrArg (fun z : ℚ => (z:ℂ)) (Conjectures.Goldbach.Tp18Crt c d hc hd hcd u v hu hv h j n)
  obtain ⟨hf1,hfm,hfp⟩ := TpT.mult f (fun q => (G q j n:ℂ)) h0 (by rw [h1,Rat.cast_one]) hq hm
  have herr : ∀ p : ℕ, p.Prime → B < p →
      |G p j n-1-(if (p:ℤ) ∣ (n:ℤ) then 1/(p:ℚ) else 0)| ≤ 12/(p:ℚ)^2 := by
    intro p hp hb
    dsimp [B] at hb
    have hnd : ¬ (p:ℤ) ∣ c*d := by
      intro hdv
      have hdiv : p ∣ (c*d).natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hdv
      have := Nat.le_of_dvd (Int.natAbs_pos.mpr (mul_pos hc hd).ne') hdiv
      omega
    exact Conjectures.Goldbach.Tp18GoodPrimeError c d hc hd hcd p hp (by omega) hnd j n
  obtain ⟨ho,he,_⟩ := Conjectures.Goldbach.Tp18Stability c d hc hd hcd j n
  have pe := hpp j n (h1 j n) herr ho he
  have hbound := hpoint f n hf1 hfm (by
    intro p hp k
    rw [hfp p hp k]
    exact pe p hp k)
  simpa only [Int.cast_natCast] using htail f n hn hbound
