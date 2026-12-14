import Mathlib
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.Library.LinearAndWeyl

section
namespace KawadaWooley.QuinticRootFiber
noncomputable section
open Finset
open scoped Classical

def fifthRoots (G : Type*) [CommGroup G] [Fintype G] : Finset G :=
  univ.filter fun x => x^5=1

private theorem product_bound {G A B : Type*} [CommGroup G] [CommGroup A] [CommGroup B]
    [Fintype G] [Fintype A] [Fintype B] (E : G ≃* A × B) :
    (fifthRoots G).card ≤ (fifthRoots A).card * (fifthRoots B).card := by
  rw [← card_product]
  apply card_le_card_of_injOn E _ E.injective.injOn
  intro x hx
  have hx' : x^5=1 := (mem_filter.mp hx).2
  have hu : (E x)^5=1 := by rw [← map_pow,hx',map_one]
  apply mem_product.mpr
  exact ⟨mem_filter.mpr ⟨mem_univ _,congrArg Prod.fst hu⟩,mem_filter.mpr ⟨mem_univ _,congrArg Prod.snd hu⟩⟩

private theorem cyclic_bound (G : Type*) [CommGroup G] [Fintype G] [IsCyclic G] : (fifthRoots G).card ≤ 5 := by
  have h := IsCyclic.card_pow_eq_one_le (α := G) (n := 5) (by decide)
  convert h using 2
  ext x
  simp [fifthRoots]

set_option maxHeartbeats 800000 in
private theorem prime_power_bound {p : ℕ} (hp : p.Prime) (e : ℕ) [NeZero (p^e)] :
    (fifthRoots (ZMod (p^e))ˣ).card ≤ 25 := by
  by_cases h : p=2
  · subst p
    let H := Subgroup.zpowers (ZMod.unitFive : (ZMod (2^e))ˣ)
    let K := Subgroup.zpowers (-1 : (ZMod (2^e))ˣ)
    let m : H × K →* (ZMod (2^e))ˣ :=
      (H.subtype.comp (MonoidHom.fst H K)) * (K.subtype.comp (MonoidHom.snd H K))
    have hm : Function.Bijective m := ZMod.isComplement'_zpowers_unitFive_neg_one e
    have hH : (fifthRoots H).card ≤ 5 := cyclic_bound H
    have hK : (fifthRoots K).card ≤ 5 := cyclic_bound K
    exact (product_bound (MulEquiv.ofBijective m hm).symm).trans (Nat.mul_le_mul hH hK)
  · let := ZMod.isCyclic_units_of_prime_pow p hp h e
    exact (cyclic_bound (ZMod (p^e))ˣ).trans (by decide : 5 ≤ 25)

theorem fifth_roots_le_divisors (q : ℕ) [hq : NeZero q] :
    (fifthRoots (ZMod q)ˣ).card ≤ q.divisors.card ^ 5 := by
  revert hq
  induction q using Nat.recOnPosPrimePosCoprime with
  | prime_pow p e hp he =>
    intro hq
    apply (prime_power_bound hp e).trans
    simp only [Nat.divisors_prime_pow hp,card_map,card_range]
    exact (by decide : 25 ≤ 2^5).trans (Nat.pow_le_pow_left (by omega : 2 ≤ e+1) 5)
  | zero => intro h; exact (NeZero.ne (0:ℕ) rfl).elim
  | one =>
    intro _
    simpa only [Nat.divisors_one,card_singleton,one_pow] using
      (card_le_one.mpr fun a _ b _ => Subsingleton.elim a b : (fifthRoots (ZMod 1)ˣ).card ≤ 1)
  | coprime x y hx hy h ihx ihy =>
    intro _
    let : NeZero x := ⟨by omega⟩
    let : NeZero y := ⟨by omega⟩
    let E := (Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans MulEquiv.prodUnits
    rw [h.card_divisors_mul,mul_pow]
    exact (product_bound E).trans (Nat.mul_le_mul ihx ihy)

theorem fiber_card_le_fifth_roots {G : Type*} [CommGroup G] [Fintype G] (y : G) :
    (univ.filter (fun x : G => x^5=y^5)).card ≤ (fifthRoots G).card := by
  apply card_le_card_of_injOn (fun x : G => x/y) _ (div_left_injective (b := y)).injOn
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _, by rw [div_pow,(mem_filter.mp hx).2,div_self']⟩

/-- Each reduced residue has at most Oε(q^ε) fifth-power collisions, uniformly in q. -/
theorem unit_fiber_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (y : (ZMod q)ˣ),
      ((univ.filter (fun x : (ZMod q)ˣ => x^5=y^5)).card : ℝ) ≤ C*(q:ℝ)^ε := by
  obtain ⟨C,hC,h⟩ := AnalyticNumberTheory.ExponentialSums.card_divisors_le_rpow
    (show 0 < ε/5 by positivity)
  refine ⟨C^5,by positivity,?_⟩
  intro q hq y
  have hd := (fiber_card_le_fifth_roots y).trans (fifth_roots_le_divisors q)
  have hqpos := Nat.pos_of_ne_zero (NeZero.ne q)
  calc
    _ ≤ ((q.divisors.card:ℝ)^5) := by
      rw [← Nat.cast_pow,Nat.cast_le]
      convert hd using 2
      ext x
      simp
    _ ≤ (C*(q:ℝ)^(ε/5))^5 := pow_le_pow_left₀ (by positivity) (h q hqpos) _
    _ = _ := by rw [mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg _)]; norm_num

end
end KawadaWooley.QuinticRootFiber
end

section
namespace KawadaWooley.Bilinear

open Finset Polynomial AnalyticNumberTheory.ExponentialSums
noncomputable section
variable (degree : ℕ)

/-- The inner range of the large factor, conditional on the small factor. -/
def phase (α : ℝ) (lo hi : ℕ → ℕ) (m n : ℕ) : ℂ :=
  if m ∈ Ioc (lo n) (hi n) then e (α * ((m : ℝ) * n)^degree) else 0

/-- A bilinear block for the monomial phases in §§3 and 7.
Taking `lo n = P/n` and `hi n = P'/n` enforces the product cutoff. -/
def bilinear (α : ℝ) (M M' : ℕ) (T : Finset ℕ) (lo hi : ℕ → ℕ) (a b : ℕ → ℂ) : ℂ :=
  ∑ m ∈ Ioc M M', a m * ∑ n ∈ T, b n * phase degree α lo hi m n

def leftEnd (M : ℕ) (lo : ℕ → ℕ) (n k : ℕ) : ℕ := max M (max (lo n) (lo k))

def width (M M' : ℕ) (lo hi : ℕ → ℕ) (n k : ℕ) : ℕ :=
  min M' (min (hi n) (hi k)) - leftEnd M lo n k

def frequency (α : ℝ) (n k : ℕ) : ℝ := α * ((n : ℝ)^degree - (k : ℝ)^degree)

/-- The one-variable Weyl sum over the common interval of two columns. -/
def correlation (α : ℝ) (M M' : ℕ) (lo hi : ℕ → ℕ) (n k : ℕ) : ℂ :=
  let L := leftEnd M lo n k
  let W := width M M' lo hi n k
  ∑ m ∈ Ioc L (L+W), e (frequency degree α n k * (m : ℝ)^degree)

private theorem inner_correlation (α : ℝ) (M M' : ℕ) (lo hi : ℕ → ℕ) (n k : ℕ) :
    (∑ m ∈ Ioc M M', phase degree α lo hi m n * star (phase degree α lo hi m k)) =
      correlation degree α M M' lo hi n k := by
  classical
  let S := (Ioc M M').filter (fun m => m ∈ Ioc (lo n) (hi n) ∧ m ∈ Ioc (lo k) (hi k))
  have hS : S = Ioc (leftEnd M lo n k) (leftEnd M lo n k + width M M' lo hi n k) := by
    ext m
    simp only [S, mem_filter, mem_Ioc, leftEnd, width]
    omega
  dsimp only [correlation]
  rw [← hS]
  dsimp only [S]
  rw [sum_filter]
  refine sum_congr rfl fun m _ => ?_
  by_cases hn : m ∈ Ioc (lo n) (hi n) <;> by_cases hk : m ∈ Ioc (lo k) (hi k) <;>
    simp [phase, hn, hk, star_e, ← e_add, frequency]
  congr 1
  simp only [mul_pow]
  ring

private theorem square_norm_sum (T : Finset ℕ) (f : ℕ → ℂ) :
    ‖∑ n ∈ T, f n‖^2 = (∑ n ∈ T, ∑ k ∈ T, f n * star (f k)).re := by
  simp only [← Finset.mul_sum, ← Finset.sum_mul, ← star_sum]
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Cauchy's inequality and expansion of the mean square in (3.2)–(3.3).
The remaining frequencies are exactly `the differences of monomial frequencies`, on the unweighted
intersection of the two product windows. -/
theorem bilinear_square_le (α : ℝ) (M M' : ℕ) (T : Finset ℕ) (lo hi : ℕ → ℕ) (a b : ℕ → ℂ) :
    ‖bilinear degree α M M' T lo hi a b‖^2 ≤ (∑ m ∈ Ioc M M', ‖a m‖^2) *
      ∑ n ∈ T, ∑ k ∈ T, ‖b n‖ * ‖b k‖ * ‖correlation degree α M M' lo hi n k‖ := by
  classical
  let S := Ioc M M'
  let u (m : ℕ) := ∑ n ∈ T, b n * phase degree α lo hi m n
  have hfirst : ‖bilinear degree α M M' T lo hi a b‖^2 ≤ (∑ m ∈ S, ‖a m‖^2) * ∑ m ∈ S, ‖u m‖^2 := by
    calc
      _ ≤ (∑ m ∈ S, ‖a m‖ * ‖u m‖)^2 := by
        apply pow_le_pow_left₀ (norm_nonneg _)
        simpa only [bilinear, S, u, norm_mul] using norm_sum_le S (fun m => a m*u m)
      _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  apply hfirst.trans
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun _ _ => sq_nonneg _)
  have hexp : ∑ m ∈ S, ‖u m‖^2 =
      (∑ n ∈ T, ∑ k ∈ T, (b n * star (b k)) * correlation degree α M M' lo hi n k).re := by
    simp_rw [u, square_norm_sum, ← Complex.reCLM_apply, ← map_sum]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun n _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [← inner_correlation, mul_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [star_mul']
    ring
  rw [hexp]
  apply (Complex.re_le_norm _).trans
  apply (norm_sum_le _ _).trans
  exact sum_le_sum fun n _ => (norm_sum_le _ _).trans_eq (by simp only [norm_mul, norm_star])

/-- The Weyl factor for a monomial on an interval of length `W`
whose coefficient is approximated with denominator `q`. -/
def weylFactor (ε : ℝ) (W q : ℕ) : ℝ :=
  (W : ℝ)^(1+ε) * ((q : ℝ)⁻¹ + (W : ℝ)⁻¹ + (q : ℝ)*(W : ℝ)^(-(degree : ℝ)))^((2:ℝ)^(1-(degree:ℤ)))

set_option maxHeartbeats 1000000 in
/-- Weyl's inequality on the actual pairwise intersections. -/
theorem correlation_weyl (hd : 1 ≤ degree) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ) (M M' : ℕ) (lo hi : ℕ → ℕ) (n k : ℕ) (a : ℤ) (q : ℕ),
      1 ≤ q → Nat.Coprime a.natAbs q →
      |frequency degree α n k - (a : ℝ)/q| ≤ 1/(q : ℝ)^2 →
      1 ≤ width M M' lo hi n k →
      ‖correlation degree α M M' lo hi n k‖ ≤ C * weylFactor degree ε (width M M' lo hi n k) q := by
  obtain ⟨C, hC, hW⟩ := weyl_inequality hd hε
  refine ⟨C, hC, ?_⟩
  intro α M M' lo hi n k a q hq hcop herr hwidth
  let F := Polynomial.monomial degree (frequency degree α n k)
  have hdeg : F.natDegree ≤ degree := natDegree_monomial_le _
  have he := hW F hdeg a q hq hcop (by simpa [F] using herr)
    (leftEnd M lo n k) (width M M' lo hi n k) hwidth
  simpa only [F, Polynomial.eval_monomial, correlation, weylFactor, mul_assoc] using he

end
end KawadaWooley.Bilinear
end
