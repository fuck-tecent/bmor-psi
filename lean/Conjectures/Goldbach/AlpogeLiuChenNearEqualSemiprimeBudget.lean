import Mathlib
import Conjectures.Goldbach.MontgomeryVaughan1973ExplicitBrunTitchmarsh

namespace NearEqualSemiprimes

private noncomputable def primes (x : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime

private noncomputable def window (x y : ℝ) : Finset ℕ := primes (x+y) \ primes x

private theorem prime_count (x : ℝ) :
    AnalyticNumberTheory.PrimeDistribution.piAP x 1 0 = ((primes x).card : ℝ) := by
  simp [AnalyticNumberTheory.PrimeDistribution.piAP,
    AnalyticNumberTheory.PrimeDistribution.primeCountingAP,primes,Nat.ModEq,Nat.mod_one]

private theorem mem_primes {p : ℕ} {x : ℝ} (hp : p.Prime) :
    p ∈ primes x ↔ (p:ℝ) ≤ x := by
  simp only [primes,Finset.mem_filter,Finset.mem_Icc,hp,and_true,
    hp.one_le, true_and]
  exact Nat.le_floor_iff' hp.ne_zero

private theorem window_bound (x y : ℝ) (hx : 0 ≤ x) (hy : 1 < y) :
    ((window x y).card:ℝ) ≤ 2*y / Real.log y := by
  have sub : primes x ⊆ primes (x+y) := by
    intro p hp
    have pp := (Finset.mem_filter.mp hp).2
    exact (mem_primes pp).2 (by linarith [(mem_primes pp).1 hp])
  have h := AnalyticNumberTheory.SieveMethods.brun_titchmarsh_two
    (x:=x) (y:=y) (q:=1) (a:=0) hx (by decide) (by simpa using hy)
  rw [prime_count,prime_count] at h
  rw [window,Finset.card_sdiff_of_subset sub,Nat.cast_sub (Finset.card_le_card sub)]
  simpa using h

private theorem entire_bound (x : ℝ) (hx : 1 < x) : ((primes x).card:ℝ) ≤ 2*x / Real.log x := by
  have h := window_bound 0 x le_rfl hx
  have hp : primes 0 = ∅ := by simp [primes]
  simpa only [window,zero_add,hp,Finset.sdiff_empty] using h

private theorem analytic_budget (N X Y : ℝ) (hX : 2000000000 ≤ X)
    (hsq : X^2 = N) (hY : Y = X/96000) :
    (2*X/Real.log X)*(2*Y/Real.log Y) ≤ N/(2000*(Real.log N)^2) := by
  have hx : 0 < Real.log X := Real.log_pos (by linarith)
  have hy : 1000 ≤ Y := by rw [hY]; linarith
  have hy' : 0 < Real.log Y := Real.log_pos (by linarith)
  have hxy : 96000*Y=X := by rw [hY]; ring
  have h2 : 96000 ≤ Y^2 := by nlinarith [sq_nonneg (Y-1000)]
  have h3 : X ≤ Y^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr h2) (by linarith : 0 ≤ Y)]
  have hl : Real.log X ≤ 3*Real.log Y := by
    simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log (by linarith) h3
  have hlN : Real.log N = 2 * Real.log X := by rw [← hsq,Real.log_pow]; norm_num
  have hu : 2*Y/Real.log Y ≤ 6*Y/Real.log X := by
    apply (div_le_div_iff₀ hy' hx).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (by linarith : 0 ≤ Y)]
  calc
    _ ≤ (2*X/Real.log X)*(6*Y/Real.log X) :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    _ = _ := by rw [hlN,← hsq,hY]; field_simp; ring

end NearEqualSemiprimes

theorem Conjectures.Goldbach.AlpogeLiuChenNearEqualSemiprimeBudget : (by
  classical
  exact
    ∀ N : ℕ, 4*10^18 ≤ N →
      let nearEqual := (Finset.Ico 2 N).filter fun m =>
        ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≤ q ∧ r*q = m ∧ 100000*q ≤ 100001*r
      (nearEqual.card : ℝ) ≤ (N : ℝ)/(2000*(Real.log (N : ℝ))^2)) := by
  classical
  intro N hN
  dsimp only
  let X := Real.sqrt (N:ℝ)
  let Y := X/96000
  have N0 : 0 ≤ (N:ℝ) := Nat.cast_nonneg N
  have hsq : X^2 = (N:ℝ) := Real.sq_sqrt N0
  have big : (4000000000000000000:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hx : 2000000000 ≤ X := (Real.le_sqrt (by norm_num) N0).2 (by norm_num; linarith)
  have hy : 1 < Y := by dsimp [Y]; linarith
  let S := NearEqualSemiprimes.primes X
  let W := fun r : ℕ => NearEqualSemiprimes.window ((r:ℝ)-1) Y
  have inc : ((Finset.Ico 2 N).filter fun m =>
      ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≤ q ∧ r*q = m ∧ 100000*q ≤ 100001*r) ⊆
      S.biUnion (fun r => (W r).image (r*·)) := by
    intro m hm
    obtain ⟨hm,r,q,hr,hq,hrq,hprod,ht⟩ := Finset.mem_filter.mp hm
    have hmN := (Finset.mem_Ico.mp hm).2
    have r2 : r^2 ≤ N := by
      calc r^2 = r*r := pow_two _
           _ ≤ r*q := Nat.mul_le_mul_left r hrq
           _ ≤ N := hprod ▸ Nat.le_of_lt hmN
    have rs : (r:ℝ) ≤ X := (Real.le_sqrt (by positivity) N0).2 (by exact_mod_cast r2)
    refine Finset.mem_biUnion.mpr ⟨r,(NearEqualSemiprimes.mem_primes hr).2 rs,
      Finset.mem_image.mpr ⟨q,?_,hprod⟩⟩
    apply Finset.mem_sdiff.mpr
    constructor
    · apply (NearEqualSemiprimes.mem_primes hq).2
      have hratio : 100000*(q:ℝ) ≤ 100001*(r:ℝ) := by exact_mod_cast ht
      dsimp only [Y]
      linarith
    · intro h
      have hq' := (NearEqualSemiprimes.mem_primes hq).1 h
      have : (r:ℝ) ≤ q := by exact_mod_cast hrq
      linarith
  have bound : (((Finset.Ico 2 N).filter fun m =>
      ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≤ q ∧ r*q = m ∧ 100000*q ≤ 100001*r).card : ℝ) ≤
      (∑ r ∈ S, (W r).card : ℕ) := by
    exact_mod_cast ((Finset.card_le_card inc).trans (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun r hr => Finset.card_image_le)))
  push_cast at bound
  calc
    _ ≤ ∑ r ∈ S, ((W r).card:ℝ) := bound
    _ ≤ ∑ _r ∈ S, 2*Y/Real.log Y := by
      apply Finset.sum_le_sum
      intro r hr
      have pp : r.Prime := (Finset.mem_filter.mp hr).2
      have ppos : (1:ℝ) ≤ r := by exact_mod_cast pp.one_le
      exact NearEqualSemiprimes.window_bound _ _ (by linarith) hy
    _ = (S.card:ℝ)*(2*Y/Real.log Y) := by simp
    _ ≤ (2*X/Real.log X)*(2*Y/Real.log Y) :=
      mul_le_mul_of_nonneg_right (NearEqualSemiprimes.entire_bound X (by linarith))
        (by positivity [Real.log_pos hy])
    _ ≤ _ := NearEqualSemiprimes.analytic_budget _ _ _ hx hsq rfl
