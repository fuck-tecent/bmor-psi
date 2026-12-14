import Mathlib
import Conjectures.Goldbach.MontgomeryVaughan1973ExplicitBrunTitchmarsh
import Conjectures.Goldbach.RosserSchoenfeld1962ExplicitPiBounds

namespace NearEqualPrimeSources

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

private theorem global_count (X : ℝ) (hx : 2000000000 ≤ X) :
    ((primes X).card:ℝ) ≤ (4/3:ℝ)*X/Real.log X := by
  classical
  let n := ⌊X⌋₊
  have hn : 2^20 ≤ n := Nat.le_floor (by norm_num; linarith)
  have h17 : 17 ≤ n := by omega
  have hn1 : 1 < (n:ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hxlog : 0 < Real.log X := Real.log_pos (by linarith)
  have hnlog : 0 < Real.log (n:ℝ) := Real.log_pos hn1
  have hNX : (n:ℝ) ≤ X := Nat.floor_le (by linarith)
  have hXN : X ≤ 2*(n:ℝ) := by linarith [Nat.lt_floor_add_one X]
  have hl20 : 20*Real.log 2 ≤ Real.log (n:ℝ) := by
    have le : (2:ℝ)^20 ≤ (n:ℝ) := by exact_mod_cast hn
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by positivity) le
  have hxl : Real.log X ≤ Real.log 2 + Real.log (n:ℝ) := by
    rw [← Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by linarith : (n:ℝ) ≠ 0)]
    exact Real.log_le_log (by linarith) hXN
  obtain ⟨_,hcount⟩ := Conjectures.Goldbach.RosserSchoenfeld1962ExplicitPiBounds n h17
  have same : primes X = (Finset.Icc 2 n).filter Nat.Prime := by
    ext v
    simp only [primes, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨_,h⟩,pv⟩
      exact ⟨⟨pv.two_le,h⟩,pv⟩
    · rintro ⟨⟨_,h⟩,pv⟩
      exact ⟨⟨pv.one_le,h⟩,pv⟩
  have cr : ((primes X).card:ℝ) ≤ (125506:ℝ)/100000*((n:ℝ)/Real.log (n:ℝ)) := by
    rw [same]
    convert hcount.le using 2
    congr 1
    ext v
    simp
  apply cr.trans
  calc
    _ ≤ (125506:ℝ)/100000*(X/Real.log (n:ℝ)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hNX hnlog.le) (by norm_num)
    _ = ((125506:ℝ)/100000*X)/Real.log (n:ℝ) := by ring
    _ ≤ _ := by
      apply (div_le_div_iff₀ hnlog hxlog).2
      have b : (125506:ℝ)/100000 * Real.log X ≤ (4/3:ℝ)*Real.log (n:ℝ) := by linarith
      nlinarith [mul_nonneg (sub_nonneg.mpr b) (by linarith : 0 ≤ X)]

private theorem analytic_budget (N X Y : ℝ) (hX : 2000000000 ≤ X)
    (hsq : X^2 = N) (hY : Y = X/48000) :
    ((4/3:ℝ)*X/Real.log X)*(2*Y/Real.log Y) ≤ N/(2000*(Real.log N)^2) := by
  have hx : 0 < Real.log X := Real.log_pos (by linarith)
  have hy : 40000 ≤ Y := by rw [hY]; linarith
  have hy' : 0 < Real.log Y := Real.log_pos (by linarith)
  have hxy : 48000*Y=X := by rw [hY]; ring
  have h5 : (48000:ℝ)^4 ≤ Y^5 :=
    (by norm_num : (48000:ℝ)^4 ≤ 40000^5).trans (pow_le_pow_left₀ (by norm_num) hy 5)
  have h9 : X^4 ≤ Y^9 := by
    calc
      X^4 = 48000^4 * Y^4 := by rw [←hxy]; ring
      _ ≤ Y^5 * Y^4 := mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = _ := by ring
  have hl : 4*Real.log X ≤ 9*Real.log Y := by
    simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log (by positivity) h9
  have hlN : Real.log N = 2 * Real.log X := by rw [← hsq,Real.log_pow]; norm_num
  have hu : 2*Y/Real.log Y ≤ ((9/2:ℝ)*Y)/Real.log X := by
    apply (div_le_div_iff₀ hy' hx).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (by linarith : 0 ≤ Y)]
  calc
    _ ≤ ((4/3:ℝ)*X/Real.log X)*(((9/2:ℝ)*Y)/Real.log X) :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    _ = _ := by rw [hlN,← hsq,hY]; field_simp; ring

end NearEqualPrimeSources

theorem Conjectures.Goldbach.AlpogeLiuChenPrimeSourceNearEqualSemiprimeBudget : (by
  classical
  exact
    ∀ N : ℕ, 4*10^18 ≤ N → Even N →
      let nearEqualSources := (Finset.Ico 2 N).filter fun p =>
        p.Prime ∧ ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≤ q ∧
          p+r*q = N ∧ 50000*q ≤ 50001*r
      (nearEqualSources.card : ℝ) ≤ (N : ℝ)/(2000*(Real.log (N : ℝ))^2)) := by

  classical
  intro N hN _
  dsimp only
  let X := Real.sqrt (N:ℝ)
  let Y := X/48000
  have N0 : 0 ≤ (N:ℝ) := Nat.cast_nonneg N
  have hsq : X^2 = (N:ℝ) := Real.sq_sqrt N0
  have big : (4000000000000000000:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hx : 2000000000 ≤ X := (Real.le_sqrt (by norm_num) N0).2 (by norm_num; linarith)
  have hy : 1 < Y := by dsimp [Y]; linarith
  let S := NearEqualPrimeSources.primes X
  let W := fun r : ℕ => NearEqualPrimeSources.window ((r:ℝ)-1) Y
  let E := (Finset.Ico 2 N).filter (fun p : ℕ =>
    p.Prime ∧ ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≤ q ∧ p+r*q=N ∧ 50000*q ≤ 50001*r)
  have inc : E ⊆ S.biUnion (fun r => (W r).image (fun q => N-r*q)) := by
    intro p hp
    simp only [E,Finset.mem_filter] at hp
    obtain ⟨_,_,r,q,hr,hq,hrq,hprod,hratio⟩ := hp
    have r2 : r^2 ≤ N :=
      calc r^2 = r*r := pow_two _
           _ ≤ r*q := Nat.mul_le_mul_left r hrq
           _ ≤ N := by omega
    have rs : (r:ℝ) ≤ X := (Real.le_sqrt (by positivity) N0).2 (by exact_mod_cast r2)
    refine Finset.mem_biUnion.mpr ⟨r,(NearEqualPrimeSources.mem_primes hr).2 rs,
      Finset.mem_image.mpr ⟨q,?_,by omega⟩⟩
    apply Finset.mem_sdiff.mpr
    constructor
    · apply (NearEqualPrimeSources.mem_primes hq).2
      have narrow : 50000*(q:ℝ) ≤ 50001*(r:ℝ) := by exact_mod_cast hratio
      dsimp only [Y]
      linarith
    · intro h
      have hq' := (NearEqualPrimeSources.mem_primes hq).1 h
      have : (r:ℝ) ≤ q := by exact_mod_cast hrq
      linarith
  have bound : (E.card:ℝ) ≤ (∑ r ∈ S, (W r).card : ℕ) := by
    exact_mod_cast ((Finset.card_le_card inc).trans (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun r hr => Finset.card_image_le)))
  push_cast at bound
  change (E.card:ℝ) ≤ _
  calc
    _ ≤ ∑ r ∈ S, ((W r).card:ℝ) := bound
    _ ≤ ∑ _r ∈ S, 2*Y/Real.log Y := by
      apply Finset.sum_le_sum
      intro r hr
      have pp : r.Prime := (Finset.mem_filter.mp hr).2
      have ppos : (1:ℝ) ≤ r := by exact_mod_cast pp.one_le
      exact NearEqualPrimeSources.window_bound _ _ (by linarith) hy
    _ = (S.card:ℝ)*(2*Y/Real.log Y) := by simp
    _ ≤ ((4/3:ℝ)*X/Real.log X)*(2*Y/Real.log Y) :=
      mul_le_mul_of_nonneg_right (NearEqualPrimeSources.global_count X hx)
        (by positivity [Real.log_pos hy])
    _ ≤ _ := NearEqualPrimeSources.analytic_budget _ _ _ hx hsq rfl
