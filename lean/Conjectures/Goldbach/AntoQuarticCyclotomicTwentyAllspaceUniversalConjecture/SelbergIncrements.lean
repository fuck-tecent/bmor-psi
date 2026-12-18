import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.RealBound
import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.Analytic
import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.Principal

/-!
Orthogonal increments of the ideal Selberg weights. The finite basis and
its orthogonality come from the adaptation of @zhengjieji's seventh
cyclotomic proof (108bb05fa, Apache License 2.0).
-/

open Seven NumberField CMGold Filter Finset
open scoped Classical BigOperators
noncomputable section
namespace Twenty

variable {A S : Finset (Ideal O)} {D E F H : ℕ}

lemma selPack_mono (A : Finset (Ideal O)) (h : D ≤ E) : selPack A D ⊆ selPack A E :=
  fun _ hs => mem_filter.mpr ⟨(mem_filter.mp hs).1, (mem_filter.mp hs).2.trans h⟩

lemma selG_mono (hp : ∀ P ∈ A, Prime P) (h : D ≤ E) : selG A D ≤ selG A E :=
  sum_le_sum_of_subset_of_nonneg (selPack_mono _ h) fun _ hs _ =>
    prod_nonneg fun P hP => (selCost_pos
      (hp P ((mem_powerset.mp (mem_filter.mp hs).1) hP))).le

theorem selCov_of_le (hp : ∀ P ∈ A, Prime P) (hD : 1 ≤ D) (h : D ≤ E) :
    selCov A D E = 1 / selG A E := by
  let g := selG A D
  let k := selG A E
  have hg : 0 < g := zero_lt_one.trans_le (selG_ge_one hp hD)
  have hk : 0 < k := zero_lt_one.trans_le (selG_ge_one hp (hD.trans h))
  let V := selPack A D
  let W := selPack A E
  have hs (d) (hd : d ∈ W) : d ⊆ A := mem_powerset.mp (mem_filter.mp hd).1
  have he : selCov A D E =
      (∑ d ∈ V, ∑ e ∈ W, selMean A (fun B => selBasis d B * selBasis e B)) / (g*k) := by
    unfold selCov selWeight selMean
    simp only [div_mul_div_comm]
    simp only [← mul_div_assoc, ← sum_div]
    congr 1
    simp_rw [sum_mul_sum, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun d _ => ?_
    rw [sum_comm]
  have hdiag (d) (hd : d ∈ V) :
      (∑ e ∈ W, selMean A (fun B => selBasis d B * selBasis e B)) =
        ∏ P ∈ d, selCost P := by
    have hd' : d ∈ W := selPack_mono A h hd
    rw [sum_congr rfl (fun e he => selBasis_orthogonal hp (hs d hd') (hs e he)),
      sum_ite_eq, ite_eq_left hd']
  rw [he, sum_congr rfl hdiag]
  change g / (g*k) = 1/k
  field_simp

theorem selCov_max (hp : ∀ P ∈ A, Prime P) (hD : 1 ≤ D) (hE : 1 ≤ E) :
    selCov A D E = 1 / selG A (max D E) := by
  rcases le_total D E with h|h
  · rw [max_eq_right h,selCov_of_le hp hD h]
  · rw [max_eq_left h, ← selCov_of_le hp hE h]
    unfold selCov
    congr 1
    funext B
    ring

def selIncrement (A : Finset (Ideal O)) (D E : ℕ) (B : Finset (Ideal O)) : ℝ :=
  selG A E * selWeight A E B - selG A D * selWeight A D B

theorem selIncrement_basis (hp : ∀ P ∈ A, Prime P) (hD : 1 ≤ D) (h : D ≤ E)
    (B : Finset (Ideal O)) :
    selIncrement A D E B = ∑ d ∈ selPack A E \ selPack A D, selBasis d B := by
  rw [selIncrement, selWeight, selWeight,
    mul_div_cancel₀ _ (zero_lt_one.trans_le (selG_ge_one hp (hD.trans h))).ne',
    mul_div_cancel₀ _ (zero_lt_one.trans_le (selG_ge_one hp hD)).ne',
    sum_sdiff_eq_sub (selPack_mono _ h)]

theorem selIncrement_prime (hp : ∀ P ∈ A, Prime P) (hD : 1 ≤ D) (h : D ≤ E)
    {B : Finset (Ideal O)} (hB : Disjoint A B) :
    selIncrement A D E B = selG A E - selG A D := by
  rw [selIncrement, selWeight_prime hp (hD.trans h) hB, selWeight_prime hp hD hB,
    mul_one,mul_one]

theorem selIncrement_cov (F : ℕ) :
    (selMean A fun B => selWeight A F B * selIncrement A D E B) =
      selG A E * selCov A F E - selG A D * selCov A F D := by
  simp only [selIncrement,selCov,selMean,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun _ _ => ?_
  ring

theorem selIncrement_orthogonal (hp : ∀ P ∈ A, Prime P) (hF : 1 ≤ F) (hf : F ≤ D)
    (h : D ≤ E) :
    (selMean A fun B => selWeight A F B * selIncrement A D E B) = 0 := by
  rw [selIncrement_cov, selCov_of_le hp hF (hf.trans h), selCov_of_le hp hF hf,
    mul_div_cancel₀ _ (zero_lt_one.trans_le (selG_ge_one hp (hF.trans (hf.trans h)))).ne',
    mul_div_cancel₀ _ (zero_lt_one.trans_le (selG_ge_one hp (hF.trans hf))).ne',
    sub_self]

theorem selIncrement_inner (D E F H : ℕ) (A : Finset (Ideal O)) :
    (selMean A fun B => selIncrement A D E B * selIncrement A F H B) =
      selG A E * (selMean A fun B => selWeight A E B * selIncrement A F H B) -
      selG A D * (selMean A fun B => selWeight A D B * selIncrement A F H B) := by
  simp only [selMean,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun _ _ => ?_
  unfold selIncrement
  ring

theorem selIncrement_disjoint (hp : ∀ P ∈ A, Prime P) (hD : 1 ≤ D) (h : D ≤ E)
    (hf : E ≤ F) (hh : F ≤ H) :
    (selMean A fun B => selIncrement A D E B * selIncrement A F H B) = 0 := by
  rw [selIncrement_inner, selIncrement_orthogonal hp (hD.trans h) hf hh,
    selIncrement_orthogonal hp hD (h.trans hf) hh, mul_zero,mul_zero,sub_zero]

theorem selIncrement_sq (hp : ∀ P ∈ A, Prime P) (hD : 1 ≤ D) (h : D ≤ E) :
    (selMean A fun B => selIncrement A D E B ^ 2) = selG A E - selG A D := by
  have he : 0 < selG A E := zero_lt_one.trans_le (selG_ge_one hp (hD.trans h))
  simp_rw [sq]
  rw [selIncrement_inner, selIncrement_orthogonal hp hD le_rfl h, selIncrement_cov,
    selCov_max hp (hD.trans h) hD,max_eq_left h, selCov_self hp (hD.trans h)]
  field_simp
  ring

theorem selWeight_sub_orthogonal (hp : ∀ P ∈ A, Prime P)
    (hD : 1 ≤ D) (h : D ≤ E) (he : E ≤ F) :
    (selMean A fun B => selWeight A F B * (selWeight A D B - selWeight A E B)) = 0 := by
  simp only [selMean,mul_sub,sum_sub_distrib]
  change selCov A F D - selCov A F E = 0
  rw [selCov_max hp (hD.trans (h.trans he)) hD,selCov_max hp (hD.trans (h.trans he))
    (hD.trans h),max_eq_left (h.trans he),max_eq_left he,sub_self]

theorem selWeight_sub_sq (hp : ∀ P ∈ A, Prime P) (hD : 1 ≤ D) (h : D ≤ E) :
    (selMean A fun B => (selWeight A D B - selWeight A E B)^2) =
      1 / selG A D - 1 / selG A E := by
  have he :
      (selMean A fun B => (selWeight A D B - selWeight A E B)^2) =
        selCov A D D + selCov A E E - 2 * selCov A D E := by
    simp only [selMean,selCov,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun _ _ => ?_
    ring
  rw [he, selCov_self hp hD, selCov_self hp (hD.trans h), selCov_of_le hp hD h]
  ring

/- The principal ray theorem gives enough primes in each doubled norm range.
   No precision in the remainder of the second Mertens formula is needed. -/
private lemma increment_ray {P : Ideal O} {Y X : ℕ} :
    P ∈ rayPrimes K Y X ↔ Prime P ∧ Y < P.absNorm ∧ P.absNorm ≤ X := by
  rw [rayPrimes,mem_filter,mem_idealBall]
  exact ⟨fun h => ⟨h.2.1,h.2.2,h.1.2⟩,fun h => ⟨⟨h.1.ne_zero,h.2.2⟩,h.1,h.2.1⟩⟩

private lemma increment_double :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ (Y : ℕ), N ≤ Y → ∀ E : ℕ, 2*Y ≤ E →
      1 / (4 * Real.log E) ≤ ∑ P ∈ rayPrimes K Y (2*Y), selCost P := by
  let _ : IsPrincipalIdealRing O := twenty_pid
  obtain ⟨N,hN⟩ := Twenty.rayPrincipal_eventually K (show 0 < (1:ℝ)/2 by norm_num)
  refine ⟨N+1,by omega,?_⟩
  intro Y hy E hE
  have hY : 0 < (Y:ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hlog : 0 < Real.log (E:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < E by omega))
  have hu : nrm (1:O) ≤ Y := by simpa [nrm] using (show 1 ≤ Y by omega)
  have h := hN (Y:=Y) (X:=2*Y) (by omega) le_rfl one_ne_zero hu
  have hs : (∑ I ∈ rayPrimes K Y (2*Y), (vm I:ℂ) * qCharEval (1 : QChar (1:O)) (gen I)) =
      ((∑ I ∈ rayPrimes K Y (2*Y), vm I : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact sum_congr rfl (fun I hi => by
      rw [qCharEval_one_apply, ite_eq_left (rayPrimes_coprime one_ne_zero hu hi),mul_one])
  rw [hs,Complex.ofReal_re,Nat.cast_mul,Nat.cast_ofNat] at h
  have hsum : (∑ P ∈ rayPrimes K Y (2*Y), vm P) ≤
      2*Y * Real.log E * (∑ P ∈ rayPrimes K Y (2*Y), selCost P) := by
    rw [mul_sum]
    refine sum_le_sum fun P hP => ?_
    obtain ⟨hp,_,hn⟩ := increment_ray.mp hP
    have h₀ : (2:ℝ) ≤ P.absNorm := by exact_mod_cast two_le_absNorm_of_prime hp
    have h₁ : (P.absNorm:ℝ) ≤ (2:ℝ)*Y := by exact_mod_cast hn
    rw [vm_prime,selCost,← mul_div_assoc,mul_one]
    · apply (Real.log_le_log (by linarith : (0:ℝ)<P.absNorm)
        (by exact_mod_cast hn.trans hE : (P.absNorm:ℝ)≤E)).trans
      rw [le_div_iff₀ (by linarith : (0:ℝ)<P.absNorm-1),mul_comm (Real.log _)]
      exact mul_le_mul_of_nonneg_right (by linarith) hlog.le
    · exact hp
  apply (div_le_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_left _ hY
  linarith only [h,hsum]

private lemma increment_bands :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ Y : ℕ, N ≤ Y → ∀ k E : ℕ, 2^k * Y ≤ E →
      (k:ℝ) / (4 * Real.log E) ≤ ∑ P ∈ rayPrimes K Y (2^k * Y), selCost P := by
  obtain ⟨N,hn,hN⟩ := increment_double
  refine ⟨N,hn,?_⟩
  intro Y hy k E he
  induction k with
  | zero =>
    rw [Nat.cast_zero, zero_div]
    exact sum_nonneg fun _ h => (selCost_pos (increment_ray.mp h).1).le
  | succ k ih =>
    have hlow : Y ≤ 2^k * Y := le_mul_of_one_le_left (Nat.zero_le _) (by exact Nat.one_le_pow _ _ (by decide))
    rw [pow_succ',mul_assoc] at he ⊢
    specialize ih (by omega)
    have hu : rayPrimes K Y (2*(2^k * Y)) =
        rayPrimes K Y (2^k * Y) ∪ rayPrimes K (2^k * Y) (2*(2^k * Y)) := by
      ext P
      rw [mem_union,increment_ray,increment_ray,increment_ray]
      by_cases h : P.absNorm ≤ 2^k * Y
      · exact ⟨fun a => Or.inl ⟨a.1,a.2.1,h⟩,fun a =>
          a.elim (fun x => ⟨x.1,x.2.1,by omega⟩) (fun x => ⟨x.1,by omega,x.2.2⟩)⟩
      · exact ⟨fun a => Or.inr ⟨a.1,by omega,a.2.2⟩,fun a =>
          a.elim (fun x => ⟨x.1,x.2.1,by omega⟩) (fun x => ⟨x.1,by omega,x.2.2⟩)⟩
    have hd : Disjoint (rayPrimes K Y (2^k * Y)) (rayPrimes K (2^k * Y) (2*(2^k * Y))) :=
      disjoint_left.mpr fun _ h h' =>
        (not_le.mpr (increment_ray.mp h').2.1) (increment_ray.mp h).2.2
    rw [hu,sum_union hd,Nat.cast_succ,add_div]
    exact add_le_add ih (hN _ (hy.trans hlow) _ he)

/-- Adjoin a prime just above D divided by the current product.
    It is the only factor with norm larger than F. -/
theorem selG_growth :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ {F D E k : ℕ}, N ≤ F → F^2 ≤ D → 2^k * D ≤ E →
      ∀ A : Finset (Ideal O), (∀ P ∈ A, Prime P) →
      (∀ P : Ideal O, Prime P → F < P.absNorm → P.absNorm ≤ E → P ∈ A) →
      (k:ℝ) / (4 * Real.log E) * selG A F ≤ selG A E - selG A D := by
  obtain ⟨N,hN,hb⟩ := increment_bands
  refine ⟨N,hN,?_⟩
  intro F D E k hf hd he A hp hcover
  have hde : D ≤ E := (le_mul_of_one_le_left (Nat.zero_le _) (Nat.one_le_pow k 2
    (by decide))).trans he
  let q (d : Finset (Ideal O)) := ∏ P ∈ d,P.absNorm
  let Y (d) := D / q d
  let J (d) := rayPrimes K (Y d) (2^k * Y d)
  let W (d) := (J d).image (fun P => insert P d)
  have hsub {d} (h : d ∈ selPack A F) : d ⊆ A := mem_powerset.mp (mem_filter.mp h).1
  have hq {d} (h : d ∈ selPack A F) : 0 < q d :=
    prod_pos fun P hP => absNorm_pos (hp P (hsub h hP)).ne_zero
  have hq' {d} (h : d ∈ selPack A F) : q d ≤ F := (mem_filter.mp h).2
  have hsmall {d} (h : d ∈ selPack A F) (P) (hP : P ∈ d) : P.absNorm ≤ F :=
    (single_le_prod (f := Ideal.absNorm) (fun Q hQ =>
      (show 1 ≤ Q.absNorm from absNorm_pos (hp Q (hsub h hQ)).ne_zero)) hP).trans (hq' h)
  have hY {d} (h : d ∈ selPack A F) : F ≤ Y d :=
    (Nat.le_div_iff_mul_le (hq h)).mpr ((Nat.mul_le_mul_left F (hq' h)).trans (by rwa [← sq]))
  have hY' {d} (h : d ∈ selPack A F) : 2^k * Y d * q d ≤ E := by
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)).trans he
  have hlast {d} (h : d ∈ selPack A F) : 2^k * Y d ≤ E :=
    (le_mul_of_one_le_right (Nat.zero_le _) (hq h)).trans (hY' h)
  have hlarge {d} (h : d ∈ selPack A F) {P} (hP : P ∈ J d) : F < P.absNorm :=
    lt_of_le_of_lt (hY h) (increment_ray.mp hP).2.1
  have hne {d} (h : d ∈ selPack A F) {P} (hP : P ∈ J d) : P ∉ d :=
    fun hh => not_le.mpr (hlarge h hP) (hsmall h P hh)
  have hrec {d e} (h : d ∈ selPack A F) (hh : e ∈ W d) :
      e.filter (fun P => P.absNorm ≤ F) = d := by
    obtain ⟨P,hP,rfl⟩ := mem_image.mp hh
    rw [filter_insert,ite_eq_right (not_le.mpr (hlarge h hP)),filter_true_of_mem (hsmall h)]
  have hdis : (↑(selPack A F) : Set (Finset (Ideal O))).PairwiseDisjoint W := by
    intro d hd e he hne'
    exact disjoint_left.mpr fun _ ha hb => hne' ((hrec hd ha).symm.trans (hrec he hb))
  have hsubset : (selPack A F).biUnion W ⊆ selPack A E \ selPack A D := by
    intro e he'
    obtain ⟨d,h,hw⟩ := mem_biUnion.mp he'
    obtain ⟨P,hP,rfl⟩ := mem_image.mp hw
    obtain ⟨hprime,hlo,hhi⟩ := increment_ray.mp hP
    have ha := hcover P hprime (hlarge h hP) (hhi.trans (hlast h))
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (insert_subset ha (hsub h)),?_⟩,?_⟩
    · rw [prod_insert (hne h hP)]
      exact (Nat.mul_le_mul_right _ hhi).trans (hY' h)
    · intro he
      have hle := (mem_filter.mp he).2
      rw [prod_insert (hne h hP)] at hle
      exact (not_le.mpr ((Nat.div_lt_iff_lt_mul (hq h)).mp hlo)) hle
  rw [selG,selG,selG,← sum_sdiff_eq_sub (selPack_mono _ hde),mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsubset (fun d h _ =>
    prod_nonneg fun P hP => (selCost_pos
      (hp P (mem_powerset.mp (mem_filter.mp (mem_sdiff.mp h).1).1 hP))).le))
  rw [sum_biUnion hdis]
  refine sum_le_sum fun d h => ?_
  have hpos : 0 ≤ ∏ P ∈ d,selCost P :=
    prod_nonneg fun P hP => (selCost_pos (hp P (hsub h hP))).le
  refine (mul_le_mul_of_nonneg_right (hb _ (hf.trans (hY h)) k E (hlast h)) hpos).trans_eq ?_
  have hinj : Set.InjOn (fun P => insert P d) (↑(J d) : Set (Ideal O)) := by
    intro P hP Q hQ hEq
    have hmem : P ∈ insert Q d := by
      change insert P d = insert Q d at hEq
      rw [← hEq]
      exact mem_insert_self _ _
    exact (mem_insert.mp hmem).resolve_right (hne h hP)
  rw [sum_mul,show W d = (J d).image (fun P => insert P d) by rfl,sum_image hinj]
  exact sum_congr rfl fun P hP => (prod_insert (hne h hP)).symm

/-- Uniform positive gain of the Selberg denominator in a power interval.
    The excluded primes can grow with the parameters. -/
theorem selG_growth_log {c : ℝ} (hc : 0 < c) (hl : c < dedekindZeta_residue K) :
    ∀ᶠ F : ℕ in atTop, ∀ D E : ℕ, F^2 ≤ D → D ≤ E →
      ∀ δ : ℝ, 2 ≤ δ * Real.log E → Real.log D + δ * Real.log E ≤ Real.log E →
      ∀ A S : Finset (Ideal O), (∀ P ∈ A, Prime P) → (∀ P ∈ S, Prime P) →
      Disjoint S A → (∀ P ∈ S, P.absNorm ≤ F) →
      (∀ P : Ideal O, Prime P → P.absNorm ≤ E → P ∈ S ∨ P ∈ A) →
      δ / 8 * (primeDensity S * (c * Real.log F)) ≤ selG A E - selG A D := by
  obtain ⟨N,hN,hg⟩ := selG_growth
  filter_upwards [eventually_ge_atTop N,selG_eventually hc hl] with F hf hmain
  intro D E hd he δ hδ hgap A S hp hs hdis hsmall hcover
  have hf' : 1 ≤ F := hN.trans hf
  have hfd : F ≤ D := (le_self_pow₀ hf' (by decide : (2:ℕ) ≠ 0)).trans hd
  have hd' : 0 < (D:ℝ) := Nat.cast_pos.mpr (hf'.trans hfd)
  have he' : 0 < (E:ℝ) := Nat.cast_pos.mpr (hf'.trans (hfd.trans he))
  have hlog : 0 < Real.log E := by linarith [Real.log_natCast_nonneg D]
  have hδ' : 0 < δ := pos_of_mul_pos_left (by linarith : 0 < δ * Real.log E) hlog.le
  let k := ⌊δ * Real.log E⌋₊
  have hk : (k:ℝ) ≤ δ * Real.log E := Nat.floor_le (by linarith)
  have hk' : δ / 8 ≤ (k:ℝ) / (4 * Real.log E) := by
    rw [le_div_iff₀ (by positivity)]
    have hk₀ : δ * Real.log E < (k:ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hk'' : 2^k * D ≤ E := by
    have h₂ : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have hx : (2:ℝ)^k * D ≤ E := by
      rw [← Real.log_le_log_iff (by positivity) he',Real.log_mul (by positivity) hd'.ne',
        Real.log_pow]
      linarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg k)]
    exact_mod_cast hx
  have h₁ := hmain A S hp hs hdis (fun P hP h => hcover P hP (h.trans (hfd.trans he)))
  have h₂ := hg hf hd hk'' A hp (fun P hP hP' h =>
    (hcover P hP h).resolve_left fun ha => (not_le.mpr hP') (hsmall P ha))
  exact le_trans (mul_le_mul hk' h₁
    (mul_nonneg (primeDensity_pos hs).le (mul_nonneg hc.le (Real.log_natCast_nonneg _)))
    (by positivity)) h₂

end Twenty
