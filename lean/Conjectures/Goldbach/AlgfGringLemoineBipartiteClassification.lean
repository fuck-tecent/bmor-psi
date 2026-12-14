import Conjectures.Goldbach.OddPrimeInterpolation

/- The public OddPrimeInterpolation proof supplies the missing triple estimate
   and the finite additive repair argument. Its class-mass estimates and
   walk along primes (Apache-2.0) are adapted here to steps 6 and 12. -/

open Finset Filter OddRepair
open scoped Classical Topology
namespace Repair536Aux

private noncomputable def row (M a : ℕ) : Finset ℕ :=
  (range (M+1)).filter (fun b => ¬ (Triple a b ∧ Triple (2*a) (2*b)))

private noncomputable def cls (K M a : ℕ) : Finset ℕ :=
  (Icc K M).filter (fun t => t.Prime ∧ t % 12 = a % 12)

private def Supply536 (K M r : ℕ) : Prop :=
  128*r ≤ M ∧ 0 < M ∧
  (∑ a ∈ range (M+1), (row M a).card) ≤ M*r ∧
  ∀ a : ℕ, (a % 12).Coprime 12 → 18*r < (cls K M a).card

-- The map (a,b) ↦ (2a,2b) is injective into the larger square.
private lemma row_sum (M N : ℕ) (hMN : 2*M ≤ N) :
    (∑ a ∈ range (M+1), (row M a).card) ≤
      2 * (∑ a ∈ range (N+1), (noTripleRow N a).card) := by
  let T := (range (M+1)).image (fun a => 2*a)
  have hi : Function.Injective (fun a : ℕ => 2*a) := by intro a b h; change 2*a=2*b at h; omega
  have hs : T ⊆ range (N+1) := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
    rw [mem_range] at ha ⊢
    omega
  have hrow (a : ℕ) : (row M a).card ≤
      (noTripleRow N a).card + (noTripleRow N (2*a)).card := by
    let U := (range (M+1)).filter (fun b => ¬ Triple (2*a) (2*b))
    have hsub : row M a ⊆ noTripleRow N a ∪ U := by
      intro b hb
      obtain ⟨hm, hne⟩ := mem_filter.mp hb
      by_cases ht : Triple a b
      · exact mem_union_right _ (mem_filter.mpr ⟨hm, fun h => hne ⟨ht,h⟩⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by
          have := mem_range.mp hm
          omega), ht⟩)
    have hu : U.card ≤ (noTripleRow N (2*a)).card := by
      apply card_le_card_of_injOn (fun b => 2*b) _ hi.injOn
      intro b hb
      obtain ⟨hm, hne⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨mem_range.mpr (by change 2*b<N+1; have := mem_range.mp hm; omega), hne⟩
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left hu _))
  have hsub : range (M+1) ⊆ range (N+1) := range_mono (by omega)
  refine (sum_le_sum (fun a _ => hrow a)).trans ?_
  rw [sum_add_distrib, two_mul]
  refine Nat.add_le_add (sum_le_sum_of_subset hsub) ?_
  have h := sum_le_sum_of_subset (f := fun a => (noTripleRow N a).card) hs
  unfold T at h
  rw [sum_image hi.injOn] at h
  exact h

variable {H : Type} [AddCommGroup H]

private def Rel (f h : ℕ → H) : Prop :=
  ∀ p₁ q₁ p₂ q₂ : ℕ, p₁.Prime → q₁.Prime → p₂.Prime → q₂.Prime →
    Odd p₁ → Odd q₁ → Odd p₂ → Odd q₂ →
    p₁ + 2 * q₁ = p₂ + 2 * q₂ → f p₁ + h q₁ = f p₂ + h q₂

private lemma bridge {f h : ℕ → H} (hr : Rel f h) {x y d : ℕ}
    (hx : OddP x) (hy : OddP y) (hx' : OddP (x+12*d)) (hy' : OddP (y+6*d)) :
    f (x+12*d) - f x = h (y+6*d) - h y := by
  rw [sub_eq_sub_iff_add_eq_add, add_comm (h (y+6*d))]
  exact hr _ _ _ _ (Nat.prime_iff.mpr hx'.1) (Nat.prime_iff.mpr hy.1)
    (Nat.prime_iff.mpr hx.1) (Nat.prime_iff.mpr hy'.1) hx'.2 hy.2 hx.2 hy'.2 (by omega)

private lemma step_f {f h : ℕ → H} (hr : Rel f h) {x d : ℕ}
    (hx : OddP x) (hx' : OddP (x+12*d))
    (hy : ∃ y : ℕ, OddP y ∧ OddP (y+6*d)) :
    diff6 h d = f (x+12*d) - f x := by
  have hw := Classical.choose_spec hy
  rw [diff6, dite_eq_left hy]
  exact (bridge hr hx hw.1 hx' hw.2).symm

private lemma add_step {f h : ℕ → H} (hr : Rel f h) {a b : ℕ}
    (ht : Triple a b ∧ Triple (2*a) (2*b)) :
    diff6 h (a+b) = diff6 h a + diff6 h b := by
  obtain ⟨⟨y,hy,hya,hyab⟩,⟨x,hx,hxa,hxab⟩⟩ := ht
  rw [show 6*(2*a) = 12*a by omega] at hxa
  rw [show 6*(2*a+2*b) = 12*(a+b) by omega] at hxab
  have hxb : OddP (x+12*a+12*b) := by rwa [show x+12*a+12*b = x+12*(a+b) by omega]
  have hyb : OddP (y+6*a+6*b) := by rwa [show y+6*a+6*b = y+6*(a+b) by omega]
  rw [step_f hr hx hxab ⟨y,hy,hyab⟩, step_f hr hx hxa ⟨y,hy,hya⟩,
      step_f hr hxa hxb ⟨y+6*a,hya,hyb⟩, show x+12*a+12*b = x+12*(a+b) by omega]
  abel


-- A repaired additive function determines both prime differences except
-- where a whole row of simultaneous triples is missing.
private lemma both {f h : ℕ → H} (hr : Rel f h) {K M r : ℕ} (hs : Supply536 K M r) :
    ∃ c : H, ∃ P : Finset ℕ, P.card ≤ 9*r ∧
      ∀ d ≤ M/4, d ∉ P →
      (∀ x : ℕ, OddP x → OddP (x+12*d) → f (x+12*d) - f x = d • c) ∧
      (∀ y : ℕ, OddP y → OddP (y+6*d) → h (y+6*d) - h y = d • c) := by
  obtain ⟨h128,hM,hrows,_⟩ := hs
  have herr : (∑ a ∈ range (M+1), (misses (diff6 h) M a).card) ≤ M*r := by
    refine le_trans (sum_le_sum (fun a _ => card_le_card ?_)) hrows
    intro b hb
    obtain ⟨hmb,hne⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨hmb, fun ht => hne (add_step hr ht)⟩
  obtain ⟨c, E, hE, hlin⟩ := OddRepair.repair _ h128 herr
  let V := (range (M+1)).filter (fun a => ¬ ∃ b : ℕ, Triple a b ∧ Triple (2*a) (2*b))
  have hV : V.card ≤ r := by
    have hc : V.card * M ≤ M * r := by
      calc
        _ = ∑ _a ∈ V, M := by simp
        _ ≤ ∑ a ∈ V, (row M a).card := by
          refine sum_le_sum ?_
          intro a ha
          have he : row M a = range (M+1) := by
            apply filter_true_of_mem
            exact fun b _ ht => (mem_filter.mp ha).2 ⟨b,ht⟩
          rw [he, card_range]
          omega
        _ ≤ _ := (sum_le_sum_of_subset (filter_subset _ _)).trans hrows
    rw [mul_comm] at hc
    exact Nat.le_of_mul_le_mul_left hc hM
  refine ⟨c, E ∪ V, by have := card_union_le E V; omega, ?_⟩
  intro d hd hd'
  simp only [mem_union, not_or] at hd'
  have ht : ∃ b : ℕ, Triple d b ∧ Triple (2*d) (2*b) := by
    by_contra hn
    exact hd'.2 (mem_filter.mpr ⟨mem_range.mpr (by omega), hn⟩)
  obtain ⟨b, ⟨y,hy,hy',_⟩, ⟨x,hx,hx',_⟩⟩ := ht
  rw [show 6*(2*d)=12*d by omega] at hx'
  have hval := hlin d hd hd'.1
  constructor
  · intro z hz hz'
    exact (step_f hr hz hz' ⟨y,hy,hy'⟩).symm.trans hval
  · intro z hz hz'
    rw [← bridge hr hx hz hx' hz']
    exact (step_f hr hx hx' ⟨y,hy,hy'⟩).symm.trans hval

-- Use one sufficiently large prime in the class modulo 12 outside
-- both exceptional translates. This also works for steps of length six.
private lemma walk {g : ℕ → H} {K M r a d s : ℕ} {c : H} {P : Finset ℕ}
    (hs : s = 6 ∨ s = 12) (hP : P.card ≤ 9*r)
    (hlin : ∀ m ≤ M/4, m ∉ P → ∀ x : ℕ, OddP x → OddP (x+s*m) → g (x+s*m) - g x = m • c)
    (ha : a.Prime) (hoa : Odd a) (ha3 : a % 3 ≠ 0) (hp : (a+s*d).Prime)
    (hpK : a+s*d ≤ K)
    (hmany : ∀ z : ℕ, (z % 12).Coprime 12 → 18*r < (cls K M z).card) :
    g (a+s*d) = g a + d • c := by
  let p := a+s*d
  have hop : Odd p := by
    obtain ⟨j,hj⟩ := hoa
    unfold p
    rcases hs with rfl | rfl
    · exact ⟨j+3*d, by omega⟩
    · exact ⟨j+6*d, by omega⟩
  have hcop : (a % 12).Coprime 12 := by
    obtain ⟨z,hz⟩ := hoa
    have : a % 12 = 1 ∨ a % 12 = 5 ∨ a % 12 = 7 ∨ a % 12 = 11 := by omega
    rcases this with h|h|h|h <;> rw [h] <;> decide
  let W (x : ℕ) := P.image (fun i => x+s*i)
  have hcard : (W p ∪ W a).card < (cls K M a).card := by
    have hpw : (W p).card ≤ P.card := card_image_le
    have haw : (W a).card ≤ P.card := card_image_le
    have := card_union_le (W p) (W a)
    have ht := hmany a hcop
    omega
  obtain ⟨t,ht,hout⟩ := exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨htI,htp,htmod⟩ := mem_filter.mp ht
  obtain ⟨htK,htM⟩ := mem_Icc.mp htI
  have hopr : OddP p := ⟨Nat.prime_iff.mp hp,hop⟩
  have hoar : OddP a := ⟨Nat.prime_iff.mp ha,hoa⟩
  let m := (t-p)/s
  have htp' : t = p + s*m := by
    unfold m p
    rcases hs with rfl|rfl <;> omega
  have hta : t = a + s*(d+m) := by rw [htp']; unfold p; ring
  have hot : OddP t := by
    refine ⟨Nat.prime_iff.mp htp, ?_⟩
    obtain ⟨z,hz⟩ := hoa
    rw [show Odd t ↔ t % 2 = 1 from Nat.odd_iff]
    omega
  have hm : m ∉ P := fun h => hout (mem_union_left _ (mem_image.mpr ⟨m,h,htp'.symm⟩))
  have hdm : d+m ∉ P := fun h => hout (mem_union_right _ (mem_image.mpr ⟨d+m,h,hta.symm⟩))
  have hdml : d+m ≤ M/4 := by rcases hs with rfl | rfl <;> omega
  have h₁ : g t - g p = m • c := by
    rw [htp']
    exact hlin m (by omega) hm p hopr (by rwa [← htp'])
  have h₂ : g t - g a = d • c + m • c := by
    rw [hta, ← add_nsmul]
    exact hlin (d+m) hdml hdm a hoar (by rwa [← hta])
  change g p = _
  calc
    _ = g a + ((g t - g a) - (g t - g p)) := by abel
    _ = _ := by rw [h₁, h₂]; abel


open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open GoldbachMajorArc GoldbachMajorArc.Polylog

private lemma class_mass (K M a : ℕ) (hKM : K ≤ M) :
    classMass (M+1) 12 (a % 12) - classMass K 12 (a % 12) ≤
      ((cls K M a).card : ℝ) * Real.log M := by
  let F : ℕ → ℝ := fun t => if t % 12 = a % 12 then primeWeight t else 0
  have he := Finset.sum_Ico_eq_sub F (show K ≤ M+1 by omega)
  rw [Finset.Ico_add_one_right_eq_Icc] at he
  calc
    _ = ∑ t ∈ Icc K M, F t := by
      simpa only [classMass, sum_filter, F] using he.symm
    _ = ∑ t ∈ cls K M a, Real.log (t : ℝ) := by
      unfold cls
      rw [sum_filter]
      refine sum_congr rfl ?_
      intro t _
      by_cases hp : Nat.Prime t <;> by_cases hm : t % 12 = a % 12 <;>
        simp [F, primeWeight, hp, hm]
    _ ≤ ∑ _t ∈ cls K M a, Real.log M := by
      refine sum_le_sum ?_
      intro t ht
      obtain ⟨htI,hp,_⟩ := mem_filter.mp ht
      exact Real.log_le_log (Nat.cast_pos.mpr hp.pos)
        (by exact_mod_cast (mem_Icc.mp htI).2)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

private lemma many {K N r a : ℕ} (hKN : 8*K ≤ N) (hN : 8 ≤ N)
    (hL : 4096 ≤ Real.log N)
    (hr : (r : ℝ) * (Real.log N)^2 ≤ N)
    (ha : (a % 12).Coprime 12)
    (hi : |classError (N/2+1) 12 (a % 12)| ≤ (N : ℝ) / (Real.log N)^2)
    (lo : |classError K 12 (a % 12)| ≤ (N : ℝ) / (Real.log N)^2) :
    18 * (6*r) < (cls K (N/2) a).card := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hφ : (12 : ℕ).totient = 4 := by decide
  have hi' := (abs_le.mp hi).1
  have lo' := (abs_le.mp lo).2
  rw [classError, ite_eq_left ha, hφ] at hi' lo'
  push_cast at hi' lo'
  have hL0 : 0 < Real.log N := by linarith
  have hKN' : (8 : ℝ)*K ≤ N := by exact_mod_cast hKN
  have hhalf : (N : ℝ) ≤ 2 * (((N/2 : ℕ) : ℝ) + 1) := by
    exact_mod_cast (show N ≤ 2 * (N/2 + 1) by omega)
  have hsq : (128 : ℝ) ≤ (Real.log N)^2 := by
    nlinarith only [hL, sq_nonneg (Real.log N - 4096)]
  have herr : (N : ℝ)/(Real.log N)^2 ≤ (N : ℝ)/128 :=
    div_le_div_of_nonneg_left hn.le (by norm_num) hsq
  have hmass : (N : ℝ)/16 ≤
      classMass (N/2+1) 12 (a % 12) - classMass K 12 (a % 12) := by
    linarith only [hi',lo',hKN',hhalf,herr,hn]
  have hcount := hmass.trans (class_mass K (N/2) a (by omega))
  have hrL : 4096 * ((r : ℝ) * Real.log N) ≤ N := by
    calc
      _ ≤ (r : ℝ) * (Real.log N)^2 := by
        nlinarith only [mul_le_mul_of_nonneg_left hL
          (mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) hL0.le)]
      _ ≤ _ := hr
  by_contra! h
  have h' : ((cls K (N/2) a).card : ℝ) ≤ 18 * (6*(r : ℝ)) := by exact_mod_cast h
  have hlog : Real.log ((N/2 : ℕ) : ℝ) ≤ Real.log N :=
    Real.log_le_log (by exact_mod_cast (show 0 < N/2 by omega))
      (by exact_mod_cast (show N/2 ≤ N by omega))
  have hsmall := (hcount.trans (mul_le_mul_of_nonneg_left hlog (by positivity))).trans
    (mul_le_mul_of_nonneg_right h' hL0.le)
  linarith only [hsmall,hrL,hn]

private lemma supply
    (hbad : ∀ᶠ N : ℕ in atTop,
      ((∑ a ∈ range (N+1), (noTripleRow N a).card : ℕ) : ℝ)
        ≤ (N : ℝ)^2 / (Real.log N)^4)
    (hclass : ∀ᶠ n : ℕ in atTop, ∀ q b m : ℕ, 0 < q → q ≤ cutoff 64 n →
      b < q → m ≤ n+1 → |classError m q b| ≤ (n:ℝ)/(Real.log n)^2)
    (K : ℕ) : ∃ M r : ℕ, Supply536 K M r := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hratio : Tendsto (fun N : ℕ => (Real.log N)^2 / (N : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_mul, add_zero] using
      ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have hsmall := hratio.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  suffices h : ∀ᶠ N : ℕ in atTop, ∃ r : ℕ, Supply536 K (N/2) r by
    obtain ⟨N,r,hN⟩ := h.exists
    exact ⟨N/2,r,hN⟩
  filter_upwards [hbad, hclass, eventually_ge_atTop (8 : ℕ), eventually_ge_atTop (8*K),
      hlog.eventually_ge_atTop 4096, hsmall] with N hb hc h8 hK hL hs
  change (4096 : ℝ) ≤ Real.log N at hL
  change (Real.log N)^2 / (N : ℝ) < 1 at hs
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hlarge : (Real.log N)^2 < (N : ℝ) := (div_lt_one hn).mp hs
  let r := ⌊(N : ℝ)/(Real.log N)^2⌋₊
  have hb' : 128*r ≤ N ∧
      (∑ a ∈ range (N+1), (noTripleRow N a).card) ≤ N*r ∧
      (r : ℝ) * (Real.log N)^2 ≤ N := floor_budget hn (by linarith) hlarge hb
  have hr : 4096 * r ≤ N := by
    have hsq : (4096 : ℝ) ≤ (Real.log N)^2 := by
      nlinarith only [hL, sq_nonneg (Real.log N - 4096)]
    have hx := (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α:=ℝ) r)).trans hb'.2.2
    rw [mul_comm] at hx
    exact_mod_cast hx
  have hcut : 12 ≤ cutoff 64 N := by
    have h2 : 2 ≤ Nat.log 2 (N+2) := Nat.le_log_of_pow_le (by decide : 1 < (2 : ℕ))
      (by norm_num <;> omega)
    exact (show 12 ≤ (2 : ℕ)^64 by norm_num).trans (Nat.pow_le_pow_left h2 64)
  refine ⟨6*r, by omega, by omega, ?_, ?_⟩
  · calc
      _ ≤ _ := row_sum (N/2) N (by omega)
      _ ≤ 2 * (N*r) := Nat.mul_le_mul_left 2 hb'.2.1
      _ = (2*N)*r := by ring
      _ ≤ (6*(N/2))*r := Nat.mul_le_mul_right r (by omega)
      _ = (N/2)*(6*r) := by ring
  · intro a ha
    exact many hK h8 hL hb'.2.2 ha
      (hc 12 (a % 12) (N/2 + 1) (by decide) hcut (Nat.mod_lt _ (by decide)) (by omega))
      (hc 12 (a % 12) K (by decide) hcut (Nat.mod_lt _ (by decide)) (by omega))
end Repair536Aux


open Repair536Aux

theorem repair536 (H : Type) [AddCommGroup H] (f h : ℕ → H)
    (hrel : ∀ p₁ q₁ p₂ q₂ : ℕ, p₁.Prime → q₁.Prime → p₂.Prime → q₂.Prime →
      Odd p₁ → Odd q₁ → Odd p₂ → Odd q₂ →
      p₁ + 2 * q₁ = p₂ + 2 * q₂ → f p₁ + h q₁ = f p₂ + h q₂) (K : ℕ) :
    ∃ c : H,
      (∀ a d : ℕ, a.Prime → Odd a → a % 3 ≠ 0 → (a + 12 * d).Prime → a + 12 * d ≤ K →
        f (a + 12 * d) = f a + d • c) ∧
      (∀ a d : ℕ, a.Prime → Odd a → a % 3 ≠ 0 → (a + 6 * d).Prime → a + 6 * d ≤ K →
        h (a + 6 * d) = h a + d • c) := by
  obtain ⟨M,r,hs⟩ := supply OddSieve.few_missing (OddSieve.tiny_classes 2) K
  obtain ⟨c,P,hP,hlin⟩ := both (f:=f) (h:=h) hrel hs
  refine ⟨c, ?_, ?_⟩
  · intro a d ha ho ha3 hp hK
    exact walk (Or.inr rfl) hP (fun m hm hmp => (hlin m hm hmp).1) ha ho ha3 hp hK hs.2.2.2
  · intro a d ha ho ha3 hp hK
    exact walk (Or.inl rfl) hP (fun m hm hmp => (hlin m hm hmp).2) ha ho ha3 hp hK hs.2.2.2

theorem Conjectures.Goldbach.AlgfGringLemoineBipartiteClassification : (by
  classical
  exact ∀ (H : Type) [AddCommGroup H] (f h : ℕ → H),
    (∀ p₁ q₁ p₂ q₂ : ℕ,
      p₁.Prime → q₁.Prime → p₂.Prime → q₂.Prime →
      Odd p₁ → Odd q₁ → Odd p₂ → Odd q₂ →
      p₁ + 2 * q₁ = p₂ + 2 * q₂ →
      f p₁ + h q₁ = f p₂ + h q₂) →
    ∀ p : ℕ, p.Prime → Odd p →
      h p = h 3 + (((p - 3) / 2 : ℕ) : ℤ) • (h 5 - h 3) ∧
      (p % 4 = 3 → f p = f 3 + (((p - 3) / 4 : ℕ) : ℤ) • (h 5 - h 3)) ∧
      (p % 4 = 1 → f p = f 5 + (((p - 5) / 4 : ℕ) : ℤ) • (h 5 - h 3))) := by
  classical
  intro H inst f h rel p hp ho
  obtain ⟨c,A,D⟩ := repair536 H f h rel (p+17)
  have e1 := rel 7 3 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e2 := rel 11 3 7 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e3 := rel 17 3 13 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e4 := rel 11 3 3 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e5 := rel 13 3 5 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let d := h 5 - h 3
  have f7 : f 7 = f 3 + d := by
    apply add_right_cancel (b := h 3)
    rw [e1];unfold d;abel
  have f11 : f 11 = f 3 + (2:ℕ) • d := by
    apply add_right_cancel (b := h 3)
    rw [e2, f7];unfold d;abel
  have h7 : h 7 = h 3 + (2:ℕ) • d := by
    apply add_left_cancel (a := f 3)
    rw [← e4, f11];abel
  have f13 : f 13 = f 5 + (2:ℕ) • d := by
    apply add_right_cancel (b := h 3)
    rw [e5,h7];abel
  have ec : c = (3:ℕ) • d := by
    have m : f 17 = f 5 + (1:ℕ) • c :=
      A 5 1 (by decide) (by decide) (by decide) (by decide) (by omega)
    rw [m,f13,one_smul] at e3
    apply add_left_cancel (a := f 5)
    apply add_right_cancel (b := h 3)
    rw [e3];unfold d;abel
  have hp2 := hp.two_le
  by_cases eq : p=3
  · rw [eq]; norm_num
  have hp3 : p % 3 ≠ 0 := by
    intro hz
    have := (Nat.prime_def_lt.mp hp).2 3 (by omega) (Nat.dvd_of_mod_eq_zero hz)
    omega
  obtain ⟨n,en⟩ := ho
  simp only [natCast_zsmul]
  have h5 : h 5 = h 3 + d := by unfold d;abel
  change h p = h 3 + ((p-3)/2 : ℕ) • d ∧
    (p % 4 = 3 → f p = f 3 + ((p-3)/4 : ℕ) • d) ∧
    (p % 4 = 1 → f p = f 5 + ((p-5)/4 : ℕ) • d)
  refine ⟨?_,?_,?_⟩
  · rcases (show p % 6 = 5 ∨ p % 6 = 1 by omega) with c5 | c1
    · let j := (p-5)/6
      have ep : p=5+6*j := by unfold j; omega
      have v := D 5 j (by decide) (by decide) (by decide) (by rw [←ep]; exact hp) (by omega)
      rw [← ep, h5, ec, ← mul_smul] at v
      rw [show (p - 3) / 2 = 1+j*3 by omega, add_smul]
      rw [v]
      abel
    · let j := (p-7)/6
      have ep : p=7+6*j := by unfold j; omega
      have v := D 7 j (by decide) (by decide) (by decide) (by rw [←ep]; exact hp) (by omega)
      rw [← ep, h7, ec, ← mul_smul] at v
      rw [show (p - 3) / 2 = 2+j*3 by omega, add_smul]
      rw [v]
      abel
  · intro h4
    rcases (show p % 12 = 7 ∨ p % 12 = 11 by omega) with c7 | c11
    · let j := (p-7)/12
      have ep : p=7+12*j := by unfold j; omega
      have v := A 7 j (by decide) (by decide) (by decide) (by rw [←ep]; exact hp) (by omega)
      rw [← ep, f7, ec, ← mul_smul] at v
      rw [show (p - 3) / 4 = 1+j*3 by omega, add_smul]
      rw [v]
      abel
    · let j := (p-11)/12
      have ep : p=11+12*j := by unfold j; omega
      have v := A 11 j (by decide) (by decide) (by decide) (by rw [←ep]; exact hp) (by omega)
      rw [← ep, f11, ec, ← mul_smul] at v
      rw [show (p - 3) / 4 = 2+j*3 by omega, add_smul]
      rw [v]
      abel
  · intro h4
    rcases (show p % 12 = 5 ∨ p % 12 = 1 by omega) with c5 | c1
    · let j := (p-5)/12
      have ep : p=5+12*j := by unfold j; omega
      have v := A 5 j (by decide) (by decide) (by decide) (by rw [←ep]; exact hp) (by omega)
      rw [← ep, ec, ← mul_smul] at v
      rw [show (p - 5) / 4 = 0+j*3 by omega, add_smul, zero_smul]
      rw [v]
      abel
    · let j := (p-13)/12
      have ep : p=13+12*j := by unfold j; omega
      have v := A 13 j (by decide) (by decide) (by decide) (by rw [←ep]; exact hp) (by omega)
      rw [← ep, f13, ec, ← mul_smul] at v
      rw [show (p - 5) / 4 = 2+j*3 by omega, add_smul]
      rw [v]
      abel
