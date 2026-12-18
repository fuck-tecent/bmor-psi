import Conjectures.Oeis.A064413AboveDiagonalDensity.Asymptotic

/-
The platform recurrence follows The Formal Conjectures Authors, A064413,
FormalConjectures/OEIS/64413.lean, Apache-2.0.
Ordowski asked for the density of terms above the diagonal.
We apply the asymptotic of P. Graham, https://doi.org/10.5281/zenodo.24382514,
building on T. Haver, https://doi.org/10.5281/zenodo.23129632 .
The helper files give module-level credits. The arguments below identify
the two recursions and bound the exceptions directly by an injection.
-/
noncomputable section
namespace EKG.Transfer

open Filter Finset
open scoped Topology

def state : ℕ → Finset ℕ × ℕ :=
  Nat.rec ({1, 2}, 2) (fun _ s =>
    let m := sInf {k : ℕ | 1 < k ∧ k ∉ s.1 ∧ 1 < Nat.gcd k s.2}
    (insert m s.1, m))

def term (n : ℕ) : ℕ := if n < 2 then n else (state (n - 2)).2

theorem history (s : GreedySeq) (t : ℕ) :
    (state t).2 = s.a (t + 1) ∧
    ∀ k, k ∈ (state t).1 ↔ UsedBefore s.a (t + 2) k := by
  induction t with
  | zero =>
    refine ⟨s.seed_one.symm, fun k => ?_⟩
    change k ∈ ({1, 2} : Finset ℕ) ↔ ∃ i < 2, s.a i = k
    simp only [mem_insert, mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, by decide, s.seed_zero⟩
      · exact ⟨1, by decide, s.seed_one⟩
    · rintro ⟨i, hi, rfl⟩
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · exact Or.inl s.seed_zero
      · exact Or.inr s.seed_one
  | succ t ih =>
    let D := {k : ℕ | 1 < k ∧ k ∉ (state t).1 ∧ 1 < Nat.gcd k (state t).2}
    have shared (k : ℕ) : 1 < Nat.gcd k (state t).2 ↔
        SharedPrime (s.a (t + 2 - 1)) k := by
      rw [ih.1, Nat.gcd_comm, sharedPrime_iff_gcd (s.positive _)]
      rfl
    have hm : s.a (t + 2) ∈ D := by
      have hp := s.positive (t+2)
      have hn : s.a (t+2) ≠ 1 := fun h => by
        have := s.injective (h.trans s.seed_zero.symm)
        omega
      refine ⟨by omega, ?_, (shared _).2 (s.eligible (t+2) (by omega))⟩
      intro h
      obtain ⟨i, hi, he⟩ := (ih.2 _).1 h
      have := s.injective he
      omega
    have he : sInf D = s.a (t+2) := by
      refine le_antisymm (Nat.sInf_le hm) ?_
      obtain ⟨hp, hf, hg⟩ := Nat.sInf_mem (Set.nonempty_of_mem hm)
      exact s.minimal (t+2) (by omega) _ (by omega)
        (fun h => hf ((ih.2 _).2 h)) ((shared _).1 hg)
    change sInf D = s.a (t+2) ∧
      ∀ k, k ∈ insert (sInf D) (state t).1 ↔ UsedBefore s.a (t+3) k
    refine ⟨he, fun k => ?_⟩
    rw [mem_insert, he, ih.2 k]
    constructor
    · rintro (rfl | ⟨i, hi, h⟩)
      · exact ⟨t+2, by omega, rfl⟩
      · exact ⟨i, by omega, h⟩
    · rintro ⟨i, hi, h⟩
      by_cases hi' : i = t+2
      · subst i
        exact Or.inl h.symm
      · exact Or.inr ⟨i, by omega, h⟩

lemma eq_seq (s : GreedySeq) (k : ℕ) (hk : 1 ≤ k) :
    term k = s.a (k - 1) := by
  by_cases h : k < 2
  · obtain rfl : k = 1 := by omega
    exact s.seed_zero.symm
  · rw [term, ite_eq_right h, (history s _).1, show k - 2 + 1 = k - 1 by omega]

lemma term_inj {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (he : term i = term j) : i = j := by
  rw [eq_seq canonical i hi, eq_seq canonical j hj] at he
  have := canonical.injective he
  omega

open CanonicalEndpoint

/-- The smoothed term lies strictly above the diagonal with room to spare. -/
lemma smooth_bounds :
    ∀ᶠ k : ℕ in atTop, 1 ≤ Real.log k ∧
      (k : ℝ) + logRate k / 4 < (b k : ℝ) ∧
      (b k : ℝ) ≤ (k : ℝ) + logRate k := by
  have elog : Tendsto (fun k : ℕ => Real.log (k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, elog.eventually (eventually_ge_atTop 1),
    canonical_endpoint_error_littleO.def (show (0 : ℝ) < 1/24 by norm_num)]
    with k hk hlog h
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hpos : 0 < logRate k := div_pos hk' (by linarith)
  change ‖(b k : ℝ) - (k : ℝ) - logRate k / 3‖ ≤ (1 / 24 : ℝ) * ‖logRate k‖ at h
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos, abs_le] at h
  exact ⟨hlog, by linarith, by linarith⟩

/-- Each late exception is a distinct prime. Its doubled value is near its index. -/
theorem prime_exception :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ k : ℕ, K ≤ k → term k ≤ k →
      (term k).Prime ∧ 1 ≤ Real.log k ∧
        (k : ℝ) < 2 * (term k : ℝ) ∧
        2 * (term k : ℝ) ≤ (k : ℝ) + logRate k := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp smooth_bounds
  refine ⟨max 2 N, le_max_left _ _, fun k hk he => ?_⟩
  obtain ⟨hlog, hl, hu⟩ := hN k (by omega)
  have hr : 0 < logRate k := div_pos (by exact_mod_cast (show 0 < k by omega)) (by linarith)
  have hb : (k : ℝ) < b k := by linarith
  have hlt : k < b k := by exact_mod_cast hb
  have hba : b k = CanonicalEndpoint.smoothValue (term k) := by
    rw [eq_seq canonical k (by omega)]
    rfl
  have hprime : (term k).Prime ∧ term k ≠ 2 := by
    by_contra h
    rw [hba, CanonicalEndpoint.smoothValue, ite_eq_right h] at hlt
    split_ifs at hlt <;> omega
  rw [hba, CanonicalEndpoint.smoothValue, ite_eq_left hprime] at hb hu
  push_cast at hb hu
  exact ⟨hprime.1, hlog, hb, hu⟩

def misses (m h : ℕ) : Finset ℕ := (Ioc m (m+h)).filter fun i => term i ≤ i

lemma split_misses (m h K : ℕ) :
    (misses m h).card ≤ K + ((misses m h).filter (fun i => K ≤ i)).card := by
  have sub : misses m h ⊆ range K ∪ (misses m h).filter (fun i => K ≤ i) := by
    intro i hi
    by_cases hki : K ≤ i
    · exact mem_union_right _ (mem_filter.mpr ⟨hi, hki⟩)
    · exact mem_union_left _ (mem_range.mpr (by omega))
  exact (card_le_card sub).trans (by simpa only [card_range] using card_union_le (range K) ((misses m h).filter (fun i => K ≤ i)))

theorem prefix_bound : ∃ K : ℕ, ∀ n, (misses 0 n).card ≤ K + Nat.primeCounting n := by
  obtain ⟨K, hK, h⟩ := prime_exception
  refine ⟨K, fun n => (split_misses 0 n K).trans (Nat.add_le_add_left ?_ K)⟩
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  apply card_le_card_of_injOn term
  · intro k hk
    obtain ⟨hm, hk'⟩ := mem_filter.mp hk
    obtain ⟨hi, he⟩ := mem_filter.mp hm
    have hi' := (mem_Ioc.mp hi).2
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), (h k hk' he).1⟩
  · intro i hi j hj he
    exact term_inj (by have := (mem_filter.mp hi).2; omega)
      (by have := (mem_filter.mp hj).2; omega) he

lemma rate_bound {m h k : ℕ} {D : ℝ} (hd : 0 ≤ D) (hh : 1 ≤ h)
    (lh : 1 ≤ Real.log h) (hm : (m : ℝ) ≤ D * h * Real.log h)
    (hk : k ≤ m + h) (lk : 1 ≤ Real.log k) :
    logRate k ≤ (D + 1) * h := by
  have hpos : (0 : ℝ) < h := by exact_mod_cast hh
  have hk' : (k : ℝ) ≤ m + (h : ℝ) := by exact_mod_cast hk
  unfold logRate
  apply (div_le_iff₀ (by linarith : 0 < Real.log k)).mpr
  by_cases kle : k ≤ h
  · have kle' : (k : ℝ) ≤ h := by exact_mod_cast kle
    calc
      _ ≤ (h : ℝ) := kle'
      _ ≤ (D+1) * h := by nlinarith
      _ ≤ _ := le_mul_of_one_le_right (by positivity) lk
  · have le : (h : ℝ) ≤ k := by exact_mod_cast (show h ≤ k by omega)
    have ll := Real.log_le_log hpos le
    calc
      _ ≤ D * h * Real.log h + h := by linarith
      _ ≤ (D + 1) * h * Real.log h := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left ll (by positivity)

/-- Uniform upper bound for all windows of a given length. -/
theorem window_count (D η : ℝ) (hd : 0 ≤ D) (hη : 0 < η) :
    ∃ C : ℝ, ∀ h : ℕ, 1 ≤ h → 1 ≤ Real.log h → ∀ m : ℕ,
      (m : ℝ) ≤ D * h * Real.log h →
      ((misses m h).card : ℝ) ≤ η * ((D+2) * h) + C := by
  obtain ⟨K, hK, hs⟩ := prime_exception
  obtain ⟨C, _, hc⟩ := PartA.prime_capacity_real_windows η hη
  refine ⟨K+C, fun h hh hl m hm => ?_⟩
  let F := (misses m h).filter (fun k => K ≤ k)
  have hf : (F.image term).card = F.card := by
    apply card_image_of_injOn
    intro i hi j hj he
    exact term_inj (by have := (mem_filter.mp hi).2; omega)
      (by have := (mem_filter.mp hj).2; omega) he
  have hcap := hc (F.image term) ((m : ℝ)/2) ((D+2) * h) (by positivity)
  have hpos : (0 : ℝ) < h := by exact_mod_cast hh
  have bound : ((F.image term).card : ℝ) ≤ η * ((D+2) * h) + C := by
    apply hcap
    intro p hp
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hp
    obtain ⟨he, hk'⟩ := mem_filter.mp hk
    obtain ⟨hi, hmis⟩ := mem_filter.mp he
    obtain ⟨lo, up⟩ := mem_Ioc.mp hi
    obtain ⟨pr, lk, lb, ub⟩ := hs k hk' hmis
    have hr := rate_bound hd hh hl hm up lk
    have h₁ : (m : ℝ) < k := by exact_mod_cast lo
    have h₂ : (k : ℝ) ≤ (m : ℝ) + h := by exact_mod_cast up
    exact ⟨pr, by linarith, by nlinarith⟩
  rw [hf] at bound
  have sz : ((misses m h).card : ℝ) ≤ (K : ℝ) + F.card := by
    exact_mod_cast split_misses m h K
  linarith

/-- Proportion of exceptions tends uniformly to zero for starts up to D h log h. -/
theorem uniform_windows (D : ℝ) (hd : 0 ≤ D) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ h : ℕ in atTop, ∀ m : ℕ, (m : ℝ) ≤ D * h * Real.log h →
      ((misses m h).card : ℝ) < ε * h := by
  let η := ε / 2 / (D + 2)
  have hpos : 0 < D + 2 := by linarith
  obtain ⟨C, hc⟩ := window_count D η hd (by dsimp [η]; positivity)
  have logt : Tendsto (fun h : ℕ => Real.log (h : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have tn : Tendsto (fun h : ℕ => (h : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, logt.eventually (eventually_ge_atTop 1),
    tn.eventually (eventually_gt_atTop (C/(ε/2)))] with h hh hl ht
  intro m hm
  have hlt := (div_lt_iff₀ (show 0 < ε/2 by positivity)).mp ht
  have heq : η * ((D+2) * h) = ε/2 * h := by
    rw [← mul_assoc, show η * (D+2) = ε/2 from div_mul_cancel₀ _ hpos.ne']
  have hb := hc h hh hl m hm
  rw [heq] at hb
  linarith

theorem result :
    Tendsto (fun n : ℕ =>
      ((((Icc 1 n).filter (fun k => k < term k)).card : ℕ) : ℝ) / (n : ℝ))
        atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [eventually_ge_atTop 1, uniform_windows 0 le_rfl he] with n hn hb
  have hbad := hb 0 (by simp)
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hI : Ioc 0 n = Icc 1 n := by
    ext i
    simp only [mem_Ioc, mem_Icc]
    omega
  have hc : ((Icc 1 n).filter (fun k => k < term k)).card + (misses 0 n).card = n := by
    simpa only [misses, zero_add, hI, not_lt, Nat.card_Icc, Nat.add_sub_cancel]
      using card_filter_add_card_filter_not (s := Icc 1 n) (fun k => k < term k)
  have hr : ((((Icc 1 n).filter (fun k => k < term k)).card : ℕ) : ℝ) +
      ((misses 0 n).card : ℝ) = n := by exact_mod_cast hc
  rw [Real.dist_eq, div_sub_one hpos.ne', abs_div, abs_of_pos hpos, div_lt_iff₀ hpos]
  have he' : 0 < ε * n := by positivity
  exact abs_lt.mpr ⟨by linarith, by linarith [show 0 ≤ ((misses 0 n).card : ℝ) by positivity]⟩

end EKG.Transfer
end

theorem Conjectures.Oeis.A064413AboveDiagonalDensity : (by
  classical
  exact
    let state : ℕ → Finset ℕ × ℕ := Nat.rec ({1, 2}, 2) (fun _ s =>
      let m := sInf {k : ℕ | 1 < k ∧ k ∉ s.1 ∧ 1 < Nat.gcd k s.2}
      (insert m s.1, m))
    let a := fun n : ℕ => if n < 2 then n else (state (n - 2)).2
    let aboveDiagonalCount (n : ℕ) : ℕ :=
      ((Finset.Icc 1 n).filter (fun k => k < a k)).card
    Filter.Tendsto (fun n : ℕ => (aboveDiagonalCount n : ℝ) / (n : ℝ))
          Filter.atTop (nhds 1)) := by
  exact EKG.Transfer.result
