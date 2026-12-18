import Conjectures.Erdos.P269.Part13
noncomputable section
/- Inlined local module ForcingSampleActual. -/
section



/-! Actual strict clock digits and matched words for finite packets. -/

namespace Erdos269Proof

theorem actualClockEvent_at_strict_count {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime)
    {p k : ℕ} (hpP : p ∈ P) (hk : 0 < k) :
    let t := (k : ℝ) * Real.log p
    actualClockEvent P (smoothLogCount P t) = some ((p : ℝ), (smoothLogCount P t : ℝ)) := by
  exact actualClockEvent_eq_some hP
    ⟨hpP, k, hk, smoothLogCount_at_prime_power (hP p hpP) hpP k⟩

theorem actualClockWord_between_steps {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime)
    {p : ℕ} (hpP : p ∈ P) {first last : ℕ} (h : first ≤ last) :
    PrefixClockSteps (P : Set ℕ) first (actualClockWord P first (last - first)) last := by
  simpa only [Nat.add_sub_of_le h] using prefixClockSteps_actualClockWord hP hpP first (last - first)

theorem forcing_chronology_stable {ι : Type*} (bare actual : ι → ℝ)
    {ε : ℝ} {word : List ι} (hgap : word.Pairwise fun i j => bare i + 2 * ε < bare j)
    (hperturb : ∀ i ∈ word, |actual i - bare i| ≤ ε) :
    word.Pairwise fun i j => actual i < actual j := by
  induction word with
  | nil => simp
  | cons a tail ih =>
    obtain ⟨hfirst, htail⟩ := List.pairwise_cons.mp hgap
    apply List.pairwise_cons.mpr
    refine ⟨?_, ih htail (fun i hi => hperturb i (by simp [hi]))⟩
    intro j hj
    have h₁ := (abs_le.mp (hperturb a (by simp))).2
    have h₂ := (abs_le.mp (hperturb j (by simp [hj]))).1
    linarith [hfirst j hj]

noncomputable def matchedClockWord {I : Type*} (word : I → List (ℝ × ℝ)) :
    List ℝ → List (ℝ × (I → ℝ))
  | [] => []
  | prime :: tail =>
      (prime, fun i => ((word i).headD (prime, 0)).2) ::
        matchedClockWord (fun i => (word i).tail) tail

theorem matchedClockWord_for_copy {I : Type*} (word : I → List (ℝ × ℝ)) (primes : List ℝ)
    (hword : ∀ i, (word i).map Prod.fst = primes) (i : I) :
    (matchedClockWord word primes).map (fun e => (e.1, e.2 i)) = word i := by
  induction primes generalizing word with
  | nil =>
    simpa [matchedClockWord] using (List.map_eq_nil_iff.mp (hword i)).symm
  | cons p tail ih =>
    have ht : ∀ j, ((word j).tail.map Prod.fst) = tail := by
      intro j
      simpa [List.map_tail] using congrArg List.tail (hword j)
    simp only [matchedClockWord, List.map_cons, ih _ ht]
    cases he : word i with
    | nil =>
      have hn := hword i
      simp [he] at hn
    | cons first rest =>
      have hp : first.1 = p := by simpa [he] using congrArg List.head? (hword i)
      simp [← hp]

theorem matchedClockWord_multipliers {I : Type*} (word : I → List (ℝ × ℝ)) (primes : List ℝ) :
    (matchedClockWord word primes).map Prod.fst = primes := by
  induction primes generalizing word with
  | nil => rfl
  | cons p tail ih => simp [matchedClockWord, ih]

theorem matched_actualClockWord_steps {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime)
    {p : ℕ} (hpP : p ∈ P) {I : Type*} (first last : I → ℕ)
    (horder : ∀ i, first i ≤ last i) (primes : List ℝ)
    (hmatch : ∀ i, (actualClockWord P (first i) (last i - first i)).map Prod.fst = primes) :
    ∃ word : List (ℝ × (I → ℝ)), word.map Prod.fst = primes ∧
      ∀ i, PrefixClockSteps (P : Set ℕ) (first i)
        (word.map (fun e => (e.1, e.2 i))) (last i) := by
  let raw := fun i => actualClockWord P (first i) (last i - first i)
  refine ⟨matchedClockWord raw primes, matchedClockWord_multipliers _ _, ?_⟩
  intro i
  rw [matchedClockWord_for_copy _ _ hmatch]
  exact actualClockWord_between_steps hP hpP (horder i)

end Erdos269Proof

end

/- Inlined local module NoncentralClockWord. -/
section



/-! The actual initial segment word on a half-open interval of log times. -/

namespace Erdos269Proof

open scoped Classical

theorem smoothLogCount_mono (P : Finset ℕ) : Monotone (smoothLogCount P) := by
  intro t u htu
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hs, ht⟩ := mem_smoothLogPoints.mp hn
  exact mem_smoothLogPoints.mpr ⟨hs, ht.trans_le htu⟩

theorem lt_smoothLogCount_iff_log_sequence_lt {P : Finset ℕ} {p : ℕ}
    (hp : p.Prime) (hpP : p ∈ P) (n : ℕ) (t : ℝ) :
    n < smoothLogCount P t ↔ Real.log (Erdos269.a (P : Set ℕ) n) < t := by
  let a := Erdos269.a (P : Set ℕ) n
  have hcount : smoothLogCount P (Real.log a) = n :=
    smoothLogCount_at_sequence hp hpP n
  constructor
  · intro hn
    by_contra! h
    have hh := smoothLogCount_mono P (show t ≤ Real.log a from h)
    omega
  · intro ht
    have hs : smoothLogPoints P (Real.log a) ⊂ smoothLogPoints P t := by
      apply Finset.ssubset_iff_subset_ne.mpr
      constructor
      · intro b hb
        obtain ⟨hs, hlt⟩ := mem_smoothLogPoints.mp hb
        exact mem_smoothLogPoints.mpr ⟨hs, hlt.trans ht⟩
      · intro he
        have hin : a ∈ smoothLogPoints P t :=
          mem_smoothLogPoints.mpr ⟨sequence_smooth hp hpP n, ht⟩
        rw [← he] at hin
        exact (lt_irrefl (Real.log a)) (mem_smoothLogPoints.mp hin).2
    have hl : smoothLogCount P (Real.log a) < smoothLogCount P t := Finset.card_lt_card hs
    rwa [hcount] at hl

theorem smoothLogCount_le_iff_le_log_sequence {P : Finset ℕ} {p : ℕ}
    (hp : p.Prime) (hpP : p ∈ P) (n : ℕ) (t : ℝ) :
    smoothLogCount P t ≤ n ↔ t ≤ Real.log (Erdos269.a (P : Set ℕ) n) := by
  simpa only [not_lt] using not_congr (lt_smoothLogCount_iff_log_sequence_lt hp hpP n t)

theorem smoothLogCount_lt_of_prime_clock_lt {P : Finset ℕ} {p q : P}
    (hP : ∀ p ∈ P, p.Prime) {k l : ℕ}
    (h : (k : ℝ) * Real.log (p : ℕ) < (l : ℝ) * Real.log (q : ℕ)) :
    smoothLogCount P ((k : ℝ) * Real.log (p : ℕ)) <
      smoothLogCount P ((l : ℝ) * Real.log (q : ℕ)) := by
  rw [lt_smoothLogCount_iff_log_sequence_lt (hP p p.property) p.property,
    smoothLogCount_at_prime_power (hP p p.property) p.property, Nat.cast_pow, Real.log_pow]
  exact h

theorem mem_actualClockWord_iff {P : Finset ℕ} {first len : ℕ} {e : ℝ × ℝ} :
    e ∈ actualClockWord P first len ↔
      ∃ n : ℕ, first ≤ n ∧ n < first + len ∧ actualClockEvent P n = some e := by
  induction len generalizing first with
  | zero =>
    simp [actualClockWord]
    intro _ hl hr
    omega
  | succ len ih =>
    rw [actualClockWord, List.mem_append, ih]
    have hfirst : e ∈ (actualClockEvent P first).toList ↔
        actualClockEvent P first = some e := by
      cases h : actualClockEvent P first <;> simp [eq_comm]
    rw [hfirst]
    constructor
    · rintro (hn | ⟨n, hl, hr, he⟩)
      · exact ⟨first, le_rfl, by omega, hn⟩
      · exact ⟨n, by omega, by omega, he⟩
    · rintro ⟨n, hl, hr, h⟩
      by_cases he : n = first
      · exact Or.inl (he ▸ h)
      · exact Or.inr ⟨n, by omega, by omega, h⟩

theorem actualClockEvent_some_labels {P : Finset ℕ} {n : ℕ} {e : ℝ × ℝ}
    (h : actualClockEvent P n = some e) :
    ∃ p : ℕ, IsPrimeClockEvent P n p ∧ e = ((p : ℝ), (n : ℝ)) := by
  unfold actualClockEvent at h
  split at h
  · rename_i h'
    exact ⟨h'.choose, h'.choose_spec, (Option.some.inj h).symm⟩
  · cases h

theorem actualClockWord_pairwise_snd (P : Finset ℕ) (first len : ℕ) :
    (actualClockWord P first len).Pairwise (fun a b => a.2 < b.2) := by
  induction len generalizing first with
  | zero => simp [actualClockWord]
  | succ len ih =>
    rw [actualClockWord]
    cases he : actualClockEvent P first with
    | none => simpa using ih (first + 1)
    | some e =>
      simp only [Option.toList_some, List.singleton_append, List.pairwise_cons]
      refine ⟨?_, ih (first + 1)⟩
      intro f hf
      obtain ⟨n, hn, _, hfn⟩ := mem_actualClockWord_iff.mp hf
      obtain ⟨p, _, rfl⟩ := actualClockEvent_some_labels he
      obtain ⟨q, _, rfl⟩ := actualClockEvent_some_labels hfn
      change (first : ℝ) < (n : ℝ)
      exact_mod_cast (show first < n by omega)

noncomputable def primeClockTime {P : Finset ℕ} (a : P × ℕ) : ℝ :=
  (a.2 : ℝ) * Real.log (a.1 : ℕ)

noncomputable def primeClockDigit (P : Finset ℕ) (a : P × ℕ) : ℝ × ℝ :=
  ((a.1 : ℕ), (smoothLogCount P (primeClockTime a) : ℝ))

theorem actualClockWord_eq_of_prime_power_roster {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) {p : ℕ} (hpP : p ∈ P) {a b : ℝ} (hab : a ≤ b)
    {roster : List (P × ℕ)} (horder : roster.Pairwise (fun e f => primeClockTime e < primeClockTime f))
    (hroster : ∀ e : P × ℕ, e ∈ roster ↔ 0 < e.2 ∧ a ≤ primeClockTime e ∧ primeClockTime e < b) :
    actualClockWord P (smoothLogCount P a) (smoothLogCount P b - smoothLogCount P a) =
      roster.map (primeClockDigit P) := by
  classical
  let r (x y : ℝ × ℝ) := x.2 < y.2
  have : Std.Irrefl r := ⟨fun _ => lt_irrefl _⟩
  have : Std.Antisymm r := ⟨fun _ _ h₁ h₂ => (lt_asymm h₁ h₂).elim⟩
  have hsorted : (roster.map (primeClockDigit P)).Pairwise r := by
    rw [List.pairwise_map]
    apply horder.imp
    intro x y hxy
    change (smoothLogCount P (primeClockTime x) : ℝ) < (smoothLogCount P (primeClockTime y) : ℝ)
    exact_mod_cast smoothLogCount_lt_of_prime_clock_lt hP hxy
  apply (actualClockWord_pairwise_snd _ _ _).eq_of_mem_iff hsorted
  intro e
  have hsum : smoothLogCount P a + (smoothLogCount P b - smoothLogCount P a) =
      smoothLogCount P b := Nat.add_sub_of_le (smoothLogCount_mono P hab)
  rw [mem_actualClockWord_iff, hsum, List.mem_map]
  constructor
  · rintro ⟨n, ha, hb, he⟩
    obtain ⟨q, ⟨hq, k, hk, hprime⟩, rfl⟩ := actualClockEvent_some_labels he
    let f : P × ℕ := (⟨q, hq⟩, k)
    have ht : Real.log (Erdos269.a (P : Set ℕ) n) = primeClockTime f := by
      rw [hprime, Nat.cast_pow, Real.log_pow]
      rfl
    refine ⟨f, (hroster f).mpr ⟨hk, ?_, ?_⟩, ?_⟩
    · rw [← ht]
      exact (smoothLogCount_le_iff_le_log_sequence (hP p hpP) hpP n a).mp ha
    · rw [← ht]
      exact (lt_smoothLogCount_iff_log_sequence_lt (hP p hpP) hpP n b).mp hb
    · dsimp only [primeClockDigit]
      rw [← ht, smoothLogCount_at_sequence (hP p hpP) hpP]
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨hk, ha, hb⟩ := (hroster f).mp hf
    let n := smoothLogCount P (primeClockTime f)
    have he : Erdos269.a (P : Set ℕ) n = (f.1 : ℕ) ^ f.2 :=
      smoothLogCount_at_prime_power (hP f.1 f.1.property) f.1.property f.2
    have ht : Real.log (Erdos269.a (P : Set ℕ) n) = primeClockTime f := by
      rw [he, Nat.cast_pow, Real.log_pow]
      rfl
    refine ⟨n, smoothLogCount_mono P ha,
      (lt_smoothLogCount_iff_log_sequence_lt (hP p hpP) hpP n b).mpr (ht ▸ hb), ?_⟩
    exact actualClockEvent_eq_some hP ⟨f.1.property, f.2, hk, he⟩

end Erdos269Proof

end

/- Inlined local module NoncentralClockGaps. -/
section





/-! Quantitative gaps for distinct bare offsets away from central ties. -/

namespace Erdos269Proof

open scoped Classical

noncomputable def bareClockOffset {P : Finset ℕ} (a : P × ℤ) : ℝ :=
  (a.2 : ℝ) * Real.log (a.1 : ℕ)

noncomputable def clockOffsetRoster (P : Finset ℕ) (H : ℕ) : Finset (P × ℤ) :=
  Finset.univ ×ˢ Finset.Icc (-(H : ℤ)) (H : ℤ)

theorem mem_clockOffsetRoster {P : Finset ℕ} {H : ℕ} {a : P × ℤ} :
    a ∈ clockOffsetRoster P H ↔ |(a.2 : ℝ)| ≤ (H : ℝ) := by
  simp only [clockOffsetRoster, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Icc,
    abs_le]
  exact_mod_cast Iff.rfl

theorem clockOffsetRoster_card (P : Finset ℕ) (H : ℕ) :
    (clockOffsetRoster P H).card = P.card * (2 * H + 1) := by
  rw [clockOffsetRoster, Finset.card_product, Finset.card_univ, Fintype.card_coe, Int.card_Icc]
  congr 1
  omega

noncomputable def bareClockGap (c κ : ℝ) (H : ℕ) : ℝ :=
  c * (2 * (H : ℝ)) ^ (-κ)

theorem bareClockOffset_abs_sub_ge {P : Finset ℕ} {c κ : ℝ}
    (hsep : PrimeLogSeparation (fun p : P => (p : ℕ)) c κ) {H : ℕ} (hH : 0 < H)
    {a b : P × ℤ} (ha : a ∈ clockOffsetRoster P H) (hb : b ∈ clockOffsetRoster P H)
    (hne : a ≠ b) (hcentral : a.2 ≠ 0 ∨ b.2 ≠ 0) :
    bareClockGap c κ H ≤ |bareClockOffset a - bareClockOffset b| := by
  classical
  have haH := mem_clockOffsetRoster.mp ha
  have hbH := mem_clockOffsetRoster.mp hb
  let z (p : P) : ℤ := (if p = a.1 then a.2 else 0) - (if p = b.1 then b.2 else 0)
  have hz (p : P) : |(z p : ℝ)| ≤ 2 * (H : ℝ) := by
    have h₁ : |((if p = a.1 then a.2 else 0 : ℤ) : ℝ)| ≤ (H : ℝ) := by
      split <;> simp_all
    have h₂ : |((if p = b.1 then b.2 else 0 : ℤ) : ℝ)| ≤ (H : ℝ) := by
      split <;> simp_all
    simp only [z, Int.cast_sub]
    exact (abs_sub _ _).trans (by linarith only [h₁, h₂])
  have hnz : ∃ p, z p ≠ 0 := by
    by_cases h : a.1 = b.1
    · have h₂ : a.2 ≠ b.2 := fun he => hne (Prod.ext h he)
      exact ⟨a.1, by simpa [z, h, sub_ne_zero] using h₂⟩
    · rcases hcentral with h₁ | h₂
      · exact ⟨a.1, by simpa [z, h] using h₁⟩
      · exact ⟨b.1, by simpa [z, Ne.symm h] using h₂⟩
  have he : primeLogForm (fun p : P => (p : ℕ)) z = bareClockOffset a - bareClockOffset b := by
    have hi (p q : P) (k : ℤ) : ((if p = q then k else 0 : ℤ) : ℝ) * Real.log (p : ℕ) =
        if p = q then (k : ℝ) * Real.log (p : ℕ) else 0 := by
      split <;> simp_all
    simp only [primeLogForm, z, Int.cast_sub, sub_mul, Finset.sum_sub_distrib, hi, bareClockOffset]
    simp
  have h1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  simpa only [bareClockGap, he] using hsep (2 * (H : ℝ)) (by linarith only [h1]) z hz hnz

theorem bareClockGap_pos {c κ : ℝ} {H : ℕ} (hc : 0 < c) (hH : 0 < H) :
    0 < bareClockGap c κ H := by
  have hHR : (0 : ℝ) < H := by exact_mod_cast hH
  unfold bareClockGap
  positivity

theorem bareClockOffset_order_stable {P : Finset ℕ} {c κ ε : ℝ} {H : ℕ}
    (hsep : PrimeLogSeparation (fun p : P => (p : ℕ)) c κ) (hH : 0 < H)
    (hε : 2 * ε < bareClockGap c κ H) {word : List (P × ℤ)}
    (hword : word.Pairwise (fun a b => bareClockOffset a < bareClockOffset b))
    (hmem : ∀ a ∈ word, a ∈ clockOffsetRoster P H)
    (hnonzero : ∀ a ∈ word, a.2 ≠ 0)
    (actual : P × ℤ → ℝ)
    (hperturb : ∀ a ∈ word, |actual a - bareClockOffset a| ≤ ε) :
    word.Pairwise (fun a b => actual a < actual b) := by
  apply forcing_chronology_stable bareClockOffset actual _ hperturb
  apply hword.imp_of_mem
  intro a b ha hb hab
  have hne : a ≠ b := by intro h; subst b; exact (lt_irrefl _) hab
  have hgap := bareClockOffset_abs_sub_ge hsep hH (hmem a ha) (hmem b hb) hne
    (Or.inl (hnonzero a ha))
  rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hab)] at hgap
  linarith only [hε, hgap]

theorem bareClockOffset_noncentral_abs_ge {P : Finset ℕ} {c κ : ℝ} {H : ℕ}
    (hsep : PrimeLogSeparation (fun p : P => (p : ℕ)) c κ) (hH : 0 < H)
    {a : P × ℤ} (ha : a ∈ clockOffsetRoster P H) (hn : a.2 ≠ 0) :
    bareClockGap c κ H ≤ |bareClockOffset a| := by
  let b : P × ℤ := (a.1, 0)
  have hb : b ∈ clockOffsetRoster P H := by simp [b, mem_clockOffsetRoster]
  have hne : a ≠ b := fun he => hn (congrArg Prod.snd he)
  simpa [b, bareClockOffset] using
    bareClockOffset_abs_sub_ge hsep hH ha hb hne (Or.inl hn)

end Erdos269Proof

end

/- Inlined local module NoncentralClockEndpoints. -/
section



/-! A common cutoff can be chosen in a unit interval by finite counting. -/

namespace Erdos269Proof

open scoped Classical

theorem exists_clock_endpoint {α : Type*} (s : Finset α) (bare : α → ℝ)
    (start : ℝ) {ε : ℝ} (hsmall : 2 * ε < 1 / ((s.card : ℝ) + 1)) :
    ∃ endpoint : ℝ, start ≤ endpoint ∧ endpoint < start + 1 ∧
      ∀ a ∈ s, ε < |bare a - endpoint| := by
  classical
  let d := (s.card : ℝ) + 1
  have hd : 0 < d := by dsimp [d]; positivity
  let t (i : Fin (s.card + 1)) := start + ((i : ℕ) : ℝ) / d
  have ht₀ (i : Fin (s.card + 1)) : start ≤ t i :=
    le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) hd.le)
  have ht₁ (i : Fin (s.card + 1)) : t i < start + 1 := by
    have hi : ((i : ℕ) : ℝ) < d := by
      dsimp [d]
      exact_mod_cast i.isLt
    have hd' : ((i : ℕ) : ℝ) / d < 1 := (div_lt_iff₀ hd).mpr (by simpa only [one_mul] using hi)
    exact add_lt_add_right hd' _
  by_contra! h
  have hex (i : Fin (s.card + 1)) : ∃ a : s, |bare a - t i| ≤ ε := by
    obtain ⟨a, ha, he⟩ := h (t i) (ht₀ i) (ht₁ i)
    exact ⟨⟨a, ha⟩, he⟩
  choose f hf using hex
  have hcard : Fintype.card s < Fintype.card (Fin (s.card + 1)) := by simp
  obtain ⟨i, j, he, hn⟩ := Function.not_injective_iff.mp
    (Fintype.not_injective_of_card_lt f hcard)
  have hge : 1 ≤ |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| := by
    rcases lt_or_gt_of_ne (fun e : (i : ℕ) = j => hn (Fin.ext e)) with hl | hl
    · have hr : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hl)
      rw [abs_of_nonpos (by linarith only [hr])]
      linarith only [hr]
    · have hr : ((j : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hl)
      rw [abs_of_nonneg (by linarith only [hr])]
      linarith only [hr]
  have htsep : 1 / d ≤ |t i - t j| := by
    have hdiff : t i - t j = (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) / d := by
      dsimp [t]
      rw [sub_div]
      ring
    rw [hdiff, abs_div, abs_of_pos hd]
    exact div_le_div_of_nonneg_right hge hd.le
  have hsum : |t i - t j| ≤ 2 * ε := by
    have he₁ := hf i
    have he₂ := hf j
    rw [he, abs_sub_comm] at he₁
    exact (abs_sub_le _ (bare (f j)) _).trans (by linarith only [he₁, he₂])
  exact (not_lt_of_ge (htsep.trans hsum)) hsmall

theorem perturbed_clock_lt_endpoint_iff {bare actual endpoint ε : ℝ}
    (hperturb : |actual - bare| ≤ ε) (haway : ε < |bare - endpoint|) :
    actual < endpoint ↔ bare < endpoint := by
  obtain ⟨h₀,h₁⟩ := abs_le.mp hperturb
  by_cases h : bare < endpoint
  · rw [abs_of_neg (sub_neg.mpr h)] at haway
    exact iff_of_true (by linarith only [h₁,haway]) h
  · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt h))] at haway
    exact iff_of_false (by linarith only [h₀,haway]) h

theorem perturbed_clock_in_interval_iff {bare actual left right ε : ℝ}
    (hperturb : |actual - bare| ≤ ε) (hleft : ε < |bare - left|) (hright : ε < |bare - right|) :
    actual ∈ Set.Ico left right ↔ bare ∈ Set.Ico left right := by
  simpa only [Set.mem_Ico, not_lt] using
    (not_congr (perturbed_clock_lt_endpoint_iff hperturb hleft)).and
      (perturbed_clock_lt_endpoint_iff hperturb hright)

theorem center_cutoffs_avoid_bare_clock {P : Finset ℕ} {c κ ε middle : ℝ} {H : ℕ}
    (hsep : PrimeLogSeparation (fun p : P => (p : ℕ)) c κ) (hH : 0 < H)
    (hε₀ : 0 ≤ ε) (hmiddle : ε < middle) (hmarg : middle + ε < bareClockGap c κ H)
    {a : P × ℤ} (ha : a ∈ clockOffsetRoster P H) :
    ε < |bareClockOffset a - (-middle)| ∧ ε < |bareClockOffset a - middle| := by
  have hm₀ : 0 < middle := hε₀.trans_lt hmiddle
  by_cases hn : a.2 = 0
  · simp only [bareClockOffset, hn, Int.cast_zero, zero_mul, zero_sub, neg_neg, abs_neg,
      abs_of_pos hm₀]
    exact ⟨hmiddle, hmiddle⟩
  · have hgap := bareClockOffset_noncentral_abs_ge hsep hH ha hn
    have h₀ := abs_sub_le (bareClockOffset a) (-middle) 0
    have h₁ := abs_sub_le (bareClockOffset a) middle 0
    simp only [sub_zero, abs_neg, abs_of_pos hm₀] at h₀ h₁
    constructor <;> linarith only [h₀, h₁, hgap, hmarg]

end Erdos269Proof

end

/- Inlined local module NoncentralClockOffsets. -/
section




/-! Relating bounded offsets and real-time cutoffs to actual prime powers. -/

namespace Erdos269Proof

open scoped Classical

noncomputable def clockCopyOffset {P : Finset ℕ} (center : P → ℤ) (reference : ℝ)
    (a : P × ℤ) : ℝ :=
  (((center a.1 + a.2 : ℤ) : ℝ) * Real.log (a.1 : ℕ)) - reference

theorem clockCopyOffset_sub_bare {P : Finset ℕ} (center : P → ℤ) (reference : ℝ) (a : P × ℤ) :
    clockCopyOffset center reference a - bareClockOffset a =
      (center a.1 : ℝ) * Real.log (a.1 : ℕ) - reference := by
  simp only [clockCopyOffset, bareClockOffset, Int.cast_add]
  ring

def clockCopyEvent {P : Finset ℕ} (center : P → ℤ) (a : P × ℤ) : P × ℕ :=
  (a.1, (center a.1 + a.2).toNat)

theorem clockCopyEvent_pos {P : Finset ℕ} {center : P → ℤ} {a : P × ℤ}
    (h : 0 < center a.1 + a.2) : 0 < (clockCopyEvent center a).2 := by
  dsimp [clockCopyEvent]
  omega

theorem primeClockTime_clockCopyEvent {P : Finset ℕ} {center : P → ℤ} {a : P × ℤ}
    (h : 0 ≤ center a.1 + a.2) (reference : ℝ) :
    primeClockTime (clockCopyEvent center a) = reference + clockCopyOffset center reference a := by
  rw [primeClockTime, clockCopyEvent, clockCopyOffset]
  have hcast : ((center a.1 + a.2).toNat : ℝ) = ((center a.1 + a.2 : ℤ) : ℝ) := by
    exact_mod_cast Int.natCast_toNat_eq_self.mpr h
  simp only [hcast]
  ring

theorem clockCopyOffset_in_roster {P : Finset ℕ} {center : P → ℤ} {reference ℓ ε A : ℝ}
    {H : ℕ} (hℓ : 0 < ℓ) (hprime : ∀ p : P, ℓ ≤ Real.log (p : ℕ))
    (hbound : A + ε ≤ (H : ℝ) * ℓ)
    (hphase : ∀ p : P, |(center p : ℝ) * Real.log (p : ℕ) - reference| ≤ ε)
    {a : P × ℤ} (hin : |clockCopyOffset center reference a| ≤ A) :
    a ∈ clockOffsetRoster P H := by
  rw [mem_clockOffsetRoster]
  have hperturb : |clockCopyOffset center reference a - bareClockOffset a| ≤ ε := by
    rw [clockCopyOffset_sub_bare]
    exact hphase a.1
  have hbare : |bareClockOffset a| ≤ A + ε := by
    have h := abs_sub_le (bareClockOffset a) (clockCopyOffset center reference a) 0
    rw [sub_zero, sub_zero, abs_sub_comm] at h
    exact h.trans (by linarith only [hperturb, hin])
  have hloga : 0 < Real.log (a.1 : ℕ) := hℓ.trans_le (hprime a.1)
  have hmul : |(a.2 : ℝ)| * ℓ ≤ (H : ℝ) * ℓ := calc
    _ ≤ |(a.2 : ℝ)| * Real.log (a.1 : ℕ) := mul_le_mul_of_nonneg_left (hprime a.1) (abs_nonneg _)
    _ = |bareClockOffset a| := by rw [bareClockOffset, abs_mul, abs_of_pos hloga]
    _ ≤ A + ε := hbare
    _ ≤ _ := hbound
  exact le_of_mul_le_mul_right hmul hℓ

theorem clockCopyExponent_pos_of_mem {P : Finset ℕ} {center : P → ℤ} {H : ℕ}
    (hc : ∀ p : P, (H : ℤ) < center p) {a : P × ℤ} (ha : a ∈ clockOffsetRoster P H) :
    0 < center a.1 + a.2 := by
  obtain ⟨h₀, _⟩ := abs_le.mp (mem_clockOffsetRoster.mp ha)
  have h₀' : -(H : ℤ) ≤ a.2 := by exact_mod_cast h₀
  have h := hc a.1
  omega

theorem actualClockWord_eq_of_offset_roster {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) {p : ℕ} (hpP : p ∈ P)
    (center : P → ℤ) (reference : ℝ) {left right : ℝ} (hlr : left ≤ right)
    {word : List (P × ℤ)}
    (hmem : ∀ a, a ∈ word ↔ clockCopyOffset center reference a ∈ Set.Ico left right)
    (hpos : ∀ a ∈ word, 0 < center a.1 + a.2)
    (horder : word.Pairwise (fun a b => clockCopyOffset center reference a <
      clockCopyOffset center reference b)) :
    actualClockWord P (smoothLogCount P (reference + left))
      (smoothLogCount P (reference + right) - smoothLogCount P (reference + left)) =
        word.map (fun a => primeClockDigit P (clockCopyEvent center a)) := by
  change _ = word.map (primeClockDigit P ∘ clockCopyEvent center)
  rw [← List.map_map]
  apply actualClockWord_eq_of_prime_power_roster hP hpP (add_le_add_right hlr _)
  · rw [List.pairwise_map]
    apply horder.imp_of_mem
    intro a b ha hb hab
    rw [primeClockTime_clockCopyEvent (hpos a ha).le, primeClockTime_clockCopyEvent (hpos b hb).le]
    exact add_lt_add_right hab _
  · intro e
    rw [List.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      have hh := (hmem a).mp ha
      rw [primeClockTime_clockCopyEvent (hpos a ha).le]
      exact ⟨clockCopyEvent_pos (hpos a ha), add_le_add_right hh.1 _, add_lt_add_right hh.2 _⟩
    · rintro ⟨_, h₀, h₁⟩
      let a : P × ℤ := (e.1, (e.2 : ℤ) - center e.1)
      have hcancel : center a.1 + a.2 = (e.2 : ℤ) := by dsimp [a]; omega
      have he : clockCopyEvent center a = e := by dsimp [clockCopyEvent]; rw [hcancel]; simp [a]
      rw [← he, primeClockTime_clockCopyEvent (by rw [hcancel]; positivity) reference] at h₀ h₁
      exact ⟨a, (hmem a).mpr ⟨by linarith only [h₀], by linarith only [h₁]⟩, he⟩

noncomputable def clockSort {α : Type*} (time : α → ℝ) (s : Finset α) : List α :=
  s.toList.mergeSort (fun a b => time a ≤ time b)

theorem clockSort_perm {α : Type*} (time : α → ℝ) (s : Finset α) :
    (clockSort time s).Perm s.toList := List.mergeSort_perm _ _

theorem mem_clockSort {α : Type*} {time : α → ℝ} {s : Finset α} {a : α} :
    a ∈ clockSort time s ↔ a ∈ s :=
  ((clockSort_perm time s).mem_iff).trans Finset.mem_toList

theorem clockSort_pairwise_lt {α : Type*} {time : α → ℝ} {s : Finset α}
    (hinj : Set.InjOn time (s : Set α)) :
    (clockSort time s).Pairwise (fun a b => time a < time b) := by
  let r (a b : α) := time a ≤ time b
  have : IsTrans α r := ⟨fun _ _ _ => le_trans⟩
  have : Std.Total r := ⟨fun a b => le_total (time a) (time b)⟩
  have hle : (clockSort time s).Pairwise r := List.pairwise_mergeSort' r _
  have hn : (clockSort time s).Nodup := (clockSort_perm time s).nodup_iff.mpr s.nodup_toList
  have hboth := List.pairwise_and_iff.mpr ⟨hle, hn⟩
  apply hboth.imp_of_mem
  intro a b ha hb h
  exact h.1.lt_of_ne (fun he => h.2 (hinj (mem_clockSort.mp ha) (mem_clockSort.mp hb) he))

theorem primeClockTime_inj_of_positive {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {a b : P × ℕ} (ha : 0 < a.2) (he : primeClockTime a = primeClockTime b) :
    a = b := by
  have hlog : Real.log (((a.1 : ℕ) ^ a.2 : ℕ) : ℝ) =
      Real.log (((b.1 : ℕ) ^ b.2 : ℕ) : ℝ) := by
    simpa only [Nat.cast_pow, Real.log_pow, primeClockTime] using he
  have hA : (0 : ℝ) < ((a.1 : ℕ) ^ a.2 : ℕ) := by exact_mod_cast pow_pos (hP a.1 a.1.property).pos _
  have hB : (0 : ℝ) < ((b.1 : ℕ) ^ b.2 : ℕ) := by exact_mod_cast pow_pos (hP b.1 b.1.property).pos _
  have hpows : (a.1 : ℕ) ^ a.2 = (b.1 : ℕ) ^ b.2 := by
    exact_mod_cast (Real.strictMonoOn_log.injOn (Set.mem_Ioi.mpr hA) (Set.mem_Ioi.mpr hB) hlog)
  have hprime : a.1 = b.1 := by
    apply Subtype.ext
    by_contra hne
    exact distinct_prime_powers_ne (hP b.1 b.1.property) (hP a.1 a.1.property) hne ha hpows
  have hperiod : 0 < Real.log (b.1 : ℕ) := Real.log_pos (by exact_mod_cast (hP b.1 b.1.property).one_lt)
  simp only [primeClockTime, hprime] at he
  exact Prod.ext hprime (by exact_mod_cast mul_right_cancel₀ hperiod.ne' he)

end Erdos269Proof

end

/- Inlined local module TargetForcingSample. -/
section




/-! Selecting four bases in one block and using the same signed packet on the two buffers. -/

namespace Erdos269Proof

open scoped Pointwise

noncomputable def forcingCopySum {D : Type*} [Fintype D]
    (sign : D → ℤ) (u : D → ℝ) : ℝ := ∑ d, (sign d : ℝ) * u d

def forcingCornerSign : Fin 4 → ℤ := ![1, -1, -1, 1]

private theorem forcing_packet_sum {D : Type*} [Fintype D]
    (sign : D → ℤ) (u : Fin 4 × D → ℝ) :
    (∑ i : Fin 4 × D, ((forcingCornerSign i.1 * sign i.2 : ℤ) : ℝ) * u i) =
      forcingCopySum sign (fun d => u (3, d)) - forcingCopySum sign (fun d => u (1, d)) -
      forcingCopySum sign (fun d => u (2, d)) + forcingCopySum sign (fun d => u (0, d)) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_four]
  simp [forcingCornerSign, forcingCopySum, Finset.sum_neg_distrib]
  ring

private theorem forcing_abs_four {u₀ u₁ u₂ u₃ D : ℝ}
    (h₀ : |u₀| ≤ D) (h₁ : |u₁| ≤ D) (h₂ : |u₂| ≤ D) (h₃ : |u₃| ≤ D) :
    |u₃ - u₁ - u₂ + u₀| ≤ 4 * D := by
  apply (abs_add_le _ _).trans
  have h := (abs_sub (u₃ - u₁) u₂).trans
    (add_le_add ((abs_sub u₃ u₁).trans (add_le_add h₃ h₁)) h₂)
  linarith

/-- Finite input from one surviving small phase cell of a fixed-sign time block. -/
structure ForcingSampleBlock (P : Set ℕ) (G D Profile : Type*)
    [AddCommGroup G] [DecidableEq G] [Fintype D] [Fintype Profile] (b : ℤ) where
  bases : Finset G
  shortDifferences : Finset G
  profile : G → Profile
  time : G →+ ℝ
  A : ℝ
  B : ℝ
  edge : ℝ
  edgeNonneg : 0 ≤ edge
  population : ℕ
  populationPos : 0 < population
  enough : Fintype.card Profile * population ≤ bases.card
  shortComplete : ∀ x ∈ bases, ∀ y ∈ bases, |time y - time x| ≤ edge → y - x ∈ shortDifferences
  energy : (bases + bases).card * (2 * (shortDifferences.card + 1)) < population ^ 2
  timeMem : ∀ x ∈ bases, time x ∈ Set.Icc A B
  sign : D → ℤ
  start : G → D → ℕ
  precentral : G → D → ℕ
  postcentral : G → D → ℕ
  finish : G → D → ℕ
  left : List (ℝ × (G → D → ℝ))
  center : G → D → List (ℝ × ℝ)
  right : List (ℝ × (G → D → ℝ))
  reference : G → D → ℝ
  centralProduct : ℝ
  leftSteps : ∀ x ∈ bases, ∀ d, PrefixClockSteps P (start x d)
    (left.map fun event => (event.1, event.2 x d)) (precentral x d)
  centerSteps : ∀ x ∈ bases, ∀ d, PrefixClockSteps P (precentral x d) (center x d) (postcentral x d)
  rightSteps : ∀ x ∈ bases, ∀ d, PrefixClockSteps P (postcentral x d)
    (right.map fun event => (event.1, event.2 x d)) (finish x d)
  leftBalance : ∀ event ∈ left, ∀ x₀ ∈ bases, ∀ x₁ ∈ bases, ∀ x₂ ∈ bases, ∀ x₃ ∈ bases,
    x₀ + x₃ = x₁ + x₂ → profile x₀ = profile x₁ → profile x₀ = profile x₂ →
      profile x₀ = profile x₃ →
      forcingCopySum sign (event.2 x₀) + forcingCopySum sign (event.2 x₃) =
        forcingCopySum sign (event.2 x₁) + forcingCopySum sign (event.2 x₂)
  preBound : ℝ
  preSmall : ∀ x ∈ bases, |forcingCopySum sign (fun d => prefixState P (precentral x d))| ≤ preBound
  leftContract : |(b : ℝ)| * (4 * preBound) < |(left.map Prod.fst).prod|
  centerMultiplier : ∀ x ∈ bases, ∀ d, ((center x d).map Prod.fst).prod = centralProduct
  rightMultiplier : ∀ e ∈ right, 1 ≤ e.1
  rightDigits : ℝ
  rightError : ℝ
  rightDigitsNonneg : 0 ≤ rightDigits
  rightErrorNonneg : 0 ≤ rightError
  rightDigitSmall : ∀ event ∈ right, ∀ x ∈ bases, |forcingCopySum sign (event.2 x)| ≤ rightDigits
  finishSmall : ∀ x ∈ bases, |forcingCopySum sign (fun d => prefixState P (finish x d))| ≤
    rightDigits + (right.map Prod.fst).prod * rightError
  referenceBound : ℝ
  referenceSmall : ∀ x ∈ bases, |forcingCopySum sign (reference x)| ≤ referenceBound
  model : G → ℝ → ℝ
  curvature : ℝ
  approximation : ℝ
  curvatureNonneg : 0 ≤ curvature
  modelDifferentiable : ∀ z ∈ bases, Differentiable ℝ (model z)
  modelDerivDifferentiable : ∀ z ∈ bases, Differentiable ℝ (deriv (model z))
  modelCurvature : ∀ z ∈ bases,
    (∀ t ∈ Set.Icc A B, curvature ≤ deriv (deriv (model z)) t) ∨
      (∀ t ∈ Set.Icc A B, deriv (deriv (model z)) t ≤ -curvature)
  modelApprox : ∀ z ∈ bases, ∀ x ∈ bases,
    |forcingCopySum sign (fun d => clockDigitSum (center x d) - reference x d) -
      model z (time x)| ≤ approximation
  margin : 4 * (rightDigits + rightError + referenceBound + approximation) <
    curvature * edge ^ 2

theorem ForcingSampleBlock.to_prefix_sample {P : Set ℕ} {G D Profile : Type*}
    [AddCommGroup G] [DecidableEq G] [Fintype D] [Fintype Profile] [Nonempty Profile]
    {b : ℤ} (block : ForcingSampleBlock P G D Profile b) :
    Nonempty (PrefixForcingSample P (Fin 4 × D) b) := by
  obtain ⟨x₀, h₀, x₁, h₁, x₂, h₂, x₃, h₃, hadd, ht₁, ht₂, _, _, _, _, _, _, hc₁, hc₂, hc₃⟩ :=
    exists_same_profile_long_forcing_parallelogram block.time block.profile
      block.bases block.shortDifferences block.edgeNonneg block.populationPos
      block.enough block.shortComplete block.energy
  let x : Fin 4 → G := ![x₀, x₁, x₂, x₃]
  have hx (i : Fin 4) : x i ∈ block.bases := by
    fin_cases i
    · simpa [x] using h₀
    · simpa [x] using h₁
    · simpa [x] using h₂
    · simpa [x] using h₃
  let lift : (G → D → ℝ) → (Fin 4 × D → ℝ) := fun f i => f (x i.1) i.2
  let liftEvent : ℝ × (G → D → ℝ) → ℝ × (Fin 4 × D → ℝ) := fun e => (e.1, lift e.2)
  let weight : Fin 4 × D → ℤ := fun i => forcingCornerSign i.1 * block.sign i.2
  have hsum (v : G → D → ℝ) :
      (∑ i, (weight i : ℝ) * lift v i) =
        forcingCopySum block.sign (v x₃) - forcingCopySum block.sign (v x₁) -
        forcingCopySum block.sign (v x₂) + forcingCopySum block.sign (v x₀) := by
    simpa [weight, lift, x] using forcing_packet_sum block.sign (lift v)
  let left := block.left.map liftEvent
  let right := block.right.map liftEvent
  have hleftProd : left.map Prod.fst = block.left.map Prod.fst := by
    simp [left, liftEvent, List.map_map]
  have hrightProd : right.map Prod.fst = block.right.map Prod.fst := by
    simp [right, liftEvent, List.map_map]
  let center : Fin 4 × D → List (ℝ × ℝ) := fun i => block.center (x i.1) i.2
  refine ⟨{
    weight := weight
    start := fun i => block.start (x i.1) i.2
    precentral := fun i => block.precentral (x i.1) i.2
    postcentral := fun i => block.postcentral (x i.1) i.2
    finish := fun i => block.finish (x i.1) i.2
    left := left
    center := center
    right := right
    reference := lift block.reference
    centralProduct := block.centralProduct
    rightDigits := 4 * block.rightDigits
    rightError := 4 * block.rightError
    referenceBound := 4 * block.referenceBound
    leftSteps := fun i => by
      simpa [left, liftEvent, lift, List.map_map, Function.comp_def] using
        block.leftSteps _ (hx i.1) i.2
    centerSteps := fun i => block.centerSteps _ (hx i.1) i.2
    rightSteps := fun i => by
      simpa [right, liftEvent, lift, List.map_map, Function.comp_def] using
        block.rightSteps _ (hx i.1) i.2
    leftZero := ?_
    leftContraction := ?_
    centerMultiplier := fun i => block.centerMultiplier _ (hx i.1) i.2
    rightMultiplier := ?_
    rightDigitsNonneg := mul_nonneg (by norm_num) block.rightDigitsNonneg
    rightErrorNonneg := mul_nonneg (by norm_num) block.rightErrorNonneg
    rightDigitBound := ?_
    finishBound := ?_
    referenceSmall := ?_
    orderLarge := ?_
  }⟩
  · intro e he
    dsimp only [left] at he
    obtain ⟨source, hs, rfl⟩ := (List.mem_map (f := liftEvent) (l := block.left)).mp he
    change (∑ i, (weight i : ℝ) * lift source.2 i) = 0
    rw [hsum]
    linarith [block.leftBalance source hs _ h₀ _ h₁ _ h₂ _ h₃ hadd hc₁ hc₂ hc₃]
  · change |(b : ℝ) * (∑ i, (weight i : ℝ) * lift
      (fun y d => prefixState P (block.precentral y d)) i)| < |(left.map Prod.fst).prod|
    rw [abs_mul, hleftProd, hsum (fun y d => prefixState P (block.precentral y d))]
    exact (mul_le_mul_of_nonneg_left
      (forcing_abs_four (block.preSmall _ h₀) (block.preSmall _ h₁)
        (block.preSmall _ h₂) (block.preSmall _ h₃)) (abs_nonneg _)).trans_lt block.leftContract
  · intro e he
    dsimp only [right] at he
    obtain ⟨source, hs, rfl⟩ := (List.mem_map (f := liftEvent) (l := block.right)).mp he
    exact block.rightMultiplier source hs
  · intro e he
    dsimp only [right] at he
    obtain ⟨source, hs, rfl⟩ := (List.mem_map (f := liftEvent) (l := block.right)).mp he
    change |∑ i, (weight i : ℝ) * lift source.2 i| ≤ 4 * block.rightDigits
    rw [hsum]
    exact forcing_abs_four (block.rightDigitSmall source hs _ h₀)
      (block.rightDigitSmall source hs _ h₁)
      (block.rightDigitSmall source hs _ h₂) (block.rightDigitSmall source hs _ h₃)
  · change |∑ i, (weight i : ℝ) * lift (fun y d => prefixState P (block.finish y d)) i| ≤
      4 * block.rightDigits + (right.map Prod.fst).prod * (4 * block.rightError)
    rw [hsum (fun y d => prefixState P (block.finish y d)), hrightProd]
    linarith [forcing_abs_four (block.finishSmall _ h₀) (block.finishSmall _ h₁)
      (block.finishSmall _ h₂) (block.finishSmall _ h₃)]
  · rw [hsum]
    exact forcing_abs_four (block.referenceSmall _ h₀) (block.referenceSmall _ h₁)
      (block.referenceSmall _ h₂) (block.referenceSmall _ h₃)
  · change _ < |∑ i, (weight i : ℝ) *
      lift (fun y d => clockDigitSum (block.center y d) - block.reference y d) i|
    rw [hsum (fun y d => clockDigitSum (block.center y d) - block.reference y d)]
    let h := block.time x₁ - block.time x₀
    let k := block.time x₂ - block.time x₀
    have hh : 0 ≤ h := block.edgeNonneg.trans ht₁.le
    have hk : 0 ≤ k := block.edgeNonneg.trans ht₂.le
    have ht₃ : block.time x₀ + h + k = block.time x₃ := by
      have e : block.time x₀ + block.time x₃ = block.time x₁ + block.time x₂ := by
        simpa using congrArg block.time hadd
      dsimp [h, k]
      linarith
    have hm₁ : block.time x₀ + h = block.time x₁ := by dsimp [h]; ring
    have hm₂ : block.time x₀ + k = block.time x₂ := by dsimp [k]; ring
    apply forcing_correction_large_of_curvature (block.modelDifferentiable _ h₀)
      (block.modelDerivDifferentiable _ h₀) hh hk (block.timeMem _ h₀).1
      (by rw [ht₃]; exact (block.timeMem _ h₃).2) (block.modelCurvature _ h₀)
      (block.modelApprox _ h₀ _ h₀)
    · rw [hm₁]; exact block.modelApprox _ h₀ _ h₁
    · rw [hm₂]; exact block.modelApprox _ h₀ _ h₂
    · rw [ht₃]; exact block.modelApprox _ h₀ _ h₃
    · have hprod : block.curvature * block.edge ^ 2 ≤ block.curvature * h * k := by
        rw [pow_two, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul ht₁.le ht₂.le block.edgeNonneg hh)
          block.curvatureNonneg
      linarith [block.margin.trans_le hprod]

theorem target_irrational_of_forcing_blocks {P : Set ℕ} {p : ℕ} {G : Type*}
    [AddCommGroup G] [DecidableEq G]
    (hp : p.Prime) (hpP : p ∈ P)
    (hblock : ∀ b : ℤ, b ≠ 0 → ∃ n k : ℕ,
      Nonempty (ForcingSampleBlock P G (Fin n) (Fin (k + 1)) b)) :
    Irrational (Erdos269.series P) := by
  rw [irrational_iff_ne_rational]
  intro a b hb heq
  obtain ⟨n, k, ⟨block⟩⟩ := hblock b hb
  obtain ⟨sample⟩ := block.to_prefix_sample
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  exact sample.impossible_of_rational hp hpP hb
    (by simpa [mul_comm] using (eq_div_iff hb').mp heq)

end Erdos269Proof



end

/- Inlined local module ForcingSampleDigitRoute. -/
section






/-! The genuine copied clock digit is the filtered count used by the source recursion. -/

namespace Erdos269Proof

def forcingPacketTerms {G : Type*} [AddCommGroup G] : List G → List (ℤ × G)
  | [] => [(1, 0)]
  | e :: rest =>
      (forcingPacketTerms rest).map (fun k => (k.1, e + k.2)) ++
        (forcingPacketTerms rest).map (fun k => (-k.1, k.2))

private theorem forcingListSumNeg {A : Type*} (l : List A) (f : A → ℤ) :
    (l.map fun a => -f a).sum = -(l.map f).sum := by
  induction l with
  | nil => simp
  | cons a rest ih => simp [ih, add_comm]

theorem forcingPacketTerms_weighted {G : Type*} [AddCommGroup G]
    (own : G →+ ℤ) (shifts : List G) (f : ℤ → ℤ) (n : ℤ) :
    ((forcingPacketTerms shifts).map fun k => k.1 * f (n + own k.2)).sum =
      ownClockPacket (shifts.map own) f n := by
  induction shifts generalizing n with
  | nil => simp [forcingPacketTerms, ownClockPacket]
  | cons e tail ih =>
    have hleft : ((forcingPacketTerms tail).map fun k =>
        k.1 * f (n + own (e + k.2))).sum =
        ownClockPacket (tail.map own) f (n + own e) := by
      simpa only [map_add, add_assoc] using ih (n + own e)
    simp only [forcingPacketTerms, List.map_append, List.sum_append, List.map_map,
      Function.comp_def, hleft, List.map_cons, ownClockPacket, ownClockDifference, neg_mul]
    rw [forcingListSumNeg, ih]
    ring

def forcingPacketSign {G : Type*} [AddCommGroup G] (shifts : List G) :
    Fin (forcingPacketTerms shifts).length → ℤ :=
  fun i => ((forcingPacketTerms shifts).get i).1

def forcingPacketShift {G : Type*} [AddCommGroup G] (shifts : List G) :
    Fin (forcingPacketTerms shifts).length → G :=
  fun i => ((forcingPacketTerms shifts).get i).2

theorem forcingPacketTerms_finite_sum {G : Type*} [AddCommGroup G]
    (shifts : List G) (value : G → ℤ) :
    (∑ i, forcingPacketSign shifts i * value (forcingPacketShift shifts i)) =
      ((forcingPacketTerms shifts).map fun k => k.1 * value k.2).sum := by
  rw [← List.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map (forcingPacketTerms shifts)
    (fun k => k.1 * value k.2))

noncomputable def forcingSmoothOwnCount (P : Finset ℕ) (p : ℕ) (n : ℤ) : ℤ :=
  smoothLogCount P ((n : ℝ) * Real.log p)

def forcingOwnClock {P : Finset ℕ} (p : P) : (P → ℤ) →+ ℤ where
  toFun x := x p
  map_zero' := rfl
  map_add' _ _ := rfl

theorem forcing_actual_filtered_digit (P : Finset ℕ) (shifts : List (P → ℤ))
    (base : P → ℤ) (event : P × ℤ)
    (hlive : ∀ i, 0 ≤ (base + forcingPacketShift shifts i) event.1 + event.2) :
    forcingCopySum (forcingPacketSign shifts) (fun i =>
      (primeClockDigit P (clockCopyEvent (base + forcingPacketShift shifts i) event)).2) =
      (ownClockPacket (shifts.map (forcingOwnClock event.1))
        (forcingSmoothOwnCount P (event.1 : ℕ)) (base event.1 + event.2) : ℝ) := by
  unfold forcingCopySum
  have hd (i : Fin (forcingPacketTerms shifts).length) :
      (primeClockDigit P (clockCopyEvent (base + forcingPacketShift shifts i) event)).2 =
      (forcingSmoothOwnCount P (event.1 : ℕ)
        (base event.1 + event.2 + forcingOwnClock event.1 (forcingPacketShift shifts i)) : ℝ) := by
    have hn := Int.toNat_of_nonneg (hlive i)
    have hR : (((((base + forcingPacketShift shifts i) event.1 + event.2).toNat : ℕ)) : ℝ) =
        ((base + forcingPacketShift shifts i) event.1 + event.2 : ℤ) := by exact_mod_cast hn
    simp only [primeClockDigit, primeClockTime, clockCopyEvent, forcingSmoothOwnCount,
      Int.cast_natCast, hR, forcingOwnClock, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    congr 3
    simp only [Pi.add_apply]
    ring
  simp_rw [hd, ← Int.cast_mul]
  rw [← Int.cast_sum]
  push_cast
  have he := forcingPacketTerms_finite_sum shifts
    (fun v => forcingSmoothOwnCount P (event.1 : ℕ)
      (base event.1 + event.2 + forcingOwnClock event.1 v))
  exact_mod_cast he.trans (forcingPacketTerms_weighted (forcingOwnClock event.1) shifts
    (forcingSmoothOwnCount P (event.1 : ℕ)) (base event.1 + event.2))

theorem forcing_actual_short_telescope {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (p : P) (long main : List ℤ) (n : ℤ) (k : ℕ) :
    ownClockPacket (long ++ (-(k : ℤ)) :: main) (forcingSmoothOwnCount P (p : ℕ)) n =
      -((forcingPacketTerms long).map (fun a => a.1 *
        ∑ j ∈ Finset.range k,
          ownClockPacket main (forcingSmoothOwnCount (P.erase (p : ℕ)) (p : ℕ))
            (n + a.2 - (j : ℤ)))).sum := by
  let g : ℤ → ℤ := ownClockPacket ((-(k : ℤ)) :: main) (forcingSmoothOwnCount P (p : ℕ))
  have ht (u : ℤ) :
      g u = -(∑ j ∈ Finset.range k,
        ownClockPacket main (forcingSmoothOwnCount (P.erase (p : ℕ)) (p : ℕ)) (u - (j : ℤ))) := by
    have h := strict_smooth_clock_digit hP p main u k
    change ownClockPacket main (forcingSmoothOwnCount P (p : ℕ)) u -
      ownClockPacket main (forcingSmoothOwnCount P (p : ℕ)) (u - (k : ℤ)) =
      ∑ j ∈ Finset.range k,
        ownClockPacket main (forcingSmoothOwnCount (P.erase (p : ℕ)) (p : ℕ)) (u - (j : ℤ)) at h
    dsimp [g, ownClockPacket, ownClockDifference]
    rw [show u + -(k : ℤ) = u - (k : ℤ) by ring]
    change _ - _ = _
    linarith [h]
  have hLong := forcingPacketTerms_weighted (AddMonoidHom.id ℤ) long g n
  rw [ownClockPacket_append]
  change ownClockPacket long g n = _
  rw [← show ((forcingPacketTerms long).map (fun a => a.1 * g (n + a.2))).sum =
    ownClockPacket long g n by simpa using hLong]
  simp only [ht, mul_neg, forcingListSumNeg]

theorem forcing_main_complementary_root {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (p : P) (shifts : List ℤ) (m n : ℤ) :
    ownClockPacket shifts (forcingSmoothOwnCount (P.erase (p : ℕ)) (p : ℕ)) n =
      ownClockPacket shifts
        (fun u => mainSourceCount (fun q : P.erase (p : ℕ) => Real.log (q : ℕ))
          (fun _ => ⟨0, none⟩) m (Real.log (p : ℕ) * (u : ℝ))) n := by
  congr 2
  funext u
  simpa only [forcingSmoothOwnCount, mul_comm] using
    (main_smooth_count_is_free_source (P := P.erase (p : ℕ))
      (fun q hq => hP q (Finset.mem_erase.mp hq).2) m ((u : ℝ) * Real.log (p : ℕ)))

end Erdos269Proof

end

/- Inlined local module ForcingSampleRosterRoute. -/
section



/-! Actual labels of the original source roster after expanding unused factors. -/

namespace Erdos269Proof

def forcingRosterActualTerms {Clock State : Type*} (own : Clock → ℤ)
    (roster : List (MainRosterTerm Clock State)) : List (ℤ × State × ℤ) :=
  roster.flatMap (fun a =>
    (forcingPacketTerms (a.outerWord.map own)).map (fun s => (a.weight * s.1, a.source, s.2)))

private def forcingMultiplierOwn (m : ℤ) : ℤ →+ ℤ where
  toFun z := m * z
  map_zero' := mul_zero _
  map_add' := mul_add _

theorem forcing_main_roster_at_actual_labels {Clock State : Type*} (own : Clock → ℤ)
    (err : State → ℤ → ℤ → ℤ) (m n : ℤ) (roster : List (MainRosterTerm Clock State)) :
    mainRosterValue own err m roster n = ((forcingRosterActualTerms own roster).map
      (fun a => a.1 * err a.2.1 m (n + m * a.2.2))).sum := by
  induction roster with
  | nil => rfl
  | cons a tail ih =>
    have he := forcingPacketTerms_weighted (forcingMultiplierOwn m) (a.outerWord.map own)
      (err a.source m) n
    have hv : mainRosterOperator own m a.outerWord (err a.source m) n =
        ((forcingPacketTerms (a.outerWord.map own)).map
          (fun j => j.1 * err a.source m (n + m * j.2))).sum := by
      simpa [mainRosterOperator, List.map_map, Function.comp_def, forcingMultiplierOwn] using he.symm
    simp only [mainRosterValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul, forcingRosterActualTerms,
      List.flatMap_cons, List.map_append, List.sum_append, List.map_map, Function.comp_def,
      ih, hv]
    rw [← List.sum_map_mul_left]
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro t ht
    ring

theorem forcing_main_roster_clock_digit {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {Clock State : Type*} (p : P) (own : Clock → ℤ)
    (err : State → ℤ → ℤ → ℤ) (main : List Clock) (roster : List (MainRosterTerm Clock State))
    (m n : ℤ) (short : ℕ) (long : List ℤ)
    (hmain : mainRosterOperator own m main
      (forcingSmoothOwnCount (P.erase (p : ℕ)) (p : ℕ)) = mainRosterValue own err m roster) :
    ownClockPacket (long ++ -(short : ℤ) :: (main.map fun a => m * own a))
      (forcingSmoothOwnCount P (p : ℕ)) n =
      -((forcingPacketTerms long).map (fun a => a.1 *
        ∑ j ∈ Finset.range short, ((forcingRosterActualTerms own roster).map
          (fun b => b.1 * err b.2.1 m (n + a.2 - (j : ℤ) + m * b.2.2))).sum)).sum := by
  rw [forcing_actual_short_telescope hP]
  change -((forcingPacketTerms long).map (fun a => a.1 *
    ∑ j ∈ Finset.range short, mainRosterOperator own m main
      (forcingSmoothOwnCount (P.erase (p : ℕ)) (p : ℕ)) (n + a.2 - (j : ℤ)))).sum = _
  simp_rw [hmain, forcing_main_roster_at_actual_labels]

theorem forcing_main_crossing_short_label {ι : Type*} [Fintype ι]
    (period : ι → ℝ) (box : ι → MainFilterAxis) (ownPeriod θ : ℝ)
    (d : ι → ℤ) (e m center eventOffset longOffset shortIndex unused : ℤ) :
    mainCrossingSet period box ownPeriod θ d e m
        (center + eventOffset + longOffset - shortIndex + m * unused) =
      mainCrossingSet period box ownPeriod (θ + ownPeriod * unused) d e m
        (center + (eventOffset + longOffset - shortIndex)) := by
  rw [show center + eventOffset + longOffset - shortIndex + m * unused =
    center + (eventOffset + longOffset - shortIndex) + m * unused by ring]
  exact main_crossing_translate_origin period box ownPeriod θ d e unused m _

end Erdos269Proof

end

/- Inlined local module MainFilterRowChart. -/
section




/-! The original complement and its actual signed strip descendants. -/
namespace Erdos269Proof

open scoped Classical

def mainRowRank {ι : Type*} [Fintype ι] (bands : ℕ) (band : ι → Option ℕ) : ℕ :=
  ∑ j, (band j).getD (bands + 1)

structure MainRowChart (ι : Type*) [Fintype ι] (cap : ℕ → ℤ)
    (bands : ℕ) (stepCap : ℤ) where
  box : ι → MainFilterAxis
  band : ι → Option ℕ
  depth : ℕ
  valid : mainBandBoxValid cap bands box band
  free : ∃ j, band j = none
  room : depth + mainRowRank bands band ≤ Fintype.card ι * (bands + 1)
  endpoints : ∀ j, (box j).EndpointsWithin ((depth : ℤ) * stepCap)

def mainRootRowChart (ι : Type*) [Fintype ι] [Nonempty ι] (cap : ℕ → ℤ)
    (bands : ℕ) (stepCap : ℤ) : MainRowChart ι cap bands stepCap where
  box := fun _ => ⟨0, none⟩
  band := fun _ => none
  depth := 0
  valid := by intro j; simp
  free := let ⟨j⟩ := ‹Nonempty ι›; ⟨j, rfl⟩
  room := by simp [mainRowRank]
  endpoints := by intro j; simp [MainFilterAxis.EndpointsWithin]

def mainRowTerminal {ι : Type*} (band : ι → Option ℕ) : Prop :=
  ∃ j, band j = none ∧ ∀ k, k ≠ j → band k = some 0

structure MainRowReturn (ι Clock : Type*) where
  clock : Clock
  source : ι → ℤ
  width : ℝ

noncomputable def mainRowValue {ι : Type*} [Fintype ι] {cap : ℕ → ℤ}
    {bands : ℕ} {stepCap : ℤ}
    (period : ι → ℝ) (ownPeriod : ℝ) (s : MainRowChart ι cap bands stepCap) (m n : ℤ) : ℤ :=
  mainSourceCount period s.box m (ownPeriod * n)

noncomputable def mainRowRouteAxisChild {ι : Type*} [Fintype ι] {cap : ℕ → ℤ}
    {bands : ℕ} {stepCap : ℤ} (s : MainRowChart ι cap bands stepCap)
    (a : ℤ × (ι → MainFilterAxis)) : Option (ℤ × MainRowChart ι cap bands stepCap) :=
  if h : ∃ t : MainRowChart ι cap bands stepCap, t.box = a.2 ∧ t.depth = s.depth + 1 ∧
    mainRowRank bands t.band < mainRowRank bands s.band then
    some (a.1, Classical.choose h)
  else none

theorem main_row_axis_route_exact {ι : Type*} [Fintype ι] {cap : ℕ → ℤ}
    {bands : ℕ} {stepCap : ℤ} (s : MainRowChart ι cap bands stepCap)
    (a : ℤ × (ι → MainFilterAxis)) (b : ℤ × MainRowChart ι cap bands stepCap)
    (h : mainRowRouteAxisChild s a = some b) :
    b.1 = a.1 ∧ b.2.box = a.2 ∧ b.2.depth = s.depth + 1 ∧
      mainRowRank bands b.2.band < mainRowRank bands s.band := by
  unfold mainRowRouteAxisChild at h
  split at h
  · rename_i hh
    obtain rfl := Option.some.inj h
    exact ⟨rfl, Classical.choose_spec hh⟩
  · cases h

theorem main_row_unrouted_axis_child {ι : Type*} [Fintype ι] [DecidableEq ι] {cap : ℕ → ℤ}
    {bands : ℕ} {stepCap : ℤ} (s : MainRowChart ι cap bands stepCap)
    (d : ι → ℤ) (hshift : ∀ j, |d j| ≤ cap (mainBandNext bands (s.band j)))
    (hbottom : ∀ j, s.band j = some 0 → d j = 0)
    (hD : 0 ≤ stepCap) (hd : ∀ j, |d j| ≤ stepCap)
    (L : List ι) (hL : L.Nodup) (a : ℤ × (ι → MainFilterAxis))
    (ha : a ∈ mainAxisChildren d L s.box) (h : mainRowRouteAxisChild s a = none) :
    (∀ (period : ι → ℝ) (m : ℤ), 0 ≤ m → ∀ t : ℝ, mainSourceCount period a.2 m t = 0) ∨
      (∀ j, ∃ r, (a.2 j).upper = some r) := by
  rcases main_axis_child_assign_band cap bands s.box s.band s.valid d hshift hbottom L hL a ha
    with hz | ⟨b, hb, hdlt⟩
  · exact Or.inl hz
  · right
    by_contra! hn
    obtain ⟨j, hj⟩ := hn
    have hnone : (a.2 j).upper = none := by
      cases htest : (a.2 j).upper with
      | none => rfl
      | some r => exact (hj r htest).elim
    have hfree : b j = none := by
      have hs := (hb j).1
      rw [hnone] at hs
      cases he : b j with
      | none => rfl
      | some v => simp [he] at hs
    have horigin :=
      main_axis_children_endpoints d L hL s.box hD s.endpoints hd a ha
    have hroom : s.depth + 1 + mainRowRank bands b ≤ Fintype.card ι * (bands + 1) := by
      change mainRowRank bands b < mainRowRank bands s.band at hdlt
      have := s.room
      omega
    let t : MainRowChart ι cap bands stepCap :=
      ⟨a.2, b, s.depth + 1, hb, ⟨j,hfree⟩, hroom,
        fun i => by simpa [Nat.cast_add, add_mul] using horigin i⟩
    have hv : ∃ t : MainRowChart ι cap bands stepCap, t.box = a.2 ∧
        t.depth = s.depth + 1 ∧ mainRowRank bands t.band < mainRowRank bands s.band :=
      ⟨t, rfl, rfl, hdlt⟩
    simp [mainRowRouteAxisChild, hv] at h

noncomputable def mainRowChildren {ι Clock : Type*} [Fintype ι] [DecidableEq ι]
    {cap : ℕ → ℤ} {bands : ℕ} {stepCap : ℤ} (r : MainRowReturn ι Clock)
    (s : MainRowChart ι cap bands stepCap) : List (ℤ × MainRowChart ι cap bands stepCap) :=
  if mainRowTerminal s.band then []
  else (mainAxisChildren r.source (Finset.univ : Finset ι).toList s.box).filterMap
    (mainRowRouteAxisChild s)

noncomputable def mainRowDiscarded {ι Clock : Type*} [Fintype ι] [DecidableEq ι]
    {cap : ℕ → ℤ} {bands : ℕ} {stepCap : ℤ} (r : MainRowReturn ι Clock)
    (s : MainRowChart ι cap bands stepCap) : List (ℤ × (ι → MainFilterAxis)) :=
  (mainAxisChildren r.source (Finset.univ : Finset ι).toList s.box).filter
    (fun a => (mainRowRouteAxisChild s a).isNone)

noncomputable def mainRowCrossing {ι Clock : Type*} [Fintype ι] {cap : ℕ → ℤ}
    {bands : ℕ} {stepCap : ℤ} (period : ι → ℝ) (ownPeriod : ℝ) (own : Clock → ℤ)
    (r : MainRowReturn ι Clock) (s : MainRowChart ι cap bands stepCap) (m n : ℤ) : ℤ :=
  (if mainLogRow period r.source ≤ ownPeriod * own r.clock then 1 else -1) *
    (mainCrossingSet period s.box ownPeriod 0 r.source (own r.clock) m n).ncard

noncomputable def mainRowError {ι Clock : Type*} [Fintype ι] [DecidableEq ι]
    {cap : ℕ → ℤ} {bands : ℕ} {stepCap : ℤ} (period : ι → ℝ) (ownPeriod : ℝ)
    (own : Clock → ℤ) (r : MainRowReturn ι Clock)
    (s : MainRowChart ι cap bands stepCap) (m n : ℤ) : ℤ :=
  if mainRowTerminal s.band then
    ownClockDifference (m * own r.clock) (mainRowValue period ownPeriod s m) n
  else mainRowCrossing period ownPeriod own r s m n +
    ((mainRowDiscarded r s).map fun a => a.1 * mainSourceCount period a.2 m (ownPeriod * n)).sum

theorem main_row_children_count_rank {ι Clock : Type*} [Fintype ι] [DecidableEq ι]
    {cap : ℕ → ℤ} {bands : ℕ} {stepCap : ℤ} (r : MainRowReturn ι Clock)
    (s : MainRowChart ι cap bands stepCap) :
    (mainRowChildren r s).length ≤ 2 * Fintype.card ι ∧
    ∀ a ∈ mainRowChildren r s, mainRowRank bands a.2.band < mainRowRank bands s.band := by
  by_cases h : mainRowTerminal s.band
  · simp [mainRowChildren, h]
  · simp only [mainRowChildren, ite_eq_right h]
    constructor
    · have hh (xs : List (ℤ × (ι → MainFilterAxis))) :
          (xs.filterMap (mainRowRouteAxisChild s)).length ≤ xs.length := by
        induction xs with
        | nil => simp
        | cons a xs ih =>
          cases h : mainRowRouteAxisChild s a with
          | none => rw [List.filterMap_cons_none h, List.length_cons]; omega
          | some b => rw [List.filterMap_cons_some h, List.length_cons, List.length_cons]; omega
      calc
        _ ≤ (mainAxisChildren r.source (Finset.univ : Finset ι).toList s.box).length := hh _
        _ = _ := by simp [main_axis_children_length]
    · intro a ha
      obtain ⟨x, _, hx⟩ := List.mem_filterMap.mp ha
      exact (main_row_axis_route_exact s x a hx).2.2.2

theorem main_row_children_value_point {ι : Type*} [Fintype ι]
    {cap : ℕ → ℤ} {bands : ℕ} {stepCap : ℤ} (period : ι → ℝ) (ownPeriod : ℝ)
    (m n : ℤ) (A : List (ℤ × MainRowChart ι cap bands stepCap)) :
    mainChildrenValue (mainRowValue period ownPeriod) m A n =
      (A.map fun a => a.1 * mainSourceCount period a.2.box m (ownPeriod * n)).sum := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    simp [mainChildrenValue, mainRowValue, ← ih, zsmul_eq_mul]

theorem main_row_routed_sum {ι : Type*} [Fintype ι]
    {cap : ℕ → ℤ} {bands : ℕ} {stepCap : ℤ} (period : ι → ℝ) (ownPeriod : ℝ)
    (s : MainRowChart ι cap bands stepCap) (m n : ℤ) (L : List (ℤ × (ι → MainFilterAxis))) :
    (L.map fun a => a.1 * mainSourceCount period a.2 m (ownPeriod * n)).sum =
      ((L.filter (fun a => (mainRowRouteAxisChild s a).isNone)).map
        fun a => a.1 * mainSourceCount period a.2 m (ownPeriod * n)).sum +
      mainChildrenValue (mainRowValue period ownPeriod) m (L.filterMap (mainRowRouteAxisChild s)) n := by
  rw [main_row_children_value_point]
  induction L with
  | nil => simp
  | cons a L ih =>
    cases h : mainRowRouteAxisChild s a with
    | none =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons, h, Option.isNone_none,
        ite_true, List.filterMap_cons_none]
      rw [ih]
      ring
    | some b =>
      obtain ⟨h₁,h₂,_,_⟩ := main_row_axis_route_exact s a b h
      rw [List.filterMap_cons_some h]
      simp only [List.map_cons, List.sum_cons, List.filter_cons, h, Option.isNone_some, Bool.false_eq_true,
        ite_false, h₁, h₂]
      rw [ih]
      ring

theorem main_row_exact_stage {ι Clock : Type*} [Fintype ι] [DecidableEq ι]
    {cap : ℕ → ℤ} {bands : ℕ} {stepCap : ℤ} (period : ι → ℝ) (hperiod : ∀ j, 0 < period j)
    (ownPeriod : ℝ) (own : Clock → ℤ) (r : MainRowReturn ι Clock)
    (s : MainRowChart ι cap bands stepCap) (m : ℤ) (hm : 0 < m) :
    ownClockDifference (m * own r.clock) (mainRowValue period ownPeriod s m) =
      mainRowError period ownPeriod own r s m +
      mainChildrenValue (mainRowValue period ownPeriod) m (mainRowChildren r s) := by
  funext n
  by_cases h : mainRowTerminal s.band
  · simp [mainRowError, mainRowChildren, h, mainChildrenValue]
  · have hx := main_actual_filter_splits period hperiod s.box ownPeriod 0 r.source
      (own r.clock) m n hm (Finset.univ : Finset ι).toList (Finset.nodup_toList _) (by simp)
    simp only [mul_zero, add_zero] at hx
    have hs := main_row_routed_sum period ownPeriod s m n
      (mainAxisChildren r.source (Finset.univ : Finset ι).toList s.box)
    simp only [Pi.add_apply, mainRowError, mainRowChildren, ite_eq_right h, mainRowValue, ownClockDifference,
      mainRowCrossing, mainRowDiscarded]
    rw [hx, hs]
    ring

theorem main_actual_row_roster {ι Clock : Type*} [Fintype ι] [DecidableEq ι]
    {cap : ℕ → ℤ} {bands : ℕ} {stepCap : ℤ} (period : ι → ℝ) (hperiod : ∀ j, 0 < period j)
    (ownPeriod : ℝ) (own : Clock → ℤ)
    (R : MainRowChart ι cap bands stepCap → MainRowReturn ι Clock)
    (s : MainRowChart ι cap bands stepCap) :
    ∃ E : List Clock, ∃ A : List (MainRosterTerm Clock (MainRowChart ι cap bands stepCap)),
      E.length ≤ (2 * Fintype.card ι + 1) ^ (Fintype.card ι * (bands + 1) + 1) ∧
      mainRosterSupported (fun s => (R s).clock) E A ∧
      ∀ m : ℤ, 0 < m → mainRosterOperator own m E (mainRowValue period ownPeriod s m) =
        mainRosterValue own (fun s => mainRowError period ownPeriod own (R s) s) m A := by
  obtain ⟨E, A, hlen, hsup, hval⟩ :=
    main_supported_clock_roster own (mainRowValue period ownPeriod)
      (fun s => mainRowError period ownPeriod own (R s) s) (fun s => (R s).clock)
      (fun s => mainRowChildren (R s) s) (fun s => mainRowRank bands s.band) (2 * Fintype.card ι)
      (fun s => main_row_children_count_rank (R s) s)
      (fun s m hm => main_row_exact_stage period hperiod ownPeriod own (R s) s m hm) s
  have hr := s.room
  exact ⟨E,A,hlen.trans (Nat.pow_le_pow_right (by omega) (by omega)),hsup,hval⟩

theorem main_actual_prime_row_roster {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime) (p : P)
    [Nonempty (P.erase (p : ℕ))] {Clock : Type*} {cap : ℕ → ℤ} {bands : ℕ} {stepCap : ℤ}
    (own : Clock → ℤ)
    (R : MainRowChart (P.erase (p : ℕ)) cap bands stepCap →
      MainRowReturn (P.erase (p : ℕ)) Clock) :
    ∃ E : List Clock, ∃ A : List (MainRosterTerm Clock (MainRowChart (P.erase (p : ℕ)) cap bands stepCap)),
      E.length ≤ (2 * (P.erase (p : ℕ)).card + 1) ^ ((P.erase (p : ℕ)).card * (bands + 1) + 1) ∧
      mainRosterSupported (fun s => (R s).clock) E A ∧
      ∀ m : ℤ, 0 < m →
        mainRosterOperator own m E (forcingSmoothOwnCount (P.erase (p : ℕ)) (p : ℕ)) =
          mainRosterValue own (fun s => mainRowError (fun q : P.erase (p : ℕ) =>
            Real.log (q : ℕ)) (Real.log (p : ℕ)) own (R s) s) m A := by
  let period (q : P.erase (p : ℕ)) := Real.log (q : ℕ)
  have hsub : ∀ q ∈ P.erase (p : ℕ), q.Prime := by
    intro q hq
    exact hP q (Finset.mem_of_mem_erase hq)
  have hp (q : P.erase (p : ℕ)) : 0 < period q :=
    Real.log_pos (by exact_mod_cast (hsub q q.property).one_lt)
  let s := mainRootRowChart (P.erase (p : ℕ)) cap bands stepCap
  obtain ⟨E,A,hE,hA,hval⟩ := main_actual_row_roster period hp
    (Real.log (p : ℕ)) own R s
  refine ⟨E,A,by simpa using hE,hA,?_⟩
  intro m hm
  have hv : mainRowValue period (Real.log (p : ℕ)) s m =
      forcingSmoothOwnCount (P.erase (p : ℕ)) (p : ℕ) := by
    funext n
    simpa [s, mainRowValue, mainRootRowChart, forcingSmoothOwnCount, period, mul_comm] using
      (main_smooth_count_is_free_source hsub m (Real.log (p : ℕ) * (n : ℝ))).symm
  rw [← hv]
  exact hval m hm
end Erdos269Proof




end

/- Inlined local module MainFilterRowReturnWide. -/
section



/-! The original row budget selects its integer clock and signed source at the same quantile. -/
namespace Erdos269Proof

open scoped Classical

noncomputable def mainRowPeriods {ι : Type*} (p : ι → ℕ) (j : ι) : ℝ :=
  Real.log (p j)

def mainRowFullBand {ι : Type*} [DecidableEq ι] (i : ι)
    (band : {j : ι // j ≠ i} → Option ℕ) (j : ι) : Option ℕ :=
  if h : j ≠ i then band ⟨j, h⟩ else none

theorem main_row_funded_width_le_top {Y γ ε : ℝ} (hY : 1 ≤ Y) (hγ : 0 ≤ γ)
    (hε : 0 ≤ ε) (bands : ℕ) (htop : mainRowBandExponent γ ε bands = 1 - ε)
    (v : Option ℕ) (hv : ∀ k, v = some k → k ≤ bands) :
    mainFundedBinWidth Y γ ε bands v ≤ Y ^ (1 - ε) := by
  have hb : 0 ≤ 1 - ε := by
    rw [← htop]
    exact add_nonneg hγ (mul_nonneg (Nat.cast_nonneg _) hε)
  by_cases h : v = some 0
  · simp only [mainFundedBinWidth, h, ite_true]
    exact (by norm_num : (1 : ℝ) / 4 ≤ 1).trans (Real.one_le_rpow hY hb)
  · rw [mainFundedBinWidth, ite_eq_right h, ← htop]
    apply Real.rpow_le_rpow_of_exponent_le hY
    unfold mainRowBandExponent
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_right _ hε
    have hh : mainBandNext bands v ≤ bands := by
      cases v with
      | none => exact le_rfl
      | some k => exact (Nat.sub_le k 1).trans (hv k rfl)
    exact_mod_cast hh

theorem main_row_return_coordinate_time {ι : Type*} (period : ι → ℝ)
    (ref : ι) (e : ι → ℤ) {length high : ℝ}
    (ht : |period ref * (e ref : ℝ)| ≤ length)
    (hφ : ∀ k, |mainClockPhase period ref e k| ≤ high) (k : ι) :
    |period k * (e k : ℝ)| ≤ length + high := by
  have h := (abs_add_le (mainClockPhase period ref e k) (period ref * (e ref : ℝ))).trans
    (add_le_add (hφ k) ht)
  simpa [mainClockPhase, add_comm high length] using h

theorem main_row_wide_source_fits {ι : Type*} [Fintype ι] [DecidableEq ι]
    (period : ι → ℝ) (hp : ∀ j, 0 < period j) (ref i : ι)
    (l : {j : ι // j ≠ i}) (band : {j : ι // j ≠ i} → Option ℕ)
    (hl : band l = none)
    {A Q Y γ ε high width : ℝ} (hY : 1 ≤ Y) (hγ : 0 ≤ γ) (hε : 0 ≤ ε)
    (hQ : 1 ≤ Q) (hA : 16 * ((Fintype.card ι : ℝ) + 1) * Q ^ 2 ≤ A)
    (hπ : ∀ j, (period j)⁻¹ ≤ Q ∧ period j ≤ Q)
    (bands : ℕ) (htop : mainRowBandExponent γ ε bands = 1 - ε)
    (hband : ∀ j k, band j = some k → k ≤ bands)
    (hhigh : high ≤ Y ^ (1 - ε)) (hw : width ≤ period l / 2)
    (e z : ι → ℤ) (hown : z i = e i)
    (ht : |period ref * (e ref : ℝ)| ≤ Y ^ (1 - ε))
    (hφ : ∀ k, |mainClockPhase period ref e k| ≤ high)
    (hres : |mainLogRow period z| ≤ width / 16)
    (hcoeff : ∀ j : {j : ι // j ≠ i}, j ≠ l →
      |(z j : ℝ)| ≤ 2 * mainFundedBinWidth Y γ ε bands (band j)) :
    (∀ j : {j : ι // j ≠ i}, |-z j| ≤ mainFundedBandCap A Y γ ε
      (mainBandNext bands (band j))) ∧
    (∀ j : {j : ι // j ≠ i}, band j = some 0 → -z j = 0) ∧
    (∀ j : {j : ι // j ≠ i}, |-z j| ≤ mainFundedBandCap A Y γ ε bands) := by
  let L := Y ^ (1 - ε)
  have hL : 0 ≤ L := Real.rpow_nonneg (zero_le_one.trans hY) _
  have hL₁ : 1 ≤ L := by
    apply Real.one_le_rpow hY
    rw [← htop]
    exact add_nonneg hγ (mul_nonneg (Nat.cast_nonneg _) hε)
  have hcard : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hA₂ : 2 ≤ A := by
    nlinarith [mul_nonneg hcard (sq_nonneg Q), mul_nonneg (sub_nonneg.mpr hQ)
      (show 0 ≤ Q + 1 by linarith)]
  have hzi := (main_row_return_coordinate_time period ref e ht hφ i).trans
    (add_le_add_right hhigh L)
  have hzs (j : ι) (hj : j ∈ Finset.univ.erase (l : ι)) :
      |(z j : ℝ) * period j| ≤ 2 * L * Q := by
    by_cases hi : j = i
    · subst j
      rw [hown, mul_comm]
      exact hzi.trans (by nlinarith [mul_nonneg hL (sub_nonneg.mpr hQ)])
    · let j' : {j : ι // j ≠ i} := ⟨j, hi⟩
      have hj' : j' ≠ l := fun he => (Finset.mem_erase.mp hj).1 (congrArg Subtype.val he)
      have hh := (hcoeff j' hj').trans
        (mul_le_mul_of_nonneg_left (main_row_funded_width_le_top hY hγ hε bands htop
          (band j') (hband j')) (by norm_num))
      rw [abs_mul, abs_of_pos (hp j)]
      exact mul_le_mul hh (hπ j).2 (hp j).le (by positivity)
  have hsum : (∑ j ∈ Finset.univ.erase (l : ι), |(z j : ℝ) * period j|) ≤
      (Fintype.card ι : ℝ) * (2 * L * Q) := by
    calc
      _ ≤ ∑ _j ∈ Finset.univ.erase (l : ι), 2 * L * Q := Finset.sum_le_sum hzs
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
        exact Finset.card_le_univ _
  have hlog : |mainLogRow period z| ≤ L * Q := by
    nlinarith [hw.trans (div_le_div_of_nonneg_right (hπ l).2 (by norm_num : (0 : ℝ) ≤ 2)),
      mul_nonneg (sub_nonneg.mpr hL₁) (show 0 ≤ Q by linarith)]
  have hzl : |z l| ≤ mainFundedBandCap A Y γ ε bands := by
    have h := (main_eliminated_log_coefficient period z l (hp l)).trans
      (div_le_div_of_nonneg_right (add_le_add hlog hsum) (hp l).le)
    rw [div_eq_mul_inv] at h
    have hh := h.trans (mul_le_mul_of_nonneg_left (hπ l).1 (by positivity))
    have hconst : (1 + 2 * (Fintype.card ι : ℝ)) * Q ^ 2 ≤ A := by
      refine le_trans ?_ hA
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg Q)
    have hz : |(z l : ℝ)| ≤ A * L := by
      calc
        _ ≤ _ := hh
        _ = ((1 + 2 * (Fintype.card ι : ℝ)) * Q ^ 2) * L := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hconst hL
    have hreal : |(z l : ℝ)| ≤ (mainFundedBandCap A Y γ ε bands : ℝ) := by
      exact hz.trans (by simpa [mainFundedBandCap, L, htop] using Int.le_ceil (A * L))
    exact_mod_cast hreal
  have hlocal (j : {j : ι // j ≠ i}) : |-z j| ≤
      mainFundedBandCap A Y γ ε (mainBandNext bands (band j)) ∧
      (band j = some 0 → -z j = 0) := by
    by_cases hj : j = l
    · subst j
      simpa [hl, mainBandNext, abs_neg] using hzl
    · exact main_funded_bin_step hA₂ hY bands (band j) (-z j)
        (by simpa [Int.cast_neg, abs_neg] using hcoeff j hj)
  refine ⟨fun j => (hlocal j).1, fun j => (hlocal j).2, ?_⟩
  intro j
  apply (hlocal j).1.trans
  have hnext : mainBandNext bands (band j) ≤ bands := by
    cases h : band j with
    | none => simp [mainBandNext]
    | some k => exact (Nat.sub_le k 1).trans (hband j k h)
  apply Int.ceil_mono
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  apply Real.rpow_le_rpow_of_exponent_le hY
  unfold mainRowBandExponent
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hnext) hε) _

end Erdos269Proof

end

/- Inlined local module MainFilterRowQuantileFunding. -/
section


/-! The integer slab, reference container, and cell budget at a funded row scale. -/
namespace Erdos269Proof

open scoped Classical

noncomputable def mainFundedThreshold (Y ν : ℝ) : ℕ :=
  ⌈Y ^ (1 - ν)⌉₊

noncomputable def mainFundedContainer (A Q Y : ℝ) : Finset ℤ :=
  Finset.Icc (-⌈(A + Q + 3) * Y⌉) ⌈(A + Q + 3) * Y⌉

theorem main_funded_container_card {A Q Y : ℝ} (hA : 0 ≤ A) (hQ : 1 ≤ Q) (hY : 1 ≤ Y) :
    ((mainFundedContainer A Q Y).card : ℝ) ≤ (2 * (A + Q + 3) + 3) * Y := by
  let N := ⌈(A + Q + 3) * Y⌉
  have hN : 0 ≤ N := Int.ceil_nonneg (mul_nonneg (by linarith) (zero_le_one.trans hY))
  have hcard := Int.card_Icc_of_le (-N) N (by omega)
  change ((Finset.Icc (-N) N).card : ℝ) ≤ _
  have heq : ((Finset.Icc (-N) N).card : ℝ) = (N : ℝ) + 1 - (-(N : ℝ)) := by
    exact_mod_cast hcard
  rw [heq]
  have hceil := Int.ceil_lt_add_one ((A + Q + 3) * Y)
  change (N : ℝ) < _ at hceil
  nlinarith

theorem main_funded_container_mem {ι : Type*} (period : ι → ℝ) (hp : ∀ j, 0 < period j)
    (ref i : ι) {A Q Y : ℝ} (hA : 0 ≤ A) (hQ : 1 ≤ Q) (hY : 1 ≤ Y)
    (hπ : (period i)⁻¹ ≤ Q) (n a : ℤ)
    (hn : n ∈ mainReferenceSection (period ref) Y) (ha : |a| ≤ ⌈A * Y⌉) :
    mainNearestClock period ref n i + a ∈ mainFundedContainer A Q Y := by
  obtain ⟨hn₁, hn₂⟩ := (main_reference_section_mem (hp ref) n).mp hn
  have ht0 : 0 ≤ (n : ℝ) * period ref := by linarith
  have hrt := abs_sub_round (((n : ℝ) * period ref) / period i)
  have htime : 0 ≤ (n : ℝ) * period ref / period i :=
    div_nonneg ht0 (hp i).le
  have hbound : (n : ℝ) * period ref / period i ≤ Q * Y := by
    rw [div_eq_mul_inv, mul_comm Q Y]
    exact mul_le_mul hn₂ hπ (inv_nonneg.mpr (hp i).le) (zero_le_one.trans hY)
  have hn' : |(mainNearestClock period ref n i : ℝ)| ≤ Q * Y + 1 / 2 := by
    have hnabs : |(n : ℝ) * period ref / period i| ≤ Q * Y := by
      rwa [abs_of_nonneg htime]
    have hr : |(mainNearestClock period ref n i : ℝ) - (n : ℝ) * period ref / period i| ≤ 1 / 2 := by
      rw [abs_sub_comm]
      exact hrt
    calc
      _ = |(mainNearestClock period ref n i : ℝ) - ((n : ℝ) * period ref / period i) +
          ((n : ℝ) * period ref / period i)| := by rw [sub_add_cancel]
      _ ≤ _ := ((abs_add_le _ _).trans (add_le_add hr hnabs)).trans_eq (by ring)
  have ha' : |(a : ℝ)| ≤ A * Y + 1 :=
    (show |(a : ℝ)| ≤ (⌈A * Y⌉ : ℤ) by exact_mod_cast ha).trans (Int.ceil_lt_add_one _).le
  have hsum : |(((mainNearestClock period ref n i + a : ℤ) : ℝ))| ≤ (A + Q + 3) * Y := by
    push_cast
    have h := (abs_add_le _ _).trans (add_le_add hn' ha')
    nlinarith
  apply Finset.mem_Icc.mpr
  apply abs_le.mp
  exact_mod_cast hsum.trans (Int.le_ceil _)

theorem main_funded_threshold_count {Y ν : ℝ} (hY : 1 < Y) (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) :
    1 < mainFundedThreshold Y ν ∧
      mainFundedThreshold Y ν ≤ (Finset.Icc (-⌊Y⌋) ⌊Y⌋).card := by
  have hn : 0 ≤ ⌊Y⌋ := Int.floor_nonneg.mpr (zero_lt_one.trans hY).le
  have hnR : (0 : ℝ) ≤ (⌊Y⌋ : ℤ) := by exact_mod_cast hn
  have hcard := Int.card_Icc_of_le (-⌊Y⌋) ⌊Y⌋ (by omega)
  have heq : ((Finset.Icc (-⌊Y⌋) ⌊Y⌋).card : ℝ) = (⌊Y⌋ : ℤ) + 1 - (-((⌊Y⌋ : ℤ) : ℝ)) := by
    exact_mod_cast hcard
  unfold mainFundedThreshold
  refine ⟨Nat.lt_ceil.mpr (by simpa using Real.one_lt_rpow hY (sub_pos.mpr hν₁)), Nat.ceil_le.mpr ?_⟩
  refine (Real.rpow_le_rpow_of_exponent_le hY.le (show 1 - ν ≤ (1 : ℝ) by linarith)).trans ?_
  rw [Real.rpow_one, heq]
  linarith [Int.lt_floor_add_one Y]

theorem main_funded_row_quantile {ι : Type*} [Fintype ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (i l : ι) (hil : i ≠ l) (band : ι → Option ℕ) (hi : band i = none) (hl : band l = none)
    {A Q Y γ ε ν : ℝ} (hQ : 1 ≤ Q) (hA : Q ^ 2 + 1 ≤ A)
    (hY : 1 < Y) (hν₀ : 0 ≤ ν) (hν₁ : ν < 1)
    (hPeriodBounds : ∀ j, (Real.log (p j))⁻¹ ≤ Q ∧ Real.log (p j) ≤ Q) :
    let S := mainCenteredBox (fun j => mainFundedSlabRadius A Y γ ε (band j))
    let height := fun z : ι → ℤ => |∑ j, (z j : ℝ) * Real.log (p j)|
    ∃ width, 0 < width ∧ width ≤ Real.log (p l) / 2 ∧
      mainFundedThreshold Y ν ≤ (mainProjected S (fun z => z i) height width).card ∧
      (mainProjected S (fun z => z i) height width).card ≤ mainFundedThreshold Y ν + 1 ∧
      ∀ w < width, (mainProjected S (fun z => z i) height w).card < mainFundedThreshold Y ν := by
  have hA₀ : 0 ≤ A := by nlinarith
  have hY₀ : 0 ≤ Y := (zero_lt_one.trans hY).le
  obtain ⟨hK,hKS⟩ := main_funded_threshold_count hY hν₀ hν₁
  apply main_prime_quantile_at_rounding_width p hp hinj i l hil _
    (fun j => main_funded_slab_nonneg hA₀ hY₀ (band j)) ⌊Y⌋ _ _ _ hK hKS
  · rw [hi]
    have hh : ((⌊Y⌋ : ℤ) : ℝ) ≤ (⌈A * Y⌉ : ℤ) := by
      refine (Int.floor_le Y).trans ((show Y ≤ A * Y by nlinarith).trans (Int.le_ceil _))
    exact_mod_cast hh
  · rw [hl]
    have hπl : 0 < Real.log (p l) := Real.log_pos (by exact_mod_cast (hp l).one_lt)
    have hπi : 0 < Real.log (p i) := Real.log_pos (by exact_mod_cast (hp i).one_lt)
    have hX := mul_le_mul (Int.floor_le Y) (hPeriodBounds i).2 hπi.le hY₀
    have hB := mul_le_mul hX (hPeriodBounds l).1 (inv_nonneg.mpr hπl.le)
      (mul_nonneg hY₀ (zero_le_one.trans hQ))
    rw [div_eq_mul_inv]
    change ((⌊Y⌋ : ℤ) : ℝ) * Real.log (p i) * (Real.log (p l))⁻¹ + 1 / 2 ≤ (⌈A * Y⌉ : ℤ)
    have hh : Y * Q * Q + 1 / 2 ≤ A * Y := by
      nlinarith [mul_le_mul_of_nonneg_right hA hY₀]
    exact (add_le_add_left hB (1 / 2)).trans (hh.trans (Int.le_ceil _))

theorem main_funded_bad_ceiling {Y C exponent : ℝ} (hY : 1 ≤ Y) (hC : 0 ≤ C) (he : 0 ≤ exponent) :
    ((⌈C * Y ^ exponent⌉₊ : ℕ) : ℝ) ≤ (C + 1) * Y ^ exponent := by
  have hpow := Real.one_le_rpow hY he
  have hceil := Nat.ceil_lt_add_one (mul_nonneg hC (zero_le_one.trans hpow))
  nlinarith

end Erdos269Proof



end

/- Inlined local module MainFilterRowColorFunding. -/
section


/-! Explicit residual and coefficient cells in the funded integer slab. -/
namespace Erdos269Proof

open Filter
open scoped Classical

abbrev MainRowColor (ι : Type*) (i l : ι) :=
  Option {k : ι // k ≠ i ∧ k ≠ l}

def mainOwnIndexHom {ι : Type*} (i : ι) : (ι → ℤ) →+ ℤ where
  toFun z := z i
  map_zero' := rfl
  map_add' _ _ := rfl

noncomputable def mainFundedColorForm {ι : Type*} [Fintype ι] (period : ι → ℝ)
    {i l : ι} (k : MainRowColor ι i l) : (ι → ℤ) →+ ℝ :=
  k.elim (mainLogRow period) (fun k => (Int.castAddHom ℝ).comp (mainOwnIndexHom (k : ι)))

noncomputable def mainFundedColorWidth {ι : Type*} {i l : ι}
    (Y γ ε : ℝ) (bands : ℕ) (band : ι → Option ℕ) (width : ℝ)
    (k : MainRowColor ι i l) : ℝ :=
  k.elim (width / 32) (fun k => mainFundedBinWidth Y γ ε bands (band k))

noncomputable def mainFundedColorRadius {ι : Type*} {i l : ι}
    (A Y γ ε : ℝ) (band : ι → Option ℕ) (width : ℝ)
    (k : MainRowColor ι i l) : ℝ :=
  k.elim width (fun k => (mainFundedSlabRadius A Y γ ε (band k) : ℝ))

noncomputable def mainFundedCells (r : ℕ) (A Y γ ε : ℝ) : ℝ :=
  (66 * (8 * A + 10) ^ r) * Y ^ ((r : ℝ) * (γ + ε))

theorem main_funded_colors_fit {ι : Type*} [Fintype ι] {i l : ι}
    {A Y γ ε width : ℝ} (hA : 0 ≤ A) (hY : 1 ≤ Y) (hγ : 0 ≤ γ) (hε : 0 ≤ ε)
    (hw : 0 < width) (bands : ℕ) (htop : mainRowBandExponent γ ε bands = 1 - ε)
    (band : ι → Option ℕ) :
    (∏ k : MainRowColor ι i l, (2 * mainFundedColorRadius A Y γ ε band width k /
        mainFundedColorWidth Y γ ε bands band width k + 2)) ≤
      mainFundedCells (Fintype.card ι) A Y γ ε := by
  classical
  let C := (8 * A + 10) * Y ^ (γ + ε)
  have hC : 1 ≤ C := by
    dsimp [C]
    have h := Real.one_le_rpow hY (add_nonneg hγ hε)
    nlinarith [mul_nonneg (show 0 ≤ 8 * A by positivity) (sub_nonneg.mpr h)]
  have hcard : Fintype.card {k : ι // k ≠ i ∧ k ≠ l} ≤ Fintype.card ι :=
    Fintype.card_le_of_injective Subtype.val Subtype.coe_injective
  let f (k : MainRowColor ι i l) :=
    2 * mainFundedColorRadius A Y γ ε band width k /
        mainFundedColorWidth Y γ ε bands band width k + 2
  have hf0 : f none = 66 := by
    change 2 * width / (width / 32) + 2 = _
    field_simp [hw.ne'] <;> ring
  change (∏ k, f k) ≤ _
  rw [Fintype.prod_option, hf0]
  have hprod : (∏ k : {k : ι // k ≠ i ∧ k ≠ l}, f (some k)) ≤
      C ^ Fintype.card {k : ι // k ≠ i ∧ k ≠ l} := by
    rw [← Finset.card_univ, ← Finset.prod_const]
    apply Finset.prod_le_prod₀
    · intro k _
      change 0 ≤ 2 * (mainFundedSlabRadius A Y γ ε (band k) : ℝ) /
        mainFundedBinWidth Y γ ε bands (band k) + 2
      have h := main_funded_slab_nonneg (γ := γ) (ε := ε) hA (zero_le_one.trans hY) (band k)
      exact add_nonneg (div_nonneg (mul_nonneg (by norm_num) (by exact_mod_cast h))
        (main_funded_bin_pos (zero_lt_one.trans_le hY) bands (band k)).le) (by norm_num)
    · intro k _
      exact main_funded_bin_cost hA hY hγ hε bands htop (band k)
  calc
    _ ≤ 66 * C ^ Fintype.card {k : ι // k ≠ i ∧ k ≠ l} :=
      mul_le_mul_of_nonneg_left hprod (by norm_num)
    _ ≤ 66 * C ^ Fintype.card ι :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hC hcard) (by norm_num)
    _ = _ := by
      unfold mainFundedCells C
      rw [mul_pow, ← Real.rpow_mul_natCast (zero_le_one.trans hY), mul_comm (γ + ε)]
      ring

theorem main_eventual_funded_partition {ι : Type*} [Fintype ι]
    (period : ι → ℝ) (hp : ∀ j, 0 < period j) (ref : ι) (A Q γ ε c₀ ν a₀ d : ℝ)
    (hA : 0 ≤ A) (hQ : 1 ≤ Q) (hε : 0 ≤ ε) (hc₀ : 0 ≤ c₀)
    (bad : ℝ → ℕ) {CM : ℝ}
    (hbad : ∀ᶠ Y : ℝ in atTop, (bad Y : ℝ) ≤ CM * Y ^ (1 - d * a₀))
    (hbudget : ε + (Fintype.card ι : ℝ) * (γ + ε) +
      (Fintype.card {k : ι // k ≠ ref} : ℝ) * c₀ < d * a₀ - ν) :
    ∀ᶠ Y : ℝ in atTop,
      ((mainFundedContainer A Q Y).card : ℝ) * ((Y - Y / 2) / Y ^ (1 - ε) + 2) *
        (∏ k : {k : ι // k ≠ ref}, (period k / Y ^ (-c₀) + 2)) * (bad Y : ℝ) *
        mainFundedCells (Fintype.card ι) A Y γ ε <
          ((mainReferenceSection (period ref) Y).card : ℝ) * (mainFundedThreshold Y ν : ℝ) := by
  refine main_eventual_clock_partition_fits (fun k : {k : ι // k ≠ ref} => period k)
    (fun k => (hp k).le) (period ref) (hp ref) (mainFundedContainer A Q)
    bad (fun Y => mainFundedThreshold Y ν)
    (fun Y => mainFundedCells (Fintype.card ι) A Y γ ε)
    (CU := 2 * (A + Q + 3) + 3) (CB := 66 * (8 * A + 10) ^ Fintype.card ι)
    hε hc₀ ?_ hbad ?_ ?_ hbudget
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hY
    exact main_funded_container_card hA hQ hY
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hY
    refine ⟨?_, le_rfl⟩
    unfold mainFundedCells
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (zero_le_one.trans hY) _)
  · exact Filter.Eventually.of_forall fun Y => Nat.le_ceil _

end Erdos269Proof

end

/- Inlined local module MainFilterRowReturnSelect. -/
section



/-! A funded early return of the actual row. -/
namespace Erdos269Proof

open scoped Classical

abbrev MainComplement (ι : Type*) (i : ι) := {j : ι // j ≠ i}

abbrev MainFundedChart {ι : Type*} [Fintype ι] (i : ι)
    (A Y γ ε : ℝ) (bands : ℕ) :=
  MainRowChart (MainComplement ι i) (mainFundedBandCap A Y γ ε) bands
    (mainFundedBandCap A Y γ ε bands)

abbrev mainFundedChartBand {ι : Type*} [Fintype ι] {i : ι}
    {A Y γ ε : ℝ} {bands : ℕ} (s : MainFundedChart i A Y γ ε bands) :
    MainComplement ι i → Option ℕ :=
  s.band

abbrev mainFundedChartBox {ι : Type*} [Fintype ι] {i : ι}
    {A Y γ ε : ℝ} {bands : ℕ} (s : MainFundedChart i A Y γ ε bands) :
    MainComplement ι i → MainFilterAxis :=
  s.box

structure MainFundedReturnSpec {ι : Type*} [Fintype ι] (period : ι → ℝ) (ref i : ι)
    (A Y γ ε low high length : ℝ) (bands : ℕ)
    (s : MainFundedChart i A Y γ ε bands)
    (r : MainRowReturn (MainComplement ι i) (ι → ℤ)) : Prop where
  lowerPhase : ∃ k, low ≤ |mainClockPhase period ref r.clock k|
  upperPhase : ∀ k, |mainClockPhase period ref r.clock k| ≤ high
  referenceTime : |period ref * (r.clock ref : ℝ)| ≤ length
  widthPos : 0 < r.width
  residual : |period i * (r.clock i : ℝ) -
    mainLogRow (fun j : MainComplement ι i => period j) r.source| ≤ r.width
  nextCap : ∀ j, |r.source j| ≤ mainFundedBandCap A Y γ ε (mainBandNext bands (s.band j))
  bottomZero : ∀ j, s.band j = some 0 → r.source j = 0
  stepCap : ∀ j, |r.source j| ≤ mainFundedBandCap A Y γ ε bands

noncomputable def mainFundedRowSlab {ι : Type*} [Fintype ι] (i : ι)
    {A Y γ ε : ℝ} {bands : ℕ} (s : MainFundedChart i A Y γ ε bands) : Finset (ι → ℤ) :=
  mainCenteredBox (fun j => mainFundedSlabRadius A Y γ ε (mainRowFullBand i s.band j))

def mainFundedQuantileWidth {ι : Type*} [Fintype ι] (period : ι → ℝ)
    (i : ι) {A Y γ ε : ℝ} {bands : ℕ} (s : MainFundedChart i A Y γ ε bands)
    (ν width : ℝ) : Prop :=
  let slab := mainFundedRowSlab i s
  let height := fun z => |mainLogRow period z|
  let threshold := mainFundedThreshold Y ν
  0 < width ∧ threshold ≤ (mainProjected slab (mainOwnIndexHom i) height width).card ∧
    (mainProjected slab (mainOwnIndexHom i) height width).card ≤ threshold + 1 ∧
    ∀ w < width, (mainProjected slab (mainOwnIndexHom i) height w).card < threshold


theorem main_funded_wide_row_return {ι : Type*} [Fintype ι]
    (p : ι → ℕ) (hp : ∀ j, (p j).Prime) (hinj : Function.Injective p) (ref i : ι)
    {A Q Y γ ε ν low high : ℝ} (hY : 1 < Y) (hγ : 0 ≤ γ) (hε : 0 ≤ ε)
    (hν : 0 ≤ ν ∧ ν < 1) (hQ : 1 ≤ Q)
    (hA : 16 * ((Fintype.card ι : ℝ) + 1) * Q ^ 2 ≤ A)
    (hπ : ∀ j, (mainRowPeriods p j)⁻¹ ≤ Q ∧ mainRowPeriods p j ≤ Q)
    (bands : ℕ) (htop : mainRowBandExponent γ ε bands = 1 - ε)
    (s : MainFundedChart i A Y γ ε bands) (j : MainComplement ι i)
    (hj : s.band j = none) (hlow : 0 < low) (hLH : low ≤ high)
    (hhigh : high ≤ Y ^ (1 - ε))
    (M : ℕ)
    (hbad : let period := mainRowPeriods p
      let S := mainReferenceSection (period ref) Y
      ∀ n ∈ S, (S.filter (fun n' =>
        ∀ k, |mainClockPhase period ref (mainNearestClock period ref n' -
          mainNearestClock period ref n) k| < low)).card ≤ M)
    (hsize : let period := mainRowPeriods p
      ((mainFundedContainer A Q Y).card : ℝ) * ((Y - Y / 2) / Y ^ (1 - ε) + 2) *
        (∏ k : {k : ι // k ≠ ref}, (period k / high + 2)) * M *
        mainFundedCells (Fintype.card ι) A Y γ ε <
        ((mainReferenceSection (period ref) Y).card : ℝ) * mainFundedThreshold Y ν) :
    ∃ r : MainRowReturn (MainComplement ι i) (ι → ℤ),
      MainFundedReturnSpec (mainRowPeriods p) ref i A Y γ ε low high (Y ^ (1 - ε)) bands s r ∧
      mainFundedQuantileWidth (mainRowPeriods p) i s ν r.width ∧
      ∃ n ∈ mainReferenceSection (mainRowPeriods p ref) Y,
        ∃ n' ∈ mainReferenceSection (mainRowPeriods p ref) Y,
          n ≠ n' ∧ r.clock = mainNearestClock (mainRowPeriods p) ref n' -
            mainNearestClock (mainRowPeriods p) ref n := by
  classical
  let period := mainRowPeriods p
  have hYpos : 0 < Y := zero_lt_one.trans hY
  have hπpos (k : ι) : 0 < period k := Real.log_pos (by exact_mod_cast (hp k).one_lt)
  let band := mainRowFullBand i s.band
  have hbi : band i = none := by simp [band, mainRowFullBand]
  have hbj : band j = none := by simp [band, mainRowFullBand, j.property, hj]
  have hA' : Q ^ 2 + 1 ≤ A := by
    have hc : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    nlinarith [mul_nonneg hc (sq_nonneg Q), mul_nonneg (sub_nonneg.mpr hQ)
      (show 0 ≤ Q + 1 by linarith)]
  have hA₀ : 0 ≤ A := by linarith [sq_nonneg Q]
  have hband (k : MainComplement ι i) (v : ℕ) (hv : s.band k = some v) : v ≤ bands :=
    ((s.valid k).2 v hv).1
  let slab := mainFundedRowSlab i s
  let height (z : ι → ℤ) := |mainLogRow period z|
  let S := mainReferenceSection (period ref) Y
  obtain ⟨width,hw,hwr,hK,huK,hprev⟩ :=
    main_funded_row_quantile p hp hinj i (j : ι) (Ne.symm j.property) band hbi hbj
      hQ hA' hY hν.1 hν.2 hπ
  change mainFundedThreshold Y ν ≤ (mainProjected slab (mainOwnIndexHom i) height width).card at hK
  have hK₀ := (main_funded_threshold_count hY hν.1 hν.2).1
  let f := mainFundedColorForm period (i := i) (l := (j : ι))
  let b := mainFundedColorWidth (i := i) (l := (j : ι)) Y γ ε bands band width
  let R := mainFundedColorRadius (i := i) (l := (j : ι)) A Y γ ε band width
  have hR (k : MainRowColor ι i j) : 0 ≤ R k := by
    cases k with
    | none => exact hw.le
    | some k =>
      change 0 ≤ (mainFundedSlabRadius A Y γ ε (band k) : ℝ)
      exact_mod_cast main_funded_slab_nonneg (γ := γ) (ε := ε) hA₀ hYpos.le (band k)
  have hb (k : MainRowColor ι i j) : 0 < b k := by
    cases k with
    | none => change 0 < width / 32; positivity
    | some k => exact main_funded_bin_pos (γ := γ) (ε := ε) hYpos bands (band k)
  have hcap (z : ι → ℤ) (hz : z ∈ slab) (hheight : height z ≤ width)
      (k : MainRowColor ι i j) : -R k ≤ f k z ∧ f k z ≤ R k := by
    apply abs_le.mp
    cases k with
    | none => exact hheight
    | some k =>
      change |(z k : ℝ)| ≤ (mainFundedSlabRadius A Y γ ε (band k) : ℝ)
      exact_mod_cast (main_centered_box_mem _ z).mp hz k
  have hbins : (∏ k, ((R k - -R k) / b k + 2)) ≤ mainFundedCells (Fintype.card ι) A Y γ ε := by
    have heq (k : MainRowColor ι i j) : (R k - -R k) = 2 * R k := by ring
    simp only [heq]
    exact main_funded_colors_fit (i := i) (l := (j : ι)) hA₀ hY.le hγ hε hw bands htop band
  have hcells : 0 < mainFundedCells (Fintype.card ι) A Y γ ε := by
    unfold mainFundedCells
    positivity
  have hcontainer (n : ℤ) (hn : n ∈ S) (a : ℤ)
      (ha : a ∈ mainProjected slab (mainOwnIndexHom i) height width) :
      mainNearestClock period ref n i + a ∈ mainFundedContainer A Q Y := by
    obtain ⟨z,hz,ha,-⟩ := main_mem_projected.mp ha
    have hzi := (main_centered_box_mem _ z).mp hz i
    change |z i| ≤ mainFundedSlabRadius A Y γ ε (band i) at hzi
    change z i = a at ha
    apply main_funded_container_mem period hπpos ref i hA₀ hQ hY.le (hπ i).1 _ _ hn
    simpa [hbi, ha, mainFundedSlabRadius] using hzi
  obtain ⟨n,hn,n',hn',hne,hwide,hphase,ht,z,hown,hz⟩ :=
    main_clock_from_projected_quantile period hπpos ref i slab (mainOwnIndexHom i) height width
      (mainFundedThreshold Y ν) (zero_lt_one.trans hK₀) hK f b (fun k => -R k) R hb
      (fun k => by linarith [hR k]) hcap _ hcells hbins S (mainFundedContainer A Q Y) hcontainer
      (Y / 2) Y (Y ^ (1 - ε)) low high
      (fun n hn => (main_reference_section_mem (hπpos ref) n).mp hn)
      (by linarith) (Real.rpow_pos_of_pos hYpos _) (hlow.trans_le hLH) hlow M
      (by
        intro n hn
        rw [Finset.filter_congr_decidable]
        exact hbad n hn) hsize
  let e := mainNearestClock period ref n' - mainNearestClock period ref n
  have ht' : |period ref * (e ref : ℝ)| ≤ Y ^ (1 - ε) := by
    simpa [e, Pi.sub_apply, Int.cast_sub, mul_comm (period ref),
      main_nearest_clock_ref period ref n (hπpos ref),
      main_nearest_clock_ref period ref n' (hπpos ref)] using ht
  have hown' : z i = e i := hown
  have hres : |mainLogRow period z| ≤ width / 16 := by
    have h := hz none
    change |mainLogRow period z| ≤ 2 * (width / 32) at h
    linarith
  have hcoeff (k : MainComplement ι i) (hk : k ≠ j) :
      |(z k : ℝ)| ≤ 2 * mainFundedBinWidth Y γ ε bands (s.band k) := by
    have hk' : (k : ι) ≠ (j : ι) := fun he => hk (Subtype.ext he)
    have h := hz (some ⟨k, k.property, hk'⟩)
    change |(z k : ℝ)| ≤ 2 * mainFundedBinWidth Y γ ε bands (band k) at h
    simpa [band, mainRowFullBand, k.property] using h
  obtain ⟨hnext,hzero,hstep⟩ := main_row_wide_source_fits period hπpos ref i j s.band hj
    hY.le hγ hε hQ hA hπ bands htop hband hhigh hwr e z hown' ht' hphase hres hcoeff
  let r : MainRowReturn (MainComplement ι i) (ι → ℤ) := ⟨e, fun k => -z k, width⟩
  refine ⟨r, ⟨hwide,hphase,ht',hw,?_,hnext,hzero,hstep⟩, ⟨hw,hK,huK,hprev⟩,
    n,hn,n',hn',hne,rfl⟩
  change |period i * (e i : ℝ) - mainLogRow (fun k : MainComplement ι i => period k)
    (fun k => -z k)| ≤ width
  rw [main_signed_source_clock_residual period z e i hown']
  linarith

end Erdos269Proof

end

/- Inlined local module MainFilterRowReturnSpectral. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The funded early-row selection uses the genuine spectral mesh count. -/
namespace Erdos269Proof

open Filter Matrix
open scoped Classical
noncomputable section
def mainRowBadClockCount (s d : ℕ) (Mu T P : ℝ) : ℝ :=
  ((2 : ℝ) ^ s) * (((1 + Mu) ^ s * (2 : ℝ) ^ (d + 1)) * T * P ^ d)

theorem main_funded_bad_clock_count {r m : ℕ} (p : Fin r → ℕ)
    (hp : ∀ j, (p j).Prime)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) [IsZLattice ℝ (witnessIntegerLattice W)]
    (u : W) (A : Matrix (Fin m) (Fin r) ℤ) (hW : W = meshModeKernel A) (ref : Fin r)
    {B E ε c M Mu T P Y low high D : ℝ}
    (g : MainMeshFrame W (meshReferenceTime W u ref) u T P)
    (hY : 0 ≤ Y) (hB : 0 ≤ B) (hE : 0 ≤ E) (hε : 0 ≤ ε) (hc : 0 < c) (hM : 0 ≤ M)
    (hlow : 0 ≤ low) (hLH : low ≤ high) (hT : 0 < T) (hP : 0 < P) (hMu : ‖u‖ ≤ Mu)
    (hmodes : ∀ j, spectralMode (fun k => (mainRowPeriods p k)⁻¹) B E (A.row j))
    (hu : ∀ j, c ≤ ((u : EuclideanSpace ℝ (Fin r)) j) ∧
      ((u : EuclideanSpace ℝ (Fin r)) j) ≤ M)
    (hv : ∀ j, c ≤ (mainRowPeriods p j)⁻¹ ∧ (mainRowPeriods p j)⁻¹ ≤ M)
    (hnear : ∀ j, |(mainRowPeriods p j)⁻¹ - ((u : EuclideanSpace ℝ (Fin r)) j)| ≤ ε)
    (hsmall : (Y - Y / 2) * E + (r : ℝ) * (B * (M * high)) < 1)
    (htime : M / c * (Y - Y / 2) ≤ T)
    (hphase : (r : ℝ) * (M * (low + 2 * ((M * (Y - Y / 2 + low)) * ε / c ^ 2))) ≤ P)
    (hmesh : g.HasBasis (witnessIntegerLattice W) D)
    (hδ : 0 < latticeCoordinateConstant (Module.finrank ℝ W) / D)
    (hδsmall : (Module.finrank ℝ W : ℝ) *
      (latticeCoordinateConstant (Module.finrank ℝ W) / D) ≤ 1) :
    let period := mainRowPeriods p
    let S := mainReferenceSection (period ref) Y
    let d := Module.finrank ℝ (meshReferenceTime W u ref).toLinearMap.ker
    (∀ n ∈ S, (S.filter (fun n' =>
      ∀ k, |mainClockPhase period ref (mainNearestClock period ref n' -
        mainNearestClock period ref n) k| < low)).card ≤
          ⌈mainRowBadClockCount (Module.finrank ℝ W) d Mu T P⌉₊) ∧
    ∀ n ∈ S, ∀ n' ∈ S,
      (∀ k, |mainClockPhase period ref (mainNearestClock period ref n' -
        mainNearestClock period ref n) k| ≤ high) →
      integerEuclideanCast r (mainNearestClock period ref n' - mainNearestClock period ref n) ∈ W := by
  let period := mainRowPeriods p
  let v (k : Fin r) := (period k)⁻¹
  let S := mainReferenceSection (period ref) Y
  have hπ (k : Fin r) : 0 < period k := Real.log_pos (by exact_mod_cast (hp k).one_lt)
  have hinv : (fun k => (v k)⁻¹) = period := by funext k; exact inv_inv (period k)
  have hs (n : ℤ) (hn : n ∈ S) : Y / 2 ≤ (n : ℝ) * (v ref)⁻¹ ∧
      (n : ℝ) * (v ref)⁻¹ ≤ Y := by
    change Y / 2 ≤ (n : ℝ) * ((fun k => (v k)⁻¹) ref) ∧
      (n : ℝ) * ((fun k => (v k)⁻¹) ref) ≤ Y
    rw [hinv]
    exact (main_reference_section_mem (hπ ref) n).mp hn
  have hsmall' : (Y - Y / 2) * E + (r : ℝ) * (B * (M * low)) < 1 := by
    exact (add_le_add_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLH hM) hB)
      (Nat.cast_nonneg _)) _).trans_lt hsmall
  constructor
  · intro n hn
    have h := main_normalized_spectral_bad_bound W u A hW v ref S n hn g
      hB hE hε hc hM (by linarith) hlow hT hP hMu hmodes hu hv hnear hs
      hsmall' htime hphase hmesh hδ hδsmall
    rw [hinv] at h
    exact Nat.cast_le.mp (h.trans (Nat.le_ceil _))
  · intro n hn n' hn' hclose
    let e := mainNearestClock period ref n' - mainNearestClock period ref n
    have ht : |period ref * (e ref : ℝ)| ≤ Y - Y / 2 :=
      main_section_reference_difference_bound period ref (hπ ref) n n'
        ((main_reference_section_mem (hπ ref) n).mp hn)
        ((main_reference_section_mem (hπ ref) n').mp hn')
    have ht' : |(v ref)⁻¹ * (e ref : ℝ)| ≤ Y - Y / 2 := by
      simpa [v] using ht
    have hφ : ∀ k, |mainClockPhase (fun k => (v k)⁻¹) ref e k| ≤ high := by
      rw [hinv]
      exact hclose
    obtain ⟨x, hx, -, -, -⟩ := main_close_clock_in_spectral_tube W u A hW v ref e
      hB hE hε hc hM (by linarith : 0 ≤ Y - Y / 2) (hlow.trans hLH)
      hmodes hu hv hnear ht' hφ hsmall
    exact hx ▸ x.property

theorem main_eventual_bad_clock_power {s d : ℕ} {Mu Ctime Cphase a₀ : ℝ}
    (hMu : 0 ≤ Mu) (hT : 0 ≤ Ctime) (hP : 0 ≤ Cphase)
    (hexp : 0 ≤ 1 - (d : ℝ) * a₀) :
    ∀ᶠ Y : ℝ in atTop,
      ((⌈mainRowBadClockCount s d Mu (Ctime * Y) (Cphase * Y ^ (-a₀))⌉₊ : ℕ) : ℝ) ≤
      ((((2 : ℝ) ^ s) * (((1 + Mu) ^ s * (2 : ℝ) ^ (d + 1)) *
        Ctime * Cphase ^ d)) + 1) * Y ^ (1 - (d : ℝ) * a₀) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hY
  have hY₀ : 0 ≤ Y := zero_le_one.trans hY
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  let C := ((2 : ℝ) ^ s) * (((1 + Mu) ^ s * (2 : ℝ) ^ (d + 1)) * Ctime * Cphase ^ d)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have heq : mainRowBadClockCount s d Mu (Ctime * Y) (Cphase * Y ^ (-a₀)) =
      C * Y ^ (1 - (d : ℝ) * a₀) := by
    unfold mainRowBadClockCount C
    rw [mul_pow, ← Real.rpow_mul_natCast hY₀]
    calc
      _ = ((2 : ℝ) ^ s * (((1 + Mu) ^ s * (2 : ℝ) ^ (d + 1)) * Ctime * Cphase ^ d)) *
          (Y ^ (1 : ℝ) * Y ^ ((-a₀) * d)) := by rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add hYpos]; ring_nf
  rw [heq]
  exact main_funded_bad_ceiling hY hC hexp

end
end Erdos269Proof

end

/- Inlined local module MainFilterPrimeWindows. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Concrete powers for the main wide and tight normalized boxes. -/
namespace Erdos269Proof

open Filter

noncomputable def mainWideTimeFactor (M c : ℝ) : ℝ := 1 + M / c
noncomputable def mainWidePhaseFactor (r : ℕ) (M : ℝ) : ℝ := 1 + 2 * r * M

structure MainPrimeWindows (r : ℕ) (X h τ ℓ g a C ε c₀ a₀ b c M : ℝ) : Prop where
  scale_gt : 1 < X ^ τ
  lower_le : (X ^ τ) ^ (-a₀) ≤ (X ^ τ) ^ (-c₀) / 4
  high_le : (X ^ τ) ^ (-c₀) ≤ (X ^ τ) ^ (1 - ε)
  error_le : X ^ (g - τ - ℓ) ≤ c
  mode_small : (X ^ τ - X ^ τ / 2) * X ^ (-τ - ℓ) +
    (r : ℝ) * (X ^ h * (M * (X ^ τ) ^ (-c₀))) < 1
  wide_time : M / c * (X ^ τ - X ^ τ / 2) ≤ mainWideTimeFactor M c * X ^ τ
  wide_phase : (r : ℝ) * (M * ((X ^ τ) ^ (-a₀) +
      2 * ((M * (X ^ τ - X ^ τ / 2 + (X ^ τ) ^ (-a₀))) * X ^ (g - τ - ℓ) / c ^ 2))) ≤
    mainWidePhaseFactor r M * (X ^ τ) ^ (-a₀)
  wide_time_min : (X ^ τ) ^ (1 - 4 * a) ≤ mainWideTimeFactor M c * X ^ τ
  wide_phase_min : (X ^ τ) ^ (-C * a) ≤ mainWidePhaseFactor r M * (X ^ τ) ^ (-a₀)
  wide_phase_le_time : mainWidePhaseFactor r M * (X ^ τ) ^ (-a₀) ≤ mainWideTimeFactor M c * X ^ τ
  tight_time_min : (X ^ τ) ^ (1 - 4 * a) ≤ (X ^ τ) ^ (1 - 2 * a)
  tight_phase_min : (X ^ τ) ^ (-C * a) ≤ (X ^ τ) ^ (-b)
  tight_phase_le_time : (X ^ τ) ^ (-b) ≤ (X ^ τ) ^ (1 - 2 * a)
  tight_time_cap : 5 * (X ^ τ) ^ (1 - 2 * a) ≤ (X ^ τ) ^ (1 - ε)
  tight_center_small : 3 * ((X ^ τ) ^ (-c₀) / 2) < (X ^ τ) ^ (1 - 2 * a)
  tight_phase_cap : (X ^ τ) ^ (-b) ≤ ((X ^ τ) ^ (-c₀) / 2) / 4
  tight_error : 2 * ((M * (3 * (X ^ τ) ^ (1 - 2 * a) + (X ^ τ) ^ (-c₀) / 2 +
    (X ^ τ) ^ (-b))) * X ^ (g - τ - ℓ) / c ^ 2) ≤ (X ^ τ) ^ (-b)


theorem main_eventual_prime_windows (r : ℕ) {h τ ℓ g a C ε c₀ a₀ b c M : ℝ}
    (hτ : 0 < τ) (hℓ : 0 < ℓ) (hε : 0 < ε) (hεa : ε < 2 * a) (ha : 2 * a < 1)
    (hc₀ : 0 < c₀) (hlo : c₀ < a₀) (hb : c₀ < b) (hc : 0 < c) (hM : 0 ≤ M)
    (hmode : h < τ * c₀) (hwideError : g + τ * a₀ < ℓ)
    (htightError : g + τ * b < ℓ) (hwideMesh : a₀ ≤ C * a) (htightMesh : b ≤ C * a) :
    ∀ᶠ X : ℝ in atTop, MainPrimeWindows r X h τ ℓ g a C ε c₀ a₀ b c M := by
  let K := mainWideTimeFactor M c
  let L := mainWidePhaseFactor r M
  have hK : 1 ≤ K := le_add_of_nonneg_right (div_nonneg hM hc.le)
  have hL : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  have ha₀ : 0 < a₀ := hc₀.trans hlo
  have hb₀ : 0 < b := hc₀.trans hb
  have hτc : 0 < τ * c₀ := mul_pos hτ hc₀
  have hτa₀ : 0 < τ * a₀ := mul_pos hτ ha₀
  have hτb : 0 < τ * b := mul_pos hτ hb₀
  have htend := tendsto_rpow_atTop hτ
  have hYlarge := htend.eventually (eventually_ge_atTop (max (2 : ℝ) L))
  have hmode' := main_eventually_small_clock_modes (C := (r : ℝ) * M) hℓ hmode
  have herr := main_eventual_power_margin (C := 1) (D := c) (a := g - τ - ℓ) (b := 0)
    hc (by linarith)
  have hW := main_eventual_model_error_absorbed (C := 2 * M / c ^ 2) hwideError
  have hT := main_eventual_model_error_absorbed (C := 10 * M / c ^ 2) htightError
  have hlo' := htend.eventually (main_eventual_power_margin (C := 4) (D := 1)
    (a := -a₀) (b := -c₀) zero_lt_one (by linarith))
  have htime' := htend.eventually (main_eventual_power_margin (C := 5) (D := 1)
    (a := 1 - 2 * a) (b := 1 - ε) zero_lt_one (by linarith))
  have hρ := htend.eventually (main_eventual_power_margin (C := 3 / 2) (D := 1)
    (a := -c₀) (b := 1 - 2 * a) zero_lt_one (by linarith))
  have hphase' := htend.eventually (main_eventual_power_margin (C := 8) (D := 1)
    (a := -b) (b := -c₀) zero_lt_one (by linarith))
  filter_upwards [eventually_ge_atTop (1 : ℝ), hYlarge, hmode', herr, hW, hT, hlo', htime', hρ, hphase']
    with X hX hYlarge hmodeX herrX hWX hTX hloX htimeX hρX hphaseX
  let Y := X ^ τ
  let E := X ^ (g - τ - ℓ)
  let low := Y ^ (-a₀)
  let high := Y ^ (-c₀)
  let P := Y ^ (-b)
  let T := Y ^ (1 - 2 * a)
  have hXpos : 0 < X := zero_lt_one.trans_le hX
  have hY₂ : 2 ≤ Y := (le_max_left _ _).trans hYlarge
  have hY : 1 ≤ Y := (by norm_num : (1 : ℝ) ≤ 2).trans hY₂
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  have hE : 0 ≤ E := Real.rpow_nonneg hXpos.le _
  have hlow₀ : 0 ≤ low := Real.rpow_nonneg hYpos.le _
  have hlow₁ : low ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hY (by linarith)
  have hhigh₀ : 0 ≤ high := Real.rpow_nonneg hYpos.le _
  have hhigh₁ : high ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hY (by linarith)
  have hP₁ : P ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hY (by linarith)
  have hT_Y : T ≤ Y := by
    calc
      _ ≤ Y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY (by linarith)
      _ = Y := Real.rpow_one _
  have hYE : Y * E = X ^ (g - ℓ) := by
    dsimp [Y, E]
    rw [← Real.rpow_add hXpos]
    congr 1 <;> ring
  have low_eq : low = X ^ (-(τ * a₀)) := by
    dsimp [low, Y]
    rw [← Real.rpow_mul hXpos.le]
    congr 1 <;> ring
  have high_eq : high = X ^ (-(τ * c₀)) := by
    dsimp [high, Y]
    rw [← Real.rpow_mul hXpos.le]
    congr 1 <;> ring
  have P_eq : P = X ^ (-(τ * b)) := by
    dsimp [P, Y]
    rw [← Real.rpow_mul hXpos.le]
    congr 1 <;> ring
  have herrWide : (2 * M / c ^ 2) * (Y * E) ≤ low := by
    rw [hYE, low_eq]
    exact hWX.le
  have herrTight : (10 * M / c ^ 2) * (Y * E) ≤ P := by
    rw [hYE, P_eq]
    exact hTX.le
  refine ⟨by linarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [hloX]
  · apply hhigh₁.trans
    exact Real.one_le_rpow hY (by linarith)
  · simpa using herrX.le
  · change (Y - Y / 2) * X ^ (-τ - ℓ) + (r : ℝ) * (X ^ h * (M * high)) < 1
    rw [← high_eq] at hmodeX
    have hh : (Y - Y / 2) * X ^ (-τ - ℓ) ≤ Y * X ^ (-τ - ℓ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hXpos.le _)
    linarith only [hh, hmodeX]
  · change M / c * (Y - Y / 2) ≤ K * Y
    dsimp [K, mainWideTimeFactor]
    nlinarith [div_nonneg hM hc.le]
  · change (r : ℝ) * (M * (low + 2 * ((M * (Y - Y / 2 + low)) * E / c ^ 2))) ≤ L * low
    have htime : Y - Y / 2 + low ≤ Y := by linarith
    have haux : 2 * ((M * (Y - Y / 2 + low)) * E / c ^ 2) ≤ low := by
      calc
        _ = (2 * M / c ^ 2) * E * (Y - Y / 2 + low) := by ring
        _ ≤ (2 * M / c ^ 2) * E * Y := mul_le_mul_of_nonneg_left htime (by positivity)
        _ = (2 * M / c ^ 2) * (Y * E) := by ring
        _ ≤ _ := herrWide
    dsimp [L, mainWidePhaseFactor]
    have hmul := mul_le_mul_of_nonneg_left (add_le_add (le_refl low) haux) hM
    have hmul' := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (α := ℝ) r)
    nlinarith only [hmul', hlow₀]
  · calc
      _ ≤ Y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY (by linarith)
      _ ≤ K * Y := by rw [Real.rpow_one]; exact le_mul_of_one_le_left hYpos.le hK
  · exact (Real.rpow_le_rpow_of_exponent_le hY (by linarith : -C * a ≤ -a₀)).trans
      (le_mul_of_one_le_left hlow₀ hL)
  · exact (mul_le_of_le_one_right (zero_le_one.trans hL) hlow₁).trans
      (((le_max_right (2 : ℝ) L).trans hYlarge).trans (le_mul_of_one_le_left hYpos.le hK))
  · exact Real.rpow_le_rpow_of_exponent_le hY (by linarith)
  · exact Real.rpow_le_rpow_of_exponent_le hY (by linarith)
  · exact Real.rpow_le_rpow_of_exponent_le hY (by linarith)
  · simpa using htimeX.le
  · linarith only [hρX]
  · linarith only [hphaseX]
  · change 2 * ((M * (3 * T + high / 2 + P)) * E / c ^ 2) ≤ P
    have henv : 3 * T + high / 2 + P ≤ 5 * Y := by linarith
    calc
      _ = (2 * M / c ^ 2) * E * (3 * T + high / 2 + P) := by ring
      _ ≤ (2 * M / c ^ 2) * E * (5 * Y) := mul_le_mul_of_nonneg_left henv (by positivity)
      _ = (10 * M / c ^ 2) * (Y * E) := by ring
      _ ≤ _ := herrTight

end Erdos269Proof

end

/- Inlined local module RotationDiscrepancyBlocks. -/
section





/-! Intercept-uniform control of a complete grid block and its arc endpoints. -/

namespace Erdos269Proof

open scoped BigOperators Classical

noncomputable def rotationArcCount (θ x : ℝ) (N : ℕ) (len : ℝ) : ℕ :=
  ((Finset.range N).filter (fun i : ℕ => Int.fract (x + (i : ℝ) * θ) < len)).card

private theorem int_Icc_real_card_le {l u : ℝ} (h : l ≤ u) :
    ((Finset.Icc ⌈l⌉ ⌊u⌋).card : ℝ) ≤ u - l + 1 := by
  by_cases h' : ⌈l⌉ ≤ ⌊u⌋ + 1
  · have hc := Int.card_Icc_of_le ⌈l⌉ ⌊u⌋ h'
    have hcR : ((Finset.Icc ⌈l⌉ ⌊u⌋).card : ℝ) = (⌊u⌋ : ℝ) + 1 - ⌈l⌉ := by
      exact_mod_cast hc
    rw [hcR]
    linarith [Int.floor_le u, Int.le_ceil l]
  · have he : Finset.Icc ⌈l⌉ ⌊u⌋ = ∅ := Finset.Icc_eq_empty (by omega)
    simp only [he, Finset.card_empty, Nat.cast_zero]
    linarith

theorem rotationArcCount_block_le {θ : ℝ} {q : ℕ} {p a b : ℤ}
    (hq : 0 < q) (hab : a * p + b * (q : ℤ) = 1)
    (happrox : |θ - (p : ℝ) / q| ≤ 1 / ((q : ℝ) * q))
    (x len : ℝ) (hlen : 0 ≤ len) :
    (rotationArcCount θ x q len : ℝ) ≤ (q : ℝ) * len + 3 := by
  let s := (Finset.range q).filter (fun i : ℕ => Int.fract (x + (i : ℝ) * θ) < len)
  let z (i : ℕ) : ℤ := (i : ℤ) * p - (q : ℤ) * ⌊x + (i : ℝ) * θ⌋
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hinj : (s : Set ℕ).InjOn z := by
    intro i hi j hj hij
    have hi' : i < q := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hj' : j < q := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have heq : ((i : ℤ) - j) * p = (q : ℤ) * (⌊x + (i : ℝ) * θ⌋ - ⌊x + (j : ℝ) * θ⌋) := by
      dsimp [z] at hij
      linarith only [hij]
    have hdvd : (q : ℤ) ∣ (i : ℤ) - j := by
      refine ⟨a * (⌊x + (i : ℝ) * θ⌋ - ⌊x + (j : ℝ) * θ⌋) + b * ((i : ℤ) - j), ?_⟩
      calc
        (i : ℤ) - j = ((i : ℤ) - j) * (a * p + b * (q : ℤ)) := by rw [hab, mul_one]
        _ = a * (((i : ℤ) - j) * p) + (q : ℤ) * (b * ((i : ℤ) - j)) := by ring
        _ = _ := by rw [heq]; ring
    have hsmall : ((i : ℤ) - j).natAbs < (q : ℤ).natAbs := by
      rw [Int.natAbs_natCast]
      omega
    have hzero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd hsmall
    omega
  let lo := -(q : ℝ) * x - 1
  let hi := (q : ℝ) * len - (q : ℝ) * x + 1
  have hmaps : Set.MapsTo z (s : Set ℕ) (Finset.Icc ⌈lo⌉ ⌊hi⌋ : Set ℤ) := by
    intro i hi'
    obtain ⟨hin, hfrac⟩ := Finset.mem_filter.mp hi'
    have hiq : (i : ℝ) ≤ q := by
      exact_mod_cast (Finset.mem_range.mp hin).le
    have herr : |(i : ℝ) * (q : ℝ) * (θ - (p : ℝ) / q)| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hqR.le)]
      calc
        (i : ℝ) * q * |θ - (p : ℝ) / q| ≤ (q : ℝ) * q * (1 / ((q : ℝ) * q)) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_right hiq hqR.le) happrox (abs_nonneg _) (by positivity)
        _ = 1 := by field_simp
    have hident : (z i : ℝ) + (q : ℝ) * x =
        (q : ℝ) * Int.fract (x + (i : ℝ) * θ) -
          (i : ℝ) * (q : ℝ) * (θ - (p : ℝ) / q) := by
      simp only [z, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.fract]
      field_simp
      ring
    have hlo := mul_nonneg hqR.le (Int.fract_nonneg (x + (i : ℝ) * θ))
    have hhi := mul_lt_mul_of_pos_left hfrac hqR
    change z i ∈ Finset.Icc ⌈lo⌉ ⌊hi⌋
    apply Finset.mem_Icc.mpr
    constructor
    · apply Int.ceil_le.mpr
      dsimp [lo]
      linarith only [hident, hlo, (abs_le.mp herr).2]
    · apply Int.le_floor.mpr
      dsimp [hi]
      linarith only [hident, hhi, (abs_le.mp herr).1]
  have hc := Finset.card_le_card_of_injOn z hmaps hinj
  have hh : lo ≤ hi := by
    dsimp [lo, hi]
    linarith only [mul_nonneg hqR.le hlen]
  change (s.card : ℝ) ≤ _
  calc
    (s.card : ℝ) ≤ ((Finset.Icc ⌈lo⌉ ⌊hi⌋).card : ℝ) := by exact_mod_cast hc
    _ ≤ hi - lo + 1 := int_Icc_real_card_le hh
    _ = (q : ℝ) * len + 3 := by dsimp [hi, lo]; ring

theorem fract_sub_arc_complement (x len : ℝ) (h₀ : 0 ≤ len) (h₁ : len ≤ 1) :
    Int.fract (x - len) < 1 - len ↔ ¬ Int.fract x < len := by
  rw [← Int.fract_fract_sub]
  have hx₀ := Int.fract_nonneg x
  have hx₁ := Int.fract_lt_one x
  by_cases h : Int.fract x < len
  · have he : Int.fract (Int.fract x - len) = Int.fract x - len + 1 := by
      rw [← Int.fract_add_one (Int.fract x - len)]
      exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    rw [he]
    simp only [h, not_true_eq_false, iff_false, not_lt]
    linarith
  · have he : Int.fract (Int.fract x - len) = Int.fract x - len :=
      Int.fract_eq_self.mpr ⟨by linarith [le_of_not_gt h], by linarith⟩
    rw [he]
    simp only [h, not_false_eq_true, iff_true]
    linarith

theorem rotationArcCount_add_complement (θ x : ℝ) (N : ℕ) {len : ℝ}
    (h₀ : 0 ≤ len) (h₁ : len ≤ 1) :
    rotationArcCount θ x N len + rotationArcCount θ (x - len) N (1 - len) = N := by
  unfold rotationArcCount
  have he : (Finset.range N).filter (fun i : ℕ => Int.fract (x - len + (i : ℝ) * θ) < 1 - len) =
      (Finset.range N).filter (fun i : ℕ => ¬ Int.fract (x + (i : ℝ) * θ) < len) := by
    apply Finset.filter_congr
    intro i _
    rw [show x - len + (i : ℝ) * θ = (x + i * θ) - len by ring]
    exact fract_sub_arc_complement _ _ h₀ h₁
  rw [he, Finset.card_filter_add_card_filter_not, Finset.card_range]

theorem rotationArcCount_block_abs {θ : ℝ} {q : ℕ} {p a b : ℤ}
    (hq : 0 < q) (hab : a * p + b * (q : ℤ) = 1)
    (happrox : |θ - (p : ℝ) / q| ≤ 1 / ((q : ℝ) * q))
    (x len : ℝ) (h₀ : 0 ≤ len) (h₁ : len ≤ 1) :
    |(rotationArcCount θ x q len : ℝ) - (q : ℝ) * len| ≤ 3 := by
  have hle := rotationArcCount_block_le hq hab happrox x len h₀
  have hcomp := rotationArcCount_block_le hq hab happrox (x - len) (1 - len) (by linarith)
  have he := rotationArcCount_add_complement θ x q h₀ h₁
  have heR : (rotationArcCount θ x q len : ℝ) +
      (rotationArcCount θ (x - len) q (1 - len) : ℝ) = q := by exact_mod_cast he
  exact abs_le.mpr ⟨by linarith only [hcomp, heR], by linarith only [hle]⟩

end Erdos269Proof

end

/- Inlined local module RotationDiscrepancyMean. -/
section


/-! The fractional-part mean from the rankings of the points in a complete block. -/

namespace Erdos269Proof

open scoped BigOperators Classical

theorem sum_range_natCast_mul_two {n : ℕ} (hn : 0 < n) :
    (∑ i ∈ Finset.range n, (i : ℝ)) * 2 = (n : ℝ) * ((n : ℝ) - 1) := by
  have h := congrArg (fun m : ℕ => (m : ℝ)) (Finset.sum_range_id_mul_two n)
  push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at h
  exact h

theorem rotation_fract_injective {θ : ℝ} (hθ : Irrational θ) (x : ℝ) :
    Function.Injective (fun i : ℕ => Int.fract (x + (i : ℝ) * θ)) := by
  intro i j he
  by_contra hne
  obtain ⟨z, hz⟩ := Int.fract_eq_fract.mp he
  have hdiff : (i : ℤ) - j ≠ 0 := by omega
  have hirr := hθ.intCast_mul hdiff
  apply hirr.ne_int z
  push_cast
  linarith only [hz]

theorem rotation_fract_sum_block_abs {θ : ℝ} {q : ℕ} {p a b : ℤ}
    (hθ : Irrational θ) (hq : 0 < q) (hab : a * p + b * (q : ℤ) = 1)
    (happrox : |θ - (p : ℝ) / q| ≤ 1 / ((q : ℝ) * q)) (x : ℝ) :
    |(∑ i ∈ Finset.range q, Int.fract (x + (i : ℝ) * θ)) - (q : ℝ) / 2| ≤ 4 := by
  let r (i : ℕ) : ℝ := Int.fract (x + (i : ℝ) * θ)
  let k (i : ℕ) : ℕ := rotationArcCount θ x q (r i)
  have hk_lt {i : ℕ} (hi : i ∈ Finset.range q) : k i < q := by
    rw [← Finset.card_range q]
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.filter_subset _ _, ?_⟩
    intro he
    have hx := Finset.mem_filter.mp (he.symm ▸ hi)
    exact lt_irrefl (r i) hx.2
  have hk_mono {i j : ℕ} (hj : j ∈ Finset.range q) (hr : r j < r i) : k j < k i := by
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    constructor
    · intro l hl
      obtain ⟨hm, hlt⟩ := Finset.mem_filter.mp hl
      exact Finset.mem_filter.mpr ⟨hm, hlt.trans hr⟩
    · intro he
      have hj' : j ∈ (Finset.range q).filter (fun l => r l < r i) :=
        Finset.mem_filter.mpr ⟨hj, hr⟩
      have hbad : j ∈ (Finset.range q).filter (fun l => r l < r j) := he.symm ▸ hj'
      exact lt_irrefl (r j) (Finset.mem_filter.mp hbad).2
  have hk_inj : (Finset.range q : Set ℕ).InjOn k := by
    intro i hi j hj he
    apply rotation_fract_injective hθ x
    rcases lt_trichotomy (r i) (r j) with h | h | h
    · exact ((hk_mono hi h).ne he).elim
    · exact h
    · exact ((hk_mono hj h).ne he.symm).elim
  have hk_image : (Finset.range q).image k = Finset.range q := by
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_range.mpr (hk_lt hi)
    · rw [Finset.card_image_of_injOn hk_inj]
  have hs : (∑ i ∈ Finset.range q, (k i : ℝ)) = ∑ i ∈ Finset.range q, (i : ℝ) := by
    rw [← Finset.sum_image (f := fun i : ℕ => (i : ℝ)) hk_inj, hk_image]
  have hk_err (i : ℕ) : |(q : ℝ) * r i - k i| ≤ 3 := by
    rw [abs_sub_comm]
    exact rotationArcCount_block_abs hq hab happrox x (r i) (Int.fract_nonneg _) (Int.fract_lt_one _).le
  have her : |(q : ℝ) * (∑ i ∈ Finset.range q, r i) -
      (q : ℝ) * ((q : ℝ) - 1) / 2| ≤ (q : ℝ) * 3 := by
    rw [Finset.mul_sum, show (q : ℝ) * ((q : ℝ) - 1) / 2 =
      ∑ i ∈ Finset.range q, (k i : ℝ) by rw [hs]; linarith only [sum_range_natCast_mul_two hq],
      ← Finset.sum_sub_distrib]
    calc
      |∑ i ∈ Finset.range q, ((q : ℝ) * r i - k i)| ≤
          ∑ i ∈ Finset.range q, |(q : ℝ) * r i - k i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.range q, (3 : ℝ) := Finset.sum_le_sum (fun i _ => hk_err i)
      _ = (q : ℝ) * 3 := by simp
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have he' : |(∑ i ∈ Finset.range q, r i) - ((q : ℝ) - 1) / 2| ≤ 3 := by
    apply le_of_mul_le_mul_left _ hqR
    rw [← abs_of_pos hqR, ← abs_mul, abs_of_pos hqR, mul_sub]
    convert her using 2
    ring
  change |(∑ i ∈ Finset.range q, r i) - (q : ℝ) / 2| ≤ 4
  exact (abs_sub_le _ (((q : ℝ) - 1) / 2) _).trans (by
    rw [show ((q : ℝ) - 1) / 2 - (q : ℝ) / 2 = -(1/2 : ℝ) by ring]
    norm_num at he' ⊢
    linarith)

end Erdos269Proof

end

/- Inlined local module RotationDiscrepancyPower. -/
section




/-! Power bounds for arbitrary blocks, including the upper bound for short arcs. -/

namespace Erdos269Proof

open scoped BigOperators Classical

noncomputable def rotationSum (f : ℝ → ℝ) (θ x : ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N, f (Int.fract (x + (i : ℝ) * θ))

private theorem rotationSum_add (f : ℝ → ℝ) (θ x : ℝ) (N M : ℕ) :
    rotationSum f θ x (N + M) =
      rotationSum f θ x N + rotationSum f θ (x + (N : ℝ) * θ) M := by
  unfold rotationSum
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 2
  push_cast
  ring

private theorem rotationArcCount_eq_rotationSum (θ x len : ℝ) (N : ℕ) :
    (rotationArcCount θ x N len : ℝ) =
      rotationSum (fun z => if z < len then 1 else 0) θ x N := by
  simp [rotationSum, rotationArcCount]

private theorem rotationSum_complete_blocks {f : ℝ → ℝ} {θ μ B : ℝ} (q : ℕ)
    (hblock : ∀ x, |rotationSum f θ x q - (q : ℝ) * μ| ≤ B)
    (k : ℕ) (x : ℝ) :
    |rotationSum f θ x (k * q) - (k : ℝ) * (q : ℝ) * μ| ≤ (k : ℝ) * B := by
  induction k with
  | zero => simp [rotationSum]
  | succ k ih =>
    have h := hblock (x + (k * q : ℕ) * θ)
    rw [Nat.succ_mul, rotationSum_add, Nat.cast_succ]
    convert (abs_add_le _ _).trans (add_le_add ih h) using 2 <;> ring

private theorem rotationSum_prefix_bound {f : ℝ → ℝ} {θ μ : ℝ}
    (hf : ∀ z, 0 ≤ z → z < 1 → 0 ≤ f z ∧ f z ≤ 1) (hμ₀ : 0 ≤ μ) (hμ₁ : μ ≤ 1)
    (x : ℝ) (r : ℕ) : |rotationSum f θ x r - (r : ℝ) * μ| ≤ r := by
  unfold rotationSum
  rw [show (r : ℝ) * μ = ∑ _ ∈ Finset.range r, μ by simp, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ ∈ Finset.range r, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨h₀, h₁⟩ := hf _ (Int.fract_nonneg _) (Int.fract_lt_one _)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    _ = r := by simp

private theorem rotationSum_blocks_error {f : ℝ → ℝ} {θ μ B : ℝ} {q : ℕ}
    (hq : 0 < q) (hB : 0 ≤ B)
    (hf : ∀ z, 0 ≤ z → z < 1 → 0 ≤ f z ∧ f z ≤ 1) (hμ₀ : 0 ≤ μ) (hμ₁ : μ ≤ 1)
    (hblock : ∀ x, |rotationSum f θ x q - (q : ℝ) * μ| ≤ B)
    (N : ℕ) (x : ℝ) :
    |rotationSum f θ x N - (N : ℝ) * μ| ≤ B * ((N : ℝ) / q) + q := by
  let k := N / q
  let r := N % q
  have hr : r < q := Nat.mod_lt _ hq
  have hN : k * q + r = N := by simpa only [k, r, Nat.mul_comm] using Nat.div_add_mod N q
  have hN' : (k : ℝ) * q + r = N := by exact_mod_cast hN
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hkr : (k : ℝ) ≤ (N : ℝ) / q := (le_div_iff₀ hqR).mpr (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have hmain := rotationSum_complete_blocks q hblock k x
  have hlast := rotationSum_prefix_bound (θ := θ) hf hμ₀ hμ₁ (x + (k * q : ℕ) * θ) r
  have he : rotationSum f θ x N - (N : ℝ) * μ =
      (rotationSum f θ x (k * q) - (k : ℝ) * q * μ) +
        (rotationSum f θ (x + (k * q : ℕ) * θ) r - (r : ℝ) * μ) := by
    rw [← hN, rotationSum_add]
    push_cast
    ring
  rw [he]
  calc
    _ ≤ (k : ℝ) * B + r := (abs_add_le _ _).trans (add_le_add hmain hlast)
    _ ≤ B * ((N : ℝ) / q) + q := by
      rw [mul_comm B]
      exact add_le_add (mul_le_mul_of_nonneg_right hkr hB) (by exact_mod_cast hr.le)

private theorem denominator_lower_bound {q κ : ℕ} {c R : ℝ}
    (hκ : 0 < κ) (hc : 0 ≤ c) (hR : 0 ≤ R) (h : c * R ≤ (q : ℝ) ^ κ) :
    c ^ (1 / (κ : ℝ)) * R ^ (1 / (κ : ℝ)) ≤ q := by
  have hκR : 0 < (κ : ℝ) := by exact_mod_cast hκ
  have hh := Real.rpow_le_rpow (mul_nonneg hc hR) h (by positivity : 0 ≤ 1 / (κ : ℝ))
  rw [Real.mul_rpow hc hR, ← Real.rpow_natCast, one_div,
    Real.rpow_rpow_inv (Nat.cast_nonneg _) hκR.ne'] at hh
  simpa only [one_div] using hh

/-- The saving common to all intercepts, counting starts, and arc lengths. -/
noncomputable def rotationPowerSaving (κ : ℕ) : ℝ := 1 / (2 * (κ : ℝ))

theorem rotationPowerSaving_bounds {κ : ℕ} (hκ : 0 < κ) :
    0 < rotationPowerSaving κ ∧ rotationPowerSaving κ ≤ 1 / 2 := by
  have hκR : 0 < (κ : ℝ) := by exact_mod_cast hκ
  have hκ₁ : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  exact ⟨by unfold rotationPowerSaving; positivity,
    one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

private theorem rotationSum_finiteType {θ c μ B : ℝ} {κ : ℕ} {f : ℝ → ℝ}
    (htype : RotationFiniteType θ κ c) (hκ : 0 < κ) (hB : 0 ≤ B)
    (hf : ∀ z, 0 ≤ z → z < 1 → 0 ≤ f z ∧ f z ≤ 1) (hμ₀ : 0 ≤ μ) (hμ₁ : μ ≤ 1)
    (hblock : ∀ (q : ℕ) (p a b : ℤ), 0 < q → a * p + b * (q : ℤ) = 1 →
      |θ - (p : ℝ) / q| ≤ 1 / ((q : ℝ) * q) →
      ∀ x, |rotationSum f θ x q - (q : ℝ) * μ| ≤ B)
    (N : ℕ) (x : ℝ) :
    |rotationSum f θ x N - (N : ℝ) * μ| ≤
      (B / c ^ (1 / (κ : ℝ)) + 1) * (1 + (N : ℝ)) ^ (1 - rotationPowerSaving κ) := by
  let T : ℝ := 1 + (N : ℝ)
  let D : ℝ := c ^ (1 / (κ : ℝ))
  let σ := rotationPowerSaving κ
  have hT : 1 ≤ T := by dsimp [T]; exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hT₀ : 0 < T := zero_lt_one.trans_le hT
  have hD : 0 < D := Real.rpow_pos_of_pos htype.1 _
  have hR : 1 ≤ T ^ (1/2 : ℝ) := Real.one_le_rpow hT (by norm_num)
  obtain ⟨q, p, a, b, hq, hqR, hab, hap, hg⟩ := rotation_grid_at_cutoff htype hR
  have hq₀ : 0 < (q : ℝ) := by exact_mod_cast hq
  have hden := denominator_lower_bound hκ htype.1.le (Real.rpow_nonneg hT₀.le _) hg
  have hexp : (1 / 2 : ℝ) * (1 / (κ : ℝ)) = σ := by
    simp only [σ, rotationPowerSaving]
    ring
  have hdq : D * T ^ σ ≤ q := by
    simpa only [← Real.rpow_mul hT₀.le, hexp] using hden
  have hσ := rotationPowerSaving_bounds hκ
  have hratio : (N : ℝ) / q ≤ (T ^ (1 - σ)) / D := by
    have hpos : 0 < D * T ^ σ := mul_pos hD (Real.rpow_pos_of_pos hT₀ _)
    calc
      (N : ℝ) / q ≤ T / (D * T ^ σ) := by
        exact div_le_div₀ hT₀.le (by dsimp [T]; linarith) hpos hdq
      _ = (T ^ (1 - σ)) / D := by
        rw [Real.rpow_sub hT₀, Real.rpow_one]
        ring
  have hqpow : (q : ℝ) ≤ T ^ (1 - σ) :=
    hqR.trans (Real.rpow_le_rpow_of_exponent_le hT (by dsimp [σ]; linarith [hσ.2]))
  calc
    _ ≤ B * ((N : ℝ) / q) + q := rotationSum_blocks_error hq hB hf hμ₀ hμ₁ (hblock q p a b hq hab hap) N x
    _ ≤ B * ((T ^ (1 - σ)) / D) + T ^ (1 - σ) :=
      (add_le_add) (mul_le_mul_of_nonneg_left hratio hB) hqpow
    _ = _ := by ring

theorem rotation_fract_sum_power {θ c : ℝ} {κ : ℕ}
    (htype : RotationFiniteType θ κ c) (hκ : 0 < κ) (N : ℕ) (x : ℝ) :
    |(∑ i ∈ Finset.range N, Int.fract (x + (i : ℝ) * θ)) - (N : ℝ) / 2| ≤
      (4 / c ^ (1 / (κ : ℝ)) + 1) * (1 + (N : ℝ)) ^ (1 - rotationPowerSaving κ) := by
  have h := rotationSum_finiteType (f := id) (μ := 1 / 2) (B := 4) htype hκ
    (by norm_num) (fun _ h₀ h₁ => ⟨h₀, h₁.le⟩) (by norm_num) (by norm_num)
    (fun q p a b hq hab ha x => by
      simpa only [rotationSum, id_eq, mul_one_div] using
        (rotation_fract_sum_block_abs htype.ratioIrrational hq hab ha x)) N x
  simpa only [rotationSum, id_eq, mul_one_div] using h

theorem rotationArcCount_abs_power {θ c len : ℝ} {κ : ℕ}
    (htype : RotationFiniteType θ κ c) (hκ : 0 < κ)
    (h₀ : 0 ≤ len) (h₁ : len ≤ 1) (N : ℕ) (x : ℝ) :
    |(rotationArcCount θ x N len : ℝ) - (N : ℝ) * len| ≤
      (3 / c ^ (1 / (κ : ℝ)) + 1) * (1 + (N : ℝ)) ^ (1 - rotationPowerSaving κ) := by
  rw [rotationArcCount_eq_rotationSum]
  apply rotationSum_finiteType htype hκ (by norm_num) (fun z _ _ => ?_) h₀ h₁
  · intro q p a b hq hab ha x
    rw [← rotationArcCount_eq_rotationSum]
    exact rotationArcCount_block_abs hq hab ha x len h₀ h₁
  · split <;> norm_num

theorem rotationArcCount_upper_power {θ c len : ℝ} {κ : ℕ}
    (htype : RotationFiniteType θ κ c) (hκ : 0 < κ)
    (h₀ : 0 ≤ len) (h₁ : len ≤ 1) (N : ℕ) (x : ℝ) :
    (rotationArcCount θ x N len : ℝ) ≤
      2 * (N : ℝ) * len +
        3 * (1 / c ^ (1 / (κ : ℝ)) + 1) * (1 + (N : ℝ)) ^ (1 - 1 / (κ : ℝ)) := by
  cases N with
  | zero =>
    have hc : 0 < c := htype.1
    simp [rotationArcCount]
    positivity
  | succ n =>
    let N := n + 1
    change (rotationArcCount θ x N len : ℝ) ≤ _
    have hN : 1 ≤ (N : ℝ) := by exact_mod_cast (Nat.succ_pos n)
    obtain ⟨q, p, a, b, hq, hqN, hab, hap, hgrow⟩ := rotation_grid_at_cutoff htype hN
    let k := N / q
    let r := N % q
    let D := c ^ (1 / (κ : ℝ))
    have hD : 0 < D := Real.rpow_pos_of_pos htype.1 _
    have hr : r < q := Nat.mod_lt _ hq
    have hsum : k * q + r = N := by simpa only [k, r, Nat.mul_comm] using Nat.div_add_mod N q
    have hsumR : (k : ℝ) * q + r = N := by exact_mod_cast hsum
    have hN₀ := zero_lt_one.trans_le hN
    have hq₀ : 0 < (q : ℝ) := by exact_mod_cast hq
    have hqD : D * (N : ℝ) ^ (1 / (κ : ℝ)) ≤ q :=
      denominator_lower_bound hκ htype.1.le hN₀.le hgrow
    have hkr : (k : ℝ) ≤ (N : ℝ) / q := (le_div_iff₀ hq₀).mpr (by linarith [Nat.cast_nonneg (α := ℝ) r])
    have hcount_add : (rotationArcCount θ x N len : ℝ) =
        (rotationArcCount θ x (k * q) len : ℝ) +
          (rotationArcCount θ (x + (k * q : ℕ) * θ) r len : ℝ) := by
      simp only [rotationArcCount_eq_rotationSum]
      rw [← hsum, rotationSum_add]
    have hmain :=
      rotationSum_complete_blocks (f := fun z => if z < len then 1 else 0) (μ := len) (B := 3) q
        (fun y => by rw [← rotationArcCount_eq_rotationSum]; exact rotationArcCount_block_abs hq hab hap y len h₀ h₁) k x
    rw [← rotationArcCount_eq_rotationSum] at hmain
    have hlast_nat : rotationArcCount θ (x + (k * q : ℕ) * θ) r len ≤
        rotationArcCount θ (x + (k * q : ℕ) * θ) q len := by
      apply Finset.card_le_card
      apply Finset.filter_subset_filter
      exact Finset.range_mono hr.le
    have hlast := (by exact_mod_cast hlast_nat : (rotationArcCount θ (x + (k * q : ℕ) * θ) r len : ℝ) ≤ _).trans
      (rotationArcCount_block_le hq hab hap (x + (k * q : ℕ) * θ) len h₀)
    have hratio : (N : ℝ) / q ≤ (N : ℝ) ^ (1 - 1 / (κ : ℝ)) / D := by
      have hpos : 0 < D * (N : ℝ) ^ (1 / (κ : ℝ)) := mul_pos hD (Real.rpow_pos_of_pos hN₀ _)
      calc
        (N : ℝ) / q ≤ (N : ℝ) / (D * (N : ℝ) ^ (1 / (κ : ℝ))) :=
          div_le_div₀ hN₀.le le_rfl hpos hqD
        _ = _ := by rw [Real.rpow_sub hN₀, Real.rpow_one]; ring
    have hnonneg : 0 ≤ 1 - 1 / (κ : ℝ) := by
      have hk₁ : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
      linarith [one_div_le_one_div_of_le zero_lt_one hk₁]
    have hp₁ : 1 ≤ (1 + (N : ℝ)) ^ (1 - 1 / (κ : ℝ)) :=
      Real.one_le_rpow (by linarith) hnonneg
    have hp₂ := Real.rpow_le_rpow hN₀.le (by linarith : (N : ℝ) ≤ 1 + N) hnonneg
    have hlinear : (k : ℝ) * q * len + (q : ℝ) * len ≤ 2 * (N : ℝ) * len := by
      have hkq : (k : ℝ) * q ≤ N := by linarith [Nat.cast_nonneg (α := ℝ) r]
      calc
        _ = ((k : ℝ) * q + q) * len := by ring
        _ ≤ ((N : ℝ) + N) * len := mul_le_mul_of_nonneg_right (add_le_add hkq hqN) h₀
        _ = _ := by ring
    have hconstant := (hkr.trans hratio).trans (div_le_div_of_nonneg_right hp₂ hD.le)
    change (rotationArcCount θ x N len : ℝ) ≤
      2 * (N : ℝ) * len + 3 * (1 / D + 1) * (1 + (N : ℝ)) ^ (1 - 1 / (κ : ℝ))
    rw [hcount_add]
    have hcorrection : (k : ℝ) + 1 ≤ (1 / D + 1) * (1 + (N : ℝ)) ^ (1 - 1 / (κ : ℝ)) := by
      calc
        _ ≤ (1 + (N : ℝ)) ^ (1 - 1 / (κ : ℝ)) / D +
            (1 + (N : ℝ)) ^ (1 - 1 / (κ : ℝ)) := add_le_add hconstant hp₁
        _ = _ := by ring
    calc
      _ ≤ ((k : ℝ) * q * len + (q : ℝ) * len) + 3 * ((k : ℝ) + 1) := by
        linarith only [(abs_le.mp hmain).2, hlast]
      _ ≤ _ := by
        rw [mul_assoc (3 : ℝ)]
        exact add_le_add hlinear (mul_le_mul_of_nonneg_left hcorrection (by norm_num))

end Erdos269Proof

end
