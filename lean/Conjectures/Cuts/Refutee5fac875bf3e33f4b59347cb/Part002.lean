import Conjectures.Cuts.Refutee5fac875bf3e33f4b59347cb.Part001

section
open Finset

open scoped BigOperators Classical


def SqAnVote {k : ℕ} (p : Fin k → Prop) : Prop :=
  10 * ∑ i, SqAnInd (¬p i) ≤ (k : ℝ)



noncomputable def SqAnBet (p : Prop) : ℝ := 1/2 + 3/5 * SqAnInd p

theorem SqAnBet_pos (p : Prop) : 0 ≤ SqAnBet p := by
  unfold SqAnBet
  have := SqAnInd_nonneg p
  linarith

theorem SqAnVote_bound {k : ℕ} (p : Fin k → Prop) :
    SqAnInd (SqAnVote p) ≤ ∏ i, SqAnBet (p i) := by
  by_cases hv : SqAnVote p
  · rw [SqAnInd_true hv]
    unfold SqAnVote at hv
    rw [SqAnSum_ind] at hv
    have hc : 10 * (univ.filter fun i => ¬p i).card ≤ k := by exact_mod_cast hv
    let s := univ.filter p
    let t := univ.filter fun i => ¬p i
    have he : s.card + t.card = k := by
      simpa only [s, t, card_univ, Fintype.card_fin] using card_filter_add_card_filter_not
        (s:=univ) p
    have hts : 9*t.card ≤ s.card := by
      change 10*t.card ≤ k at hc
      omega
    have hs : ∏ i ∈ s, SqAnBet (p i) = (11/10:ℝ)^s.card := by
      apply prod_eq_pow_card
      intro i hi
      norm_num [SqAnBet, SqAnInd_true (mem_filter.mp hi).2]
    have ht : ∏ i ∈ t, SqAnBet (p i) = (1/2:ℝ)^t.card := by
      apply prod_eq_pow_card
      intro i hi
      norm_num [SqAnBet, SqAnInd_false (mem_filter.mp hi).2]
    rw [← prod_filter_mul_prod_filter_not univ p, hs, ht]
    calc
      _ ≤ ((11/10:ℝ)^9 * (1/2))^t.card := one_le_pow₀ (by norm_num)
      _ ≤ _ := by
        rw [mul_pow, ← pow_mul]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hts) (by positivity)
  · rw [SqAnInd_false hv]; exact prod_nonneg (fun _ _ => SqAnBet_pos _)

variable {A I Ω : Type*} {k : ℕ}

theorem SqAnVote_retain (s : Finset I) (p : Fin k → I → Prop) (hk : 0 < k)
    (hp : ∀ j, ∑ i ∈ s, SqAnInd (¬ p j i) ≤ s.card / (20:ℝ)) :
    (s.card : ℝ) ≤ 2 * (s.filter fun i => SqAnVote (fun j => p j i)).card := by
  let V (i : I) := SqAnVote (fun j => p j i)
  have he (i : I) : (k : ℝ) * (1 - SqAnInd (V i)) ≤
      10 * ∑ j, SqAnInd (¬p j i) := by
    by_cases h : V i
    · rw [SqAnInd_true h, sub_self, mul_zero]
      exact mul_nonneg (by norm_num) (sum_nonneg (fun _ _ => SqAnInd_nonneg _))
    · rw [SqAnInd_false h, sub_zero, mul_one]
      exact le_of_not_ge h
  have hm := sum_le_sum (s:=s) (fun i _ => he i)
  rw [← mul_sum, ← mul_sum, sum_sub_distrib, SqAnSum_ind, sum_const, nsmul_eq_mul,
    sum_comm] at hm
  have hh := sum_le_sum (s:=univ) (fun j _ => hp j)
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin] at hh
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  change (s.card : ℝ) ≤ 2 * (s.filter V).card
  apply le_of_mul_le_mul_left _ hk'
  linarith

variable [Fintype A] [Nonempty A] [Fintype Ω] [Nonempty Ω]

theorem SqAnVote_tail (p : A → Prop) (hp : SqAnProb p ≤ 4/5) (k : ℕ) :
    SqAnProb (fun x : Fin k → A => SqAnVote (fun j => p (x j))) ≤ (49/50)^k := by
  have hmean : (𝔼 a, SqAnBet (p a)) ≤ 49/50 := by
    unfold SqAnBet
    rw [expect_add_distrib, Fintype.expect_const, ← mul_expect]
    unfold SqAnProb at hp
    linarith
  refine le_trans (expect_le_expect (s:=univ)
    (fun x _ => SqAnVote_bound (fun j : Fin k => p (x j)))) ?_
  rw [SqAnE_iid k (fun a => SqAnBet (p a))]
  exact pow_le_pow_left₀ (expect_nonneg (fun _ _ => SqAnBet_pos _)) hmean _



theorem SqAnVote_sample (p : A → Ω → Prop) (k : ℕ) {u : ℝ}
    (hu : SqAnProb (fun w => 4/5 < SqAnProb (fun a => p a w)) ≤ u) :
    ∃ x : Fin k → A, SqAnProb (fun w => SqAnVote (fun j => p (x j) w)) ≤
      u + (49/50)^k := by
  let b (w : Ω) := 4/5 < SqAnProb (fun a => p a w)
  have hs (w : Ω) :
      (𝔼 x : Fin k → A, SqAnInd (SqAnVote (fun j => p (x j) w))) ≤
        SqAnInd (b w) + (49/50)^k := by
    by_cases h : b w
    · rw [SqAnInd_true h]
      exact (expect_le univ_nonempty (fun _ _ => SqAnInd_le _)).trans
        (le_add_of_nonneg_right (by positivity))
    rw [SqAnInd_false h, zero_add]
    exact SqAnVote_tail _ (le_of_not_gt h) k
  suffices hh : (𝔼 x : Fin k → A, SqAnProb (fun w => SqAnVote (fun j => p (x j) w))) ≤
      u + (49/50)^k by
    obtain ⟨x, _, hx⟩ := exists_le_of_expect_le univ_nonempty hh
    exact ⟨x, hx⟩
  unfold SqAnProb
  rw [expect_comm]
  refine (expect_le_expect (fun w _ => hs w)).trans ?_
  rw [expect_add_distrib, Fintype.expect_const]
  exact add_le_add_left hu _

end


section
open Finset

open scoped BigOperators ComplexConjugate Classical

variable {A Ω : Type*} [Fintype A] [Nonempty A] [Fintype Ω] [Nonempty Ω]


theorem SqAnSecond (Z : A → Ω → ℂ) (hz : ∀ a w, ‖Z a w‖ ≤ 1) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hc : ∀ a b, a ≠ b → ‖𝔼 w, Z a w * conj (Z b w)‖ ≤ ρ) :
    (𝔼 w, ‖𝔼 a, Z a w‖ ^ 2) ≤ 1 / Fintype.card A + ρ := by
  have he (w : Ω) : ‖𝔼 a, Z a w‖^2 = 𝔼 a, 𝔼 b, (Z a w * conj (Z b w)).re := by
    have hh := congrArg Complex.re (SqMdExpectNormSq (fun a => Z a w))
    simpa only [Complex.ofReal_re, Complex.re_expect] using hh
  have hu (a b : A) :
      (𝔼 w, (Z a w * conj (Z b w)).re) ≤ (if b = a then 1 else 0 : ℝ) + ρ := by
    by_cases hab : b = a
    · subst b
      rw [ite_eq_left rfl]
      apply expect_le univ_nonempty
      intro w _
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_conj]
      nlinarith [hz a w, norm_nonneg (Z a w)]
    rw [ite_eq_right hab, zero_add, ← Complex.re_expect]
    exact (Complex.re_le_norm _).trans (hc _ _ (Ne.symm hab))
  simp_rw [he]
  rw [expect_comm]
  apply expect_le univ_nonempty
  intro a _
  rw [expect_comm]
  refine (expect_le_expect (fun b _ => hu a b)).trans ?_
  rw [expect_add_distrib, Fintype.expect_const, Fintype.expect_eq_sum_div_card]
  simp


theorem SqAnBroad (p : A → Ω → Prop) (Z : A → Ω → ℂ)
    (hz : ∀ a w, ‖Z a w‖ ≤ 1)
    (hp : ∀ a w, p a w → (9:ℝ)/10 ≤ (Z a w).re)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hc : ∀ a b, a ≠ b → ‖𝔼 w, Z a w * conj (Z b w)‖ ≤ ρ) :
    SqAnProb (fun w => 4/5 < SqAnProb (fun a => p a w)) ≤
      4 * (1 / Fintype.card A + ρ) := by
  let q (w : Ω) := 4/5 < SqAnProb (fun a => p a w)
  have he (a : A) (w : Ω) : 19/10 * SqAnInd (p a w) - 1 ≤ (Z a w).re := by
    by_cases h : p a w
    · rw [SqAnInd_true h]; linarith [hp a w h]
    rw [SqAnInd_false h]
    linarith [hz a w, Complex.abs_re_le_norm (Z a w), neg_le_abs (Z a w).re]
  have hb (w : Ω) (h : q w) : 1/4 ≤ ‖𝔼 a, Z a w‖^2 := by
    have hh := expect_le_expect (s:=univ) (fun a _ => he a w)
    rw [expect_sub_distrib, ← mul_expect, Fintype.expect_const, ← Complex.re_expect] at hh
    unfold q SqAnProb at h
    have hl : 1/2 ≤ ‖𝔼 a, Z a w‖ := by linarith [Complex.re_le_norm (𝔼 a, Z a w)]
    nlinarith
  have hm := (SqAnProb_markov q (fun w => ‖𝔼 a, Z a w‖^2)
    (fun _ => sq_nonneg _) hb).trans (SqAnSecond Z hz hρ hc)
  change SqAnProb q ≤ _
  linarith

theorem SqAnRoot_near {x : UnitAddCircle} (hx : ‖x‖ ≤ 1/20) :
    (9:ℝ)/10 ≤ (SqMdE x).re := by
  obtain ⟨y,rfl,hy⟩ := SqMdLift x
  have he := SqMdE_dist_upper y
  have ht : ‖SqMdE (y : UnitAddCircle) - 1‖ ≤ 2/5 := by linarith
  have hs := pow_le_pow_left₀ (norm_nonneg _) ht 2
  rw [SqMdSubNorm, SqMdE_norm, norm_one, map_one, mul_one] at hs
  linarith

noncomputable def SqAnMasked (b : Prop) (x : UnitAddCircle) : ℂ :=
  if b then SqMdE x else 0

theorem SqAnMasked_norm (b : Prop) (x : UnitAddCircle) : ‖SqAnMasked b x‖ ≤ 1 := by
  by_cases hb : b <;> simp [SqAnMasked,hb,SqMdE_norm]

theorem SqAnMasked_pair (b : Prop) (x y : UnitAddCircle) :
    SqAnMasked b x * conj (SqAnMasked b y) = SqAnMasked b (x-y) := by
  by_cases hb : b <;> simp [SqAnMasked,hb,SqMdE_sub]

theorem SqAnBroad_phase (p : A → Ω → Prop) (mask : Ω → Prop)
    (f : A → Ω → UnitAddCircle)
    (hp : ∀ a w, p a w → mask w ∧ ‖f a w‖ ≤ 1/20)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hc : ∀ a b, a ≠ b → ‖𝔼 w, SqAnMasked (mask w) (f a w - f b w)‖ ≤ ρ) :
    SqAnProb (fun w => 4/5 < SqAnProb (fun a => p a w)) ≤
      4 * (1 / Fintype.card A + ρ) := by
  apply SqAnBroad p (fun a w => SqAnMasked (mask w) (f a w)) (fun _ _ => SqAnMasked_norm _ _)
    _ hρ
  · intro a b hab
    simp_rw [SqAnMasked_pair]
    exact hc a b hab
  · intro a w h
    rw [SqAnMasked, ite_eq_left (hp _ _ h).1]
    exact SqAnRoot_near (hp _ _ h).2

end





section
open Finset
open scoped BigOperators Classical ComplexConjugate

section

variable {I : Type*} [Fintype I] {b k : ℕ} {y : ℝ} {U : Finset UnitAddCircle}

noncomputable def SqMdBook (s : Fin k → Fin b) :=
  univ.filter fun v : Fin b =>
    SqAnVote (fun j => ‖v.val • SqMdGrid (s j)‖ ≤ 1/20)

lemma SqMdBook_broad (hb : 0 < b) (hu : U.Nonempty) (ht : U ⊆ SqMdRoots b) :
    SqAnProb (fun v : Fin b => 4/5 < SqAnProb (fun z : U => ‖v.val • z.val‖ ≤ 1/20)) ≤
      4 * (1 / (U.card:ℝ) + 0) := by
  have : NeZero b := ⟨hb.ne'⟩
  have : Nonempty U := hu.to_subtype
  rw [← Fintype.card_coe]
  refine SqAnBroad (A := U) (Ω := Fin b) (fun z v => ‖v.val • z.val‖ ≤ 1/20) (fun z v => SqMdE (v.val • z.val))
    (fun _ _ => (SqMdE_norm _).le) (fun _ _ hv => SqAnRoot_near hv) (ρ := 0) le_rfl ?_
  intro z w hzw
  have hv (t : U) : b • t.val = 0 := (SqMdRoots_mem hb).mp (ht t.property)
  have he := SqMdDir_zero hb (sub_ne_zero.mpr (show z.val ≠ w.val from
    fun h => hzw (Subtype.ext h))) (by rw [smul_sub, hv, hv, sub_self])
  simp_rw [← SqMdE_sub, ← smul_sub]
  change ‖SqMdDir b (z.val - w.val)‖ ≤ 0
  rw [he, norm_zero]



theorem SqMdBook_small (hb : 0 < b) (hu : U.Nonempty) (ht : U ⊆ SqMdRoots b)
    (hk : (49/50:ℝ)^k ≤ 1/b) :
    ∃ s : Fin k → Fin b, (∀ j, SqMdGrid (s j) ∈ U) ∧
      ((SqMdBook s).card:ℝ) ≤ 5*b/U.card := by
  have : NeZero b := ⟨hb.ne'⟩
  have : Nonempty U := hu.to_subtype
  obtain ⟨x,hx⟩ := SqAnVote_sample (fun z : U => fun v : Fin b => ‖v.val • z.val‖ ≤ 1/20) k
    (SqMdBook_broad hb hu ht)
  choose s hs using fun j => SqMdGrid_exists hb ((SqMdRoots_mem hb).mp (ht (x j).property))
  refine ⟨s,fun j => (hs j).symm ▸ (x j).property,?_⟩
  have he : SqAnProb (fun v : Fin b =>
      SqAnVote (fun j => ‖v.val • (x j).val‖ ≤ 1/20)) =
      (SqMdBook s).card / (b:ℝ) := by
    rw [SqAnProb_card, Fintype.card_fin]
    simp only [SqMdBook, hs]
  rw [he] at hx
  have hp : (0:ℝ) < U.card := by exact_mod_cast hu.card_pos
  have hc : (U.card:ℝ) ≤ b := by exact_mod_cast (card_le_card ht).trans (SqMdRoots_card hb).le
  have hg := hk.trans (one_div_le_one_div_of_le hp hc)
  have hdiv : ((SqMdBook s).card:ℝ) / b ≤ 5 / U.card :=
    hx.trans ((add_le_add le_rfl hg).trans (le_of_eq (by ring)))
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  exact ((div_le_iff₀ hb').mp hdiv).trans (le_of_eq (by ring))

lemma SqMdVote_exception (s : Fin k → Fin b) (v : Fin b) :
    (k:ℝ) * SqAnInd (v ∉ SqMdBook s) ≤
      4000 * ∑ j, ‖v.val • SqMdGrid (s j)‖^2 := by
  by_cases hv : v ∉ SqMdBook s
  · rw [SqAnInd_true hv, mul_one]
    simp only [SqMdBook, mem_filter, mem_univ, true_and, SqAnVote] at hv
    have hh (u : UnitAddCircle) : SqAnInd (¬‖u‖ ≤ 1/20) ≤ 400 * ‖u‖^2 := by
      by_cases hw : ‖u‖ ≤ 1/20
      · rw [SqAnInd_false (not_not.mpr hw)]
        positivity
      rw [SqAnInd_true hw]
      nlinarith [lt_of_not_ge hw]
    have he := sum_le_sum (s := univ) (fun j _ => hh (v.val • SqMdGrid (s j)))
    rw [← mul_sum] at he
    linarith [lt_of_not_ge hv]
  · rw [SqAnInd_false hv, mul_zero]
    positivity

lemma SqMdBook_cost (hk : 0 < k) {s : Fin k → Fin b} {h : I → Fin b}
    (he : ∀ j, SqMdOrbit h (SqMdGrid (s j)) ≤ y) :
    (SqMdCost (SqMdBook s) h : ℝ) ≤ 4000*y := by
  have hh := sum_le_sum (s := univ) (fun i _ => SqMdVote_exception s (h i))
  rw [← mul_sum, SqAnSum_ind, ← mul_sum, sum_comm] at hh
  have hs := sum_le_sum (s := univ) (fun j _ => he j)
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin] at hs
  unfold SqMdOrbit at hs
  unfold SqMdCost
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < k by exact_mod_cast hk)
  linarith

end
end




section
open Finset
open scoped BigOperators Classical

section

variable {I A : Type*} [Fintype I] [Fintype A] {b k e N r M : ℕ} {x y : ℝ}

theorem SqMdBook_vector (hb : 0 < b) (hk : 0 < k) (ht : (49/50:ℝ)^k ≤ 1/b)
    (hn : 0 < N) (he : 4000*y ≤ e) {h : I → Fin b}
    (hu : N ≤ (SqMdSpectrum h y).card) :
    ∃ s : Fin k → Fin b, ((SqMdBook s).card:ℝ) + 1 ≤ 6*b/N ∧
      SqMdCost (SqMdBook s) h ≤ e := by
  let U := SqMdSpectrum h y
  obtain ⟨s,hs,hh⟩ := SqMdBook_small hb (card_pos.mp (hn.trans_le hu))
    (filter_subset _ _) ht
  have hc := SqMdBook_cost hk (h := h) (s := s)
    (fun j => ((SqMdSpectrum_mem hb).mp (hs j)).2)
  refine ⟨s,?_,by exact_mod_cast hc.trans he⟩
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have hu' : (N:ℝ) ≤ U.card := by exact_mod_cast hu
  have hb' : (N:ℝ) ≤ b := by exact_mod_cast hu.trans (SqMdSpectrum_card hb)
  refine (add_le_add (hh.trans (div_le_div_of_nonneg_left (by positivity) hn' hu'))
    ((one_le_div hn').mpr hb')).trans ?_
  exact le_of_eq (by ring)

variable [DecidableEq I]

theorem SqMdBook_vectors (hb : 0 < b) (hk : 0 < k) (ht : (49/50:ℝ)^k ≤ 1/b)
    (hn : 0 < N) (he : 4000*y ≤ e) (T : Finset (I → Fin b))
    (hu : ∀ h ∈ T, N ≤ (SqMdSpectrum h y).card) :
    (T.card : ℝ) ≤ (b:ℝ)^(k+e) * (6*b/N)^Fintype.card I := by
  let A (s : Fin k → Fin b) := T.filter fun h =>
    ((SqMdBook s).card:ℝ) + 1 ≤ 6*b/N ∧ SqMdCost (SqMdBook s) h ≤ e
  have hi : T ⊆ univ.biUnion A := by
    intro h hh
    obtain ⟨s,hs⟩ := SqMdBook_vector hb hk ht hn he (hu h hh)
    exact mem_biUnion.mpr ⟨s,mem_univ _,mem_filter.mpr ⟨hh,hs⟩⟩
  have ha (s : Fin k → Fin b) :
      ((A s).card:ℝ) ≤ (b:ℝ)^e * (6*b/N)^Fintype.card I := by
    by_cases hz : (A s).Nonempty
    · obtain ⟨h,hh⟩ := hz
      refine (SqMdCost_card hb (SqMdBook s) (A s) (L := e)
        (fun g hg => (mem_filter.mp hg).2.2)).trans ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (mem_filter.mp hh).2.1 _)
        (by positivity)
    rw [not_nonempty_iff_eq_empty.mp hz, card_empty, Nat.cast_zero]
    positivity
  have hc := (card_le_card hi).trans (card_biUnion_le)
  have hc' : (T.card:ℝ) ≤ ∑ s, ((A s).card:ℝ) := by exact_mod_cast hc
  refine hc'.trans ((sum_le_sum (s := univ) (fun s _ => ha s)).trans ?_)
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, Nat.cast_pow, pow_add, mul_assoc]



def SqMdDominates (F : (I → Fin b) → A → Fin b) : Prop :=
  ∀ h z, SqMdOrbit h z ≤ SqMdOrbit (F h) z

omit [DecidableEq I] in
lemma SqMdDominates_left (g : A → Fin b) :
    SqMdDominates (fun h : I → Fin b => Sum.elim g h) := by
  intro h z
  rw [SqMdOrbit, SqMdOrbit, Fintype.sum_sum_type]
  simp only [Sum.elim_inr, Sum.elim_inl]
  exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)

omit [DecidableEq I] in
lemma SqMdDominates_id (I : Type*) [Fintype I] (b : ℕ) :
    SqMdDominates (id : (I → Fin b) → I → Fin b) := fun _ _ => le_rfl

theorem SqMdAngular_count (hb : 0 < b) (hk : 0 < k) (ht : (49/50:ℝ)^k ≤ 1/b)
    (hr : 0 < r) (hm : 0 < M) (hx : 0 ≤ x) (hy : ((3*r:ℕ):ℝ)^2*x ≤ y)
    (he : 4000*y ≤ e) {F : (I → Fin b) → A → Fin b} (hf : SqMdDominates F)
    (T : Finset (I → Fin b))
    (hu : ∀ h ∈ T, y < (SqMdWeight (F h) : ℝ)/32 ∧
      SqMdOrbit (F h) (SqMdRoot b) ≤ x ∧ M ≤ (SqMdSpectrum (F h) x).card) :
    (T.card : ℝ) ≤ (b:ℝ)^(k+e) * (6*b/((r:ℝ)*M))^Fintype.card I := by
  rw [← Nat.cast_mul]
  refine SqMdBook_vectors hb hk ht (Nat.mul_pos hr hm) he T (fun h hh => ?_)
  obtain ⟨hw,hd,hm'⟩ := hu h hh
  refine ((Nat.mul_le_mul_left r hm').trans (SqMdSpectrum_growth hb hx hr hy hw hd)).trans
    (card_le_card ?_)
  intro z hz
  obtain ⟨hz₁,hz₂⟩ := (SqMdSpectrum_mem hb).mp hz
  exact (SqMdSpectrum_mem hb).mpr ⟨hz₁,(hf h z).trans hz₂⟩

end
end





section
open Finset
open scoped BigOperators Classical

section

variable {I A Ω J : Type*} [Fintype I] [Fintype A] [Fintype Ω] [Fintype J]
  [DecidableEq I] [DecidableEq A] [DecidableEq J] [Nonempty Ω]
  {b k e r M i j : ℕ} {x y δ : ℝ} {ξ : Ω → ℤ}

lemma SqMdPower_loss (hb : 0 < b) (hm : 0 < M) (hj : i ≤ j+1) {u : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ 1) (ha : u ≤ 2*M/b) :
    u^j ≤ b * (2*(M:ℝ)/b)^i := by
  let v : ℝ := min 1 (2*(M:ℝ)/b)
  have hv : u ≤ v := le_min hu' ha
  have hn : (0:ℝ) < b := by exact_mod_cast hb
  have hw : 1 ≤ (b:ℝ)*v := by
    rw [show v = _ from rfl, mul_min_of_nonneg _ _ hn.le, le_min_iff,
      mul_one, mul_div_cancel₀ _ hn.ne']
    constructor
    · exact_mod_cast hb
    · exact_mod_cast (show 1 ≤ 2*M by omega)
  calc
    _ ≤ v^j := pow_le_pow_left₀ hu hv _
    _ ≤ (b:ℝ)*v^(j+1) := by
      rw [pow_succ, mul_left_comm, mul_comm]
      exact le_mul_of_one_le_left (pow_nonneg (hu.trans hv) _) hw
    _ ≤ b*v^i := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (hu.trans hv) (min_le_left _ _) hj) hn.le
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hu.trans hv) (min_le_right _ _) _) hn.le

noncomputable def SqMdStructured (F : (I → Fin b) → A → Fin b) (x y : ℝ) :=
  univ.filter fun h => y < (SqMdWeight (F h):ℝ)/32 ∧ SqMdOrbit (F h) (SqMdRoot b) ≤ x

noncomputable def SqMdStructuredErr (i b k e r : ℕ) :=
  (b:ℝ)^(k+e+2) * (12/(r:ℝ))^i

omit [DecidableEq A] in
lemma SqMdRowAvg_le (hb : 0 < b) (hδ : 0 ≤ δ) (h : A → Fin b) :
    SqMdRowAvg h δ ≤ 1 := by
  have : NeZero b := ⟨hb.ne'⟩
  exact expect_le univ_nonempty fun s _ => Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg (by positivity) (SqMdOrbit_nonneg _ _)))

lemma SqMdKernel_spectrum (hb : 0 < b) (hm : 0 < M) (hs : SqMdSparse ξ δ)
    (hj : i ≤ Fintype.card J + 1) (X : J → A → ℤ) (h : A → Fin b)
    (hx : (SqMdSpectrum h x).card = M) (hg : Real.exp (-(8*δ*x)) ≤ 1 / b) :
    SqAnProb (fun w => SqMdKernel (SqMdRows ξ X w) h) ≤
      b * (2*(M:ℝ)/b)^i := by
  refine (SqMdKernel_prob hb hs X h).trans (SqMdPower_loss hb hm hj
    (expect_nonneg fun _ _ => (Real.exp_pos _).le) (SqMdRowAvg_le hb hs.1 h) ?_)
  refine (SqMdRowAvg_dense hb hs.1 h x).trans ?_
  rw [hx]
  refine (add_le_add le_rfl hg).trans ?_
  rw [← add_div]
  have hM : (1:ℝ) ≤ M := by exact_mod_cast hm
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

variable {F : (I → Fin b) → A → Fin b}

theorem SqMdStructured_slice (hb : 0 < b) (hk : 0 < k) (ht : (49/50:ℝ)^k ≤ 1/b)
    (hr : 0 < r) (hm : 0 < M) (hx : 0 ≤ x) (hy : ((3*r:ℕ):ℝ)^2*x ≤ y)
    (he : 4000*y ≤ e) (hf : SqMdDominates F) (hs : SqMdSparse ξ δ)
    (hj : Fintype.card I ≤ Fintype.card J + 1)
    (X : J → A → ℤ) (hg : Real.exp (-(8*δ*x)) ≤ 1 / b)
    (T : Finset (I → Fin b)) (hu : ∀ h ∈ T, h ∈ SqMdStructured F x y ∧
      (SqMdSpectrum (F h) x).card = M) :
    (∑ h ∈ T, SqAnProb (fun w => SqMdKernel (SqMdRows ξ X w) (F h))) ≤
      (b:ℝ)^(k+e+1) * (12/(r:ℝ))^Fintype.card I := by
  have hc := SqMdAngular_count hb hk ht hr hm hx hy he hf T (fun h hh =>
    ⟨(mem_filter.mp (hu h hh).1).2.1,(mem_filter.mp (hu h hh).1).2.2,(hu h hh).2.ge⟩)
  refine (sum_le_sum (s := T) (fun h hh =>
    SqMdKernel_spectrum hb hm hs hj X (F h) (hu h hh).2 hg)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
  rw [mul_mul_mul_comm, ← mul_pow, pow_succ]
  have hid : (6*(b:ℝ)/(r*M)) * (2*(M:ℝ)/b) = 12/r := by
    field_simp
    ring
  rw [hid]

theorem SqMdStructured_count (hb : 0 < b) (hk : 0 < k) (ht : (49/50:ℝ)^k ≤ 1/b)
    (hr : 0 < r) (hx : 0 ≤ x) (hy : ((3*r:ℕ):ℝ)^2*x ≤ y)
    (he : 4000*y ≤ e) (hf : SqMdDominates F) (hs : SqMdSparse ξ δ)
    (hj : Fintype.card I ≤ Fintype.card J + 1)
    (X : J → A → ℤ) (hg : Real.exp (-(8*δ*x)) ≤ 1 / b) :
    (∑ h ∈ SqMdStructured F x y, SqAnProb (fun w => SqMdKernel (SqMdRows ξ X w) (F h))) ≤
      SqMdStructuredErr (Fintype.card I) b k e r := by
  let T := SqMdStructured F x y
  let f (h : I → Fin b) := SqAnProb (fun w => SqMdKernel (SqMdRows ξ X w) (F h))
  let m (h : I → Fin b) := (SqMdSpectrum (F h) x).card
  have hu (h : I → Fin b) (_ : h ∈ T) : m h ∈ Icc 1 b :=
    mem_Icc.mpr ⟨card_pos.mpr ⟨0,(SqMdSpectrum_symm hb hx).1⟩,SqMdSpectrum_card hb⟩
  have hh (M : ℕ) (hM : M ∈ Icc 1 b) :
      (∑ h ∈ T with m h = M, f h) ≤ (b:ℝ)^(k+e+1) * (12/(r:ℝ))^Fintype.card I :=
    SqMdStructured_slice hb hk ht hr (mem_Icc.mp hM).1 hx hy he hf hs hj X hg _
      (fun _ hh => mem_filter.mp hh)
  change (∑ h ∈ T, f h) ≤ _
  rw [← sum_fiberwise_of_maps_to hu]
  refine (sum_le_sum hh).trans ?_
  rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, SqMdStructuredErr,
    show k+e+2 = k+e+1+1 by omega, pow_succ _ (k+e+1)]
  exact le_of_eq (by ring)

end
end




section
open Finset
open scoped BigOperators Classical

section

variable {I A Ω J : Type*} [Fintype I] [Fintype A] [Fintype Ω] [Fintype J]
  [DecidableEq I] [DecidableEq A] [DecidableEq J] [Nonempty Ω]
  {b k e r L C : ℕ} {x y δ τ : ℝ} {ξ : Ω → ℤ}



structure SqMdRates (C k e r L : ℕ) (δ τ x y : ℝ) : Prop where
  sample : 0 < k
  tail : (49/50:ℝ)^k ≤ 1 / C
  growth : 0 < r
  nonneg : 0 ≤ x
  radius : ((3*r:ℕ):ℝ)^2*x ≤ y
  exceptions : 4000*y ≤ e
  weight : 32*y ≤ L
  sparse : 32*τ*(1+8*δ*L) ≤ 8*δ
  fourier : Real.exp (-(8*δ*x)) ≤ 1 / C

def SqMdFailsAt (F : Fin b → (I → Fin b) → A → Fin b) (x : ℝ)
    (R : J → A → ℤ) : Prop :=
  ∃ i h, 0 < SqMdWeight (F i h) ∧ SqMdKernel R (F i h) ∧
    SqMdOrbit (F i h) (SqMdRoot b) ≤ x

def SqMdFails (F : ∀ b : ℕ, Fin b → (I → Fin b) → A → Fin b) (C : ℕ) (x : ℝ)
    (R : J → A → ℤ) : Prop :=
  ∃ b ∈ Icc 1 C, SqMdFailsAt (F b) x R

noncomputable def SqMdOneErr (i a j C k e r : ℕ) (τ : ℝ) :=
  SqMdThinErr a j C τ + C * SqMdStructuredErr i C k e r

noncomputable def SqMdMatrixErr (i a j C k e r : ℕ) (τ : ℝ) :=
  C * SqMdOneErr i a j C k e r τ

theorem SqMdFailsAt_prob (hb : 0 < b) (hc : b ≤ C) (hp : SqMdRates C k e r L δ τ x y)
    {F : Fin b → (I → Fin b) → A → Fin b} (hf : ∀ i, SqMdDominates (F i))
    (hs : SqMdSparse ξ δ) (hj : Fintype.card I ≤ Fintype.card J + 1)
    (X : J → A → ℤ) :
    SqAnProb (fun w => SqMdFailsAt F x (SqMdRows ξ X w)) ≤
      SqMdOneErr (Fintype.card I) (Fintype.card A) (Fintype.card J) C k e r τ := by
  let P (w : J → A → Ω) :=
    ∃ h ∈ SqMdThin A b L, SqMdKernel (SqMdRows ξ X w) h
  let Q (i : Fin b) (w : J → A → Ω) :=
    ∃ h ∈ SqMdStructured (F i) x y, SqMdKernel (SqMdRows ξ X w) (F i h)
  have he (w : J → A → Ω) (h : SqMdFailsAt F x (SqMdRows ξ X w)) :
      P w ∨ ∃ i, Q i w := by
    obtain ⟨i,u,hw,hh,hd⟩ := h
    by_cases hm : SqMdWeight (F i u) ≤ L
    · exact Or.inl ⟨F i u,mem_filter.mpr ⟨mem_univ _,hw,hm⟩,hh⟩
    have hu : (L:ℝ) < SqMdWeight (F i u) := by exact_mod_cast lt_of_not_ge hm
    exact Or.inr ⟨i,u,mem_filter.mpr ⟨mem_univ _,by linarith [hp.weight],hd⟩,hh⟩
  have ht := one_div_le_one_div_of_le (show 0 < (b:ℝ) by exact_mod_cast hb)
    (show (b:ℝ) ≤ C by exact_mod_cast hc)
  have hm (i : Fin b) : SqAnProb (Q i) ≤ SqMdStructuredErr (Fintype.card I) b k e r :=
    (SqAnProb_union _ _).trans (SqMdStructured_count hb hp.sample (hp.tail.trans ht) hp.growth
      hp.nonneg hp.radius hp.exceptions (hf i) hs hj X (hp.fourier.trans ht))
  have hg : SqAnProb (fun w => P w ∨ ∃ i, Q i w) ≤
      SqAnProb P + SqAnProb (fun w => ∃ i, Q i w) := by
    unfold SqAnProb
    rw [← expect_add_distrib]
    exact expect_le_expect fun _ _ => SqAnInd_or _ _
  refine (SqAnProb_mono he).trans (hg.trans
    ((add_le_add (SqMdThin_prob hb hs X hp.sparse) (SqAnProb_union_le Q hm)).trans ?_))
  rw [Fintype.card_fin]
  unfold SqMdOneErr SqMdThinErr SqMdStructuredErr
  gcongr



theorem SqMdFails_prob (hp : SqMdRates C k e r L δ τ x y)
    {F : ∀ b : ℕ, Fin b → (I → Fin b) → A → Fin b}
    (hf : ∀ b, 0 < b → b ≤ C → ∀ i, SqMdDominates (F b i))
    (hs : SqMdSparse ξ δ) (hj : Fintype.card I ≤ Fintype.card J + 1)
    (X : J → A → ℤ) :
    SqAnProb (fun w => SqMdFails F C x (SqMdRows ξ X w)) ≤
      SqMdMatrixErr (Fintype.card I) (Fintype.card A) (Fintype.card J) C k e r τ := by
  let P (b : ℕ) (w : J → A → Ω) := SqMdFailsAt (F b) x (SqMdRows ξ X w)
  have hu (b : ℕ) (hb : b ∈ Icc 1 C) : SqAnProb (P b) ≤
      SqMdOneErr (Fintype.card I) (Fintype.card A) (Fintype.card J) C k e r τ :=
    SqMdFailsAt_prob (mem_Icc.mp hb).1 (mem_Icc.mp hb).2 hp
      (hf b (mem_Icc.mp hb).1 (mem_Icc.mp hb).2) hs hj X
  refine (SqAnProb_union (Icc 1 C) P).trans ((sum_le_sum hu).trans ?_)
  rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, SqMdMatrixErr]



theorem SqMdFails_choose (hp : SqMdRates C k e r L δ τ x y)
    {F : ∀ b : ℕ, Fin b → (I → Fin b) → A → Fin b}
    (hf : ∀ b, 0 < b → b ≤ C → ∀ i, SqMdDominates (F b i))
    (hs : SqMdSparse ξ δ) (hj : Fintype.card I ≤ Fintype.card J + 1)
    (X : J → A → ℤ) {P : (J → A → Ω) → Prop}
    (hP : SqMdMatrixErr (Fintype.card I) (Fintype.card A) (Fintype.card J) C k e r τ <
      SqAnProb P) :
    ∃ w, P w ∧ ¬ SqMdFails F C x (SqMdRows ξ X w) := by
  by_contra! h
  exact hP.not_ge ((SqAnProb_mono h).trans (SqMdFails_prob hp hf hs hj X))

end
end





section
open Finset Matrix
open scoped BigOperators Classical

section

variable {m b C L : ℕ} {x : UnitAddCircle}

noncomputable def SqMdChar (hx : m • x = 0) : ZMod m →+ UnitAddCircle :=
  ZMod.lift m ⟨{ toFun := fun n : ℤ => n • x
                 map_zero' := zero_smul _ _
                 map_add' := fun a b => add_smul a b x }, by
    change (m:ℤ) • x = 0
    rwa [natCast_zsmul]⟩

lemma SqMdChar_cast (hx : m • x = 0) (n : ℤ) :
    SqMdChar hx n = n • x := ZMod.lift_coe _ _ _

lemma SqMdProjection_cast (φ : ZMod m →+ UnitAddCircle) (n : ℤ) :
    φ n = n • φ 1 := by rw [← map_zsmul, zsmul_eq_mul, mul_one]

lemma SqMdProjection_kill (φ : ZMod m →+ UnitAddCircle) : m • φ 1 = 0 := by
  rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]

variable {I : Type*} [Fintype I] {u v : I → ℤ} {γ : ℝ}

lemma SqMdChar_dot (hx : m • x = 0) (u z : I → ℤ) :
    SqMdChar hx (SqTwEval m u z) = ∑ i, z i • u i • x := by
  rw [SqTwEval_apply, SqMdChar_cast, dotProduct, sum_smul]
  simp_rw [mul_smul]

theorem SqMdPrimitive_ne (hm : 0 < m) (hp : SqTwPrimitive m u)
    (hx : m • x = 0) (hn : x ≠ 0) : ∃ i, u i • x ≠ 0 := by
  obtain ⟨z,hz⟩ := SqTwEval_surjective hm hp ((1:ℤ) : ZMod m)
  have he := SqMdChar_dot hx u z
  rw [hz, SqMdChar_cast, one_smul] at he
  by_contra! h
  exact hn (he.trans (sum_eq_zero fun i _ => by rw [h, smul_zero]))

variable [DecidableEq I] {A : Matrix I I ℤ}

theorem SqMdProjection_factor (hu : SqTwLocal A m L u) (hv : SqTwKills A m v)
    (hx : m • x = 0) (hb : 0 < b) (hc : b ≤ L) (hk : b • x = 0) :
    ∃ z : UnitAddCircle, m • z = 0 ∧ b • z = 0 ∧ ∀ i, u i • z = v i • x := by
  let f := SqTwProjection hu.kills
  let g := (SqMdChar hx).comp (SqTwProjection hv)
  have hf : Function.Surjective f := SqTwProjection_surjective hu.kills hu.pos hu.primitive
  have hg (w : SqTwQuot A) : b • g w = 0 := by
    obtain ⟨n,hn⟩ := ZMod.intCast_surjective (SqTwProjection hv w)
    rw [show g w = SqMdChar hx (SqTwProjection hv w) from rfl, ← hn, SqMdChar_cast,
      smul_comm, hk, smul_zero]
  obtain ⟨φ,hφ,_⟩ := SqTwFactor f hf g hg (SqTwLocal_kernel hu b hb hc)
  refine ⟨φ 1,SqMdProjection_kill φ,?_,fun i => ?_⟩
  · obtain ⟨w, hw⟩ := hf 1
    rw [← hw, ← AddMonoidHom.comp_apply, hφ]
    exact hg w
  · have hh := DFunLike.congr_fun hφ (Submodule.Quotient.mk (Pi.single i (1:ℤ)))
    change φ (SqTwEval m u (Pi.single i 1)) = SqMdChar hx (SqTwEval m v (Pi.single i 1)) at hh
    rw [SqTwEval_apply, SqTwEval_apply, single_dotProduct, single_dotProduct,
      one_mul, one_mul, SqMdChar_cast, SqMdProjection_cast] at hh
    exact hh




theorem SqMdSpread_projection (hu : SqTwLocal A m L u) (hv : SqTwKills A m v)
    (hp : SqTwPrimitive m v) (hc : C ≤ L) (hs : SqMdSpread u m C γ) :
    SqMdSpread v m C γ := by
  rintro x hn hx ⟨b,hb,hc',hk⟩
  obtain ⟨z,hz,hk',he⟩ := SqMdProjection_factor hu hv hx hb (hc'.trans hc) hk
  obtain ⟨i,hi⟩ := SqMdPrimitive_ne hu.pos hp hx hn
  have hn' : z ≠ 0 := by
    intro h
    apply hi
    rw [← he i, h, smul_zero]
  simpa only [he] using hs z hn' hz ⟨b,hb,hc',hk'⟩

end
end





section
open Finset Matrix
open scoped BigOperators Classical

section

variable {b m C : ℕ} {u : UnitAddCircle} {x γ : ℝ}

lemma SqMdGrid_mul (i : Fin b) (a : ℤ) : ∃ j : Fin b, SqMdGrid j = a • SqMdGrid i := by
  have hb : 0 < b := Nat.zero_le _ |>.trans_lt i.isLt
  apply SqMdGrid_exists hb
  rw [smul_comm, SqMdGrid, smul_comm b, SqMdRoot_kill hb, smul_zero, smul_zero]

noncomputable def SqMdResidueCode (i : Fin b) (a : ℤ) := (SqMdGrid_mul i a).choose

lemma SqMdResidueCode_eq (i : Fin b) (a : ℤ) :
    SqMdGrid (SqMdResidueCode i a) = a • SqMdGrid i :=
  (SqMdGrid_mul i a).choose_spec

variable {A B I J : Type*} [Fintype A] [Fintype B] [Fintype I] [Fintype J]


noncomputable def SqMdBaseFamily (I : Type*) (v : B → ℤ)
    (b : ℕ) (i : Fin b) (h : I → Fin b) : B ⊕ I → Fin b :=
  Sum.elim (fun a => SqMdResidueCode i (v a)) h

lemma SqMdBaseFamily_dom (I : Type*) [Fintype I] (v : B → ℤ) (b : ℕ) (i : Fin b) :
    SqMdDominates (SqMdBaseFamily I v b i) := SqMdDominates_left _

omit [Fintype B] [Fintype I] in
lemma SqMdBaseFamily_eq (v : B → ℤ) (w : I → ℤ) (i : Fin b) (a : B ⊕ I) :
    SqMdGrid (SqMdBaseFamily I v b i (fun j => SqMdResidueCode i (w j)) a) =
      Sum.elim v w a • SqMdGrid i := by
  cases a <;> exact SqMdResidueCode_eq _ _

omit [Fintype J] in
lemma SqMdKernel_lift (hb : 0 < b) (hx : m • u = 0)
    {R : J → A → ℤ} {ρ : A → ℤ} {h : A → Fin b}
    (hr : ∀ j, (m:ℤ) ∣ R j ⬝ᵥ ρ) (he : ∀ a, SqMdGrid (h a) = ρ a • u) :
    SqMdKernel R h := by
  intro j
  have hz : (SqMdDot h (R j)) • SqMdRoot b = (R j ⬝ᵥ ρ) • u := by
    rw [SqMdDot, sum_smul, dotProduct, sum_smul]
    apply sum_congr rfl
    intro a _
    rw [mul_smul, natCast_zsmul, mul_smul]
    exact congrArg (fun z : UnitAddCircle => R j a • z) (he a)
  have he' : (R j ⬝ᵥ ρ) • u = 0 := by
    obtain ⟨k,hk⟩ := hr j
    rw [hk, mul_comm, mul_smul, natCast_zsmul, hx, smul_zero]
  have hd := addOrderOf_dvd_iff_zsmul_eq_zero.mpr (hz.trans he')
  rwa [SqMdRoot_order hb] at hd

lemma SqMdWeight_lift (hm : 0 < m) (hx : m • u = 0) (hn : u ≠ 0)
    {ρ : A → ℤ} {h : A → Fin b} (hp : SqTwPrimitive m ρ)
    (he : ∀ a, SqMdGrid (h a) = ρ a • u) : 0 < SqMdWeight h := by
  obtain ⟨i,hi⟩ := SqMdPrimitive_ne hm hp hx hn
  refine card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,fun hv => hi ?_⟩⟩
  rw [← he, SqMdGrid, hv, zero_smul]

omit [Fintype J] in
theorem SqMdBase_energy {R : J → B ⊕ I → ℤ} {v : B → ℤ} {w : I → ℤ}
    (hm : 0 < m) (hp : SqTwPrimitive m v)
    (hr : ∀ j, (m:ℤ) ∣ R j ⬝ᵥ Sum.elim v w)
    (hs : ¬ SqMdFails (SqMdBaseFamily I v) C x R)
    (hx : m • u = 0) (hn : u ≠ 0) (hb : 0 < b) (hc : b ≤ C) (hk : b • u = 0) :
    x < ∑ a, ‖Sum.elim v w a • u‖^2 := by
  obtain ⟨i,rfl⟩ := SqMdGrid_exists hb hk
  let h := fun j => SqMdResidueCode i (w j)
  let H := SqMdBaseFamily I v b i h
  have he (a : B ⊕ I) : SqMdGrid (H a) = Sum.elim v w a • SqMdGrid i :=
    SqMdBaseFamily_eq v w i a
  have hw := SqMdWeight_lift hm hx hn (SqTwPrimitive_left hp w) he
  have hh := SqMdKernel_lift hb hx hr he
  by_contra! hle
  apply hs
  refine ⟨b,mem_Icc.mpr ⟨hb,hc⟩,i,h,hw,hh,?_⟩
  change (∑ a, ‖SqMdGrid (H a)‖^2) ≤ x
  simpa only [he] using hle

omit [Fintype J] in


theorem SqMdBase_spread [Nonempty A] {R : J → B ⊕ I → ℤ} {v : B → ℤ} {w : I → ℤ}
    (hm : 0 < m) (hp : SqTwPrimitive m v)
    (hr : ∀ j, (m:ℤ) ∣ R j ⬝ᵥ Sum.elim v w)
    (hs : ¬ SqMdFails (SqMdBaseFamily I v) C x R)
    (f : B ⊕ I ↪ A) (ρ : A → ℤ) (he : ∀ a, ρ (f a) = Sum.elim v w a)
    (hg : γ * Fintype.card A ≤ x) : SqMdSpread ρ m C γ := by
  rintro z hn hz ⟨b,hb,hc,hk⟩
  have hd := SqMdBase_energy hm hp hr hs hz hn hb hc hk
  rw [Fintype.expect_eq_sum_div_card]
  apply (le_div_iff₀ (show (0:ℝ) < Fintype.card A by positivity)).mpr
  refine (hg.trans hd.le).trans ?_
  have hi := sum_le_sum_of_subset_of_nonneg (subset_univ (univ.image f))
    (f := fun a => ‖ρ a • z‖^2) (fun _ _ _ => sq_nonneg _)
  rw [sum_image f.injective.injOn] at hi
  simpa only [he] using hi

end
end




section
open Finset Matrix
open scoped BigOperators Classical

section

variable {B I K Ω : Type*} [Fintype B] [Fintype I] [Fintype K] [Fintype Ω]
  [DecidableEq B] [DecidableEq I] [DecidableEq K] [Nonempty Ω]
  {m C L H k e r : ℕ} {x y δ τ γ : ℝ} {ξ : Ω → ℤ}
  {A : Matrix B B ℤ} {v : B → ℤ}

def SqMdLeft (R : I → B ⊕ I → ℤ) := Matrix.of fun i j => R i (Sum.inl j)

def SqMdRight (R : I → B ⊕ I → ℤ) := Matrix.of fun i j => R i (Sum.inr j)

def SqMdTowerMatrix (A : Matrix B B ℤ) (R : I → B ⊕ I → ℤ)
    (G : Matrix K (B ⊕ I) ℤ) (U V : Matrix K K ℤ) :=
  SqTwAdjoin (SqTwAdjoin (SqTwAdjoin A (SqMdLeft R) (SqMdRight R)) (-G) 1)
    (Matrix.of fun i => Sum.elim (fun _ => 0) (U i)) V

def SqMdTowerEval (v : B → ℤ) (w : I → ℤ) (G : Matrix K (B ⊕ I) ℤ) (z : K → ℤ) :=
  Sum.elim (Sum.elim (Sum.elim v w) (G *ᵥ Sum.elim v w)) z

omit [DecidableEq B] [DecidableEq I] in
lemma SqMdLeftRight {R : I → B ⊕ I → ℤ} {w : I → ℤ}
    (h : SqTwKills (SqTwAdjoin A (SqMdLeft R) (SqMdRight R)) m (Sum.elim v w))
    (i : I) : (m:ℤ) ∣ R i ⬝ᵥ Sum.elim v w := by
  have hh : (SqTwAdjoin A (SqMdLeft R) (SqMdRight R)) (Sum.inr i) = R i := by
    funext j
    cases j <;> rfl
  rw [← hh]
  exact h (Sum.inr i)

theorem SqMdTower_spread [Nonempty B] (hA : SqTwLocal A m H v) (hc : C ≤ H)
    {R : I → B ⊕ I → ℤ} (hR : (SqMdRight R).det ≠ 0)
    (hr : SqTwRough H (SqMdRight R).det.natAbs)
    (hu : Nat.Coprime m (SqMdRight R).det.natAbs)
    (hs : ¬ SqMdFails (SqMdBaseFamily I v) C x R)
    (G : Matrix K (B ⊕ I) ℤ) (U V : Matrix K K ℤ)
    (hV : V.det ≠ 0) (hv : SqTwRough H V.det.natAbs)
    (hw : Nat.Coprime m V.det.natAbs)
    (hg : γ * Fintype.card (((B ⊕ I) ⊕ K) ⊕ K) ≤ x) :
    (∃ w z, SqTwLocal (SqMdTowerMatrix A R G U V) m H (SqMdTowerEval v w G z)) ∧
    ∀ ρ, SqTwKills (SqMdTowerMatrix A R G U V) m ρ → SqTwPrimitive m ρ →
      SqMdSpread ρ m C γ := by
  obtain ⟨w,h₀⟩ := SqTwLocal_extend hA (SqMdLeft R) (SqMdRight R) hR hr hu
  have h₁ := SqTwLocal_graph h₀ G
  obtain ⟨z,h₂⟩ := SqTwLocal_extend h₁ (Matrix.of fun i => Sum.elim (fun _ => 0) (U i))
    V hV hv hw
  refine ⟨⟨w,z,h₂⟩,fun ρ hρ hp => SqMdSpread_projection h₂ hρ hp hc ?_⟩
  let f : B ⊕ I ↪ ((B ⊕ I) ⊕ K) ⊕ K :=
    ⟨fun a => Sum.inl (Sum.inl a),fun _ _ h => Sum.inl.inj (Sum.inl.inj h)⟩
  exact SqMdBase_spread hA.pos hA.primitive (SqMdLeftRight h₀.kills) hs f
    (SqMdTowerEval v w G z) (fun _ => rfl) hg




theorem SqMdBase_choose (v : B → ℤ) (hp : SqMdRates C k e r L δ τ x y)
    (hs : SqMdSparse ξ δ) (X : I → B ⊕ I → ℤ)
    {P : (I → B ⊕ I → Ω) → Prop}
    (hP : SqMdMatrixErr (Fintype.card I) (Fintype.card B + Fintype.card I)
      (Fintype.card I) C k e r τ < SqAnProb P) :
    ∃ w, P w ∧ ¬ SqMdFails (SqMdBaseFamily I v) C x (SqMdRows ξ X w) := by
  apply SqMdFails_choose hp (fun b _ _ i => SqMdBaseFamily_dom I v b i)
    hs (Nat.le_succ _) X
  rwa [Fintype.card_sum]

end
end




section
open Finset
open scoped BigOperators Classical

section

variable {d a C k e : ℕ} {δ τ x T : ℝ}

lemma SqMdVote_exp (k : ℕ) : (49/50:ℝ)^k ≤ Real.exp (-(k/50)) := by
  rw [show -((k:ℝ)/50) = k * (-(1/50:ℝ)) by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (le_trans (by norm_num) (Real.add_one_le_exp _)) _

lemma SqMdExp_inv (hc : 0 < C) (h : (C:ℝ) ≤ Real.exp T) :
    Real.exp (-T) ≤ 1 / (C:ℝ) := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) h

lemma SqMdExp_small {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/2) :
    Real.exp u - 1 ≤ 2*u := by
  have hh := Real.exp_bound_div_one_sub_of_interval hu (show u < 1 by linarith)
  rw [sub_le_iff_le_add]
  refine hh.trans ((div_le_iff₀ (show 0 < 1-u by linarith)).mpr ?_)
  nlinarith

lemma SqMdExp_pair (ht : 1 ≤ T) : 2 ≤ Real.exp T :=
  Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr ht)

lemma SqMdExp_half {u : ℝ} (hu : 1 ≤ u) : Real.exp (-u) ≤ 1/2 := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (SqMdExp_pair hu)

lemma SqMdExp_double (ht : 1 ≤ T) (u : ℝ) :
    2*Real.exp u ≤ Real.exp (T+u) := by
  rw [Real.exp_add]
  exact mul_le_mul_of_nonneg_right (SqMdExp_pair ht) (Real.exp_pos _).le

lemma SqMdThinErr_small (ht : 1 ≤ T) (hc : (C:ℝ) ≤ Real.exp T)
    (ha : (a:ℝ) ≤ Real.exp T) (hd : 10*T ≤ d*τ) :
    SqMdThinErr a d C τ ≤ Real.exp (-(7*T)) := by
  let u := (a:ℝ)*(C * Real.exp (-(d*τ)))
  have hu : u ≤ Real.exp (-(8*T)) := by
    calc
      _ ≤ Real.exp T * (Real.exp T * Real.exp (-(10*T))) := by
        unfold u
        gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  refine (SqMdExp_small (show 0 ≤ u by unfold u; positivity) (hu.trans
    (SqMdExp_half (by linarith)))).trans ?_
  refine (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2)).trans
    ((SqMdExp_double ht (-(8*T))).trans ?_)
  exact le_of_eq (congrArg Real.exp (by ring))

lemma SqMdStructuredErr_small (hc : (C:ℝ) ≤ Real.exp T)
    (hd : ((k:ℝ)+e+10)*T ≤ d) :
    SqMdStructuredErr d C k e 48 ≤ Real.exp (-(8*T)) := by
  have hs : (12:ℝ)/(48:ℕ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, ← one_div]
    refine le_trans ?_ (one_div_le_one_div_of_le (Real.exp_pos _) Real.exp_one_lt_three.le)
    norm_num
  calc
    _ ≤ Real.exp T ^ (k+e+2) * Real.exp (-1) ^ d := by
      unfold SqMdStructuredErr
      gcongr
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
      push_cast
      linarith

theorem SqMdMatrixErr_small (ht : 1 ≤ T) (hc : (C:ℝ) ≤ Real.exp T)
    (ha : (a:ℝ) ≤ Real.exp T) (hδ : 10*T ≤ d*τ)
    (hd : ((k:ℝ)+e+10)*T ≤ d) :
    SqMdMatrixErr d a d C k e 48 τ ≤ Real.exp (-(5*T)) := by
  have hs : (C:ℝ) * SqMdStructuredErr d C k e 48 ≤ Real.exp (-(7*T)) := by
    refine (mul_le_mul_of_nonneg_left (SqMdStructuredErr_small hc hd)
      (Nat.cast_nonneg _)).trans ?_
    refine (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact le_of_eq (congrArg Real.exp (by ring))
  have hu : SqMdOneErr d a d C k e 48 τ ≤ Real.exp (-(6*T)) := by
    refine (add_le_add (SqMdThinErr_small ht hc ha hδ) hs).trans ?_
    rw [← two_mul]
    exact (SqMdExp_double ht _).trans (le_of_eq (congrArg Real.exp (by ring)))
  unfold SqMdMatrixErr
  refine (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  exact le_of_eq (congrArg Real.exp (by ring))

end
end





section
open Finset
open scoped BigOperators Classical

section

variable {d a C : ℕ} {δ x T : ℝ}

theorem SqMdRates_choice (ht : 1 ≤ T) (hc : 0 < C) (hC : (C:ℝ) ≤ Real.exp T)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hx : T ≤ δ*x) (hd : 10^10*T*x ≤ d)
    (ha : (a:ℝ) ≤ Real.exp T) :
    ∃ k e r L : ℕ, ∃ τ y : ℝ, SqMdRates C k e r L δ τ x y ∧
      SqMdMatrixErr d a d C k e r τ ≤ Real.exp (-(5*T)) := by
  let k := ⌈50*T⌉₊
  let y := 20736*x
  let L := ⌈32*y⌉₊
  let e := ⌈4000*y⌉₊
  let τ := 10*T/d
  have ht' : 0 < T := by linarith
  have hx' : 0 < x := pos_of_mul_pos_right (ht'.trans_le hx) hδ.le
  have hd' : 0 < (d:ℝ) := lt_of_lt_of_le (by positivity) hd
  have hy : 0 < y := by unfold y; positivity
  have hxt : T ≤ x := by nlinarith
  have hk : 50*T ≤ (k:ℝ) := Nat.le_ceil _
  have hkut : (k:ℝ) < 50*T + 1 := Nat.ceil_lt_add_one (by positivity)
  have he : (e:ℝ) < 4000*y + 1 := Nat.ceil_lt_add_one (by positivity)
  have hl : (L:ℝ) < 32*y + 1 := Nat.ceil_lt_add_one (by positivity)
  have hτ : (d:ℝ)*τ = 10*T := by rw [show τ = _ from rfl, mul_div_cancel₀ _ hd'.ne']
  refine ⟨k,e,48,L,τ,y,⟨?_,?_,by norm_num, hx'.le,?_,Nat.le_ceil _,Nat.le_ceil _,?_,?_⟩,?_⟩
  · have : 0 < (k:ℝ) := by linarith
    exact_mod_cast this
  · exact (SqMdVote_exp k).trans ((Real.exp_le_exp.mpr
      (show -((k:ℝ)/50) ≤ -T by linarith)).trans (SqMdExp_inv hc hC))
  · unfold y
    norm_num
  · have hu : 1+8*δ*L ≤ 6000000*δ*x := by
      unfold y at hl
      linarith [mul_lt_mul_of_pos_left hl hδ]
    apply le_of_mul_le_mul_left _ hd'
    rw [show (d:ℝ) * (32*τ*(1+8*δ*L)) = 32*(d*τ)*(1+8*δ*L) by ring,hτ]
    refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_
    linarith [mul_le_mul_of_nonneg_left hd hδ.le, show 0 ≤ T*δ*x by positivity]
  · exact (Real.exp_le_exp.mpr (show -(8*δ*x) ≤ -T by linarith)).trans (SqMdExp_inv hc hC)
  · refine SqMdMatrixErr_small ht hC ha hτ.ge (le_trans ?_ hd)
    unfold y at he
    rw [mul_right_comm (10^10:ℝ)]
    exact mul_le_mul_of_nonneg_right (by linarith) ht'.le

variable {I B Ω : Type*} [Fintype I] [Fintype B] [Fintype Ω]
  [DecidableEq I] [DecidableEq B] [Nonempty Ω] {ξ : Ω → ℤ}


theorem SqMdBase_prob (v : B → ℤ) (hs : SqMdSparse ξ δ) (X : I → B ⊕ I → ℤ)
    (ht : 1 ≤ T) (hc : 0 < C) (hC : (C:ℝ) ≤ Real.exp T)
    (hδ : 0 < δ) (hx : T ≤ δ*x) (hd : 10^10*T*x ≤ Fintype.card I)
    (ha : (Fintype.card B:ℝ) + Fintype.card I ≤ Real.exp T) :
    SqAnProb (fun w => SqMdFails (SqMdBaseFamily I v) C x (SqMdRows ξ X w)) ≤
      Real.exp (-(5*T)) := by
  have ha' : (Fintype.card (B ⊕ I):ℝ) ≤ Real.exp T := by
    rwa [Fintype.card_sum, Nat.cast_add]
  obtain ⟨k,e,r,L,τ,y,hp,he⟩ := SqMdRates_choice ht hc hC hδ hs.2.1 hx hd ha'
  exact (SqMdFails_prob hp (fun b _ _ i => SqMdBaseFamily_dom I v b i)
    hs (Nat.le_succ _) X).trans he

theorem SqMdBase_select (v : B → ℤ) (hs : SqMdSparse ξ δ) (X : I → B ⊕ I → ℤ)
    (ht : 1 ≤ T) (hc : 0 < C) (hC : (C:ℝ) ≤ Real.exp T)
    (hδ : 0 < δ) (hx : T ≤ δ*x) (hd : 10^10*T*x ≤ Fintype.card I)
    (ha : (Fintype.card B:ℝ) + Fintype.card I ≤ Real.exp T)
    {P : (I → B ⊕ I → Ω) → Prop} (hP : Real.exp (-(5*T)) < SqAnProb P) :
    ∃ w, P w ∧ ¬ SqMdFails (SqMdBaseFamily I v) C x (SqMdRows ξ X w) := by
  by_contra! h
  exact hP.not_ge ((SqAnProb_mono h).trans (SqMdBase_prob v hs X ht hc hC hδ hx hd ha))

end
end




section
open Finset
open scoped BigOperators Classical ComplexConjugate

section

variable {Ω A : Type*} [Fintype Ω] [Fintype A] [Nonempty Ω] [Nonempty A] {k : ℕ}



theorem SqMdSample_masks (p : A → Ω → Prop) (k : ℕ) :
    ∃ x : Fin k → A, ∀ M : Ω → Prop,
      SqAnProb (fun w => M w ∧ SqAnVote (fun j => p (x j) w)) ≤
      SqAnProb (fun w => M w ∧ 4/5 < SqAnProb (fun a => p a w)) + (49/50)^k := by
  let G (w : Ω) := 4/5 < SqAnProb (fun a => p a w)
  let V (x : Fin k → A) (w : Ω) := SqAnVote (fun j => p (x j) w)
  have he (w : Ω) :
      (𝔼 x : Fin k → A, SqAnInd (¬G w ∧ V x w)) ≤ (49/50)^k := by
    by_cases hw : G w
    · have h (x : Fin k → A) : ¬(¬G w ∧ V x w) := fun hh => hh.1 hw
      simp only [SqAnInd_false (h _), expect_const_zero]
      positivity
    · exact (SqAnProb_mono (fun _ h => h.2)).trans (SqAnVote_tail _ (le_of_not_gt hw) k)
  have hh : (𝔼 x : Fin k → A, SqAnProb (fun w => ¬G w ∧ V x w)) ≤ (49/50)^k := by
    unfold SqAnProb
    rw [expect_comm]
    exact expect_le univ_nonempty fun w _ => he w
  obtain ⟨x, _, hx⟩ := exists_le_of_expect_le univ_nonempty hh
  refine ⟨x, fun M => ?_⟩
  have h (w : Ω) : SqAnInd (M w ∧ V x w) ≤ SqAnInd (M w ∧ G w) + SqAnInd (¬G w ∧ V x w) :=
    (SqAnInd_mono (fun h => show (M w ∧ G w) ∨ (¬G w ∧ V x w) from
      (em (G w)).elim (fun hg => Or.inl ⟨h.1,hg⟩) (fun hg => Or.inr ⟨hg,h.2⟩))).trans
      (SqAnInd_or _ _)
  have hs := expect_le_expect (s := univ) (fun w _ => h w)
  rw [expect_add_distrib] at hs
  exact hs.trans (add_le_add le_rfl hx)

end

section

variable {Ω : Type*} [Fintype Ω] {D C : ℕ} {ε r : ℝ} {M : Ω → Prop} {L : Ω → ℤ}


def SqMdDen (D : ℕ) (T : Finset UnitAddCircle) : Prop :=
  ∀ x ∈ T, ∃ d : ℕ, 0 < d ∧ d ≤ D ∧ d • x = 0

def SqMdMany (T : Finset UnitAddCircle) (τ : T → UnitAddCircle) (l : ℤ) : Prop :=
  4/5 < SqAnProb (fun x : T => ‖l • x.val + τ x‖ ≤ 1/50)

def SqMdBroad (L : Ω → ℤ) (M : Ω → Prop) (D : ℕ) (r ε : ℝ) : Prop :=
  ∀ T : Finset UnitAddCircle, T.Nonempty → SqMdDen D T → ∀ τ : T → UnitAddCircle,
    SqAnProb (fun w => M w ∧ SqMdMany T τ (L w)) ≤ 4 * (1 / (T.card:ℝ) + ε) * r

lemma SqMdDen_sub {T : Finset UnitAddCircle} (ht : SqMdDen D T) (hc : D*D ≤ C)
    (x y : T) : ∃ b : ℕ, 0 < b ∧ b ≤ C ∧ b • (x.val - y.val) = 0 := by
  obtain ⟨d,hd,h₁,hx⟩ := ht _ x.property
  obtain ⟨e,he,h₂,hy⟩ := ht _ y.property
  exact ⟨d*e, Nat.mul_pos hd he, (Nat.mul_le_mul h₁ h₂).trans hc, by
    rw [smul_sub, mul_smul, mul_smul, hy, smul_zero, smul_comm, hx, smul_zero, sub_zero]⟩

lemma SqMdPoly_pair {x y u v : UnitAddCircle} (hp : SqMdPoly L C ε) (hne : x ≠ y)
    (hd : ∃ b : ℕ, 0 < b ∧ b ≤ C ∧ b • (x-y) = 0) :
    ‖𝔼 w, SqMdE (L w • x + u) * conj (SqMdE (L w • y + v))‖ ≤ ε := by
  simp_rw [← SqMdE_sub, add_sub_add_comm, ← smul_sub, SqMdE_add]
  rw [← expect_mul, norm_mul, SqMdE_norm, mul_one]
  exact hp _ (sub_ne_zero.mpr hne) hd

theorem SqMdPoly_many [Nonempty Ω] (hp : SqMdPoly L C ε) (hc : D*D ≤ C) (he : 0 ≤ ε)
    {T : Finset UnitAddCircle} (hn : T.Nonempty) (ht : SqMdDen D T) (τ : T → UnitAddCircle) :
    SqAnProb (fun w => SqMdMany T τ (L w)) ≤ 4 * (1 / (T.card:ℝ) + ε) := by
  have : Nonempty T := hn.to_subtype
  rw [← Fintype.card_coe]
  apply SqAnBroad (fun x w => ‖L w • x.val + τ x‖ ≤ 1/50)
    (fun x w => SqMdE (L w • x.val + τ x)) (fun _ _ => (SqMdE_norm _).le) _ he
  · intro x y h
    exact SqMdPoly_pair hp (fun hxy => h (Subtype.ext hxy)) (SqMdDen_sub ht hc x y)
  · intro x w h
    exact SqAnRoot_near (h.trans (by norm_num))

theorem SqMdPoly_broad [Nonempty Ω] (hp : SqMdPoly L C ε) (hc : D*D ≤ C) (he : 0 ≤ ε) :
    SqMdBroad L (fun _ => True) D 1 ε := by
  intro T hn ht τ
  simp only [true_and, mul_one]
  exact SqMdPoly_many hp hc he hn ht τ


theorem SqMdBroad_union {A : Type*} [Fintype A] {P : A → Ω → Prop}
    (h : ∀ i, SqMdBroad L (P i) D r ε) :
    SqMdBroad L (fun w => ∃ i, P i w) D (Fintype.card A * r) ε := by
  intro T hn ht τ
  have hh (i : A) := h i T hn ht τ
  refine le_trans (SqAnProb_mono ?_) ((SqAnProb_union_le _ hh).trans (le_of_eq (by ring)))
  rintro w ⟨⟨i,hi⟩,hw⟩
  exact ⟨i,hi,hw⟩

end
end




section
open Finset
open scoped BigOperators Classical

section

variable {I Ω Λ ι : Type*} [Fintype I] [DecidableEq I]

lemma SqMdExpose (i : I) [Fintype Ω] [Fintype Λ]
    (F : Ω → (({j : I // j ≠ i} → Ω) × Λ) → ℝ) :
    (𝔼 w : (I → Ω) × Λ, F (w.1 i) ((fun j => w.1 j.val),w.2)) =
      𝔼 u, 𝔼 z, F u z := by
  let e : (I → Ω) ≃ Ω × ({j : I // j ≠ i} → Ω) :=
    ((Equiv.optionSubtypeNe i).symm.arrowCongr (Equiv.refl Ω)).trans
      (Equiv.piOptionEquivProd (β := fun _ => Ω))
  rw [← SqMdExpectProd (fun z : Ω × (({j : I // j ≠ i} → Ω) × Λ) => F z.1 z.2)]
  exact Fintype.expect_equiv ((e.prodCongr (Equiv.refl Λ)).trans (Equiv.prodAssoc _ _ _))
    _ _ fun _ => rfl

lemma SqMdSlot_card (i : I) : Fintype.card {j : I // j ≠ i} = Fintype.card I - 1 := by
  have he := Fintype.card_congr (Equiv.optionSubtypeNe i)
  rw [Fintype.card_option] at he
  omega

variable {B N C D m a : ℕ} {γ ε : ℝ} {ρ : ι → ℤ}

lemma SqMdLabel_expose (i : I) (ρ : ι → ℤ) (m a : ℕ) (c : ℤ)
    (w : (I → SqMdDraw ι B) × Fin N) :
    SqMdLabel ρ m a c w =
      SqMdLabel ρ m a c ((fun j : {j : I // j ≠ i} => w.1 j.val),w.2) +
      (a:ℤ)*SqMdEps (w.1 i).2 * ρ (w.1 i).1 := by
  unfold SqMdLabel SqMdEval
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i, zsmul_eq_mul, Int.cast_id]
  ring

variable [Fintype ι] [Nonempty ι]

omit [Nonempty ι] in
lemma SqMdDraw_mass (hB : 0 < B) (v : ι) :
    (𝔼 u : SqMdDraw ι B, SqAnInd (u.1 = v)) = 1 / Fintype.card ι := by
  have : NeZero B := ⟨hB.ne'⟩
  rw [SqMdExpectProd]
  simp only [Fintype.expect_const]
  rw [Fintype.expect_eq_sum_div_card]
  simp [SqAnInd]

omit [Nonempty ι] in
lemma SqMdExpose_mass (i : I) (v : ι) (hB : 0 < B) [Fintype Λ] [Nonempty Λ]
    (P : SqMdDraw ι B → (({j : I // j ≠ i} → SqMdDraw ι B) × Λ) → Prop)
    {r : ℝ} (h : ∀ u, SqAnProb (P u) ≤ r) :
    SqAnProb (fun w : (I → SqMdDraw ι B) × Λ =>
      (w.1 i).1 = v ∧ P (w.1 i) ((fun j => w.1 j.val),w.2)) ≤ r * (1 / Fintype.card ι) := by
  unfold SqAnProb
  rw [SqMdExpose i (fun u z => SqAnInd (u.1 = v ∧ P u z))]
  simp only [SqAnInd_and, ← mul_expect]
  rw [← SqMdDraw_mass hB v, mul_comm, expect_mul]
  exact expect_le_expect fun u _ => mul_le_mul_of_nonneg_left (h u) (SqAnInd_nonneg _)



theorem SqMdSlot_broad (hs : SqMdSpread ρ m C γ) (ha : Nat.Coprime a m)
    (hB : 2 ≤ B) (hn : 0 < N) (hc : D*D ≤ C) (he : 0 ≤ ε)
    (hprog : (C:ℝ) / N ≤ ε)
    (hword : Real.exp (-(((Fintype.card I - 1 : ℕ):ℝ) * γ)) ≤ ε)
    (c : ℤ) (i : I) (v : ι) :
    SqMdBroad (Ω := (I → SqMdDraw ι B) × Fin N) (SqMdLabel ρ m a c)
      (fun w => (w.1 i).1 = v) D (1 / Fintype.card ι) ε := by
  have : NeZero B := ⟨by omega⟩
  have : NeZero N := ⟨hn.ne'⟩
  intro T ht hd τ
  let P (u : SqMdDraw ι B) (z : ({j : I // j ≠ i} → SqMdDraw ι B) × Fin N) :=
    SqMdMany T τ (SqMdLabel ρ m a c z + (a:ℤ)*SqMdEps u.2 * ρ u.1)
  have hh (u : SqMdDraw ι B) : SqAnProb (P u) ≤ 4 * (1 / (T.card:ℝ) + ε) := by
    have hw : Real.exp (-(Fintype.card {j : I // j ≠ i} * γ)) ≤ ε := by
      rwa [SqMdSlot_card]
    exact SqMdPoly_many (SqMdLabel_fixed_poly hs ha hB hn hprog hw c u) hc he ht hd τ
  simp_rw [SqMdLabel_expose i]
  exact SqMdExpose_mass i v (by omega) P hh

def SqMdHit (v : ι) (w : I → SqMdDraw ι B) : Prop := ∃ i, (w i).1 = v

theorem SqMdHit_broad (I : Type*) [Fintype I] [DecidableEq I]
    (hs : SqMdSpread ρ m C γ) (ha : Nat.Coprime a m)
    (hB : 2 ≤ B) (hn : 0 < N) (hc : D*D ≤ C) (he : 0 ≤ ε)
    (hprog : (C:ℝ) / N ≤ ε)
    (hword : Real.exp (-(((Fintype.card I - 1 : ℕ):ℝ) * γ)) ≤ ε)
    (c : ℤ) (v : ι) :
    SqMdBroad (Ω := (I → SqMdDraw ι B) × Fin N) (SqMdLabel ρ m a c)
      (fun w => SqMdHit v w.1) D (Fintype.card I / (Fintype.card ι:ℝ)) ε := by
  rw [div_eq_mul_one_div]
  exact SqMdBroad_union (P := fun (i : I) (w : (I → SqMdDraw ι B) × Fin N) => (w.1 i).1 = v) fun i =>
    SqMdSlot_broad hs ha hB hn hc he hprog hword c i v

end
end



section
open Finset
open scoped BigOperators Classical

section

variable {I Ω K : Type*} [Fintype I] [DecidableEq I] [Fintype Ω] [Nonempty Ω]



theorem SqMdReplace [AddCommMonoid K] [Module ℚ≥0 K] (i : I) (f : (I → Ω) → K) :
    (𝔼 w, f w) = 𝔼 w : I → Ω, 𝔼 v, f (Function.update w i v) := by
  let e (z : (I → Ω) × Ω) := (Function.update z.1 i z.2, z.1 i)
  have he : Function.Involutive e := by
    intro z
    simp [e, Function.update_idem, Function.update_eq_self]
  have h := Fintype.expect_bijective e he.bijective
    (fun z => f (Function.update z.1 i z.2)) (fun z => f z.1) (fun _ => rfl)
  rw [SqMdExpectProd, SqMdExpectProd] at h
  simp only [Fintype.expect_const] at h
  exact h.symm

lemma SqMdExpect_apply [AddCommMonoid K] [Module ℚ≥0 K] (i : I) (f : Ω → K) :
    (𝔼 w : I → Ω, f (w i)) = 𝔼 v, f v := by
  rw [SqMdReplace i]
  simp only [Function.update_self, Fintype.expect_const]

lemma SqMdExpect_pair {i j : I} (h : i ≠ j) (f g : Ω → ℝ) :
    (𝔼 w : I → Ω, f (w i) * g (w j)) = (𝔼 u, f u) * 𝔼 v, g v := by
  rw [SqMdReplace i]
  simp only [Function.update_self, Function.update_of_ne h.symm, ← expect_mul,
    ← mul_expect, SqMdExpect_apply]

omit [Fintype Ω] [Nonempty Ω] in
lemma SqMdSum_update [AddCommMonoid K] (f : I → Ω → K) (w : I → Ω) (i : I) (v : Ω) :
    (∑ j, f j (Function.update w i v j)) =
      f i v + ∑ j ∈ univ.erase i, f j (w j) := by
  rw [← add_sum_erase _ _ (mem_univ i), Function.update_self]
  congr 1
  exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]


theorem SqMdSecond (f : I → Ω → ℝ) (hf : ∀ i, (𝔼 x, f i x) = 0) :
    (𝔼 w : I → Ω, (∑ i, f i (w i))^2) = ∑ i, 𝔼 x, (f i x)^2 := by
  simp only [pow_two, sum_mul_sum, expect_sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · exact SqMdExpect_apply i (fun x => f i x * f i x)
  · intro j _ hj
    rw [SqMdExpect_pair hj.symm, hf i, zero_mul]

omit [Nonempty Ω] in
theorem SqMdChebyshev (Y : Ω → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (𝔼 w, SqMdInd (t ≤ |Y w|)) * t^2 ≤ 𝔼 w, (Y w)^2 := by
  rw [expect_mul]
  apply expect_le_expect
  intro w _
  by_cases h : t ≤ |Y w|
  · rw [SqMdInd_one h, one_mul]
    exact sq_le_sq.mpr (by rwa [abs_of_nonneg ht])
  · rw [SqMdInd_zero h, zero_mul]
    exact sq_nonneg _

end

section

variable {I J Ω K : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Fintype Ω] [AddCommMonoid K] [Module ℚ≥0 K]

theorem SqMdSplit (f : (I ⊕ J → Ω) → K) :
    (𝔼 w, f w) = 𝔼 u, 𝔼 v, f (Sum.elim u v) := by
  rw [← SqMdExpectProd (fun z : (I → Ω) × (J → Ω) => f (Sum.elim z.1 z.2))]
  exact Fintype.expect_equiv (Equiv.sumArrowEquivProdArrow I J Ω) _ _ fun w =>
    congrArg f (by ext i; cases i <;> rfl)

theorem SqMdUnpair {Λ : Type*} [Fintype Λ] (f : (I → Ω × Λ) → K) :
    (𝔼 w, f w) = 𝔼 u : I → Ω, 𝔼 v : I → Λ, f (fun i => (u i, v i)) := by
  rw [← SqMdExpectProd (fun z : (I → Ω) × (I → Λ) => f (fun i => (z.1 i, z.2 i)))]
  exact Fintype.expect_equiv (Equiv.arrowProdEquivProdArrow I (fun _ => Ω) (fun _ => Λ))
    _ _ fun _ => rfl

end
end



section
open Finset
open scoped BigOperators Classical

section

variable {Ω I Y : Type*} [Fintype Ω] [Fintype I]

noncomputable def SqMdOcc (P : Ω → Prop) (x : I → Ω) : ℝ :=
  ∑ i, SqAnInd (P (x i))

omit [Fintype Ω] in
lemma SqMdOcc_card (P : Ω → Prop) [DecidablePred P] (x : I → Ω) :
    SqMdOcc P x = ((univ.filter fun i => P (x i)).card:ℝ) :=
  SqAnSum_ind _ _

omit [Fintype Ω] in
lemma SqMdOcc_mono {P Q : Ω → Prop} (x : I → Ω) (h : ∀ i, P (x i) → Q (x i)) :
    SqMdOcc P x ≤ SqMdOcc Q x :=
  sum_le_sum fun i _ => SqAnInd_mono (h i)

omit [Fintype Ω] in
lemma SqMdOcc_nonneg (P : Ω → Prop) (x : I → Ω) : 0 ≤ SqMdOcc P x :=
  sum_nonneg fun _ _ => SqAnInd_nonneg _

variable [Nonempty Ω] [DecidableEq I]

lemma SqMdOcc_mean (I : Type*) [Fintype I] [DecidableEq I] (P : Ω → Prop) :
    (𝔼 x : I → Ω, SqMdOcc P x) = Fintype.card I * SqAnProb P := by
  unfold SqMdOcc
  rw [expect_sum_comm]
  simp only [SqMdExpect_apply (f := fun u => SqAnInd (P u)), sum_const, card_univ, nsmul_eq_mul,
    SqAnProb]

lemma SqMdDigit_exp (P : Prop) :
    Real.exp (SqAnInd P / 2) ≤ 1 + SqAnInd P := by
  by_cases hp : P
  · rw [SqAnInd_true hp, Real.exp_half]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.exp_one_lt_three]⟩
  · rw [SqAnInd_false hp, zero_div, Real.exp_zero, add_zero]

lemma SqMdOcc_exp (I : Type*) [Fintype I] [DecidableEq I] (P : Ω → Prop) :
    (𝔼 x : I → Ω, Real.exp (SqMdOcc P x / 2)) ≤
      Real.exp (Fintype.card I * SqAnProb P) := by
  have he : (𝔼 w, Real.exp (SqAnInd (P w) / 2)) ≤ Real.exp (SqAnProb P) := by
    refine le_trans (expect_le_expect (s := univ) (fun w _ => SqMdDigit_exp (P w))) ?_
    rw [expect_add_distrib, Fintype.expect_const, add_comm]
    exact Real.add_one_le_exp _
  simp only [SqMdOcc, sum_div, Real.exp_sum]
  rw [SqMdExpectPow I (fun w => Real.exp (SqAnInd (P w) / 2)), Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) he _


def SqMdUpper (P : Ω → Prop) (H : ℝ) (x : I → Ω) : Prop :=
  SqMdOcc P x ≤ 2 * Fintype.card I * SqAnProb P + H

theorem SqMdUpper_prob (I : Type*) [Fintype I] [DecidableEq I] (P : Ω → Prop) (H : ℝ) :
    SqAnProb (fun x : I → Ω => ¬ SqMdUpper P H x) ≤ Real.exp (-H/2) := by
  let t := Fintype.card I * SqAnProb P + H/2
  have h := SqAnProb_markov (fun x : I → Ω => ¬ SqMdUpper P H x)
    (fun x => Real.exp (SqMdOcc P x/2)) (fun _ => (Real.exp_pos _).le) (u := Real.exp t)
    (fun x hx => Real.exp_le_exp.mpr (by unfold t; unfold SqMdUpper at hx; linarith))
  apply le_of_mul_le_mul_left _ (Real.exp_pos t)
  rw [← Real.exp_add, show t + -H/2 = Fintype.card I * SqAnProb P by unfold t; ring]
  exact h.trans (SqMdOcc_exp I P)

theorem SqMdUpper_union (I : Type*) [Fintype I] [DecidableEq I] [Fintype Y]
    (P : Y → Ω → Prop) (H : ℝ) :
    SqAnProb (fun x : I → Ω => ¬∀ y, SqMdUpper (P y) H x) ≤
      Fintype.card Y * Real.exp (-H/2) := by
  simp only [not_forall]
  exact SqAnProb_union_le (fun y x => ¬ SqMdUpper (P y) H x)
    (fun y => SqMdUpper_prob I (P y) H)

end
end




section
open Finset
open scoped Pointwise

section

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {A S : Finset G} {h r C N P B d : ℕ}


def SqCgCap (A : Finset G) (h B C : ℕ) : Prop :=
  ∀ T ⊆ h • A, (∀ x ∈ T, ∃ d : ℕ, 0 < d ∧ d ≤ B ∧ d • x = 0) → T.card ≤ C

lemma SqCgKilledSum (hs : ∀ x ∈ S, d • x = 0) :
    ∀ x ∈ h • S, d • x = 0 := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [succ_nsmul]
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.mp hx
    rw [smul_add, ih _ hy, hs _ hz, add_zero]

lemma SqCgBoundedStep (hcap : SqCgCap A h B C) (hr : 3*r ≤ h)
    (hS : SqCgSymm S) (hs : S ⊆ A) (hl : C < r * S.card)
    (hd : 0 < d) (hb : d ≤ B) (hk : ∀ x ∈ S, d • x = 0) :
    SqCgGroup (h • S) ∧ (h • S).card ≤ C := by
  have hc : (h • S).card ≤ C :=
    hcap _ (Finset.nsmul_subset_nsmul_left hs)
      (fun x hx => ⟨d, hd, hb, SqCgKilledSum hk x hx⟩)
  exact ⟨SqCgSaturates hS hr (hc.trans_lt hl), hc⟩

lemma SqCgAdjoinSymm (hS : SqCgSymm S) (x : G) : SqCgSymm (insert x (insert (-x) S)) := by
  refine ⟨by simp [hS.1], ?_⟩
  intro y hy
  simp only [mem_insert] at hy ⊢
  rcases hy with rfl | rfl | hy
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl (neg_neg _)
  · exact Or.inr (Or.inr (hS.2 _ hy))



theorem SqCgExtend (hA : SqCgSymm A) (hcap : SqCgCap A h B C) (hr : 3*r ≤ h)
    (hh : 0 < h) (hb : C * d ≤ B)
    (hden : ∀ x ∈ A, ∃ k : ℕ, 0 < k ∧ k ≤ d ∧ k • x = 0)
    (hs : S ⊆ A) (hS : SqCgSymm S) (hl : C < r * S.card)
    (hg : SqCgGroup (h • S) ∧ (h • S).card ≤ C) :
    SqCgGroup (h • A) ∧ (h • A).card ≤ C := by
  suffices hh' : ∀ T : Finset G, T ⊆ A → ∃ U ⊆ A, T ⊆ U ∧ S ⊆ U ∧ SqCgSymm U ∧
      SqCgGroup (h • U) ∧ (h • U).card ≤ C by
    obtain ⟨U, hU, hAU, _, _, hgu⟩ := hh' A (Subset.refl _)
    rwa [Finset.Subset.antisymm hAU hU]
  intro T
  induction T using Finset.induction_on with
  | empty => exact fun _ => ⟨S, hs, empty_subset _, Subset.refl _, hS, hg⟩
  | @insert x T _ ih =>
    intro hT
    obtain ⟨hx, hT'⟩ := insert_subset_iff.mp hT
    obtain ⟨U, hu, htu, hsu, hU, hgu, hcu⟩ := ih hT'
    obtain ⟨k, hk, hkd, hkx⟩ := hden x hx
    let V := insert x (insert (-x) U)
    have huv : U ⊆ V := fun y hy => by simp [V, hy]
    have hsv := hsu.trans huv
    have hv : V ⊆ A := insert_subset hx (insert_subset (hA.2 x hx) hu)
    have hV : SqCgSymm V := SqCgAdjoinSymm hU x
    have hpos : 0 < (h • U).card :=
      card_pos.mpr ⟨0, hgu.1.1⟩
    refine ⟨V, hv, insert_subset (by simp [V]) (htu.trans huv), hsv, hV,
      SqCgBoundedStep hcap hr hV hv
        (hl.trans_le (Nat.mul_le_mul_left _ (card_le_card hsv))) (Nat.mul_pos hpos hk)
        ((Nat.mul_le_mul hcu hkd).trans hb) ?_⟩
    intro y hy
    simp only [V, mem_insert] at hy
    rcases hy with rfl | rfl | hy
    · rw [mul_smul, hkx, smul_zero]
    · rw [smul_neg, mul_smul, hkx, smul_zero, neg_zero]
    · rw [Nat.mul_comm, mul_smul, SqCgGroup_killed hgu (SqCgSeed hU.1 hh hy), smul_zero]



lemma SqCgLargeFiber (hA : SqCgSymm A) (hden : ∀ x ∈ A, ∃ n : ℕ,
    0 < n ∧ n ≤ N ∧ (n * P) • x = 0) (hl : N * C < r * A.card) :
    ∃ n : ℕ, 0 < n ∧ n ≤ N ∧ ∃ S ⊆ A, SqCgSymm S ∧ C < r * S.card ∧
      ∀ x ∈ S, (n * P) • x = 0 := by
  let F (i : ℕ) := A.filter (fun x => ((i+1) * P) • x = 0)
  have hc : A.card ≤ ∑ i ∈ range N, (F i).card := by
    refine le_trans (card_le_card ?_) (card_biUnion_le (s := range N) (t := F))
    intro x hx
    obtain ⟨n, hn, hnN, hnx⟩ := hden x hx
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact mem_biUnion.mpr ⟨i, mem_range.mpr (by omega), mem_filter.mpr ⟨hx, hnx⟩⟩
  have he : ∃ i ∈ range N, C < r * (F i).card := by
    by_contra! hle
    apply hl.not_ge
    calc
      r * A.card ≤ r * ∑ i ∈ range N, (F i).card := Nat.mul_le_mul_left _ hc
      _ = ∑ i ∈ range N, r * (F i).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _i ∈ range N, C := Finset.sum_le_sum hle
      _ = N * C := by simp
  obtain ⟨i, hi, hci⟩ := he
  refine ⟨i+1, Nat.succ_pos _, mem_range.mp hi, F i, filter_subset _ _, ?_, hci,
    fun x hx => (mem_filter.mp hx).2⟩
  refine ⟨mem_filter.mpr ⟨hA.1, smul_zero _⟩, ?_⟩
  intro x hx
  obtain ⟨hxa, hxi⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hA.2 _ hxa, by rw [smul_neg, hxi, neg_zero]⟩



theorem SqCgSaturate (hA : SqCgSymm A) (hcap : SqCgCap A h B C) (hr : 3*r ≤ h)
    (hh : 0 < h) (hp : 0 < P) (hc : 0 < C) (hb : C * (N * P) ≤ B)
    (hden : ∀ x ∈ A, ∃ n : ℕ, 0 < n ∧ n ≤ N ∧ (n * P) • x = 0)
    (hl : N * C < r * A.card) :
    SqCgGroup (h • A) ∧ (h • A).card ≤ C ∧ A.card ≤ (h • A).card ∧
      (↑(h • A) : Set G) = AddSubgroup.closure (↑A : Set G) := by
  obtain ⟨n, hn, hnN, S, hs, hS, hlS, hk⟩ := SqCgLargeFiber hA hden hl
  have hnb : n * P ≤ B := (Nat.mul_le_mul_right P hnN).trans
    ((Nat.le_mul_of_pos_left _ hc).trans hb)
  have hgs := SqCgBoundedStep hcap hr hS hs hlS (Nat.mul_pos hn hp) hnb hk
  have hd : ∀ x ∈ A, ∃ k : ℕ, 0 < k ∧ k ≤ N * P ∧ k • x = 0 := by
    intro x hx
    obtain ⟨m, hm, hmN, hmx⟩ := hden _ hx
    exact ⟨m*P, Nat.mul_pos hm hp, Nat.mul_le_mul_right P hmN, hmx⟩
  obtain ⟨hg, hsize⟩ := SqCgExtend hA hcap hr hh hb hd hs hS hlS hgs
  exact ⟨hg, hsize, card_le_card (SqCgSeed hA.1 hh), SqCgGroupGenerated hA hh hg⟩

end
end




section
open Finset
open scoped Pointwise Classical

section


lemma SqCgLift (x : UnitAddCircle) :
    ∃ a : ℝ, (a : UnitAddCircle) = x ∧ |a| = ‖x‖ := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  change ∃ a : ℝ, (a : UnitAddCircle) = (y : UnitAddCircle) ∧ |a| = ‖(y : UnitAddCircle)‖
  refine ⟨y - (round y : ℝ), ?_, UnitAddCircle.norm_eq.symm⟩
  rw [AddCircle.coe_sub, sub_eq_self]
  exact (AddCircle.coe_eq_zero_iff 1).mpr ⟨round y, by simp⟩

lemma SqCgShortLift {x : ℝ} (hx : |x| ≤ 1/2) : ‖(x : UnitAddCircle)‖ = |x| :=
  (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr (by simpa using hx)

lemma SqCgDouble {x : UnitAddCircle} (hx : ‖x‖ ≤ 1/4) : ‖x + x‖ = 2 * ‖x‖ := by
  obtain ⟨y, rfl, hy⟩ := SqCgLift x
  have he : |y + y| = 2 * ‖(y : UnitAddCircle)‖ := by
    rw [← two_mul, abs_mul, hy, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [← AddCircle.coe_add, SqCgShortLift (he.trans_le (by linarith)), he]


lemma SqCgUniqueLift {x y : ℝ} (hx : |x| < 1/2) (hy : |y| < 1/2)
    (he : (x : UnitAddCircle) = (y : UnitAddCircle)) : x = y := by
  have hz : ((x-y : ℝ) : UnitAddCircle) = 0 := by rw [AddCircle.coe_sub, he, sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff 1).mp hz
  rw [zsmul_eq_mul, mul_one] at hn
  by_cases hn' : n = 0
  · rw [hn', Int.cast_zero] at hn
    exact sub_eq_zero.mp hn.symm
  obtain h | h := Int.cast_le_neg_one_or_one_le_cast_of_ne_zero ℝ hn'
  · linarith [abs_lt.mp hx, abs_lt.mp hy]
  · linarith [abs_lt.mp hx, abs_lt.mp hy]

variable {H A : Finset UnitAddCircle} {a b k n p : ℕ}

lemma SqCgPos (hg : SqCgGroup H) : 0 < H.card := card_pos.mpr ⟨0, hg.1.1⟩



theorem SqCgTorsion (hg : SqCgGroup H) (x : UnitAddCircle) :
    x ∈ H ↔ H.card • x = 0 := by
  let R := (range H.card).image fun m : ℕ =>
    ((↑m / ↑H.card * 1 : ℝ) : UnitAddCircle)
  have he : ∀ y : UnitAddCircle, H.card • y = 0 ↔ y ∈ R := by
    intro y
    simp only [AddCircle.nsmul_eq_zero_iff (p := (1 : ℝ)) (SqCgPos hg),
      R, mem_image, mem_range]
  have hs : H ⊆ R := fun y hy => (he y).mp (SqCgGroup_killed hg hy)
  have hr : R.card ≤ H.card := card_image_le.trans (card_range _).le
  exact (show x ∈ H ↔ x ∈ R by rw [eq_of_subset_of_card_le hs hr]).trans (he x).symm

noncomputable def SqCgGen (p : ℕ) : UnitAddCircle :=
  ((1 / (p : ℝ) : ℝ) : UnitAddCircle)

lemma SqCgGen_order (hp : 0 < p) : addOrderOf (SqCgGen p) = p :=
  AddCircle.addOrderOf_period_div (p := (1 : ℝ)) hp

lemma SqCgGen_mem (hg : SqCgGroup H) : SqCgGen H.card ∈ H := by
  rw [SqCgTorsion hg, ← addOrderOf_dvd_iff_nsmul_eq_zero, SqCgGen_order (SqCgPos hg)]

lemma SqCgKilled_iff (hg : SqCgGroup H) :
    (∀ x ∈ H, n • x = 0) ↔ H.card ∣ n := by
  refine ⟨fun hk => ?_, fun h x hx => ?_⟩
  · have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr (hk _ (SqCgGen_mem hg))
    rwa [SqCgGen_order (SqCgPos hg)] at hd
  · exact addOrderOf_dvd_iff_nsmul_eq_zero.mp
      ((addOrderOf_dvd_iff_nsmul_eq_zero.mpr (SqCgGroup_killed hg hx)).trans h)

lemma SqCgModEq (hg : SqCgGroup H) :
    (∀ x ∈ H, a • x = b • x) ↔ a ≡ b [MOD H.card] := by
  refine ⟨fun he => ?_, fun hab x hx => nsmul_eq_nsmul_of_modEq hab (SqCgGroup_killed hg hx)⟩
  have h := nsmul_eq_nsmul_iff_modEq.mp (he _ (SqCgGen_mem hg))
  rwa [SqCgGen_order (SqCgPos hg)] at h



theorem SqCgRigidity (hg : SqCgGroup H)
    (hsmall : ∀ x ∈ H, ‖a • x - b • x‖ ≤ 1/4) :
    a ≡ b [MOD H.card] := by
  obtain ⟨x, hx, hmax⟩ := exists_max_image H (fun x => ‖a • x - b • x‖) ⟨0, hg.1.1⟩
  have hle := hmax (x+x) (hg.2 x hx x hx)
  rw [smul_add, smul_add, add_sub_add_comm, SqCgDouble (hsmall x hx)] at hle
  apply (SqCgModEq hg).mp
  intro y hy
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (le_trans (hmax y hy) (by linarith)))


def SqCgOrder (p a : ℕ) : ℕ := p / Nat.gcd p a

lemma SqCgOrder_dvd_iff (hp : 0 < p) : SqCgOrder p a ∣ k ↔ p ∣ k*a := by
  rw [SqCgOrder, ← ZMod.addOrderOf_coe a hp.ne', addOrderOf_dvd_iff_nsmul_eq_zero,
    nsmul_eq_mul, ← Nat.cast_mul, CharP.cast_eq_zero_iff (ZMod p) p]

lemma SqCgOrder_dvd (hp : 0 < p) : SqCgOrder p a ∣ p :=
  (SqCgOrder_dvd_iff hp).mpr (dvd_mul_right _ _)

lemma SqCgOrder_pos (hp : 0 < p) : 0 < SqCgOrder p a :=
  Nat.pos_of_dvd_of_pos (SqCgOrder_dvd hp) hp

lemma SqCgOrder_kills (hg : SqCgGroup H) (a : ℕ) {x : UnitAddCircle} (hx : x ∈ H) :
    SqCgOrder H.card a • (a • x) = 0 := by
  rw [← mul_smul]
  exact (SqCgKilled_iff hg).mpr ((SqCgOrder_dvd_iff (SqCgPos hg)).mp dvd_rfl) _ hx


noncomputable def SqCgDilate (a : ℕ) (H : Finset UnitAddCircle) : Finset UnitAddCircle :=
  H.image fun x => a • x

lemma SqCgDilate_mem {x : UnitAddCircle} :
    x ∈ SqCgDilate a H ↔ ∃ y ∈ H, a • y = x := mem_image

lemma SqCgDilate_sum (a h : ℕ) (A : Finset UnitAddCircle) :
    SqCgDilate a (h • A) = h • SqCgDilate a A :=
  Finset.image_nsmul (nsmulAddMonoidHom (α := UnitAddCircle) a) A h

lemma SqCgDilate_group (hg : SqCgGroup H) (a : ℕ) : SqCgGroup (SqCgDilate a H) := by
  refine ⟨⟨SqCgDilate_mem.mpr ⟨0, hg.1.1, smul_zero _⟩, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := SqCgDilate_mem.mp hx
    exact SqCgDilate_mem.mpr ⟨-y, hg.1.2 y hy, smul_neg _ _⟩
  · intro x hx y hy
    obtain ⟨z, hz, rfl⟩ := SqCgDilate_mem.mp hx
    obtain ⟨w, hw, rfl⟩ := SqCgDilate_mem.mp hy
    exact SqCgDilate_mem.mpr ⟨z+w, hg.2 z hz w hw, smul_add _ _ _⟩



theorem SqCgDilate_card (hg : SqCgGroup H) (a : ℕ) :
    (SqCgDilate a H).card = SqCgOrder H.card a := by
  have hd := SqCgDilate_group hg a
  apply Nat.dvd_antisymm
  · apply (SqCgKilled_iff hd).mp
    intro x hx
    obtain ⟨y, hy, rfl⟩ := SqCgDilate_mem.mp hx
    exact SqCgOrder_kills hg a hy
  · rw [SqCgOrder_dvd_iff (SqCgPos hg), ← SqCgKilled_iff hg]
    intro x hx
    rw [mul_smul]
    exact SqCgGroup_killed hd (SqCgDilate_mem.mpr ⟨x, hx, rfl⟩)

end
end




section
open Finset
open scoped Pointwise Classical

section

variable {ι : Type*} {S T : Finset ι} {e f k : ℕ} {P Q R : ι → Prop}


noncomputable def SqCgFail (S : Finset ι) (P : ι → Prop) : Finset ι :=
  S.filter fun i => ¬P i

lemma SqCgFail_mem {i : ι} : i ∈ SqCgFail S P ↔ i ∈ S ∧ ¬P i := mem_filter

lemma SqCgFail_mono (h : ∀ i ∈ S, P i → Q i) : SqCgFail S Q ⊆ SqCgFail S P := by
  intro i hi
  obtain ⟨his, hiq⟩ := SqCgFail_mem.mp hi
  exact SqCgFail_mem.mpr ⟨his, fun hip => hiq (h i his hip)⟩

lemma SqCgFail_union (h : ∀ i ∈ S, P i → Q i → R i)
    (hp : (SqCgFail S P).card ≤ e) (hq : (SqCgFail S Q).card ≤ f) :
    (SqCgFail S R).card ≤ e + f := by
  refine (card_le_card ?_).trans ((card_union_le (SqCgFail S P) (SqCgFail S Q)).trans
    (Nat.add_le_add hp hq))
  intro i hi
  obtain ⟨his, hir⟩ := SqCgFail_mem.mp hi
  by_cases hip : P i
  · exact mem_union.mpr (Or.inr (SqCgFail_mem.mpr ⟨his, fun hiq => hir (h i his hip hiq)⟩))
  · exact mem_union.mpr (Or.inl (SqCgFail_mem.mpr ⟨his, hip⟩))

lemma SqCgFail_witness (hp : (SqCgFail S P).card ≤ e) (he : e < S.card) :
    ∃ i ∈ S, P i := by
  by_contra! h
  have hs : S ⊆ SqCgFail S P := fun i hi => SqCgFail_mem.mpr ⟨hi, h i hi⟩
  exact he.not_ge ((card_le_card hs).trans hp)

lemma SqCgFail_bound {g : ι → ℝ} {a : ℝ} (hg : ∀ i ∈ S, 0 ≤ g i)
    (hb : ∀ i ∈ S, ¬ P i → a ≤ g i) :
    ((SqCgFail S P).card : ℝ) * a ≤ ∑ i ∈ S, g i := by
  calc
    _ = ∑ _i ∈ SqCgFail S P, a := by simp
    _ ≤ ∑ i ∈ SqCgFail S P, g i := by
      exact sum_le_sum fun i hi => hb i (SqCgFail_mem.mp hi).1 (SqCgFail_mem.mp hi).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i hi _ => hg i hi)

variable {L : ι → ℕ} {ε δ : ℝ} {x y t u : UnitAddCircle}


def SqCgPass (S : Finset ι) (L : ι → ℕ) (x t : UnitAddCircle) (ε : ℝ) (e : ℕ) : Prop :=
  (SqCgFail S fun i => ‖L i • x + t‖ ≤ ε).card ≤ e


def SqCgTest (S : Finset ι) (L : ι → ℕ) (x : UnitAddCircle) (ε : ℝ) (e : ℕ) : Prop :=
  ∃ t : UnitAddCircle, SqCgPass S L x t ε e

lemma SqCgPass_zero (S : Finset ι) (L : ι → ℕ) (hε : 0 ≤ ε) (e : ℕ) :
    SqCgPass S L 0 0 ε e := by
  simp [SqCgPass, SqCgFail, hε]

lemma SqCgPass_neg (hp : SqCgPass S L x t ε e) : SqCgPass S L (-x) (-t) ε e := by
  refine le_trans (card_le_card (SqCgFail_mono ?_)) hp
  intro i _ hi
  rwa [smul_neg, ← neg_add, norm_neg]

lemma SqCgPass_add (hp : SqCgPass S L x t ε e) (hq : SqCgPass S L y u δ f) :
    SqCgPass S L (x+y) (t+u) (ε+δ) (e+f) := by
  apply SqCgFail_union _ hp hq
  intro i _ hi hj
  rw [smul_add, add_add_add_comm]
  exact (norm_add_le _ _).trans (add_le_add hi hj)

lemma SqCgPass_weaken (hp : SqCgPass S L x t ε e) (hw : ε ≤ δ) (hf : e ≤ f) :
    SqCgPass S L x t δ f :=
  (card_le_card (SqCgFail_mono (P := fun i => ‖L i • x + t‖ ≤ ε)
    (fun _ _ hi => hi.trans hw))).trans (hp.trans hf)



theorem SqCgPass_energy (v : ι → UnitAddCircle) (hε : 0 < ε)
    (hv : ∀ i ∈ S, ‖v i‖ ≤ δ)
    (he : (∑ i ∈ S, ‖L i • x + t + v i‖) ≤ e * ε) :
    SqCgPass S L x t (ε+δ) e := by
  let P i := ‖L i • x + t‖ ≤ ε + δ
  have hb : ∀ i ∈ S, ¬P i → ε ≤ ‖L i • x + t + v i‖ := by
    intro i hi h
    change ¬ ‖L i • x + t‖ ≤ ε + δ at h
    have hc := norm_sub_le (L i • x + t + v i) (v i)
    rw [add_sub_cancel_right] at hc
    exact le_of_not_gt fun hlt => h (hc.trans (add_le_add hlt.le (hv i hi)))
  have ht := SqCgFail_bound (g := fun i => ‖L i • x + t + v i‖)
    (fun _ _ => norm_nonneg _) hb
  have hcard := le_of_mul_le_mul_right (ht.trans he) hε
  exact Nat.cast_le.mp hcard

lemma SqCgTest_sums {A : Finset UnitAddCircle} (ht : ∀ x ∈ A, SqCgTest S L x ε e) :
    ∀ x ∈ k • A, SqCgTest S L x (k * ε) (k * e) := by
  induction k with
  | zero =>
    simp only [zero_smul, mem_zero, Nat.cast_zero, zero_mul]
    intro x hx
    subst x
    exact ⟨0, SqCgPass_zero S L le_rfl _⟩
  | succ k ih =>
    rw [succ_nsmul, Nat.cast_succ, add_mul, one_mul, Nat.succ_mul]
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_add.mp hx
    obtain ⟨t, hty⟩ := ih _ hy
    obtain ⟨u, huz⟩ := ht _ hz
    exact ⟨t+u, SqCgPass_add hty huz⟩



def SqCgEmpirical (S : Finset ι) (L : ι → ℕ) (B C : ℕ) : Prop :=
  ∀ T : Finset UnitAddCircle, (∀ x ∈ T, (∃ d : ℕ, 0 < d ∧ d ≤ B ∧ d • x = 0) ∧
    SqCgTest S L x (1/100) (S.card / 100)) → T.card ≤ C

lemma SqCgCap_of_empirical {A : Finset UnitAddCircle} {B C : ℕ}
    (ht : ∀ x ∈ A, SqCgTest S L x ε e) (he : k * e ≤ S.card / 100)
    (hw : k * ε ≤ 1/100) (hcp : SqCgEmpirical S L B C) : SqCgCap A k B C := by
  intro T hT hd
  refine hcp T fun x hx => ⟨hd x hx, ?_⟩
  obtain ⟨t, hp⟩ := SqCgTest_sums ht x (hT hx)
  exact ⟨t, SqCgPass_weaken hp hw he⟩

end
end




section
open Finset
open scoped BigOperators Classical

section

variable {I Ω : Type*} {D k : ℕ}

abbrev SqMdCode (D : ℕ) := Fin (D+1) × Fin (D+1) × Fin (D+1)

lemma SqMdCode_card (D : ℕ) : Fintype.card (SqMdCode D) = (D+1)^3 := by
  simp only [SqMdCode, Fintype.card_prod, Fintype.card_fin]; ring

noncomputable def SqMdFrac (a b : ℕ) : UnitAddCircle := ((a / (b:ℝ) * 1 : ℝ) : UnitAddCircle)

def SqMdWindow (u : SqMdCode D) (l : ℤ) : Prop :=
  ‖l • SqMdFrac u.2.1.val u.1.val + SqMdFrac u.2.2.val u.1.val‖ ≤ 1/50

def SqMdVote (u : Fin k → SqMdCode D) (l : ℤ) : Prop :=
  SqAnVote (fun j => SqMdWindow (u j) l)

lemma SqMdCode_pair {x t : UnitAddCircle} {d : ℕ} (hd : 0 < d) (hD : d ≤ D)
    (hx : d • x = 0) (ht : d • t = 0) :
    ∃ c : SqMdCode D, ∀ l, SqMdWindow c l ↔ ‖l • x + t‖ ≤ 1/50 := by
  obtain ⟨m,hm,he⟩ := (AddCircle.nsmul_eq_zero_iff hd).mp hx
  obtain ⟨n,hn,hf⟩ := (AddCircle.nsmul_eq_zero_iff hd).mp ht
  exact ⟨(⟨d,by omega⟩,⟨m,by omega⟩,⟨n,by omega⟩), fun l => by
    simp only [SqMdWindow, SqMdFrac, he, hf]⟩

lemma SqMdCg_center {S : Finset I} {L : I → ℕ} (hn : S.Nonempty)
    {x : UnitAddCircle} (ht : SqCgTest S L x (1/100) (S.card/100))
    {d : ℕ} (hd : d • x = 0) :
    ∃ t : UnitAddCircle, d • t = 0 ∧
      ∑ i ∈ S, SqAnInd (¬ ‖L i • x + t‖ ≤ 1/50) ≤ S.card / (20:ℝ) := by
  obtain ⟨u,hu⟩ := ht
  have hc : S.card / 100 < S.card := Nat.div_lt_self (card_pos.mpr hn) (by norm_num)
  obtain ⟨j,_,hj⟩ := SqCgFail_witness hu hc
  refine ⟨-(L j • x), by rw [smul_neg, smul_comm, hd, smul_zero, neg_zero], ?_⟩
  have h (i : I) (_ : i ∈ S) (hi : ‖L i • x + u‖ ≤ 1/100) :
      ‖L i • x + -(L j • x)‖ ≤ 1/50 := by
    have hh := norm_sub_le (L i • x + u) (L j • x + u)
    rw [add_sub_add_right_eq_sub] at hh
    rw [← sub_eq_add_neg]
    linarith
  have hh := (card_le_card (SqCgFail_mono h)).trans hu
  rw [SqAnSum_ind]
  change ((SqCgFail S (fun i => ‖L i • x + -(L j • x)‖ ≤ 1/50)).card : ℝ) ≤ _
  refine (Nat.cast_le.mpr hh).trans ?_
  have hb : ((S.card/100 : ℕ):ℝ) * 100 ≤ S.card := by
    exact_mod_cast Nat.div_mul_le_self S.card 100
  linarith [Nat.cast_nonneg (α := ℝ) S.card]



theorem SqMdCg_codes {S : Finset I} {L : Ω → ℤ} {X : I → Ω} {Y : I → ℕ}
    (hn : S.Nonempty) (hL : ∀ i ∈ S, L (X i) = (Y i : ℤ)) {T : Finset UnitAddCircle}
    (ht : ∀ x ∈ T, (∃ d : ℕ, 0 < d ∧ d ≤ D ∧ d • x = 0) ∧
      SqCgTest S Y x (1/100) (S.card/100)) :
    ∃ (τ : T → UnitAddCircle) (c : T → SqMdCode D),
      (∀ a l, SqMdWindow (c a) l ↔ ‖l • a.val + τ a‖ ≤ 1/50) ∧
      ∀ a, ∑ i ∈ S, SqAnInd (¬ SqMdWindow (c a) (L (X i))) ≤ S.card / (20:ℝ) := by
  have hs (a : T) : ∃ t : UnitAddCircle, ∃ d : SqMdCode D,
      (∀ l, SqMdWindow d l ↔ ‖l • a.val + t‖ ≤ 1/50) ∧
      ∑ i ∈ S, SqAnInd (¬ SqMdWindow d (L (X i))) ≤ S.card / (20:ℝ) := by
    obtain ⟨⟨b,hb,hc,he⟩,hp⟩ := ht _ a.property
    obtain ⟨t,hh,hq⟩ := SqMdCg_center hn hp he
    obtain ⟨d,hd⟩ := SqMdCode_pair hb hc he hh
    refine ⟨t,d,hd,le_trans (sum_le_sum ?_) hq⟩
    intro i hi
    rw [hd, hL i hi, natCast_zsmul]
  choose τ c hf hg using hs
  exact ⟨τ,c,hf,hg⟩

variable [Fintype I] [Fintype Ω]

def SqMdVoteUpper (L : Ω → ℤ) (M : Ω → Prop) (D k : ℕ) (H : ℝ) (X : I → Ω) : Prop :=
  ∀ c : Fin k → SqMdCode D, SqMdUpper (fun w => M w ∧ SqMdVote c (L w)) H X

theorem SqMdVoteUpper_prob [Nonempty Ω] (I : Type*) [Fintype I] [DecidableEq I]
    (L : Ω → ℤ) (M : Ω → Prop) (D k : ℕ) (H : ℝ) :
    SqAnProb (fun X : I → Ω => ¬SqMdVoteUpper L M D k H X) ≤
      (((D:ℝ) + 1)^3)^k * Real.exp (-H/2) := by
  have h := SqMdUpper_union I
    (fun (c : Fin k → SqMdCode D) w => M w ∧ SqMdVote c (L w)) H
  rw [Fintype.card_fun, Fintype.card_fin, SqMdCode_card, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_add, Nat.cast_one] at h
  exact h

end
end





section
open Finset
open scoped BigOperators Classical

section

variable {I Ω : Type*} [Fintype I] [Fintype Ω] [Nonempty Ω]
  {L : Ω → ℤ} {X : I → Ω} {Y : I → ℕ} {S : Finset I}
  {D k P : ℕ} {r ε H : ℝ} {M : Ω → Prop} {T : Finset UnitAddCircle}

noncomputable def SqMdCountBound (n m k : ℕ) (r ε H : ℝ) : ℝ :=
  2 * n * (4 * (1 / (m:ℝ) + ε) * r + (49/50)^k) + H

lemma SqMdCountBound_anti {m n j : ℕ} (hm : 0 < m) (hmj : m ≤ j) (hr : 0 ≤ r) :
    SqMdCountBound n j k r ε H ≤ SqMdCountBound n m k r ε H := by
  unfold SqMdCountBound
  gcongr

omit [Fintype I] in
lemma SqMdChoose_vote (hn : S.Nonempty) (hL : ∀ i ∈ S, L (X i) = (Y i : ℤ))
    (hk : 0 < k) (hT : T.Nonempty)
    (ht : ∀ x ∈ T, (∃ d : ℕ, 0 < d ∧ d ≤ D ∧ d • x = 0) ∧
      SqCgTest S Y x (1/100) (S.card/100)) :
    ∃ c : Fin k → SqMdCode D,
      S.card ≤ 2 * (S.filter fun i => SqMdVote c (L (X i))).card ∧
      ∀ (M : Ω → Prop) (r ε : ℝ), SqMdBroad L M D r ε →
        SqAnProb (fun w => M w ∧ SqMdVote c (L w)) ≤
          4 * (1 / (T.card:ℝ) + ε) * r + (49/50)^k := by
  obtain ⟨τ,c,hc,hpass⟩ := SqMdCg_codes hn hL ht
  have : Nonempty T := hT.to_subtype
  obtain ⟨y,hy⟩ := SqMdSample_masks (fun a w => SqMdWindow (c a) (L w)) k
  refine ⟨c ∘ y, ?_, ?_⟩
  · have hh := SqAnVote_retain S (fun j i => SqMdWindow (c (y j)) (L (X i))) hk
      (fun j => hpass (y j))
    unfold SqMdVote
    simp only [Function.comp_apply]
    exact_mod_cast hh
  · intro M r ε hb
    refine (hy M).trans (add_le_add ?_ le_rfl)
    apply le_trans (SqAnProb_mono _) (hb T hT (fun a ha => (ht _ ha).1) τ)
    rintro w ⟨hw,hh⟩
    refine ⟨hw, ?_⟩
    unfold SqMdMany
    simp only [hc] at hh
    exact hh



theorem SqMdCommon (hn : S.Nonempty) (hL : ∀ i ∈ S, L (X i) = (Y i : ℤ))
    (hk : 0 < k) (hT : T.Nonempty)
    (ht : ∀ x ∈ T, (∃ d : ℕ, 0 < d ∧ d ≤ D ∧ d • x = 0) ∧
      SqCgTest S Y x (1/100) (S.card/100)) :
    ∃ U ⊆ S, S.card ≤ 2 * U.card ∧
      ∀ (M : Ω → Prop) (r ε H : ℝ), SqMdBroad L M D r ε → SqMdVoteUpper L M D k H X →
        ((U.filter fun i => M (X i)).card:ℝ) ≤
          SqMdCountBound (Fintype.card I) T.card k r ε H := by
  obtain ⟨c,hc,hu⟩ := SqMdChoose_vote hn hL hk hT ht
  let U := S.filter fun i => SqMdVote c (L (X i))
  refine ⟨U,filter_subset _ _,hc,?_⟩
  intro M r ε H hb hv
  let Q (w : Ω) := M w ∧ SqMdVote c (L w)
  have he : ((U.filter fun i => M (X i)).card:ℝ) ≤ SqMdOcc Q X := by
    rw [SqMdOcc_card]
    refine Nat.cast_le.mpr (card_le_card ?_)
    intro i hi
    obtain ⟨hi,hm⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_univ _,hm,(mem_filter.mp hi).2⟩
  exact (he.trans (hv c)).trans (add_le_add
    (mul_le_mul_of_nonneg_left (hu M r ε hb) (by positivity)) le_rfl)



theorem SqMdEmpirical (hL : ∀ i ∈ S, L (X i) = (Y i : ℤ)) (hn : S.Nonempty)
    (hm : ∀ i ∈ S, M (X i)) (hk : 0 < k) (hr : 0 ≤ r)
    (hb : SqMdBroad L M D r ε) (hv : SqMdVoteUpper L M D k H X)
    (hs : 2 * SqMdCountBound (Fintype.card I) (P+1) k r ε H < S.card) :
    SqCgEmpirical S Y D P := by
  intro T ht
  by_contra! h
  have hT : T.Nonempty := card_pos.mp (Nat.zero_le _ |>.trans_lt h)
  obtain ⟨U,hu,hc,hb'⟩ := SqMdCommon hn hL hk hT ht
  have hh := (hb' M r ε H hb hv).trans (SqMdCountBound_anti (Nat.succ_pos P) h hr)
  rw [filter_true_of_mem (fun i hi => hm i (hu hi))] at hh
  have hh' : (S.card:ℝ) ≤ 2 * U.card := by exact_mod_cast hc
  linarith

omit [Fintype I] in
lemma SqMdFilter_mono {U : Finset I} {P Q : I → Prop}
    (h : ∀ i ∈ U, P i → Q i) : ((U.filter P).card : ℝ) ≤ (U.filter Q).card :=
  Nat.cast_le.mpr (card_le_card (fun i hi => mem_filter.mpr
    ⟨(mem_filter.mp hi).1, h i (mem_filter.mp hi).1 (mem_filter.mp hi).2⟩))


theorem SqMdMeeting {A : Type*} {hit : A → Ω → Prop}
    (hL : ∀ i ∈ S, L (X i) = (Y i : ℤ)) (hn : S.Nonempty)
    (hm : ∀ i ∈ S, M (X i)) (hk : 0 < k)
    (hb : ∀ a, SqMdBroad L (fun w => M w ∧ hit a w) D r ε)
    (hv : ∀ a, SqMdVoteUpper L (fun w => M w ∧ hit a w) D k H X)
    (hT : T.Nonempty)
    (ht : ∀ x ∈ T, (∃ d : ℕ, 0 < d ∧ d ≤ D ∧ d • x = 0) ∧
      SqCgTest S Y x (1/100) (S.card/100)) :
    ∃ U ⊆ S, S.card ≤ 2 * U.card ∧ ∀ a,
      ((U.filter fun i => hit a (X i)).card:ℝ) ≤
        SqMdCountBound (Fintype.card I) T.card k r ε H := by
  obtain ⟨U,hu,hc,hh⟩ := SqMdCommon hn hL hk hT ht
  refine ⟨U,hu,hc,fun a => ?_⟩
  let N (w : Ω) := M w ∧ hit a w
  have hN := hh N _ _ _ (hb a) (hv a)
  refine le_trans (SqMdFilter_mono (Q := fun i => N (X i)) ?_) hN
  exact fun i hi hp => ⟨hm i (hu hi),hp⟩

end
end




section
open Finset
open scoped BigOperators ComplexConjugate Classical

section

variable {N : ℕ}

lemma SqMdTail_sum {f : ℕ → ℝ} (h₀ : f 0 ≤ 1) (hf : ∀ k < N, f k * (k:ℝ)^2 ≤ 8) :
    (∑ k ∈ range N, f k) ≤ 48 := by
  let g (k : ℕ) := 48 / ((k:ℝ) + 1)
  have he (k : ℕ) (hk : k < N) : f k ≤ g k - g (k+1) := by
    rcases k.eq_zero_or_pos with rfl | hp
    · norm_num [g]
      linarith
    have hh : (1:ℝ) ≤ k := by exact_mod_cast hp
    have hm : ((k:ℝ)+1) * (k+1+1) ≤ 6 * (k:ℝ)^2 := by nlinarith
    unfold g
    rw [Nat.cast_add, Nat.cast_one]
    by_cases h : 0 ≤ f k
    · field_simp
      linarith [hf k hk, mul_le_mul_of_nonneg_left hm h]
    · refine (not_le.mp h).le.trans (sub_nonneg.mpr ?_)
      gcongr; linarith
  calc
    _ ≤ ∑ k ∈ range N, (g k - g (k+1)) :=
      sum_le_sum (fun k hk => he k (mem_range.mp hk))
    _ = g 0 - g N := sum_range_sub' g N
    _ ≤ 48 := by
      have hh : g 0 = 48 := by norm_num [g]
      rw [hh]
      exact sub_le_self _ (by unfold g; positivity)

lemma SqMdRow_sum (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k)
    (g : ℕ → ℕ → ℝ) (h₁ : ∀ i j, g (i+j) i = f j)
    (h₂ : ∀ i j, g i (i+j) = f j) (i : ℕ) (hi : i < N) :
    (∑ j ∈ range N, g i j) ≤ 2 * ∑ j ∈ range N, f j := by
  have hn : N = i + (N - i) := (Nat.add_sub_of_le hi.le).symm
  have ha : (∑ j ∈ range i, g i j) ≤ ∑ j ∈ range N, f j := by
    rw [← sum_range_reflect (g i) i]
    calc
      _ = ∑ j ∈ range i, f (j+1) := by
        apply sum_congr rfl
        intro j hj
        have h := mem_range.mp hj
        have he : i - 1 - j + (j+1) = i := by omega
        have hh := h₁ (i - 1 - j) (j+1)
        rw [he] at hh
        exact hh
      _ ≤ ∑ j ∈ range (i+1), f j := by
        rw [sum_range_succ']
        exact le_add_of_nonneg_right (hf 0)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono hi) (fun _ _ _ => hf _)
  have hb : (∑ j ∈ range (N-i), g i (i+j)) ≤ ∑ j ∈ range N, f j := by
    simp_rw [h₂]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ _)) (fun _ _ _ => hf _)
  conv_lhs => rw [hn, sum_range_add]
  rw [two_mul]
  exact add_le_add ha hb

variable {Ω : Type*} [Fintype Ω]

noncomputable def SqMdFreq (x : Ω → UnitAddCircle) (k : ℕ) : ℝ :=
  ‖𝔼 w, SqMdE (k • x w)‖

lemma SqMdFejer_row (x : Ω → UnitAddCircle)
    (i : Fin N) :
    (𝔼 j : Fin N, ‖𝔼 w, SqMdE (i.val • x w - j.val • x w)‖) ≤
      (2 * ∑ k ∈ range N, SqMdFreq x k) / (N:ℝ) := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, Fin.sum_univ_eq_sum_range
    (fun j => ‖𝔼 w, SqMdE (i.val • x w - j • x w)‖)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hs : ∀ i j : ℕ, ‖𝔼 w, SqMdE ((i+j) • x w - i • x w)‖ = SqMdFreq x j := by
    intro i j
    simp only [add_smul, add_sub_cancel_left, SqMdFreq]
  have ht : ∀ i j : ℕ, ‖𝔼 w, SqMdE (i • x w - (i+j) • x w)‖ = SqMdFreq x j := by
    intro i j
    simp only [add_smul, sub_add_cancel_left, SqMdE_neg, ← SqMdExpectConj, Complex.norm_conj,
      SqMdFreq]
  exact SqMdRow_sum (SqMdFreq x) (fun _ => norm_nonneg _)
    (fun i j => ‖𝔼 w, SqMdE (i • x w - j • x w)‖) hs ht _ i.isLt

lemma SqMdFejer_identity (N : ℕ) (x : Ω → UnitAddCircle) :
    ((𝔼 w, ‖SqMdDir N (x w)‖^2 : ℝ) : ℂ) =
      𝔼 i : Fin N, 𝔼 j : Fin N, 𝔼 w, SqMdE (i.val • x w - j.val • x w) := by
  simp only [Complex.ofReal_expect, SqMdDir, SqMdExpectNormSq, SqMdE_sub]
  rw [expect_comm]
  exact expect_congr rfl fun _ _ => expect_comm _ _ _

theorem SqMdFejer_second (hN : 0 < N) (x : Ω → UnitAddCircle) :
    (𝔼 w, ‖SqMdDir N (x w)‖^2) ≤ (2 * ∑ k ∈ range N, SqMdFreq x k) / (N:ℝ) := by
  have : NeZero N := ⟨hN.ne'⟩
  have hnn : 0 ≤ 𝔼 w, ‖SqMdDir N (x w)‖^2 := by positivity
  calc
    _ = ‖((𝔼 w, ‖SqMdDir N (x w)‖^2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
    _ ≤ _ := by
      rw [SqMdFejer_identity]
      apply (SqMdExpectNorm _).trans
      refine expect_le univ_nonempty fun i _ => ?_
      exact (SqMdExpectNorm _).trans (SqMdFejer_row x i)

lemma SqMdFejer_peak (hN : 0 < N) {t : ℝ} (ht : 16 * N * |t| ≤ 1) :
    1 ≤ 4 * ‖SqMdDir N (t : UnitAddCircle)‖^2 := by
  have : NeZero N := ⟨hN.ne'⟩
  have h : ‖SqMdDir N (t : UnitAddCircle) - 1‖ ≤ 1/2 := by
    unfold SqMdDir
    conv_lhs => arg 1; rhs; rw [← Fintype.expect_const (ι := Fin N) (1:ℂ)]
    rw [← expect_sub_distrib]
    apply (SqMdExpectNorm _).trans
    refine expect_le univ_nonempty fun i _ => ?_
    rw [← AddCircle.coe_nsmul]
    apply (SqMdE_dist_upper _).trans
    rw [nsmul_eq_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hi : (i.val : ℝ) ≤ N := by exact_mod_cast i.isLt.le
    linarith [mul_le_mul_of_nonneg_right hi (abs_nonneg t)]
  have he := norm_sub_norm_le (1:ℂ) (SqMdDir N (t : UnitAddCircle))
  rw [norm_one, norm_sub_rev] at he
  nlinarith [sq_nonneg (‖SqMdDir N (t : UnitAddCircle)‖ - 1/2)]


theorem SqMdFejer [Nonempty Ω] (hN : 0 < N) (x : Ω → ℝ) (P : Ω → Prop)
    (hp : ∀ w, P w → 16 * N * |x w| ≤ 1)
    (hf : ∀ k < N, SqMdFreq (fun w => (x w : UnitAddCircle)) k * (k:ℝ)^2 ≤ 8) :
    (𝔼 w, SqMdInd (P w)) ≤ 384 / (N:ℝ) := by
  let v (w : Ω) : UnitAddCircle := x w
  have h₀ : SqMdFreq v 0 ≤ 1 := by simp [SqMdFreq, SqMdE_zero]
  have hs := SqMdTail_sum h₀ hf
  calc
    _ ≤ 𝔼 w, 4 * ‖SqMdDir N (v w)‖^2 := by
      refine expect_le_expect fun w _ => ?_
      by_cases hw : P w
      · rw [SqMdInd_one hw]
        exact SqMdFejer_peak hN (hp w hw)
      · rw [SqMdInd_zero hw]; positivity
    _ = 4 * 𝔼 w, ‖SqMdDir N (v w)‖^2 := (mul_expect ..).symm
    _ ≤ 4 * ((2 * ∑ k ∈ range N, SqMdFreq v k) / (N:ℝ)) :=
      mul_le_mul_of_nonneg_left (SqMdFejer_second hN v) (by norm_num)
    _ ≤ _ := by rw [← mul_div_assoc]; gcongr; linarith

end
end
