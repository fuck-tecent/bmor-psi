import Conjectures.Cuts.Refutee5fac875bf3e33f4b59347cb.Part003

section
open Finset
open scoped BigOperators Classical

section

variable {W Ω K A I : Type*} [Fintype W] [DecidableEq W] [Fintype Ω] [Nonempty Ω]
  [Fintype K] [Fintype A] [Nonempty A] [Fintype I] [DecidableEq I]
  {t C D m B : ℕ} {γ R : ℝ} {a N : K → ℕ} {c : K → ℤ}
  {ρ : A → ℤ} {level : Ω → K}
  {obs : ∀ l, Ω → (I → SqMdDraw A B) × Fin (N l)}
  {X : W → Ω} {Y : W → ℕ} {S : Finset W}

def SqMdAllLarge (level : Ω → K) (L : K → Ω → ℤ) (hit : K → A → Ω → Prop)
    (t q D : ℕ) (R : ℝ) (X : W → Ω) : Prop :=
  ∀ (l : K) (S : Finset W) (Y : W → ℕ), (t:ℝ)^(895/1000:ℝ) ≤ S.card →
    (∀ i ∈ S, level (X i) = l) → (∀ i ∈ S, L l (X i) = (Y i : ℤ)) →
    SqMdLargeTests S Y (fun v i => hit l v (X i)) D (SqMdCap t) (SqMdMeetingBound t q R)

omit [Fintype W] [DecidableEq W] [Fintype A] [Nonempty A] in
lemma SqMdLargeTests_mono {f g : ℕ → ℝ} {hit : A → W → Prop}
    (h : SqMdLargeTests S Y hit D t f) (hg : ∀ j, f j ≤ g j) :
    SqMdLargeTests S Y hit D t g := by
  refine ⟨h.1,fun T hn ht => ?_⟩
  obtain ⟨U,hu,hc,hm⟩ := h.2 T hn ht
  exact ⟨U,hu,hc,fun v => (hm v).trans (hg _)⟩

omit [DecidableEq W] in
theorem SqMdAllLarge_of_good (h : SqMdPopulation ρ m (t^C) γ level obs a)
    (hp : 0 < t) (hd : D*D ≤ t^C)
    (hr : SqMdLargeScale t (Fintype.card W) (Fintype.card K) (Fintype.card A) (Fintype.card I) C R)
    (hg : SqMdLevelGood level (SqMdLocal ρ m a c obs) (SqMdMeets obs)
      D (SqMdVotes t) (SqMdSlack t) X) :
    SqMdAllLarge level (SqMdLocal ρ m a c obs) (SqMdMeets obs)
      t (Fintype.card I) D R X := by
  intro l S Y hs hm hl
  have hn : S.Nonempty := card_pos.mp (by
    exact_mod_cast (show (0:ℝ) < S.card from lt_of_lt_of_le (by positivity) hs))
  have hN := lt_of_lt_of_le (pow_pos (SqMdReady_pos h.ready) _) (h.lengths l)
  have he := SqMdError_prog (SqMdReady_pos h.ready) (h.lengths l)
  exact SqMdLargeTests_mono (SqMdLarge_level h.strata h.spread h.ready.digits hd h.ready.energy
    (SqMdError_nonneg _) (SqMdReady_word h.ready le_rfl) hr.votes hg l
    (h.units l) hN he hn hm hl (hr.cap.trans_le hs)) hr.meetings

theorem SqMdAllLarge_prob (W : Type*) [Fintype W] [DecidableEq W]
    (h : SqMdPopulation ρ m (t^C) γ level obs a) (c : K → ℤ)
    (hp : 0 < t) (hd : D*D ≤ t^C)
    (hr : SqMdLargeScale t (Fintype.card W) (Fintype.card K) (Fintype.card A) (Fintype.card I) C R)
    (he : Fintype.card K * ((1+(Fintype.card A:ℝ)) *
      ((((D:ℝ)+1)^3)^SqMdVotes t * Real.exp (-(SqMdSlack t)/2))) ≤ SqMdRationalErr t) :
    SqAnProb (fun X : W → Ω =>
      ¬ SqMdAllLarge level (SqMdLocal ρ m a c obs) (SqMdMeets obs)
        t (Fintype.card I) D R X) ≤ SqMdRationalErr t :=
  (SqAnProb_mono (fun _ hx => mt (SqMdAllLarge_of_good h hp hd hr) hx)).trans
    ((SqMdLevelGood_prob W level _ _ D (SqMdVotes t) (SqMdSlack t)).trans he)

end
end




section
open Finset
open scoped BigOperators Classical

section

variable {W Ω K A I E : Type*} [Fintype W] [DecidableEq W] [Fintype Ω] [Nonempty Ω]
  [Fintype K] [Fintype A] [Nonempty A] [Fintype I] [DecidableEq I]
  [AddCommGroup E] [Module ℝ E] [Module.Finite ℝ E] {C p y m B : ℕ} {γ r U t s : ℝ}
  {a N : K → ℕ} {c : K → ℤ} {ρ : A → ℤ} {level : Ω → K}
  {obs : ∀ l, Ω → (I → SqMdDraw A B) × Fin (N l)}
  {M : Ω → Prop} {S : Finset K} {b : K → ℤ} {V : Ω → E} {v : A → E}



def SqMdPrimeBudget (u r t U : ℝ) (B : ℕ) : Prop :=
  u ≤ U ∧ 0 ≤ r ∧ 2097152 * u * (r + 1/B) ≤ t/800

def SqMdRegular (M : Ω → Prop) (V : Ω → E) (p y l z B : ℕ) (r t U : ℝ)
    (X : W → Ω) : Prop :=
  (SqMdExposure (Fintype.card W) l z (SqCgOrder p y) ≤ t/100 → SqMdOcc M X ≤ t/20) ∧
  (p.Prime → ¬ p ∣ y → SqMdPrimeBudget (SqMdExposure (Fintype.card W) l z p) r t U B →
    ∀ f, SqMdOcc (SqMdRealMask M V r f) X ≤ t/200)

noncomputable def SqMdRegularErr (d : ℕ) (U t s : ℝ) :=
  Real.exp (-(t/200)/2) + SqMdVCFailure d (2*U) (t/200) s (t/200)

lemma SqMdRegularErr_nonneg (d : ℕ) (U t s : ℝ) : 0 ≤ SqMdRegularErr d U t s := by
  unfold SqMdRegularErr SqMdVCFailure
  positivity

omit [Nonempty Ω] in
lemma SqMdUnion_pair (P Q : Ω → Prop) :
    SqAnProb (fun w => P w ∨ Q w) ≤ SqAnProb P + SqAnProb Q := by
  unfold SqAnProb
  rw [← expect_add_distrib]
  exact expect_le_expect fun _ _ => SqAnInd_or _ _

omit [Module.Finite ℝ E] [Nonempty Ω] [DecidableEq W] in
lemma SqMdRegular_of_upper {l z : ℕ} {X : W → Ω}
    (ht : 0 < t) (hM : Fintype.card W * SqAnProb M ≤
      2 * SqMdExposure (Fintype.card W) l z (SqCgOrder p y))
    (hX : SqMdUpper M (t/200) X)
    (hV : p.Prime → ¬ p ∣ y → SqMdPrimeBudget (SqMdExposure (Fintype.card W) l z p) r t U B →
      ¬ SqMdOvershoot (SqMdRealMask M V r) (t/200) X) :
    SqMdRegular M V p y l z B r t U X := by
  constructor
  · intro hm
    unfold SqMdUpper at hX
    linarith
  · intro hp hy h f
    exact le_of_not_gt fun hh => hV hp hy h ⟨f,hh.le⟩

theorem SqMdRegular_prob (W : Type*) [Fintype W] [DecidableEq W]
    (h : SqMdPopulation ρ m C γ level obs a) (hp : 0 < p) (hc : p ≤ C)
    (hm : SqMdConstraint M level S (SqMdLocal ρ m a c obs) b p y)
    (hv : ∀ w, V w = SqMdEval v (obs (level w) w).1)
    (ht : 0 < t) (hs : 0 ≤ s) (U r : ℝ) :
    SqAnProb (fun X : W → Ω =>
      ¬ SqMdRegular M V p y (Fintype.card K) S.card B r t U X) ≤
      SqMdRegularErr (Module.finrank ℝ E) U t s := by
  let G := p.Prime ∧ ¬ p ∣ y ∧
    SqMdPrimeBudget (SqMdExposure (Fintype.card W) (Fintype.card K) S.card p) r t U B
  let P (X : W → Ω) := ¬ SqMdUpper M (t/200) X
  let Q (X : W → Ω) := G ∧ SqMdOvershoot (SqMdRealMask M V r) (t/200) X
  have hc' := SqMdPopulation_class h (Fintype.card W) hp hc hm
  have hi (X : W → Ω)
      (hx : ¬ SqMdRegular M V p y (Fintype.card K) S.card B r t U X) : P X ∨ Q X := by
    by_cases hX : SqMdUpper M (t/200) X
    · right
      by_contra hn
      exact hx (SqMdRegular_of_upper ht hc' hX (fun h₁ h₂ h₃ h₄ => hn ⟨⟨h₁,h₂,h₃⟩,h₄⟩))
    exact Or.inl hX
  refine (SqAnProb_mono hi).trans ((SqMdUnion_pair P Q).trans
    (add_le_add (SqMdUpper_prob W M (t/200)) ?_))
  by_cases hg : G
  · obtain ⟨hp',hy,hu,hr,hb⟩ := hg
    rw [SqMdClass_prime hp' hy] at hc'
    have hU := hc'.trans (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2))
    refine (SqAnProb_mono (fun _ hx => hx.2)).trans (SqMdVC_prob hU hs
      (show 0 < t/200 by positivity) (fun f => ?_) (t/200))
    exact (SqMdPopulation_slab h (Fintype.card W) hp' hy hc hm hv hr f).trans
      (hb.trans (le_of_eq (by ring)))
  · have hh (X : W → Ω) : ¬ Q X := fun hh => hg hh.1
    simp only [SqAnProb, SqAnInd_false (hh _), expect_const_zero]
    unfold SqMdVCFailure
    positivity

end
end




section
open Finset
open scoped BigOperators Classical

section

variable {W Ω K A I E : Type*} [Fintype W] [DecidableEq W] [Fintype Ω] [Nonempty Ω]
  [Fintype K] [Fintype A] [Nonempty A] [Fintype I] [DecidableEq I]
  [AddCommGroup E] [Module ℝ E] [Module.Finite ℝ E] {C p y m B : ℕ} {γ U t s : ℝ}
  {a N : K → ℕ} {c : K → ℤ} {ρ : A → ℤ} {level : Ω → K}
  {obs : ∀ l, Ω → (I → SqMdDraw A B) × Fin (N l)}
  {V : Ω → E} {v : A → E}



def SqMdMask (level : Ω → K) (L : K → Ω → ℤ) (d : K → K → ℕ)
    (j : K) (S : Finset K) (p y : ℕ) (w : Ω) : Prop :=
  level w ∈ S ∧ (p:ℤ) ∣ d j (level w) * L (level w) w - y

def SqMdClassTests (level : Ω → K) (L : K → Ω → ℤ) (d : K → K → ℕ)
    (V : Ω → E) (C B : ℕ) (R t U : ℝ) (X : W → Ω) : Prop :=
  ∀ (j : K) (S : Finset K) (p y : ℕ), 0 < p → p ≤ C → y ≤ C →
    SqMdRegular (SqMdMask level L d j S p y) V p y (Fintype.card K) S.card B
      (R*p/t) t U X

abbrev SqMdTestIndex (K : Type*) (C : ℕ) := K × Finset K × Fin C × Fin (C+1)

noncomputable def SqMdTestCount (l C : ℕ) : ℝ :=
  l * (2^l * ((C:ℝ)*(C+1)))

lemma SqMdTestIndex_card (K : Type*) [Fintype K] (C : ℕ) :
    (Fintype.card (SqMdTestIndex K C):ℝ) = SqMdTestCount (Fintype.card K) C := by
  simp only [SqMdTestIndex, SqMdTestCount, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_finset, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]

omit [Fintype K] in
lemma SqMdTestIndex_all {Q : K → Finset K → ℕ → ℕ → Prop} :
    (∀ j S p y, 0 < p → p ≤ C → y ≤ C → Q j S p y) ↔
      ∀ z : SqMdTestIndex K C, Q z.1 z.2.1 (z.2.2.1.val+1) z.2.2.2.val := by
  constructor
  · intro h z
    exact h _ _ _ _ (by omega) z.2.2.1.isLt (by omega)
  · intro h j S p y hp hc hy
    simpa only [Nat.sub_add_cancel hp] using
      h (j,S,⟨p-1,by omega⟩,⟨y,by omega⟩)

theorem SqMdClassTests_prob (W : Type*) [Fintype W] [DecidableEq W]
    (h : SqMdPopulation ρ m C γ level obs a) (c : K → ℤ) (d : K → K → ℕ)
    (hv : ∀ w, V w = SqMdEval v (obs (level w) w).1)
    (ht : 0 < t) (hs : 0 ≤ s) (U R : ℝ) :
    SqAnProb (fun X : W → Ω =>
      ¬ SqMdClassTests level (SqMdLocal ρ m a c obs) d V C B R t U X) ≤
      SqMdTestCount (Fintype.card K) C * SqMdRegularErr (Module.finrank ℝ E) U t s := by
  let L := SqMdLocal ρ m a c obs
  let Q (X : W → Ω) (j : K) (S : Finset K) (p y : ℕ) :=
    SqMdRegular (SqMdMask level L d j S p y) V p y (Fintype.card K) S.card B (R*p/t) t U X
  let P (z : SqMdTestIndex K C) (X : W → Ω) :=
    ¬ Q X z.1 z.2.1 (z.2.2.1.val+1) z.2.2.2.val
  have he (X : W → Ω) : (¬ SqMdClassTests level L d V C B R t U X) → ∃ z, P z X := by
    intro hn
    by_contra! h'
    exact hn (SqMdTestIndex_all.mpr fun z => by_contra fun hh => h' z hh)
  rw [← SqMdTestIndex_card K]
  refine (SqAnProb_mono he).trans (SqAnProb_union_le P fun z => ?_)
  exact SqMdRegular_prob W h (Nat.succ_pos _) z.2.2.1.isLt
    (S := z.2.1) (c := c) (b := fun l => (d z.1 l:ℤ)) (y := z.2.2.2.val)
    (M := SqMdMask level L d z.1 z.2.1 (z.2.2.1.val+1) z.2.2.2.val)
    (fun _ hm => hm) hv ht hs U _

end
end




section
open Finset

section
variable {ι G : Type*} [AddCommGroup G]


noncomputable def SqAmSumset (v : ι → G) (T : Finset ι) : Finset G := by
  classical
  exact T.powerset.image (fun A => A.sum v)


def SqAmRep (v : ι → G) (T : Finset ι) (b : ℕ) (x : G) : Prop :=
  ∃ c : ι → ℤ, (∀ i ∈ T, |c i| ≤ (b : ℤ)) ∧ ∑ i ∈ T, c i • v i = x


def SqAmCovers (v : ι → G) (T U : Finset ι) (b : ℕ) : Prop :=
  U ⊆ T ∧ ∀ x, SqAmRep v U b x → SqAmRep v T 1 x

variable {v : ι → G} {T U D : Finset ι} {b k : ℕ} {x y : G}

lemma SqAmSumset_mono (v : ι → G) (h : U ⊆ T) :
    SqAmSumset v U ⊆ SqAmSumset v T := by
  classical
  exact image_subset_image (powerset_mono.mpr h)

lemma SqAmSumset_nonempty (v : ι → G) (T : Finset ι) :
    (SqAmSumset v T).Nonempty := by
  classical
  exact ⟨_, mem_image_of_mem _ (mem_powerset.mpr (empty_subset T))⟩

lemma SqAmRep_zero (v : ι → G) (T : Finset ι) (b : ℕ) :
    SqAmRep v T b 0 :=
  ⟨fun _ => 0, by simp, by simp⟩

lemma SqAmRep_mono (h : U ⊆ T) (hx : SqAmRep v U b x) : SqAmRep v T b x := by
  classical
  obtain ⟨c, hc, rfl⟩ := hx
  refine ⟨fun i => if i ∈ U then c i else 0, ?_, ?_⟩
  · intro i _
    by_cases hi : i ∈ U
    · simpa [hi] using hc i hi
    · simp [hi]
  · rw [← sum_subset h (f := fun i => (if i ∈ U then c i else 0) • v i)
      (fun i _ hi => by simp [hi])]
    exact sum_congr rfl fun i hi => by simp [hi]

lemma SqAmCovers_mono (ht : SqAmCovers v T U b) (h : D ⊆ U) : SqAmCovers v T D b :=
  ⟨h.trans ht.1, fun x hx => ht.2 x (SqAmRep_mono h hx)⟩

lemma SqAmRep_add (hx : SqAmRep v T b x) (hy : SqAmRep v T k y) :
    SqAmRep v T (b+k) (x+y) := by
  obtain ⟨c, hc, rfl⟩ := hx
  obtain ⟨d, hd, rfl⟩ := hy
  refine ⟨fun i => c i + d i, ?_, ?_⟩
  · intro i hi
    rw [Nat.cast_add]
    exact (abs_add_le ..).trans (add_le_add (hc i hi) (hd i hi))
  · simp only [add_smul, sum_add_distrib]

lemma SqAmRep_split (hx : SqAmRep v T (b+k) x) :
    ∃ y z, SqAmRep v T b y ∧ SqAmRep v T k z ∧ x = y+z := by
  obtain ⟨c, hc, rfl⟩ := hx
  let d (i : ι) : ℤ := min (b : ℤ) (max (-(b : ℤ)) (c i))
  refine ⟨_, _, ⟨d, ?_, rfl⟩, ⟨fun i => c i - d i, ?_, rfl⟩, ?_⟩
  · intro i _
    rw [abs_le]
    dsimp only [d]
    omega
  · intro i hi
    have := abs_le.mp (hc i hi)
    rw [abs_le]
    dsimp only [d]
    omega
  · simp only [sub_smul, sum_sub_distrib]
    abel

lemma SqAmRep_join [DecidableEq ι] (h : D ⊆ T) (hx : SqAmRep v D b x)
    (hy : SqAmRep v (T \ D) b y) : SqAmRep v T b (x+y) := by
  obtain ⟨c, hc, rfl⟩ := hx
  obtain ⟨d, hd, rfl⟩ := hy
  let a (i : ι) := if i ∈ D then c i else d i
  refine ⟨a, ?_, ?_⟩
  · intro i hi
    by_cases hj : i ∈ D
    · simpa [a, hj] using hc i hj
    · simpa [a, hj] using hd i (mem_sdiff.mpr ⟨hi,hj⟩)
  · rw [← sum_sdiff h (f := fun i => a i • v i), add_comm]
    exact congrArg₂ (· + ·) (sum_congr rfl fun i hi => by simp [a, hi])
      (sum_congr rfl fun i hi => by simp [a, (mem_sdiff.mp hi).2])

lemma SqAmRep_one_iff :
    SqAmRep v T 1 x ↔ ∃ A ⊆ T, ∃ B ⊆ T, A.sum v - B.sum v = x := by
  classical
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨T.filter (fun i => c i = 1), filter_subset _ _,
      T.filter (fun i => c i = -1), filter_subset _ _, ?_⟩
    rw [sum_filter, sum_filter, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    have := abs_le.mp (hc i hi)
    have h : c i = -1 ∨ c i = 0 ∨ c i = 1 := by omega
    rcases h with h | h | h <;> simp [h]
  · rintro ⟨A, hA, B, hB, rfl⟩
    let d (C : Finset ι) (i : ι) : ℤ := if i ∈ C then 1 else 0
    have val (C : Finset ι) (hC : C ⊆ T) : ∑ i ∈ T, d C i • v i = C.sum v := by
      rw [← sum_subset hC (f := fun i => d C i • v i)
        (fun i _ hi => by simp [d, hi])]
      exact sum_congr rfl fun i hi => by simp [d, hi]
    refine ⟨fun i => d A i - d B i, ?_, ?_⟩
    · intro i _
      dsimp only [d]
      split_ifs <;> norm_num
    · simp only [sub_smul, sum_sub_distrib, val A hA, val B hB]


lemma SqAmRep_complement [DecidableEq ι] {F : Finset (Finset ι)} {g : G}
    (hf : ∀ A ∈ F, A ⊆ T ∧ A.sum v = g) (hs : F.Shatters D)
    (hx : SqAmRep v D 1 x) : SqAmRep v (T \ D) 1 x := by
  obtain ⟨A, hA, B, hB, rfl⟩ := SqAmRep_one_iff.mp hx
  obtain ⟨P, hp, tP⟩ := hs hA
  obtain ⟨Q, hq, tQ⟩ := hs hB
  have out (Z : Finset ι) (hz : Z ∈ F) : Z \ D ⊆ T \ D :=
    fun i hi => mem_sdiff.mpr ⟨(hf Z hz).1 (mem_sdiff.mp hi).1, (mem_sdiff.mp hi).2⟩
  have split (Z : Finset ι) (hz : Z ∈ F) : (Z \ D).sum v + (D ∩ Z).sum v = g := by
    rw [inter_comm, add_comm, sum_inter_add_sum_sdiff, (hf Z hz).2]
  refine SqAmRep_one_iff.mpr ⟨Q \ D, out Q hq, P \ D, out P hp, ?_⟩
  rw [← tP, ← tQ]
  have e := (split Q hq).trans (split P hp).symm
  exact sub_eq_sub_iff_add_eq_add.mpr (e.trans (add_comm _ _))


lemma SqAmRep_scale {S : Finset ι}
    (ht : ∀ z, SqAmRep v D 1 z → SqAmRep v S 1 z) (hx : SqAmRep v D b x) :
    SqAmRep v S b x := by
  induction b generalizing x with
  | zero =>
    obtain ⟨c, hc, rfl⟩ := hx
    have hz : (∑ i ∈ D, c i • v i) = 0 := by
      apply sum_eq_zero
      intro i hi
      have := abs_le.mp (hc i hi)
      rw [show c i = 0 by omega, zero_smul]
    rw [hz]
    exact SqAmRep_zero ..
  | succ b ih =>
    obtain ⟨y,z,hy,hz,rfl⟩ := SqAmRep_split (b := b) (k := 1) hx
    exact SqAmRep_add (ih hy) (ht z hz)


theorem SqAm_many_steps (v : ι → G) (T : Finset ι) :
    ∃ C : Finset (Finset ι), 2^T.card ≤ (SqAmSumset v T).card * C.card ∧
      ∀ D ∈ C, D ⊆ T ∧ ∀ b x, SqAmRep v D (2*b) x → SqAmRep v T b x := by
  classical
  let S := SqAmSumset v T
  let fib (g : G) := T.powerset.filter (fun A => A.sum v = g)
  obtain ⟨g, _, hmax⟩ := S.exists_max_image (fun g => (fib g).card)
    (SqAmSumset_nonempty v T)
  refine ⟨(fib g).shatterer, ?_, ?_⟩
  · calc
      _ = T.powerset.card := (card_powerset T).symm
      _ = ∑ z ∈ S, (fib z).card := card_eq_sum_card_image
        (fun A : Finset ι => A.sum v) T.powerset
      _ ≤ ∑ _ ∈ S, (fib g).card := sum_le_sum hmax
      _ = S.card * (fib g).card := by simp
      _ ≤ _ := Nat.mul_le_mul_left _ (card_le_card_shatterer _)
  · intro D hD
    have hs := mem_shatterer.mp hD
    have hf : ∀ A ∈ fib g, A ⊆ T ∧ A.sum v = g := by
      intro A h
      obtain ⟨ha,e⟩ := mem_filter.mp h
      exact ⟨mem_powerset.mp ha,e⟩
    obtain ⟨A,ha,hd⟩ := hs.exists_superset
    have h := hd.trans (hf A ha).1
    refine ⟨h, ?_⟩
    intro b x hx
    rw [two_mul] at hx
    obtain ⟨y,z,hy,hz,rfl⟩ := SqAmRep_split hx
    exact SqAmRep_join h hy (SqAmRep_scale (fun _ => SqAmRep_complement hf hs) hz)

end
end




section
open Finset

section
variable {ι κ G : Type*} [AddCommGroup G]


noncomputable def SqAmDelta (w : ι → ℝ) (T D : Finset ι) : ℝ :=
  2 * D.sum w - T.sum w

lemma SqAm_exp_sum_delta (T : Finset ι) (w : ι → ℝ) (u : ℝ) :
    ∑ D ∈ T.powerset, Real.exp (u * SqAmDelta w T D) =
      ∏ i ∈ T, (Real.exp (u * w i) + Real.exp (-(u * w i))) := by
  classical
  rw [prod_add (fun i => Real.exp (u * w i)) (fun i => Real.exp (-(u * w i)))]
  apply sum_congr rfl
  intro D hD
  rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add, sum_neg_distrib,
    ← mul_sum, ← mul_sum]
  unfold SqAmDelta
  rw [← sum_sdiff (mem_powerset.mp hD) (f := w)]
  congr 1
  ring

lemma SqAm_exp_bound (T : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ T, |w i| ≤ 1) (u : ℝ) :
    ∑ D ∈ T.powerset, Real.exp (u * SqAmDelta w T D) ≤
      (2 : ℝ)^T.card * Real.exp (T.card * (u^2/2)) := by
  rw [SqAm_exp_sum_delta]
  calc
    _ ≤ ∏ _i ∈ T, (2 * Real.exp (u^2/2)) := by
      refine prod_le_prod₀ (fun i _ => by positivity) ?_
      intro i hi
      have ha : |u * w i| ≤ |u| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hw i hi)
      have hs : (u * w i)^2 ≤ u^2 := sq_le_sq.mpr ha
      calc
        _ = 2 * Real.cosh (u * w i) := by rw [Real.cosh_eq]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left ((Real.cosh_le_exp_half_sq _).trans
          (Real.exp_le_exp.mpr (by linarith))) (by norm_num)
    _ = _ := by rw [prod_const, mul_pow, Real.exp_nat_mul]



theorem SqAm_simultaneous (T : Finset ι) (C : Finset (Finset ι))
    (J : Finset κ) (w : κ → ι → ℝ) (hw : ∀ j ∈ J, ∀ i ∈ T, |w j i| ≤ 1)
    (hC : C ⊆ T.powerset) (hne : C.Nonempty)
    {E u : ℝ} (hu : 0 < u)
    (hcost : (J.card : ℝ) * ((2 : ℝ)^T.card * Real.exp (T.card * (u^2/2))) ≤
      C.card * Real.exp (u*E)) :
    ∃ D ∈ C, ∀ j ∈ J, SqAmDelta (w j) T D ≤ E := by
  classical
  by_contra! h
  let f (D : Finset ι) (j : κ) := Real.exp (u * SqAmDelta (w j) T D)
  have hlo : (C.card : ℝ) * Real.exp (u*E) < ∑ D ∈ C, ∑ j ∈ J, f D j := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_lt_sum_of_nonempty hne ?_
    intro D hD
    obtain ⟨j,hj,hbad⟩ := h D hD
    have hl : Real.exp (u*E) < f D j :=
      Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hbad hu)
    exact hl.trans_le (single_le_sum (f := f D) (fun _ _ => (Real.exp_pos _).le) hj)
  have hhi : (∑ D ∈ C, ∑ j ∈ J, f D j) ≤
      (J.card : ℝ) * ((2 : ℝ)^T.card * Real.exp (T.card * (u^2/2))) := by
    rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum ?_
    intro j hj
    exact (sum_le_sum_of_subset_of_nonneg hC (fun _ _ _ => (Real.exp_pos _).le)).trans
      (SqAm_exp_bound T _ (hw j hj) u)
  exact (not_lt_of_ge (hhi.trans hcost)) hlo



theorem SqAm_step_exp (v : ι → G) (T : Finset ι)
    (J : Finset κ) (w : κ → ι → ℝ) (hw : ∀ j ∈ J, ∀ i ∈ T, |w j i| ≤ 1)
    {E u : ℝ} (hu : 0 < u)
    (hcost : ((SqAmSumset v T).card : ℝ) * J.card ≤
      Real.exp (u*E - T.card * (u^2/2))) :
    ∃ D ⊆ T, (∀ b x, SqAmRep v D (2*b) x → SqAmRep v T b x) ∧
      ∀ j ∈ J, SqAmDelta (w j) T D ≤ E := by
  obtain ⟨C,hcard,hC⟩ := SqAm_many_steps v T
  have hc : (2 : ℝ)^T.card ≤ (SqAmSumset v T).card * (C.card : ℝ) := by
    exact_mod_cast hcard
  have hp : C.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he, card_empty, mul_zero] at hcard
    exact (not_le_of_gt (by positivity)) hcard
  have hsub : C ⊆ T.powerset := fun D hD => mem_powerset.mpr (hC D hD).1
  have hb : (J.card : ℝ) * ((2 : ℝ)^T.card * Real.exp (T.card * (u^2/2))) ≤
      C.card * Real.exp (u*E) := by
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)] at hcost
    calc
      _ ≤ (J.card : ℝ) * (((SqAmSumset v T).card * (C.card : ℝ)) *
          Real.exp (T.card * (u^2/2))) := by gcongr
      _ = C.card * (((SqAmSumset v T).card : ℝ) * J.card *
          Real.exp (T.card * (u^2/2))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcost (by positivity)
  obtain ⟨D,hD,hd⟩ := SqAm_simultaneous T C J w hw hsub hp hu hb
  exact ⟨D,(hC D hD).1,(hC D hD).2,hd⟩


theorem SqAm_step (v : ι → G) (T : Finset ι)
    (J : Finset κ) (w : κ → ι → ℝ) (hw : ∀ j ∈ J, ∀ i ∈ T, |w j i| ≤ 1)
    {E N : ℝ} (hE : 0 < E) (hN : 0 < N) (hn : T.card ≤ N)
    (hcost : ((SqAmSumset v T).card : ℝ) * J.card ≤ Real.exp (E^2/(2*N))) :
    ∃ D ⊆ T, (∀ b x, SqAmRep v D (2*b) x → SqAmRep v T b x) ∧
      ∀ j ∈ J, SqAmDelta (w j) T D ≤ E := by
  apply SqAm_step_exp v T J w hw (div_pos hE hN)
  refine hcost.trans (Real.exp_le_exp.mpr ?_)
  calc
    _ = (E/N)*E - N*((E/N)^2/2) := by field_simp; ring
    _ ≤ _ := sub_le_sub_left (mul_le_mul_of_nonneg_right hn (by positivity)) _

end
end




section
open Finset

section
variable {ι κ G : Type*} [AddCommGroup G]


theorem SqAm_iterate (v : ι → G) (T : Finset ι)
    (J : Finset κ) (w : κ → ι → ℝ) (hw : ∀ j ∈ J, ∀ i ∈ T, |w j i| ≤ 1)
    {E : ℝ} (hE : 0 < E) (hne : T.Nonempty)
    (hcost : ((SqAmSumset v T).card : ℝ) * J.card ≤ Real.exp (E^2/(2*T.card))) (n : ℕ) :
    ∃ U, SqAmCovers v T U (2^n) ∧
      ∀ j ∈ J, (2:ℝ)^n * U.sum (w j) - T.sum (w j) ≤ (2^n-1)*E := by
  induction n with
  | zero =>
    exact ⟨T, ⟨Subset.rfl, fun _ h => h⟩, fun j _ => by simp⟩
  | succ n ih =>
    obtain ⟨U,hu,hbal⟩ := ih
    have hc : ((SqAmSumset v U).card : ℝ) * J.card ≤ Real.exp (E^2/(2*T.card)) :=
      (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (card_le_card (SqAmSumset_mono v hu.1))) (by positivity)).trans hcost
    obtain ⟨D,hd,hrep,hstep⟩ := SqAm_step v U J w
      (fun j hj i hi => hw j hj i (hu.1 hi)) hE
      (Nat.cast_pos.mpr (card_pos.mpr hne)) (Nat.cast_le.mpr (card_le_card hu.1)) hc
    refine ⟨D, ⟨hd.trans hu.1, ?_⟩, ?_⟩
    · intro x hx
      rw [pow_succ'] at hx
      exact hu.2 x (hrep _ _ hx)
    · intro j hj
      have hh := mul_le_mul_of_nonneg_left (hstep j hj)
        (show (0:ℝ) ≤ 2^n by positivity)
      unfold SqAmDelta at hh
      rw [pow_succ]
      linarith only [hh, hbal j hj]


theorem SqAm_weighted (v : ι → G) (T : Finset ι)
    (J : Finset κ) (w : κ → ι → ℝ) (hw : ∀ j ∈ J, ∀ i ∈ T, |w j i| ≤ 1)
    (n : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hcost : ((SqAmSumset v T).card : ℝ) * J.card ≤
      Real.exp (δ^2 * T.card / (2 * ((2:ℝ)^n)^2))) :
    ∃ U, SqAmCovers v T U (2^n) ∧
      ∀ j ∈ J, (2:ℝ)^n * U.sum (w j) - T.sum (w j) ≤ δ * T.card := by
  rcases T.eq_empty_or_nonempty with h | h
  · subst T
    refine ⟨∅, ⟨Subset.rfl, ?_⟩, fun j _ => by simp⟩
    rintro x ⟨c,_,rfl⟩
    rw [sum_empty]
    exact SqAmRep_zero ..
  have ht : (0:ℝ) < T.card := Nat.cast_pos.mpr (card_pos.mpr h)
  let E := δ * T.card / (2:ℝ)^n
  have he : 0 < E := by unfold E; positivity
  have eq : E^2/(2*T.card) = δ^2 * T.card / (2 * ((2:ℝ)^n)^2) := by
    unfold E
    field_simp
  rw [← eq] at hcost
  obtain ⟨U,hu,hb⟩ := SqAm_iterate v T J w hw he h hcost n
  refine ⟨U, hu, fun j hj => (hb j hj).trans ?_⟩
  have eq' : (2:ℝ)^n * E = δ * T.card := by unfold E; field_simp
  linarith only [eq', he]

variable [DecidableEq ι]


def SqAmBalanced (T U : Finset ι) (masks : Finset (Finset ι)) (h : ℕ) (δ : ℝ) : Prop :=
  ∀ M ∈ masks, |(h:ℝ) * (U ∩ M).card - (T ∩ M).card| ≤ δ * T.card


theorem SqAm_balanced (v : ι → G) (T : Finset ι) (masks : Finset (Finset ι))
    (n : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hcost : ((SqAmSumset v T).card : ℝ) * (2 * masks.card) ≤
      Real.exp (δ^2 * T.card / (2 * ((2:ℝ)^n)^2))) :
    ∃ U, SqAmCovers v T U (2^n) ∧ SqAmBalanced T U masks (2^n) δ := by
  let J := masks ×ˢ (univ : Finset Bool)
  let w (a : Finset ι × Bool) (i : ι) : ℝ :=
    if a.2 then (if i ∈ a.1 then 1 else 0) else -(if i ∈ a.1 then 1 else 0)
  have hw : ∀ j ∈ J, ∀ i ∈ T, |w j i| ≤ 1 := by
    rintro ⟨M, b⟩ _ i _
    cases b <;> by_cases he : i ∈ M <;> simp [w, he]
  have hJ : (J.card:ℝ) = 2 * masks.card := by simp [J, mul_comm]
  rw [← hJ] at hcost
  obtain ⟨U,hU,hbal⟩ := SqAm_weighted v T J w hw n hδ hcost
  refine ⟨U,hU,?_⟩
  intro M hM
  have hp := hbal (M, true) (mem_product.mpr ⟨hM,mem_univ _⟩)
  have hm := hbal (M, false) (mem_product.mpr ⟨hM,mem_univ _⟩)
  simp [w] at hp hm
  rw [abs_le]
  push_cast
  constructor <;> linarith only [hp,hm]

variable {T U V : Finset ι} {masks : Finset (Finset ι)} {h : ℕ} {δ : ℝ}

lemma SqAmBalanced_size (hb : SqAmBalanced T U masks h δ) (hT : T ∈ masks)
    (hu : U ⊆ T) :
    (1-δ) * T.card ≤ (h:ℝ) * U.card ∧ (h:ℝ) * U.card ≤ (1+δ) * T.card := by
  have hh := abs_le.mp (hb T hT)
  rw [inter_eq_left.mpr hu, inter_self] at hh
  constructor <;> linarith only [hh]

lemma SqAmBalanced_upper (hb : SqAmBalanced T U masks h δ) (hv : V ⊆ U)
    {M : Finset ι} (hM : M ∈ masks) :
    (h:ℝ) * (V ∩ M).card ≤ (T ∩ M).card + δ * T.card := by
  have hc : (V ∩ M).card ≤ (U ∩ M).card :=
    card_le_card (inter_subset_inter hv Subset.rfl)
  have hh := (abs_le.mp (hb M hM)).2
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc)
    (Nat.cast_nonneg h : (0:ℝ) ≤ h)).trans (by linarith only [hh])


lemma SqAmBalanced_prune (hb : SqAmBalanced T U masks h δ) (hv : V ⊆ U)
    {ε : ℝ} (hloss : (h:ℝ) * (U \ V).card ≤ ε * T.card) :
    SqAmBalanced T V masks h (δ+ε) := by
  intro M hM
  have hc : (U ∩ M).card ≤ (U \ V).card + (V ∩ M).card := by
    refine (card_le_card ?_).trans (card_union_le (U \ V) (V ∩ M))
    intro i hi
    by_cases h : i ∈ V
    · exact mem_union.mpr (.inr (mem_inter.mpr ⟨h,(mem_inter.mp hi).2⟩))
    · exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨(mem_inter.mp hi).1,h⟩))
  have hd := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc)
    (Nat.cast_nonneg h : (0:ℝ) ≤ h)
  rw [Nat.cast_add] at hd
  have hε := (show (0:ℝ) ≤ h * ((U \ V).card:ℝ) by positivity).trans hloss
  rw [abs_le]
  constructor
  · linarith only [(abs_le.mp (hb M hM)).1, hloss, hd]
  · linarith only [SqAmBalanced_upper hb hv hM, hε]

end
end





section
open Finset
open scoped BigOperators Classical

section

variable {W Ω K E : Type*} [DecidableEq W] [Fintype K]
  [AddCommGroup E] [Module ℝ E] {p y C : ℕ}

noncomputable def SqMdBasic (level : Ω → K) (L : K → Ω → ℤ) (d : K → K → ℕ)
    (C : ℕ) (X : W → Ω) (T : Finset W) :=
  insert T (univ.image (fun z : SqMdTestIndex K C =>
    T.filter fun i => SqMdMask level L d z.1 z.2.1 (z.2.2.1.val+1) z.2.2.2.val (X i)))

noncomputable def SqMdMasks (level : Ω → K) (L : K → Ω → ℤ) (d : K → K → ℕ)
    (V : Ω → E) (C : ℕ) (X : W → Ω) (T : Finset W) :=
  (SqMdBasic level L d C X T ×ˢ SqAmSlabs T (V ∘ X)).image (fun z => z.1 ∩ z.2)

variable (level : Ω → K) (L : K → Ω → ℤ) (d : K → K → ℕ)
  (V : Ω → E) (X : W → Ω) (T : Finset W)

lemma SqMdBasic_mem (j : K) (S : Finset K) (hp : 0 < p) (hc : p ≤ C) (hy : y ≤ C) :
    (T.filter fun i => SqMdMask level L d j S p y (X i)) ∈ SqMdBasic level L d C X T := by
  refine mem_insert_of_mem (mem_image.mpr ⟨(j,S,⟨p-1,by omega⟩,⟨y,by omega⟩),
    mem_univ _,?_⟩)
  simp only [Nat.sub_add_cancel hp]

lemma SqMdMasks_basic {S : Finset W} (hs : S ∈ SqMdBasic level L d C X T) (hst : S ⊆ T) :
    S ∈ SqMdMasks level L d V C X T := by
  have hh : T ∈ SqAmSlabs T (V ∘ X) := by
    simpa using SqAmSlabs_mem T (V ∘ X) (0 : E →ₗ[ℝ] ℝ) 0 0
  exact mem_image.mpr ⟨(S,T),mem_product.mpr ⟨hs,hh⟩,inter_eq_left.mpr hst⟩

lemma SqMdMasks_all (C : ℕ) : T ∈ SqMdMasks level L d V C X T :=
  SqMdMasks_basic level L d V X T (mem_insert_self _ _) Subset.rfl

lemma SqMdMasks_class (j : K) (S : Finset K) (hp : 0 < p) (hc : p ≤ C) (hy : y ≤ C) :
    (T.filter fun i => SqMdMask level L d j S p y (X i)) ∈ SqMdMasks level L d V C X T :=
  SqMdMasks_basic level L d V X T (SqMdBasic_mem level L d X T j S hp hc hy)
    (filter_subset _ _)

lemma SqMdMasks_slab (j : K) (S : Finset K) (hp : 0 < p) (hc : p ≤ C) (hy : y ≤ C)
    (r : ℝ) (f : E →ₗ[ℝ] ℝ) :
    (T.filter fun i => SqMdRealMask (SqMdMask level L d j S p y) V r f (X i)) ∈
      SqMdMasks level L d V C X T := by
  refine mem_image.mpr ⟨(_, _),mem_product.mpr ⟨SqMdBasic_mem level L d X T j S hp hc hy,
    SqAmSlabs_mem T (V ∘ X) f 1 r⟩,?_⟩
  ext i
  constructor
  · intro h
    obtain ⟨hl,hr⟩ := mem_inter.mp h
    obtain ⟨ht,hm⟩ := mem_filter.mp hl
    exact mem_filter.mpr ⟨ht,hm,by rw [abs_sub_comm]; exact (mem_filter.mp hr).2⟩
  · intro h
    obtain ⟨ht,hm,hf⟩ := mem_filter.mp h
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨ht,hm⟩,
      mem_filter.mpr ⟨ht,by rw [abs_sub_comm] at hf; exact hf⟩⟩

lemma SqMdBasic_bound (C : ℕ) :
    ((SqMdBasic level L d C X T).card : ℝ) ≤ SqMdTestCount (Fintype.card K) C + 1 := by
  unfold SqMdBasic
  refine (Nat.cast_le.mpr (card_insert_le _ _)).trans ?_
  rw [Nat.cast_add, Nat.cast_one, ← SqMdTestIndex_card K]
  exact add_le_add_left (Nat.cast_le.mpr (card_image_le.trans (card_univ ..).le)) _

theorem SqMdMasks_bound [Module.Finite ℝ E] (C : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ((SqMdMasks level L d V C X T).card:ℝ) ≤
      (SqMdTestCount (Fintype.card K) C + 1) *
        Real.exp (2 * (((Module.finrank ℝ E:ℝ)+1)*s + T.card*Real.exp (-s))) := by
  unfold SqMdMasks
  refine (Nat.cast_le.mpr card_image_le).trans ?_
  rw [card_product, Nat.cast_mul]
  exact mul_le_mul (SqMdBasic_bound level L d X T C) (SqAmSlabs_exp T (V ∘ X) hs)
    (by positivity) (by unfold SqMdTestCount; positivity)

end
end




section
open Finset
open scoped BigOperators Classical

section

variable {W Ω K E : Type*} [Fintype W] [DecidableEq W] [Fintype K]
  [AddCommGroup E] [Module ℝ E] {p y C B h : ℕ} {R U ε : ℝ}
  {level : Ω → K} {L : K → Ω → ℤ} {d : K → K → ℕ} {V : Ω → E}
  {X : W → Ω} {T A S : Finset W} {masks : Finset (Finset W)}


lemma SqMdFilter_upper (hb : SqAmBalanced T A masks h ε) (hs : S ⊆ A)
    (ht : A ⊆ T) (he : ε ≤ 1/1000) {M : Ω → Prop}
    (hm : (T.filter fun i => M (X i)) ∈ masks) :
    (h:ℝ)*(S.filter fun i => M (X i)).card ≤ SqMdOcc M X + T.card/1000 := by
  let D := T.filter fun i => M (X i)
  have hc : S ∩ D = S.filter fun i => M (X i) := by
    ext i
    exact ⟨fun hi => mem_filter.mpr ⟨(mem_inter.mp hi).1,
      (mem_filter.mp (mem_inter.mp hi).2).2⟩,fun hi => mem_inter.mpr ⟨(mem_filter.mp hi).1,
        mem_filter.mpr ⟨ht (hs (mem_filter.mp hi).1),(mem_filter.mp hi).2⟩⟩⟩
  have hd : T ∩ D = D := inter_eq_right.mpr (filter_subset _ _)
  have hh := SqAmBalanced_upper hb hs (M := D) hm
  rw [hc, hd] at hh
  refine hh.trans (add_le_add ?_ ?_)
  · rw [SqMdOcc_card]
    exact Nat.cast_le.mpr (card_le_card fun i hi => mem_filter.mpr
      ⟨mem_univ i,(mem_filter.mp hi).2⟩)
  · linarith [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) T.card)]



def SqMdRetained (level : Ω → K) (L : K → Ω → ℤ) (d : K → K → ℕ)
    (V : Ω → E) (C B : ℕ) (R t U : ℝ) (X : W → Ω) (S : Finset W) : Prop :=
  ∀ (j : K) (D : Finset K) (p y : ℕ), 0 < p → p ≤ C → y ≤ C →
    let M := SqMdMask level L d j D p y
    (7*(S.card:ℝ)/100 ≤ (S.filter fun i => M (X i)).card →
      t/100 < SqMdExposure (Fintype.card W) (Fintype.card K) D.card (SqCgOrder p y)) ∧
    (p.Prime → ¬ p ∣ y →
      SqMdPrimeBudget (SqMdExposure (Fintype.card W) (Fintype.card K) D.card p)
        (R*p/t) t U B →
      ∀ f, ((S.filter fun i => SqMdRealMask M V (R*p/t) f (X i)).card:ℝ) ≤ S.card/100)

theorem SqMdClassTests_retained
    (hc : SqMdClassTests level L d V C B R T.card U X)
    (hb : SqAmBalanced T A masks h ε) (hs : S ⊆ A) (ht : A ⊆ T)
    (hm : SqMdMasks level L d V C X T ⊆ masks)
    (he : ε ≤ 1/1000) (hh : 0 < h) (hn : T.Nonempty)
    (hw : 99*(T.card:ℝ)/100 ≤ h*S.card) :
    SqMdRetained level L d V C B R T.card U X S := by
  intro j D p y hp hpc hy
  obtain ⟨h₁,h₂⟩ := hc j D p y hp hpc hy
  have hh' : (0:ℝ) < h := by exact_mod_cast hh
  have hn' : (0:ℝ) < T.card := by exact_mod_cast hn.card_pos
  constructor
  · intro hm'
    by_contra! hsmall
    have hu := SqMdFilter_upper hb hs ht he
      (M := SqMdMask level L d j D p y)
      (hm (SqMdMasks_class level L d V X T j D hp hpc hy))
    have hg := mul_le_mul_of_nonneg_left hm' hh'.le
    linarith [h₁ hsmall]
  · intro hprime hne hu f
    have hi := SqMdFilter_upper hb hs ht he
      (M := SqMdRealMask (SqMdMask level L d j D p y) V (R*p/T.card) f)
      (hm (SqMdMasks_slab level L d V X T j D hp hpc hy _ _))
    apply le_of_mul_le_mul_left _ hh'
    linarith [h₂ hprime hne hu f]

end
end



section
open Filter Finset

section

variable {l d C : ℕ} {m T U s : ℝ}

lemma SqMdPow_two (l : ℕ) : (2:ℝ)^l ≤ Real.exp l := by
  simpa only [← Real.exp_nat_mul, mul_one] using
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) Real.exp_one_gt_two.le l)

lemma SqMdTestCount_exp (hl : (l:ℝ) ≤ T) (hc : (C:ℝ)+1 ≤ Real.exp T) :
    SqMdTestCount l C ≤ Real.exp (4*T) := by
  have hh : (l:ℝ) ≤ Real.exp T := le_trans (by linarith) (Real.add_one_le_exp _)
  have he := (SqMdPow_two l).trans (Real.exp_le_exp.mpr hl)
  have hc' : (C:ℝ) ≤ Real.exp T := by linarith
  calc
    _ ≤ Real.exp T * (Real.exp T * (Real.exp T * Real.exp T)) := by
      unfold SqMdTestCount
      gcongr
    _ = _ := by simp_rw [← Real.exp_add]; exact congrArg Real.exp (by ring)

lemma SqMdRegularErr_exp (ht : 1 ≤ T) (hm : 1000000*T ≤ m)
    (hd : SqMdTraceExp d (2*U) (m/200) s ≤ m/6400) :
    SqMdRegularErr d U m s ≤ Real.exp (-(90*T)) := by
  have h₁ : Real.exp (-(m/200)/2) ≤ Real.exp (-(100*T)) :=
    Real.exp_le_exp.mpr (by linarith)
  have h₂ : Real.exp (SqMdTraceExp d (2*U) (m/200) s - m/200/16) ≤ Real.exp (-(100*T)) :=
    Real.exp_le_exp.mpr (by linarith)
  unfold SqMdRegularErr SqMdVCFailure
  refine le_trans (b := 7 * Real.exp (-(100*T))) (by linarith) ?_
  have h₃ : 7 ≤ Real.exp (10*T) := le_trans (by linarith) (Real.add_one_le_exp _)
  refine (mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  exact le_of_eq (congrArg Real.exp (by ring))

theorem SqMdClassBudget (ht : 1 ≤ T) (hm : 1000000*T ≤ m)
    (hl : (l:ℝ) ≤ T) (hc : (C:ℝ)+1 ≤ Real.exp T)
    (hd : SqMdTraceExp d (2*U) (m/200) s ≤ m/6400) :
    SqMdTestCount l C * SqMdRegularErr d U m s ≤ Real.exp (-(80*T)) := by
  refine (mul_le_mul (SqMdTestCount_exp hl hc) (SqMdRegularErr_exp ht hm hd)
    (SqMdRegularErr_nonneg _ _ _ _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

lemma SqMdTrace_bound (hr : ((d:ℝ)+1)*s ≤ m/50000)
    (hu : U*Real.exp (-s) ≤ m/1000000) (he : Real.exp (-s) ≤ 1/1000)
    (hm : 0 ≤ m) : SqMdTraceExp d (2*U) (m/200) s ≤ m/6400 := by
  unfold SqMdTraceExp
  linarith [mul_le_mul_of_nonneg_left he hm]

end

section

variable {η R H : ℝ}

noncomputable def SqMdVCScale (η : ℝ) (t : ℕ) := 2*η*Real.log t

noncomputable def SqMdPoolCap (η H : ℝ) (t : ℕ) := H*(t:ℝ)^(1+η)

lemma SqMdVCScale_exp {t : ℕ} (ht : 0 < t) (η : ℝ) :
    Real.exp (-(SqMdVCScale η t)) = (t:ℝ)^(-(2*η)) := by
  rw [Real.rpow_def_of_pos (by positivity)]
  unfold SqMdVCScale
  exact congrArg Real.exp (by ring)

lemma SqMdPoolCap_eventually (hη : 0 < η) (H : ℝ) :
    ∀ᶠ t : ℕ in atTop, SqMdPoolCap η H t * Real.exp (-(SqMdVCScale η t)) ≤ (t:ℝ)/1000000 := by
  filter_upwards [eventually_gt_atTop (0:ℕ),
    SqMdPower_const (show 1+η + -(2*η) < 1 by linarith) (1000000*H)] with t ht he
  rw [SqMdPoolCap, SqMdVCScale_exp ht, mul_assoc, ← Real.rpow_add (by positivity)]
  rw [Real.rpow_one] at he
  linarith

lemma SqMdVCScale_eventually (hη : 0 < η) :
    ∀ᶠ t : ℕ in atTop, 0 ≤ SqMdVCScale η t ∧ Real.exp (-(SqMdVCScale η t)) ≤ 1/1000 := by
  filter_upwards [eventually_gt_atTop (0:ℕ), SqMdPower_eventually (show 0 < 2*η by positivity)
    1000] with t ht he
  constructor
  · have hl := Real.log_nonneg (show (1:ℝ) ≤ t by exact_mod_cast ht)
    unfold SqMdVCScale
    positivity
  · rw [SqMdVCScale_exp ht, Real.rpow_neg (by positivity), ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) he

lemma SqMdTrace_eventually (hη : 0 < η) (hr : R*η ≤ 1/100000) (H : ℝ) :
    ∀ᶠ t : ℕ in atTop, ∀ (m : ℝ) (d : ℕ), (t:ℝ) ≤ m →
      ((d:ℝ)+1)*Real.log t ≤ R*t →
      SqMdTraceExp d (2*SqMdPoolCap η H t) (m/200) (SqMdVCScale η t) ≤ m/6400 := by
  filter_upwards [SqMdVCScale_eventually hη, SqMdPoolCap_eventually hη H] with t hs hu
  intro m d hm hd
  refine SqMdTrace_bound ?_ (hu.trans (by linarith)) hs.2 ((Nat.cast_nonneg _).trans hm)
  unfold SqMdVCScale
  linarith [mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) t),
    mul_le_mul_of_nonneg_left hd hη.le]

end
end




section
open Filter Finset
open scoped BigOperators Classical

section

variable {η R H : ℝ}

lemma SqMdPoly_exp (C : ℕ) {u : ℝ} (hu : 0 < u) :
    ∀ᶠ t : ℕ in atTop, (t:ℝ)^C + 1 ≤ Real.exp (u*t) := by
  filter_upwards [SqMdPolylog (by norm_num : (0:ℝ) < 1) (((C:ℝ)+1)/u) 1,
    SqMdLog_eventually 1, eventually_gt_atTop (0:ℕ)] with t he hl ht
  rw [Real.rpow_one, pow_one, div_mul_eq_mul_div, div_le_iff₀ hu] at he
  have hh : 1 ≤ (t:ℝ)^C := one_le_pow₀ (by exact_mod_cast ht)
  refine (add_le_add le_rfl hh).trans ?_
  rw [← two_mul, ← Real.exp_log (pow_pos (by positivity : 0 < (t:ℝ)) C), Real.log_pow]
  refine (SqMdExp_double hl _).trans (Real.exp_le_exp.mpr ?_)
  linarith

lemma SqMdFewLevels (K : ℝ) {u : ℝ} (hu : 0 < u) :
    ∀ᶠ t : ℕ in atTop, K*(t:ℝ)^(1/10:ℝ) ≤ u*t := by
  filter_upwards [SqMdPower_const (by norm_num : (1/10:ℝ) < 1) (K/u)] with t ht
  rw [Real.rpow_one, div_mul_eq_mul_div, div_le_iff₀ hu] at ht
  linarith

theorem SqMdClassBudget_eventually (hη : 0 < η) (hr : R*η ≤ 1/100000)
    (H K : ℝ) (C : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ (m : ℝ) (l d : ℕ), (t:ℝ) ≤ m →
      (l:ℝ) ≤ K*(t:ℝ)^(1/10:ℝ) → ((d:ℝ)+1)*Real.log t ≤ R*t →
      0 ≤ SqMdVCScale η t ∧
      SqMdTestCount l (t^C) * SqMdRegularErr d (SqMdPoolCap η H t) m (SqMdVCScale η t)
        ≤ Real.exp (-(t:ℝ)/12500) := by
  filter_upwards [SqMdPoly_exp C (by norm_num : (0:ℝ) < 1/1000000),
    SqMdFewLevels K (by norm_num : (0:ℝ) < 1/1000000),
    SqMdTrace_eventually hη hr H, SqMdVCScale_eventually hη,
    eventually_ge_atTop (1000000:ℕ)] with t hc hl hd hs ht
  intro m l d hm hl' hd'
  rw [← Nat.cast_pow] at hc
  have ht' : (1000000:ℝ) ≤ t := by exact_mod_cast ht
  refine ⟨hs.1,(SqMdClassBudget (by linarith : 1 ≤ (1/1000000:ℝ)*t)
    (by linarith) (hl'.trans hl) hc (hd m d hm hd')).trans ?_⟩
  exact le_of_eq (congrArg Real.exp (by ring))




theorem SqMdMasks_eventually (C : ℕ) (K R : ℝ) {u : ℝ} (hu : 0 < u) :
    ∃ s : ℝ, 0 ≤ s ∧ ∀ᶠ t : ℕ in atTop,
      ∀ (m : ℝ) (l d : ℕ), (t:ℝ) ≤ m → (l:ℝ) ≤ K*(t:ℝ)^(1/10:ℝ) →
      ((d:ℝ)+1)*Real.log t ≤ R*t →
      (SqMdTestCount l (t^C)+1) *
        Real.exp (2 * (((d:ℝ)+1)*s + m*Real.exp (-s))) ≤ Real.exp (u*m) := by
  let s := 10/u
  have hs : 0 ≤ s := by unfold s; positivity
  have he : Real.exp (-s) ≤ u/10 := by
    rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp s) hu.le
    have h : u*s = 10 := by unfold s; field_simp
    linarith
  refine ⟨s,hs,?_⟩
  filter_upwards [SqMdPoly_exp C (show 0 < u/10 by positivity),
    SqMdFewLevels K (show 0 < u/10 by positivity),
    SqMdLog_eventually (10*s*R/u), SqMdLog_eventually 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (10/u)]
    with t hc hl hlog hp ht
  intro m l d hm hl' hd
  rw [← Nat.cast_pow] at hc
  have ht' : 1 ≤ u/10*t := by rw [div_le_iff₀ hu] at ht; linarith
  have hM : 0 ≤ m := (Nat.cast_nonneg _).trans hm
  have hr : ((d:ℝ)+1)*s ≤ u/10*m := by
    rw [div_le_iff₀ hu] at hlog
    apply le_of_mul_le_mul_left _ (show 0 < Real.log t by linarith)
    linarith [mul_le_mul_of_nonneg_left hd hs,
      mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg (α := ℝ) t),
      mul_le_mul_of_nonneg_left hm (show 0 ≤ u*Real.log t by positivity)]
  have hs' := SqMdTestCount_exp (hl'.trans hl) hc
  have hb : 1 ≤ Real.exp (4*(u/10*t)) := Real.one_le_exp_iff.mpr (by linarith)
  have hz : SqMdTestCount l (t^C)+1 ≤ Real.exp (u/10*t + 4*(u/10*t)) := by
    refine (add_le_add hs' hb).trans ?_
    rw [← two_mul]
    exact SqMdExp_double ht' _
  refine (mul_le_mul_of_nonneg_right hz (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left hm hu.le, mul_le_mul_of_nonneg_left he hM]

end
end




section
open Finset
open scoped BigOperators Classical

section

variable {l n z o p B : ℕ} {u U m t D A : ℝ}

lemma SqMdExposure_le (hl : 0 < l) (hp : 0 < p)
    (hu : (n:ℝ)*z ≤ u*l*p) : SqMdExposure n l z p ≤ u := by
  rw [SqMdExposure, div_le_iff₀ (by positivity)]
  simpa only [mul_assoc] using hu

lemma SqMdExposure_more (hl : 0 < l) (hp : 0 < p)
    (hu : m/100 < SqMdExposure n l z p) :
    m*l*p < 100*(n:ℝ)*z := by
  rw [SqMdExposure, lt_div_iff₀ (by positivity)] at hu
  linarith

lemma SqMdExposure_total (hl : 0 < l) (hz : z ≤ l) (hp : 0 < p)
    (hn : (n:ℝ) ≤ D*t^2) :
    SqMdExposure n l z p * p ≤ D*t^2 := by
  refine le_trans ?_ hn
  rw [SqMdExposure_mul hp, div_le_iff₀ (by positivity)]
  gcongr

lemma SqMdExposure_far (hl : 0 < l) (hz : z ≤ l) (hp : 0 < p)
    (ht : 0 < t) (hm : t ≤ m) (hn : (n:ℝ) ≤ D*t^2)
    (hu : m/100 < SqMdExposure n l z p) : (p:ℝ) < 100*D*t := by
  have hh := SqMdExposure_total hl hz hp hn
  apply lt_of_mul_lt_mul_left _ ht.le
  linarith [mul_lt_mul_of_pos_right hu (show (0:ℝ) < p by positivity),
    mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α := ℝ) p)]

lemma SqMdPrime_size (hp : 0 < p) (ha : 0 < A) (hm : 0 < m)
    (he : m/100 < u) (hh : 10^10*u*A*p ≤ m^2) :
    (p:ℝ) < m / (100*A) := by
  rw [lt_div_iff₀ (by positivity)]
  apply lt_of_mul_lt_mul_left _ hm.le
  have hl := mul_lt_mul_of_pos_right he (show 0 < A*p by positivity)
  linarith [sq_nonneg m]

lemma SqMdPrime_budget (hb : 0 < B) (ha : 0 < A) (hm : 0 < m) (hu : u ≤ U)
    (hh : 10^10*u*A*p ≤ m^2) (hd : 10^10*U ≤ m*B) :
    SqMdPrimeBudget u (A*p/m) m U B := by
  refine ⟨hu, by positivity, ?_⟩
  have h₁ : 10^10*u*(A*p/m) ≤ m := by
    rw [← mul_div_assoc, div_le_iff₀ hm]
    linarith
  have h₂ : 10^10*u*(1/(B:ℝ)) ≤ m := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  linarith

end

section

variable {W Ω K E : Type*} [Fintype W] [Fintype K] [Nonempty K]
  [AddCommGroup E] [Module ℝ E] {p y C B : ℕ} {A U m D t : ℝ}
  {level : Ω → K} {L : K → Ω → ℤ} {d : K → K → ℕ} {V : Ω → E}
  {X : W → Ω} {S : Finset W} {j : K} {Z : Finset K}

def SqMdFrequent (M : Ω → Prop) (X : W → Ω) (S : Finset W) : Prop :=
  7*(S.card:ℝ)/100 ≤ (S.filter fun i => M (X i)).card

def SqMdRareSlabs (M : Ω → Prop) (V : Ω → E) (r : ℝ) (X : W → Ω)
    (S : Finset W) : Prop :=
  ∀ f, ((S.filter fun i => SqMdRealMask M V r f (X i)).card:ℝ) ≤ S.card/100

variable (h : SqMdRetained level L d V C B A m U X S)
  (hf : SqMdFrequent (SqMdMask level L d j Z p y) X S)
include h hf

theorem SqMdRetained_order (hp : 0 < p) (hc : p ≤ C) (hy : y ≤ C) :
    m*Fintype.card K*SqCgOrder p y < 100*Fintype.card W*(Z.card:ℝ) :=
  SqMdExposure_more Fintype.card_pos (SqCgOrder_pos hp) ((h j Z p y hp hc hy).1 hf)

theorem SqMdRetained_far (hp : p.Prime) (hne : ¬ p ∣ y) (hc : p ≤ C) (hy : y ≤ C)
    (ht : 0 < t) (hm : t ≤ m) (hn : (Fintype.card W:ℝ) ≤ D*t^2) :
    (p:ℝ) < 100*D*t := by
  have he := (h j Z p y hp.pos hc hy).1 hf
  rw [SqMdClass_prime hp hne] at he
  exact SqMdExposure_far Fintype.card_pos (card_le_univ _) hp.pos ht hm hn he

omit [Nonempty K] in
theorem SqMdRetained_prime (hp : p.Prime) (hne : ¬ p ∣ y) (hc : p ≤ C) (hy : y ≤ C)
    (hb : 0 < B) (ha : 0 < A) (hm : 0 < m)
    (hu : SqMdExposure (Fintype.card W) (Fintype.card K) Z.card p ≤ U)
    (hh : 10^10 * SqMdExposure (Fintype.card W) (Fintype.card K) Z.card p * A * p ≤ m^2)
    (hd : 10^10*U ≤ m*B) :
    (p:ℝ) < m / (100*A) ∧ SqMdRareSlabs (SqMdMask level L d j Z p y) V (A*p/m) X S := by
  obtain ⟨h₁,h₂⟩ := h j Z p y hp.pos hc hy
  have he := h₁ hf
  rw [SqMdClass_prime hp hne] at he
  exact ⟨SqMdPrime_size hp.pos ha hm he hh,h₂ hp hne (SqMdPrime_budget hb ha hm hu hh hd)⟩

end
end




section
open Filter Finset

section

variable {l n z o p t : ℕ} {u η m D A F H : ℝ}

lemma SqMdShort_order (ht : 1 ≤ t) (hd : 0 ≤ D)
    (hn : (n:ℝ) ≤ D*(t:ℝ)^2) (hm : (t:ℝ) ≤ m)
    (hl : (t:ℝ)^(1/10:ℝ) ≤ 2*l) (ho : (t:ℝ)^(915/1000:ℝ) ≤ o)
    (hb : 200*D*H*Real.log t ≤ (t:ℝ)^(15/1000:ℝ))
    (hf : m*l*o < 100*n*(z:ℝ)) : H*Real.log t < z := by
  by_contra! h
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have ht'' : (0:ℝ) < t := by linarith
  have hm' : 0 ≤ m := ht''.le.trans hm
  have he : (t:ℝ) * (t:ℝ)^(1/10:ℝ) * (t:ℝ)^(915/1000:ℝ) =
      (t:ℝ)^2 * (t:ℝ)^(15/1000:ℝ) := by
    conv_lhs => lhs; lhs; rw [← Real.rpow_one (t:ℝ)]
    rw [← Real.rpow_add ht'', ← Real.rpow_add ht'',
      show (1:ℝ)+1/10+915/1000 = 2+15/1000 by norm_num,Real.rpow_add ht'']
    norm_num
  have h₁ : (t:ℝ) * (t:ℝ)^(1/10:ℝ) * (t:ℝ)^(915/1000:ℝ) ≤ m * (2*l) * o := by
    gcongr
  have h₂ : (n:ℝ)*z ≤ D*(t:ℝ)^2 * (H*Real.log t) := by
    have := Real.log_nonneg ht'
    gcongr
  linarith [mul_le_mul_of_nonneg_left hb (sq_nonneg (t:ℝ))]

lemma SqMdExposure_active (ht : 0 < t) (hl : 0 < l) (hp : 0 < p)
    (hn : (n:ℝ) ≤ D*(t:ℝ)^2)
    (hz : z*(t:ℝ)^(1-η/2) ≤ H*l*p) :
    SqMdExposure n l z p ≤ D*H*(t:ℝ)^(1+η/2) := by
  apply SqMdExposure_le hl hp
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (t:ℝ)^(1-η/2) by positivity)
  have he : (t:ℝ)^(1+η/2) * (t:ℝ)^(1-η/2) = (t:ℝ)^2 := by
    rw [← Real.rpow_add (by positivity), show (1+η/2)+(1-η/2) = 2 by ring]
    norm_num
  rw [mul_assoc (n:ℝ)]
  refine (mul_le_mul hn hz (by positivity)
    ((Nat.cast_nonneg _).trans hn)).trans ?_
  rw [← he]
  exact le_of_eq (by ring)

lemma SqMdExposure_inactive (ht : 0 < t) (hl : 0 < l) (hp : 0 < p)
    (hd : 0 ≤ D) (hn : (n:ℝ) ≤ D*(t:ℝ)^2) (hz : z ≤ l)
    (hp' : (t:ℝ)^(1-η) ≤ p) :
    SqMdExposure n l z p ≤ D*(t:ℝ)^(1+η) := by
  refine (SqMdExposure_cap hl hz).trans ?_
  rw [div_le_iff₀ (by positivity)]
  apply hn.trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hp' (by positivity))
  rw [mul_assoc, ← Real.rpow_add (by positivity), show 1+η+(1-η) = 2 by ring]
  norm_num

lemma SqMdProduct_active (ht : 0 < t) (hd : 0 ≤ D) (hh : 0 ≤ H) (ha : 0 < A)
    (hm : (t:ℝ) ≤ m) (hu : u ≤ D*H*(t:ℝ)^(1+η/2))
    (hp : (p:ℝ) ≤ (t:ℝ)^(1-η)) (hv : 10^10*D*H*A ≤ (t:ℝ)^(η/2)) :
    10^10*u*A*p ≤ m^2 := by
  have h₁ : 10^10*u*A*p ≤ 10^10*(D*H*(t:ℝ)^(1+η/2))*A*(t:ℝ)^(1-η) := by
    gcongr
  have he : (t:ℝ)^(η/2)*((t:ℝ)^(1+η/2)*(t:ℝ)^(1-η)) = (t:ℝ)^2 := by
    rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity),
      show η/2+(1+η/2+(1-η)) = 2 by ring]
    norm_num
  refine h₁.trans (le_trans ?_ (pow_le_pow_left₀ (Nat.cast_nonneg _) hm 2))
  rw [← he]
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ (t:ℝ)^(1+η/2)*(t:ℝ)^(1-η)))

lemma SqMdProduct_inactive (hl : 0 < l) (hp : 0 < p) (hz : z ≤ l)
    (ha : 0 < A) (hf : 0 ≤ F) (hn : (n:ℝ) ≤ D*(t:ℝ)^2) (hm : F*t ≤ m)
    (hv : 10^10*D*A ≤ F^2) :
    10^10*SqMdExposure n l z p*A*p ≤ m^2 := by
  have hu := SqMdExposure_total hl hz hp hn
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hm 2)
  rw [mul_pow]
  linarith [mul_le_mul_of_nonneg_right hv (sq_nonneg (t:ℝ)), mul_le_mul_of_nonneg_right hu ha.le]

end
end




section
open Filter Finset
open scoped BigOperators Classical

section

variable {α η R H D A F m : ℝ} {t C p y : ℕ}

lemma SqMdDigit_error (hα : 0 < α) (H : ℝ) :
    ∀ᶠ t : ℕ in atTop, 10^10*SqMdPoolCap (α/1000) H t ≤ t*(SqMdB α t:ℝ) := by
  filter_upwards [SqMdB_bounds hα, SqMdPower_const
    (show 1+α/1000 < 1+α/200 by linarith) (10^10*H), eventually_gt_atTop (0:ℕ)] with t hb he ht
  rw [SqMdPoolCap, ← mul_assoc]
  refine he.trans ?_
  rw [Real.rpow_add (by positivity), Real.rpow_one]
  exact mul_le_mul_of_nonneg_left hb.1 (by positivity)

structure SqMdPrices (t : ℕ) (α D A H R : ℝ) : Prop where
  pos : 1 ≤ t
  digits : 2 ≤ SqMdB α t
  short : 200*D*R*Real.log t ≤ (t:ℝ)^(15/1000:ℝ)
  small : 10^10*D*H*A ≤ (t:ℝ)^((α/1000)/2)
  error : 10^10*SqMdPoolCap (α/1000) (D*(H+1)) t ≤ t*(SqMdB α t:ℝ)

theorem SqMdPrices_eventually (hα : 0 < α) (D A H R : ℝ) :
    ∀ᶠ t : ℕ in atTop, SqMdPrices t α D A H R := by
  filter_upwards [SqMdDigit_error hα (D*(H+1)), SqMdB_bounds hα, eventually_ge_atTop (1:ℕ),
    SqMdPower_eventually (show 0 < (α/1000)/2 by linarith) (10^10*D*H*A),
    SqMdPolylog (by norm_num : (0:ℝ) < 15/1000) (200*D*R) 1] with t he hb ht ha hw
  exact ⟨ht,hb.2.2.1,by simpa only [pow_one] using hw,ha,he⟩

variable {W Ω K E : Type*} [Fintype W] [Fintype K] [Nonempty K]
  [AddCommGroup E] [Module ℝ E]
  {level : Ω → K} {L : K → Ω → ℤ} {d : K → K → ℕ} {V : Ω → E}
  {X : W → Ω} {S : Finset W} {j : K} {Z : Finset K}

variable (h : SqMdRetained level L d V C (SqMdB α t) A m
    (SqMdPoolCap (α/1000) (D*(H+1)) t) X S)
  (hf : SqMdFrequent (SqMdMask level L d j Z p y) X S)
  (hb : SqMdPrices t α D A H R)
include h hf hb



theorem SqMdRetained_short (hp : 0 < p) (hc : p ≤ C) (hy : y ≤ C)
    (hd : 0 ≤ D) (hn : (Fintype.card W:ℝ) ≤ D*(t:ℝ)^2) (hm : (t:ℝ) ≤ m)
    (hl : (t:ℝ)^(1/10:ℝ) ≤ 2*Fintype.card K)
    (ho : (t:ℝ)^(915/1000:ℝ) ≤ SqCgOrder p y) :
    R * Real.log t < Z.card :=
  SqMdShort_order hb.pos hd hn hm hl ho hb.short (SqMdRetained_order h hf hp hc hy)




theorem SqMdRetained_windows (hp : p.Prime) (hne : ¬ p ∣ y) (hc : p ≤ C) (hy : y ≤ C)
    (hα : 0 < α) (hd : 0 ≤ D) (ha : 0 < A) (hh : 0 ≤ H)
    (hn : (Fintype.card W:ℝ) ≤ D*(t:ℝ)^2) (hm : (t:ℝ) ≤ m)
    (hw : ((p:ℝ) ≤ (t:ℝ)^(1-α/1000) ∧
        Z.card*(t:ℝ)^(1-(α/1000)/2) ≤ H*Fintype.card K*p) ∨
      ((t:ℝ)^(1-α/1000) ≤ p ∧ 0 ≤ F ∧ F*t ≤ m ∧ 10^10*D*A ≤ F^2)) :
    (p:ℝ) < m / (100*A) ∧ SqMdRareSlabs (SqMdMask level L d j Z p y) V (A*p/m) X S := by
  have ht := hb.pos
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hm' : 0 < m := lt_of_lt_of_le (by linarith) hm
  have hB := lt_of_lt_of_le (by decide : 0 < 2) hb.digits
  have h' := SqMdRetained_prime h hf hp hne hc hy hB ha hm'
  have he := hb.error.trans (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _))
  rcases hw with ⟨hp',hz⟩ | ⟨hp',hF,hmF,hv⟩
  · have hu := SqMdExposure_active ht Fintype.card_pos hp.pos hn hz
    refine h' (hu.trans ?_) (SqMdProduct_active ht hd hh ha hm hu hp' hb.small) he
    unfold SqMdPoolCap
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hd)
      (Real.rpow_le_rpow_of_exponent_le ht' (by linarith)) (by positivity) (by positivity)
  · have hu := SqMdExposure_inactive ht Fintype.card_pos hp.pos hd hn (card_le_univ Z) hp'
    refine h' (hu.trans ?_) (SqMdProduct_inactive Fintype.card_pos hp.pos
      (card_le_univ Z) ha hF hn hmF hv) he
    unfold SqMdPoolCap
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hd (by linarith)) (by positivity)

end
end



section
open Filter Finset

section

variable {α R D H J K : ℝ} {t C : ℕ}



structure SqMdSampleScale (α D A H J : ℝ) (t n l a q d C : ℕ) : Prop where
  prices : SqMdPrices t α D A H J
  large : SqMdLargeScale t n l a q C D
  net : ∀ D₀ : ℕ, D₀ ≤ t^C →
    l * ((1+(a:ℝ)) * ((((D₀:ℝ)+1)^3)^SqMdVotes t * Real.exp (-(SqMdSlack t)/2)))
      ≤ SqMdRationalErr t
  vc : ∀ m : ℝ, (t:ℝ) ≤ m → 0 ≤ SqMdVCScale (α/1000) t ∧
    SqMdTestCount l (t^C) * SqMdRegularErr d (SqMdPoolCap (α/1000) (D*(H+1)) t) m
      (SqMdVCScale (α/1000) t) ≤ Real.exp (-(t:ℝ)/12500)

theorem SqMdSampleScale_eventually (hα : 0 < α) (hr : R*(α/1000) ≤ 1/100000)
    (hd : 0 ≤ D) (A H J K : ℝ) (hc : 5 ≤ C) :
    ∀ᶠ t : ℕ in atTop, ∀ n l a q d : ℕ,
      (n:ℝ) ≤ D*(t:ℝ)^2 →
      (t:ℝ)^(1/10:ℝ) ≤ 2*l → (l:ℝ) ≤ K*(t:ℝ)^(1/10:ℝ) →
      (t:ℝ) ≤ a*(Real.log (t:ℝ))^2 → a ≤ t^C → q ≤ t →
      ((d:ℝ)+1)*Real.log t ≤ R*t → SqMdSampleScale α D A H J t n l a q d C := by
  filter_upwards [SqMdPrices_eventually hα D A H J, SqMdLargeScale_eventually hd hc,
    SqMdNet_eventually C, SqMdClassBudget_eventually (show 0 < α/1000 by linarith)
      hr (D*(H+1)) K C, SqMdFewLevels K (by norm_num : (0:ℝ) < 1),
    eventually_gt_atTop (0:ℕ)] with t hp hl hn hv hk ht
  intro n l a q d h₁ h₂ h₃ h₄ h₅ h₆ h₇
  have hh : l ≤ t := by exact_mod_cast h₃.trans (hk.trans (one_mul _).le)
  exact ⟨hp, hl n l a q h₁ h₂ h₄ h₆,
    fun D₀ h => hn l a D₀ (hh.trans (Nat.le_self_pow (by omega) _)) h₅ h,
    fun m hm => hv m l d hm h₃ h₇⟩

noncomputable def SqMdSampleErr (t : ℕ) :=
  SqMdRationalErr t + 2*Real.exp (-(t:ℝ)/12500)

theorem SqMdSampleErr_eventually (C : ℕ) :
    ∀ᶠ t : ℕ in atTop, SqMdSampleErr t ≤ 1/(t:ℝ)^C := by
  filter_upwards [SqMdLog_eventually (32*((C:ℝ)+1)), SqMdLog_eventually 1,
    SqMdPolylog (by norm_num : (0:ℝ) < 1) (12500*((C:ℝ)+1)) 1,
    eventually_ge_atTop (3:ℕ)] with t hz hl hh ht
  rw [Real.rpow_one, pow_one] at hh
  have ht' : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  let u := ((C:ℝ)+1)*Real.log t
  have he : SqMdRationalErr t ≤ Real.exp (-u) := by
    unfold SqMdRationalErr u
    apply Real.exp_le_exp.mpr
    have hu := mul_le_mul_of_nonneg_right hz (show 0 ≤ Real.log (t:ℝ) by linarith)
    linarith [pow_le_pow_right₀ hl (by decide : 2 ≤ 4), sq_nonneg (Real.log (t:ℝ))]
  have hf : Real.exp (-(t:ℝ)/12500) ≤ Real.exp (-u) := by
    unfold u
    exact Real.exp_le_exp.mpr (by linarith)
  have hg : (3:ℝ) ≤ Real.exp (Real.log (t:ℝ)) := by rw [Real.exp_log ht']; exact_mod_cast ht
  unfold SqMdSampleErr
  refine le_trans (b := 3 * Real.exp (-u)) (by linarith) ?_
  refine (mul_le_mul_of_nonneg_right hg (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, show Real.log (t:ℝ) + -u = -(C*Real.log t) by unfold u; ring,
    Real.exp_neg, Real.exp_nat_mul, Real.exp_log ht', one_div]

end
end



section
open Finset
open scoped BigOperators Classical

section

variable {W Ω K A I E : Type*} [Fintype W] [DecidableEq W] [Fintype Ω] [Nonempty Ω]
  [Fintype K] [Fintype A] [Nonempty A] [Fintype I] [DecidableEq I]
  [AddCommGroup E] [Module ℝ E] [Module.Finite ℝ E]
  {t C D₀ m B : ℕ} {α γ D R H J F : ℝ} {a N : K → ℕ} {c : K → ℤ}
  {ρ : A → ℤ} {level : Ω → K}
  {obs : ∀ l, Ω → (I → SqMdDraw A B) × Fin (N l)}
  {V : Ω → E} {v : A → E} {d : K → K → ℕ} {X : W → Ω}

def SqMdOutcome (level : Ω → K) (L : K → Ω → ℤ) (d : K → K → ℕ)
    (V : Ω → E) (hit : K → A → Ω → Prop) (t q B C D₀ : ℕ)
    (α D R H F : ℝ) (X : W → Ω) : Prop :=
  SqMdAllLarge level L hit t q D₀ D X ∧
  ∀ m : ℝ, m = t ∨ m = F*t →
    SqMdClassTests level L d V (t^C) B R m (SqMdPoolCap (α/1000) (D*(H+1)) t) X

theorem SqMdOutcome_prob (W : Type*) [Fintype W] [DecidableEq W]
    (h : SqMdPopulation ρ m (t^C) γ level obs a) (c : K → ℤ) (d : K → K → ℕ)
    (hv : ∀ w, V w = SqMdEval v (obs (level w) w).1)
    (hs : SqMdSampleScale α D R H J t (Fintype.card W) (Fintype.card K)
      (Fintype.card A) (Fintype.card I) (Module.finrank ℝ E) C)
    (hd : D₀*D₀ ≤ t^C) (hF : 1 ≤ F) :
    SqAnProb (fun X : W → Ω =>
      ¬ SqMdOutcome level (SqMdLocal ρ m a c obs) d V (SqMdMeets obs)
        t (Fintype.card I) B C D₀ α D R H F X) ≤ SqMdSampleErr t := by
  let L := SqMdLocal ρ m a c obs
  let P (X : W → Ω) := ¬ SqMdAllLarge level L (SqMdMeets obs) t (Fintype.card I) D₀ D X
  let Q (n : ℝ) (X : W → Ω) := ¬ SqMdClassTests level L d V (t^C) B R n
    (SqMdPoolCap (α/1000) (D*(H+1)) t) X
  have ht := hs.prices.pos
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  have hd' : D₀ ≤ t^C := by
    apply le_trans _ hd
    simpa only [pow_two] using Nat.le_self_pow (by decide : 2 ≠ 0) D₀
  have hP : SqAnProb P ≤ SqMdRationalErr t :=
    SqMdAllLarge_prob W h c ht hd hs.large (hs.net D₀ hd')
  have hQ (n : ℝ) (hn : (t:ℝ) ≤ n) : SqAnProb (Q n) ≤ Real.exp (-(t:ℝ)/12500) :=
    (SqMdClassTests_prob W h c d hv (ht'.trans_le hn) (hs.vc n hn).1 _ R).trans (hs.vc n hn).2
  have hh : (t:ℝ) ≤ F*t := le_mul_of_one_le_left ht'.le hF
  unfold SqMdSampleErr
  rw [two_mul]
  refine le_trans (SqAnProb_mono ?_) ((SqMdUnion_pair P (fun X => Q t X ∨ Q (F*t) X)).trans
    (add_le_add hP ((SqMdUnion_pair (Q t) (Q (F*t))).trans
      (add_le_add (hQ _ le_rfl) (hQ _ hh)))))
  intro X hx
  by_contra! hbad
  apply hx
  refine ⟨not_not.mp hbad.1,fun n hn => ?_⟩
  rcases hn with rfl | rfl
  · exact not_not.mp hbad.2.1
  · exact not_not.mp hbad.2.2

theorem SqMdOutcome_choose
    (h : SqMdPopulation ρ m (t^C) γ level obs a) (c : K → ℤ) (d : K → K → ℕ)
    (hv : ∀ w, V w = SqMdEval v (obs (level w) w).1)
    (hs : SqMdSampleScale α D R H J t (Fintype.card W) (Fintype.card K)
      (Fintype.card A) (Fintype.card I) (Module.finrank ℝ E) C)
    (hd : D₀*D₀ ≤ t^C) (hF : 1 ≤ F) {P : (W → Ω) → Prop}
    (hP : SqMdSampleErr t < SqAnProb P) :
    ∃ X, P X ∧ SqMdOutcome level (SqMdLocal ρ m a c obs) d V (SqMdMeets obs)
        t (Fintype.card I) B C D₀ α D R H F X := by
  by_contra! hn
  exact hP.not_ge ((SqAnProb_mono hn).trans (SqMdOutcome_prob W h c d hv hs hd hF))

end
end




section
open Finset
open scoped BigOperators Classical

section

variable {A I K Ω : Type*} [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A] [Fintype K]
  [DecidableEq K] [Fintype Ω] {U : K → Type*} [∀ l, Fintype (U l)] [∀ l, Nonempty (U l)]
  {B m C : ℕ} {a N : K → ℕ} {γ : ℝ} {ρ : A → ℤ}

omit [DecidableEq K] [∀ l, Nonempty (U l)] in
lemma SqMdStrata_equiv {Ξ : Type*} [Fintype Ξ] (e : Ξ ≃ Ω) {level : Ω → K}
    {obs : ∀ l, Ω → U l} (h : SqMdStrata level obs) :
    SqMdStrata (level ∘ e) (fun l => obs l ∘ e) := by
  intro l P
  rw [← h l P]
  exact Fintype.expect_equiv e _ _ fun _ => rfl

theorem SqMdStrata_background :
    SqMdStrata (fun w : (Ω × (∀ i, U i)) × K => w.2)
      (fun l w => (w.1.1,w.1.2 l)) := by
  let e : (Ω × (∀ i, U i)) × K ≃ Ω × K × (∀ i, U i) :=
    (Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr (Equiv.prodComm _ _))
  exact SqMdStrata_equiv e (SqMdStrata_product (Ω := Ω) (U := U))

abbrev SqMdSample (A I K : Type*) (B : ℕ) (N : K → ℕ) :=
  ((I → SqMdDraw A B) × (∀ l, Fin (N l))) × K

def SqMdObserve (l : K) (w : SqMdSample A I K B N) := (w.1.1,w.1.2 l)

omit [Nonempty A] in
theorem SqMdPopulation_product (hs : SqMdSpread ρ m C γ)
    (h : SqMdReady (Fintype.card I) B C γ)
    (ha : ∀ l, Nat.Coprime (a l) m) (hn : ∀ l, C^3 ≤ N l) :
    SqMdPopulation ρ m C γ (fun w : SqMdSample A I K B N => w.2) SqMdObserve a := by
  have : ∀ l, Nonempty (Fin (N l)) :=
    fun l => ⟨⟨0,lt_of_lt_of_le (pow_pos (SqMdReady_pos h) _) (hn l)⟩⟩
  exact ⟨SqMdStrata_background (U := fun l => Fin (N l)),hs,h,ha,hn⟩

omit [Fintype A] [Nonempty A] [Fintype K] [DecidableEq K] [DecidableEq I] in
lemma SqMdObserve_word {E : Type*} [AddCommGroup E] (v : A → E)
    (w : SqMdSample A I K B N) :
    SqMdEval v w.1.1 = SqMdEval v (SqMdObserve w.2 w).1 := rfl

end
end





section
open Finset
open scoped BigOperators Classical

section

variable {A I K Ω : Type*} [Fintype A] [Fintype I] {B C m a N G Q H z₀ : ℕ}
  {γ : ℝ} {ρ : A → ℤ}


def SqMdRep (ρ : A → ℤ) (m : ℕ) (i : A) := ρ i % m

omit [Fintype A] in
lemma SqMdRep_bound (ρ : A → ℤ) (hm : 0 < m) (i : A) :
    |SqMdRep ρ m i| ≤ (m:ℤ) := by
  have hp : (0:ℤ) < m := by exact_mod_cast hm
  rw [SqMdRep, abs_of_nonneg (Int.emod_nonneg _ hp.ne')]
  exact (Int.emod_lt_of_pos _ hp).le

theorem SqMdSpread_rep (h : SqMdSpread ρ m C γ) : SqMdSpread (SqMdRep ρ m) m C γ := by
  intro u hu hx hb
  have he (i : A) : SqMdRep ρ m i • u = ρ i • u := by
    conv_rhs => lhs; rw [← Int.emod_add_mul_ediv (ρ i) m]
    rw [add_smul, mul_comm (m:ℤ), mul_smul, natCast_zsmul, hx, smul_zero, add_zero]
    rfl
  simp_rw [he]
  exact h u hu hx hb

lemma SqMdEps_abs (d : Fin B × Fin B) : |SqMdEps d| ≤ (B:ℤ) := by
  unfold SqMdEps
  rw [abs_le]
  omega

omit [Fintype A] in
lemma SqMdEval_int_bound (hρ : ∀ i, |ρ i| ≤ (m:ℤ)) (w : I → SqMdDraw A B) :
    |SqMdEval ρ w| ≤ (Fintype.card I:ℤ)*B*m := by
  unfold SqMdEval
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum
    (g := fun _ => (B:ℤ)*m) ?_) ?_)
  · intro j _
    rw [zsmul_eq_mul, Int.cast_id, abs_mul]
    exact mul_le_mul (SqMdEps_abs _) (hρ _) (abs_nonneg _) (by positivity)
  · rw [sum_const, nsmul_eq_mul, card_univ, mul_assoc]

omit [Fintype A] in
lemma SqMdLabel_positive (hm : 0 < m) (hρ : ∀ i, |ρ i| ≤ (m:ℤ))
    (hz : a*Fintype.card I*B < z₀) (w : (I → SqMdDraw A B) × Fin N) :
    0 < SqMdLabel ρ m a ((m:ℤ)*z₀) w := by
  have hp : (0:ℤ) < m := by exact_mod_cast hm
  have h₁ := mul_lt_mul_of_pos_right (show (a:ℤ)*Fintype.card I*B < z₀ by exact_mod_cast hz) hp
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp (SqMdEval_int_bound hρ w.1)).1
    (show (0:ℤ) ≤ a by positivity)
  unfold SqMdLabel
  linarith [show (0:ℤ) ≤ m*w.2.val by positivity]



def SqMdPhysical (ρ : A → ℤ) (m G Q H z₀ : ℕ)
    (w : (I → SqMdDraw A B) × Fin N) : ℤ :=
  (G:ℤ)*(m*(H*((z₀:ℤ)+w.2.val)) + Q*SqMdEval ρ w.1)

omit [Fintype A] in
theorem SqMdPhysical_normalize (ρ : A → ℤ) (m G H z₀ : ℕ) (hq : Q = H*a)
    (w : (I → SqMdDraw A B) × Fin N) :
    SqMdPhysical ρ m G Q H z₀ w = (G:ℤ)*H*SqMdLabel ρ m a ((m:ℤ)*z₀) w := by
  unfold SqMdPhysical SqMdLabel
  rw [hq,Nat.cast_mul]
  ring

omit [Fintype A] in
theorem SqMdPhysical_nat (hm : 0 < m) (hG : 0 < G) (hH : 0 < H)
    (hq : Q = H*a) (hρ : ∀ i, |ρ i| ≤ (m:ℤ)) (hz : a*Fintype.card I*B < z₀)
    (w : (I → SqMdDraw A B) × Fin N) :
    0 < SqMdPhysical ρ m G Q H z₀ w ∧
    (SqMdPhysical ρ m G Q H z₀ w).toNat = G*H*(SqMdLabel ρ m a ((m:ℤ)*z₀) w).toNat := by
  have hl := SqMdLabel_positive hm hρ hz w
  rw [SqMdPhysical_normalize ρ m G H z₀ hq]
  refine ⟨by positivity,?_⟩
  apply Int.ofNat_inj.mp
  rw [Int.toNat_of_nonneg (by positivity), Nat.cast_mul, Nat.cast_mul,
    Int.toNat_of_nonneg hl.le]


lemma SqMdMask_natural {level : Ω → K} {L : K → Ω → ℤ} {d : K → K → ℕ}
    {j : K} {S : Finset K} {p y : ℕ} {w : Ω} {n : ℕ}
    (hn : L (level w) w = (n:ℤ)) :
    SqMdMask level L d j S p y w ↔
      level w ∈ S ∧ d j (level w)*n ≡ y [MOD p] := by
  rw [SqMdMask, hn, Nat.modEq_iff_dvd, Nat.cast_mul, ← dvd_neg, neg_sub]

end
end



section
open Finset
open scoped BigOperators Classical

section

variable {Q H t s C q B m : ℕ}

def SqMdStart (Q H t s : ℕ) := Q/H * t^s

lemma SqMdStart_mul (hd : H ∣ Q) (t s : ℕ) :
    H*SqMdStart Q H t s = Q*t^s := by
  rw [SqMdStart, ← mul_assoc, Nat.mul_div_cancel' hd]

lemma SqMdStart_one (hq : 0 < Q) (hd : H ∣ Q) : 0 < Q/H := by
  have hh : H*(Q/H) ≠ 0 := by rwa [Nat.mul_div_cancel' hd, ← Nat.pos_iff_ne_zero]
  exact Nat.pos_of_ne_zero (right_ne_zero_of_mul hh)

lemma SqMdStart_large (hq : 0 < Q) (hd : H ∣ Q) (ht : 0 < t) (hs : 3*C ≤ s) :
    (t^C)^3 ≤ SqMdStart Q H t s := by
  rw [← pow_mul, Nat.mul_comm C, SqMdStart]
  exact (Nat.pow_le_pow_right ht hs).trans (Nat.le_mul_of_pos_left _ (SqMdStart_one hq hd))

lemma SqMdStart_range (hd : H ∣ Q) (t s : ℕ) (u : Fin (SqMdStart Q H t s+1)) :
    H * (SqMdStart Q H t s + u.val) ∈ Icc (Q*t^s) (2*(Q*t^s)) := by
  have hu : u.val ≤ SqMdStart Q H t s := by omega
  have hh := Nat.mul_le_mul_left H hu
  rw [SqMdStart_mul hd] at hh
  rw [Nat.mul_add, SqMdStart_mul hd, mem_Icc]
  omega

lemma SqMdStart_rep (hq : 0 < Q) (hd : H ∣ Q) {z : ℕ} (hz : H ∣ z)
    (hr : z ∈ Icc (Q*t^s) (2*(Q*t^s))) :
    ∃! u : Fin (SqMdStart Q H t s+1), H * (SqMdStart Q H t s + u.val) = z := by
  have hp := Nat.pos_of_dvd_of_pos hd hq
  obtain ⟨z,rfl⟩ := hz
  obtain ⟨hl,hu⟩ := mem_Icc.mp hr
  rw [← SqMdStart_mul hd] at hl hu
  rw [mul_left_comm] at hu
  have h₁ := Nat.le_of_mul_le_mul_left hl hp
  have h₂ := Nat.le_of_mul_le_mul_left hu hp
  refine ⟨⟨z-SqMdStart Q H t s,by omega⟩,?_,?_⟩
  · simp [Nat.add_sub_of_le h₁]
  · intro y hy
    apply Fin.ext
    have := Nat.eq_of_mul_eq_mul_left hp hy
    simp only
    omega

lemma SqMdStart_words (hq : 0 < Q) (hd : H ∣ Q) (ht : 2 ≤ t) (hs : 3 ≤ s)
    (hw : q ≤ t) (hb : B ≤ t) :
    Q/H*q*B < SqMdStart Q H t s := by
  rw [SqMdStart, Nat.mul_assoc]
  apply Nat.mul_lt_mul_of_pos_left _ (SqMdStart_one hq hd)
  refine lt_of_le_of_lt (Nat.mul_le_mul hw hb) ?_
  rw [← pow_two]
  exact Nat.pow_lt_pow_right (by omega) (by omega)

lemma SqMdStep_unit (hu : Nat.Coprime Q m) (hd : H ∣ Q) :
    Nat.Coprime (Q/H) m :=
  Nat.Coprime.of_dvd_left ⟨H, by rw [Nat.mul_comm, Nat.mul_div_cancel' hd]⟩ hu

end

section

variable {A I K : Type*} [Fintype A] [Fintype I] [DecidableEq I] [Fintype K]
  [DecidableEq K] {Q m t C B : ℕ} {H s : K → ℕ} {γ : ℝ} {ρ : A → ℤ}

def SqMdSteps (Q t : ℕ) (H s : K → ℕ) (l : K) := SqMdStart Q (H l) t (s l)+1

def SqMdOrigin (Q t m : ℕ) (H s : K → ℕ) (l : K) : ℤ :=
  (m:ℤ)*SqMdStart Q (H l) t (s l)

theorem SqMdPopulation_tower (hu : Nat.Coprime Q m) (hq : 0 < Q) (hd : ∀ l, H l ∣ Q)
    (ht : 0 < t) (hs : ∀ l, 3*C ≤ s l) (hv : SqMdSpread ρ m (t^C) γ)
    (hr : SqMdReady (Fintype.card I) B (t^C) γ) :
    SqMdPopulation (SqMdRep ρ m) m (t^C) γ
      (fun w : SqMdSample A I K B (SqMdSteps Q t H s) => w.2)
      SqMdObserve (fun l => Q/H l) :=
  SqMdPopulation_product (SqMdSpread_rep hv) hr (fun l => SqMdStep_unit hu (hd l))
    (fun l => (SqMdStart_large hq (hd l) ht (hs l)).trans (Nat.le_succ _))

omit [Fintype A] [DecidableEq I] [Fintype K] [DecidableEq K] in
theorem SqMdLocal_tower (hm : 0 < m) (hq : 0 < Q) (hd : ∀ l, H l ∣ Q)
    (ht : 2 ≤ t) (hs : ∀ l, 3 ≤ s l) (hw : Fintype.card I ≤ t) (hb : B ≤ t)
    (ρ : A → ℤ) (l : K) (w : SqMdSample A I K B (SqMdSteps Q t H s)) :
    0 < SqMdLocal (SqMdRep ρ m) m (fun l => Q/H l) (SqMdOrigin Q t m H s) SqMdObserve l w :=
  SqMdLabel_positive hm (SqMdRep_bound ρ hm)
    (SqMdStart_words hq (hd l) ht (hs l) hw hb) (SqMdObserve l w)

end
end





section
open Finset
open scoped Classical

section

variable {A D W : Type*}

noncomputable def SqPrSq [Fintype A] (x : A → ℝ) : ℝ := ∑ a, (x a)^2

noncomputable def SqPrDot [Fintype A] (x y : A → ℝ) : ℝ := ∑ a, x a * y a

noncomputable def SqPrEval [Fintype D] (i : D → A) (c : D → ℝ) (x : A → ℝ) : ℝ :=
  ∑ j, c j * x (i j)

noncomputable def SqPrHits [Fintype D] (i : D → A) (I : Finset A) : ℕ :=
  (univ.filter fun j => i j ∈ I).card

noncomputable def SqPrSpikes (T : Finset W) (f : W → ℝ) (δ : ℝ) : Finset W :=
  T.filter fun w => δ ≤ |f w|



def SqPrInc [Fintype D] [Fintype A] (i : W → D → A) (h k C : ℝ) : Prop :=
  ∀ (I : Finset A) (S : Finset W),
    let L : ℝ := ∑ w ∈ S, (SqPrHits (i w) I : ℝ)
    h * S.card ≤ L →
    k * Fintype.card D * I.card * S.card ≤ L * Fintype.card A →
    L ≤ C * I.card


def SqPrStrong [Fintype D] [Fintype A] (i : W → D → A) (c : W → D → ℝ)
    (u E δ C : ℝ) : Prop :=
  ∀ (x : A → ℝ), (∀ a, |x a| ≤ u) → SqPrSq x ≤ E →
    ∀ S : Finset W, (∀ w ∈ S, δ ≤ |SqPrEval (i w) (c w) x|) →
    ∑ w ∈ S, SqPrEval (i w) (c w) x ^ 2 ≤ C * Fintype.card D * SqPrSq x


def SqPrLocal [Fintype D] [Fintype A] (i : W → D → A) (c : W → D → ℝ)
    (r : ℕ) (C : ℝ) : Prop :=
  ∀ (S : Finset W), S.card ≤ r → ∀ x : A → ℝ,
    ∑ w ∈ S, SqPrEval (i w) (c w) x ^ 2 ≤ C * Fintype.card D * SqPrSq x

lemma SqPrSpikes_mem {T : Finset W} {f : W → ℝ} {δ : ℝ} {w : W} :
    w ∈ SqPrSpikes T f δ ↔ w ∈ T ∧ δ ≤ |f w| := mem_filter

lemma SqPrSpikes_sub (T : Finset W) (f : W → ℝ) (δ : ℝ) :
    SqPrSpikes T f δ ⊆ T := filter_subset _ _

lemma SqPr_lower {T : Finset W} {f : W → ℝ} {r : ℝ}
    (h : ∀ w ∈ T, r ≤ f w) : T.card * r ≤ ∑ w ∈ T, f w := by
  simpa only [sum_const, nsmul_eq_mul] using sum_le_sum h

lemma SqPr_upper {T : Finset W} {f : W → ℝ} {r : ℝ}
    (h : ∀ w ∈ T, f w ≤ r) : ∑ w ∈ T, f w ≤ T.card * r := by
  simpa only [sum_const, nsmul_eq_mul] using sum_le_sum h

lemma SqPr_square_lower {T : Finset W} {f : W → ℝ} {δ : ℝ} (hd : 0 ≤ δ)
    (h : ∀ w ∈ T, δ ≤ |f w|) : T.card * δ^2 ≤ ∑ w ∈ T, f w ^ 2 := by
  apply SqPr_lower
  intro w hw
  exact sq_le_sq.mpr (by rw [abs_of_nonneg hd]; exact h w hw)

variable [Fintype A]

lemma SqPrSq_nonneg (x : A → ℝ) : 0 ≤ SqPrSq x :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma SqPrSq_coord (x : A → ℝ) (a : A) : x a ^ 2 ≤ SqPrSq x :=
  single_le_sum (f := fun b => x b ^ 2) (fun _ _ => sq_nonneg _) (mem_univ a)

lemma SqPrSq_scale (x : A → ℝ) (r : ℝ) :
    SqPrSq (fun a => r * x a) = r^2 * SqPrSq x := by
  simp only [SqPrSq, mul_pow, mul_sum]

lemma SqPrDot_self (x : A → ℝ) : SqPrDot x x = SqPrSq x := by
  simp only [SqPrDot, SqPrSq, pow_two]

lemma SqPrDot_comm (x y : A → ℝ) : SqPrDot x y = SqPrDot y x :=
  sum_congr rfl fun _ _ => mul_comm _ _

lemma SqPrDot_cs (x y : A → ℝ) : (SqPrDot x y)^2 ≤ SqPrSq x * SqPrSq y :=
  sum_mul_sq_le_sq_mul_sq _ _ _

lemma SqPrDot_scale (x y : A → ℝ) (r : ℝ) :
    SqPrDot (fun a => r * x a) y = r * SqPrDot x y := by
  simp only [SqPrDot, mul_assoc, mul_sum]

variable [Fintype D]

omit [Fintype A] in
lemma SqPrEval_scale (i : D → A) (c : D → ℝ) (x : A → ℝ) (r : ℝ) :
    SqPrEval i c (fun a => r * x a) = r * SqPrEval i c x := by
  simp only [SqPrEval, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [Fintype A] in
lemma SqPrEval_add (i : D → A) (c : D → ℝ) (x y : A → ℝ) :
    SqPrEval i c (fun a => x a + y a) = SqPrEval i c x + SqPrEval i c y := by
  simp only [SqPrEval, mul_add, sum_add_distrib]

omit [Fintype A] in
lemma SqPrEval_sub (i : D → A) (c : D → ℝ) (x y : A → ℝ) :
    SqPrEval i c (fun a => x a - y a) = SqPrEval i c x - SqPrEval i c y := by
  simp only [SqPrEval, mul_sub, sum_sub_distrib]

omit [Fintype A] in
lemma SqPrEval_sum {J : Type*} (i : D → A) (c : D → ℝ) (S : Finset J)
    (x : J → A → ℝ) :
    SqPrEval i c (fun a => ∑ j ∈ S, x j a) = ∑ j ∈ S, SqPrEval i c (x j) := by
  simp only [SqPrEval, mul_sum]
  exact sum_comm

omit [Fintype A] in
lemma SqPrEval_abs (i : D → A) {c : D → ℝ} (hc : ∀ j, |c j| ≤ 1) (x : A → ℝ) :
    |SqPrEval i c x| ≤ ∑ j, |x (i j)| := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro j hj
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hc _)

omit [Fintype A] in
lemma SqPrEval_sup (i : D → A) {c : D → ℝ} (hc : ∀ j, |c j| ≤ 1)
    {x : A → ℝ} {u : ℝ} (hx : ∀ a, |x a| ≤ u) :
    |SqPrEval i c x| ≤ Fintype.card D * u :=
  (SqPrEval_abs i hc x).trans <| by
    simpa only [card_univ] using (SqPr_upper (T := univ) (f := fun j => |x (i j)|)
      fun j _ => hx _)

omit [Fintype A] in
lemma SqPrEval_hits (i : D → A) {c : D → ℝ} (hc : ∀ j, |c j| ≤ 1)
    (I : Finset A) {x : A → ℝ} {u : ℝ} (hx : ∀ a ∈ I, |x a| ≤ u) :
    |SqPrEval i c (fun a => if a ∈ I then x a else 0)| ≤ SqPrHits i I * u := by
  refine (SqPrEval_abs i hc _).trans ?_
  simp only [apply_ite abs, abs_zero, ← sum_filter]
  exact SqPr_upper fun j hj => hx _ (mem_filter.mp hj).2

lemma SqPrStrong_count {i : W → D → A} {c : W → D → ℝ} {u E δ C : ℝ}
    (hs : SqPrStrong i c u E δ C) (hδ : 0 < δ)
    {x : A → ℝ} (hu : ∀ a, |x a| ≤ u) (he : SqPrSq x ≤ E) (S : Finset W)
    (hS : ∀ w ∈ S, δ ≤ |SqPrEval (i w) (c w) x|) :
    (S.card : ℝ) ≤ C * Fintype.card D * SqPrSq x / δ^2 :=
  (le_div_iff₀ (by positivity)).mpr ((SqPr_square_lower hδ.le hS).trans (hs _ hu he _ hS))

lemma SqPrInc_apply {i : W → D → A} {h k C y : ℝ} (hi : SqPrInc i h k C)
    (I : Finset A) (hy : h ≤ y)
    (hr : k * Fintype.card D * I.card ≤ y * Fintype.card A)
    (S : Finset W) (hS : ∀ w ∈ S, y ≤ (SqPrHits (i w) I : ℝ)) :
    ∑ w ∈ S, (SqPrHits (i w) I : ℝ) ≤ C * I.card := by
  have hl := SqPr_lower hS
  apply hi I S
  · rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg _)).trans hl
  · refine (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)).trans ?_
    rw [mul_right_comm, mul_comm y]
    exact mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)

end
end




section
open Finset
open scoped Classical BigOperators

section

variable {Ω ι κ : Type*} [Fintype Ω]

noncomputable def SqPrProb (P : Ω → Prop) : ℝ := 𝔼 x, if P x then (1:ℝ) else 0

lemma SqPrProb_card (P : Ω → Prop) :
    SqPrProb P = ((univ.filter P).card : ℝ) / Fintype.card Ω := by
  simp only [SqPrProb, Fintype.expect_eq_sum_div_card, ← sum_filter, sum_const,
    nsmul_eq_mul, mul_one]

lemma SqPrProb_nonneg (P : Ω → Prop) : 0 ≤ SqPrProb P := by
  rw [SqPrProb_card]
  positivity

lemma SqPrProb_mono {P Q : Ω → Prop} (h : ∀ x, P x → Q x) : SqPrProb P ≤ SqPrProb Q := by
  refine expect_le_expect fun x _ => ?_
  by_cases hx : P x
  · rw [ite_eq_left hx, ite_eq_left (h _ hx)]
  · rw [ite_eq_right hx]
    split <;> norm_num

lemma SqPrProb_empty {P : Ω → Prop} (h : ∀ x, ¬ P x) : SqPrProb P = 0 := by
  unfold SqPrProb
  exact expect_eq_zero fun x _ => ite_eq_right (h x)

lemma SqPrProb_or (P Q : Ω → Prop) :
    SqPrProb (fun x => P x ∨ Q x) ≤ SqPrProb P + SqPrProb Q := by
  unfold SqPrProb
  rw [← expect_add_distrib]
  refine expect_le_expect fun x _ => ?_
  by_cases hp : P x <;> by_cases hq : Q x <;> norm_num [hp,hq]

lemma SqPrProb_union {P : Ω → Prop} (s : Finset ι) (Q : ι → Ω → Prop)
    (h : ∀ x, P x → ∃ j ∈ s, Q j x) :
    SqPrProb P ≤ ∑ j ∈ s, SqPrProb (Q j) := by
  unfold SqPrProb
  rw [← expect_sum_comm]
  refine expect_le_expect fun x _ => ?_
  have hn : ∀ j, 0 ≤ (if Q j x then (1:ℝ) else 0) := fun j => by split <;> norm_num
  by_cases hp : P x
  · obtain ⟨j,hj,hq⟩ := h x hp
    refine le_trans ?_ (single_le_sum (fun j _ => hn j) hj)
    rw [ite_eq_left hq, ite_eq_left hp]
  · rw [ite_eq_right hp]
    exact sum_nonneg fun j _ => hn j

lemma SqPrProb_union_le {P : Ω → Prop} (s : Finset ι) (Q : ι → Ω → Prop)
    {r : ℝ} (h : ∀ x, P x → ∃ j ∈ s, Q j x)
    (hq : ∀ j ∈ s, SqPrProb (Q j) ≤ r) :
    SqPrProb P ≤ s.card * r := (SqPrProb_union s Q h).trans (SqPr_upper hq)

lemma SqPrProb_markov {P : Ω → Prop} (f : Ω → ℝ) (hf : ∀ x, 0 ≤ f x)
    {r : ℝ} (h : ∀ x, P x → r ≤ f x) :
    SqPrProb P * r ≤ 𝔼 x, f x := by
  unfold SqPrProb
  rw [expect_mul]
  refine expect_le_expect fun x _ => ?_
  split
  · rw [one_mul]
    exact h x ‹_›
  · rw [zero_mul]
    exact hf _

lemma SqPrProb_exists [Nonempty Ω] {P : Ω → Prop} (h : SqPrProb P < 1) :
    ∃ x, ¬ P x := by
  by_contra! h'
  simp [SqPrProb, h'] at h

lemma SqPrExpect_pair [Fintype ι] {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M]
    (f : Ω × ι → M) :
    𝔼 x, f x = 𝔼 y, 𝔼 z, f (y,z) := by
  rw [← univ_product_univ, expect_product]

lemma SqPrExpect_pi [Fintype ι] [DecidableEq ι] {K : Type*} [Semifield K] [CharZero K]
    (f : ι → Ω → K) :
    𝔼 x : ι → Ω, ∏ j, f j (x j) = ∏ j, 𝔼 y, f j y := by
  simp only [Fintype.expect_eq_sum_div_card, prod_div_distrib, prod_const,
    card_univ, Fintype.card_fun, Nat.cast_pow, Fintype.prod_sum]

lemma SqPrExpect_pi_sub [Nonempty Ω] [Fintype ι] [DecidableEq ι]
    {K : Type*} [Semifield K] [CharZero K] (s : Finset ι) (f : ι → Ω → K) :
    𝔼 x : ι → Ω, ∏ j ∈ s, f j (x j) = ∏ j ∈ s, 𝔼 y, f j y := by
  have he (j : ι) : (𝔼 y, if j ∈ s then f j y else (1:K)) =
      if j ∈ s then 𝔼 y, f j y else 1 := by
    by_cases hj : j ∈ s <;> simp [hj]
  simpa only [he, prod_ite_mem_eq] using
    (SqPrExpect_pi (fun j y => if j ∈ s then f j y else (1:K)))

lemma SqPrExpect_pi_pow [Nonempty Ω] [Fintype ι] [DecidableEq ι]
    {K : Type*} [Semifield K] [CharZero K] (s : Finset ι) (f : Ω → K) :
    𝔼 x : ι → Ω, ∏ j ∈ s, f (x j) = (𝔼 y, f y)^s.card := by
  simpa only [prod_const] using (SqPrExpect_pi_sub s (fun _ => f))

lemma SqPrExpect_at [Nonempty Ω] [Fintype ι] [DecidableEq ι]
    {K : Type*} [Semifield K] [CharZero K] (j : ι) (f : Ω → K) :
    𝔼 x : ι → Ω, f (x j) = 𝔼 y, f y := by
  simpa using (SqPrExpect_pi_pow ({j} : Finset ι) f)

lemma SqPrExpect_two [Nonempty Ω] [Fintype ι] [DecidableEq ι]
    {K : Type*} [Semifield K] [CharZero K] {j l : ι} (h : j ≠ l) (f g : Ω → K) :
    𝔼 x : ι → Ω, f (x j) * g (x l) = (𝔼 y, f y) * (𝔼 y, g y) := by
  simpa [h, Ne.symm h] using
    (SqPrExpect_pi_sub ({j,l} : Finset ι) (fun k y => if k = j then f y else g y))

lemma SqPrProb_univ [Fintype ι] {P : Ω → Prop} (Q : ι → Ω → Prop)
    {r : ℝ} (h : ∀ x, P x → ∃ j, Q j x)
    (hq : ∀ j, SqPrProb (Q j) ≤ r) :
    SqPrProb P ≤ Fintype.card ι * r := by
  simpa only [card_univ] using
    (SqPrProb_union_le (P := P) univ Q (fun x hx => by
      obtain ⟨j,hj⟩ := h x hx
      exact ⟨j,mem_univ _,hj⟩) (fun j _ => hq j))

end
end





section
open Finset
open scoped Classical BigOperators

section

variable {A D W : Type*}

lemma SqPr_choose_exp {n z : ℕ} {r : ℝ} (h : (n:ℝ) ≤ z * Real.exp r) :
    (n.choose z : ℝ) ≤ Real.exp (z * (1+r)) := by
  calc
    _ ≤ (n:ℝ)^z / z.factorial := Nat.choose_le_pow_div _ _
    _ ≤ ((z:ℝ) * Real.exp r)^z / z.factorial := by gcongr
    _ = ((z:ℝ)^z / z.factorial) * Real.exp (z*r) := by
      rw [mul_pow, Real.exp_nat_mul]
      ring
    _ ≤ Real.exp z * Real.exp (z*r) :=
      mul_le_mul_of_nonneg_right (Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg _) _)
        (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

lemma SqPrProb_exp {Ω : Type*} [Fintype Ω] {P : Ω → Prop} (f : Ω → ℝ)
    {r b : ℝ} (hf : (𝔼 x, Real.exp (f x)) ≤ Real.exp b)
    (hp : ∀ x, P x → r+b ≤ f x) : SqPrProb P ≤ Real.exp (-r) := by
  have hm := SqPrProb_markov (P := P) (fun x => Real.exp (f x))
    (fun _ => (Real.exp_pos _).le) (r := Real.exp (r+b))
    (fun x hx => Real.exp_le_exp.mpr (hp x hx))
  apply le_of_mul_le_mul_right _ (Real.exp_pos (r+b))
  rw [← Real.exp_add, show -r + (r+b) = b by ring]
  exact hm.trans hf

variable [Fintype D]

noncomputable def SqPrHitSum (i : W → D → A) (I : Finset A) (S : Finset W) : ℝ :=
  ∑ w ∈ S, (SqPrHits (i w) I : ℝ)

lemma SqPrHitSum_nonneg (i : W → D → A) (I : Finset A) (S : Finset W) :
    0 ≤ SqPrHitSum i I S := sum_nonneg fun _ _ => Nat.cast_nonneg _

variable [Fintype A] [Nonempty A] [DecidableEq D]

lemma SqPrHit_one (I : Finset A) (r : ℝ) :
    (𝔼 a : A, if a ∈ I then Real.exp r else 1) ≤
      Real.exp (Real.exp r * I.card / Fintype.card A) := by
  calc
    _ ≤ (𝔼 a : A, ((if a ∈ I then Real.exp r else 0)+1)) := by
      refine expect_le_expect fun a _ => ?_
      split <;> linarith
    _ = Real.exp r * I.card / Fintype.card A + 1 := by
      rw [expect_add_distrib, Fintype.expect_const, Fintype.expect_eq_sum_div_card,
        sum_ite_mem_eq, sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := Real.add_one_le_exp _

lemma SqPrHit_word (I : Finset A) (r : ℝ) :
    (𝔼 i : D → A, Real.exp (r * (SqPrHits i I : ℝ))) ≤
      Real.exp (Fintype.card D * (Real.exp r * I.card / Fintype.card A)) := by
  let f (z : A) := if z ∈ I then Real.exp r else 1
  have he (i : D → A) : Real.exp (r * (SqPrHits i I : ℝ)) = ∏ j, f (i j) := by
    unfold SqPrHits f
    rw [mul_comm, Real.exp_nat_mul, ← prod_filter, prod_const]
  simp_rw [he]
  rw [SqPrExpect_pi_pow univ f, card_univ, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (expect_nonneg fun a _ => by split <;> positivity)
    (SqPrHit_one I r) _

variable [Fintype W] [DecidableEq W]

lemma SqPrHit_mgf (I : Finset A) (S : Finset W) (r : ℝ) :
    (𝔼 i : W → D → A, Real.exp (r * SqPrHitSum i I S)) ≤
      Real.exp (Real.exp r * Fintype.card D * I.card * S.card / Fintype.card A) := by
  let f (i : D → A) := Real.exp (r * (SqPrHits i I : ℝ))
  have he (i : W → D → A) : Real.exp (r * SqPrHitSum i I S) = ∏ j ∈ S, f (i j) := by
    rw [SqPrHitSum, mul_sum, Real.exp_sum]
  simp_rw [he]
  rw [SqPrExpect_pi_pow S f]
  refine (pow_le_pow_left₀ (expect_nonneg fun _ _ => (Real.exp_pos _).le)
    (SqPrHit_word (D := D) I r) S.card).trans ?_
  rw [← Real.exp_nat_mul]
  apply le_of_eq
  congr 1
  ring

def SqPrHitBad (h v : ℝ) (I : Finset A) (S : Finset W) (i : W → D → A) : Prop :=
  h * S.card ≤ SqPrHitSum i I S ∧
  Real.exp v * Fintype.card D * I.card * S.card ≤ SqPrHitSum i I S * Fintype.card A ∧
  64 * I.card < SqPrHitSum i I S

omit [DecidableEq D] [Fintype W] [DecidableEq W] in
lemma SqPrHitBad_rate {h v r : ℝ} {I : Finset A} {S : Finset W} {i : W → D → A}
    (hv : 2 ≤ v) (hr : v ≤ r)
    (ht : Real.exp r * Fintype.card D * I.card * S.card ≤ SqPrHitSum i I S * Fintype.card A)
    (hb : SqPrHitBad h v I S i) :
    12 * r * I.card + h * v / 4 * S.card +
      Real.exp r * Fintype.card D * I.card * S.card / Fintype.card A ≤
    r * SqPrHitSum i I S := by
  obtain ⟨hl,_,hz⟩ := hb
  have hL := SqPrHitSum_nonneg i I S
  have h1 := mul_le_mul_of_nonneg_left hl (show 0 ≤ v by linarith)
  have h2 := mul_le_mul_of_nonneg_right hr hL
  have h3 := mul_le_mul_of_nonneg_right hv hL
  have h4 := mul_le_mul_of_nonneg_left hz.le (show 0 ≤ r by linarith)
  have ha : 0 < (Fintype.card A : ℝ) := by positivity
  have h5 := (div_le_iff₀ ha).mpr ht
  linarith

lemma SqPrHitBad_tail {h v : ℝ} (hh : 1 ≤ h) (hv : 2 ≤ v) {I : Finset A} {S : Finset W}
    (r : ℝ) (hr : v ≤ r)
    (ht : r = v ∨ Real.exp r * Fintype.card D * I.card ≤ (Fintype.card A : ℝ)) :
    SqPrProb (SqPrHitBad (D := D) h v I S) ≤
      Real.exp (-(12 * r * I.card + h * v / 4 * S.card)) := by
  apply SqPrProb_exp _ (SqPrHit_mgf I S r)
  intro i hb
  refine SqPrHitBad_rate hv hr ?_ hb
  rcases ht with ht|ht
  · rw [ht]
    exact hb.2.1
  · have hl : (S.card : ℝ) ≤ SqPrHitSum i I S := by
      exact le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hh) hb.1
    exact (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)).trans
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _))

end
end
