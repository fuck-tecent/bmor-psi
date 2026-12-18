import Conjectures.PaperProblems.KnuthCyclicEquality.PartOne

namespace AimeKnuthMaxEq

section KnuthRelabelSource

/- Renaming applicants does not alter the expected number of proposals. -/

open Finset Function StableMarriage KnuthStableMarriage
namespace KnuthDA

variable {n : ℕ}

def renameLists (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Lists n) where
  toFun P := P ∘ σ
  invFun P := P ∘ σ.symm
  left_inv P := by funext i; simp
  right_inv P := by funext i; simp

theorem expected_rename (Q : Priorities n) (σ : Equiv.Perm (Fin n)) :
    expectedProposals (fun w => σ.trans (Q w)) = expectedProposals Q := by
  unfold expectedProposals
  congr 1
  rw [← Equiv.sum_comp (renameLists σ)]
  exact Finset.sum_congr rfl (fun P _ =>
    congrArg Nat.cast (num_rename ⟨P,Q⟩ σ))

end KnuthDA

end KnuthRelabelSource

section KnuthRenameSource

/- The original algorithm picks the least free applicant. Its certificate
allows independent permutations of school and applicant labels. -/
open Finset KnuthDA KnuthStableMarriage Function
namespace KnuthMax
variable {n : ℕ}

def schoolMap (e : Equiv.Perm (Fin n)) : Equiv.Perm (Priorities n) where
  toFun P i := e.trans (P i)
  invFun P i := e.symm.trans (P i)
  left_inv P := by funext i; ext; simp
  right_inv P := by funext i; ext; simp

lemma school_ranks (e : Equiv.Perm (Fin n)) (P Q : Priorities n) :
    ranks (schoolMap e P) (Q ∘ e) = ranks P Q := by
  have he (r) : Certificate ⟨schoolMap e P,Q ∘ e⟩ r ↔ Certificate ⟨P,Q⟩ r := by
    constructor
    · intro h i
      obtain ⟨w,h1,h2⟩ := h i
      exact ⟨e w,h1,h2⟩
    · intro h i
      obtain ⟨w,h1,h2⟩ := h i
      obtain ⟨u,rfl⟩ := e.surjective w
      exact ⟨u,h1,h2⟩
  exact le_antisymm (least_result ((he _).mpr (certificate _)))
    (least_result ((he _).mp (certificate _)))

lemma school_expected (e : Equiv.Perm (Fin n)) (Q : Priorities n) :
    expectedProposals (Q ∘ e) = expectedProposals Q := by
  unfold expectedProposals
  congr 1
  rw [← Equiv.sum_comp (schoolMap e)]
  refine sum_congr rfl fun P _ => ?_
  change ((∑ i, ranks (schoolMap e P) (Q ∘ e) i : ℕ) : ℝ) = _
  rw [school_ranks]
  rfl

lemma school_menu (e : Equiv.Perm (Fin n)) (P Q : Priorities n) (i : Fin n) :
    menu (schoolMap e P) (Q ∘ e) i = (menu P Q i).map e.symm.toEmbedding := by
  have hs (T : Priorities n) (a : Fin n) :
      Seat (schoolMap e T) (Q ∘ e) i a ↔ Seat T Q i (e a) := by
    unfold Seat
    rw [school_ranks]
    rfl
  ext a
  rw [mem_menu,mem_map]
  constructor
  · rintro ⟨R,hr,hR⟩
    obtain ⟨T,rfl⟩ := (schoolMap e).surjective R
    have hT : SameOthers P T i := by
      intro j hj
      apply Equiv.ext
      intro w
      obtain ⟨u,rfl⟩ := e.surjective w
      exact DFunLike.congr_fun (hr j hj) u
    exact ⟨e a,mem_menu.mpr ⟨T,hT,(hs T a).mp hR⟩,e.symm_apply_apply a⟩
  · rintro ⟨w,hw,he⟩
    have he' : w = e a := (e.symm_apply_eq).mp he
    subst w
    obtain ⟨T,hT,hR⟩ := mem_menu.mp hw
    refine ⟨schoolMap e T,?_,(hs T a).mpr hR⟩
    intro j hj
    change e.trans (T j) = e.trans (P j)
    rw [hT j hj]

theorem school_hinge (e : Equiv.Perm (Fin n)) (Q : Priorities n) (k : ℕ) :
    menuHinge (Q ∘ e) k = menuHinge Q k := by
  apply sum_congr rfl
  intro i _
  rw [← Equiv.sum_comp (schoolMap e)]
  simp only [size,school_menu,card_map]

lemma cyclic_label (Q : Priorities n) (e : Equiv.Perm (Fin n)) :
    IsCyclic (Q ∘ e) → IsCyclic Q := by
  rintro ⟨m,w,h⟩
  exact ⟨m,w.trans e,h⟩

theorem cyclic_value {Q : Priorities n} (h : IsCyclic Q) :
    expectedProposals Q = expectedProposals (cyclicPriorities n) := by
  obtain ⟨m,w,hh⟩ := h
  have eq : (fun v => m.trans ((Q ∘ w) v)) = cyclicPriorities n := by
    funext v
    apply Equiv.ext
    intro i
    obtain ⟨k,rfl⟩ := (finCycle v).surjective i
    exact (hh v k).trans ((finCycle v).symm_apply_apply k).symm
  rw [← school_expected w Q,← expected_rename (Q ∘ w) m,eq]

end KnuthMax

end KnuthRenameSource

section KnuthPartialSource

/- Strictness at threshold two implies uniqueness once the other thresholds are compared. -/
open Finset KnuthDA KnuthStableMarriage Function
namespace KnuthMax
open Vacant
variable {n : ℕ}

theorem singleton_strict (hn : 3 ≤ n) (Q : Priorities n) (h : ¬IsCyclic Q) :
    menuHinge (cyclicPriorities n) 2 < menuHinge Q 2 := by
  by_cases ht : Injective (top Q)
  · let e := (Equiv.ofBijective (top Q) ⟨ht,Finite.surjective_of_injective ht⟩).symm
    have ha : Aligned (Q ∘ e) := by
      intro i j
      have he : top Q (e i) = i :=
        (Equiv.ofBijective (top Q) ⟨ht,Finite.surjective_of_injective ht⟩).apply_symm_apply i
      have hh := top_le Q (e i) j
      rw [he] at hh
      exact hh
    rw [← school_hinge e Q]
    exact two_strict ha hn (fun hc => h (cyclic_label Q e hc))
  · exact strict_repeated hn ht

theorem singleton_bound (Q : Priorities n) :
    (n:ℝ) * (2 * Fintype.card (Priorities n):ℝ) ≤ 2^n * menuHinge Q 2 := by
  have h := mul_le_mul_of_nonneg_left (two_all Q) (show 0 ≤ (2:ℝ)^n by positivity)
  refine le_trans ?_ h
  unfold menuHinge
  rw [mul_sum]
  simp_rw [home_total]
  simp

lemma right_end (Q : Priorities n) :
    menuHinge Q n = (n:ℝ) * ((Fintype.card (Priorities n):ℝ)*harmonic n) -
      (n:ℝ) * Fintype.card (Priorities n) := by
  have point (i : Fin n) (P : Priorities n) :
      hinge n (size P Q i) = (n:ℝ) * (1 / size P Q i) - 1 := by
    have bound : size P Q i ≤ n := by
      unfold size
      exact_mod_cast (show (menu P Q i).card ≤ n by simpa using card_le_univ (menu P Q i))
    rw [hinge,max_eq_left (sub_nonneg.mpr ((one_le_div (size_pos P Q i)).mpr bound))]
    ring
  unfold menuHinge
  simp_rw [point,sum_sub_distrib,← mul_sum]
  rw [inverse_total]
  simp

lemma left_end (Q : Priorities n) (k : ℕ) (hk : k ≤ 1) : menuHinge Q k = 0 := by
  refine sum_eq_zero fun i _ => sum_eq_zero fun P _ => ?_
  have h : 0 < (menu P Q i).card := by
    exact_mod_cast (show (0:ℝ) < (menu P Q i).card from size_pos P Q i)
  apply max_eq_right
  apply sub_nonpos.mpr
  rw [div_le_one (size_pos P Q i)]
  unfold size
  exact_mod_cast (show k ≤ (menu P Q i).card by omega)

def TailComparison (Q : Priorities n) : Prop :=
  ∀ k : ℕ, 3 ≤ k → k < n → menuHinge (cyclicPriorities n) k ≤ menuHinge Q k

lemma all_hinges {Q : Priorities n} (h : TailComparison Q) :
    ∀ k ≤ n, menuHinge (cyclicPriorities n) k ≤ menuHinge Q k := by
  intro k hk
  by_cases h1 : k ≤ 1
  · rw [left_end _ _ h1,left_end _ _ h1]
  by_cases h2 : k = 2
  · subst k; exact two_all Q
  by_cases ht : k = n
  · subst k; rw [right_end,right_end]
  exact h k (by omega) (by omega)

theorem maximum_of_tail (Q : Priorities n) (h : TailComparison Q) :
    expectedProposals Q ≤ expectedProposals (cyclicPriorities n) :=
  upper_of_hinges Q _ (all_hinges h)

theorem uniqueness_of_tail (hn : 3 ≤ n) (h : ∀ Q : Priorities n, TailComparison Q)
    (Q : Priorities n) :
    (∀ R : Priorities n, expectedProposals R ≤ expectedProposals Q) ↔ IsCyclic Q := by
  constructor
  · intro hq
    by_contra hc
    exact (strict_of_hinges Q _ (all_hinges (h Q))
      ⟨2,by decide,by omega,singleton_strict hn Q hc⟩).not_ge (hq _)
  · intro hc R
    rw [cyclic_value hc]
    exact maximum_of_tail R (h R)

end KnuthMax

end KnuthPartialSource

section KnuthChainSource

/- A directed displacement path to the unused school guarantees that a
certain target is attainable. The argument uses the upstream DA scheduler. -/

open Finset Function KnuthDA KnuthStableMarriage
namespace KnuthMax.Chain
variable {n : ℕ}
abbrev Agent (n : ℕ) := Fin n

def reaches (f : Agent n → Agent n) (x y : Agent n) : Prop := ∃ t : ℕ, f^[t] x = y

theorem path_permutation (i b : Agent n) (f : Agent n → Agent n) (h : reaches f b i) :
    ∃ e : Equiv.Perm (Agent n), e i = b ∧ ∀ j, j ≠ i → e j = j ∨ e j = f j := by
  classical
  let path := fun a => ∃ t : ℕ, f^[t] b = a ∧ ∀ s < t, f^[s] b ≠ i
  let g := fun a => if a = i then b else if path a then f a else a
  have onto (a : Agent n) (ha : path a) : ∃ c, g c = a := by
    obtain ⟨t,rfl,hf⟩ := ha
    cases t with
    | zero => exact ⟨i, by simp [g]⟩
    | succ t =>
      have he : f^[t] b ≠ i := hf t (by omega)
      have hp : path (f^[t] b) := ⟨t,rfl,fun s hs => hf s (by omega)⟩
      exact ⟨f^[t] b,by simp [g,he,hp,Function.iterate_succ_apply']⟩
  have pi : path i := by
    unfold reaches at h
    exact ⟨Nat.find h,Nat.find_spec h,fun s hs => Nat.find_min h hs⟩
  have sur : Surjective g := by
    intro a
    by_cases ha : path a
    · exact onto a ha
    have hn : a ≠ i := fun e => ha (e.symm ▸ pi)
    exact ⟨a,by simp [g,ha,hn]⟩
  refine ⟨Equiv.ofBijective g (Finite.surjective_iff_bijective.mp sur),?_,?_⟩
  · change g i = b; simp [g]
  intro j hj
  change g j = j ∨ g j = f j
  by_cases h' : path j <;> simp [g,hj,h']

def Possible (Q : Priorities n) (μ : Equiv.Perm (Agent n)) (i a j : Agent n) : Prop :=
  j = i ∨ Q (μ j) a < Q (μ j) j

structure Choices (P Q : Priorities n) (μ : Equiv.Perm (Agent n)) (i : Agent n)
    (f : Agent n → Agent n) : Prop where
  valid : ∀ a, a ≠ i → Possible Q μ i a (f a)
  first : ∀ a, a ≠ i → ∀ j, Possible Q μ i a j → P a (μ a) < P a (μ j)
  second : ∀ a, a ≠ i → ∀ j, Possible Q μ i a j → P a (μ (f a)) ≤ P a (μ j)

theorem offer {P Q : Priorities n} {μ : Equiv.Perm (Agent n)} {i b : Agent n}
    {f : Agent n → Agent n} (h : Choices P Q μ i f) (hb : Possible Q μ i i b)
    (hp : reaches f b i) : μ b ∈ menu P Q i := by
  have := NeZero.of_pos i.pos
  obtain ⟨e,hei,he⟩ := path_permutation i b f hp
  let R : Priorities n := update P i (Equiv.swap (μ b) 0)
  have hr : SameOthers P R i := fun j hj => update_of_ne hj _ _
  have top : R i (μ (e i)) = 0 := by simp [R,hei]
  have better (a : Agent n) (ha : e a ≠ i) :
      Q (μ (e a)) a ≤ Q (μ (e a)) (e a) := by
    by_cases hi : a = i
    · subst a
      rw [hei] at ha ⊢
      exact (hb.resolve_left ha).le
    rcases he a hi with he'|he'
    · rw [he']
    rw [he'] at ha ⊢
    exact ((h.valid a hi).resolve_left ha).le
  let r := fun a => (R a (μ (e a))).val+1
  have cert : Certificate ⟨R,Q⟩ r := by
    refine fun a => ⟨μ (e a),rfl,fun j hj => ?_⟩
    change Q (μ (e a)) a ≤ Q (μ (e a)) j
    change (R j (μ (e a))).val < (R j (μ (e j))).val+1 at hj
    by_cases haj : a = j
    · subst j; exact le_rfl
    have ne : R j (μ (e a)) ≠ R j (μ (e j)) :=
      (R j).injective.ne (μ.injective.ne (e.injective.ne haj))
    have lt : R j (μ (e a)) < R j (μ (e j)) := by omega
    by_cases hji : j = i
    · subst j
      rw [top] at lt
      exact False.elim (lt.not_ge (Fin.zero_le _))
    rw [hr j hji] at lt
    by_contra! hbad
    have poss : Possible Q μ i j (e a) := by
      by_cases h' : e a = i
      · exact Or.inl h'
      exact Or.inr (lt_of_lt_of_le hbad (better a h'))
    rcases he j hji with own|shift
    · rw [own] at lt
      exact (h.first j hji _ poss).not_ge lt.le
    rw [shift] at lt
    exact lt.not_ge (h.second j hji _ poss)
  have hh : ranks R Q i ≤ (R i (μ (e i))).val+1 := least_result cert i
  obtain ⟨w,hw⟩ := seat R Q i
  have ht := hw.1
  have eq : w = μ (e i) := by
    apply (R i).injective
    rw [top]
    rw [top,Fin.val_zero] at hh
    apply Fin.ext
    rw [Fin.val_zero]
    omega
  rw [hei] at eq
  subst w
  exact mem_menu.mpr ⟨R,hr,hw⟩

end KnuthMax.Chain

end KnuthChainSource

section KnuthMenuTestSource

/- If an incumbent ranks above the entrant, he cannot lose his school
to that entrant in any report. Improvements would have to form a closed set. -/
open Finset Function KnuthDA KnuthStableMarriage
namespace KnuthMax.Chain
variable {n : ℕ} {P Q : Priorities n} {μ : Equiv.Perm (Agent n)} {i b : Agent n}
    {f : Agent n → Agent n}

theorem only_if (h : Choices P Q μ i f) (hb : μ b ∈ menu P Q i) :
    Possible Q μ i i b := by
  obtain ⟨R,hr,hs⟩ := mem_menu.mp hb
  choose x hx using seat R Q
  have inj := seat_injective hx
  have eq : x i = μ b := by
    have h1 := (hx i).1
    have h2 := hs.1
    exact (R i).injective (Fin.ext (by omega))
  let D := fun a => a ≠ i ∧ P a (x a) < P a (μ a)
  have force (a c : Agent n) (ha : x a = μ c) (hc : c ≠ i)
      (hca : Q (μ c) c < Q (μ c) a) : D c := by
    refine ⟨hc,?_⟩
    by_contra! bad
    have h1 := (hx c).1
    have h2 : R c (x a) ≤ R c (x c) := by rw [ha,hr c hc]; exact bad
    have h3 := (hx a).2 c (by omega)
    rw [ha] at h3
    exact hca.not_ge h3
  let g := fun a => μ.symm (x a)
  have closed (a) (ha : D a) : D (g a) := by
    have he : x a = μ (g a) := (μ.apply_symm_apply _).symm
    have hp : ¬Possible Q μ i a (g a) := by
      intro h'
      have hh := h.first a ha.1 _ h'
      rw [← he] at hh
      exact hh.not_ge ha.2.le
    have ne : g a ≠ a := by
      intro he'
      rw [he'] at he
      exact ha.2.ne (congrArg (P a) he)
    exact force a (g a) he (fun e => hp (Or.inl e))
      (lt_of_le_of_ne (le_of_not_gt (fun e => hp (Or.inr e))) ((Q _).injective.ne ne))
  by_contra hn
  have hbi : b ≠ i := fun e => hn (Or.inl e)
  have hbc : Q (μ b) b < Q (μ b) i :=
    lt_of_le_of_ne (le_of_not_gt (fun e => hn (Or.inr e))) ((Q _).injective.ne hbi)
  let liftg : Subtype D → Subtype D := fun a => ⟨g a,closed a a.property⟩
  have ig : Injective g := μ.symm.injective.comp inj
  have il : Injective liftg := fun a c e => Subtype.ext (ig (congrArg Subtype.val e))
  obtain ⟨a,ha⟩ := Finite.surjective_of_injective il ⟨b,force i b eq hbi hbc⟩
  have hab : g a = b := congrArg Subtype.val ha
  have hib : g i = b := by simp [g,eq]
  exact a.property.1 (ig (hab.trans hib.symm))

theorem menu_iff (h : Choices P Q μ i f) (hp : ∀ a, reaches f a i) :
    μ b ∈ menu P Q i ↔ Possible Q μ i i b :=
  ⟨only_if h,fun e => offer h e (hp b)⟩

theorem all_seats (h : Choices P Q μ i f) (hp : ∀ a, reaches f a i)
    (hQ : ∀ j, j ≠ i → Q (μ j) i < Q (μ j) j) :
    menu P Q i = univ := by
  apply eq_univ_of_forall
  intro w
  obtain ⟨a,rfl⟩ := μ.surjective w
  rw [menu_iff h hp]
  by_cases ha : a = i
  · exact Or.inl ha
  exact Or.inr (hQ a ha)

end KnuthMax.Chain

end KnuthMenuTestSource

section KnuthBoundsSource

/- Construct a ranking from distinct keys and identify the current owners of the schools. -/
open Finset Function StableMarriage
namespace KnuthDA
variable {n : ℕ} {Q R : Lists n}

lemma order_by_key (key : Fin n → ℕ) (hi : Injective key) :
    ∃ f : Equiv.Perm (Fin n), ∀ i j, f i < f j ↔ key i < key j := by
  let A := fun i => univ.filter (fun j => key j < key i)
  have lt : ∀ i j, key i < key j → A i ⊂ A j := by
    intro i j h
    constructor
    · intro k hk
      exact mem_filter.mpr ⟨mem_univ _,lt_trans (mem_filter.mp hk).2 h⟩
    · intro e
      exact (lt_irrefl _) (mem_filter.mp (e (show i ∈ A j from mem_filter.mpr ⟨mem_univ _,h⟩))).2
  have hcard : ∀ i, (A i).card < n := by
    intro i
    have hs : A i ⊂ univ := ⟨subset_univ _,fun he =>
       (lt_irrefl _) (mem_filter.mp (he (mem_univ i))).2⟩
    simpa using card_lt_card hs
  let g : Fin n → Fin n := fun i => ⟨(A i).card,hcard i⟩
  have hm : ∀ i j, key i < key j → g i < g j :=
    fun i j h => Fin.lt_def.mpr (card_lt_card (lt i j h))
  have gi : Injective g := by
    intro i j h
    exact hi (le_antisymm (le_of_not_gt fun h' => (hm j i h').ne h.symm)
      (le_of_not_gt fun h' => (hm i j h').ne h))
  refine ⟨Equiv.ofBijective g ⟨gi,Finite.surjective_of_injective gi⟩,?_⟩
  intro i j
  change g i < g j ↔ _
  refine ⟨fun h => ?_,hm i j⟩
  rcases lt_trichotomy (key i) (key j) with hlt|he|hgt
  · exact hlt
  · exact False.elim (h.ne (congrArg g (hi he)))
  · exact False.elim (h.not_ge (hm j i hgt).le)

lemma owners (P Q : Lists n) :
    ∃ f : Equiv.Perm (Fin n), ∀ w, Seat P Q (f w) w := by
  choose x hx using seat P Q
  have hi := seat_injective hx
  let e := Equiv.ofBijective x ⟨hi,Finite.surjective_of_injective hi⟩
  refine ⟨e.symm,fun w => ?_⟩
  have h : Seat P Q (e.symm w) (e (e.symm w)) := hx _
  rwa [Equiv.apply_symm_apply] at h

end KnuthDA

end KnuthBoundsSource

section KnuthFirstSource

/- Move a designated student to last place at every school to represent a vacancy. -/
open Finset Function StableMarriage
namespace KnuthDA.First
variable {n : ℕ} {Q R P : Lists n} {a b w z : Fin n}
noncomputable section

def Last (Q R : Lists n) (a : Fin n) : Prop :=
  ∀ w i j, i ≠ a → R w j < R w i → j ≠ a ∧ Q w j < Q w i

lemma last_exists (Q : Lists n) (a : Fin n) : ∃ R, Last Q R a := by
  let key := fun (w i : Fin n) => if i = a then n else (Q w i).val
  have hin : ∀ w, Injective (key w) := by
    intro w i j h
    unfold key at h
    split_ifs at h
    all_goals first | omega | exact (Q w).injective (Fin.ext h)
  choose R hr using fun w => order_by_key (key w) (hin w)
  refine ⟨R,fun w i j hi h => ?_⟩
  rw [hr] at h
  simp only [key,ite_eq_right hi] at h
  by_cases hj : j = a
  · rw [ite_eq_left hj] at h; omega
  · rw [ite_eq_right hj] at h; exact ⟨hj,h⟩

def low (Q : Lists n) (a : Fin n) := (last_exists Q a).choose
def place (P Q : Lists n) (a : Fin n) := (owners P (low Q a)).choose.symm

lemma held (P Q : Lists n) (a b : Fin n) :
    Seat P (low Q a) b (place P Q a b) := by
  have h := (owners P (low Q a)).choose_spec (place P Q a b)
  unfold place at h ⊢
  rwa [Equiv.apply_symm_apply] at h

end
end KnuthDA.First

end KnuthFirstSource

section KnuthSpareSource

/- The stable placements leave the same seat vacant. -/
open Finset KnuthDA KnuthDA.First KnuthStableMarriage
namespace KnuthMax.Chain
variable {n : ℕ} {P Q : Priorities n} {μ : Equiv.Perm (Fin n)} {i : Fin n}
    {f : Fin n → Fin n}

lemma low_certificate (h : Choices P Q μ i f) :
    Certificate ⟨P,low Q i⟩ (fun j => (P j (μ j)).val+1) := by
  have last : Last Q (low Q i) i := (last_exists Q i).choose_spec
  refine fun a => ⟨μ a,rfl,fun j hj => ?_⟩
  change low Q i (μ a) a ≤ low Q i (μ a) j
  change (P j (μ a)).val < (P j (μ j)).val + 1 at hj
  by_cases ha : a = i
  · subst a
    by_cases he : j = i
    · subst j; exact le_rfl
    have hp := h.first j he i (Or.inl rfl)
    omega
  by_contra! he
  obtain ⟨hn,hq⟩ := last (μ a) a j ha he
  have hp := h.first j hn a (Or.inr hq)
  omega

lemma omitted (h : Choices P Q μ i f) :
    place P Q i i = μ i := by
  obtain ⟨j,hj⟩ := (place P Q i).surjective (μ i)
  by_cases he : j = i
  · rwa [he] at hj
  have hv := (held P Q i j).1
  rw [hj] at hv
  have hp := h.first j he i (Or.inl rfl)
  have hl : ranks P (low Q i) j ≤ (P j (μ j)).val + 1 := least_result (low_certificate h) j
  omega

end KnuthMax.Chain

end KnuthSpareSource

section KnuthLastSource

/- Choose a stable placement and the best other option for each seated student. -/
open Finset KnuthDA KnuthDA.First KnuthStableMarriage KnuthFlat
namespace KnuthMax.Chain
noncomputable section
variable {n : ℕ} {Q P : Priorities n} {μ τ : Equiv.Perm (Fin n)} {i : Fin n}

def FirstChoice (P Q : Priorities n) (μ : Equiv.Perm (Fin n)) (i : Fin n) : Prop :=
  ∀ a, a ≠ i → ∀ b, Possible Q μ i a b → P a (μ a) < P a (μ b)

lemma at_place (P Q : Priorities n) (i : Fin n) :
    FirstChoice P Q (place P Q i) i := by
  have h : Last Q (low Q i) i := (last_exists Q i).choose_spec
  intro a ha b hb
  have ne : a ≠ b := by rintro rfl; simp [Possible,ha] at hb
  by_contra! le
  have he := (held P Q i a).1
  have hx := (held P Q i b).2 a (by omega)
  have hy := h _ a b ha (lt_of_le_of_ne hx ((low Q i _).injective.ne ne.symm))
  exact hy.2.not_ge (hb.resolve_left hy.1).le

lemma second_exists (P Q : Priorities n) (μ : Equiv.Perm (Fin n)) (i : Fin n)
    (h : FirstChoice P Q μ i) : ∃ f, Choices P Q μ i f := by
  classical
  have hv (a : Fin n) : ∃ b, Possible Q μ i a b ∧
      ∀ c, Possible Q μ i a c → P a (μ b) ≤ P a (μ c) := by
    obtain ⟨b,hb,hc⟩ := exists_min_image (univ.filter (Possible Q μ i a)) (fun j => P a (μ j))
      ⟨i,mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩⟩
    exact ⟨b,(mem_filter.mp hb).2,fun c h' => hc c (mem_filter.mpr ⟨mem_univ _,h'⟩)⟩
  choose f hf hg using hv
  exact ⟨f,fun a _ => hf a,h,fun a _ => hg a⟩

end
end KnuthMax.Chain

end KnuthLastSource

section KnuthRotationSource

/- Rotate the second choices of a closed cycle. A maximizer of the
sum of ranks among stable incomplete matchings has no such cycle. -/
open Finset Function KnuthDA KnuthStableMarriage
namespace KnuthMax.Chain
noncomputable section
variable {n : ℕ} {P Q : Priorities n} {i : Fin n} {μ : Equiv.Perm (Fin n)} {f : Fin n → Fin n}

lemma rotate_elsewhere {a : Fin n} (h : ¬reaches f a i) :
    ∃ (e : Equiv.Perm (Fin n)), e i = i ∧ (∀ j, e j = j ∨ e j = f j) ∧
      ∃ j, j ≠ i ∧ e j = f j := by
  classical
  let good (S : Finset (Fin n)) := S.Nonempty ∧ i ∉ S ∧ ∀ x ∈ S, f x ∈ S
  let T := univ.filter (reaches f a)
  have ht : good T := by
    refine ⟨⟨a,mem_filter.mpr ⟨mem_univ _,0,rfl⟩⟩,fun hi => h (mem_filter.mp hi).2,?_⟩
    intro x hx
    obtain ⟨t,he⟩ := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _,t+1,by rw [Function.iterate_succ_apply',he]⟩
  obtain ⟨S,hS,hm⟩ := exists_min_image (univ.filter good) Finset.card
    ⟨T,mem_filter.mpr ⟨mem_univ _,ht⟩⟩
  obtain ⟨⟨j,hj⟩,hne,hcl⟩ := (mem_filter.mp hS).2
  have sub : S.image f ⊆ S := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact hcl y hy
  have hs : good (S.image f) :=
    ⟨⟨f j,mem_image_of_mem _ hj⟩,fun hi => hne (sub hi),fun x hx => mem_image_of_mem _ (sub hx)⟩
  have eq : S.image f = S := eq_of_subset_of_card_le sub (hm _ (mem_filter.mpr ⟨mem_univ _,hs⟩))
  let g := fun x => if x ∈ S then f x else x
  have sur : Surjective g := by
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨y,hy,he⟩ := mem_image.mp (eq.symm ▸ hx : x ∈ S.image f)
      exact ⟨y,by simp [g,hy,he]⟩
    exact ⟨x,by simp [g,hx]⟩
  refine ⟨Equiv.ofBijective g (Finite.surjective_iff_bijective.mp sur),?_,?_,j,?_,?_⟩
  · exact ite_eq_right hne
  · intro x; change g x = x ∨ g x = f x; by_cases hx : x ∈ S <;> simp [g,hx]
  · exact fun e => hne (e ▸ hj)
  · exact ite_eq_left hj

lemma rotated_first (hc : Choices P Q μ i f) {e : Equiv.Perm (Fin n)}
    (hi : e i = i) (he : ∀ j, e j = j ∨ e j = f j) :
    FirstChoice P Q (e.trans μ) i := by
  intro x hx y hy
  change P x (μ (e x)) < P x (μ (e y))
  have hy' : Possible Q μ i x (e y) := by
    rcases hy with rfl|hy
    · exact Or.inl hi
    change Q (μ (e y)) x < Q (μ (e y)) y at hy
    by_cases eyi : e y = i
    · exact Or.inl eyi
    right
    have yn : y ≠ i := fun h => eyi (h ▸ hi)
    rcases he y with ey|ey
    · rw [ey] at hy ⊢; assumption
    rw [ey] at hy eyi ⊢
    exact hy.trans ((hc.valid y yn).resolve_left eyi)
  have hn : x ≠ y := by rintro rfl; simp [Possible,hx] at hy
  rcases he x with h1|h1
  · rw [h1]; exact hc.first x hx _ hy'
  have hh : P x (μ (e x)) ≤ P x (μ (e y)) := by
    rw [h1]; exact hc.second x hx _ hy'
  exact lt_of_le_of_ne hh ((P x).injective.ne (μ.injective.ne (e.injective.ne hn)))

theorem rooted_exists (P Q : Priorities n) (i : Fin n) :
    ∃ μ f, Choices P Q μ i f ∧ ∀ a, reaches f a i := by
  classical
  let score := fun (τ : Equiv.Perm (Fin n)) => ∑ x, (P x (τ x)).val
  obtain ⟨μ,hμ,hm⟩ := exists_max_image (univ.filter (fun τ => FirstChoice P Q τ i)) score
    ⟨_,mem_filter.mpr ⟨mem_univ _,at_place P Q i⟩⟩
  obtain ⟨f,hc⟩ := second_exists P Q μ i (mem_filter.mp hμ).2
  refine ⟨μ,f,hc,fun a => ?_⟩
  by_contra h
  obtain ⟨e,hi,he,j,hj,ej⟩ := rotate_elsewhere h
  have hh := hm (e.trans μ) (mem_filter.mpr ⟨mem_univ _,rotated_first hc hi he⟩)
  apply (not_lt_of_ge hh)
  refine sum_lt_sum ?_ ⟨j,mem_univ _,?_⟩
  · intro x _
    change P x (μ x) ≤ P x (μ (e x))
    by_cases hx : x = i
    · rw [hx,hi]
    rcases he x with h1|h1
    · rw [h1]
    rw [h1]
    exact (hc.first x hx _ (hc.valid x hx)).le
  · change P j (μ j) < P j (μ (e j))
    rw [ej]
    exact hc.first j hj _ (hc.valid j hj)

end
end KnuthMax.Chain

end KnuthRotationSource

section KnuthPairCountSource

/- The first two schools within a prescribed set are a uniform ordered pair. -/
open Finset Equiv
namespace KnuthPair
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] [LinearOrder I] {a b : I} {S : Finset I}

def Wins (S : Finset I) (a : I) (p : Perm I) := ∀ x ∈ S, p a ≤ p x

omit [Fintype I] in
lemma unique {p : Perm I} (ha : a ∈ S) (hb : b ∈ S)
    (h : Wins S a p) (g : Wins S b p) : a = b :=
  p.injective (le_antisymm (h b hb) (g a ha))

omit [Fintype I] in
lemma inside (ha : a ∈ S) (hb : b ∈ S) {x : I} (hx : x ∈ S) :
    swap a b x ∈ S := by
  by_cases h : x = a
  · subst x; simpa
  by_cases h' : x = b
  · subst x; simpa
  rwa [swap_apply_of_ne_of_ne h h']

omit [Fintype I] in
lemma first_mass (T : Finset (Perm I)) (ha : a ∈ S)
    (inv : ∀ p ∈ T, ∀ x ∈ S, ∀ y ∈ S, (swap x y).trans p ∈ T) :
    (T.filter (Wins S a)).card * S.card = T.card := by
  have eq (b) (hb : b ∈ S) : (T.filter (Wins S a)).card = (T.filter (Wins S b)).card := by
    have act (x y) (hx : x ∈ S) (hy : y ∈ S) (p : Perm I) (hp : p ∈ T.filter (Wins S x)) :
        (swap x y).trans p ∈ T.filter (Wins S y) := by
      obtain ⟨ht,hw⟩ := mem_filter.mp hp
      refine mem_filter.mpr ⟨inv p ht x hx y hy, fun z hz => ?_⟩
      simpa only [trans_apply,swap_apply_right] using hw _ (inside hx hy hz)
    refine card_bij (fun p _ => (swap a b).trans p) (fun p hp => act _ _ ha hb p hp) ?_ ?_
    · intro p _ q _ e
      apply Equiv.ext
      intro x
      obtain ⟨y,rfl⟩ := (swap a b).surjective x
      exact DFunLike.congr_fun e y
    intro q hq
    refine ⟨(swap b a).trans q,act _ _ hb ha q hq,?_⟩
    apply Equiv.ext
    intro x
    simp [swap_comm b a]
  have one (p : Perm I) : (∑ b ∈ S, if Wins S b p then 1 else 0 : ℕ) = 1 := by
    obtain ⟨b,hb,hp⟩ := exists_min_image S p ⟨a,ha⟩
    rw [sum_eq_single_of_mem b hb (fun x hx ne => ite_eq_right (fun h => ne (unique hx hb h hp)))]
    exact ite_eq_left hp
  calc
    _ = ∑ b ∈ S, (T.filter (Wins S b)).card := by
      rw [mul_comm,← Nat.cast_id (S.card),← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl (fun b hb => eq b hb)
    _ = ∑ b ∈ S, ∑ p ∈ T, if Wins S b p then 1 else 0 := by
      apply sum_congr rfl
      intro b _
      rw [← sum_filter]
      simp
    _ = _ := by rw [sum_comm]; simp_rw [one]; simp

def pairs (S : Finset I) (a b : I) : Finset (Perm I) :=
  (univ.filter (Wins S a)).filter (Wins (S.erase a) b)

theorem pair_count (ha : a ∈ S) (hb : b ∈ S.erase a) :
    (pairs S a b).card * ((S.erase a).card * S.card) = Fintype.card (Perm I) := by
  have first := first_mass univ ha (fun _ _ _ _ _ _ => mem_univ _)
  have second := first_mass (univ.filter (Wins S a)) hb
  rw [← Nat.mul_assoc,pairs,second,first,card_univ]
  intro p hp x hx y hy
  obtain ⟨ex,hx'⟩ := mem_erase.mp hx
  obtain ⟨ey,hy'⟩ := mem_erase.mp hy
  refine mem_filter.mpr ⟨mem_univ _,fun z hz => ?_⟩
  rw [trans_apply,swap_apply_of_ne_of_ne ex.symm ey.symm]
  exact (mem_filter.mp hp).2 _ (inside hx' hy' hz)

end
end KnuthPair

end KnuthPairCountSource

section KnuthSignedSource

open Finset Equiv Matrix
noncomputable section
open scoped Classical
namespace KnuthDA.Signed

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Column j is either -e_j for a root, or e_j - e_k for parent k. -/
def col (k i j : ι) : ℝ :=
  if k = j then -(if i = j then 1 else 0)
  else (if i = j then 1 else 0) - (if i = k then 1 else 0)

def incidence (p : ι → ι) : Matrix ι ι ℝ := Matrix.of fun i j => col (p j) i j

def Stuck (p : ι → ι) (j : ι) : Prop :=
  ∃ s : Set ι, j ∈ s ∧ ∀ k ∈ s, p k ≠ k ∧ p k ∈ s

def Forest (p : ι → ι) : Prop := ∀ j, ¬ Stuck p j

omit [Fintype ι] [DecidableEq ι] in
lemma stuck_iff (p : ι → ι) (j : ι) : Stuck p j ↔ Stuck p (p j) := by
  constructor
  · rintro ⟨s,hj,hs⟩
    exact ⟨s,(hs _ hj).2,hs⟩
  · rintro ⟨s,hj,hs⟩
    refine ⟨insert j s,Set.mem_insert _ _,fun k hk => ?_⟩
    rcases Set.mem_insert_iff.mp hk with rfl | hk
    · exact ⟨fun he => (hs _ hj).1 (congrArg p he),Set.mem_insert_of_mem _ hj⟩
    · exact ⟨(hs _ hk).1,Set.mem_insert_of_mem _ (hs _ hk).2⟩

lemma det_incidence_zero (p : ι → ι) (hn : ¬ Forest p) : (incidence p).det = 0 := by
  unfold Forest at hn
  push Not at hn
  obtain ⟨j,hj⟩ := hn
  let v : ι → ℝ := fun i => if Stuck p i then 1 else 0
  rw [← det_transpose, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨v,fun he => ?_,?_⟩
  · have h := congrFun he j
    simp [v,hj] at h
  ext k
  simp only [mulVec, dotProduct, transpose_apply, incidence, of_apply, col, Pi.zero_apply]
  by_cases hk : p k = k
  · have hn : ¬ Stuck p k := by
      rintro ⟨s,hs,h⟩
      exact (h _ hs).1 hk
    apply sum_eq_zero
    intro i _
    by_cases hi : i = k
    · subst i; simp [v,hn]
    · simp [hi,hk]
  · have hv : v k = v (p k) := by simp only [v, ← stuck_iff p k]
    simp [hk, sub_mul, ite_mul, sum_sub_distrib,hv]

def roots (p : ι → ι) : Finset ι := univ.filter fun j => p j = j

lemma det_incidence (p : ι → ι) :
    (incidence p).det = if Forest p then (-1:ℝ)^(roots p).card else 0 := by
  by_cases hf : Forest p
  · rw [ite_eq_left hf, Matrix.det_apply', sum_eq_single (1 : Perm ι)]
    · have e (i : ι) : incidence p i i = if p i = i then -1 else 1 := by
        by_cases hi : p i = i <;> simp [incidence, col, hi, Ne.symm]
      simp [e, ← prod_filter, roots]
    · intro σ _ hσ
      suffices ∃ i, incidence p (σ i) i = 0 by
        obtain ⟨i,hi⟩ := this
        rw [prod_eq_zero (f := fun j => incidence p (σ j) j) (mem_univ i) hi, mul_zero]
      by_contra! hn
      obtain ⟨j,hj⟩ : ∃ i, σ i ≠ i := by
        by_contra! h; exact hσ (Equiv.ext h)
      refine hf j ⟨{i | σ i ≠ i},hj,fun k hk => ?_⟩
      change σ k ≠ k at hk
      have he : σ k = p k := by
        by_contra he
        have := hn k
        by_cases hpk : p k = k <;> simp [incidence, col, hpk, hk, he] at this
      rw [← he]
      exact ⟨hk,fun h => hk (σ.injective h)⟩
    · simp
  · rw [ite_eq_right hf,det_incidence_zero p hf]

lemma det_sum_columns (a : ι → ι → ι → ℝ) :
    (Matrix.of fun i j => ∑ k, a k i j).det =
      ∑ p : ι → ι, (Matrix.of fun i j => a (p j) i j).det := by
  simp only [Matrix.det_apply', of_apply, Fintype.prod_sum, mul_sum]
  rw [sum_comm]

end KnuthDA.Signed
end

end KnuthSignedSource

section KnuthResponseSource

/- The normalized determinant for an assignment with one vacant seat.
Each row counts the possible destinations of an arrow. The product of costs accounts for the first two choices on each list. -/
open Matrix Finset Function
namespace KnuthResponse
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
abbrev Edges (I : Type) := I → Finset I

def row (i : I) (s : Finset I) : I → ℝ :=
  Pi.single i 1 + ∑ j ∈ s, (Pi.single i 1 - Pi.single j 1)

def mat (A : Edges I) : Matrix I I ℝ := Matrix.of (fun i => row i (A i))

def cost (s : Finset I) : ℝ := (s.card+1:ℝ) * (s.card+2:ℝ)
def value (A : Edges I) := (mat A).det / ∏ i, cost (A i)

end
end KnuthResponse

end KnuthResponseSource

section KnuthRootCountSource

/- The determinant counts rooted assignments of arrows.
Self-pointers stand for transitions to the outside school. -/
open Matrix Finset KnuthDA.Signed
namespace KnuthResponse
noncomputable section
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I]

def admissible (A : Edges I) : Finset (I → I) :=
  univ.filter (fun p => (∀ i, p i = i ∨ p i ∈ A i) ∧ Forest p)

def optionCol (A : Edges I) (k i j : I) : ℝ :=
  if k = j then if i = j then 1 else 0
  else if k ∈ A j then col k i j else 0

lemma split_options (A : Edges I) (h : ∀ i, i ∉ A i) :
    (mat A)ᵀ = Matrix.of (fun i j => ∑ k, optionCol A k i j) := by
  ext i j
  have he (k) : optionCol A k i j = (if k = j then (if i = j then (1:ℝ) else 0) else 0) +
      (if k ∈ A j then (Pi.single j 1 - Pi.single k 1 : I → ℝ) i else 0) := by
    by_cases e : k = j
    · subst k; simp [optionCol,h]
    simp [optionCol,e,KnuthDA.Signed.col,Pi.single_apply]
  simp only [Matrix.transpose_apply,mat,Matrix.of_apply,row,Pi.add_apply,Finset.sum_apply,
    he,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  simp [Pi.single_apply]

lemma valid_det (A : Edges I) (p : I → I) (h : ∀ i, p i = i ∨ p i ∈ A i) :
    (Matrix.of (fun i j => optionCol A (p j) i j)).det = if Forest p then 1 else 0 := by
  let v := fun j => if p j = j then (-1:ℝ) else 1
  have he : Matrix.of (fun i j => optionCol A (p j) i j) = incidence p * diagonal v := by
    ext i j
    rw [Matrix.of_apply,Matrix.mul_diagonal]
    by_cases e : p j = j
    · simp [incidence,v,optionCol,KnuthDA.Signed.col,e]
    simp [incidence,v,optionCol,KnuthDA.Signed.col,e,(h j).resolve_left e]
  have hp : (∏ j, v j) = (-1:ℝ)^(roots p).card := by
    unfold v roots
    rw [← prod_filter,prod_const]
  rw [he,det_mul,det_diagonal,hp,det_incidence]
  split
  · rw [← mul_pow]; norm_num
  · exact zero_mul _

theorem matrix_tree (A : Edges I) (h : ∀ i, i ∉ A i) :
    (mat A).det = ((admissible A).card:ℝ) := by
  rw [← det_transpose,split_options A h,det_sum_columns]
  have he (p : I → I) :
      (Matrix.of (fun i j => optionCol A (p j) i j)).det =
        if (∀ i, p i = i ∨ p i ∈ A i) ∧ Forest p then (1:ℝ) else 0 := by
    by_cases hp : ∀ i, p i = i ∨ p i ∈ A i
    · simpa [hp] using valid_det A p hp
    rw [ite_eq_right (fun he => hp he.1),Matrix.det_apply']
    push Not at hp
    obtain ⟨j,hj,hn⟩ := hp
    exact sum_eq_zero fun _ _ => mul_eq_zero_of_right _ (prod_eq_zero (mem_univ j)
      (by simp [optionCol,hj,hn]))
  simp_rw [he]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rfl

end
end KnuthResponse

end KnuthRootCountSource

section KnuthRootEventSource

/- Interpret a rooted forest as the best two schools in each of n−1
independent reports. The remaining student's ranking is unrestricted. -/
open Finset Function KnuthDA KnuthStableMarriage KnuthResponse KnuthPair
namespace KnuthMax.Chain
noncomputable section
open scoped Classical
variable {n : ℕ}
abbrev Other (i : Fin n) := {j : Fin n // j ≠ i}
variable (Q : Priorities n) (μ : Equiv.Perm (Fin n)) (i : Fin n)

def links (x : Other i) : Finset (Other i) :=
  univ.filter (fun y => Q (μ y) x < Q (μ y) y)

lemma no_diag (x : Other i) : x ∉ links Q μ i x := by simp [links]

def emb : Other i ↪ Fin n :=
  ⟨fun x => μ x,fun _ _ e => Subtype.ext (μ.injective e)⟩

def rest (x : Other i) : Finset (Fin n) :=
  insert (μ i) ((links Q μ i x).map (emb μ i))
def pool (x : Other i) : Finset (Fin n) := insert (μ x) (rest Q μ i x)

lemma mem_rest (x : Other i) (y : Fin n) :
    μ y ∈ rest Q μ i x ↔ Possible Q μ i x y := by
  rw [rest,mem_insert,Equiv.apply_eq_iff_eq,mem_map]
  constructor
  · rintro (e|⟨z,hz,he⟩)
    · exact Or.inl e
    have h : z.val = y := μ.injective he
    subst y
    exact Or.inr (mem_filter.mp hz).2
  · intro h
    by_cases e : y = i
    · exact Or.inl e
    exact Or.inr ⟨⟨y,e⟩,mem_filter.mpr ⟨mem_univ _,h.resolve_left e⟩,rfl⟩

lemma erasure (x : Other i) :
    (pool Q μ i x).erase (μ x) = rest Q μ i x := by
  apply erase_insert
  rw [mem_rest]
  simp [Possible,x.property]

lemma card_rest (x : Other i) : (rest Q μ i x).card = (links Q μ i x).card + 1 := by
  have h : μ i ∉ (links Q μ i x).map (emb μ i) := by
    intro h
    obtain ⟨a,_,he⟩ := mem_map.mp h
    exact a.property (μ.injective he)
  rw [rest,card_insert_of_notMem h,card_map]

lemma card_pool (x : Other i) : (pool Q μ i x).card = (links Q μ i x).card + 2 := by
  rw [pool,card_insert_of_notMem,card_rest]
  rw [mem_rest]; simp [Possible,x.property]

variable {i} (p : Other i → Other i)
def follow (j : Fin n) : Fin n :=
  if h : j ≠ i then
    if p ⟨j,h⟩ = ⟨j,h⟩ then i else (p ⟨j,h⟩).val
  else i

lemma next_mem (hp : p ∈ admissible (links Q μ i)) (x : Other i) :
    μ (follow p x) ∈ (pool Q μ i x).erase (μ x) := by
  rw [erasure,mem_rest]
  have ha := (mem_filter.mp hp).2.1 x
  by_cases e : p x = x
  · left; simp [follow,x.property,e]
  right
  have hy := (mem_filter.mp (ha.resolve_left e)).2
  simpa [follow,x.property,e] using hy

lemma next_reaches (hp : p ∈ admissible (links Q μ i)) (a : Fin n) :
    reaches (follow p) a i := by
  by_contra h
  have ne (x : Fin n) (hx : reaches (follow p) a x) : x ≠ i := fun e => h (e ▸ hx)
  have hz : reaches (follow p) a a := ⟨0,rfl⟩
  let T := {x : Other i | reaches (follow p) a x.val}
  apply (mem_filter.mp hp).2.2 (⟨a,ne a hz⟩ : Other i)
  refine ⟨T,hz,?_⟩
  intro x hx
  have hs : reaches (follow p) a (follow p x) := by
    obtain ⟨t,ht⟩ := (show reaches (follow p) a x from hx)
    exact ⟨t+1,by rw [Function.iterate_succ_apply',ht]⟩
  have hn : p x ≠ x := fun e => ne _ hs (by simp [follow,x.property,e])
  exact ⟨hn,show reaches (follow p) a (p x) from by simpa [follow,x.property,hn] using hs⟩

def orders (j : Fin n) : Finset (Equiv.Perm (Fin n)) :=
  if h : j ≠ i then pairs (pool Q μ i ⟨j,h⟩) (μ j) (μ (follow p j)) else univ

def reports : Finset (Priorities n) := Fintype.piFinset (orders Q μ p)

lemma in_row {P : Priorities n} (h : P ∈ reports Q μ p) (x : Other i) :
    P x ∈ pairs (pool Q μ i x) (μ x) (μ (follow p x)) := by
  have ht := Fintype.mem_piFinset.mp h x.val
  simpa [orders,x.property] using ht

lemma chosen (hp : p ∈ admissible (links Q μ i)) {P : Priorities n} (h : P ∈ reports Q μ p) :
    Choices P Q μ i (follow p) := by
  constructor
  · intro a ha
    have he := next_mem Q μ p hp ⟨a,ha⟩
    rwa [erasure,mem_rest] at he
  · intro a ha j hj
    have row := in_row Q μ p h ⟨a,ha⟩
    have hx := (mem_rest Q μ i ⟨a,ha⟩ j).mpr hj
    have hz := (mem_filter.mp (mem_filter.mp row).1).2 _ (mem_insert_of_mem hx)
    have ne : a ≠ j := by
      intro e; subst j; simp [Possible,ha] at hj
    exact lt_of_le_of_ne hz ((P a).injective.ne (μ.injective.ne ne))
  · intro a ha j hj
    have row := in_row Q μ p h ⟨a,ha⟩
    exact (mem_filter.mp row).2 (μ j) (by rw [erasure,mem_rest]; exact hj)

lemma different (hp : p ∈ admissible (links Q μ i)) {q : Other i → Other i}
    (hq : q ∈ admissible (links Q μ i)) (hne : p ≠ q) :
    Disjoint (reports Q μ p) (reports Q μ q) := by
  refine disjoint_left.mpr ?_
  intro P hP hP'
  apply hne
  funext x
  have e := μ.injective (KnuthPair.unique (next_mem Q μ p hp x) (next_mem Q μ q hq x)
      (mem_filter.mp (in_row Q μ p hP x)).2 (mem_filter.mp (in_row Q μ q hP' x)).2)
  by_cases hp' : p x = x <;> by_cases hq' : q x = x
  · exact hp'.trans hq'.symm
  · simp [follow,x.property,hp',hq'] at e
    exact False.elim ((q x).property e.symm)
  · simp [follow,x.property,hp',hq'] at e
    exact False.elim ((p x).property e)
  · exact Subtype.ext (by simpa [follow,x.property,hp',hq'] using e)

end
end KnuthMax.Chain

end KnuthRootEventSource

section KnuthAllCountSource

/- Sum over the possible arrows for a fixed placement. -/
open Finset Function KnuthDA KnuthDA.First KnuthStableMarriage KnuthResponse KnuthPair
namespace KnuthMax.Chain
noncomputable section
open scoped Classical
variable {n : ℕ} (Q : Priorities n) (μ : Equiv.Perm (Fin n))
variable {i : Fin n} (p : Other i → Other i)

lemma row_count (hp : p ∈ admissible (links Q μ i)) (x : Other i) :
    ((orders Q μ p x).card:ℝ) * cost (links Q μ i x) = Fintype.card (Equiv.Perm (Fin n)) := by
  have h := KnuthPair.pair_count
    (show μ x ∈ pool Q μ i x from mem_insert_self _ _) (next_mem Q μ p hp x)
  rw [erasure,card_rest,card_pool] at h
  unfold orders cost
  rw [dite_eq_left x.property]
  exact_mod_cast h

lemma one_count (hp : p ∈ admissible (links Q μ i)) :
    ((reports Q μ p).card:ℝ) * (∏ x, cost (links Q μ i x)) =
      Fintype.card (Priorities n) := by
  have h (f : Fin n → ℝ) : (∏ j, f j) = f i * ∏ x : Other i, f x := by
    rw [← mul_prod_erase _ _ (mem_univ i)]
    rw [prod_subtype (p := fun x => x ≠ i) _ (by simp)]
  rw [reports,Fintype.card_piFinset,Nat.cast_prod,h (fun j => ((orders Q μ p j).card:ℝ)),
      mul_assoc,← prod_mul_distrib]
  simp_rw [row_count Q μ p hp]
  have e : orders Q μ p i = univ := by simp [orders]
  rw [e,card_univ]
  have hs := h (fun _ => (Fintype.card (Equiv.Perm (Fin n)):ℝ))
  rw [← hs,prod_const,card_univ,Fintype.card_fin]
  simp [Priorities]

def batch (Q : Priorities n) (μ : Equiv.Perm (Fin n)) (a : Fin n) :=
  (admissible (links Q μ a)).biUnion (reports Q μ)

lemma batch_formula (a : Fin n) :
    ((batch Q μ a).card:ℝ) = (Fintype.card (Priorities n):ℝ) * value (links Q μ a) := by
  let A := links Q μ a
  let z := ∏ x, cost (A x)
  have hz : 0 < z := prod_pos fun _ _ => by unfold cost; positivity
  have he : ((batch Q μ a).card:ℝ)*z =
      ((admissible A).card:ℝ) * (Fintype.card (Priorities n):ℝ) := by
    rw [batch,card_biUnion (fun p hp q hq hn => different Q μ p hp hq hn),Nat.cast_sum,sum_mul,
       ← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun p hp => one_count Q μ p hp
  rw [value,matrix_tree _ (no_diag Q μ a),← mul_div_assoc,eq_div_iff hz.ne']
  rw [he,mul_comm]

end
end KnuthMax.Chain

end KnuthAllCountSource

section KnuthCoverSource

/- A converse to the construction of a batch of reports. -/
open Finset Function KnuthDA KnuthDA.First KnuthStableMarriage KnuthResponse KnuthPair
namespace KnuthMax.Chain
noncomputable section
open scoped Classical
variable {n : ℕ} {Q P : Priorities n} {μ : Equiv.Perm (Fin n)} {i : Fin n}
    {f : Fin n → Fin n}

theorem in_batch (h : Choices P Q μ i f) (hr : ∀ j, reaches f j i) :
    P ∈ batch Q μ i := by
  let p (x : Other i) : Other i := if he : f x = i then x else ⟨f x,he⟩
  have hv (x : Other i) : p x = x ∨ p x ∈ links Q μ i x := by
    by_cases he : f x = i
    · exact Or.inl (dite_eq_left he)
    right
    rw [show p x = ⟨f x,he⟩ from dite_eq_right he]
    exact mem_filter.mpr ⟨mem_univ _,(h.valid x x.property).resolve_left he⟩
  have hf (x : Other i) : follow p x = f x := by
    by_cases he : f x = i
    · simp [follow,p,x.property,he]
    have ne : (⟨f x,he⟩ : Other i) ≠ x := by
      intro eq
      have hh : f x = x.val := congrArg Subtype.val eq
      have he' := h.first x x.property _ (h.valid x x.property)
      rw [hh] at he'
      exact lt_irrefl _ he'
    simp [follow,p,x.property,he,ne]
  have hp : p ∈ admissible (links Q μ i) := by
    refine mem_filter.mpr ⟨mem_univ _,hv,?_⟩
    rintro x ⟨T,ht,hcl⟩
    have hloop (t : ℕ) : ∃ y ∈ T, f^[t] x.val = y.val := by
      induction t with
      | zero => exact ⟨x,ht,rfl⟩
      | succ t ih =>
        obtain ⟨y,hy,he⟩ := ih
        obtain ⟨hn,hl⟩ := hcl y hy
        refine ⟨p y,hl,?_⟩
        rw [Function.iterate_succ_apply',he,← hf y]
        simp [follow,y.property,hn]
    obtain ⟨t,ht⟩ := hr x
    obtain ⟨y,_,he⟩ := hloop t
    exact y.property (he.symm.trans ht)
  refine mem_biUnion.mpr ⟨p,hp,?_⟩
  apply Fintype.mem_piFinset.mpr
  intro a
  by_cases ha : a = i
  · simp [orders,ha]
  let x : Other i := ⟨a,ha⟩
  rw [orders,dite_eq_left ha]
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
  · intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · exact le_rfl
    obtain ⟨b,rfl⟩ := μ.surjective w
    exact (h.first a ha b ((mem_rest Q μ i x b).mp hw)).le
  · intro w hw
    obtain ⟨b,rfl⟩ := μ.surjective w
    rw [erasure,mem_rest] at hw
    rw [show follow p a = f a from hf x]
    exact h.second a ha b hw

end
end KnuthMax.Chain

end KnuthCoverSource

section KnuthPartitionSource

/- Distinct assignments selected by rooted second choices give disjoint
events. This yields a positive formula for every menu statistic. -/
open Finset Function KnuthDA KnuthDA.First KnuthStableMarriage KnuthResponse
namespace KnuthMax.Chain
noncomputable section
open scoped Classical
variable {n : ℕ} {P Q : Priorities n} {μ τ : Equiv.Perm (Fin n)} {i : Fin n}
    {f g : Fin n → Fin n}

lemma weakest (h : Choices P Q μ i f) (hr : ∀ j, reaches f j i)
    (h' : Choices P Q τ i g) (a : Fin n) (ha : a ≠ i) : P a (τ a) ≤ P a (μ a) := by
  have spare : μ i = τ i := (omitted h).symm.trans (omitted h')
  let D := fun j => j ≠ i ∧ P j (μ j) < P j (τ j)
  let e := μ.trans τ.symm
  have he (j) : τ (e j) = μ j := τ.apply_symm_apply _
  have loses (x y) (hx : x ≠ i) (hy : P x (μ y) < P x (τ x)) :
      e y ≠ i ∧ Q (μ y) (e y) < Q (μ y) x := by
    have hs : ¬Possible Q τ i x (e y) := by
      intro hp
      have ht := h'.first x hx _ hp
      rw [he] at ht
      exact hy.not_ge ht.le
    have ne : e y ≠ x := fun hxy => hy.ne (congrArg (P x) ((he y).symm.trans (congrArg τ hxy)))
    refine ⟨fun hh => hs (Or.inl hh),?_⟩
    rw [← he y]
    exact lt_of_le_of_ne (le_of_not_gt (fun hu => hs (Or.inr hu))) ((Q _).injective.ne ne)
  have step (j) (hj : D j) : D (e j) := by
    obtain ⟨hn,hq⟩ := loses _ _ hj.1 hj.2
    exact ⟨hn,by rw [he]; exact h.first _ hn j (Or.inr hq)⟩
  let d : Subtype D → Subtype D := fun x => ⟨e x,step _ x.property⟩
  have inj : Injective d := fun _ _ hh => Subtype.ext (e.injective (congrArg Subtype.val hh))
  have back (x) (hx : D (e x)) : D x := by
    obtain ⟨y,hy⟩ := Finite.surjective_of_injective inj ⟨e x,hx⟩
    have eq : y.val = x := e.injective (congrArg Subtype.val hy)
    exact eq ▸ y.property
  have closed (j) (hj : D j) : D (f j) := by
    obtain ⟨y,hy⟩ := e.surjective j
    have yd : D y := back y (hy.symm ▸ hj)
    have yq := (loses y y yd.1 yd.2).2
    have ym : τ j = μ y := by rw [← hy,he]
    rw [hy] at yq
    have hle : P j (μ (f j)) ≤ P j (τ j) := by
      rw [ym]; exact h.second j hj.1 y (Or.inr yq)
    rcases hle.eq_or_lt with eq|lt
    · rw [ym] at eq
      rwa [μ.injective ((P j).injective eq)]
    obtain ⟨hn,hq⟩ := loses j (f j) hj.1 lt
    have hf : f j ≠ i := fun hh => hn (τ.injective ((he _).trans ((congrArg μ hh).trans spare)))
    apply back
    refine ⟨hn,?_⟩
    rw [he]
    exact h.first _ hn _ (Or.inr (hq.trans ((h.valid j hj.1).resolve_left hf)))
  by_contra! bad
  have loop (t : ℕ) : D (f^[t] a) := by
    induction t with
    | zero => exact ⟨ha,bad⟩
    | succ t ih => rw [Function.iterate_succ_apply']; exact closed _ ih
  obtain ⟨t,ht⟩ := hr a
  exact (loop t).1 ht

lemma assignment_unique (h : Choices P Q μ i f) (hr : ∀ j, reaches f j i)
    (h' : Choices P Q τ i g) (hr' : ∀ j, reaches g j i) : μ = τ := by
  apply Equiv.ext
  intro a
  by_cases ha : a = i
  · rw [ha,← omitted h,← omitted h']
  exact (P a).injective (le_antisymm (weakest h' hr' h a ha) (weakest h hr h' a ha))

lemma unique_batch (h : P ∈ batch Q μ i) (h' : P ∈ batch Q τ i) : μ = τ := by
  obtain ⟨p,hp,hP⟩ := mem_biUnion.mp h
  obtain ⟨q,hq,hP'⟩ := mem_biUnion.mp h'
  exact assignment_unique (chosen Q μ p hp hP) (next_reaches Q μ p hp)
    (chosen Q τ q hq hP') (next_reaches Q τ q hq)

def opportunities (Q : Priorities n) (μ : Equiv.Perm (Fin n)) (i : Fin n) :=
  univ.filter (Possible Q μ i i)

theorem exact_menu (h : P ∈ batch Q μ i) :
    menu P Q i = (opportunities Q μ i).map μ.toEmbedding := by
  obtain ⟨p,hp,hP⟩ := mem_biUnion.mp h
  ext w
  obtain ⟨a,rfl⟩ := μ.surjective w
  rw [menu_iff (chosen Q μ p hp hP) (next_reaches Q μ p hp)]
  simp [opportunities]

theorem distribution (Q : Priorities n) (i : Fin n) (u : ℝ → ℝ) :
    (∑ P : Priorities n, u (size P Q i)) =
    (Fintype.card (Priorities n):ℝ) *
      ∑ μ : Equiv.Perm (Fin n), value (links Q μ i) * u (opportunities Q μ i).card := by
  have cover : (univ.biUnion (fun μ => batch Q μ i)) = univ := by
    apply eq_univ_of_forall
    intro P
    obtain ⟨μ,_,h,hr⟩ := rooted_exists P Q i
    exact mem_biUnion.mpr ⟨μ,mem_univ _,in_batch h hr⟩
  rw [← cover,sum_biUnion,mul_sum]
  · apply sum_congr rfl
    intro μ _
    have eq (P) (hp : P ∈ batch Q μ i) : u (size P Q i) = u (opportunities Q μ i).card := by
      rw [size,exact_menu hp,card_map]
    rw [sum_congr rfl eq,sum_const,nsmul_eq_mul,batch_formula,mul_assoc]
  · intro μ _ τ _ hn
    exact disjoint_left.mpr (fun _ h h' => hn (unique_batch h h'))

theorem hinge_formula (Q : Priorities n) (k : ℕ) :
    menuHinge Q k = (Fintype.card (Priorities n):ℝ) *
      ∑ i, ∑ μ : Equiv.Perm (Fin n), value (links Q μ i) * hinge k (opportunities Q μ i).card := by
  unfold menuHinge
  simp_rw [distribution Q _ (hinge k)]
  rw [mul_sum]

end
end KnuthMax.Chain

end KnuthPartitionSource

section ShellGridSource

/- Signed volumes and the cancellation at two neighboring steps. -/
open Finset Matrix Function KnuthStableMarriage
namespace KnuthMax.Shell
noncomputable section
variable {n : ℕ}
abbrev I (n : ℕ) := Fin n
abbrev Order (n : ℕ) := Equiv.Perm (I n)
abbrev Point (n : ℕ) := I n → ℕ
abbrev Vec (n : ℕ) := I n → ℝ
abbrev Data (n : ℕ) := I n → Vec n
abbrev Stack (n : ℕ) := I n → Data n

def unit (p : I n) : Vec n := Pi.single p 1
def rows (U : Stack n) (τ : Order n) : Matrix (I n) (I n) ℝ :=
  Matrix.of (fun a => U a (τ a))
def D (p a : I n) (M : Matrix (I n) (I n) ℝ) := (M.updateRow a (unit p)).det
def flux (p : I n) (U : Stack n) (a : I n) (h : Vec n) :=
  ∑ τ : Order n, h (τ a) * D p a (rows U τ)

lemma flux_sub (p : I n) (U : Stack n) (a : I n) (h l : Vec n) :
    flux p U a (h-l) = flux p U a h - flux p U a l := by
  simp [flux,sub_mul,sum_sub_distrib]

lemma det_diff {M N : Matrix (I n) (I n) ℝ} (a : I n)
    (he : ∀ w, w ≠ a → M w = N w) :
    M.det - N.det = (M.updateRow a (M a - N a)).det := by
  have e : M.updateRow a (M a - N a + N a) = M := by simp
  have e' : M.updateRow a (N a) = N := by
    ext w j
    by_cases h : w = a
    · subst w; simp
    simp [h, he w h]
  have hh := det_updateRow_add M a (M a - N a) (N a)
  rw [e,e'] at hh
  exact sub_eq_iff_eq_add.mpr hh

lemma pair {U V : Stack n} {a b : I n} (p : I n) (h : Vec n) (hab : a ≠ b)
    (he : ∀ w, w ≠ a → w ≠ b → U w = V w) (hs : U a + U b = V a + V b) :
    flux p U b h - flux p U a h + (flux p V a h - flux p V b h) = 0 := by
  suffices flux p U b h - flux p V b h = flux p U a h - flux p V a h by linarith
  unfold flux
  rw [← sum_sub_distrib,← sum_sub_distrib]
  let s := Equiv.swap a b
  apply Fintype.sum_equiv (Equiv.mulRight s)
  intro τ
  change _ = h ((τ * s) a) * D p a (rows U (τ*s)) - h ((τ*s) a) * D p a (rows V (τ*s))
  rw [← mul_sub, ← mul_sub, Equiv.Perm.mul_apply, show s a = b by simp [s]]
  congr 1
  let M := fun (A : Stack n) => (rows A τ).updateRow b (unit p)
  let N := fun (A : Stack n) => (rows A (τ*s)).updateRow a (unit p)
  have em (w : I n) (hw : w ≠ a) : M U w = M V w := by
    by_cases e : w = b
    · subst w; simp [M]
    funext j; simp [M,rows,e,he _ hw e]
  have en (w : I n) (hw : w ≠ b) : N U w = N V w := by
    by_cases e : w = a
    · subst w; simp [N]
    funext j; simp [N,rows,e,he _ e hw]
  change (M U).det - (M V).det = (N U).det - (N V).det
  rw [det_diff a em,det_diff b en]
  let L := (M U).updateRow a (M U a - M V a)
  have eq : (N U).updateRow b (N U b - N V b) =
      (L.submatrix s id).updateRow b (- (L.submatrix s id b)) := by
    ext w j
    by_cases ew : w = b
    · subst w
      have hh := congrFun (congrFun hs (τ a)) j
      simp only [Pi.add_apply] at hh
      simp [N,M,L,s,hab,hab.symm,rows]
      linarith
    by_cases ea : w = a
    · subst w; simp [N,M,L,s,hab,hab.symm]
    simp [N,M,L,s,ea,ew,rows,Equiv.swap_apply_of_ne_of_ne ea ew]
  rw [eq,← neg_one_smul ℝ,det_updateRow_smul,updateRow_eq_self,det_permute]
  simp [s,L,Equiv.Perm.sign_swap hab]

def pt (x : Point n) (σ : Order n) (t : ℕ) : Point n :=
  fun w => x w + if (σ w).val < t then 1 else 0

def diff {B : Type} [Sub B] (g : Point n → B) (x : Point n) (σ : Order n) (w : I n) : B :=
  g (pt x σ ((σ w).val+1)) - g (pt x σ (σ w).val)

variable (g : Point n → Data n) (f : Point n → Vec n) (p : I n)

def weight (x : Point n) (σ : Order n) (t : ℕ) : Vec n :=
  ∑ j ∈ (range (n+1)).erase t, f (pt x σ j)

def facet (x : Point n) (σ : Order n) (w : I n) (t : ℕ) :=
  flux p (diff g x σ) w (weight f x σ t)

def volume (x : Point n) (σ : Order n) : ℝ :=
  ∑ w, flux p (diff g x σ) w (diff f x σ w)

lemma split_vol (x : Point n) (σ : Order n) :
    volume g f p x σ =
      ∑ w, (facet g f p x σ w (σ w).val - facet g f p x σ w ((σ w).val+1)) := by
  apply sum_congr rfl
  intro w _
  unfold facet
  rw [← flux_sub]
  congr 1
  unfold weight
  rw [sum_erase_eq_sub (mem_range.mpr (by omega : (σ w).val < n+1)),
      sum_erase_eq_sub (mem_range.mpr (by omega : (σ w).val+1 < n+1)),sub_sub_sub_cancel_left]
  rfl

lemma pt_swap (x : Point n) (σ : Order n) {a b : I n}
    (h : (σ a).val + 1 = (σ b).val) {t : ℕ} (ht : t ≠ (σ b).val) :
    pt x (σ * Equiv.swap a b) t = pt x σ t := by
  funext w
  by_cases ha : w = a
  · subst w; simp only [pt,Equiv.Perm.mul_apply,Equiv.swap_apply_left]
    split_ifs <;> omega
  by_cases hb : w = b
  · subst w; simp only [pt,Equiv.Perm.mul_apply,Equiv.swap_apply_right]
    split_ifs <;> omega
  simp [pt,Equiv.swap_apply_of_ne_of_ne ha hb]

lemma cancel_internal (x : Point n) (σ : Order n) {a b : I n}
    (h : (σ a).val+1 = (σ b).val) :
    let σ' := σ * Equiv.swap a b
    facet g f p x σ b (σ b).val - facet g f p x σ a ((σ a).val+1) +
    (facet g f p x σ' a (σ' a).val - facet g f p x σ' b ((σ' b).val+1)) = 0 := by
  let σ' := σ * Equiv.swap a b
  have ha : σ' a = σ b := by simp [σ']
  have hb : σ' b = σ a := by simp [σ']
  have ww : weight f x σ' (σ b).val = weight f x σ (σ b).val := by
    apply sum_congr rfl
    intro j hj
    rw [pt_swap x σ h (mem_erase.mp hj).1]
  change _ + (facet g f p x σ' a _ - facet g f p x σ' b _) = _
  unfold facet
  rw [ha,hb,h,ww]
  apply pair _ _ (by intro e; subst b; omega)
  · intro w hwa hwb
    have hw : σ' w = σ w := by simp [σ',Equiv.swap_apply_of_ne_of_ne hwa hwb]
    have nea : (σ w).val ≠ (σ a).val := fun e => hwa (σ.injective (Fin.ext e))
    have neb : (σ w).val ≠ (σ b).val := fun e => hwb (σ.injective (Fin.ext e))
    unfold diff
    rw [hw,pt_swap x σ h neb, pt_swap x σ h (by omega : (σ w).val+1 ≠ (σ b).val)]
  · unfold diff
    rw [ha,hb,h,pt_swap x σ h (by omega : (σ a).val ≠ (σ b).val),
      pt_swap x σ h (by omega : (σ b).val+1 ≠ (σ b).val)]
    abel

def before (x : Point n) (σ : Order n) (r : I n) :=
  facet g f p x σ (σ.symm r) r.val
def after (x : Point n) (σ : Order n) (r : I n) :=
  facet g f p x σ (σ.symm r) (r.val+1)

lemma cancel_sum (x : Point n) {r s : I n} (h : r.val+1 = s.val) :
    ∑ σ : Order n, (before g f p x σ s - after g f p x σ r) = 0 := by
  let F := fun σ => before g f p x σ s - after g f p x σ r
  let e := Equiv.mulLeft (Equiv.swap r s)
  have he (σ : Order n) : F σ + F (e σ) = 0 := by
    let a := σ.symm r
    let b := σ.symm s
    have ha : σ a = r := σ.apply_symm_apply _
    have hb : σ b = s := σ.apply_symm_apply _
    have es : e σ = σ * Equiv.swap a b := by
      apply Equiv.ext
      intro w
      change Equiv.swap r s (σ w) = σ (Equiv.swap a b w)
      by_cases hw : w = a
      · subst w; simp [ha,hb]
      by_cases hw' : w = b
      · subst w; simp [ha,hb]
      have hr : σ w ≠ r := fun hh => hw (σ.injective (hh.trans ha.symm))
      have hs : σ w ≠ s := fun hh => hw' (σ.injective (hh.trans hb.symm))
      rw [Equiv.swap_apply_of_ne_of_ne hr hs,Equiv.swap_apply_of_ne_of_ne hw hw']
    have h1 : (e σ) a = s := by rw [es]; simp [hb]
    have h2 : (e σ) b = r := by rw [es]; simp [ha]
    have hc := cancel_internal g f p x σ (a:=a) (b:=b) (by rw [ha,hb,h])
    dsimp only at hc
    rw [← es,ha,hb,h1,h2] at hc
    unfold F before after
    rw [(e σ).symm_apply_eq.mpr h1.symm,(e σ).symm_apply_eq.mpr h2.symm]
    exact hc
  have hh := sum_congr (s₁ := univ) rfl (fun σ _ => he σ)
  rw [sum_add_distrib,Equiv.sum_comp e F] at hh
  change ∑ σ, F σ = 0
  simp only [sum_const_zero] at hh
  linarith

lemma boundary {m : ℕ} (G : Point (m+1) → Data (m+1)) (F : Point (m+1) → Vec (m+1))
    (p : I (m+1)) (x : Point (m+1)) :
    ∑ σ : Order (m+1), volume G F p x σ =
    ∑ σ : Order (m+1), (before G F p x σ 0 - after G F p x σ (Fin.last m)) := by
  have he (σ : Order (m+1)) : volume G F p x σ =
      (before G F p x σ 0 - after G F p x σ (Fin.last m)) +
      ∑ r : Fin m, (before G F p x σ r.succ - after G F p x σ r.castSucc) := by
    rw [split_vol,← Equiv.sum_comp σ.symm]
    simp only [Equiv.apply_symm_apply]
    change ∑ r, (before G F p x σ r - after G F p x σ r) = _
    rw [sum_sub_distrib,Fin.sum_univ_succ (before G F p x σ),
        Fin.sum_univ_castSucc (after G F p x σ),sum_sub_distrib]
    ring
  simp_rw [he]
  rw [sum_add_distrib, sum_comm (f:=fun σ (r : Fin m) =>
      before G F p x σ r.succ - after G F p x σ r.castSucc)]
  rw [show (∑ r : Fin m, (∑ σ, (before G F p x σ r.succ - after G F p x σ r.castSucc))) = 0 from
    sum_eq_zero (fun r _ => cancel_sum G F p x (r:=r.castSucc) (s:=r.succ) rfl), add_zero]

def last [NeZero n] (σ : Order n) : I n := σ.symm ⟨n-1,by have := NeZero.ne n; omega⟩

lemma last_val [NeZero n] (σ : Order n) : (σ (last σ)).val = n-1 := by simp [last]

lemma notlast [NeZero n] (σ : Order n) {v : I n} (hv : v ≠ last σ) : (σ v).val+1 < n := by
  have e : (σ v).val ≠ (σ (last σ)).val := fun h => hv (σ.injective (Fin.ext h))
  rw [last_val] at e
  omega

def up (x : Point n) (w : I n) : Point n := update x w (x w + 1)

lemma step (x : Point n) (σ : Order n) (w : I n) :
    pt x σ ((σ w).val+1) = up (pt x σ (σ w).val) w := by
  funext v
  by_cases h : v = w
  · subst v; simp [up,pt]
  have h' : (σ v).val ≠ (σ w).val := fun e => h (σ.injective (Fin.ext e))
  simp only [up,update_of_ne h,pt]
  split_ifs <;> omega

def face [NeZero n] (x : Point n) (σ : Order n) := facet g f p x σ (last σ) n

lemma face_congr [NeZero n] {G : Point n → Data n} {F : Point n → Vec n} {x y : Point n}
    {σ : Order n} (hg : ∀ t < n, g (pt x σ t) = G (pt y σ t))
    (hf : ∀ t < n, f (pt x σ t) = F (pt y σ t)) :
    face g f p x σ = face G F p y σ := by
  have hw : weight f x σ n = weight F y σ n :=
    sum_congr rfl fun t ht => hf t (by have h1 := mem_range.mp (mem_erase.mp ht).2; have h2 := (mem_erase.mp ht).1; omega)
  unfold face facet flux
  rw [hw]
  apply sum_congr rfl
  intro τ _
  congr 1
  unfold D
  congr 1
  ext w j
  by_cases h : w = last σ
  · subst w; simp
  simp only [updateRow_ne h, rows, of_apply, diff, hg _ (notlast σ h), hg _ (σ w).isLt]

lemma rot_eq {m : ℕ} (G : Point (m+1) → Data (m+1)) (F : Point (m+1) → Vec (m+1))
    (p : I (m+1)) (x : Point (m+1)) (σ : Order (m+1)) :
    before G F p x ((finRotate (m+1)) * σ) 0 = face G F p (up x (last σ)) σ := by
  let ρ := (finRotate (m+1)) * σ
  let w := last σ
  have hl : σ w = Fin.last m := Fin.ext (last_val σ)
  have hz : ρ w = 0 := by simp [ρ,hl]
  have ht (v : I (m+1)) (hv : v ≠ w) : (ρ v).val = (σ v).val+1 := by
    have ne : σ v ≠ Fin.last m := fun hh => hv (σ.injective (hh.trans hl.symm))
    simp [ρ,Fin.val_add_one,ne]
  have hp (t : ℕ) (bt : t < m+1) : pt x ρ (t+1) = pt (up x w) σ t := by
    funext v
    by_cases h : v = w
    · subst v
      simp [pt,hz,hl,up,Fin.val_last,show ¬m<t by omega]
    simp [pt,ht v h,up,h]
  have hw : weight F x ρ 0 = weight F (up x w) σ (m+1) := by
    unfold weight
    rw [sum_erase_eq_sub (by simp),sum_erase_eq_sub (by simp),
      sum_range_succ' (fun t => F (pt x ρ t)),sum_range_succ (fun t => F (pt (up x w) σ t)), add_sub_cancel_right,add_sub_cancel_right]
    apply sum_congr rfl
    intro t ht'
    rw [hp t (mem_range.mp ht')]
  change facet G F p x ρ (ρ.symm 0) 0 = facet G F p (up x w) σ w (m+1)
  rw [ρ.symm_apply_eq.mpr hz.symm]
  unfold facet flux
  rw [hw]
  apply sum_congr rfl
  intro τ _
  congr 1
  unfold D
  congr 1
  ext v j
  by_cases h : v = w
  · subst v; simp
  have b : (σ v).val+1 < m+1 := notlast σ h
  simp only [updateRow_ne h,rows,of_apply,diff,ht _ h,hp _ b,hp _ (σ v).isLt]

theorem cell [NeZero n] (x : Point n) :
    ∑ σ : Order n, volume g f p x σ =
      ∑ σ : Order n, (face g f p (up x (last σ)) σ - face g f p x σ) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    rw [boundary, sum_sub_distrib, sum_sub_distrib, ← Equiv.sum_comp (Equiv.mulLeft (finRotate (m+1)))
        (fun σ => before g f p x σ 0)]
    simp only [Equiv.coe_mulLeft, rot_eq]
    rfl

def box (n R : ℕ) : Finset (Point n) := Fintype.piFinset fun _ => range R
def cap (R : ℕ) (w : I n) : Finset (Point n) := (box n R).filter fun x => x w = 0

lemma box_mem {x : Point n} {R : ℕ} : x ∈ box n R ↔ ∀ w, x w < R := by
  simp [box,Fintype.mem_piFinset]

lemma cap_mem {x : Point n} {R : ℕ} {w : I n} :
    x ∈ cap R w ↔ (∀ v, x v < R) ∧ x w = 0 := by
  simp [cap,box_mem]

lemma telescope (R : ℕ) (w : I n) (B : Point n → ℝ) :
    ∑ x ∈ box n R, (B (up x w) - B x) =
      ∑ x ∈ cap R w, (B (update x w R) - B x) := by
  have he : ∑ x ∈ box n R, (B (up x w) - B x) =
      ∑ y ∈ cap R w ×ˢ range R, (B (update y.1 w (y.2+1)) - B (update y.1 w y.2)) := by
    refine sum_bij' (fun x _ => (update x w 0, x w)) (fun y _ => update y.1 w y.2) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      have h := box_mem.mp hx
      refine mem_product.mpr ⟨cap_mem.mpr ⟨fun v => ?_,by simp⟩,mem_range.mpr (h _)⟩
      by_cases e : v = w
      · subst v; simp; exact Nat.zero_lt_of_lt (h w)
      simpa only [update_of_ne e] using h v
    · intro y hy
      obtain ⟨h,t⟩ := mem_product.mp hy
      refine box_mem.mpr (fun v => ?_)
      by_cases e : v = w
      · subst v; simpa using mem_range.mp t
      rw [update_of_ne e]; exact (cap_mem.mp h).1 _
    · intro x _; simp
    · rintro ⟨x,t⟩ hy
      have h : x w = 0 := (cap_mem.mp (mem_product.mp hy).1).2
      simp [← h]
    · intro x _; simp [up]
  rw [he,sum_product]
  apply sum_congr rfl
  intro x hx
  have h := (cap_mem.mp hx).2
  rw [sum_range_sub (fun j => B (update x w j)),← h,update_eq_self]

def total [NeZero n] (R : ℕ) : ℝ :=
  ∑ σ : Order n, ∑ x ∈ cap R (last σ), face g f p (update x (last σ) R) σ

theorem layer [NeZero n] {R S : ℕ} (hrs : R ≤ S)
    (hz : ∀ (σ : Order n) (x : Point n), x ∈ cap S (last σ) \ cap R (last σ) →
        face g f p x σ = 0) :
    ∑ x ∈ box n S \ box n R, ∑ σ : Order n, volume g f p x σ =
      total g f p S - total g f p R := by
  have sub : box n R ⊆ box n S := fun x hx => box_mem.mpr fun w => lt_of_lt_of_le (box_mem.mp hx w) hrs
  have he (r : ℕ) : ∑ x ∈ box n r, ∑ σ, volume g f p x σ =
      total g f p r - ∑ σ : Order n, ∑ x ∈ cap r (last σ), face g f p x σ := by
    simp_rw [cell]
    rw [sum_comm]
    unfold total
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro σ _
    rw [← sum_sub_distrib]
    exact telescope r (last σ) (fun y => face g f p y σ)
  have z (σ : Order n) : ∑ x ∈ cap S (last σ), face g f p x σ =
      ∑ x ∈ cap R (last σ), face g f p x σ := by
    have hsub : cap R (last σ) ⊆ cap S (last σ) := filter_subset_filter _ sub
    rw [← sum_sdiff hsub,sum_eq_zero (hz σ),zero_add]
  have h := sum_sdiff (f:=fun x => ∑ σ, volume g f p x σ) sub
  rw [he,he] at h
  simp_rw [z] at h
  linarith

end
end KnuthMax.Shell

end ShellGridSource

section ShellDetSource

/- Cofactors for increments of probability vectors. -/
open Finset Matrix Function KnuthStableMarriage
namespace KnuthMax.Shell
noncomputable section
variable {n : ℕ}

open KnuthDA.Signed KnuthResponse

lemma det_null (p : I n) (M : Matrix (I n) (I n) ℝ) (h : ∀ w, ∑ v, M w v = 0) :
    M.det = 0 := by
  have e := congrArg (fun A : Matrix (I n) (I n) ℝ => ∑ v, A p v) (adjugate_mul M)
  simp only [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply] at e
  rw [sum_comm] at e
  simpa [← mul_sum,h] using e.symm

lemma D_eq (p q a : I n) (M : Matrix (I n) (I n) ℝ) (h : ∀ w, w ≠ a → ∑ v, M w v = 0) :
    D p a M = D q a M := by
  unfold D
  apply sub_eq_zero.mp
  rw [det_diff a (fun w hw => by simp [hw])]
  apply det_null p
  intro w
  by_cases hw : w = a
  · subst w; simp [unit,Pi.single_apply,sum_sub_distrib]
  simpa only [updateRow_ne hw] using h w hw

lemma dep (p v : I n) (M : Matrix (I n) (I n) ℝ) (h : ∀ w, ∑ j, M w j = 0) :
    ∑ w, M w v * D p w M = 0 := by
  have e := congrFun (congrFun (adjugate_mul M) p) v
  rw [det_null p M h,zero_smul] at e
  simp only [Matrix.mul_apply,adjugate_apply,Matrix.zero_apply] at e
  simpa only [D,unit,mul_comm] using e

lemma D_nonneg (p a : I n) (M : Matrix (I n) (I n) ℝ)
    (hz : ∀ w, ∑ v, M w v = 0) (hs : ∀ w v, v ≠ w → M w v ≤ 0) :
    0 ≤ D p a M := by
  rw [D_eq p a a M (fun w _ => hz w),D,← det_transpose]
  let A : Edges (I n) := fun w => univ.erase w
  let r := fun (w v : I n) => if w = a then (if v = a then (1:ℝ) else 0)
    else if v = w then 0 else -M w v
  have hr (w v) : 0 ≤ r w v := by
    unfold r; split_ifs with h h' h'' <;> first | exact le_rfl | exact zero_le_one | exact neg_nonneg.mpr (hs w v h'')
  have eq : (M.updateRow a (unit a))ᵀ =
      Matrix.of (fun i j => ∑ k, r j k * optionCol A k i j) := by
    ext i j
    rw [transpose_apply,Matrix.of_apply]
    by_cases hj : j = a
    · subst j
      rw [sum_eq_single a]
      · simp [r,optionCol,unit,Pi.single_apply]
      · intro k _ hk; simp [r,hk]
      · simp
    rw [updateRow_ne hj]
    have ee (k : I n) : r j k * optionCol A k i j =
        (if i = k then M j k else 0) - (if i = j then M j k else 0) := by
      by_cases hk : k = j
      · subst k; simp [r,hj]
      simp [r,hj,hk,optionCol,A,KnuthDA.Signed.col]
      split_ifs <;> ring
    simp_rw [ee]
    rw [sum_sub_distrib]
    by_cases he' : i = j <;> simp [he',hz]
  rw [eq,det_sum_columns (fun k i j => r j k * optionCol A k i j)]
  apply sum_nonneg
  intro s _
  erw [det_mul_row (fun j => r j (s j)) (Matrix.of (fun i j => optionCol A (s j) i j))]
  rw [valid_det A s (fun j => by by_cases h : s j = j <;> simp [A,h])]
  apply mul_nonneg (prod_nonneg (fun w _ => hr w _))
  split <;> simp

variable (g : Point n → Data n) (f : Point n → Vec n) (p : I n) (x : Point n) (σ : Order n)

lemma sum_zero (h : ∀ t, t ≤ n → ∀ i, ∑ v, g (pt x σ t) i v = 1)
    (τ : Order n) (w : I n) : ∑ v, rows (diff g x σ) τ w v = 0 := by
  simp only [rows,of_apply,diff,Pi.sub_apply,sum_sub_distrib,h _ (σ w).isLt.le,
    h _ (show (σ w).val+1 ≤ n by omega),sub_self]

lemma volume_flat (h : ∀ t, t ≤ n → ∀ i, ∑ v, g (pt x σ t) i v = 1)
    (c d : ℝ) (u : I n) (hr : ∀ t, t ≤ n → ∀ i, f (pt x σ t) i = c * g (pt x σ t) i u - d) :
    volume g f p x σ = 0 := by
  unfold volume flux
  rw [sum_comm]
  apply sum_eq_zero
  intro τ _
  have he (w : I n) : diff f x σ w (τ w) = c * rows (diff g x σ) τ w u := by
    simp only [rows,of_apply,diff,Pi.sub_apply,hr _ (σ w).isLt.le,
      hr _ (show (σ w).val+1 ≤ n by omega)]
    ring
  simp_rw [he,mul_assoc,← mul_sum,dep p u _ (sum_zero g x σ h τ),mul_zero]

lemma face_empty [NeZero n] (h : ∀ t, t < n → ∀ i, ∑ v, g (pt x σ t) i v = 1)
    (q : I n) (hq : q ≠ last σ)
    (hz : ∀ t, t < n → ∀ i, g (pt x σ t) i (last σ) = 0) :
    face g f p x σ = 0 := by
  apply sum_eq_zero
  intro τ _
  apply mul_eq_zero_of_right
  let M := rows (diff g x σ) τ
  have hm (w : I n) (hw : w ≠ last σ) : ∑ v, M w v = 0 := by
    simp only [M,rows,of_apply,diff,Pi.sub_apply,sum_sub_distrib,h _ (σ w).isLt,
      h _ (notlast σ hw),sub_self]
  rw [D_eq p q _ M hm]
  apply det_eq_zero_of_column_eq_zero (last σ)
  intro w
  by_cases hw : w = last σ
  · subst w; simp [unit,hq.symm]
  simp only [updateRow_ne hw,M,rows,of_apply,diff,Pi.sub_apply,hz _ (σ w).isLt,
    hz _ (notlast σ hw),sub_self]

end
end KnuthMax.Shell

end ShellDetSource

section ShellLawSource

/- Distribution of the weight of a student over the schools that have invited them. -/
open Finset Matrix Function KnuthStableMarriage
namespace KnuthMax.Shell
noncomputable section
variable {n : ℕ}

def uniform (A : Finset (I n)) (v : I n) : ℝ := if v ∈ A then 1 / A.card else 0

def share (k : ℕ) (A F : Finset (I n)) (v : I n) : ℝ :=
  if A.card ≤ k ∨ k ≤ F.card then uniform A v
  else if v ∈ F then 1 / k
  else if v ∈ A then ((k:ℝ)-F.card) / ((k:ℝ)*(A.card - (F.card:ℝ))) else 0

variable {k : ℕ} {A F : Finset (I n)} {u v : I n}

lemma total_share (h : 0 < A.card) (hF : F ⊆ A) (k : ℕ) :
    ∑ v, share k A F v = 1 := by
  by_cases e : A.card ≤ k ∨ k ≤ F.card
  · simp only [share,ite_eq_left e,uniform,← sum_filter,filter_mem_eq_inter,univ_inter,
      sum_const,nsmul_eq_mul]
    have hp : (0:ℝ) < A.card := by exact_mod_cast h
    field_simp
  push Not at e
  have hk : (F.card:ℝ) < k := by exact_mod_cast e.2
  have ha : (k:ℝ) < A.card := by exact_mod_cast e.1
  have pos : (0:ℝ) < k := lt_of_le_of_lt (by positivity) hk
  have diffpos : (0:ℝ) < A.card - (F.card:ℝ) := by linarith
  have eq (v : I n) : share k A F v = (if v ∈ F then (1:ℝ) / k else 0) +
      (if v ∈ A \ F then ((k:ℝ)-F.card) / ((k:ℝ)*(A.card - (F.card:ℝ))) else 0) := by
    by_cases hv : v ∈ F <;> simp [share,not_le.mpr e.1,not_le.mpr e.2,hv]
  simp_rw [eq,sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  rw [card_sdiff_of_subset hF,Nat.cast_sub (card_le_card hF)]
  field_simp
  ring

lemma share_out (hF : F ⊆ A) (hv : v ∉ A) (k : ℕ) : share k A F v = 0 := by
  have h : v ∉ F := fun e => hv (hF e)
  simp [share,uniform,h,hv]

lemma share_special (hF : F ⊆ A) (hb : F.card < k) (hw : u ∈ F) :
    hinge k A.card = k * share k A F u - 1 := by
  have hp : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr (show A.Nonempty from ⟨_,hF hw⟩)
  by_cases ha : A.card ≤ k
  · simp [hinge,share,uniform,hF hw,ha,div_eq_mul_inv]
    rw [← div_eq_mul_inv]; exact (one_le_div hp).mpr (by exact_mod_cast ha)
  have hk : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  rw [hinge,max_eq_right (sub_nonpos.mpr ((div_le_one hp).mpr (by exact_mod_cast le_of_not_ge ha)))]
  simp [share,ha,not_le.mpr hb,hw,hk.ne']

lemma hinge_zero (hk : 0 < k) (ha : k ≤ A.card) : hinge k A.card = 0 := by
  have hp : (0:ℝ) < A.card := by exact_mod_cast (lt_of_lt_of_le hk ha)
  exact max_eq_right (sub_nonpos.mpr ((div_le_one hp).mpr (by exact_mod_cast ha)))

lemma hinge_dec (k : ℕ) (h : 0 < A.card) (hu : u ∉ A) :
    hinge k (insert u A).card ≤ hinge k A.card := by
  rw [card_insert_of_notMem hu,hinge,hinge]
  have hp : (0:ℝ) < A.card := by exact_mod_cast h
  gcongr
  omega

lemma ordinary (h : 0 < A.card) (hF : F ⊆ A) (hu : u ∉ A) (hv : v ≠ u) (hb : F.card < k) :
    share k (insert u A) F v ≤ share k A F v := by
  by_cases e : v ∈ A
  swap
  · rw [share_out (hF.trans (subset_insert _ _)) (by simp [hv,e]),share_out hF e]
  have hp : (0:ℝ) < A.card := by exact_mod_cast h
  have hk : (F.card:ℝ) < k := by exact_mod_cast hb
  have kp : (0:ℝ) < k := lt_of_le_of_lt (by positivity) hk
  have e' : v ∈ insert u A := mem_insert_of_mem e
  by_cases ha : A.card < k
  · have hl : (insert u A).card ≤ k := by rw [card_insert_of_notMem hu]; omega
    rw [share,ite_eq_left (Or.inl hl),share,ite_eq_left (Or.inl ha.le),uniform,ite_eq_left e',uniform,ite_eq_left e,card_insert_of_notMem hu]
    apply one_div_le_one_div_of_le hp
    push_cast; linarith
  have ha' : ¬ (insert u A).card ≤ k := by rw [card_insert_of_notMem hu]; omega
  have hf : (F.card:ℝ) < A.card := by exact_mod_cast (show F.card < A.card by omega)
  have eq : (insert u A).card = A.card + 1 := card_insert_of_notMem hu
  simp only [share,ha',not_le.mpr hb,or_false,ite_false,uniform,ite_eq_left e',ite_eq_left e]
  by_cases hb' : A.card ≤ k
  · have hka : A.card = k := by omega
    rw [ite_eq_left hb',eq,hka,Nat.cast_add,Nat.cast_one]
    split
    · exact le_rfl
    have : 0 < (k:ℝ) + 1 - F.card := by linarith
    field_simp
    linarith
  rw [ite_eq_right hb',eq,Nat.cast_add,Nat.cast_one]
  split
  · exact le_rfl
  exact div_le_div_of_nonneg_left (by linarith) (mul_pos kp (by linarith))
    (mul_le_mul_of_nonneg_left (by linarith) kp.le)

lemma promote (hu : u ∉ F) (hv : v ≠ u) (hb : (insert u F).card < k) :
    share k A (insert u F) v ≤ share k A F v := by
  have he := card_insert_of_notMem hu
  have hf : F.card < k := by omega
  by_cases ha : A.card ≤ k
  · simp [share,ha]
  simp only [share,ha,not_le.mpr hb,not_le.mpr hf,or_false,ite_false,mem_insert,hv,false_or]
  split
  · exact le_rfl
  split
  swap
  · exact le_rfl
  have hk : ((insert u F).card:ℝ) < k := by exact_mod_cast hb
  have hka : (k:ℝ) < A.card := by exact_mod_cast lt_of_not_ge ha
  have kp : (0:ℝ) < k := lt_of_le_of_lt (by positivity) hk
  rw [he,Nat.cast_add,Nat.cast_one] at hk ⊢
  have h1 : 0 < (A.card:ℝ) - (F.card + 1 : ℝ) := by linarith
  have h2 : 0 < (A.card:ℝ) - F.card := by linarith
  field_simp
  nlinarith

def full (z : Point n) := univ.filter fun w => n ≤ z w
def flags (z : Point n) := univ.filter fun w => n < z w
def invited (Q : Priorities n) (z : Point n) (i : I n) :=
  univ.filter fun w => (Q w i).val < z w
def offers (Q : Priorities n) (z : Point n) (i : I n) :=
  if ∃ w, n+1 < z w then univ.filter fun w => 0 < z w else invited Q z i
def G (Q : Priorities n) (k : ℕ) (z : Point n) : Data n :=
  fun i => share k (offers Q z i) (flags z)
def H (Q : Priorities n) (k : ℕ) (z : Point n) : Vec n :=
  fun i => hinge k (offers Q z i).card

lemma flagged (Q : Priorities n) (z : Point n) (i : I n) : flags z ⊆ offers Q z i := by
  intro w hw
  have h := (mem_filter.mp hw).2
  unfold offers
  split <;> simp only [invited,mem_filter,mem_univ,true_and] <;> omega

lemma untouched (Q : Priorities n) {z : Point n} (h : ∀ w, z w ≤ n+1) :
    offers Q z = invited Q z := by
  have he : ¬∃ w, n+1 < z w := not_exists.mpr fun w => not_lt.mpr (h w)
  funext i; simp [offers,he]

lemma inside (Q : Priorities n) {z : Point n} (h : ∀ w, z w ≤ n) (k : ℕ) (i : I n) :
    G Q k z i = uniform (invited Q z i) := by
  have hz : flags z = ∅ := by ext w; simp [flags,h w]
  funext v
  rw [G,untouched Q (fun w => (h w).trans (Nat.le_succ _)),hz,share]
  split
  · rfl
  next he =>
    have hp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by simp at he;omega)
    simp [uniform]
    split <;> first | rfl | field_simp

lemma pt_le (x : Point n) (σ : Order n) (t : ℕ) (w : I n) :
    x w ≤ pt x σ t w ∧ pt x σ t w ≤ x w+1 := by unfold pt; split <;> omega

lemma full_sub (Q : Priorities n) (x : Point n) (σ : Order n) (t : ℕ) (i : I n) :
    full x ⊆ offers Q (pt x σ t) i := by
  intro w hw
  have h := (mem_filter.mp hw).2
  have hp := pt_le x σ t w
  have hn := w.pos
  unfold offers
  split <;> simp only [invited,mem_filter,mem_univ,true_and] <;> omega

lemma flags_sub (x : Point n) (σ : Order n) (t : ℕ) :
    flags (pt x σ t) ⊆ full x := by
  intro w hw
  have h := (mem_filter.mp hw).2
  have hp := pt_le x σ t w
  exact mem_filter.mpr ⟨mem_univ _,by omega⟩

lemma invited_pos (Q : Priorities n) {x : Point n} (hx : (full x).Nonempty)
    (σ : Order n) (t : ℕ) (i : I n) : 0 < (offers Q (pt x σ t) i).card :=
  card_pos.mpr (hx.mono (full_sub Q x σ t i))

lemma normalized (Q : Priorities n) (k : ℕ) {x : Point n} (hx : (full x).Nonempty)
    (σ : Order n) (t : ℕ) (i : I n) : ∑ v, G Q k (pt x σ t) i v = 1 :=
  total_share (invited_pos Q hx σ t i) (flagged _ _ _) k

lemma many (Q : Priorities n) {x : Point n} (hk : 0 < k) (hm : k ≤ (full x).card)
    (σ : Order n) (p : I n) : volume (G Q k) (H Q k) p x σ = 0 := by
  have hx := card_pos.mp (hk.trans_le hm)
  apply volume_flat _ _ _ _ _ (fun t _ => normalized Q k hx σ t) 0 0 p
  intro t _ i
  rw [H,hinge_zero hk (hm.trans (card_le_card (full_sub Q x σ t i)))]
  ring

lemma outside (Q : Priorities n) {x : Point n} (hb : (full x).card < k)
    (hw : n < x u) (σ : Order n) (p : I n) : volume (G Q k) (H Q k) p x σ = 0 := by
  have hx : (full x).Nonempty := ⟨u,mem_filter.mpr ⟨mem_univ _,hw.le⟩⟩
  apply volume_flat _ _ _ _ _ (fun t _ => normalized Q k hx σ t) k 1 u
  intro t _ i
  exact share_special (flagged Q _ i) (lt_of_le_of_lt (card_le_card (flags_sub x σ t)) hb)
    (mem_filter.mpr ⟨mem_univ _,hw.trans_le (pt_le x σ t u).1⟩)

end
end KnuthMax.Shell

end ShellLawSource

section ShellStepSource

/- A nonzero term must assign each ordinary step to the student it marks. -/
open Finset Matrix Function KnuthStableMarriage
namespace KnuthMax.Shell
noncomputable section
variable {n : ℕ}

variable (Q : Priorities n) {x : Point n} {k : ℕ} (σ : Order n)

def hit (x : Point n) (w i : I n) : Prop := x w = (Q w i).val

lemma pt_inv (hx : ∀ w, x w ≤ n) (t : ℕ) :
    offers Q (pt x σ t) = invited Q (pt x σ t) :=
  untouched Q (fun w => (pt_le x σ t w).2.trans (Nat.succ_le_succ (hx w)))

lemma lower (hx : ∀ w, x w ≤ n) (t : ℕ) (i : I n) :
    invited Q x i ⊆ offers Q (pt x σ t) i := by
  rw [pt_inv Q σ hx]
  exact fun w hw => mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hw).2).trans_le (pt_le x σ t w).1⟩

lemma stable (hx : ∀ w, x w ≤ n) {t : ℕ} {i : I n}
    (h : ∀ w, (σ w).val < t → ¬hit Q x w i) :
    offers Q (pt x σ t) i = invited Q x i := by
  rw [pt_inv Q σ hx]
  ext w
  rw [invited,invited,mem_filter,mem_filter]; simp only [mem_univ,true_and,pt]
  split
  next e => have he := h w e; unfold hit at he; omega
  omega

structure Active (x : Point n) (k : ℕ) : Prop where
  le : ∀ w, x w ≤ n
  pos : (full x).Nonempty
  few : (full x).card < k

lemma inv_step (hx : ∀ w, x w ≤ n) (w i : I n) :
    offers Q (pt x σ ((σ w).val+1)) i =
    if x w = (Q w i).val then insert w (offers Q (pt x σ (σ w).val) i)
    else offers Q (pt x σ (σ w).val) i := by
  rw [pt_inv Q σ hx,pt_inv Q σ hx, step]
  ext v
  by_cases he : v = w
  · subst v
    split <;> simp [up,pt,invited] <;> omega
  rw [invited,mem_filter]; split <;> simp [invited,up,he]

lemma flag_step (hx : ∀ w, x w ≤ n) (w : I n) :
    flags (pt x σ ((σ w).val+1)) =
    if x w = n then insert w (flags (pt x σ (σ w).val)) else flags (pt x σ (σ w).val) := by
  rw [step]
  ext v
  by_cases he : v = w
  · subst v
    have hl := hx w
    split <;> simp [flags,up,pt] <;> omega
  rw [flags,mem_filter]; split <;> simp [flags,up,he]

lemma absent (hx : ∀ w, x w ≤ n) {w i : I n} (he : x w = (Q w i).val) :
    w ∉ offers Q (pt x σ (σ w).val) i := by
  rw [pt_inv Q σ hx]; simp [invited,pt,he]

lemma miss (hx : ∀ w, x w ≤ n) {w i : I n} (hn : ¬hit Q x w i) (k : ℕ) :
    diff (H Q k) x σ w i = 0 := by
  unfold hit at hn
  simp only [diff,H,Pi.sub_apply,inv_step Q σ hx w i,ite_eq_right hn,sub_self]

lemma miss_G (hx : ∀ w, x w ≤ n) {w i : I n} (hn : ¬hit Q x w i) (hl : x w ≠ n) (k : ℕ) :
    diff (G Q k) x σ w i = 0 := by
  unfold hit at hn
  simp only [diff,G,Pi.sub_apply,inv_step Q σ hx w i,flag_step σ hx,ite_eq_right hn,ite_eq_right hl,sub_self]

lemma sign_H (h : Active x k) (w i : I n) :
    diff (H Q k) x σ w i ≤ 0 := by
  by_cases he : x w = (Q w i).val
  · simp only [diff,H,Pi.sub_apply,inv_step Q σ h.le w i,ite_eq_left he,sub_nonpos]
    exact hinge_dec k (invited_pos Q h.pos σ _ _) (absent Q σ h.le he)
  exact (miss Q σ h.le he k).le

lemma sign_G (h : Active x k) (w i v : I n) (hv : v ≠ w) :
    diff (G Q k) x σ w i v ≤ 0 := by
  have b (t : ℕ) : (flags (pt x σ t)).card < k :=
    (card_le_card (flags_sub x σ t)).trans_lt h.few
  simp only [diff,G,Pi.sub_apply,inv_step Q σ h.le w i,flag_step σ h.le,sub_nonpos]
  by_cases he : x w = (Q w i).val
  · rw [ite_eq_left he,ite_eq_right (by omega : x w ≠ n)]
    exact ordinary (invited_pos Q h.pos σ _ i) (flagged _ _ _) (absent Q σ h.le he) hv (b _)
  rw [ite_eq_right he]
  by_cases ht : x w = n
  · rw [ite_eq_left ht]
    have hb := b ((σ w).val+1)
    rw [flag_step σ h.le,ite_eq_left ht] at hb
    exact promote (by simp [flags,pt,ht]) hv hb
  rw [ite_eq_right ht]

lemma nonpos (h : Active x k) (p : I n) : volume (G Q k) (H Q k) p x σ ≤ 0 := by
  apply sum_nonpos
  intro w _
  apply sum_nonpos
  intro τ _
  apply mul_nonpos_of_nonpos_of_nonneg (sign_H Q σ h w (τ w))
  exact D_nonneg _ _ _ (sum_zero _ _ _ (fun t _ => normalized Q k h.pos σ t) τ)
    (fun j v hv => sign_G Q σ h j _ v hv)

lemma shell_nonpos (hk : 0 < k) (hf : (full x).Nonempty) (p : I n) :
    volume (G Q k) (H Q k) p x σ ≤ 0 := by
  by_cases hb : k ≤ (full x).card
  · exact (many Q hk hb σ p).le
  by_cases hx : ∀ w, x w ≤ n
  · exact nonpos Q σ ⟨hx,hf,lt_of_not_ge hb⟩ p
  push Not at hx
  obtain ⟨u,hu⟩ := hx
  exact (outside Q (lt_of_not_ge hb) hu σ p).le

lemma support {p w : I n} (h : Active x k) (τ : Order n)
    (ht : diff (H Q k) x σ w (τ w) * D p w (rows (diff (G Q k) x σ) τ) ≠ 0) :
    (invited Q x (τ w)).card < k ∧
    (∀ v, x v ≠ n → hit Q x v (τ v)) ∧
    (∀ v, x v = n → k < (invited Q x (τ v)).card) := by
  have h1 := left_ne_zero_of_mul ht
  have h2 := right_ne_zero_of_mul ht
  have hw : hit Q x w (τ w) := by
    by_contra hn; exact h1 (miss Q σ h.le hn k)
  have hne : x w ≠ n := by unfold hit at hw; omega
  have nz (v : I n) (hv : v ≠ w) : diff (G Q k) x σ v (τ v) ≠ 0 := by
    intro e
    apply h2
    apply det_eq_zero_of_row_eq_zero v
    intro j
    rw [updateRow_ne hv]
    exact congrFun e j
  have hm (v : I n) (hv : x v ≠ n) : hit Q x v (τ v) := by
    by_cases e : v = w
    · subst v; exact hw
    by_contra hn
    exact nz v e (miss_G Q σ h.le hn hv k)
  refine ⟨?_,hm,?_⟩
  · by_contra! he
    have hk := (Nat.zero_le _).trans_lt h.few
    have hh (t) := hinge_zero hk (he.trans (card_le_card (lower Q σ h.le t (τ w))))
    exact h1 (by simp only [diff,Pi.sub_apply,H,hh,sub_self])
  · intro v hv
    have no (t : ℕ) : offers Q (pt x σ t) (τ v) = invited Q x (τ v) := by
      apply stable Q σ h.le
      intro a _ ha
      unfold hit at ha
      have h' := hm a (by omega)
      unfold hit at h'
      have hav : a = v := τ.injective ((Q a).injective (Fin.ext (h'.symm.trans ha)))
      subst a; omega
    by_contra! he
    apply nz v (fun e => hne (e ▸ hv))
    funext j
    simp only [diff,G,Pi.sub_apply,no,share,he,true_or,ite_true,sub_self,Pi.zero_apply]

lemma advance [NeZero n] (r w : I n) (hn : w ≠ r+1) :
    (cyclicPriorities n w (r+1)).val = (cyclicPriorities n w r).val+1 := by
  simp only [cyclicPriorities,finCycle_symm_apply]
  rw [show r+1-w = r-w+1 by abel]
  have h : r-w+1 ≠ 0 := by
    rw [show r-w+1 = r+1-w by abel]
    exact sub_ne_zero.mpr hn.symm
  cases n with
  | zero => exact Fin.elim0 w
  | succ m =>
    rw [Fin.val_add_one]
    split
    next e => rw [e] at h; simp at h
    rfl

lemma around [NeZero n] (x : Point n) (r : I n) :
    invited (cyclicPriorities n) x (r+1) ⊆ insert (r+1) (invited (cyclicPriorities n) x r) ∧
    (∀ w, hit (cyclicPriorities n) x w (r+1) →
      w ∈ insert (r+1) (invited (cyclicPriorities n) x r) ∧
      w ∉ invited (cyclicPriorities n) x (r+1)) := by
  constructor
  · intro w hw
    rw [mem_insert]
    by_cases e : w = r+1
    · exact Or.inl e
    have he := (mem_filter.mp hw).2
    rw [advance r w e] at he
    exact Or.inr (mem_filter.mpr ⟨mem_univ _, by omega⟩)
  intro w hw
  unfold hit at hw
  constructor
  · by_cases e : w = r+1
    · exact mem_insert.mpr (Or.inl e)
    have hs := advance r w e
    exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _,by omega⟩))
  exact fun h => (Nat.lt_irrefl _ (hw ▸ (mem_filter.mp h).2))

open scoped Fin.CommRing in
lemma no_cycle_term [NeZero n] (x : Point n) (τ : Order n) (w : I n) (hx : (full x).Nonempty)
    (hl : (invited (cyclicPriorities n) x (τ w)).card < k)
    (hm : ∀ v, x v ≠ n → hit (cyclicPriorities n) x v (τ v))
    (hb : ∀ v, x v = n → k < (invited (cyclicPriorities n) x (τ v)).card)
    (hle : ∀ v, x v ≤ n) : False := by
  let A := invited (cyclicPriorities n) x
  have next (r : I n) (hr : (A r).card < k) : (A (r+1)).card < k := by
    obtain ⟨sub,mark⟩ := around x r
    have hle' := (card_insert_le (r+1) (A r)).trans (Nat.succ_le_of_lt hr)
    have he := (card_le_card sub).trans hle'
    obtain ⟨v,hv⟩ := τ.surjective (r+1)
    have hne : x v ≠ n := by
      intro eq
      have h := hb v eq
      rw [hv] at h
      exact h.not_ge he
    have hm' := hm v hne
    rw [hv] at hm'
    obtain ⟨hi,ho⟩ := mark v hm'
    exact (card_lt_card ⟨sub,fun rev => ho (rev hi)⟩).trans_le hle'
  have all (t : ℕ) : (A (τ w + (t : Fin n))).card < k := by
    induction t with
    | zero => simpa [A] using hl
    | succ t ih => rw [Nat.cast_succ,← add_assoc]; exact next _ ih
  obtain ⟨v,hv⟩ := hx
  have high := hb v (le_antisymm (hle v) (mem_filter.mp hv).2)
  have low := all (τ v - τ w).val
  rw [Fin.cast_val_eq_self,add_sub_cancel] at low
  exact high.not_ge low.le

theorem cyclic_zero [NeZero n] (hk : 0 < k) (hf : (full x).Nonempty) (p : I n) :
    volume (G (cyclicPriorities n) k) (H (cyclicPriorities n) k) p x σ = 0 := by
  let C := cyclicPriorities n
  by_cases hb : k ≤ (full x).card
  · exact many C hk hb σ p
  by_cases hx : ∀ w, x w ≤ n
  · apply sum_eq_zero
    intro w _
    apply sum_eq_zero
    intro τ _
    by_contra he
    obtain ⟨hl,hm,ht⟩ := support C σ (w:=w) (p:=p) (k:=k) ⟨hx,hf,lt_of_not_ge hb⟩ τ he
    exact no_cycle_term x τ w hf hl hm ht hx
  push Not at hx
  obtain ⟨u,hu⟩ := hx
  exact outside C (lt_of_not_ge hb) hu σ p

end
end KnuthMax.Shell

end ShellStepSource

section ShellComparisonSource

/- Comparison of the inner boundaries by summation over the outer layer. -/
open Finset Matrix Function KnuthStableMarriage
namespace KnuthMax.Shell
noncomputable section
variable {n : ℕ}

variable (Q : Priorities n) (k : ℕ) (p : I n) [NeZero n]

def B (Q : Priorities n) (k : ℕ) (p : I n) (R : ℕ) := total (G Q k) (H Q k) p R

omit [NeZero n] in
lemma shell_full {x : Point n} (hx : x ∉ box n n) : (full x).Nonempty := by
  rw [box_mem] at hx
  push Not at hx
  obtain ⟨v,hv⟩ := hx
  exact ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩

lemma side (hn : 2 ≤ n) (σ : Order n) (x : Point n)
    (hx : x ∈ cap (n+2) (last σ) \ cap n (last σ)) :
    face (G Q k) (H Q k) p x σ = 0 := by
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hx
  have he := (cap_mem.mp h1).2
  have hf := shell_full (x:=x) (fun hh => h2 (mem_filter.mpr ⟨hh,he⟩))
  have ex : ∃ q : I n, q ≠ last σ := by
    by_contra! h
    have ha := h ⟨0,by omega⟩
    have hb := h ⟨1,by omega⟩
    have := congrArg Fin.val (ha.trans hb.symm)
    exact Nat.zero_ne_one this
  obtain ⟨q,hq⟩ := ex
  apply face_empty _ _ _ _ _ (fun t _ => normalized Q k hf σ t) q hq
  intro t ht i
  have hz : pt x σ t (last σ) = 0 := by
    simp [pt,he,last_val,show ¬n-1 < t by omega]
  apply share_out (flagged Q _ i)
  unfold offers
  split <;> simp [invited,hz]

lemma outer_same (R : Priorities n) : B Q k p (n+2) = B R k p (n+2) := by
  apply sum_congr rfl
  intro σ _
  apply sum_congr rfl
  intro x _
  have h (t : ℕ) : ∃ w, n+1 < pt (update x (last σ) (n+2)) σ t w := by
    refine ⟨last σ,?_⟩
    have hl := (pt_le (update x (last σ) (n+2)) σ t (last σ)).1
    rw [update_self] at hl
    omega
  apply face_congr
  · intro t _; funext i; simp only [G,offers,ite_eq_left (h t)]
  · intro t _; funext i; simp only [H,offers,ite_eq_left (h t)]

lemma compare (hn : 2 ≤ n) (hk : 0 < k) :
    B (cyclicPriorities n) k p n ≤ B Q k p n := by
  let C := cyclicPriorities n
  have eq (R : Priorities n) : ∑ x ∈ box n (n+2) \ box n n, ∑ σ, volume (G R k) (H R k) p x σ =
      B R k p (n+2) - B R k p n := layer _ _ _ (by omega) (side R k p hn)
  have hc : B C k p (n+2) - B C k p n = 0 := by
    rw [← eq C]
    exact sum_eq_zero fun x hx => sum_eq_zero fun σ _ =>
      cyclic_zero σ hk (shell_full (mem_sdiff.mp hx).2) p
  have hq : B Q k p (n+2) - B Q k p n ≤ 0 := by
    rw [← eq Q]
    exact sum_nonpos fun x hx => sum_nonpos fun σ _ =>
      shell_nonpos Q σ hk (shell_full (mem_sdiff.mp hx).2) p
  rw [outer_same Q k p C] at hq
  exact (sub_eq_zero.mp hc).symm.le.trans (sub_nonpos.mp hq)

end
end KnuthMax.Shell

end ShellComparisonSource

section ShellInnerSource

/- Relate the inner face of the grid to the rooted assignment formula. -/
open Finset Matrix Function KnuthStableMarriage
namespace KnuthMax.Shell
noncomputable section
variable {n : ℕ}

open Chain KnuthResponse

lemma minor (M : Matrix (I n) (I n) ℝ) (i : I n) (h : M i = unit i) :
    M.det = (M.submatrix (@Subtype.val _ (fun j => j ≠ i)) (@Subtype.val _ (fun j => j ≠ i))).det := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    let e : Fin m ≃ Other i := Equiv.ofBijective (fun j => ⟨i.succAbove j, i.succAbove_ne j⟩)
      ⟨fun _ _ hh => Fin.succAbove_right_injective (congrArg Subtype.val hh),by
        intro j
        obtain ⟨b,hb⟩ := Fin.exists_succAbove_eq j.property
        exact ⟨b,Subtype.ext hb⟩⟩
    rw [det_succ_row _ i, sum_eq_single i]
    · rw [h,unit,Pi.single_eq_same,pow_add,← mul_pow]
      norm_num
      exact (det_submatrix_equiv_self e (M.submatrix (fun j : Other i => j.val) (fun j : Other i => j.val)))
    · intro j _ hj; simp [h,unit,hj]
    · simp

lemma fixed_det (M : Matrix (I n) (I n) ℝ) (i : I n) (μ : Order n) :
    D (μ i) (μ i) M =
    (Matrix.of (fun j v : Other i => M (μ j) (μ v))).det := by
  unfold D
  rw [← det_submatrix_equiv_self μ,minor _ i]
  · congr 1
    ext j v
    have hn : μ j ≠ μ i := μ.injective.ne j.property
    simp only [submatrix_apply,updateRow_ne hn,Matrix.of_apply]
  · funext j; simp [unit,Pi.single_apply]

lemma row_formula {α : Type} [Fintype α] [DecidableEq α] (x y : α) (s : Finset α) :
    KnuthResponse.row x s y = (if y = x then (s.card:ℝ)+1 else 0) - (if y ∈ s then 1 else 0) := by
  simp only [KnuthResponse.row,Pi.add_apply,Finset.sum_apply,Pi.sub_apply,Pi.single_apply,sum_sub_distrib, sum_ite_eq]
  rw [sum_const,nsmul_eq_mul]
  split_ifs <;> ring

variable (Q : Priorities n) (μ : Order n) (i : I n)

lemma entry (j v : Other i) :
    uniform (pool Q μ i j) (μ v) - uniform (rest Q μ i j) (μ v) =
      (cost (links Q μ i j))⁻¹ * mat (links Q μ i) j v := by
  have hl : μ v ∈ rest Q μ i j ↔ v ∈ links Q μ i j := by
    rw [mem_rest]; simp [Possible,v.property,links]
  have hp : μ v ∈ pool Q μ i j ↔ v = j ∨ v ∈ links Q μ i j := by
    rw [pool,mem_insert,hl,Equiv.apply_eq_iff_eq,Subtype.val_inj]
  rw [uniform,uniform,card_pool,card_rest,mat,Matrix.of_apply,row_formula,cost,if_congr hp rfl rfl,
    if_congr hl rfl rfl]
  push_cast
  by_cases he : v = j
  · subst v
    simp only [no_diag,true_or,ite_true,ite_false,sub_zero]
    field_simp
  simp only [he,false_or,ite_false]
  split <;> field_simp <;> ring

lemma det_value (M : Matrix (I n) (I n) ℝ)
    (he : ∀ j v : Other i, M (μ j) (μ v) =
      uniform (pool Q μ i j) (μ v) - uniform (rest Q μ i j) (μ v)) :
    D (μ i) (μ i) M = value (links Q μ i) := by
  rw [fixed_det]
  simp_rw [he,entry]
  rw [det_mul_column _ (mat (links Q μ i)),value,prod_inv_distrib,div_eq_mul_inv,mul_comm]

def base (w : I n) : Point n :=
  fun v => if v = w then 0 else (Q v (μ.symm v)).val

def point (w : I n) : Point n := update (base Q μ w) w n

lemma in_cap (w : I n) : base Q μ w ∈ cap n w := by
  rw [cap_mem]
  exact ⟨fun v => by unfold base; split; exact w.pos; omega,by simp [base]⟩

lemma point_le (w v : I n) : point Q μ w v ≤ n := by
  by_cases h : v = w
  · subst v; simp [point]
  simp [point,base,h]

lemma mark (w v j : I n) : hit Q (point Q μ w) v j ↔ v ≠ w ∧ v = μ j := by
  by_cases h : v = w
  · subst v; simp only [hit,point,update_self,ne_eq,not_true_eq_false,false_and,iff_false]; omega
  simp only [hit,point,update_of_ne h,base,ite_false,h,ne_eq,not_false_eq_true,true_and]
  rw [← Fin.ext_iff,Equiv.apply_eq_iff_eq,μ.symm_apply_eq]

lemma inv_mem (a j : I n) :
    μ j ∈ invited Q (point Q μ (μ i)) a ↔ Possible Q μ i a j := by
  simp only [invited,mem_filter,mem_univ,true_and,Possible]
  by_cases h : j = i
  · subst j; simp [point]
  have he := μ.injective.ne h
  rw [point,update_of_ne he,base,ite_eq_right he,μ.symm_apply_apply,or_iff_right h]
  rfl

lemma inv_rest (j : Other i) :
    invited Q (point Q μ (μ i)) j = rest Q μ i j := by
  ext v
  obtain ⟨a,rfl⟩ := μ.surjective v
  rw [inv_mem,mem_rest]

lemma inv_size :
    (invited Q (point Q μ (μ i)) i).card = (opportunities Q μ i).card := by
  have he : invited Q (point Q μ (μ i)) i = (opportunities Q μ i).map μ.toEmbedding := by
    ext v
    obtain ⟨a,rfl⟩ := μ.surjective v
    rw [inv_mem]
    simp [opportunities]
  rw [he,card_map]

variable [NeZero n] (σ : Order n) (k : ℕ) (p : I n)

lemma before_last {x : Point n} (hx : x ∈ cap n (last σ)) {t : ℕ} (ht : t < n) (v : I n) :
    pt (update x (last σ) n) σ t v ≤ n := by
  by_cases e : v = last σ
  · subst v; simp [pt,last_val,show ¬n-1 < t by omega]
  have h := (pt_le (update x (last σ) n) σ t v).2
  rw [update_of_ne e] at h
  exact h.trans ((cap_mem.mp hx).1 v)

lemma inner_diff (hl : last σ = μ i) (j : Other i) :
    diff (G Q k) (point Q μ (μ i)) σ (μ j) j =
      uniform (pool Q μ i j) - uniform (rest Q μ i j) := by
  have hne : μ j ≠ μ i := μ.injective.ne j.property
  have hl' : μ j ≠ last σ := by rw [hl]; exact hne
  have hx := point_le Q μ (μ i)
  have hi (t : ℕ) (ht : t < n) :
      G Q k (pt (point Q μ (μ i)) σ t) j =
      uniform (offers Q (pt (point Q μ (μ i)) σ t) j) := by
    rw [pt_inv Q σ hx]
    apply inside
    rw [← hl]
    exact before_last σ (in_cap Q μ _) ht
  have he : offers Q (pt (point Q μ (μ i)) σ (σ (μ j)).val) j = rest Q μ i j := by
    rw [← inv_rest]
    apply stable Q σ hx
    intro a ha hm
    have e := ((mark Q μ _ _ _).mp hm).2
    rw [e] at ha; exact lt_irrefl _ ha
  have hitj := (mark Q μ _ _ _).mpr ⟨hne,rfl⟩
  unfold hit at hitj
  rw [diff,Pi.sub_apply,hi _ (notlast σ hl'),hi _ (σ (μ j)).isLt,inv_step Q σ hx,ite_eq_left hitj,he]
  rfl

lemma inner_D (hl : last σ = μ i) :
    D p (last σ) (rows (diff (G Q k) (point Q μ (μ i)) σ) μ.symm) = value (links Q μ i) := by
  have hf : (full (point Q μ (μ i))).Nonempty :=
    ⟨μ i,mem_filter.mpr ⟨mem_univ _,by simp [point]⟩⟩
  rw [hl,D_eq p (μ i) _ _ (fun w _ => sum_zero _ _ _
      (fun t _ => normalized Q k hf σ t) μ.symm w)]
  apply det_value
  intro j v
  simp only [rows,Matrix.of_apply,Equiv.symm_apply_apply,inner_diff Q μ i σ k hl j,Pi.sub_apply]

omit [NeZero n] in
lemma inner_weight :
    weight (H Q k) (point Q μ (μ i)) σ n i =
      (n:ℝ) * hinge k (opportunities Q μ i).card := by
  have h (t : ℕ) : offers Q (pt (point Q μ (μ i)) σ t) i = invited Q (point Q μ (μ i)) i := by
    apply stable Q σ (point_le Q μ _)
    intro a _ hm
    exact absurd ((mark Q μ _ _ _).mp hm).2 ((mark Q μ _ _ _).mp hm).1
  unfold weight
  rw [Finset.sum_apply]
  simp only [H,h,inv_size,sum_const,nsmul_eq_mul,card_erase_of_mem (by simp : n ∈ range (n+1)),card_range]
  simp

def term (x : Point n) : ℝ :=
    weight (H Q k) (update x (last σ) n) σ n (μ.symm (last σ)) *
    D p (last σ) (rows (diff (G Q k) (update x (last σ) n) σ) μ.symm)

lemma unmarked_zero {x : Point n} (hx : x ∈ cap n (last σ)) (hne : x ≠ base Q μ (last σ)) :
    term Q μ σ k p x = 0 := by
  have ex : ∃ w, w ≠ last σ ∧ x w ≠ (Q w (μ.symm w)).val := by
    by_contra! h
    apply hne
    funext w
    by_cases e : w = last σ
    · subst w; simp [base,(cap_mem.mp hx).2]
    exact (h w e).trans (by simp [base,e])
  obtain ⟨w,hw,hm⟩ := ex
  have hu (v : I n) : update x (last σ) n v ≤ n := by
    by_cases e : v = last σ
    · subst v; simp
    rw [update_of_ne e]; exact ((cap_mem.mp hx).1 v).le
  have hn : ¬hit Q (update x (last σ) n) w (μ.symm w) := by rw [hit,update_of_ne hw]; exact hm
  have he : update x (last σ) n w ≠ n := by rw [update_of_ne hw]; exact ((cap_mem.mp hx).1 w).ne
  apply mul_eq_zero_of_right
  apply det_eq_zero_of_row_eq_zero w
  intro j
  rw [updateRow_ne hw]
  exact congrFun (miss_G Q σ hu hn he k) j

lemma sum_term (hl : last σ = μ i) :
    ∑ x ∈ cap n (last σ), term Q μ σ k p x =
    (n:ℝ) * (value (links Q μ i) * hinge k (opportunities Q μ i).card) := by
  rw [sum_eq_single (base Q μ (last σ))]
  · unfold term
    have e : update (base Q μ (last σ)) (last σ) n = point Q μ (μ i) := by rw [hl]; rfl
    rw [e,inner_D Q μ i σ k p hl,hl,μ.symm_apply_apply,inner_weight]
    ring
  · exact fun x hx h => unmarked_zero Q μ σ k p hx h
  · exact fun h => (h (in_cap Q μ _)).elim

end
end KnuthMax.Shell

end ShellInnerSource

section KnuthMaximumSource

/- Two Knuth conjectures for every market size, stated with the upstream definitions. -/
open Finset Matrix Function KnuthStableMarriage
namespace KnuthMax.Shell
noncomputable section
variable {n : ℕ}

open Chain KnuthResponse
variable [NeZero n]

def countLast (w : I n) := ∑ σ : Order n, if last σ = w then (1:ℝ) else 0
def mult (n : ℕ) [NeZero n] := countLast (last (Equiv.refl (I n)))

lemma count_last (w : I n) : countLast w = mult n := by
  let b := last (Equiv.refl (I n))
  let s := Equiv.swap w b
  unfold mult
  change countLast w = countLast b
  apply Fintype.sum_equiv (Equiv.mulRight s)
  intro σ
  have he : last (σ * s) = s (last σ) := by
    unfold last
    rw [Equiv.Perm.mul_def]
    simp [s]
  change _ = if last (σ * s) = b then _ else _
  simp only [he,show s (last σ) = b ↔ last σ = w from
    (s.eq_symm_apply).symm.trans (by simp [s])]

lemma mult_pos (n : ℕ) [NeZero n] : 0 < mult n := by
  unfold mult countLast
  apply sum_pos'
  · intro σ _; split <;> simp
  exact ⟨Equiv.refl _,mem_univ _,by simp⟩

lemma sum_last (A : I n → ℝ) :
    ∑ σ : Order n, A (last σ) = mult n * ∑ w, A w := by
  calc
    _ = ∑ σ : Order n, ∑ w : I n, (if last σ = w then (1:ℝ) else 0) * A w := by
      simp [ite_mul]
    _ = _ := by
      rw [sum_comm,mul_sum]
      apply sum_congr rfl
      intro w _
      rw [← sum_mul]
      exact congrArg (fun t => t * A w) (count_last w)

def summand (Q : Priorities n) (k : ℕ) (μ : Order n) (i : I n) :=
  value (links Q μ i) * hinge k (opportunities Q μ i).card

lemma batch_face (Q : Priorities n) (k : ℕ) (p : I n) (σ : Order n) :
    ∑ x ∈ cap n (last σ), face (G Q k) (H Q k) p (update x (last σ) n) σ =
    ∑ μ : Order n, (n:ℝ) * summand Q k μ (μ.symm (last σ)) := by
  unfold face facet flux
  rw [sum_comm,← Equiv.sum_comp (Equiv.inv (Order n))]
  apply sum_congr rfl
  intro μ _
  exact sum_term Q μ _ σ k p (μ.apply_symm_apply _).symm

theorem inner (Q : Priorities n) (k : ℕ) (p : I n) :
    B Q k p n = (mult n * n) * (∑ i, ∑ μ : Order n, summand Q k μ i) := by
  unfold B total
  simp_rw [batch_face]
  rw [sum_comm,sum_comm (f:=fun i μ => summand Q k μ i),mul_sum]
  apply sum_congr rfl
  intro μ _
  rw [sum_last (fun w => (n:ℝ) * summand Q k μ (μ.symm w)),← mul_sum,Equiv.sum_comp μ.symm (summand Q k μ),
    mul_assoc]

theorem hinge_le (Q : Priorities n) (hn : 2 ≤ n) (k : ℕ) (hk : 0 < k) :
    menuHinge (cyclicPriorities n) k ≤ menuHinge Q k := by
  have h := compare Q k (⟨0,by omega⟩ : I n) hn hk
  rw [inner,inner] at h
  have hp : 0 < mult n * (n:ℝ) := mul_pos (mult_pos n) (by exact_mod_cast (show 0 < n by omega))
  rw [hinge_formula,hinge_formula]
  exact mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left h hp) (by positivity)

end
end KnuthMax.Shell

namespace KnuthMax
open KnuthStableMarriage

/-- The grid comparison supplies every remaining threshold at once. -/
lemma tail_all {n : ℕ} [NeZero n] (Q : Priorities n) : TailComparison Q := by
  intro k hk hkn
  exact Shell.hinge_le Q (by omega) k (by omega)

theorem maximum_proposals (n : ℕ) (hn : 1 ≤ n) (Q : Priorities n) :
    expectedProposals Q ≤ expectedProposals (cyclicPriorities n) :=
  have := NeZero.of_pos (show 0 < n from hn)
  maximum_of_tail Q (tail_all Q)

theorem cyclic_maximizers (n : ℕ) (hn : 3 ≤ n) (Q : Priorities n) :
    (∀ R : Priorities n, expectedProposals R ≤ expectedProposals Q) ↔ IsCyclic Q :=
  have := NeZero.of_pos (show 0 < n by omega)
  uniqueness_of_tail hn tail_all Q
end KnuthMax
end KnuthMaximumSource

end AimeKnuthMaxEq

namespace AimeKnuthMaxEq

namespace KnuthBridge
open Finset KnuthStableMarriage

def inlineStep {n : ℕ} (P Q : Fin n → Equiv.Perm (Fin n))
    (s : (Fin n → ℕ) × (Fin n → Option (Fin n))) :
    (Fin n → ℕ) × (Fin n → Option (Fin n)) :=
  match (List.finRange n).find? (fun a => decide (s.1 a < n ∧ ∀ b, s.2 b ≠ some a)) with
  | none => s
  | some a =>
    if h : s.1 a < n then
      let b := (P a).symm ⟨s.1 a,h⟩
      let keep := match s.2 b with
        | none => true
        | some r => decide (Q b a < Q b r)
      (Function.update s.1 a (s.1 a+1), if keep then Function.update s.2 b (some a) else s.2)
    else s

lemma inlineStep_eq {n : ℕ} (P Q : Fin n → Equiv.Perm (Fin n))
    (s : (Fin n → ℕ) × (Fin n → Option (Fin n))) :
    inlineStep P Q s =
      let p : StableMarriage.Profile n := ⟨P,Q⟩
      let r := StableMarriage.proposalStep p ⟨s.1,s.2⟩
      (r.next, r.held) := by
  unfold inlineStep StableMarriage.proposalStep
  cases h : (List.finRange n).find? (fun a => decide (s.1 a < n ∧ ∀ b, s.2 b ≠ some a)) with
  | none => rfl
  | some a =>
    dsimp only
    by_cases hlt : s.1 a < n
    · simp only [dite_eq_left hlt] <;> rfl
    · simp only [dite_eq_right hlt]

lemma inlineIter_eq {n : ℕ} (P Q : Fin n → Equiv.Perm (Fin n)) (k : ℕ) :
    (inlineStep P Q)^[k] ((fun _ => (0:ℕ)), (fun _ => (none : Option (Fin n)))) =
      let p : StableMarriage.Profile n := ⟨P,Q⟩
      let r := (StableMarriage.proposalStep p)^[k] ⟨fun _ => 0, fun _ => none⟩
      (r.next, r.held) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih]
    rw [inlineStep_eq]

lemma inline_count_eq {n : ℕ} (P Q : Fin n → Equiv.Perm (Fin n)) :
    (let step := inlineStep P Q
     let out := step^[n*n] ((fun _ => (0:ℕ)), (fun _ => (none : Option (Fin n))))
     ∑ a : Fin n, out.1 a) =
    StableMarriage.numProposals (⟨P,Q⟩ : StableMarriage.Profile n) := by
  dsimp only
  rw [inlineIter_eq P Q (n*n)]
  rfl

lemma expectedProposals_eq_inline {n : ℕ} (Q : Fin n → Equiv.Perm (Fin n)) :
    KnuthStableMarriage.expectedProposals Q =
      (let F := Fin n → Equiv.Perm (Fin n)
       let State := (Fin n → ℕ) × (Fin n → Option (Fin n))
       let mean := fun Q : F =>
         let count := fun P : F =>
           let step := fun s : State =>
             match (List.finRange n).find? (fun a => decide (s.1 a < n ∧ ∀ b, s.2 b ≠ some a)) with
             | none => s
             | some a =>
               if h : s.1 a < n then
                 let b := (P a).symm ⟨s.1 a,h⟩
                 let keep := match s.2 b with
                   | none => true
                   | some r => decide (Q b a < Q b r)
                 (Function.update s.1 a (s.1 a+1), if keep then Function.update s.2 b (some a) else s.2)
               else s
           let out := step^[n*n] ((fun _ => 0), (fun _ => none))
           ∑ a : Fin n, out.1 a
         (∑ P : F, (count P : ℝ)) / Fintype.card F
       mean Q) := by
  unfold KnuthStableMarriage.expectedProposals
  congr 1
  apply Finset.sum_congr rfl
  intro P _
  exact congrArg (fun k : ℕ => (k : ℝ)) (inline_count_eq P Q).symm

lemma expectedProposals_eq_unfolded {n : ℕ} (Q : Fin n → Equiv.Perm (Fin n)) :
    KnuthStableMarriage.expectedProposals Q =
      (∑ P : Fin n → Equiv.Perm (Fin n),
        ((↑(∑ a : Fin n,
            ((fun s : (Fin n → ℕ) × (Fin n → Option (Fin n)) =>
                match (List.finRange n).find? (fun a => decide (s.1 a < n ∧ ∀ b, s.2 b ≠ some a)) with
                | none => s
                | some a =>
                  if h : s.1 a < n then
                    (Function.update s.1 a (s.1 a + 1),
                      if
                        (match s.2 ((Equiv.symm (P a)) ⟨s.1 a, h⟩) with
                          | none => true
                          | some r =>
                            decide
                              ((Q ((Equiv.symm (P a)) ⟨s.1 a, h⟩)) a <
                                (Q ((Equiv.symm (P a)) ⟨s.1 a, h⟩)) r)) =
                          true then
                        Function.update s.2 ((Equiv.symm (P a)) ⟨s.1 a, h⟩) (some a)
                      else s.2)
                  else s)^[n * n]
            ((fun _ => (0:ℕ)), (fun _ => (none : Option (Fin n))))).1 a)) : ℝ)) /
        (Fintype.card (Fin n → Equiv.Perm (Fin n)) : ℝ) := by
  rw [expectedProposals_eq_inline (n := n) (Q := Q)]

end KnuthBridge

end AimeKnuthMaxEq
