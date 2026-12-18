import Mathlib
/- Reverse ordering and the one-layer pairing inequality are adapted from
the verified W13 (70cdbb15b), which also cites W07. The bound on the index count follows W10. We sum against the
increments of the two powers in G and use a bounded rational potential
for the converse estimate. -/
namespace WeightedPairs
open Finset

private lemma reverseOrder (I : Finset ℕ) (f : ℕ → ℝ) :
    ∃ σ : ℕ → ℕ, Set.BijOn σ I I ∧
      ∀ i ∈ I, ∀ j ∈ I, f i < f j → f (σ j) ≤ f (σ i) := by
  let e := (Fintype.equivFin ↥I).symm
  let a := fun i => f (e i).val
  let b := (Tuple.sort a).trans e
  let c := (Tuple.sortDesc a).trans e
  let p := b.symm.trans c
  let σ := fun i => if h : i ∈ I then (p ⟨i,h⟩).val else i
  have ev (i : ↥I) : σ i.val = (p i).val := dite_eq_left i.property
  refine ⟨σ, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i hi
    rw [ev ⟨i,hi⟩]
    exact (p _).property
  · intro i hi j hj eq
    rw [ev ⟨i,hi⟩, ev ⟨j,hj⟩] at eq
    exact congrArg Subtype.val (p.injective (Subtype.ext eq))
  · intro i hi
    let x : ↥I := ⟨i,hi⟩
    exact ⟨(p.symm x).val, (p.symm x).property, (ev _).trans
      (congrArg Subtype.val (p.apply_symm_apply x))⟩
  · intro i hi j hj h
    rw [ev ⟨i,hi⟩, ev ⟨j,hj⟩]
    apply Tuple.antitone_sortDesc a
    by_contra! he
    have hh : f (b (b.symm ⟨j,hj⟩)).val ≤ f (b (b.symm ⟨i,hi⟩)).val :=
      Tuple.monotone_sort a he.le
    rw [b.apply_symm_apply, b.apply_symm_apply] at hh
    exact h.not_ge hh

private lemma reindex {I : Finset ℕ} {σ : ℕ → ℕ} (hs : Set.BijOn σ I I) (f : ℕ → ℝ) :
    ∑ i ∈ I, f (σ i) = ∑ i ∈ I, f i :=
  sum_nbij σ (fun _ hi => hs.mapsTo hi) hs.injOn hs.surjOn (fun _ _ => rfl)

private noncomputable def up (x u : ℝ) := max (x-u) 0

private lemma jump (x u v t : ℝ) (hu : 0 ≤ u) (hut : u ≤ t) (htv : t < v)
    (h : u < |x| → v ≤ |x|) :
    up x u - up x v = if t < x then v-u else 0 := by
  unfold up
  by_cases hx : u < x
  · have e := h (hx.trans_le (le_abs_self _))
    rw [abs_of_pos (hu.trans_lt hx)] at e
    rw [ite_eq_left (htv.trans_le e), max_eq_left (by linarith), max_eq_left (by linarith)]
    ring
  rw [ite_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith), sub_self]

private noncomputable def gap (f : ℕ → ℝ) (σ : ℕ → ℕ) (i : ℕ) (u : ℝ) :=
  up (f i) u - up (-f (σ i)) u

private lemma oneSign (I : Finset ℕ) (g : ℕ → ℝ)
    (h : ∀ i ∈ I, ∀ j ∈ I, 0 < g i → g j < 0 → False) :
    ∑ i ∈ I, |g i| = |∑ i ∈ I, g i| := by
  by_cases hp : ∃ i ∈ I, 0 < g i
  · obtain ⟨i,hi,hi'⟩ := hp
    have hn : ∀ j ∈ I, 0 ≤ g j := fun j hj => le_of_not_gt (h i hi j hj hi')
    rw [abs_of_nonneg (sum_nonneg hn)]
    exact sum_congr rfl fun j hj => abs_of_nonneg (hn _ hj)
  push Not at hp
  rw [abs_of_nonpos (sum_nonpos hp), ← sum_neg_distrib]
  exact sum_congr rfl fun j hj => abs_of_nonpos (hp _ hj)

private lemma layerStep (I : Finset ℕ) (f : ℕ → ℝ) (σ : ℕ → ℕ) (hs : Set.BijOn σ (I : Set ℕ) I)
    (hr : ∀ i ∈ I, ∀ j ∈ I, f i < f j → f (σ j) ≤ f (σ i))
    (u v t : ℝ) (hu : 0 ≤ u) (hut : u ≤ t) (htv : t < v)
    (h : ∀ i ∈ I, u < |f i| → v ≤ |f i|) :
    (∑ i ∈ I, |gap f σ i u|) - (∑ i ∈ I, |gap f σ i v|) ≤
    |(((I.filter fun i => t < f i).card:ℝ) - ((I.filter fun i => f i < -t).card:ℝ)) * (v-u)| := by
  let g := fun i => (if t < f i then v-u else 0) - (if f (σ i) < -t then v-u else 0)
  have key : ∀ i ∈ I, gap f σ i u - gap f σ i v = g i := by
    intro i hi
    unfold gap g
    rw [sub_sub_sub_comm, jump (f i) u v t hu hut htv (h i hi),
      jump (-f (σ i)) u v t hu hut htv (by rw [abs_neg]; exact h _ (hs.mapsTo hi))]
    split_ifs <;> first | rfl | linarith
  have same : ∀ i ∈ I, ∀ j ∈ I, 0 < g i → g j < 0 → False := by
    intro i hi j hj hi' hj'
    have a : t < f i ∧ ¬ f (σ i) < -t := by
      unfold g at hi'
      split_ifs at hi' <;> first | exact ⟨by assumption, by assumption⟩ | linarith
    have b : ¬ t < f j ∧ f (σ j) < -t := by
      unfold g at hj'
      split_ifs at hj' <;> first | exact ⟨by assumption, by assumption⟩ | linarith
    exact a.2 (lt_of_le_of_lt (hr j hj i hi ((le_of_not_gt b.1).trans_lt a.1)) b.2)
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ I, |g i| := by
      apply sum_le_sum
      intro i hi
      rw [← key i hi]
      exact abs_sub_abs_le_abs_sub _ _
    _ = _ := by
      rw [oneSign I g same]
      unfold g
      rw [sum_sub_distrib, reindex hs (fun i => if f i < -t then v-u else 0),
        ← sum_filter, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, sub_mul]

-- The finite threshold induction and the analytic estimates below are adapted
-- from sputnikl957, TriangleLogSaving.W07 (f7aebd4), under Apache 2.0.
-- Here the potential sums unsigned discrepancies after reversing the ranks.
private lemma signedUnit (p q : ℕ) (h : |(p:ℝ)-q| < 1) : (p:ℝ)-q = 0 := by
  obtain ⟨hm, hp⟩ := abs_lt.mp h
  have h₁ : (p:ℝ) < (q:ℝ)+1 := by linarith
  have h₂ : (q:ℝ) < (p:ℝ)+1 := by linarith
  have he : p = q := le_antisymm
    (Nat.le_of_lt_succ (by exact_mod_cast h₁))
    (Nat.le_of_lt_succ (by exact_mod_cast h₂))
  rw [he, sub_self]

noncomputable section
def sgn (x : ℝ) := if x < 0 then (-1:ℝ) else 1
def J (I : Finset ℕ) (f : ℕ → ℝ) (u : ℝ) :=
  ((I.filter fun i => u < f i).card:ℝ) - ((I.filter fun i => f i < -u).card:ℝ)
def G (L u t : ℝ) :=
  max 0 (t * Real.sqrt t - u * Real.sqrt u) +
  max 0 (t^2 * Real.sqrt t - u^2 * Real.sqrt u) / L^2
def E (I : Finset ℕ) (f : ℕ → ℝ) (L u : ℝ) :=
  ∑ i ∈ I, ∑ j ∈ I, sgn (f i) * sgn (f j) * G L u (min |f i| |f j|)
def P (L s : ℝ) := L*s/(L+s)

lemma gone {t u : ℝ} (ht : 0 ≤ t) (h : t ≤ u) (L : ℝ) : G L u t = 0 := by
  have h1 := mul_le_mul h (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg _) (ht.trans h)
  have h2 := mul_le_mul (pow_le_pow_left₀ ht h 2) (Real.sqrt_le_sqrt h)
    (Real.sqrt_nonneg _) (sq_nonneg _)
  simp [G,max_eq_left (sub_nonpos.mpr h1),max_eq_left (sub_nonpos.mpr h2)]

lemma expandG {t u : ℝ} (hu : 0 ≤ u) (h : u ≤ t) (L : ℝ) :
    G L u t = t*Real.sqrt t-u*Real.sqrt u +
      (t^2*Real.sqrt t-u^2*Real.sqrt u)/L^2 := by
  have h1 := mul_le_mul h (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg _) (hu.trans h)
  have h2 := mul_le_mul (pow_le_pow_left₀ hu h 2) (Real.sqrt_le_sqrt h)
    (Real.sqrt_nonneg _) (sq_nonneg _)
  rw [G,max_eq_right (sub_nonneg.mpr h1),max_eq_right (sub_nonneg.mpr h2)]

lemma stepE (I : Finset ℕ) (f : ℕ → ℝ) (L u v t : ℝ)
    (hu : 0 ≤ u) (hut : u ≤ t) (htv : t < v)
    (h : ∀ i ∈ I, u < |f i| → v ≤ |f i|) :
    E I f L u - E I f L v = (J I f t)^2 * G L u v := by
  let g := fun i => (if t < f i then (1:ℝ) else 0) - (if f i < -t then 1 else 0)
  have eq : J I f t = ∑ i ∈ I, g i := by
    unfold J g
    rw [sum_sub_distrib, ← sum_filter, ← sum_filter]
    simp
  have pos : 0 ≤ t := hu.trans hut
  have gp (i) (hi : i ∈ I) : g i = if u < |f i| then sgn (f i) else 0 := by
    have hi' := h i hi
    unfold g sgn
    rw [abs_eq_max_neg]
    rw [abs_eq_max_neg] at hi'
    simp only [lt_max_iff,max_le_iff,le_max_iff] at *
    split_ifs <;> grind
  rw [eq,sq, sum_mul_sum, sum_mul,E,E,← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_sub_distrib,sum_mul]
  refine sum_congr rfl fun j hj => ?_
  rw [gp i hi,gp j hj]
  let z := min |f i| |f j|
  have hz : 0 ≤ z := le_min (abs_nonneg _) (abs_nonneg _)
  have uv := hut.trans htv.le
  by_cases e : u < z
  · obtain ⟨a,b⟩ := lt_min_iff.mp e
    have vz : v ≤ z := le_min (h i hi a) (h j hj b)
    rw [if_pos a,if_pos b,expandG hu e.le,expandG (hu.trans uv) vz,expandG hu uv]
    ring
  · have zu : z ≤ u := le_of_not_gt e
    rw [gone hz zu, gone hz (zu.trans uv)]
    simp only [z,lt_min_iff] at e
    split_ifs <;> simp_all

lemma finishE (I : Finset ℕ) (f : ℕ → ℝ) (L u : ℝ)
    (he : ∀ i ∈ I, |f i| ≤ u) : E I f L u = 0 := by
  apply sum_eq_zero
  intro i hi
  apply sum_eq_zero
  intro j hj
  rw [gone (le_min (abs_nonneg _) (abs_nonneg _)) ((min_le_left _ _).trans (he i hi)),mul_zero]

lemma sweep (I : Finset ℕ) (f : ℕ → ℝ) (L : ℝ) (H : ℝ → ℝ)
    (last : ∀ u, L ≤ u → (∀ i ∈ I, |f i| ≤ u) → H u ≤ 0)
    (step : ∀ u v, L ≤ u → u < v → (∀ i ∈ I, u < |f i| → v ≤ |f i|) → H u ≤ H v) :
    H L ≤ 0 := by
  let T := fun u : ℝ => I.filter fun i => u < |f i|
  suffices ∀ k : ℕ, ∀ u, L ≤ u → (T u).card = k → H u ≤ 0 from this _ L le_rfl rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro u hu hku
    by_cases ne : (T u).Nonempty
    · obtain ⟨i,hi,hmin⟩ := (T u).exists_min_image (fun j => |f j|) ne
      let v := |f i|
      have uv : u < v := (mem_filter.mp hi).2
      have hv : ∀ j ∈ I, u < |f j| → v ≤ |f j| :=
        fun j hj hj' => hmin j (mem_filter.mpr ⟨hj,hj'⟩)
      have hlt : (T v).card < k := by
        rw [← hku]
        apply card_lt_card
        constructor
        · intro j hj
          obtain ⟨hj₁,hj₂⟩ := mem_filter.mp hj
          exact mem_filter.mpr ⟨hj₁,uv.trans hj₂⟩
        · intro hs
          exact (lt_irrefl v) (mem_filter.mp (hs hi)).2
      exact (step _ _ hu uv hv).trans (ih _ hlt v (hu.trans uv.le) rfl)
    · exact last u hu (fun i hi => le_of_not_gt fun e => ne ⟨i,mem_filter.mpr ⟨hi,e⟩⟩)

lemma growth (L u v : ℝ) (hu : 0 ≤ u) (hv : u ≤ v) :
    let b := Real.sqrt v
    let a := Real.sqrt u
    (b^2+b^4/L^2)*(b-a) ≤ G L u v ∧
      G L u v ≤ (3*b^2+5*b^4/L^2)*(b-a) := by
  let b := Real.sqrt v
  let a := Real.sqrt u
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have ab : a ≤ b := Real.sqrt_le_sqrt hv
  have g : G L u v = (b^2+b*a+a^2 +
      (b^4+b^3*a+b^2*a^2+b*a^3+a^4)/L^2)*(b-a) := by
    rw [expandG hu hv]
    change v*b-u*a+(v^2*b-u^2*a)/L^2 = _
    have va : v = b^2 := (Real.sq_sqrt (hu.trans hv)).symm
    have ua : u = a^2 := (Real.sq_sqrt hu).symm
    rw [va,ua]
    ring
  rw [g]
  constructor
  · apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr ab)
    exact add_le_add (by change b^2 ≤ _; nlinarith)
      (div_le_div_of_nonneg_right (by change b^4 ≤ _; linarith [show 0 ≤ b^3*a by positivity,show 0 ≤ b^2*a^2 by positivity,show 0 ≤ b*a^3 by positivity,show 0 ≤ a^4 by positivity]) (sq_nonneg _))
  · apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr ab)
    apply add_le_add
    · change _ ≤ 3*b^2
      nlinarith
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    calc
      _ ≤ b^4+b^3*b+b^2*b^2+b*b^3+b^4 := by gcongr
      _ = 5*b^4 := by ring

lemma upper (I : Finset ℕ) (f : ℕ → ℝ) (L A : ℝ) (hl : 2 ≤ L) (ha : 0 < A)
    (ht : ∀ u, L ≤ u → Real.sqrt u * |J I f u| ≤ A*L) :
    E I f L L ≤ (2*A^2*(3+20*A^2)*2*A)*L^3 := by
  have lp : 0 < L := by linarith
  let R := 2*A*L
  let B := 2*A^2*L^2*(3+20*A^2)
  have bp : 0 < B := by unfold B; positivity
  let H := fun u => E I f L u - B*max (R-Real.sqrt u) 0
  have z : H L ≤ 0 := by
    apply sweep I f L H
    · intro u _ h
      unfold H
      rw [finishE I f L u h]
      exact sub_nonpos.mpr (mul_nonneg bp.le (le_max_right _ _))
    intro u v hu uv hv
    let t := (u+v)/2
    have hut : u ≤ t := by unfold t; linarith
    have htv : t < v := by unfold t; linarith
    have hu0 := lp.le.trans hu
    have h0 := hu0.trans hut
    have st := stepE I f L u v t hu0 hut htv hv
    by_cases he : J I f t = 0
    · rw [he,zero_pow (by decide : 2 ≠ 0),zero_mul] at st
      unfold H
      rw [sub_eq_zero.mp st]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left
        (max_le_max (sub_le_sub_left (Real.sqrt_le_sqrt uv.le) _) le_rfl) bp.le) _
    have hj : 1 ≤ |J I f t| := le_of_not_gt (fun hh => he (signedUnit _ _ hh))
    let b := Real.sqrt v
    let a := Real.sqrt u
    have hb : 0 ≤ b := Real.sqrt_nonneg _
    have ab : a ≤ b := Real.sqrt_le_sqrt uv.le
    have bb : b^2 = v := Real.sq_sqrt (hu0.trans uv.le)
    have hsq := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
      (ht t (hu.trans hut)) 2
    rw [mul_pow,Real.sq_sqrt h0,sq_abs] at hsq
    have p : (J I f t)^2*b^2 ≤ 2*A^2*L^2 := by
      rw [bb]
      have h : v ≤ 2*t := by unfold t; linarith
      linarith only [hsq,mul_le_mul_of_nonneg_left h (sq_nonneg (J I f t))]
    have b2 : b^2 ≤ 2*A^2*L^2 := le_trans (le_mul_of_one_le_left (sq_nonneg b)
      (by nlinarith [sq_abs (J I f t)] : 1 ≤ J I f t ^ 2)) p
    have br : b ≤ R := by unfold R; apply le_of_sq_le_sq _ (by positivity); nlinarith only [b2,show 0 ≤ A^2*L^2 by positivity]
    have q : (J I f t)^2*(3*b^2+5*b^4/L^2) ≤ B := by
      have e : (J I f t)^2*(3*b^2+5*b^4/L^2) =
          ((J I f t)^2*b^2)*(3+5*(b^2/L^2)) := by ring
      rw [e]
      unfold B
      apply mul_le_mul p _ (by positivity) (by positivity)
      have h : b^2/L^2 ≤ 2*A^2 := (div_le_iff₀ (by positivity)).mpr b2
      linarith [sq_nonneg A]
    have g := (mul_le_mul_of_nonneg_left (growth L u v hu0 uv.le).2
      (sq_nonneg (J I f t))).trans (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right q (sub_nonneg.mpr ab) :
        J I f t ^ 2 * ((3*b^2+5*b^4/L^2)*(b-a)) ≤ B*(b-a))
    change E I f L u - B*max (R-a) 0 ≤ E I f L v - B*max (R-b) 0
    rw [max_eq_left (sub_nonneg.mpr br),max_eq_left (sub_nonneg.mpr (ab.trans br))]
    linarith only [st,g]
  have hr : 0 < R := by unfold R; positivity
  exact ((sub_nonpos.mp z).trans (mul_le_mul_of_nonneg_left
    (max_le (sub_le_self _ (Real.sqrt_nonneg _)) hr.le) bp.le)).trans_eq (by unfold B R; ring)


lemma young (L u v j : ℝ) (lp : 0 < L) (hu : 0 ≤ u) (uv : u ≤ v) :
    L*|j*(v-u)| ≤ j^2*G L u v + 2*L^2*(P L (Real.sqrt v)-P L (Real.sqrt u)) := by
  let a := Real.sqrt u
  let b := Real.sqrt v
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have ab : a ≤ b := Real.sqrt_le_sqrt uv
  have p : 0 < L+a := by positivity
  have q : 0 < L+b := by positivity
  have dp : L^2/(L+b)^2*(b-a) ≤ P L b - P L a := by
    calc
      _ ≤ L^2/((L+b)*(L+a))*(b-a) := by
        apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr ab)
        apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        rw [sq]
        gcongr
      _ = _ := by unfold P; field_simp; ring
  have scalar : 2*L*|j| *b ≤ j^2*(b^2+b^4/L^2)+2*L^2*(L^2/(L+b)^2) := by
    have hsq := sq_nonneg (|j| *b*(L+b) - 2*L^3/(L+b))
    have h : 2*L*|j| *b ≤ j^2*b^2*(L+b)^2/(2*L^2)+2*L^2*(L^2/(L+b)^2) := by
      rw [← sq_abs j]
      field_simp at hsq ⊢
      linarith only [hsq]
    refine h.trans (add_le_add ?_ le_rfl)
    rw [div_le_iff₀ (by positivity)]
    field_simp
    nlinarith only [mul_nonneg (sq_nonneg j) (mul_nonneg (sq_nonneg b) (sq_nonneg (L-b)))]
  have e : v-u = (b+a)*(b-a) := by
    nlinarith only [show b^2=v from Real.sq_sqrt (hu.trans uv),show a^2=u from Real.sq_sqrt hu]
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr uv),e]
  have g := mul_le_mul_of_nonneg_left (growth L u v hu uv).1 (sq_nonneg j)
  have d := mul_le_mul_of_nonneg_left dp (show 0 ≤ 2*L^2 by positivity)
  change j^2*((b^2+b^4/L^2)*(b-a)) ≤ j^2*G L u v at g
  change _ ≤ j^2*G L u v + 2*L^2*(P L b - P L a)
  linarith only [g,d,mul_le_mul_of_nonneg_right scalar (sub_nonneg.mpr ab),
    mul_nonneg (show 0 ≤ L*|j| by positivity) (sq_nonneg (b-a))]

lemma pairing (I : Finset ℕ) (f : ℕ → ℝ) (L A : ℝ) (hl : 2 ≤ L)
    (hc : (I.card:ℝ) ≤ 2*L) (he : E I f L L ≤ A*L^3) :
    ∃ σ : ℕ → ℕ, Set.BijOn σ (I : Set ℕ) I ∧
      (∑ i ∈ I, |f i + f (σ i)|) ≤ (8+2*A)*L^2 := by
  obtain ⟨σ,hs,hr⟩ := reverseOrder I f
  refine ⟨σ,hs,?_⟩
  let g := fun i => -f i
  have hr' : ∀ i ∈ I, ∀ j ∈ I, g i < g j → g (σ j) ≤ g (σ i) := by
    intro i hi j hj hij
    exact neg_le_neg (hr j hj i hi (neg_lt_neg_iff.mp hij))
  have lp : 0 < L := by linarith
  let F := fun (a : ℕ → ℝ) (u : ℝ) => ∑ i ∈ I, |gap a σ i u|
  let H := fun u => L*(F f u+F g u) - 2*E I f L u - 4*L^2*(L-P L (Real.sqrt u))
  have z : H L ≤ 0 := by
    apply sweep I f L H
    · intro u hu h
      have empty (a : ℕ → ℝ) (e : ∀ i ∈ I, |a i| ≤ u) : F a u = 0 := by
        apply sum_eq_zero
        intro i hi
        unfold gap up
        rw [max_eq_right (sub_nonpos.mpr (abs_le.mp (e i hi)).2),
          max_eq_right (show -a (σ i)-u ≤ 0 by linarith [(abs_le.mp (e (σ i) (hs.mapsTo hi))).1]),
          sub_self,abs_zero]
      have pp : P L (Real.sqrt u) ≤ L := by
        unfold P
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      unfold H
      rw [empty f h,empty g (by simpa [g] using h),finishE I f L u h]
      linarith only [mul_nonneg (sq_nonneg L) (sub_nonneg.mpr pp)]
    intro u v hu uv hv
    have h0 := lp.le.trans hu
    have e := stepE I f L u v u h0 le_rfl uv hv
    have a : F f u - F f v ≤ |J I f u*(v-u)| :=
      layerStep I f σ hs hr u v u h0 le_rfl uv hv
    have b : F g u - F g v ≤ |J I g u*(v-u)| :=
      layerStep I g σ hs hr' u v u h0 le_rfl uv (by simpa [g] using hv)
    have eq : (I.filter fun i => u < g i) = (I.filter fun i => f i < -u) := by
      ext i
      simp only [mem_filter,g]
      exact and_congr_right fun _ => by constructor <;> intro <;> linarith
    have eq' : (I.filter fun i => g i < -u) = (I.filter fun i => u < f i) := by
      ext i
      simp only [mem_filter,g,neg_lt_neg_iff]
    have jg : J I g u = -J I f u := by unfold J; rw [eq,eq']; ring
    rw [jg,neg_mul,abs_neg] at b
    unfold H
    linarith only [mul_le_mul_of_nonneg_left (add_le_add a b) lp.le, e,
      young L u v (J I f u) lp h0 uv.le]
  have h1 : (∑ i ∈ I, |gap f σ i L|) + (∑ i ∈ I, |gap g σ i L|) ≤ (2*A+4)*L^2 := by
    apply le_of_mul_le_mul_left _ lp
    unfold H F at z
    have p : 0 ≤ P L (Real.sqrt L) := by unfold P; positivity
    linarith only [z,he,mul_nonneg (sq_nonneg L) p]
  have cap (x : ℝ) : |x - (up x L - up (-x) L)| ≤ L := by
    rw [abs_le]
    simp only [up, max_def]
    split_ifs <;> constructor <;> linarith
  calc
    _ ≤ ∑ i ∈ I, (|gap f σ i L| + |gap g σ i L| + 2*L) := by
      refine sum_le_sum fun i _ => ?_
      have hh := abs_le.mp (cap (f i))
      have hh' := abs_le.mp (cap (f (σ i)))
      simp only [gap,g,neg_neg]
      rw [abs_le]
      constructor <;> linarith only [hh.1,hh.2,hh'.1,hh'.2,
        le_abs_self (up (f i) L - up (-f (σ i)) L), neg_le_abs (up (f i) L - up (-f (σ i)) L),
        le_abs_self (up (-f i) L - up (f (σ i)) L), neg_le_abs (up (-f i) L - up (f (σ i)) L)]
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul]
      linarith only [h1,mul_le_mul_of_nonneg_right hc (by linarith : 0 ≤ L)]
private noncomputable def mid (N : ℕ) (L : ℝ) := (range N).filter fun i =>
  4*2^i ≤ N ∧ L ≤ (2:ℝ)^i ∧ (2:ℝ)^i*L^2 ≤ N
private lemma logSize (N : ℕ) (hn : 16 ≤ N) :
    2 ≤ Real.log N ∧ ( (mid N (Real.log N)).card : ℝ) ≤ 2 * Real.log N := by
  have hlog := Real.log_le_log (by norm_num : (0:ℝ)<2^4) (show (2:ℝ)^4 ≤ N by norm_num; exact hn)
  rw [Real.log_pow] at hlog
  norm_num at hlog
  have low := Real.log_two_gt_d9
  refine ⟨by linarith, ?_⟩
  let k := Nat.log 2 N
  have ss : mid N (Real.log N) ⊆ range k := by
    intro i hi
    have hei := (mem_filter.mp hi).2.1
    rw [mem_range]
    apply Nat.succ_le_iff.mp
    exact Nat.le_log_of_pow_le (by decide) (by rw [pow_succ]; omega)
  have hk : (2:ℝ)^k ≤ N := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
  have ht := Real.log_le_log (by positivity) hk
  rw [Real.log_pow] at ht
  have hc := card_le_card ss
  rw [card_range] at hc
  have hr : ((mid N (Real.log N)).card : ℝ) ≤ k := by exact_mod_cast hc
  nlinarith [show (0:ℝ) ≤ k by positivity]


end
end WeightedPairs
open WeightedPairs Finset


theorem Conjectures.TriangleLogSaving.W15 : ((
  (
    RiemannHypothesis →
    let z : ℕ → ℝ := fun a => ArithmeticFunction.vonMangoldt a - 1
    let D := fun h x : ℕ => ∑ a ∈ Finset.Ioc (x-h) x, z a
    let M := fun h n : ℕ => ∑ x ∈ Finset.Ico 1 n, D h x * D h (n-x)
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 16 ≤ N →
    let L := Real.log N
    let I := (Finset.range N).filter fun i =>
      4*2^i ≤ N ∧ L ≤ (2:ℝ)^i ∧ (2:ℝ)^i*L^2 ≤ N
    let A := fun h n : ℕ => M h n / ((h:ℝ)*N)
    ∀ u : ℝ, L ≤ u →
     let pos := (I.filter fun i => u < A (2^i) N).card
     let neg := (I.filter fun i => A (2^i) N < -u).card
     Real.sqrt u * |(pos:ℝ)-(neg:ℝ)| ≤ C*L
  ) →
  (
    RiemannHypothesis →
    let z : ℕ → ℝ := fun a => ArithmeticFunction.vonMangoldt a - 1
    let D := fun h x : ℕ => ∑ a ∈ Finset.Ioc (x-h) x, z a
    let M := fun h n : ℕ => ∑ x ∈ Finset.Ico 1 n, D h x * D h (n-x)
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 16 ≤ N →
    let L := Real.log N
    let I := (Finset.range N).filter fun i =>
      4*2^i ≤ N ∧ L ≤ (2:ℝ)^i ∧ (2:ℝ)^i*L^2 ≤ N
    let A := fun h n : ℕ => M h n / ((h:ℝ)*N)
    let a := fun i : ℕ => A (2^i) N
    let sign := fun x : ℝ => if x < 0 then (-1:ℝ) else 1
    let G := fun t : ℝ =>
     max 0 (t * Real.sqrt t - L * Real.sqrt L) +
     max 0 (t^2 * Real.sqrt t - L^2 * Real.sqrt L) / L^2
    (∑ i ∈ I, ∑ j ∈ I, sign (a i) * sign (a j) * G (min |a i| |a j|)) ≤ C*L^3
  )
) ∧
(
  (
    RiemannHypothesis →
    let z : ℕ → ℝ := fun a => ArithmeticFunction.vonMangoldt a - 1
    let D := fun h x : ℕ => ∑ a ∈ Finset.Ioc (x-h) x, z a
    let M := fun h n : ℕ => ∑ x ∈ Finset.Ico 1 n, D h x * D h (n-x)
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 16 ≤ N →
    let L := Real.log N
    let I := (Finset.range N).filter fun i =>
      4*2^i ≤ N ∧ L ≤ (2:ℝ)^i ∧ (2:ℝ)^i*L^2 ≤ N
    let A := fun h n : ℕ => M h n / ((h:ℝ)*N)
    let a := fun i : ℕ => A (2^i) N
    let sign := fun x : ℝ => if x < 0 then (-1:ℝ) else 1
    let G := fun t : ℝ =>
     max 0 (t * Real.sqrt t - L * Real.sqrt L) +
     max 0 (t^2 * Real.sqrt t - L^2 * Real.sqrt L) / L^2
    (∑ i ∈ I, ∑ j ∈ I, sign (a i) * sign (a j) * G (min |a i| |a j|)) ≤ C*L^3
  ) →
  (
    RiemannHypothesis →
    let z : ℕ → ℝ := fun a => ArithmeticFunction.vonMangoldt a - 1
    let D := fun h x : ℕ => ∑ a ∈ Finset.Ioc (x-h) x, z a
    let M := fun h n : ℕ => ∑ x ∈ Finset.Ico 1 n, D h x * D h (n-x)
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 16 ≤ N →
    let L := Real.log N
    let I := (Finset.range N).filter fun i =>
      4*2^i ≤ N ∧ L ≤ (2:ℝ)^i ∧ (2:ℝ)^i*L^2 ≤ N
    let A := fun h n : ℕ => M h n / ((h:ℝ)*N)
    ∃ σ : ℕ → ℕ, Set.BijOn σ (↑I : Set ℕ) (↑I : Set ℕ) ∧
     (∑ i ∈ I, |A (2^i) N + A (2^(σ i)) N|) ≤ C*L^2
  )
)) := by
  constructor
  · intro hyp rh
    obtain ⟨B,hb,h⟩ := hyp rh
    refine ⟨2*B^2*(3+20*B^2)*2*B,by positivity,?_⟩
    intro N hN L I A
    exact upper I (fun i => A (2^i) N) L B (logSize N hN).1 hb (h N hN)
  · intro hyp rh
    obtain ⟨B,hb,h⟩ := hyp rh
    refine ⟨8+2*B,by positivity,?_⟩
    intro N hN L I A
    exact pairing I (fun i => A (2^i) N) L B (logSize N hN).1 (logSize N hN).2 (h N hN)
