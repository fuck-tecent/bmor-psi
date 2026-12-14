import Mathlib

noncomputable section
open Polynomial Finset Filter Topology
open scoped Classical
namespace TgfqtM
variable {K : Type} [Field K] [Fintype K] {P A : K[X]} {s t : Finset K[X]}
def q (K : Type) [Fintype K] : ℝ := Fintype.card K
lemma qp (K : Type) [Field K] [Fintype K] : 0 < q K := by unfold q; positivity

def mon (K : Type) [Field K] [Fintype K] (n : ℕ) : Finset K[X] :=
  univ.image fun f : Fin n → K => (X : K[X]) ^ n + ((degreeLTEquiv K n).symm f).val

lemma madd (ha : A.Monic) (n : ℕ) (hn : A.natDegree = n) (b : K[X]) :
    (A + b).Monic ∧ (A + b).natDegree = n ↔ b.degree < A.degree := by
  constructor
  · rintro ⟨hm, hd⟩
    have e : (A+b).degree = A.degree := by
      rw [degree_eq_natDegree hm.ne_zero, degree_eq_natDegree ha.ne_zero, hd, hn]
    have h := degree_sub_lt e hm.ne_zero (hm.trans ha.symm)
    rwa [e, add_sub_cancel_left] at h
  · intro h
    have m := ha.add_of_left h
    have e := degree_add_eq_left_of_degree_lt h
    rw [degree_eq_natDegree m.ne_zero, degree_eq_natDegree ha.ne_zero, hn] at e
    exact ⟨m, by simpa using e⟩

@[simp] lemma mem_mon {n : ℕ} : A ∈ mon K n ↔ A.Monic ∧ A.natDegree = n := by
  unfold mon
  rw [mem_image]
  constructor
  · rintro ⟨f, -, rfl⟩
    apply (madd (monic_X_pow n) n (natDegree_X_pow n) _).mpr
    rw [degree_X_pow]
    exact mem_degreeLT.mp (Subtype.property _)
  · intro h
    have b := (madd (monic_X_pow n) n (natDegree_X_pow n) (A - X^n)).mp (by simpa)
    rw [degree_X_pow] at b
    exact ⟨degreeLTEquiv K n ⟨_, mem_degreeLT.mpr b⟩, mem_univ _, by simp⟩

lemma moncard (K : Type) [Field K] [Fintype K] (n : ℕ) : ((mon K n).card : ℝ) = q K ^ n := by
  unfold mon
  rw [card_image_of_injective]
  · simp [Fintype.card_fun, q]
  · intro x y h
    exact (degreeLTEquiv K n).symm.injective (Subtype.ext (add_left_cancel h))

def Good (P : K[X]) := P.Monic ∧ Irreducible P
def Valid (s : Finset K[X]) := ∀ P ∈ s, Good P
def prodP (s : Finset K[X]) := ∏ P ∈ s, P
lemma Valid.sub (hs : Valid s) (ht : t ⊆ s) : Valid t := fun _ h => hs _ (ht h)
lemma Good.pos (hp : Good P) : 0 < P.natDegree := by
  by_contra! e
  exact hp.2.not_isUnit (hp.1.isUnit_iff.mpr (hp.1.natDegree_eq_zero.mp (by omega)))
lemma Good.eq (hp : Good P) (ha : Good A) (h : P ∣ A) : P = A :=
  eq_of_monic_of_associated hp.1 ha.1 ((hp.2.dvd_irreducible_iff_associated ha.2).mp h)
lemma Valid.mon (hs : Valid s) : (prodP s).Monic :=
  monic_prod_of_monic _ _ fun i hi => (hs i hi).1
lemma Valid.deg (hs : Valid s) : (prodP s).natDegree = ∑ P ∈ s, P.natDegree :=
  natDegree_prod_of_monic _ _ fun i hi => (hs i hi).1
lemma Valid.dvd (hs : Valid s) : prodP s ∣ A ↔ ∀ P ∈ s, P ∣ A := by
  refine ⟨fun h p hp => dvd_trans (dvd_prod_of_mem (fun x => x) hp) h, fun h => prod_dvd_of_coprime ?_ h⟩
  intro p hp r hr hne
  exact (hs p hp).2.coprime_iff_not_dvd.mpr fun he => hne ((hs p hp).eq (hs r hr) he)
lemma Valid.mem (hs : Valid s) (hp : Good P) : P ∣ prodP s ↔ P ∈ s := by
  constructor
  · intro hd
    by_contra hn
    have hc : IsCoprime P (prodP s) := IsCoprime.prod_right_iff.mpr fun i hi =>
      hp.2.coprime_iff_not_dvd.mpr fun h => hn ((hp.eq (hs i hi) h).symm ▸ hi)
    exact hp.2.coprime_iff_not_dvd.mp hc hd
  · exact fun h => dvd_prod_of_mem (fun x => x) h
lemma Valid.sq (hs : Valid s) : Squarefree (prodP s) := by
  induction s using Finset.induction_on with
  | empty => simp [prodP]
  | @insert p s hn ih =>
    have hp := hs p (mem_insert_self ..)
    have hv := hs.sub (subset_insert p s)
    rw [show prodP (insert p s) = p * prodP s by simp [prodP, hn], squarefree_mul_iff]
    exact ⟨(hp.2.coprime_iff_not_dvd.mpr (mt (hv.mem hp).mp hn)).isRelPrime, hp.2.squarefree, ih hv⟩

lemma represent (ha : A.Monic) (hsq : Squarefree A) : ∃ s, Valid s ∧ prodP s = A := by
  induction A using WellFounded.induction (measure (fun f : K[X] => f.natDegree)).wf with
  | h a ih =>
    by_cases hu : IsUnit a
    · exact ⟨∅, by simp [Valid], by simp [prodP, ha.eq_one_of_isUnit hu]⟩
    obtain ⟨p, hm, hir, b, rfl⟩ := exists_monic_irreducible_factor a hu
    have hp : Good p := ⟨hm, hir⟩
    have hb := hm.of_mul_monic_left ha
    obtain ⟨hc, -, hsqb⟩ := squarefree_mul_iff.mp hsq
    obtain ⟨s, hv, rfl⟩ := ih b (by change b.natDegree < (p*b).natDegree; rw [hm.natDegree_mul hb]; exact Nat.lt_add_of_pos_left hp.pos) hb hsqb
    have hn : p ∉ s := fun h => hir.not_isUnit (hc (dvd_refl _) ((hv.mem hp).mpr h))
    exact ⟨insert p s, by simpa [Valid, hp] using (show Good p ∧ Valid s from ⟨hp,hv⟩), by simp [prodP, hn]⟩

def avg (K : Type) [Field K] [Fintype K] (n : ℕ) (f : K[X] → ℝ) := (∑ a ∈ mon K n, f a) / q K ^ n
lemma avg_dvd (ha : A.Monic) (n : ℕ) (f : K[X] → ℝ) :
    avg K n (fun b => if A ∣ b then f b else 0) =
    if A.natDegree ≤ n then avg K (n-A.natDegree) (fun b => f (A*b)) / q K ^ A.natDegree else 0 := by
  unfold avg
  rw [← sum_filter]
  split_ifs with h
  · have e : (mon K n).filter (A ∣ ·) = (mon K (n-A.natDegree)).image (A * ·) := by
      ext b
      simp only [mem_filter, mem_mon, mem_image]
      constructor
      · rintro ⟨⟨hb, hd⟩, c, rfl⟩
        have hc := ha.of_mul_monic_left hb
        rw [ha.natDegree_mul hc] at hd
        exact ⟨c, ⟨hc, by omega⟩, rfl⟩
      · rintro ⟨c, ⟨hc, he⟩, rfl⟩
        exact ⟨⟨ha.mul hc, by rw [ha.natDegree_mul hc, he]; omega⟩, dvd_mul_right ..⟩
    rw [e, sum_image (mul_right_injective₀ ha.ne_zero).injOn, div_div, ← pow_add, Nat.sub_add_cancel h]
  · have e : (mon K n).filter (A ∣ ·) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun b hb => ?_
      obtain ⟨hb', hd⟩ := mem_filter.mp hb
      obtain ⟨hm, he⟩ := mem_mon.mp hb'
      exact h (he ▸ natDegree_le_of_dvd hd hm.ne_zero)
    simp [e]
end TgfqtM
end

noncomputable section
open Polynomial Finset Filter Topology
open scoped Classical
namespace TgfqtM
variable {K : Type} [Field K] [Fintype K] {P A : K[X]} {s t : Finset K[X]}
def wt (s : Finset K[X]) (w : K[X] → ℝ) (a : K[X]) := ∏ P ∈ s, if P ∣ a then w P else 1
lemma expand (hs : Valid s) (w : K[X] → ℝ) (n : ℕ) :
    avg K n (wt s w) = ∑ t ∈ s.powerset,
      if (prodP t).natDegree ≤ n then ∏ P ∈ t, (w P - 1) / q K ^ P.natDegree else 0 := by
  have e (a : K[X]) : wt s w a =
      ∑ t ∈ s.powerset, if prodP t ∣ a then ∏ P ∈ t, (w P - 1) else 0 := by
    unfold wt
    trans ∏ P ∈ s, (1 + (if P ∣ a then w P - 1 else 0))
    · apply prod_congr rfl
      intro p _
      split <;> ring
    rw [prod_one_add]
    apply sum_congr rfl
    intro t ht
    rw [(hs.sub (mem_powerset.mp ht)).dvd]
    split_ifs with h
    · exact prod_congr rfl fun i hi => if_pos (h i hi)
    · push Not at h
      obtain ⟨p,hp,hn⟩ := h
      exact prod_eq_zero hp (if_neg hn)
  unfold avg
  simp_rw [e]
  rw [sum_comm, sum_div]
  apply sum_congr rfl
  intro t ht
  have hv := hs.sub (mem_powerset.mp ht)
  rw [show (∑ a ∈ mon K n, if prodP t ∣ a then ∏ P ∈ t, (w P - 1) else 0) / q K ^ n = _ from
      avg_dvd hv.mon n (fun _ => ∏ P ∈ t, (w P - 1))]
  split_ifs
  · have hq := qp K
    simp only [avg, sum_const, nsmul_eq_mul, moncard, mul_div_cancel_left₀ _ (by positivity : q K ^ (n - (prodP t).natDegree) ≠ 0)]
    rw [prod_div_distrib, hv.deg, prod_pow_eq_pow_sum]
  · rfl

def phi (g : K[X]) : ℝ := Set.ncard {a : K[X] | a.degree < g.degree ∧ IsCoprime a g}
def mu (g : K[X]) : ℝ := if Squarefree g then (-1 : ℝ) ^ Set.ncard {P : K[X] | P.Monic ∧ Irreducible P ∧ P ∣ g} else 0
lemma phicard (ha : A.Monic) :
    phi A = (((mon K A.natDegree).filter (fun a => IsCoprime a A)).card : ℝ) := by
  have e : {a : K[X] | a.degree < A.degree ∧ IsCoprime a A} =
      (fun b => b - A) '' (↑((mon K A.natDegree).filter (fun a => IsCoprime a A)) : Set K[X]) := by
    ext a
    simp only [Set.mem_setOf_eq, Set.mem_image, mem_coe, mem_filter, mem_mon, sub_eq_iff_eq_add]
    have hc : IsCoprime (a+A) A ↔ IsCoprime a A := by
      simpa using (IsCoprime.add_mul_left_left_iff (x := a) (y := A) (z := 1))
    simp [add_comm a A, madd ha _ rfl, show IsCoprime (A+a) A ↔ IsCoprime a A by rwa [add_comm]]
  unfold phi
  rw [e, Set.ncard_image_of_injective _ sub_left_injective, Set.ncard_coe_finset]

lemma phi_prod (hs : Valid s) : phi (prodP s) = ∏ P ∈ s, (q K ^ P.natDegree - 1) := by
  have e : avg K (prodP s).natDegree (wt s (fun _ => 0)) = phi (prodP s) / q K ^ (prodP s).natDegree := by
    rw [phicard hs.mon, avg]
    congr 1
    rw [← sum_boole]
    apply sum_congr rfl
    intro a _
    unfold wt
    rw [isCoprime_comm, prodP, IsCoprime.prod_left_iff]
    split_ifs with h
    · exact prod_eq_one fun i hi => if_neg ((hs i hi).2.coprime_iff_not_dvd.mp (h i hi))
    · push Not at h
      obtain ⟨p,hp,hn⟩ := h
      exact prod_eq_zero hp (if_pos (by by_contra hc; exact hn ((hs p hp).2.coprime_iff_not_dvd.mpr hc)))
  rw [expand hs] at e
  have hq := qp K
  rw [← div_left_inj' (show q K ^ (prodP s).natDegree ≠ 0 by positivity), ← e]
  rw [hs.deg, ← prod_pow_eq_pow_sum, ← prod_div_distrib]
  trans ∏ p ∈ s, (1 + (0 - 1) / q K ^ p.natDegree)
  · rw [prod_one_add]
    exact sum_congr rfl fun t ht => if_pos (by
      rw [(hs.sub (mem_powerset.mp ht)).deg]
      exact sum_le_sum_of_subset (mem_powerset.mp ht))
  · apply prod_congr rfl
    intro p _
    field_simp
    <;> ring

lemma mu_prod (hs : Valid s) : mu (prodP s) = (-1 : ℝ) ^ s.card := by
  have e : {p : K[X] | p.Monic ∧ Irreducible p ∧ p ∣ prodP s} = (s : Set K[X]) := by
    ext p
    exact ⟨fun h => (hs.mem ⟨h.1,h.2.1⟩).mp h.2.2, fun h => ⟨(hs p h).1,(hs p h).2,(hs.mem (hs p h)).mpr h⟩⟩
  rw [mu, if_pos hs.sq, e, Set.ncard_coe_finset]

def w (h P : K[X]) : ℝ := if P ∣ h then 1 else -1 / (q K ^ P.natDegree - 1)
def coeff (h C : K[X]) := if IsCoprime C h then mu C / phi C else 0
lemma coeff_prod (hq : 1 < q K) (hs : Valid s) (h : K[X]) :
    coeff h (prodP s) = ∏ P ∈ s, (w h P - 1) / q K ^ P.natDegree := by
  unfold coeff
  split_ifs with hc
  · rw [mu_prod hs, phi_prod hs, ← prod_const, ← prod_div_distrib]
    apply prod_congr rfl
    intro p hp
    have he := IsCoprime.prod_left_iff.mp hc p hp
    rw [w, if_neg ((hs p hp).2.coprime_iff_not_dvd.mp he)]
    have h1 := one_lt_pow₀ hq (hs p hp).pos.ne'
    have h2 : 0 < q K ^ p.natDegree - 1 := by linarith
    have h3 := qp K
    field_simp
    <;> ring
  · rw [prodP, IsCoprime.prod_left_iff] at hc
    push Not at hc
    obtain ⟨p,hp,hn⟩ := hc
    have hd : p ∣ h := by by_contra he; exact hn ((hs p hp).2.coprime_iff_not_dvd.mpr he)
    exact (prod_eq_zero hp (by simp [w, hd])).symm
end TgfqtM
end

noncomputable section
open Polynomial Finset Filter Topology
open scoped Classical
namespace TgfqtM
variable {K : Type} [Field K] [Fintype K] {P A : K[X]} {s t : Finset K[X]}
def Covers (s : Finset K[X]) (n : ℕ) := ∀ p : K[X], Good p → p.natDegree ≤ n → p ∈ s
def slice (h : K[X]) (j : ℕ) := ∑ a ∈ mon K j, coeff h a
lemma slice_eq (h : K[X]) (j : ℕ) :
    (∑ᶠ a : K[X], if (a.Monic ∧ a.natDegree = j) ∧ IsCoprime a h then mu a / phi a else 0) =
      slice h j := by
  rw [finsum_eq_sum_of_support_subset _ (s := mon K j)]
  · exact sum_congr rfl fun a ha => by simp [mem_mon.mp ha, coeff]
  · intro a ha
    by_contra hn
    exact ha (if_neg fun he => hn (mem_mon.mpr he.1))

lemma cum (hq : 1 < q K) (hs : Valid s) (h : K[X]) {n : ℕ} (hc : Covers s n) :
    (∑ j ∈ range (n+1), slice h j) = avg K n (wt s (w h)) := by
  have e (j : ℕ) (hj : j ∈ range (n+1)) :
      slice h j = ∑ t ∈ s.powerset, if (prodP t).natDegree = j then coeff h (prodP t) else 0 := by
    rw [slice, ← sum_filter, ← sum_filter_of_ne (p := Squarefree)]
    · symm
      apply sum_bij (fun t _ => prodP t)
      · intro t ht
        obtain ⟨ht,hd⟩ := mem_filter.mp ht
        have hv := hs.sub (mem_powerset.mp ht)
        exact mem_filter.mpr ⟨mem_mon.mpr ⟨hv.mon,hd⟩,hv.sq⟩
      · intro t ht u hu he
        have ht' := mem_powerset.mp (mem_filter.mp ht).1
        have hu' := mem_powerset.mp (mem_filter.mp hu).1
        ext p
        constructor
        · intro hp
          have hg := hs p (ht' hp)
          rwa [← (hs.sub hu').mem hg, ← he, (hs.sub ht').mem hg]
        · intro hp
          have hg := hs p (hu' hp)
          rwa [← (hs.sub ht').mem hg, he, (hs.sub hu').mem hg]
      · intro a ha
        obtain ⟨ha, sq⟩ := mem_filter.mp ha
        obtain ⟨hm, hd⟩ := mem_mon.mp ha
        obtain ⟨t,hv,rfl⟩ := represent hm sq
        refine ⟨t, mem_filter.mpr ⟨mem_powerset.mpr ?_, hd⟩, rfl⟩
        intro p hp
        exact hc p (hv p hp) ((natDegree_le_of_dvd ((hv.mem (hv p hp)).mpr hp) hm.ne_zero).trans
          (hd.le.trans (Nat.le_of_lt_succ (mem_range.mp hj))))
      · exact fun _ _ => rfl
    · intro a _ hn
      by_contra he
      simp [coeff, mu, he] at hn
  rw [sum_congr rfl e, sum_comm, expand hs]
  apply sum_congr rfl
  intro t ht
  simp [coeff_prod hq (hs.sub (mem_powerset.mp ht)) h, Nat.lt_succ_iff]

variable {u : Finset K[X]}
def val (u s : Finset K[X]) (h : K[X]) := wt u (fun p => if p ∈ s then w h p else 0)
def F (u s : Finset K[X]) (h : K[X]) (j : ℕ) := avg K j (val u s h)
lemma val_all (u : Finset K[X]) (h : K[X]) : val u u h = wt u (w h) := by
  funext a
  exact prod_congr rfl fun p hp => by simp [hp]
lemma F_zero (hu : Valid u) (h : K[X]) (j : ℕ) (hj : Covers u j) :
    F u ∅ h j = if j = 0 then 1 else 0 := by
  unfold F avg
  split_ifs with e
  · subst j
    have he : mon K 0 = {1} := by
      ext a
      simp only [mem_mon, mem_singleton]
      exact ⟨fun h => h.1.natDegree_eq_zero.mp h.2, by rintro rfl; simp⟩
    have ht : val u ∅ h 1 = 1 := prod_eq_one fun p hp =>
      if_neg fun hd => (hu p hp).2.not_isUnit (isUnit_of_dvd_one hd)
    simp [he, ht]
  · apply div_eq_zero_iff.mpr
    left
    apply sum_eq_zero
    intro a ha
    obtain ⟨hm,hd⟩ := mem_mon.mp ha
    have hn : ¬ IsUnit a := fun hh => e (hd.symm.trans (by rw [hm.eq_one_of_isUnit hh, natDegree_one]))
    obtain ⟨p,hp,hi,hpa⟩ := exists_monic_irreducible_factor a hn
    exact prod_eq_zero (hj p ⟨hp,hi⟩ ((natDegree_le_of_dvd hpa hm.ne_zero).trans hd.le)) (by simp [hpa])

lemma val_rec (hu : Valid u) (hp : P ∈ u) (hn : P ∉ s) (h a : K[X]) :
    val u (insert P s) h a - val u s h a =
      if P ∣ a then val u (insert P s) h a - val u s h a else 0 := by
  split_ifs with hd
  · rfl
  apply sub_eq_zero.mpr
  apply prod_congr rfl
  intro p _
  by_cases e : p = P
  · subst p; simp [hd]
  · simp [e]

lemma val_mul (hu : Valid u) (hp : P ∈ u) (hn : P ∉ s) (h a : K[X]) :
    val u (insert P s) h (P*a) - val u s h (P*a) =
      val u (insert P s) h a - val u s h a + w h P * val u s h a := by
  let g := val (u.erase P) s h
  have e (b : K[X]) (t : Finset K[X]) (ht : t = s ∨ t = insert P s) :
      val u t h b = (if P ∣ b then if P ∈ t then w h P else 0 else 1) * g b := by
    unfold val wt
    rw [← mul_prod_erase _ _ hp]
    congr 1
    apply prod_congr rfl
    intro p hmem
    have hne := (mem_erase.mp hmem).1
    rcases ht with rfl|rfl <;> simp [hne]
  have eg : g (P*a) = g a := by
    apply prod_congr rfl
    intro p hm
    obtain ⟨ne, hm⟩ := mem_erase.mp hm
    have hnp : ¬ p ∣ P := fun hd => ne ((hu p hm).eq (hu P hp) hd)
    simp [(hu p hm).2.prime.dvd_mul, hnp]
  rw [e _ _ (.inr rfl), e _ s (.inl rfl), e a _ (.inr rfl), e a s (.inl rfl), eg]
  by_cases hd : P ∣ a <;> simp [hd, hn]

lemma F_rec (hu : Valid u) (hp : P ∈ u) (hn : P ∉ s) (h : K[X]) (j : ℕ) :
    F u (insert P s) h j - F u s h j =
    if P.natDegree ≤ j then
      (F u (insert P s) h (j-P.natDegree) - F u s h (j-P.natDegree) + w h P * F u s h (j-P.natDegree)) /
        q K ^ P.natDegree else 0 := by
  let f := fun a => val u (insert P s) h a - val u s h a
  trans avg K j (fun a => if P ∣ a then f a else 0)
  · unfold F avg
    rw [← sub_div, ← sum_sub_distrib]
    exact congrArg (· / q K ^ j) (sum_congr rfl fun a _ => val_rec hu hp hn h a)
  rw [avg_dvd (hu P hp).1 j f]
  simp only [f, val_mul hu hp hn, avg, F, sum_add_distrib, sum_sub_distrib, ← mul_sum, add_div, sub_div, mul_div_assoc]
end TgfqtM
end

noncomputable section
open Polynomial Finset Filter Topology
open scoped Classical
namespace TgfqtM
variable {K : Type} [Field K] [Fintype K] {P A : K[X]} {s t : Finset K[X]}
variable {u : Finset K[X]}
def fac (h p : K[X]) : ℝ := 1 + w h p / (q K ^ p.natDegree - 1)
def E (u s : Finset K[X]) (h : K[X]) (j : ℕ) :=
  (∏ p ∈ s, fac h p) - ∑ i ∈ range j, F u s h i
def z (p : K[X]) := (64:ℝ) ^ p.natDegree / q K ^ p.natDegree
def b (h p : K[X]) := 2 * z p * |w h p|
lemma zp (p : K[X]) : 0 < z p := by have := qp K; unfold z; positivity
lemma bp (h p : K[X]) : 0 ≤ b h p := by have := zp p; unfold b; positivity
lemma zle (hq : 128 ≤ q K) (hp : Good P) : z P ≤ 1/2 := by
  have h := qp K
  rw [z, ← div_pow]
  exact (pow_le_of_le_one (by positivity : (0:ℝ) ≤ 64 / q K)
    (by rw [div_le_iff₀ h]; linarith) hp.pos.ne').trans (by rw [div_le_iff₀ h]; linarith)

lemma E_rec (hq : 128 ≤ q K) (hu : Valid u) (hp : P ∈ u) (hn : P ∉ s) (h : K[X]) (j : ℕ) :
    E u (insert P s) h j - E u s h j =
      (E u (insert P s) h (j-P.natDegree) - E u s h (j-P.natDegree) +
       w h P * E u s h (j-P.natDegree)) / q K ^ P.natDegree := by
  have hq' := qp K
  have hr : 1 < q K ^ P.natDegree := one_lt_pow₀ (by linarith) (hu P hp).pos.ne'
  induction j with
  | zero =>
    simp only [E, prod_insert hn, range_zero, sum_empty, sub_zero, Nat.zero_sub]
    unfold fac
    have hr' : 0 < q K ^ P.natDegree - 1 := by linarith
    field_simp
    <;> ring
  | succ j ih =>
    have r := F_rec hu hp hn h j
    have e (t : Finset K[X]) (k : ℕ) : E u t h (k+1) = E u t h k - F u t h k := by
      rw [E, E, sum_range_succ]; ring
    rw [e, e, sub_sub_sub_comm, ih, r]
    split_ifs with hj
    · rw [show j+1-P.natDegree = (j-P.natDegree)+1 by omega, e, e]; ring
    · rw [show j+1-P.natDegree = 0 by omega, show j-P.natDegree = 0 by omega, sub_zero]

lemma E_step (hq : 128 ≤ q K) (hu : Valid u) (hp : P ∈ u) (hn : P ∉ s) (h : K[X])
    (j : ℕ) (hc : Covers u j) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ k ≤ j, |E u s h k| * 64 ^ k ≤ B) :
    |E u (insert P s) h j - E u s h j| * 64 ^ j ≤ b h P * B := by
  let D := fun k => E u (insert P s) h k - E u s h k
  have hq' := qp K
  have hz := zp P
  have hz' := zle hq (hu P hp)
  have hd := (hu P hp).pos
  have h0 : |D 0| * 64 ^ 0 ≤ b h P * B := by
    have he : D 0 = w h P * E u s h 0 / (q K ^ P.natDegree - 1) := by
      simp only [D,E, prod_insert hn, range_zero, sum_empty, sub_zero]
      unfold fac; ring
    have hr : 128 ≤ q K ^ P.natDegree := hq.trans (le_self_pow₀ (by linarith) hd.ne')
    have hr' : 0 < q K ^ P.natDegree - 1 := by linarith
    rw [he, pow_zero, mul_one, abs_div, abs_mul, abs_of_pos hr', b]
    have hk := hb 0 (Nat.zero_le _)
    simp only [pow_zero, mul_one] at hk
    have hl : 1 / (q K ^ P.natDegree - 1) ≤ 2 * z P := by
      have he : (1:ℝ) ≤ 64 ^ P.natDegree := one_le_pow₀ (by norm_num)
      rw [z, ← mul_div_assoc, div_le_div_iff₀ hr' (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right he hr'.le]
    calc
      _ = 1 / (q K ^ P.natDegree - 1) * |w h P| * |E u s h 0| := by ring
      _ ≤ _ := by gcongr
  change |D j| * 64 ^ j ≤ _
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases he : j = 0
    · exact he.symm ▸ h0
    let k := j-P.natDegree
    have hk : k < j := by unfold k; omega
    have hi := ih k hk (fun p h1 h2 => hc p h1 (by omega)) (fun i h1 => hb i (by omega))
    have h2 := hb k hk.le
    have e : D j = (D k + w h P * E u s h k) / q K ^ P.natDegree := E_rec hq hu hp hn h j
    rw [e, abs_div, abs_of_pos (by positivity : 0 < q K ^ P.natDegree)]
    calc
      _ ≤ (|D k| + |w h P| * |E u s h k|) / q K ^ P.natDegree * 64 ^ (k + P.natDegree) := by
        rw [← abs_mul]
        gcongr
        · exact abs_add_le .. 
        · norm_num
        · unfold k; omega
      _ = (|D k| * 64 ^ k + |w h P| * (|E u s h k| * 64 ^ k)) * z P := by rw [pow_add,z]; ring
      _ ≤ (b h P * B + |w h P| * B) * z P := by gcongr
      _ = (z P + 1/2) * (b h P * B) := by unfold b; ring
      _ ≤ _ := mul_le_of_le_one_left (mul_nonneg (bp ..) hB) (by linarith)

lemma E_bound (hq : 128 ≤ q K) (hu : Valid u) (hs : s ⊆ u) (h : K[X])
    (j : ℕ) (hc : Covers u j) :
    |E u s h j| * 64 ^ j ≤ ∏ p ∈ s, (1 + b h p) := by
  induction s using Finset.induction_on generalizing j with
  | empty =>
    have e (i : ℕ) (hi : i ∈ range j) := F_zero hu h i (fun p h1 h2 =>
      hc p h1 (h2.trans (mem_range.mp hi).le))
    rw [E, sum_congr rfl e]
    cases j <;> simp
  | @insert p s hn ih =>
    have hp := hs (mem_insert_self ..)
    have hs' := (subset_insert p s).trans hs
    let B := ∏ r ∈ s, (1 + b h r)
    have hB : 0 ≤ B := prod_nonneg fun i _ => add_nonneg zero_le_one (bp ..)
    have hb (k : ℕ) (hk : k ≤ j) := ih hs' k (fun r h1 h2 => hc r h1 (h2.trans hk))
    have he := E_step hq hu hp hn h j hc B hB hb
    rw [prod_insert hn, add_mul, one_mul, add_comm]
    calc
      _ ≤ (|E u (insert p s) h j - E u s h j| + |E u s h j|) * 64 ^ j := by
        gcongr; simpa using abs_add_le (E u (insert p s) h j - E u s h j) (E u s h j)
      _ ≤ _ := by rw [add_mul]; exact add_le_add he (hb j le_rfl)
end TgfqtM
end

noncomputable section
open Polynomial Finset Filter Topology
open scoped Classical
namespace TgfqtM
variable {K : Type} [Field K] [Fintype K] {P A : K[X]} {s t : Finset K[X]}
lemma hr128 (hq : 128 ≤ q K) (hp : Good P) : 128 ≤ q K ^ P.natDegree :=
  hq.trans (le_self_pow₀ (by linarith) hp.pos.ne')

lemma bsum (hq : 128 ≤ q K) (hs : Valid s) (h : K[X]) (hh : h ≠ 0) :
    ∑ p ∈ s, b h p ≤ h.natDegree + (8 : ℝ) := by
  have hq' := qp K
  rw [← sum_filter_add_sum_filter_not s (fun p => p ∣ h)]
  apply add_le_add
  · have hv := hs.sub (filter_subset (fun p => p ∣ h) s)
    have hd := natDegree_le_of_dvd (hv.dvd.mpr (fun p hp => (mem_filter.mp hp).2)) hh
    rw [hv.deg] at hd
    refine le_trans ?_ (Nat.cast_le.mpr hd)
    rw [Nat.cast_sum]
    apply sum_le_sum
    intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    have hz := zle hq (hs p hp)
    have h1 : (1 : ℝ) ≤ p.natDegree := by exact_mod_cast (hs p hp).pos
    rw [b,w, if_pos he, abs_one]; linarith
  · let t := s.filter fun p => ¬p ∣ h
    let r := range (t.sup Polynomial.natDegree + 1)
    have he (p : K[X]) (hp : p ∈ t) : p.natDegree ∈ r :=
      mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := Polynomial.natDegree) hp))
    rw [← sum_fiberwise_of_maps_to he]
    calc
      _ ≤ ∑ j ∈ r, 4 * ((1:ℝ)/2) ^ j := by
        apply sum_le_sum
        intro j _
        have sub : (t.filter fun p => p.natDegree = j) ⊆ mon K j := by
          intro p hp
          obtain ⟨hp,hd⟩ := mem_filter.mp hp
          exact mem_mon.mpr ⟨(hs p (mem_filter.mp hp).1).1, hd⟩
        calc
          _ ≤ ∑ _p ∈ t.filter (fun p => p.natDegree = j), 4 * ((1:ℝ)/2) ^ j / q K ^ j := by
            apply sum_le_sum
            intro p hp
            obtain ⟨hp,hd⟩ := mem_filter.mp hp
            obtain ⟨hp,hn⟩ := mem_filter.mp hp
            have hr := hr128 hq (hs p hp)
            have hr' : 0 < q K ^ p.natDegree - 1 := by linarith
            have h1 : z p ≤ ((1:ℝ)/2) ^ j := by
              rw [z, ← div_pow, hd]
              apply pow_le_pow_left₀ (by positivity)
              rw [div_le_iff₀ hq']; linarith
            have h2 : |w h p| ≤ 2 / q K ^ j := by
              rw [w, if_neg hn, abs_div, abs_neg, abs_one, abs_of_pos hr', ← hd,
                div_le_div_iff₀ hr' (by positivity)]
              linarith
            have h3 := zp p
            rw [b]
            calc
              _ ≤ 2 * ((1:ℝ)/2) ^ j * (2 / q K ^ j) := by gcongr
              _ = _ := by ring
          _ ≤ ∑ _p ∈ mon K j, 4 * ((1:ℝ)/2) ^ j / q K ^ j :=
            sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by positivity
          _ = _ := by rw [sum_const, nsmul_eq_mul, moncard]; field_simp
      _ ≤ 8 := by
        rw [← mul_sum]
        have h1 := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
        have h2 := h1.summable.sum_le_tsum
          r (fun i _ => by positivity)
        rw [h1.tsum_eq] at h2
        linarith

def localF (h p : K[X]) := if Good p then fac h p else 1
lemma mult (hq : 128 ≤ q K) (h : K[X]) (hh : h ≠ 0) : Multipliable (localF h) := by
  have e : localF h = fun p => 1 + (localF h p - 1) := by ext; ring
  rw [e]
  apply multipliable_one_add_of_summable
  apply summable_of_sum_le (c := h.natDegree + (8:ℝ)) (fun i => norm_nonneg _)
  intro u
  have hv : Valid (u.filter Good) := fun p hp => (mem_filter.mp hp).2
  refine le_trans ?_ (bsum hq hv h hh)
  rw [← sum_filter_of_ne (s := u) (p := Good) (by
    intro p _ hn
    by_contra he
    simp [localF,he] at hn)]
  apply sum_le_sum
  intro p hp
  have hg := hv p hp
  have hr := hr128 hq hg
  have hr' : 0 < q K ^ p.natDegree - 1 := by linarith
  have hq' := qp K
  rw [Real.norm_eq_abs, localF, if_pos hg, fac, add_sub_cancel_left, abs_div, abs_of_pos hr', b]
  have he : (1:ℝ) ≤ 64 ^ p.natDegree := one_le_pow₀ (by norm_num)
  rw [div_eq_mul_one_div, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [z, ← mul_div_assoc, div_le_div_iff₀ hr' (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right he hr'.le]

lemma prod_bound (hq : 128 ≤ q K) (hs : Valid s) (h : K[X]) (hh : h ≠ 0) :
    ∏ p ∈ s, (1 + b h p) ≤ Real.exp (h.natDegree + 8) := by
  refine le_trans ?_ (Real.exp_le_exp.mpr (bsum hq hs h hh))
  rw [Real.exp_sum]
  apply Finset.prod_le_prod₀ (fun p _ => add_nonneg zero_le_one (bp h p))
  exact fun p _ => by simpa [add_comm] using Real.add_one_le_exp (b h p)

lemma limit_bound (hq : 128 ≤ q K) (h : K[X]) (hh : h ≠ 0) (j : ℕ) :
    |(∏' p, localF h p) - ∑ i ∈ range j, (∑ k ∈ range (i+1), slice h k)| * 64 ^ j ≤
      Real.exp (h.natDegree + 8) := by
  let small := (range (j+1)).biUnion (mon K)
  have ht := (mult hq h hh).hasProd
  unfold HasProd at ht
  apply le_of_tendsto ((ht.sub_const _).abs.mul_const _)
  filter_upwards [eventually_ge_atTop small] with u hu
  let s := u.filter Good
  have hs : Valid s := fun p hp => (mem_filter.mp hp).2
  have hc : Covers s j := fun p hp hd => mem_filter.mpr ⟨hu (mem_biUnion.mpr
    ⟨p.natDegree, mem_range.mpr (by omega), mem_mon.mpr ⟨hp.1,rfl⟩⟩),hp⟩
  have he : ∏ p ∈ u, localF h p = ∏ p ∈ s, fac h p := by simp only [s, prod_filter, localF]
  have hF (i : ℕ) (hi : i ∈ range j) : ∑ k ∈ range (i+1), slice h k = F s s h i := by
    rw [cum (by linarith : 1 < q K) hs h (fun p hp hd => hc p hp (hd.trans (mem_range.mp hi).le)),
      F, val_all]
  have hh' := (E_bound hq hs (Subset.rfl) h j hc).trans (prod_bound hq hs h hh)
  rw [he, sum_congr rfl hF]
  exact hh'
end TgfqtM
end

noncomputable section
open Polynomial Finset Filter Topology
open scoped Classical
namespace TgfqtM
variable {K : Type} [Field K] [Fintype K] {P A : K[X]} {s t : Finset K[X]}
lemma weighted (f : ℕ → ℝ) (m : ℕ) :
    (∑ j ∈ range (m+1), (j:ℝ) * f j) =
    (m:ℝ) * (∑ j ∈ range (m+1), f j) - ∑ i ∈ range m, ∑ j ∈ range (i+1), f j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ _ (m+1), ih, sum_range_succ f (m+1),
      sum_range_succ (fun i => ∑ j ∈ range (i+1), f j) m, Nat.cast_succ]
    ring

lemma error (hq : 128 ≤ q K) (h : K[X]) (hh : h ≠ 0) (m : ℕ) :
    |(∑ j ∈ range (m+1), (j:ℝ) * slice h j) + ∏' p, localF h p| * 64 ^ m ≤
      (2 * m + 1) * Real.exp (h.natDegree + 8) := by
  let r := fun k => (∏' p, localF h p) - ∑ i ∈ range k, ∑ j ∈ range (i+1), slice h j
  have e : (∑ j ∈ range (m+1), (j:ℝ) * slice h j) + ∏' p, localF h p =
      ((m:ℝ)+1) * r m - (m:ℝ) * r (m+1) := by
    rw [weighted]
    unfold r
    rw [sum_range_succ (fun i => ∑ j ∈ range (i+1), slice h j) m]
    ring
  rw [e]
  have h1 : |r m| * 64 ^ m ≤ Real.exp (h.natDegree + 8) := limit_bound hq h hh m
  have h2 : |r (m+1)| * 64 ^ m ≤ Real.exp (h.natDegree + 8) := by
    refine le_trans ?_ (limit_bound hq h hh (m+1))
    change _ ≤ |r (m+1)| * 64 ^ (m+1)
    gcongr <;> norm_num
  calc
    _ ≤ (|((m:ℝ)+1) * r m| + |(m:ℝ) * r (m+1)|) * 64 ^ m :=
      mul_le_mul_of_nonneg_right (abs_sub ..) (by positivity)
    _ = ((m:ℝ)+1) * (|r m| * 64 ^ m) + (m:ℝ) * (|r (m+1)| * 64 ^ m) := by
      simp only [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ m+1), abs_of_nonneg (by positivity : (0:ℝ) ≤ m)]
      ring
    _ ≤ ((m:ℝ)+1) * Real.exp (h.natDegree + 8) + (m:ℝ) * Real.exp (h.natDegree + 8) := by gcongr
    _ = _ := by ring

lemma decay (n m d : ℕ) (hm : m = 101*n/200) (hd : d < n) :
    (2 * (m:ℝ) + 1) * Real.exp (d + 8) ≤ 24 * Real.exp 8 * (3/4)^n * 64^m := by
  have h1 : (2 * (m:ℝ) + 1) ≤ 3 * 2 ^ n := by
    have h2 : (n:ℝ) + 1 ≤ 2 ^ n := by
      clear hd hm
      induction n with
      | zero => norm_num
      | succ k ih =>
        have h : (k:ℝ) + 1 ≤ 2 ^ k := ih
        rw [pow_succ, Nat.cast_succ]; linarith
    have h3 : (m:ℝ) ≤ n := by exact_mod_cast (show m ≤ n by omega)
    linarith
  have h2 : Real.exp (d + 8) ≤ 3 ^ n * Real.exp 8 := by
    rw [Real.exp_add]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    calc
      _ ≤ Real.exp n := Real.exp_le_exp.mpr (by exact_mod_cast hd.le)
      _ = Real.exp 1 ^ n := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  have h3 : (8:ℝ)^n ≤ 8 * 64^m := by
    calc
      _ ≤ (8:ℝ)^(2*m+1) := by gcongr <;> (norm_num <;> omega)
      _ = _ := by rw [pow_succ, pow_mul]; norm_num; ring
  calc
    _ ≤ 3 * 2 ^ n * (3 ^ n * Real.exp 8) := by gcongr
    _ = 3 * Real.exp 8 * (3/4)^n * 8^n := by
      rw [mul_assoc (3 * Real.exp 8), ← mul_pow, show (3:ℝ)/4 * 8 = 2*3 by norm_num, mul_pow]; ring
    _ ≤ 3 * Real.exp 8 * (3/4)^n * (8 * 64^m) := by gcongr
    _ = _ := by ring

lemma factor_eq (hq : 128 ≤ q K) (h p : K[X]) :
    (if p.Monic ∧ Irreducible p then (if p ∣ h then q K ^ p.natDegree / (q K ^ p.natDegree - 1)
     else 1 - 1 / (q K ^ p.natDegree - 1) ^ 2) else 1) = localF h p := by
  unfold localF Good fac w
  split_ifs with hp hd
  · have hr := hr128 hq (show Good p from hp)
    have hr' : 0 < q K ^ p.natDegree - 1 := by linarith
    field_simp; ring
  · rw [div_div, ← sq]; ring
  · rfl

lemma finish (hq : 128 ≤ q K) (n : ℕ) (h : K[X]) (hh : h ≠ 0) (hd : h.natDegree < n) :
    |(∑ j ∈ range (101*n/200+1), (j:ℝ) * slice h j) + ∏' p, localF h p| ≤
      24 * Real.exp 8 * q K ^ (-(-Real.log (3/4) / Real.log (q K)) * (n:ℝ)) := by
  have h1 := Real.log_pos (show 1 < q K by linarith)
  have he : q K ^ (-(-Real.log (3/4) / Real.log (q K)) * (n:ℝ)) = (3/4:ℝ)^n := by
    rw [Real.rpow_def_of_pos (qp K), show Real.log (q K) * (-(-Real.log (3/4) / Real.log (q K)) * (n:ℝ)) =
      (n:ℝ) * Real.log (3/4) by field_simp, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 3/4)]
  rw [he]
  exact le_of_mul_le_mul_right ((error hq h hh (101*n/200)).trans (decay n _ _ rfl hd)) (by positivity)
end TgfqtM
end

open TgfqtM Polynomial Finset
open scoped Classical

set_option maxHeartbeats 1200000 in
theorem Conjectures.Goldbach.TgfqtMainTerm : (by
  classical
  exact
    ∀ (K : Type) [Field K] [Fintype K],
    let q : ℝ := Fintype.card K
    let M := fun (n : ℕ) (f : Polynomial K) => f.Monic ∧ f.natDegree = n
    let phi := fun (g : Polynomial K) => (Set.ncard {a : Polynomial K | a.degree < g.degree ∧ IsCoprime a g} : ℝ)
    let mu := fun (f : Polynomial K) => if Squarefree f then (-1 : ℝ) ^ Set.ncard {P : Polynomial K | P.Monic ∧ Irreducible P ∧ P ∣ f} else 0
    let factor := fun (h P : Polynomial K) =>
      let r := q ^ P.natDegree
      if P.Monic ∧ Irreducible P then (if P ∣ h then r / (r - 1) else 1 - 1 / (r - 1) ^ 2) else 1
    let S := fun h => ∏' P : Polynomial K, factor h P
    ∀ (p : ℕ) [CharP K p], p.Prime → Odd p → (600 * Real.exp 1 * p : ℝ) ^ 2 < q →
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧
    ∀ (n : ℕ) (h : Polynomial K), h ≠ 0 → h.natDegree < n →
    |(∑ j ∈ Finset.range (101*n/200+1), (j:ℝ) * ∑ᶠ C : Polynomial K, if M j C ∧ IsCoprime C h then mu C / phi C else 0) + S h| ≤ B * q ^ (-c * n)) := by
  intro K inst fi
  dsimp only
  intro p charp hp _ hq0
  have hq : 128 ≤ q K := by
    have h1 : (1:ℝ) ≤ p := by exact_mod_cast hp.pos
    have h2 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    have h3 : (600:ℝ) ≤ 600 * Real.exp 1 * p := by nlinarith
    unfold q
    nlinarith
  refine ⟨-Real.log (3/4) / Real.log (q K), 24 * Real.exp 8,
    div_pos (neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))) (Real.log_pos (by linarith)),
    by positivity, ?_⟩
  intro n h hh hd
  refine le_trans (le_of_eq ?_) (finish hq n h hh hd)
  congr 2
  · apply sum_congr rfl
    intro j _
    exact congrArg ((j:ℝ) * ·) (slice_eq h j)
  · exact tprod_congr (factor_eq hq h)
