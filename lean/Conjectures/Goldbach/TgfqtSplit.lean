import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Radical.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Tactic.Ring

open Polynomial UniqueFactorizationMonoid Finset
open scoped Classical
noncomputable section
namespace TGS
variable {K : Type} [Field K] {f h p : K[X]}

def wt (f : K[X]) : ℝ :=
  ∑ᶠ P : K[X], if P.Monic ∧ Irreducible P ∧ ∃ a : ℕ, 0 < a ∧ f = P ^ a
    then (P.natDegree : ℝ) else 0

def mob (f : K[X]) : ℝ :=
  if Squarefree f then (-1 : ℝ) ^ Set.ncard {P : K[X] | P.Monic ∧ Irreducible P ∧ P ∣ f} else 0

lemma memPF (hf : f ≠ 0) :
    p ∈ primeFactors f ↔ p.Monic ∧ Irreducible p ∧ p ∣ f := by
  rw [mem_primeFactors, Polynomial.mem_normalizedFactors_iff hf]
  tauto

lemma mob_eq (hf : f ≠ 0) (hs : Squarefree f) :
    mob f = (-1 : ℝ) ^ (primeFactors f).card := by
  have he : {P : K[X] | P.Monic ∧ Irreducible P ∧ P ∣ f} = ↑(primeFactors f) := by
    ext x
    exact (memPF hf).symm
  rw [mob, ite_eq_left hs, he, Set.ncard_coe_finset]

lemma single_of_pow (hp : p.Monic) (hi : Irreducible p) {a : ℕ} (ha : 0 < a) :
    primeFactors (p ^ a) = {p} := by
  rw [primeFactors_pow _ ha.ne']
  ext x
  rw [mem_primeFactors, normalizedFactors_irreducible hi, hp.normalize_eq_self,
    Multiset.mem_singleton, Finset.mem_singleton]

lemma pow_of_single (hf : f.Monic) (hs : primeFactors f = {p}) :
    p.Monic ∧ Irreducible p ∧ ∃ a : ℕ, 0 < a ∧ f = p ^ a := by
  have hm : p ∈ primeFactors f := hs.symm ▸ mem_singleton_self _
  obtain ⟨hp, hi, _⟩ := (memPF hf.ne_zero).mp hm
  refine ⟨hp, hi, (normalizedFactors f).card, Multiset.card_pos.mpr
    (fun h => by have hx := mem_primeFactors.mp hm; rw [h] at hx; exact Multiset.notMem_zero _ hx), ?_⟩
  have he : normalizedFactors f = Multiset.replicate (normalizedFactors f).card p := by
    apply Multiset.eq_replicate_card.mpr
    intro x hx
    exact mem_singleton.mp (hs ▸ (mem_primeFactors.mpr hx : x ∈ primeFactors f))
  have hh := prod_normalizedFactors_eq hf.ne_zero
  rw [he, Multiset.prod_replicate, hf.normalize_eq_self] at hh
  exact hh.symm

lemma wt_pow {g : K[X]} (hg : wt g ≠ 0) :
    ∃ P : K[X], P.Monic ∧ Irreducible P ∧ ∃ a : ℕ, 0 < a ∧ g = P ^ a := by
  by_contra hn
  apply hg
  apply finsum_eq_zero_of_forall_eq_zero
  exact fun P => ite_eq_right fun hP => hn ⟨P, hP⟩

lemma cop (hh : h ≠ 0) (hd : h.natDegree < f.natDegree)
    (wf : wt f ≠ 0) (wg : wt (f+h) ≠ 0) : IsCoprime f h := by
  obtain ⟨P,hP,iP,a,ha,he⟩ := wt_pow wf
  obtain ⟨Q,hQ,iQ,b,hb,hg⟩ := wt_pow wg
  rw [he]
  apply IsCoprime.pow_left
  apply iP.coprime_iff_not_dvd.mpr
  intro hdv
  have hdiv : P ∣ f + h := dvd_add (he.symm ▸ dvd_pow_self P ha.ne') hdv
  have hm := (memPF (show f+h ≠ 0 by rw [hg]; exact pow_ne_zero _ hQ.ne_zero)).mpr
    ⟨hP,iP,hdiv⟩
  rw [hg, single_of_pow hQ iQ hb, mem_singleton] at hm
  subst Q
  have de := natDegree_add_eq_left_of_natDegree_lt hd
  rw [hg, he, natDegree_pow, natDegree_pow] at de
  have pos : 0 < P.natDegree := by
    rw [he, natDegree_pow] at hd
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, mul_zero] at hd
    exact Nat.not_lt_zero _ hd
  have ba := Nat.eq_of_mul_eq_mul_right pos de
  rw [ba, ← he] at hg
  exact hh (add_left_cancel (hg.trans (add_zero f).symm))

def chunk (t : Finset K[X]) : ℝ :=
  ((∏ x ∈ t, x).natDegree : ℝ) * (-1 : ℝ) ^ t.card

lemma cancel (s : Finset K[X]) (hp : p ∉ s) (hp0 : p ≠ 0)
    (hs : ∀ x ∈ s, x ≠ 0) :
    ∑ t ∈ (insert p s).powerset, chunk t =
    -(p.natDegree : ℝ) * (∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card) := by
  rw [sum_powerset_insert hp, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun t ht => ?_
  have sub := mem_powerset.mp ht
  have hpt : p ∉ t := fun h => hp (sub h)
  have hz : (∏ x ∈ t, x) ≠ 0 := prod_ne_zero_iff.mpr fun x hx => hs x (sub hx)
  rw [chunk, chunk, prod_insert hpt, card_insert_of_notMem hpt, natDegree_mul hp0 hz,
    Nat.cast_add, pow_succ]
  ring

lemma expansion (hf : f.Monic) :
    (∑ t ∈ (primeFactors f).powerset, chunk t) = -wt f := by
  by_cases hn : (primeFactors f).Nonempty
  · obtain ⟨p,hp⟩ := hn
    obtain ⟨hm,hi,_⟩ := (memPF hf.ne_zero).mp hp
    let s := (primeFactors f).erase p
    have he : insert p s = primeFactors f := insert_erase hp
    have hn : p ∉ s := notMem_erase _ _
    have hz : ∀ x ∈ s, x ≠ 0 :=
      fun x hx => ((memPF hf.ne_zero).mp (mem_of_mem_erase hx)).1.ne_zero
    rw [← he, cancel s hn hm.ne_zero hz]
    by_cases hs : s = ∅
    · rw [hs, insert_empty_eq] at he
      have hw : wt f = (p.natDegree : ℝ) := by
        unfold wt
        rw [finsum_eq_single _ p, ite_eq_left (pow_of_single hf he.symm)]
        intro x hx
        apply ite_eq_right
        rintro ⟨mx,ix,a,ha,eq⟩
        have he' := single_of_pow mx ix ha
        rw [← eq, ← he] at he'
        exact hx (Finset.singleton_inj.mp he'.symm)
      simp [hs,hw]
    · have he0 : (∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card) = 0 := by
        exact_mod_cast sum_powerset_neg_one_pow_card_of_nonempty
          (nonempty_iff_ne_empty.mpr hs)
      have hw : wt f = 0 := by
        by_contra hw
        obtain ⟨x,mx,ix,a,ha,eq⟩ := wt_pow hw
        have he' := single_of_pow mx ix ha
        rw [← eq] at he'
        rw [he', mem_singleton] at hp
        subst x
        exact hs (by simp [s, he'])
      rw [he0, hw, mul_zero, neg_zero]
  · have hw : wt f = 0 := by
      by_contra hw
      obtain ⟨x,mx,ix,a,ha,eq⟩ := wt_pow hw
      rw [eq, single_of_pow mx ix ha] at hn
      exact hn (singleton_nonempty x)
    simp [not_nonempty_iff_eq_empty.mp hn, chunk,hw]

lemma of_subset (hf : f.Monic) {s : Finset K[X]} (hs : s ⊆ primeFactors f) :
    (∏ x ∈ s, x).Monic ∧ (∏ x ∈ s, x) ∣ f ∧
    Squarefree (∏ x ∈ s, x) ∧ primeFactors (∏ x ∈ s, x) = s := by
  have h1 : ∀ x ∈ s, Monic x ∧ Irreducible x ∧ x ∣ f :=
    fun x hx => (memPF hf.ne_zero).mp (hs hx)
  have hm := monic_prod_of_monic s (fun x => x) fun x hx => (h1 x hx).1
  have hn : normalizedFactors (∏ x ∈ s, x) = s.val := by
    change normalizedFactors (s.prod id) = s.val
    rw [← Finset.prod_val, normalizedFactors_prod_eq _ (fun x hx => (h1 x hx).2.1)]
    exact (Multiset.map_congr (g := id) rfl
      (fun x hx => (h1 x hx).1.normalize_eq_self)).trans (Multiset.map_id _)
  refine ⟨hm, ?_, ?_, ?_⟩
  · exact (prod_dvd_prod_of_subset s (primeFactors f) id hs).trans radical_dvd_self
  · rw [squarefree_iff_nodup_normalizedFactors hm.ne_zero, hn]
    exact s.nodup
  · ext x
    rw [mem_primeFactors, hn]
    rfl

lemma prod_sq (hf : f.Monic) (hs : Squarefree f) : (∏ x ∈ primeFactors f, x) = f := by
  change (primeFactors f).prod id = f
  rw [← Finset.prod_val, primeFactors_val_eq_normalizedFactors
    ((isRadical_iff_squarefree_of_ne_zero hf.ne_zero).mpr hs),
    prod_normalizedFactors_eq hf.ne_zero, hf.normalize_eq_self]

variable [Fintype K]

lemma finite_low (n : ℕ) : {f : K[X] | f.Monic ∧ f.natDegree ≤ n}.Finite := by
  let v := fun (f : K[X]) (i : Fin (n+1)) => f.coeff i
  apply Set.Finite.of_finite_image (f := v) (Set.toFinite _)
  intro f hf g hg he
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  change f.coeff i = g.coeff i
  by_cases hi : i < n+1
  · exact congrFun he ⟨i,hi⟩
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf.2 (by omega)),
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hg.2 (by omega))]

def low (K : Type) [Field K] [Fintype K] (n : ℕ) : Finset K[X] :=
  (finite_low (K := K) n).toFinset

lemma in_low {n : ℕ} : f ∈ low K n ↔ f.Monic ∧ f.natDegree ≤ n :=
  Set.Finite.mem_toFinset _

lemma divisors {n : ℕ} (hf : f.Monic) (hd : f.natDegree = n) :
    (∑ c ∈ low K n, if c ∣ f then (c.natDegree : ℝ) * mob c else 0) = -wt f := by
  rw [← expansion hf, ← sum_filter]
  let D := (low K n).filter (fun c => c ∣ f)
  have red : (∑ c ∈ D with Squarefree c, (c.natDegree : ℝ) * mob c) =
      ∑ c ∈ D, (c.natDegree : ℝ) * mob c := by
    apply sum_subset (filter_subset _ _)
    intro c hc hn
    have hns : ¬ Squarefree c := fun h => hn (mem_filter.mpr ⟨hc,h⟩)
    rw [mob, ite_eq_right hns, mul_zero]
  rw [← red]
  symm
  refine sum_bij (fun s _ => ∏ x ∈ s, x) ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨hm,hv,hq,_⟩ := of_subset hf (mem_powerset.mp hs)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨in_low.mpr ⟨hm,
      (natDegree_le_of_dvd hv hf.ne_zero).trans_eq hd⟩,hv⟩,hq⟩
  · intro s hs t ht e
    have h1 := (of_subset hf (mem_powerset.mp hs)).2.2.2
    have h2 := (of_subset hf (mem_powerset.mp ht)).2.2.2
    exact h1.symm.trans ((congrArg primeFactors e).trans h2)
  · intro c hc
    obtain ⟨hc,hq⟩ := mem_filter.mp hc
    obtain ⟨hl,hv⟩ := mem_filter.mp hc
    have hm := (in_low.mp hl).1
    refine ⟨primeFactors c, mem_powerset.mpr ?_, prod_sq hm hq⟩
    intro x hx
    obtain ⟨mx,ix,d⟩ := (memPF hm.ne_zero).mp hx
    exact (memPF hf.ne_zero).mpr ⟨mx,ix,d.trans hv⟩
  · intro s hs
    obtain ⟨hm,_,hq,he⟩ := of_subset hf (mem_powerset.mp hs)
    rw [mob_eq hm.ne_zero hq, he, chunk]

def good (n : ℕ) (h : K[X]) : Finset K[X] :=
  (low K n).filter fun f => f.natDegree = n ∧ IsCoprime f h

lemma in_good {n : ℕ} : f ∈ good n h ↔ (f.Monic ∧ f.natDegree = n) ∧ IsCoprime f h := by
  rw [good, mem_filter, in_low]
  exact ⟨fun ⟨⟨m,_⟩,d,c⟩ => ⟨⟨m,d⟩,c⟩, fun ⟨⟨m,d⟩,c⟩ => ⟨⟨m,d.le⟩,d,c⟩⟩

lemma sum_good (n : ℕ) (h : K[X]) (u : K[X] → ℝ) :
    (∑ᶠ f : K[X], if (f.Monic ∧ f.natDegree = n) ∧ IsCoprime f h then u f else 0) =
    ∑ f ∈ good n h, u f := by
  rw [finsum_eq_sum_of_support_subset _ (s := good n h)]
  · exact sum_congr rfl fun f hf => ite_eq_left (in_good.mp hf)
  · intro f hf
    exact in_good.mpr (by
      by_contra hn
      exact hf (ite_eq_right hn))

lemma sum_corr {n : ℕ} (hh : h ≠ 0) (hd : h.natDegree < n) :
    (∑ᶠ f : K[X], if f.Monic ∧ f.natDegree = n then wt f * wt (f+h) else 0) =
    ∑ f ∈ good n h, wt f * wt (f+h) := by
  rw [finsum_eq_sum_of_support_subset _ (s := good n h)]
  · exact sum_congr rfl fun f hf => ite_eq_left (in_good.mp hf).1
  · intro f hf
    have hm : f.Monic ∧ f.natDegree = n := by
      by_contra hn
      exact hf (ite_eq_right hn)
    have hw : wt f * wt (f+h) ≠ 0 := fun hz => hf ((ite_eq_left hm).trans hz)
    exact in_good.mpr ⟨hm, cop hh (hd.trans_eq hm.2.symm)
      (left_ne_zero_of_mul hw) (right_ne_zero_of_mul hw)⟩

lemma quot_sum {n j : ℕ} (hj : j ≤ n) {c : K[X]} (hc : c ∈ good j h) :
    (∑ b ∈ good (n-j) h, wt (h+c*b)) =
    ∑ f ∈ good n h, if c ∣ f then wt (f+h) else 0 := by
  obtain ⟨⟨mc,dc⟩,cp⟩ := in_good.mp hc
  rw [← sum_filter]
  refine sum_bij (fun b _ => c*b) ?_ ?_ ?_ ?_
  · intro b hb
    obtain ⟨⟨mb,db⟩,bp⟩ := in_good.mp hb
    exact mem_filter.mpr ⟨in_good.mpr ⟨⟨mc.mul mb, by
      rw [mc.natDegree_mul mb,dc,db,Nat.add_sub_of_le hj]⟩,cp.mul_left bp⟩,
      dvd_mul_right _ _⟩
  · exact fun _ _ _ _ e => mul_left_cancel₀ mc.ne_zero e
  · intro f hf
    obtain ⟨hf,b,rfl⟩ := mem_filter.mp hf
    obtain ⟨⟨mf,df⟩,fp⟩ := in_good.mp hf
    have mb := mc.of_mul_monic_left mf
    rw [mc.natDegree_mul mb,dc] at df
    exact ⟨b,in_good.mpr ⟨⟨mb,by omega⟩,fp.of_mul_left_right⟩,rfl⟩
  · intro b _
    rw [add_comm]

lemma sum_deg (n : ℕ) (h : K[X]) (u : K[X] → ℝ) :
    (∑ j ∈ range (n+1), ∑ c ∈ good j h, u c) =
    ∑ c ∈ low K n with IsCoprime c h, u c := by
  let s := (low K n).filter fun c => IsCoprime c h
  have hm : ∀ c ∈ s, c.natDegree ∈ range (n+1) := fun c hc =>
    mem_range.mpr (Nat.lt_succ_of_le (in_low.mp (mem_filter.mp hc).1).2)
  rw [← sum_fiberwise_of_maps_to (g := natDegree) hm u]
  refine sum_congr rfl fun j hj => sum_congr ?_ fun _ _ => rfl
  ext c
  dsimp only [s]
  rw [in_good, mem_filter, mem_filter, in_low]
  have hj' := Nat.lt_succ_iff.mp (mem_range.mp hj)
  exact ⟨fun ⟨⟨m,d⟩,cp⟩ => ⟨⟨⟨m,d.trans_le hj'⟩,cp⟩,d⟩,
    fun ⟨⟨⟨m,_⟩,cp⟩,d⟩ => ⟨⟨m,d⟩,cp⟩⟩

def piece (n : ℕ) (h : K[X]) (j : ℕ) : ℝ :=
  (j : ℝ) * ∑ᶠ c : K[X], if (c.Monic ∧ c.natDegree = j) ∧ IsCoprime c h then
    mob c * (∑ᶠ b : K[X], if (b.Monic ∧ b.natDegree = n-j) ∧ IsCoprime b h
      then wt (h+c*b) else 0) else 0

def entry (h c f : K[X]) : ℝ :=
  (if c ∣ f then (c.natDegree : ℝ) * mob c else 0) * wt (f+h)

lemma piece_eq {n j : ℕ} (hj : j ≤ n) (h : K[X]) :
    piece n h j = ∑ c ∈ good j h, ∑ f ∈ good n h, entry h c f := by
  unfold piece
  rw [sum_good j h (fun c => mob c * (∑ᶠ b : K[X],
    if (b.Monic ∧ b.natDegree = n-j) ∧ IsCoprime b h then wt (h+c*b) else 0)), mul_sum]
  refine sum_congr rfl fun c hc => ?_
  rw [sum_good (n-j) h (fun b => wt (h+c*b)), quot_sum hj hc, mul_sum, mul_sum]
  refine sum_congr rfl fun f _ => ?_
  rw [entry, (in_good.mp hc).1.2]
  by_cases hv : c ∣ f
  · rw [ite_eq_left hv, ite_eq_left hv, mul_assoc]
  · simp [hv]

lemma row {n : ℕ} (hf : f ∈ good n h) :
    (∑ c ∈ low K n with IsCoprime c h, entry h c f) = -(wt f * wt (f+h)) := by
  obtain ⟨⟨mf,df⟩,cp⟩ := in_good.mp hf
  trans ∑ c ∈ low K n, entry h c f
  · apply sum_subset (filter_subset _ _)
    intro c hc hn
    have nd : ¬ c ∣ f := by
      rintro ⟨b,rfl⟩
      exact hn (mem_filter.mpr ⟨hc,cp.of_mul_left_left⟩)
    rw [entry, ite_eq_right nd, zero_mul]
  · unfold entry
    rw [← sum_mul, divisors mf df, neg_mul]

lemma total {n : ℕ} (h : K[X]) :
    (∑ j ∈ range (n+1), piece n h j) =
      -(∑ f ∈ good n h, wt f * wt (f+h)) := by
  trans ∑ j ∈ range (n+1), ∑ c ∈ good j h, ∑ f ∈ good n h, entry h c f
  · exact sum_congr rfl fun j hj => piece_eq (Nat.lt_succ_iff.mp (mem_range.mp hj)) h
  rw [sum_deg n h (fun c => ∑ f ∈ good n h, entry h c f), sum_comm, ← sum_neg_distrib]
  exact sum_congr rfl fun f hf => row hf

end TGS
end

open TGS

theorem Conjectures.Goldbach.TgfqtSplit : (by
  classical
  exact
    ∀ (K : Type) [Field K] [Fintype K],
    let q : ℝ := Fintype.card K
    let M := fun (n : ℕ) (f : Polynomial K) => f.Monic ∧ f.natDegree = n
    let L := fun (f : Polynomial K) => ∑ᶠ P : Polynomial K, if P.Monic ∧ Irreducible P ∧ ∃ a : ℕ, 0 < a ∧ f = P ^ a then (P.natDegree : ℝ) else 0
    let mu := fun (f : Polynomial K) => if Squarefree f then (-1 : ℝ) ^ Set.ncard {P : Polynomial K | P.Monic ∧ Irreducible P ∧ P ∣ f} else 0
    let term := fun (n : ℕ) (h : Polynomial K) (j : ℕ) =>
      (j : ℝ) * ∑ᶠ C : Polynomial K, if M j C ∧ IsCoprime C h then
        mu C * (∑ᶠ b : Polynomial K, if M (n-j) b ∧ IsCoprime b h then L (h+C*b) else 0)
      else 0
    ∀ (n : ℕ) (h : Polynomial K), h ≠ 0 → h.natDegree < n →
    (∑ᶠ f : Polynomial K, if M n f then L f * L (f + h) else 0) = -(∑ j ∈ Finset.range (n+1), term n h j)) := by
  intro K _ _ q M L mu term n h hh hd
  change (∑ᶠ f : K[X], if f.Monic ∧ f.natDegree = n then wt f * wt (f+h) else 0) =
    -(∑ j ∈ range (n+1), piece n h j)
  rw [sum_corr hh hd, total, neg_neg]
