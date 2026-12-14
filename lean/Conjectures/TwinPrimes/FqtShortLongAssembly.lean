import Mathlib
import Conjectures.TwinPrimes.FqtBezoutUnitsAndProgressionAvg

/- Short and long divisors as in Lichtman, Theorem 1.
   The basic polynomial and Mangoldt lemmas are from the verified
   FqtBezoutUnitsAndProgressionAvg by susuqqim. -/
open FqtBezoutUnitsAndProgressionAvgAux
open Polynomial Finset
open scoped Classical
namespace FqtAssembly
noncomputable section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def mu (g : F[X]) := if Squarefree g then (-1 : ℤ) ^ (primes g).card else 0
def phi (g : F[X]) : ℝ := (sel (low g.natDegree) (fun b => IsCoprime b g)).card
def units (j : ℕ) (h : F[X]) := sel (mon j) (fun g => IsCoprime g h)
def cut (n : ℕ) := 101 * n / 200

lemma radData {f : F[X]} (hf : f ≠ 0) {s : Finset F[X]} (hs : s ⊆ primes f) :
    (s.prod id).Monic ∧ s.prod id ∣ f ∧ Squarefree (s.prod id) ∧
    primes (s.prod id) = s ∧ (s.prod id).natDegree = s.sum natDegree := by
  have hp := fun P hP => (mem_primes_iff hf).mp (hs (x := P) hP)
  have hm : ∀ P ∈ s, (id P).Monic := fun P hP => (hp P hP).1
  have hc : (s : Set F[X]).Pairwise (Function.onFun IsCoprime id) := by
    intro P hP Q hQ hne
    apply (hp P hP).2.1.coprime_iff_not_dvd.mpr
    intro hd
    exact hne (monic_eq_of_irreducible_dvd_pow (hp Q hQ).1 (hp Q hQ).2.1
      (hp P hP).1 (hp P hP).2.1 (a := 1) (by simpa using hd))
  have hm' := monic_prod_of_monic s id hm
  refine ⟨hm', prod_dvd_of_coprime hc (fun i hi => (hp i hi).2.2),
    squarefree_prod_of_pairwise_isCoprime (fun _ ha _ hb hne => (hc ha hb hne).isRelPrime)
      (fun i hi => (hp i hi).2.1.squarefree), ?_, natDegree_prod_of_monic s id hm⟩
  ext P
  rw [mem_primes_iff hm'.ne_zero]
  constructor
  · rintro ⟨hmP,hi,hd⟩
    obtain ⟨Q,hQ,hPQ⟩ := (UniqueFactorizationMonoid.irreducible_iff_prime.mp hi).dvd_finsetProd_iff id |>.mp hd
    have e := monic_eq_of_irreducible_dvd_pow (hp Q hQ).1 (hp Q hQ).2.1 hmP hi
      (a := 1) (by simpa using hPQ)
    exact e.symm ▸ hQ
  · intro hP
    exact ⟨(hp P hP).1,(hp P hP).2.1, dvd_prod_of_mem id hP⟩

lemma recover {f : F[X]} (hf : f.Monic) (hs : Squarefree f) :
    f = (primes f).prod id := by
  obtain ⟨hm,hd,_,_,he⟩ := radData hf.ne_zero (Subset.refl (primes f))
  apply eq_of_monic_of_dvd_of_natDegree_le hm hf hd
  rw [he]
  calc
    _ = _ := (sum_vp_mul_natDegree _ f hf rfl).symm
    _ ≤ _ := by
      apply sum_le_sum
      intro P hP
      obtain ⟨hmP,hi,_⟩ := (mem_primes_iff hf.ne_zero).mp hP
      have hb : vp P f ≤ 1 := by
        by_contra! h
        apply hi.not_isUnit
        apply hs P
        rw [← sq]
        exact (pow_dvd_iff_le_vp hmP hi hf.ne_zero 2).mpr h
      simpa using Nat.mul_le_mul_right P.natDegree hb

lemma subset_sum {f : F[X]} (hf : f.Monic) :
    (primes f).powerset.sum (fun t => (-1 : ℝ)^t.card * (t.sum natDegree : ℕ)) = -Λ f := by
  by_cases he : primes f = ∅
  · simp [Λ, he]
  obtain ⟨P,hP⟩ := nonempty_iff_ne_empty.mpr he
  obtain ⟨hm,hi,_⟩ := (mem_primes_iff hf.ne_zero).mp hP
  let s := (primes f).erase P
  have hn : P ∉ s := notMem_erase _ _
  have heq : primes f = insert P s := (insert_erase hP).symm
  by_cases hs : s = ∅
  · have hh : primes f = {P} := by simpa [hs] using heq
    have h := sum_vp_mul_natDegree _ f hf rfl
    rw [hh, sum_singleton] at h
    have ha := vp_pos_of_mem_primes hf.ne_zero hP
    have hd := (pow_dvd_iff_le_vp hm hi hf.ne_zero (vp P f)).mpr le_rfl
    have hx := eq_of_monic_of_dvd_of_natDegree_le (hm.pow _) hf hd (by rw [natDegree_pow, h])
    have hl : Λ f = (P.natDegree : ℝ) := (congrArg Λ hx).trans (lambda_pow hm hi ha)
    rw [hl, heq, sum_powerset_insert hn]
    simp [hs]
  have hz : Λ f = 0 := by
    apply lambda_eq_zero_of_not_prime_pow
    rintro ⟨Q,hQ,hir,a,ha,rfl⟩
    rw [primes_pow hQ hir ha,mem_singleton] at hP
    subst Q
    apply hs
    simp [s,primes_pow hQ hir ha]
  have hzero : ∑ t ∈ s.powerset, (-1 : ℝ)^t.card = 0 := by
    obtain ⟨i,hi'⟩ := nonempty_iff_ne_empty.mpr hs
    simpa only [prod_one_add, prod_const] using
      (prod_eq_zero (f := fun _ : F[X] => 1 + (-1 : ℝ)) hi' (by norm_num))
  rw [hz, neg_zero, heq, sum_powerset_insert hn, ← sum_add_distrib]
  calc
    _ = ∑ t ∈ s.powerset, (-1 : ℝ)^t.card * -(P.natDegree : ℝ) := by
      apply sum_congr rfl
      intro t ht
      have ht' : P ∉ t := fun h => hn (mem_powerset.mp ht h)
      rw [card_insert_of_notMem ht',sum_insert ht',pow_succ,Nat.cast_add]
      ring
    _ = 0 := by rw [← sum_mul, hzero, zero_mul]

lemma expansion {f : F[X]} (hf : f.Monic) :
    (Icc 1 f.natDegree).sum (fun j => (j : ℝ) *
      ((sel (mon j) (fun g => g ∣ f)).sum fun g => (mu g : ℝ))) = -Λ f := by
  let u := fun j => sel (mon j) (fun g => g ∣ f)
  let d := (Icc 0 f.natDegree).biUnion u
  have mem : ∀ g, g ∈ d ↔ g.Monic ∧ g ∣ f := by
    intro g
    simp only [d, u, mem_biUnion, mem_Icc, mem_sel, mem_mon_iff]
    exact ⟨fun ⟨_,_,⟨h,_⟩,hd⟩ => ⟨h,hd⟩,
      fun ⟨h,hd⟩ => ⟨_,⟨Nat.zero_le _,natDegree_le_of_dvd hd hf.ne_zero⟩,⟨h,rfl⟩,hd⟩⟩
  have hdis : ∀ i ∈ Icc 0 f.natDegree, ∀ j ∈ Icc 0 f.natDegree, i ≠ j → Disjoint (u i) (u j) := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro g hi hj
    exact hij ((mem_mon_iff.mp (mem_sel.mp hi).1).2.symm.trans (mem_mon_iff.mp (mem_sel.mp hj).1).2)
  let w := fun g : F[X] => (mu g : ℝ) * g.natDegree
  calc
    _ = d.sum w := by
      unfold d
      rw [sum_biUnion hdis]
      apply sum_subset_zero_on_sdiff
      · exact Icc_subset_Icc (by omega) le_rfl
      · intro i hi
        have hi' := mem_sdiff.mp hi
        simp only [mem_Icc] at hi'
        have : i = 0 := by omega
        apply sum_eq_zero
        intro g hg
        simp [w,(mem_mon_iff.mp (mem_sel.mp hg).1).2,this]
      · intro i _
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro g hg
        simp [w, (mem_mon_iff.mp (mem_sel.mp hg).1).2, mul_comm]
    _ = (sel d Squarefree).sum w := by
      symm
      apply sum_subset (fun g hg => (mem_sel.mp hg).1)
      intro g hg hn
      have hs : ¬ Squarefree g := fun h => hn (mem_sel.mpr ⟨hg,h⟩)
      simp [w,mu,hs]
    _ = _ := by
      rw [← subset_sum hf]
      have ht : ∀ g ∈ sel d Squarefree, primes g ⊆ primes f := by
        intro g hg P hP
        obtain ⟨h,hd⟩ := (mem g).mp (mem_sel.mp hg).1
        obtain ⟨h1,h2,h3⟩ := (mem_primes_iff h.ne_zero).mp hP
        exact (mem_primes_iff hf.ne_zero).mpr ⟨h1,h2,h3.trans hd⟩
      refine sum_bij' (fun g _ => primes g) (fun t _ => t.prod id)
        (fun g hg => mem_powerset.mpr (ht g hg)) ?_ ?_ ?_ ?_
      · intro t h
        obtain ⟨hm,hd,hs,_⟩ := radData hf.ne_zero (mem_powerset.mp h)
        exact mem_sel.mpr ⟨(mem _).mpr ⟨hm,hd⟩,hs⟩
      · intro g hg
        exact (recover ((mem g).mp (mem_sel.mp hg).1).1 (mem_sel.mp hg).2).symm
      · intro t h
        exact (radData hf.ne_zero (mem_powerset.mp h)).2.2.2.1
      · intro g hg
        have hr := recover ((mem g).mp (mem_sel.mp hg).1).1 (mem_sel.mp hg).2
        have he := (congrArg natDegree hr).trans (radData hf.ne_zero (ht g hg)).2.2.2.2
        simp only [w,mu, if_pos (mem_sel.mp hg).2, he, Int.cast_pow, Int.cast_neg, Int.cast_one]

lemma mem_units {j : ℕ} {g h : F[X]} :
    g ∈ units j h ↔ (g.Monic ∧ g.natDegree = j) ∧ IsCoprime g h := by
  rw [units,mem_sel,mem_mon_iff]

lemma shift_mem {f h : F[X]} {n : ℕ} (hf : f ∈ mon n) (hh : h.natDegree < n) :
    f + h ∈ mon n := by
  obtain ⟨hm,he⟩ := mem_mon_iff.mp hf
  have hl := hh.trans_eq he.symm
  exact mem_mon_iff.mpr ⟨hm.add_of_left (degree_lt_degree hl),
    (natDegree_add_eq_left_of_natDegree_lt hl).trans he⟩

lemma factors {g h : F[X]} {j n : ℕ} (hj : j ≤ n) (hg : g ∈ units j h) :
    ((sel (units n h) (fun f => g ∣ f)).sum fun f => Λ (f + h)) =
    (units (n-j) h).sum fun B => Λ (h + g * B) := by
  obtain ⟨⟨hm,he⟩,hc⟩ := mem_units.mp hg
  symm
  refine sum_bij (fun B _ => g * B) ?_ ?_ ?_ ?_
  · intro B hB
    obtain ⟨⟨hb,hd⟩,hc'⟩ := mem_units.mp hB
    exact mem_sel.mpr ⟨mem_units.mpr ⟨⟨hm.mul hb,by
      rw [natDegree_mul hm.ne_zero hb.ne_zero, he, hd]; omega⟩,hc.mul_left hc'⟩,dvd_mul_right _ _⟩
  · exact fun _ _ _ _ e => mul_left_cancel₀ hm.ne_zero e
  · intro f hf
    obtain ⟨hx,B,rfl⟩ := mem_sel.mp hf
    obtain ⟨⟨hm',he'⟩,hc'⟩ := mem_units.mp hx
    have hb := hm.of_mul_monic_left hm'
    rw [natDegree_mul hm.ne_zero hb.ne_zero,he] at he'
    exact ⟨B,mem_units.mpr ⟨⟨hb,by omega⟩,(IsCoprime.mul_left_iff.mp hc').2⟩,rfl⟩
  · intro B _
    rw [add_comm]

def piece (n : ℕ) (h : F[X]) (j : ℕ) : ℝ := (j : ℝ) * ((units j h).sum fun g =>
    (mu g : ℝ) * ((units (n-j) h).sum fun B => Λ (h + g * B)))

lemma split_sum (n : ℕ) (h : F[X]) :
    (Icc 1 n).sum (piece n h) = -((units n h).sum fun f => Λ f * Λ (f+h)) := by
  calc
    _ = ∑ j ∈ Icc 1 n, ∑ f ∈ units n h, (j : ℝ) *
          ((sel (mon j) (fun g => g ∣ f)).sum fun g => (mu g : ℝ)) * Λ (f+h) := by
      apply sum_congr rfl
      intro j hj
      unfold piece
      conv_rhs =>
        simp only [mul_assoc]
        rw [← Finset.mul_sum]
      congr 1
      have key (f : F[X]) (hf : f ∈ units n h) :
          sel (mon j) (fun g => g ∣ f) = sel (units j h) (fun g => g ∣ f) := by
        ext g
        simp only [units,mem_sel]
        exact ⟨fun ⟨h1,hd⟩ => ⟨⟨h1,(mem_units.mp hf).2.of_isCoprime_of_dvd_left hd⟩,hd⟩,
          fun ⟨h1,hd⟩ => ⟨h1.1,hd⟩⟩
      calc
        _ = ∑ g ∈ units j h, ∑ f ∈ units n h, if g ∣ f then (mu g : ℝ) * Λ (f+h) else 0 := by
          apply sum_congr rfl
          intro g hg
          rw [← factors (mem_Icc.mp hj).2 hg, Finset.mul_sum]
          unfold sel
          rw [sum_filter]
        _ = _ := by
          rw [sum_comm]
          apply sum_congr rfl
          intro f hf
          rw [key f hf, Finset.sum_mul]
          unfold sel
          rw [sum_filter]
    _ = _ := by
      rw [sum_comm,←sum_neg_distrib]
      apply sum_congr rfl
      intro f hf
      obtain ⟨⟨hm,he⟩,_⟩ := mem_units.mp hf
      rw [← Finset.sum_mul,← he, expansion hm, neg_mul]

lemma box {α : Type} (s : Finset α) (w : α → ℝ) {M K : ℝ} (hM : 0 ≤ M)
    (hK : (s.card : ℝ) ≤ K) (hw : ∀ a ∈ s, |w a| ≤ M) : |s.sum w| ≤ K*M := by
  apply (abs_sum_le_sum_abs w s).trans
  apply (sum_le_card_nsmul s _ _ hw).trans
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hK hM

lemma power {f : F[X]} (hn : Λ f ≠ 0) :
    ∃ P : F[X], P.Monic ∧ Irreducible P ∧ ∃ a : ℕ, 1 ≤ a ∧ f = P ^ a := by
  by_contra hh
  exact hn (lambda_eq_zero_of_not_prime_pow hh)

lemma lambda_bound {f : F[X]} {n : ℕ} (hf : f ∈ mon n) : |Λ f| ≤ n := by
  by_cases hz : Λ f = 0
  · simp [hz]
  obtain ⟨P,hm,hi,a,ha,rfl⟩ := power hz
  rw [lambda_pow hm hi ha,abs_of_nonneg (Nat.cast_nonneg _)]
  have h := (mem_mon_iff.mp hf).2
  rw [natDegree_pow] at h
  exact_mod_cast (Nat.le_mul_of_pos_left P.natDegree ha).trans_eq h

def bad (n : ℕ) (h : F[X]) :=
  (primes (normalize h)).image fun P => P ^ (n / P.natDegree)

lemma bad_count {h : F[X]} {n : ℕ} (hh : h ≠ 0) (hlt : h.natDegree < n) :
    (bad n h).card ≤ n := by
  apply card_image_le.trans
  have hm := monic_normalize hh
  calc
    _ = ∑ _ ∈ primes (normalize h), 1 := by simp
    _ ≤ ∑ P ∈ primes (normalize h), vp P (normalize h) * P.natDegree := by
      apply sum_le_sum
      intro P hp
      exact Nat.mul_pos (vp_pos_of_mem_primes hm.ne_zero hp)
        (irreducible_natDegree_pos ((mem_primes_iff hm.ne_zero).mp hp).2.1)
    _ = h.natDegree := sum_vp_mul_natDegree _ _ hm natDegree_normalize
    _ ≤ _ := hlt.le

lemma bad_mem {f h : F[X]} {n : ℕ} (hf : f ∈ mon n) (hh : h ≠ 0)
    (hc : ¬ IsCoprime f h) (hz : Λ f ≠ 0) : f ∈ bad n h := by
  obtain ⟨P,hm,hi,a,ha,rfl⟩ := power hz
  have hdeg := (mem_mon_iff.mp hf).2
  rw [natDegree_pow] at hdeg
  have hd : P ∣ h := by
    by_contra h'
    exact hc ((hi.coprime_iff_not_dvd.mpr h').pow_left)
  refine mem_image.mpr ⟨P,(mem_primes_iff (monic_normalize hh).ne_zero).mpr
    ⟨hm,hi,dvd_normalize_iff.mpr hd⟩,?_⟩
  have he := Nat.eq_div_of_mul_eq_left (Nat.ne_of_gt (irreducible_natDegree_pos hi)) hdeg
  exact congrArg (fun b => P ^ b) he.symm

lemma restrict_error {n : ℕ} {h : F[X]} (hh : h ≠ 0) (hlt : h.natDegree < n)
    {s t : Finset F[X]} (hs : s ⊆ mon n) (ht : t ⊆ s)
    (hc : ∀ f ∈ s, IsCoprime f h → f ∈ t) {w : F[X] → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hw : ∀ f ∈ mon n, |w f| ≤ M) (hz : ∀ f, Λ f = 0 → w f = 0) :
    |t.sum w - s.sum w| ≤ n * M := by
  rw [abs_sub_comm,← eq_sub_iff_add_eq.mpr (sum_sdiff (f := w) ht)]
  let r := sel (s \ t) (fun f => Λ f ≠ 0)
  have he : r.sum w = (s \ t).sum w := by
    apply sum_subset (fun f hf => (mem_sel.mp hf).1)
    intro f hf hn
    exact hz f (by by_contra h; exact hn (mem_sel.mpr ⟨hf,h⟩))
  rw [← he]
  apply box _ _ hM _ (fun f hf => hw f (hs (mem_sdiff.mp (mem_sel.mp hf).1).1))
  suffices r ⊆ bad n h from by exact_mod_cast (card_le_card this).trans (bad_count hh hlt)
  intro f hf
  obtain ⟨hf',hn⟩ := mem_sel.mp hf
  obtain ⟨hfs,hft⟩ := mem_sdiff.mp hf'
  exact bad_mem (hs hfs) hh (fun h' => hft (hc f hfs h')) hn

def ap (n : ℕ) (g h : F[X]) :=
  (sel (mon n) (fun G => g ∣ G - h)).sum Λ

lemma ap_error {n j : ℕ} {h g : F[X]} (hh : h ≠ 0) (hlt : h.natDegree < n)
    (hj : j ≤ n) (hg : g ∈ units j h) :
    |((units (n-j) h).sum fun B => Λ (h + g * B)) - ap n g h| ≤ (n : ℝ)^2 := by
  have he : ap n g h = (sel (mon n) (fun f => g ∣ f)).sum (fun f => Λ (f + h)) := by
    symm
    refine sum_bij (fun f _ => f + h) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro f hf
      obtain ⟨hf',hd⟩ := mem_sel.mp hf
      exact mem_sel.mpr ⟨shift_mem hf' hlt,by simpa using hd⟩
    · exact fun _ _ _ _ e => add_right_cancel e
    · intro G hG
      obtain ⟨hG',hd⟩ := mem_sel.mp hG
      have hneg : (-h).natDegree < n := by simpa using hlt
      exact ⟨G-h,mem_sel.mpr ⟨by simpa [sub_eq_add_neg] using shift_mem hG' hneg,hd⟩,
        sub_add_cancel _ _⟩
  rw [← factors hj hg,he,sq]
  let s := sel (mon n) (fun f => g ∣ f)
  let t := sel (units n h) (fun f => g ∣ f)
  have ht : t ⊆ s := by
    intro f hf
    obtain ⟨hf',hd⟩ := mem_sel.mp hf
    exact mem_sel.mpr ⟨(mem_sel.mp hf').1,hd⟩
  rw [abs_sub_comm,← eq_sub_iff_add_eq.mpr (sum_sdiff (f := fun f => Λ (f+h)) ht)]
  let r := sel (s \ t) (fun f => Λ (f+h) ≠ 0)
  have hr : r.sum (fun f => Λ (f+h)) = (s \ t).sum (fun f => Λ (f+h)) := by
    apply sum_subset (fun f hf => (mem_sel.mp hf).1)
    intro f hf hn
    by_contra h'
    exact hn (mem_sel.mpr ⟨hf,h'⟩)
  rw [← hr]
  apply box _ _ (Nat.cast_nonneg _) _
    (fun f hf => lambda_bound (shift_mem (mem_sel.mp (mem_sdiff.mp (mem_sel.mp hf).1).1).1 hlt))
  have hsub : Set.MapsTo (fun f => f+h) (r : Set F[X]) ↑(bad n h) := by
    intro f hf
    obtain ⟨hf',hz⟩ := mem_sel.mp hf
    obtain ⟨hfs,hft⟩ := mem_sdiff.mp hf'
    obtain ⟨hfm,hd⟩ := mem_sel.mp hfs
    apply bad_mem (shift_mem hfm hlt) hh _ hz
    intro hc
    apply hft
    exact mem_sel.mpr ⟨mem_sel.mpr ⟨hfm,by simpa using hc.add_mul_left_left (-1 : F[X])⟩,hd⟩
  exact_mod_cast (card_le_card_of_injOn _ hsub (fun _ _ _ _ e => add_right_cancel e)).trans (bad_count hh hlt)

def mainTerm (h : F[X]) (j : ℕ) : ℝ :=
  (j : ℝ) * ((units j h).sum fun g => (mu g : ℝ) / phi g)

lemma cut_le (n : ℕ) : cut n ≤ n := by unfold cut; omega

lemma real_cut {n j : ℕ} (hj : j ≤ cut n) : 3 * (j : ℝ) ≤ 2 * (n : ℝ) := by
  exact_mod_cast (show 3 * j ≤ 2 * n by unfold cut at hj; omega)

lemma single_error {n j : ℕ} {h g : F[X]} (hh : h ≠ 0) (hlt : h.natDegree < n)
    (hj : j ≤ cut n) (hg : g ∈ units j h)
    {q δ A d : ℝ} (hq : 1 ≤ q) (hA : 0 < A) (hd : 0 < d) (hd1 : d ≤ 1/4)
    (hd2 : 3*d ≤ δ)
    (hap : Squarefree g → |ap n g h - q ^ n / phi g| ≤ A * q ^ ((1-δ)*((n : ℝ)-j))) :
    |(mu g : ℝ) * ((units (n-j) h).sum fun B => Λ (h + g * B)) -
        (mu g : ℝ) / phi g * q ^ n| ≤
      (1+A) * (n : ℝ)^2 * q ^ ((1-d)*(n : ℝ)-j) := by
  have hq0 : 0 < q := by linarith
  by_cases hs : Squarefree g
  · have he : |(mu g : ℝ)| = 1 := by simp [mu,hs,abs_pow]
    rw [div_mul_eq_mul_div, mul_div_assoc,←mul_sub,abs_mul,he,one_mul]
    apply (abs_sub_le _ (ap n g h) _).trans
    apply (add_le_add (ap_error hh hlt (hj.trans (cut_le n)) hg) (hap hs)).trans
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hnj := real_cut hj
    let r := (1-d)*(n : ℝ)-j
    have hr : 0 ≤ r := by unfold r; nlinarith
    have hr' : (1-δ)*((n : ℝ)-j) ≤ r := by
      have h1 : 0 ≤ (n : ℝ) - j := by linarith
      have h2 := mul_le_mul_of_nonneg_right hd2 h1
      have h3 := mul_le_mul_of_nonneg_left hnj hd.le
      unfold r
      linarith
    calc
      _ ≤ (n : ℝ)^2 * q^r + A * ((n : ℝ)^2 * q^r) := by
        apply add_le_add
        · exact le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_rpow hq hr)
        · apply mul_le_mul_of_nonneg_left _ hA.le
          apply (Real.rpow_le_rpow_of_exponent_le hq hr').trans
          exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hn)
      _ = _ := by unfold r; ring
  · simp only [mu,ite_eq_right hs,Int.cast_zero,zero_mul,zero_div,sub_self,abs_zero]
    positivity

lemma short_error {n : ℕ} {h : F[X]} (hh : h ≠ 0) (hlt : h.natDegree < n)
    {q δ A d : ℝ} (hcard : q = (Fintype.card F : ℝ)) (hq : 1 ≤ q)
    (hA : 0 < A) (hd : 0 < d) (hd1 : d ≤ 1/4) (hd2 : 3*d ≤ δ)
    (hap : ∀ g : F[X], g.Monic → Squarefree g → 1 ≤ g.natDegree →
      g.natDegree ≤ cut n → IsCoprime h g →
      |ap n g h - q ^ n / phi g| ≤ A * q ^ ((1-δ)*((n : ℝ)-g.natDegree))) :
    |(Icc 1 (cut n)).sum (piece n h) -
      (Icc 1 (cut n)).sum (mainTerm h) * q^n| ≤ (1+A) * (n : ℝ)^4 * q ^ ((1-d)*(n : ℝ)) := by
  have hq0 : 0 < q := by linarith
  rw [Finset.sum_mul,← sum_sub_distrib]
  have hk : ((Icc 1 (cut n)).card : ℝ) ≤ n := by
    exact_mod_cast (show (Icc 1 (cut n)).card ≤ n by rw [Nat.card_Icc]; have := cut_le n; omega)
  let M := (1+A) * (n : ℝ)^2
  have hM : 0 ≤ M := by unfold M; positivity
  let r := (1-d)*(n : ℝ)
  calc
    _ ≤ (n : ℝ) * (n * (M * q ^ r)) := by
      apply box _ _ (by positivity) hk
      intro j hj
      obtain ⟨hj1,hj2⟩ := mem_Icc.mp hj
      have hjn := hj2.trans (cut_le n)
      have hjr : (j : ℝ) ≤ n := by exact_mod_cast hjn
      unfold piece mainTerm
      rw [mul_assoc,←mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg j),
        Finset.sum_mul,← sum_sub_distrib]
      apply mul_le_mul hjr _ (abs_nonneg _) (Nat.cast_nonneg n)
      have hc : ((units j h).card : ℝ) ≤ q ^ j := by
        rw [hcard]
        exact_mod_cast (card_le_card (show units j h ⊆ mon j from
          fun _ h' => (mem_sel.mp h').1)).trans_eq (card_mon j)
      have he : M * q ^ r = q ^ j * (M * q ^ (r - j)) := by
        rw [← Real.rpow_natCast q j]
        rw [mul_left_comm, ←Real.rpow_add hq0, add_sub_cancel]
      rw [he]
      apply box _ _ (by positivity) hc
      intro g hg
      obtain ⟨⟨hm,he'⟩,hco⟩ := mem_units.mp hg
      apply single_error hh hlt hj2 hg hq hA hd hd1 hd2
      intro hs
      simpa only [he'] using hap g hm hs (by omega) (by omega) hco.symm
    _ = _ := by unfold M r; ring

def powers (F : Type) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) : Finset F[X] :=
  (Icc 1 (n/2)).biUnion fun j => (mon j).image (fun P => P ^ (n / j))

lemma powers_card (n : ℕ) :
    (powers F n).card ≤ n * (Fintype.card F) ^ (n/2) := by
  unfold powers
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _ ∈ Icc 1 (n/2), (Fintype.card F) ^ (n/2) := by
      apply sum_le_sum
      intro j hj
      exact card_image_le.trans ((card_mon j).trans_le
        (Nat.pow_le_pow_right Fintype.card_pos (mem_Icc.mp hj).2))
    _ ≤ _ := by
      rw [sum_const, smul_eq_mul, Nat.card_Icc]
      exact Nat.mul_le_mul_right _ (by omega)

lemma proper_mem {f : F[X]} {n : ℕ} (hf : f ∈ mon n)
    (hi : ¬ Irreducible f) (hz : Λ f ≠ 0) : f ∈ powers F n := by
  obtain ⟨P,hm,hp,a,ha,rfl⟩ := power hz
  have h2 : 2 ≤ a := by
    by_contra! h
    have : a = 1 := by omega
    exact hi (by simpa [this] using hp)
  have hdeg := (mem_mon_iff.mp hf).2
  rw [natDegree_pow] at hdeg
  have hpos := irreducible_natDegree_pos hp
  have hl := (Nat.mul_le_mul_right P.natDegree h2).trans_eq hdeg
  have he := Nat.eq_div_of_mul_eq_left (Nat.ne_of_gt hpos) hdeg
  apply mem_biUnion.mpr
  refine ⟨P.natDegree,mem_Icc.mpr ⟨hpos,by omega⟩,?_⟩
  exact mem_image.mpr ⟨P,mem_mon_iff.mpr ⟨hm,rfl⟩,congrArg (fun b => P ^ b) he.symm⟩

lemma lambda_prime {f : F[X]} {n : ℕ} (hf : f ∈ mon n)
    (hi : Irreducible f) : Λ f = (n : ℝ) := by
  obtain ⟨hm,hd⟩ := mem_mon_iff.mp hf
  simpa only [pow_one,hd] using lambda_pow hm hi (a := 1) le_rfl

def corr (n : ℕ) (h : F[X]) :=
  (mon n).sum (fun f => Λ f * Λ (f+h))
def countPairs (n : ℕ) (h : F[X]) : ℝ :=
  (sel (mon n) (fun f => Irreducible f ∧ Irreducible (f + h))).card

lemma corr_bound {n : ℕ} {f h : F[X]} (hlt : h.natDegree < n) (hf : f ∈ mon n) :
    |Λ f * Λ (f+h)| ≤ (n : ℝ)^2 := by
  rw [abs_mul,sq]
  exact mul_le_mul (lambda_bound hf) (lambda_bound (shift_mem hf hlt)) (abs_nonneg _) (by positivity)

lemma count_error {n : ℕ} {h : F[X]} (hlt : h.natDegree < n) :
    |countPairs n h * (n : ℝ)^2 - corr n h| ≤
      2 * (n : ℝ)^3 * (Fintype.card F : ℝ)^(n/2) := by
  let t := sel (mon n) (fun f => Irreducible f ∧ Irreducible (f+h))
  let w := fun f : F[X] => Λ f * Λ (f+h)
  have ht : t ⊆ mon n := fun f hf => (mem_sel.mp hf).1
  have he : countPairs n h * (n : ℝ)^2 = t.sum w := by
    calc
      _ = ∑ _ ∈ t, (n : ℝ)^2 := by rw [sum_const,nsmul_eq_mul];rfl
      _ = _ := by
        apply sum_congr rfl
        intro f hf
        obtain ⟨hfm,h1,h2⟩ := mem_sel.mp hf
        unfold w
        rw [lambda_prime hfm h1, lambda_prime (shift_mem hfm hlt) h2,sq]
  change |countPairs n h * (n : ℝ)^2 - (mon n).sum w| ≤ _
  rw [he,abs_sub_comm,←eq_sub_iff_add_eq.mpr (sum_sdiff (f := w) ht)]
  let u := sel (mon n \ t) (fun f => w f ≠ 0)
  have hu : u.sum w = (mon n \ t).sum w := by
    apply sum_subset (fun f hf => (mem_sel.mp hf).1)
    intro f hf hn
    by_contra h'
    exact hn (mem_sel.mpr ⟨hf,h'⟩)
  have hsub : u ⊆ powers F n ∪ (powers F n).image (fun f => f-h) := by
    intro f hf
    obtain ⟨hf',hz⟩ := mem_sel.mp hf
    obtain ⟨hm,hnt⟩ := mem_sdiff.mp hf'
    obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp hz
    by_cases hi : Irreducible f
    · have hn : ¬ Irreducible (f+h) := fun hh => hnt (mem_sel.mpr ⟨hm,hi,hh⟩)
      exact mem_union_right _ (mem_image.mpr ⟨f+h, proper_mem (shift_mem hm hlt) hn h2,add_sub_cancel_right _ _⟩)
    · exact mem_union_left _ (proper_mem hm hi h1)
  have hcard : u.card ≤ 2 * (n * Fintype.card F ^ (n/2)) := by
    rw [two_mul]
    exact (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add (powers_card _) (card_image_le.trans (powers_card _))))
  rw [← hu]
  calc
    _ ≤ 2 * ((n : ℝ) * (Fintype.card F : ℝ)^(n/2)) * (n : ℝ)^2 := by
      apply box _ _ (sq_nonneg _) (by exact_mod_cast hcard)
      exact fun f hf => corr_bound hlt (mem_sdiff.mp (mem_sel.mp hf).1).1
    _ = _ := by ring

lemma absorb {q d K : ℝ} (hq : 1 < q) (hd : 0 < d) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      K * (n : ℝ)^4 * q ^ ((1-d)*(n : ℝ)) ≤ C * q ^ ((1-d/2)*(n : ℝ)) := by
  have hq0 : 0 < q := by linarith
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one 4
    (Real.rpow_pos_of_pos hq0 (-(d/2))).le
    (Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith))
  obtain ⟨L,hL⟩ := ht.bddAbove_range
  refine ⟨K * max 1 L, by positivity, ?_⟩
  intro n
  have h : (n : ℝ)^4 * (q ^ (-(d/2)))^n ≤ max 1 L :=
    (hL (Set.mem_range_self n)).trans (le_max_right _ _)
  calc
    _ = K * ((n : ℝ)^4 * (q ^ (-(d/2)))^n) * q ^ ((1-d/2)*(n : ℝ)) := by
      rw [← Real.rpow_mul_natCast hq0.le, mul_assoc K, mul_assoc K, mul_assoc ((n : ℝ)^4),
        ←Real.rpow_add hq0,show -(d/2)*(n : ℝ)+(1-d/2)*(n : ℝ) = (1-d)*(n : ℝ) by ring]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hK.le) (by positivity)

lemma split_cut (n : ℕ) (h : F[X]) :
    (Icc 1 (cut n)).sum (piece n h) + (Icc (cut n+1) n).sum (piece n h) =
    -((units n h).sum fun f => Λ f * Λ (f+h)) := by
  have he (a b : ℕ) : Icc a b = Ico a (b+1) := by ext; simp
  rw [←split_sum, he, he, he, sum_Ico_consecutive _ (by omega) (Nat.succ_le_succ (cut_le n))]

lemma together {X Y U Z T L S Q M A B D : ℝ}
    (hM : 0 ≤ M) (h1 : |X - U| ≤ M) (h2 : |Y - X| ≤ 2*M)
    (h3 : |Z - T*Q| ≤ (1+A)*M) (h4 : |L| ≤ B*M)
    (h5 : |(T+S)*Q| ≤ D*M) (he : Z+L = -U) :
    |X - S*Q| ≤ (4+A+B+D)*M ∧ |Y - S*Q| ≤ (4+A+B+D)*M := by
  have h6 : |U - S*Q| ≤ (1+A)*M + B*M + D*M := by
    rw [show U-S*Q = -((Z-T*Q)+L+(T+S)*Q) by rw [←neg_eq_iff_eq_neg.mpr he];ring,abs_neg]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h3 h4)) h5)
  have h7 := (abs_sub_le X U (S*Q)).trans (add_le_add h1 h6)
  exact ⟨by linarith, ((abs_sub_le Y X (S*Q)).trans (add_le_add h2 h7)).trans (by linarith)⟩

lemma pair_div {x y M n : ℝ} (hn : 0 < n) (h : |x * n^2 - y| ≤ M) :
    |x - y / n^2| ≤ M / n^2 := by
  rw [←mul_div_cancel_right₀ x (by positivity : n^2 ≠ 0),←sub_div,abs_div,abs_of_pos (by positivity : 0 < n^2)]
  exact div_le_div_of_nonneg_right h (by positivity)

set_option maxHeartbeats 1200000 in
lemma assembly_bound {n : ℕ} {h : F[X]} (hh : h ≠ 0) (hlt : h.natDegree < n)
    {q d A B D S b e : ℝ} (hcard : q = (Fintype.card F : ℝ))
    (hq : 1 < q) (hd1 : d ≤ 1/4) (hdb : d ≤ b) (hde : d ≤ e)
    (hB : 0 < B) (hD : 0 < D)
    (hshort : |(Icc 1 (cut n)).sum (piece n h) - (Icc 1 (cut n)).sum (mainTerm h) * q^n| ≤
      (1+A) * (n : ℝ)^4 * q ^ ((1-d)*(n : ℝ)))
    (hlong : |(Icc (cut n+1) n).sum (piece n h)| ≤ B * (n : ℝ)^4 * q ^ ((1-b)*(n : ℝ)))
    (htail : |(Icc 1 (cut n)).sum (mainTerm h) + S| ≤ D * q ^ (-e*(n : ℝ))) :
    let R := (4+A+B+D) * (n : ℝ)^4 * q ^ ((1-d)*(n : ℝ))
    |corr n h - S*q^n| ≤ R ∧ |countPairs n h * (n : ℝ)^2 - S*q^n| ≤ R := by
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 := Nat.cast_nonneg (α := ℝ) n
  have hq0 : 0 < q := by linarith
  let r := (1-d)*(n : ℝ)
  let M := (n : ℝ)^4 * q^r
  have hr : (n : ℝ)/2 ≤ r := by unfold r; nlinarith
  have h3 : (n : ℝ)^3 ≤ (n : ℝ)^4 := pow_le_pow_right₀ hn (by decide)
  have hm : (n : ℝ)^3 ≤ M :=
    h3.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hq.le (by linarith)))
  have h1 : |corr n h - ((units n h).sum fun f => Λ f * Λ (f+h))| ≤ M := by
    rw [abs_sub_comm]
    apply le_trans _ hm
    rw [show (n : ℝ)^3 = n * (n : ℝ)^2 by ring]
    apply restrict_error hh hlt (Subset.refl (mon n))
      (fun f hf => (mem_sel.mp hf).1) (fun f hf hc => mem_sel.mpr ⟨hf,hc⟩)
      (sq_nonneg _) (fun _ hf => corr_bound hlt hf)
    intro f hf
    simp [hf]
  have h2 : |countPairs n h * (n : ℝ)^2 - corr n h| ≤ 2*M := by
    apply (count_error hlt).trans
    rw [←hcard,←Real.rpow_natCast q (n/2),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hv : ((n/2 : ℕ) : ℝ) ≤ (n : ℝ)/2 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ)<2)]
      exact_mod_cast (show n/2*2 ≤ n by omega)
    exact mul_le_mul h3 (Real.rpow_le_rpow_of_exponent_le hq.le (hv.trans hr))
      (by positivity) (by positivity)
  have h4 : |(Icc (cut n+1) n).sum (piece n h)| ≤ B*M := by
    apply hlong.trans
    unfold M r
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq.le
      (mul_le_mul_of_nonneg_right (by linarith) hn0)) (by positivity)
  have h5 : |((Icc 1 (cut n)).sum (mainTerm h) + S)*q^n| ≤ D*M := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < q^n)]
    apply (mul_le_mul_of_nonneg_right htail (by positivity : 0 ≤ q^n)).trans
    rw [mul_assoc, ← Real.rpow_add_natCast hq0.ne']
    apply mul_le_mul_of_nonneg_left _ hD.le
    apply le_trans _ (le_mul_of_one_le_left (by positivity : 0 ≤ q^r) (one_le_pow₀ (n := 4) hn))
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    unfold r
    nlinarith
  have hsh : |(Icc 1 (cut n)).sum (piece n h) - (Icc 1 (cut n)).sum (mainTerm h) * q^n| ≤
      (1+A)*M := by unfold M r; rwa [←mul_assoc]
  dsimp only
  rw [mul_assoc (4+A+B+D)]
  exact together (by positivity) h1 h2 hsh h4 h5 (split_cut n h)
end
end FqtAssembly

open FqtAssembly
set_option maxHeartbeats 1600000 in
theorem Conjectures.TwinPrimes.FqtShortLongAssembly : (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
  Odd (Fintype.card F) →
  let q := Fintype.card F
  let low := fun d : ℕ => Finset.univ.image (fun c : Fin d → F =>
    Finset.univ.sum fun i : Fin d => Polynomial.C (c i) * Polynomial.X ^ i.val)
  let mon := fun d : ℕ => (low d).image (fun f => Polynomial.X ^ d + f)
  let sel := fun (s : Finset (Polynomial F)) (p : Polynomial F → Prop) =>
    @Finset.filter _ p (fun x => Classical.propDecidable (p x)) s
  let primes := fun f : Polynomial F =>
    sel ((Finset.Icc 1 f.natDegree).biUnion mon) (fun P => Irreducible P ∧ P ∣ f)
  let μ := fun f : Polynomial F => @ite ℤ (Squarefree f) (Classical.propDecidable _) ((-1) ^ (primes f).card) 0
  let φ := fun g : Polynomial F => ((sel (low g.natDegree) (fun b => IsCoprime b g)).card : ℝ)
  let Λ := fun f : Polynomial F => (primes f).sum fun P =>
    @ite ℝ (∃ a : ℕ, 1 ≤ a ∧ f = P ^ a) (Classical.propDecidable _) (P.natDegree : ℝ) 0
  let cut := fun n : ℕ => 101 * n / 200
  let units := fun j h => sel (mon j) (fun g => IsCoprime g h)
  ∀ S : Polynomial F → ℝ,
  (∃ δ C₁ : ℝ, 0 < δ ∧ 0 < C₁ ∧ ∀ n : ℕ, 1 ≤ n → ∀ g h : Polynomial F,
    g.Monic → Squarefree g → 1 ≤ g.natDegree → g.natDegree ≤ cut n → IsCoprime h g →
    |(sel (mon n) (fun G => g ∣ G - h)).sum Λ - (q : ℝ) ^ n / φ g| ≤
      C₁ * (q : ℝ) ^ ((1 - δ) * ((n : ℝ) - g.natDegree))) →
  (∃ c₁ C₂ : ℝ, 0 < c₁ ∧ 0 < C₂ ∧ ∀ n : ℕ, 1 ≤ n → ∀ h : Polynomial F,
    h ≠ 0 → h.natDegree < n →
    |(Finset.Icc (cut n + 1) n).sum fun j => (j : ℝ) *
      ((units j h).sum fun g => (μ g : ℝ) *
        ((units (n - j) h).sum fun B => Λ (h + g * B)))| ≤
      C₂ * (n : ℝ) ^ 4 * (q : ℝ) ^ ((1 - c₁) * (n : ℝ))) →
  (∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ ∀ n : ℕ, 1 ≤ n → ∀ h : Polynomial F,
    h ≠ 0 → h.natDegree < n →
    |((Finset.Icc 1 (cut n)).sum fun j => (j : ℝ) *
      ((units j h).sum fun g => (μ g : ℝ) / φ g)) + S h| ≤
      C₀ * (q : ℝ) ^ (-c₀ * (n : ℝ))) →
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ h : Polynomial F,
    h ≠ 0 → h.natDegree < n →
    let E := C * (q : ℝ) ^ ((1 - c) * (n : ℝ))
    |((mon n).sum fun f => Λ f * Λ (f + h)) - S h * (q : ℝ) ^ n| ≤ E ∧
    |((sel (mon n) (fun f => Irreducible f ∧ Irreducible (f + h))).card : ℝ) -
      S h * (q : ℝ) ^ n / (n : ℝ) ^ 2| ≤ E / (n : ℝ) ^ 2) := by
  intro F _ _ _ _ q low mon sel primes μ φ Λ cut units S
  rintro ⟨δ,A,hδ,hA,ha⟩ ⟨b,B,hb,hB,hl⟩ ⟨e,D,he,hD,ht⟩
  let d := min (min (1/4) (δ/3)) (min b e)
  have hd : 0 < d := by unfold d; positivity
  have hd1 : d ≤ 1/4 := (min_le_left _ _).trans (min_le_left _ _)
  have hd2 : 3*d ≤ δ := by
    have hu : d ≤ δ/3 := (min_le_left _ _).trans (min_le_right _ _)
    linarith only [hu]
  have hdb : d ≤ b := (min_le_right _ _).trans (min_le_left _ _)
  have hde : d ≤ e := (min_le_right _ _).trans (min_le_right _ _)
  have hq : 1 < (q : ℝ) := by exact_mod_cast (Fintype.one_lt_card (α := F))
  obtain ⟨C,hC,habs⟩ := absorb hq hd (show 0 < 4+A+B+D by positivity)
  refine ⟨d/2,C,by positivity,hC,?_⟩
  intro n hn h hh hlt
  have hsh := short_error hh hlt (q := (q : ℝ)) rfl hq.le hA hd hd1 hd2 (fun g => ha n hn g h)
  have hbnd := assembly_bound hh hlt (q := (q : ℝ)) rfl hq hd1 hdb hde hB hD
    (S := S h) hsh (hl n hn h hh hlt) (ht n hn h hh hlt)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn)
  exact ⟨hbnd.1.trans (habs n),pair_div hn' (hbnd.2.trans (habs n))⟩
