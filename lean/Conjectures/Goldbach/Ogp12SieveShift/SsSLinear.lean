import Conjectures.Goldbach.GaussianChenRepresentation.GaussianLinearSieve

/- Transfer the analytic main-term inequality of GaussianChenRepresentation
   along the embedding of rational integers. Only the norms occur there,
   so squaring both cutoffs keeps the argument of the sieve functions. -/
namespace Conjectures.Goldbach.Ogp12SieveShift_aux

open GaussianChen Finset
noncomputable section

def ssSort (P : Finset ℕ) := P.sort (· ≥ ·)
def ssEmbed (L : List ℕ) := L.map (fun p : ℕ => (p : GaussianInt))
def ssOmega (g : ℕ → ℝ) (p : GaussianInt) := g p.re.toNat

def ssLinearG (g : ℕ → ℝ) (b : Bool) (D : ℝ) (L : List ℕ) :=
  sieveG (ssOmega g) b (D^2) (ssEmbed L)

def ssMertens (M : ℝ) (g : ℕ → ℝ) (P : Finset ℕ) : Prop :=
  ∀ u v : ℝ, 2 ≤ u → u ≤ v →
    (∏ p ∈ P with u ≤ ((p:ℕ):ℝ) ∧ ((p:ℕ):ℝ) ≤ v, (1-g p)⁻¹) ≤
      Real.log v / Real.log u * (1 + M / Real.log u)

lemma ss_omega_nat (g : ℕ → ℝ) (p : ℕ) : ssOmega g (p : GaussianInt) = g p := by
  simp [ssOmega]

lemma ss_v_eq (g : ℕ → ℝ) (P : Finset ℕ) :
    sieveV (ssOmega g) (ssEmbed (ssSort P)) = ∏ p ∈ P, (1-g p) := by
  rw [sieveV_eq_prod,ssEmbed,List.map_map]
  simp only [Function.comp_def,ss_omega_nat,ssSort,
    ← List.prod_toFinset _ (P.sort_nodup (· ≥ ·)),Finset.sort_toFinset]

lemma ss_sorted (P : Finset ℕ) :
    (ssEmbed (ssSort P)).Pairwise (fun a b => gnorm b ≤ gnorm a) := by
  rw [ssEmbed,List.pairwise_map]
  refine (P.pairwise_sort (· ≥ ·)).imp ?_
  intro a b h
  rw [gnorm_natCast,gnorm_natCast]
  exact Nat.pow_le_pow_left h _

lemma ss_mem_embed {P : Finset ℕ} {q : GaussianInt} (hq : q ∈ ssEmbed (ssSort P)) :
    ∃ p ∈ P, (p:GaussianInt) = q := by simpa [ssEmbed, ssSort] using hq

lemma ss_mertens_sq {M : ℝ} (hm : 1 ≤ M) {g : ℕ → ℝ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hM : ssMertens M g P)
    (w v : ℝ) (hw : 2 ≤ w) (hv : w ≤ v) :
    (∏ p ∈ P with w ≤ ((p:ℕ):ℝ)^2 ∧ ((p:ℕ):ℝ)^2 ≤ v, (1-g p)⁻¹) ≤
      Real.log v / Real.log w * (1 + 2*M / Real.log w) := by
  have hw0 : 0 < w := by linarith
  have hv0 := hw0.trans_le hv
  have hw' := Real.log_pos (show 1 < w by linarith)
  have hv' := Real.log_le_log hw0 hv
  by_cases h : 2 ≤ Real.sqrt v
  · let u := max 2 (Real.sqrt w)
    have hu : 2 ≤ u := le_max_left _ _
    have hu' : u ≤ Real.sqrt v := max_le h (Real.sqrt_le_sqrt hv)
    have hfilter : (P.filter fun p : ℕ => w ≤ ((p:ℕ):ℝ)^2 ∧ ((p:ℕ):ℝ)^2 ≤ v) =
        P.filter fun p : ℕ => u ≤ ((p:ℕ):ℝ) ∧ ((p:ℕ):ℝ) ≤ Real.sqrt v := by
      ext p
      simp only [mem_filter]
      refine and_congr_right fun hp => ?_
      have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
      simp only [u,max_le_iff,hp2,true_and,Real.sqrt_le_iff,
        Real.le_sqrt (Nat.cast_nonneg p) hv0.le,Nat.cast_nonneg]
    rw [hfilter]
    refine (hM _ _ hu hu').trans ?_
    have hu0 : Real.log w / 2 ≤ Real.log u := by
      rw [← Real.log_sqrt hw0.le]
      exact Real.log_le_log (by positivity) (le_max_right _ _)
    rw [Real.log_sqrt hv0.le]
    have hl : 0 < Real.log v := hw'.trans_le hv'
    have h1 : 0 < Real.log w / 2 := by positivity
    have h2 := h1.trans_le hu0
    calc
      _ ≤ Real.log v / 2 / (Real.log w / 2) * (1 + M / (Real.log w / 2)) := by gcongr
      _ = _ := by field_simp
  · have he : (P.filter fun p : ℕ => w ≤ ((p:ℕ):ℝ)^2 ∧ ((p:ℕ):ℝ)^2 ≤ v) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨hp,_,hv''⟩ := mem_filter.mp hp
      exact h ((show (2:ℝ) ≤ p by exact_mod_cast (hP p hp).two_le).trans
        (Real.le_sqrt_of_sq_le hv''))
    rw [he,prod_empty]
    exact one_le_mul_of_one_le_of_one_le ((one_le_div hw').mpr hv')
      (le_add_of_nonneg_right (by positivity))

lemma ss_mertens_embed {M : ℝ} (hm : 1 ≤ M) {g : ℕ → ℝ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hM : ssMertens M g P)
    (w v : ℝ) (hw : 2 ≤ w) (hv : w ≤ v) :
    (((ssEmbed (ssSort P)).filter (fun p => decide (w ≤ (gnorm p:ℝ) ∧ (gnorm p:ℝ) ≤ v))).map
      (fun p => (1-ssOmega g p)⁻¹)).prod ≤
      Real.log v / Real.log w * (1 + 2*M / Real.log w) := by
  rw [ssEmbed,List.filter_map,List.map_map]
  simp only [Function.comp_def,gnorm_natCast,Nat.cast_pow,ss_omega_nat]
  let f := fun p : ℕ => decide (w ≤ ((p:ℕ):ℝ)^2 ∧ ((p:ℕ):ℝ)^2 ≤ v)
  let L := ssSort P
  have hn : (L.filter f).Nodup := (P.sort_nodup (· ≥ ·)).filter f
  have he : (L.filter f).toFinset = P.filter (fun p : ℕ => w ≤ ((p:ℕ):ℝ)^2 ∧ ((p:ℕ):ℝ)^2 ≤ v) := by
    ext p
    simp [L,ssSort,f]
  rw [← List.prod_toFinset _ hn,he]
  exact ss_mertens_sq hm hP hM w v hw hv

theorem ss_linear_main (M : ℝ) (hm : 1 ≤ M) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (g : ℕ → ℝ) (P : Finset ℕ) (D z : ℝ),
    2 ≤ z → z ≤ D → (∀ p ∈ P, p.Prime ∧ ((p:ℕ):ℝ) ≤ z) →
    (∀ p ∈ P, 0 ≤ g p ∧ g p < 1) → ssMertens M g P →
    ssLinearG g true D (ssSort P) ≤ (∏ p ∈ P, (1-g p)) *
      (sieveF (Real.log D / Real.log z) +
      C * (Real.log D)^(-(1/10:ℝ)) * sieveHPlus (Real.log D / Real.log z)) ∧
    (∏ p ∈ P, (1-g p)) *
      (sievef (Real.log D / Real.log z) -
      C * (Real.log D)^(-(1/10:ℝ)) * sieveHMinus (Real.log D / Real.log z)) ≤
      ssLinearG g false D (ssSort P) := by
  obtain ⟨C,hC,h⟩ := linear_sieve_main_bounds (2*M) (by linarith)
  refine ⟨C,hC,?_⟩
  intro g P D z hz hd hP hg hM
  have hz' := Real.log_pos (show 1 < z by linarith)
  have hd' := Real.log_le_log (by linarith : 0 < z) hd
  have hl : 1 ≤ Real.log D / Real.log z := (one_le_div hz').mpr hd'
  have hnorm (q) (hq : q ∈ ssEmbed (ssSort P)) : 2 ≤ gnorm q ∧ (gnorm q:ℝ) ≤ z^2 := by
    obtain ⟨p,hp,rfl⟩ := ss_mem_embed hq
    rw [gnorm_natCast,Nat.cast_pow]
    exact ⟨(hP p hp).1.two_le.trans (Nat.le_self_pow (by decide) _),
      pow_le_pow_left₀ (by positivity) (hP p hp).2 _⟩
  have hω (q) (hq : q ∈ ssEmbed (ssSort P)) : 0 ≤ ssOmega g q ∧ ssOmega g q < 1 := by
    obtain ⟨p,hp,rfl⟩ := ss_mem_embed hq
    rw [ss_omega_nat]
    exact hg p hp
  obtain ⟨h1,h2⟩ := h (ssOmega g) (ssEmbed (ssSort P)) (fun q hq => (hnorm q hq).1)
    hω (ss_sorted P) (ss_mertens_embed hm (fun p hp => (hP p hp).1) hM)
    (D^2) (z^2) (by nlinarith) (by gcongr) (fun q hq => (hnorm q hq).2)
  have he : Real.log (D^2) / Real.log (z^2) = Real.log D / Real.log z := by
    rw [Real.log_pow,Real.log_pow]
    push_cast
    field_simp
  have hw : Real.log D ≤ Real.log (D^2) := by
    rw [Real.log_pow];push_cast;linarith
  have hr := Real.rpow_le_rpow_of_nonpos (hz'.trans_le hd') hw (by norm_num : -(1/10:ℝ) ≤ 0)
  have hV := sieveV_nonneg (ssOmega g) (ssEmbed (ssSort P)) (fun p hp => (hω p hp).2.le)
  rw [ss_v_eq] at hV
  unfold sieveAPlus sieveGPlus sievePhi at h1
  unfold sieveAMinus sieveGMinus sievePsi at h2
  rw [he, ss_v_eq] at h1 h2
  unfold ssLinearG
  have hplus := sieveHPlus_pos hl
  have hminus := sieveHMinus_pos (Real.log D / Real.log z)
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ C))
        hplus.le) _) hV)
    linarith only [h1]
  · refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ C))
        hminus.le) _) hV) ?_
    linarith only [h2]

end
end Conjectures.Goldbach.Ogp12SieveShift_aux

/- Each remaining prime is either absent or used exactly once. The two
   branches have disjoint supports, hence a divisor has error weight at
   most one in either the upper or the lower estimate. -/
namespace Conjectures.Goldbach.Ogp12SieveShift_aux

open Finset
noncomputable section

def ssSub : ℕ → List ℕ → Finset ℕ
  | d, [] => {d}
  | d, p :: L => ssSub d L ∪ ssSub (d*p) L

structure SsFresh (d : ℕ) (L : List ℕ) : Prop where
  sq : Squarefree d
  primes : ∀ p ∈ L, Nat.Prime p
  uniq : L.Nodup
  fresh : ∀ p ∈ L, ¬ p ∣ d

variable {d p k : ℕ} {L : List ℕ} {α : Type*}

lemma SsFresh.left (h : SsFresh d (p :: L)) : SsFresh d L :=
  ⟨h.sq,fun q hq => h.primes q (List.mem_cons_of_mem _ hq), (List.nodup_cons.mp h.uniq).2,
    fun q hq => h.fresh q (List.mem_cons_of_mem _ hq)⟩

lemma SsFresh.head (h : SsFresh d (p :: L)) : p.Prime := h.primes p (List.mem_cons_self ..)

lemma SsFresh.coprime (h : SsFresh d (p :: L)) : d.Coprime p :=
  (h.head.coprime_iff_not_dvd.mpr (h.fresh p (List.mem_cons_self ..))).symm

lemma SsFresh.right (h : SsFresh d (p :: L)) : SsFresh (d*p) L := by
  refine ⟨(Nat.squarefree_mul h.coprime).mpr ⟨h.sq,h.head.squarefree⟩,
    h.left.primes,h.left.uniq,?_⟩
  intro q hq hd
  have he := ((h.left.primes q hq).dvd_mul.mp hd).resolve_left (h.left.fresh q hq)
  exact (List.nodup_cons.mp h.uniq).1 (((Nat.prime_dvd_prime_iff_eq (h.left.primes q hq)
    h.head).mp he) ▸ hq)

lemma SsFresh.factors (h : SsFresh d (p :: L)) :
    (d*p).primeFactors = insert p d.primeFactors := by
  rw [Nat.primeFactors_mul h.sq.ne_zero h.head.ne_zero,h.head.primeFactors]
  ext q
  simp

lemma SsFresh.sub (h : SsFresh d L) (hk : k ∈ ssSub d L) :
    Squarefree k ∧ d ∣ k ∧ k.primeFactors ⊆ d.primeFactors ∪ L.toFinset := by
  induction L generalizing d with
  | nil =>
    rw [ssSub,mem_singleton] at hk
    subst k
    exact ⟨h.sq,dvd_refl _,subset_union_left⟩
  | cons p L ih =>
    rw [ssSub,mem_union] at hk
    rcases hk with hk|hk
    · obtain ⟨hs,hd,hf⟩ := ih h.left hk
      exact ⟨hs,hd,hf.trans (union_subset_union_right (by simp))⟩
    · obtain ⟨hs,hd,hf⟩ := ih h.right hk
      refine ⟨hs,(dvd_mul_right _ _).trans hd,hf.trans ?_⟩
      rw [h.factors,List.toFinset_cons]
      intro q hq
      simp only [mem_union,mem_insert] at hq ⊢
      tauto

lemma SsFresh.disjoint (h : SsFresh d (p :: L)) :
    Disjoint (ssSub d L) (ssSub (d*p) L) := by
  refine Finset.disjoint_left.mpr fun k hl hr => ?_
  have hd := (dvd_mul_left p d).trans (h.right.sub hr).2.1
  obtain ⟨hs,_,hf⟩ := h.left.sub hl
  have hm := hf (Nat.mem_primeFactors.mpr ⟨h.head,hd,hs.ne_zero⟩)
  rcases mem_union.mp hm with he|he
  · exact h.fresh p (List.mem_cons_self ..) (Nat.dvd_of_mem_primeFactors he)
  · exact (List.nodup_cons.mp h.uniq).1 (List.mem_toFinset.mp he)

def ssDensity (g : ℕ → ℝ) (d : ℕ) := ∏ p ∈ d.primeFactors, g p

lemma SsFresh.density (h : SsFresh d (p :: L)) (g : ℕ → ℝ) :
    ssDensity g (d*p) = ssDensity g d*g p := by
  have hp : p ∉ d.primeFactors :=
    fun h' => h.fresh p (List.mem_cons_self ..) (Nat.dvd_of_mem_primeFactors h')
  rw [ssDensity,h.factors,prod_insert hp,mul_comm]
  rfl

def ssCount (I : Finset α) (a : α → ℝ) (n : α → ℕ) (d : ℕ) :=
  ∑ i ∈ I with d ∣ n i, a i

def ssSift (I : Finset α) (a : α → ℝ) (n : α → ℕ) (d : ℕ) (L : List ℕ) :=
  ∑ i ∈ I with d ∣ n i ∧ ∀ p ∈ L, ¬ p ∣ n i, a i

lemma SsFresh.sift (h : SsFresh d (p :: L)) (I : Finset α) (a : α → ℝ) (n : α → ℕ) :
    ssSift I a n d (p :: L) = ssSift I a n d L - ssSift I a n (d*p) L := by
  have he (i : α) : d*p ∣ n i ↔ d ∣ n i ∧ p ∣ n i :=
    ⟨fun hm => ⟨(dvd_mul_right _ _).trans hm,(dvd_mul_left _ _).trans hm⟩,
      fun hm => h.coprime.mul_dvd_of_dvd_of_dvd hm.1 hm.2⟩
  simp only [ssSift,sum_filter,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [List.forall_mem_cons,he]
  by_cases hp : p ∣ n i <;> simp [hp]

def ssError (I : Finset α) (a : α → ℝ) (n : α → ℕ) (g : ℕ → ℝ) (X D : ℝ)
    (d : ℕ) (L : List ℕ) :=
  ∑ k ∈ ssSub d L with ((k:ℕ):ℝ) < d*D, |ssCount I a n k-X*ssDensity g k|

lemma ss_error_nn (I : Finset α) (a : α → ℝ) (n : α → ℕ) (g : ℕ → ℝ) (X D : ℝ) :
    0 ≤ ssError I a n g X D d L := sum_nonneg fun _ _ => abs_nonneg _

lemma SsFresh.error (h : SsFresh d (p :: L)) (I : Finset α) (a : α → ℝ) (n : α → ℕ)
    (g : ℕ → ℝ) (X D : ℝ) : ssError I a n g X D d (p :: L) =
      ssError I a n g X D d L + ssError I a n g X (D/p) (d*p) L := by
  have hp := h.head.pos
  have he : ((d*p:ℕ):ℝ)*(D/p) = (d:ℝ)*D := by push_cast;field_simp
  rw [ssError,ssError,ssError,ssSub,filter_union,he]
  exact sum_union (Disjoint.mono (filter_subset _ _) (filter_subset _ _) h.disjoint)

end
end Conjectures.Goldbach.Ogp12SieveShift_aux

namespace Conjectures.Goldbach.Ogp12SieveShift_aux

open GaussianChen Finset
noncomputable section

variable {d p : ℕ} {L : List ℕ} {α : Type*}

lemma ss_step_pos {p k : ℕ} {D : ℝ} (hp : p.Prime) (hk : k ≠ 0) (hD : 1 < D)
    (h : ((p:ℝ)^2)^k < D^2) : 1 < D/p := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (1:ℝ) ≤ p := by linarith
  apply (one_lt_div (by positivity)).mpr
  have he := (le_self_pow₀ (one_le_pow₀ hp0) hk).trans_lt h
  exact lt_of_not_ge fun hd => he.not_ge (pow_le_pow_left₀ (by positivity) hd _)

lemma ssG_plus (g : ℕ → ℝ) (D : ℝ) (p : ℕ) (L : List ℕ) :
    ssLinearG g true D (p :: L) = if ((p:ℝ)^2)^3 < D^2 then
      ssLinearG g true D L - g p * ssLinearG g false (D/p) L else ssLinearG g true D L := by
  simp only [ssLinearG,ssEmbed,List.map_cons,sieveG,ss_omega_nat,gnorm_natCast,Nat.cast_pow,div_pow]

lemma ssG_minus (g : ℕ → ℝ) (D : ℝ) (p : ℕ) (L : List ℕ) :
    ssLinearG g false D (p :: L) = if ((p:ℝ)^2)^2 < D^2 then
      ssLinearG g false D L - g p * ssLinearG g true (D/p) L else 0 := by
  simp only [ssLinearG,ssEmbed,List.map_cons,sieveG,ss_omega_nat,gnorm_natCast,Nat.cast_pow,div_pow]

lemma ss_sift_nn (I : Finset α) (a : α → ℝ) (n : α → ℕ) (ha : ∀ i ∈ I, 0 ≤ a i) :
    0 ≤ ssSift I a n d L := sum_nonneg fun i hi => ha i (mem_filter.mp hi).1

lemma SsFresh.sandwich (h : SsFresh d L) (I : Finset α) (a : α → ℝ) (n : α → ℕ)
    (ha : ∀ i ∈ I, 0 ≤ a i) (g : ℕ → ℝ) (X D : ℝ) (hD : 1 < D) :
    ssSift I a n d L ≤ X*ssDensity g d*ssLinearG g true D L + ssError I a n g X D d L ∧
    X*ssDensity g d*ssLinearG g false D L ≤ ssSift I a n d L + ssError I a n g X D d L := by
  induction L generalizing d D with
  | nil =>
    have hd : (d:ℝ) < d*D := lt_mul_of_one_lt_right
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h.sq.ne_zero)) hD
    have he : ssError I a n g X D d [] = |ssCount I a n d-X*ssDensity g d| := by
      simp [ssError,ssSub,sum_filter,hd]
    have hs : ssSift I a n d [] = ssCount I a n d := by simp [ssSift,ssCount]
    rw [hs,he]
    simp only [ssLinearG,ssEmbed,List.map_nil,sieveG,mul_one]
    exact ⟨by linarith only [le_abs_self (ssCount I a n d-X*ssDensity g d)],
      by linarith only [neg_le_abs (ssCount I a n d-X*ssDensity g d)]⟩
  | cons p L ih =>
    have hl := ih h.left D hD
    have herr := ss_error_nn (d:=d*p) (L:=L) I a n g X (D/p)
    rw [ssG_plus,ssG_minus,h.error,h.sift]
    constructor
    · split
      next hp =>
        have hr := ih h.right (D/p) (ss_step_pos h.head (by decide) hD hp)
        rw [h.density] at hr
        linarith only [hl.1,hr.2]
      next =>
        linarith only [hl.1,herr,ss_sift_nn (d:=d*p) (L:=L) I a n ha]
    · split
      next hp =>
        have hr := ih h.right (D/p) (ss_step_pos h.head (by decide) hD hp)
        rw [h.density] at hr
        linarith only [hl.2,hr.1]
      next =>
        rw [mul_zero,← h.sift,← h.error]
        exact add_nonneg (ss_sift_nn I a n ha) (ss_error_nn I a n g X D)

end
end Conjectures.Goldbach.Ogp12SieveShift_aux

namespace Conjectures.Goldbach.Ogp12SieveShift_aux

open GaussianChen Finset
open scoped Classical
noncomputable section

/- The absolute remainder sum includes the endpoint d = D, even though
   the recursion stops at the strict level d < D. -/
def ssR {α : Type*} (I : Finset α) (a : α → ℝ) (n : α → ℕ) (g : ℕ → ℝ)
    (P : Finset ℕ) (X D : ℝ) :=
  ∑ d ∈ (Icc 1 ⌊D⌋₊).filter (fun d : ℕ => Squarefree d ∧ d.primeFactors ⊆ P),
    |(∑ i ∈ I with d ∣ n i, a i) - X * ∏ p ∈ d.primeFactors, g p|

lemma ssR_bound {α : Type*} (I : Finset α) (a : α → ℝ) (n : α → ℕ) (g : ℕ → ℝ)
    (P : Finset ℕ) (X D : ℝ) (h : SsFresh 1 (ssSort P)) :
    ssError I a n g X D 1 (ssSort P) ≤ ssR I a n g P X D := by
  unfold ssError ssR ssCount ssDensity
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
  intro d hd
  obtain ⟨hd,hb⟩ := mem_filter.mp hd
  obtain ⟨hs,_,hf⟩ := h.sub hd
  rw [Nat.cast_one,one_mul] at hb
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hs.ne_zero, Nat.le_floor hb.le⟩,
    hs,?_⟩
  simpa [ssSort] using hf

/- Linear sieve for a finite nonnegative weighted sequence of integers.
   The C in both inequalities depends only on M. -/
theorem ss_linear_sieve (M : ℝ) (hm : 1 ≤ M) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {α : Type*} (I : Finset α) (a : α → ℝ) (n : α → ℕ)
    (g : ℕ → ℝ) (P : Finset ℕ) (X D z : ℝ),
    (∀ i ∈ I, 0 ≤ a i) → 0 ≤ X → 2 ≤ z → z ≤ D →
    (∀ p ∈ P, p.Prime ∧ (p:ℝ) ≤ z) → (∀ p ∈ P, 0 ≤ g p ∧ g p < 1) →
    (∀ u v : ℝ, 2 ≤ u → u ≤ v →
      (∏ p ∈ P with u ≤ ((p:ℕ):ℝ) ∧ (p:ℝ) ≤ v, (1-g p)⁻¹) ≤
        Real.log v / Real.log u * (1 + M / Real.log u)) →
    (∑ i ∈ I with (∀ p ∈ P, ¬ p ∣ n i), a i) ≤
      X * (∏ p ∈ P, (1-g p)) *
        (sieveF (Real.log D / Real.log z) +
          C * (Real.log D)^(-(1/10:ℝ)) * sieveHPlus (Real.log D / Real.log z)) +
        ssR I a n g P X D ∧
    X * (∏ p ∈ P, (1-g p)) *
        (sievef (Real.log D / Real.log z) -
          C * (Real.log D)^(-(1/10:ℝ)) * sieveHMinus (Real.log D / Real.log z)) -
        ssR I a n g P X D ≤ (∑ i ∈ I with (∀ p ∈ P, ¬ p ∣ n i), a i) := by
  obtain ⟨C,hC,h⟩ := ss_linear_main M hm
  refine ⟨C,hC,?_⟩
  intro α I a n g P X D z ha hX hz hD hP hg hM
  have hL (p) (hp : p ∈ ssSort P) := (hP p (by simpa [ssSort] using hp)).1
  have hF : SsFresh 1 (ssSort P) :=
    ⟨squarefree_one,hL,P.sort_nodup (· ≥ ·),fun p hp => (hL p hp).not_dvd_one⟩
  have he := ssR_bound I a n g P X D hF
  have hsize : 1 < D := by linarith
  have hs := hF.sandwich I a n ha g X D hsize
  have heq : ssSift I a n 1 (ssSort P) = ∑ i ∈ I with (∀ p ∈ P, ¬ p ∣ n i), a i := by
    simp [ssSift,ssSort]
  rw [heq,show ssDensity g 1 = 1 by simp [ssDensity],mul_one] at hs
  obtain ⟨hp,hn⟩ := h g P D z hz hD hP hg hM
  constructor
  · rw [mul_assoc X]
    exact hs.1.trans (add_le_add (mul_le_mul_of_nonneg_left hp hX) he)
  · rw [mul_assoc X,sub_le_iff_le_add]
    exact (mul_le_mul_of_nonneg_left hn hX).trans (hs.2.trans (add_le_add_right he _))

end
end Conjectures.Goldbach.Ogp12SieveShift_aux
