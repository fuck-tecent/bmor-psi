import Mathlib
import Main
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS

/- Reuses the verified Mertens and Littlewood bundle (sub_ef50f6bef46acc7378f79a2e384a38e6)
   for the taper, the Selberg approximation, and the prime reciprocal sum.
   The critical-line theorem is from the platform's pinned Alpöge–Claude GRH source.
   The exact moment uses equal prime products on the diagonal, with a separate bound
   for repeated primes and an integrated power comparison for the approximation error. -/
open Finset Filter
open scoped BigOperators Topology
namespace SelbergMoments
noncomputable section
def tuples (k : ℕ) (S : Finset ℕ) := Fintype.piFinset (fun _ : Fin k => S)
def prodNat {k : ℕ} (f : Fin k → ℕ) := ∏ i, f i
def wt {k : ℕ} (w : ℕ → ℝ) (f : Fin k → ℕ) := ∏ i, w (f i)

lemma wt_nonneg {k : ℕ} (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (f : Fin k → ℕ) :
    0 ≤ wt w f := Finset.prod_nonneg fun i _ => hw (f i)

lemma wt_sum (k : ℕ) (S : Finset ℕ) (w : ℕ → ℝ) :
    ∑ f ∈ tuples k S, wt w f = (∑ p ∈ S, w p)^k :=
  (Finset.sum_pow' S w k).symm

lemma double_slice {k : ℕ} (S : Finset ℕ) (w : ℕ → ℝ)
    (hw₀ : ∀ n, 0 ≤ w n) (hw₁ : ∀ n ∈ S, w n ≤ 1)
    (i j : Fin k) (hij : i ≠ j) :
    ∑ f ∈ (tuples k S).filter (fun f => f i = f j), wt w f
      ≤ (∑ p ∈ S, w p)^(k-1) := by
  classical
  let I := (tuples k S).filter (fun f => f i = f j)
  let J := Fintype.piFinset (fun r : Fin k => if r = j then {0} else S)
  let u := fun f : Fin k → ℕ => Function.update f j 0
  let W := fun f : Fin k → ℕ => ∏ r, if r = j then 1 else w (f r)
  have hmem : ∀ f ∈ I, u f ∈ J := by
    intro f hf
    apply Fintype.mem_piFinset.mpr
    have hS : ∀ r, f r ∈ S :=
      Fintype.mem_piFinset.mp (Finset.mem_filter.mp hf).1
    intro r
    by_cases he : r = j
    · subst r
      simp [u]
    · simp [u, he, hS r]
  have hinj : Set.InjOn u ↑I := by
    intro f hf g hg H
    have hf' := (Finset.mem_filter.mp hf).2
    have hg' := (Finset.mem_filter.mp hg).2
    have hne r (hr : r ≠ j) : f r = g r := by
      simpa only [u, Function.update_of_ne hr] using congrFun H r
    funext r
    by_cases he : r = j
    · subst r; rw [← hf', ← hg', hne _ hij]
    · exact hne _ he
  calc
    ∑ f ∈ I, wt w f ≤ ∑ f ∈ I, W (u f) := by
      apply Finset.sum_le_sum
      intro f hf
      change (∏ r : Fin k, w (f r)) ≤ ∏ r : Fin k, if r = j then 1 else w (u f r)
      refine Finset.prod_le_prod₀ (fun r _ => hw₀ _) ?_
      intro r _
      by_cases hr : r = j
      · subst r
        exact le_trans (hw₁ _ (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hf).1 j)) (by simp [W])
      · simp [W, u, hr, Function.update_of_ne hr]
    _ = ∑ f ∈ I.image u, W f :=
      (Finset.sum_image (fun x hx y hy => hinj hx hy)).symm
    _ ≤ ∑ f ∈ J, W f := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun f _ _ => ?_)
      · rintro f hf
        obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hf
        exact hmem g hg
      · apply Finset.prod_nonneg
        intro r _
        split_ifs; exact zero_le_one; exact hw₀ _
    _ = (∑ p ∈ S, w p)^(k-1) := by
      rw [← Finset.prod_univ_sum (f := fun r z => if r = j then 1 else w z)]
      have h : ∀ r : Fin k,
          (∑ z ∈ (if r = j then ({0} : Finset ℕ) else S), if r = j then 1 else w z) =
          (if r = j then 1 else ∑ p ∈ S, w p) := by
        intro r
        split_ifs <;> simp_all
      simp_rw [h]
      rw [Finset.prod_ite]
      simp [Finset.filter_ne', Finset.card_erase_of_mem]

lemma repeated_weight {k : ℕ} (S : Finset ℕ) (w : ℕ → ℝ)
    (hw₀ : ∀ n, 0 ≤ w n) (hw₁ : ∀ n ∈ S, w n ≤ 1) :
    ∑ f ∈ (tuples k S).filter (fun f => ¬ Function.Injective f), wt w f
      ≤ (k : ℝ)^2 * (∑ p ∈ S, w p)^(k-1) := by
  classical
  let I : Finset (Fin k × Fin k) := Finset.univ.filter (fun ij => ij.1 ≠ ij.2)
  let D := fun ij : Fin k × Fin k => (tuples k S).filter (fun f => f ij.1 = f ij.2)
  have hsub : (tuples k S).filter (fun f => ¬ Function.Injective f) ⊆ I.biUnion D := by
    intro f hf
    obtain ⟨hS,h⟩ := Finset.mem_filter.mp hf
    have hex : ∃ i j : Fin k, f i = f j ∧ i ≠ j := by
      have h' : ∃ i j : Fin k, ∃ _ : f i = f j, i ≠ j := by
        simpa only [Function.Injective, not_forall, not_imp] using h
      obtain ⟨i,j,h₁,h₂⟩ := h'
      exact ⟨i,j,h₁,h₂⟩
    obtain ⟨i,j,he,hne⟩ := hex
    exact Finset.mem_biUnion.mpr ⟨(i,j), by simp [I,hne],Finset.mem_filter.mpr ⟨hS,he⟩⟩
  calc
    _ ≤ ∑ f ∈ I.biUnion D, wt w f :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun f _ _ => wt_nonneg w hw₀ f)
    _ ≤ ∑ ij ∈ I, ∑ f ∈ D ij, wt w f := by
      have hsub' : I.biUnion D ⊆ tuples k S := by
        intro f hf
        obtain ⟨ij,hij,hf'⟩ := Finset.mem_biUnion.mp hf
        exact (Finset.mem_filter.mp hf').1
      have hre : I.biUnion D = (tuples k S).filter (fun f => f ∈ I.biUnion D) := by
        ext f
        simp only [Finset.mem_filter]
        exact ⟨fun hf => ⟨hsub' hf,hf⟩,And.right⟩
      rw [hre, Finset.sum_filter]
      unfold D
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro f hf
      split_ifs with h
      · obtain ⟨ij,hij,hf'⟩ := Finset.mem_biUnion.mp h
        have hfg : f ij.1 = f ij.2 := (Finset.mem_filter.mp hf').2
        refine le_trans ?_ (Finset.single_le_sum ?_ hij)
        · simp [hfg]
        · intro a ha
          split_ifs
          · exact wt_nonneg w hw₀ f
          · exact le_rfl
      · exact Finset.sum_nonneg fun _ _ => by split_ifs; exact wt_nonneg w hw₀ f; exact le_rfl
    _ ≤ ∑ _ij ∈ I, (∑ p ∈ S, w p)^(k-1) := by
      refine Finset.sum_le_sum fun ij hij => ?_
      exact double_slice S w hw₀ hw₁ _ _ (Finset.mem_filter.mp hij).2
    _ ≤ _ := by
      have hcard : I.card ≤ k^2 := by
        refine (Finset.card_filter_le _ _).trans_eq ?_
        simp [pow_two]
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (pow_nonneg (Finset.sum_nonneg fun n _ => hw₀ n) _)



open MGWLS

lemma mem_tuple {j : ℕ} {S : Finset ℕ} {f : Fin j → ℕ} :
    f ∈ tuples j S ↔ ∀ i, f i ∈ S := Fintype.mem_piFinset

lemma factors_list_perm {j : ℕ} {f : Fin j → ℕ} (hf : ∀ i, (f i).Prime) :
    (prodNat f).primeFactorsList.Perm (List.ofFn f) :=
  (Nat.primeFactorsList_unique (l := List.ofFn f) List.prod_ofFn (by
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    exact hf i)).symm

lemma lengths_of_prod_eq {j l : ℕ} (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    {f : Fin j → ℕ} {g : Fin l → ℕ}
    (hf : f ∈ tuples j S) (hg : g ∈ tuples l S) (hfg : prodNat f = prodNat g) : j = l := by
  have h := factors_list_perm (fun i => hS _ (mem_tuple.mp hf i))
  rw [hfg] at h
  have hh := factors_list_perm (fun i => hS _ (mem_tuple.mp hg i))
  simpa only [List.length_ofFn] using (h.symm.trans hh).length_eq

lemma prodNat_perm {k : ℕ} (f : Fin k → ℕ) (σ : Equiv.Perm (Fin k)) :
    prodNat (f ∘ σ) = prodNat f := by
  exact Equiv.prod_comp σ f

lemma wt_perm {k : ℕ} (w : ℕ → ℝ) (f : Fin k → ℕ) (σ : Equiv.Perm (Fin k)) :
    wt w (f ∘ σ) = wt w f := by
  exact Equiv.prod_comp σ (fun i => w (f i))

lemma fiber_eq_perms {k : ℕ} {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {f : Fin k → ℕ} (hf : f ∈ tuples k S) :
    (tuples k S).filter (fun g => prodNat f = prodNat g) =
      (Finset.univ : Finset (Equiv.Perm (Fin k))).image (fun (σ : Equiv.Perm (Fin k)) => f ∘ ⇑σ) := by
  classical
  ext g
  rw [Finset.mem_filter,Finset.mem_image]
  constructor
  · rintro ⟨hg,he⟩
    obtain ⟨σ,hσ⟩ := G7_perm_of_prod_eq (j := 1) le_rfl g f
      (fun i => hS _ (mem_tuple.mp hg i)) (fun i => hS _ (mem_tuple.mp hf i))
      (by simpa only [pow_one,prodNat] using he.symm)
    exact ⟨σ,Finset.mem_univ _,hσ.symm⟩
  · rintro ⟨σ,_,rfl⟩
    exact ⟨mem_tuple.mpr fun i => mem_tuple.mp hf (σ i), (prodNat_perm f σ).symm⟩

lemma fiber_le {k : ℕ} {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {f : Fin k → ℕ} (hf : f ∈ tuples k S) :
    ((tuples k S).filter (fun g => prodNat f = prodNat g)).card ≤ k.factorial := by
  classical
  rw [fiber_eq_perms hS hf]
  exact Finset.card_image_le.trans_eq (by rw [Finset.card_univ,Fintype.card_perm,Fintype.card_fin])

lemma fiber_eq {k : ℕ} {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {f : Fin k → ℕ} (hf : f ∈ tuples k S) (hi : Function.Injective f) :
    ((tuples k S).filter (fun g => prodNat f = prodNat g)).card = k.factorial := by
  classical
  rw [fiber_eq_perms hS hf, Finset.card_image_of_injective]
  · rw [Finset.card_univ,Fintype.card_perm,Fintype.card_fin]
  · intro σ τ h
    exact Equiv.ext fun i => hi (congrFun h i)

def diagonal (S : Finset ℕ) (c : ℕ → ℝ) (j l : ℕ) : ℝ :=
  ∑ z ∈ (tuples j S ×ˢ tuples l S).filter (fun z => prodNat z.1 = prodNat z.2),
    wt c z.1 * wt c z.2

lemma diagonal_zero (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (c : ℕ → ℝ) {j l : ℕ} (hjl : j ≠ l) : diagonal S c j l = 0 := by
  classical
  unfold diagonal
  apply Finset.sum_eq_zero
  intro z hz
  obtain ⟨hz,h⟩ := Finset.mem_filter.mp hz
  obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hz
  exact (hjl (lengths_of_prod_eq S hS h₁ h₂ h)).elim

lemma diagonal_as_card {k : ℕ} (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (c : ℕ → ℝ) :
    diagonal S c k k = ∑ f ∈ tuples k S,
      (((tuples k S).filter (fun g => prodNat f = prodNat g)).card : ℝ) * wt (fun n => c n ^ 2) f := by
  classical
  unfold diagonal
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun f hf => ?_
  rw [← Finset.sum_filter]
  have he : ∀ g ∈ (tuples k S).filter (fun g => prodNat f = prodNat g),
      wt c f * wt c g = wt (fun n => c n ^ 2) f := by
    intro g hg
    rw [fiber_eq_perms hS hf] at hg
    obtain ⟨σ,_,rfl⟩ := Finset.mem_image.mp hg
    rw [wt_perm, ← sq]
    exact (Finset.prod_pow _ _ _).symm
  rw [Finset.sum_congr rfl he, Finset.sum_const, nsmul_eq_mul]

lemma diagonal_error {k : ℕ} (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (c : ℕ → ℝ) (hc : ∀ n ∈ S, c n ^ 2 ≤ 1) :
    let H := ∑ p ∈ S, c p^2
    |diagonal S c k k - (k.factorial : ℝ) * H^k| ≤
      (k.factorial : ℝ) * (k : ℝ)^2 * H^(k-1) := by
  classical
  intro H
  let w := fun n => c n ^ 2
  let F := fun f : Fin k → ℕ =>
    (((tuples k S).filter (fun g => prodNat f = prodNat g)).card : ℝ)
  have hh : (k.factorial : ℝ) * H^k - diagonal S c k k =
      ∑ f ∈ tuples k S, ((k.factorial : ℝ) - F f) * wt w f := by
    rw [diagonal_as_card S hS c, ← show (∑ f ∈ tuples k S, wt w f) = H^k from wt_sum k S w,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun f _ => by simp [F,w]; ring
  have hnonneg : 0 ≤ (k.factorial : ℝ) * H^k - diagonal S c k k := by
    rw [hh]
    refine Finset.sum_nonneg fun f hf => mul_nonneg ?_ (wt_nonneg w (fun _ => sq_nonneg _) f)
    exact sub_nonneg.mpr (by dsimp only [F]; exact_mod_cast fiber_le hS hf)
  rw [abs_of_nonpos (by linarith), neg_sub, hh]
  calc
    _ ≤ ∑ f ∈ tuples k S, if ¬ Function.Injective f then (k.factorial : ℝ) * wt w f else 0 := by
      refine Finset.sum_le_sum fun f hf => ?_
      by_cases hi : Function.Injective f
      · have he : F f = (k.factorial : ℝ) := by dsimp only [F]; exact_mod_cast fiber_eq hS hf hi
        simp [hi,he]
      · rw [if_pos hi]
        exact mul_le_mul_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg _))
          (wt_nonneg w (fun _ => sq_nonneg _) f)
    _ = (k.factorial : ℝ) *
        ∑ f ∈ (tuples k S).filter (fun f => ¬ Function.Injective f), wt w f := by
      rw [Finset.mul_sum, Finset.sum_filter]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (repeated_weight S w (fun _ => sq_nonneg _) hc) (by positivity)



open MeasureTheory Complex

def primeBlock (c : ℕ → ℝ) (Y : ℕ) (t : ℝ) : ℂ :=
  MGWLS.primePoly (fun p => (c p : ℂ)) 1 Y t

def osc (m n : ℕ) (t : ℝ) : ℂ :=
  Complex.exp ((((Real.log n - Real.log m : ℝ) : ℂ) * Complex.I) * (t : ℂ))

lemma prodNat_pos {j Y : ℕ} {f : Fin j → ℕ} (hf : f ∈ tuples j (primesUpTo Y)) :
    1 ≤ prodNat f := by
  apply Nat.succ_le_of_lt
  apply Finset.prod_pos
  intro i _
  exact (Finset.mem_filter.mp (mem_tuple.mp hf i)).2.pos

lemma prodNat_le {j Y : ℕ} {f : Fin j → ℕ} (hf : f ∈ tuples j (primesUpTo Y)) :
    prodNat f ≤ Y^j := by
  calc
    prodNat f ≤ ∏ _i : Fin j, Y := Finset.prod_le_prod (fun i _ => by
      have hi := Finset.mem_range.mp (Finset.mem_filter.mp (mem_tuple.mp hf i)).1
      omega)
    _ = _ := by simp

lemma primeBlock_cont (c : ℕ → ℝ) (Y : ℕ) : Continuous (primeBlock c Y) :=
  MGWLS.continuous_primePoly _ _ _

lemma osc_cont (m n : ℕ) : Continuous (osc m n) := by
  unfold osc
  fun_prop

lemma mixed_sum {j l Y : ℕ} (c : ℕ → ℝ) (t : ℝ) :
    primeBlock c Y t ^ j * star (primeBlock c Y t) ^ l =
      ∑ z ∈ tuples j (primesUpTo Y) ×ˢ tuples l (primesUpTo Y),
        ((wt c z.1 * wt c z.2 : ℝ) : ℂ) * osc (prodNat z.1) (prodNat z.2) t := by
  classical
  have hexp (k : ℕ) : primeBlock c Y t ^ k =
      ∑ f ∈ tuples k (primesUpTo Y), ((wt c f : ℝ) : ℂ) *
        (prodNat f : ℂ) ^ (-((t : ℂ) * Complex.I)) := by
    unfold primeBlock MGWLS.primePoly
    simp only [pow_one]
    rw [Finset.sum_pow']
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [Finset.prod_mul_distrib, G7_prod_natCast_cpow]
    simp [wt, prodNat]
  change primeBlock c Y t ^ j * (starRingEnd ℂ (primeBlock c Y t)) ^ l = _
  rw [← map_pow (starRingEnd ℂ), hexp j, hexp l, map_sum,
    Finset.sum_mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun f hf => Finset.sum_congr rfl fun g hg => ?_
  rw [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
  rw [show ((wt c f : ℝ) : ℂ) * (prodNat f : ℂ) ^ (-(↑t * I)) *
      (((wt c g : ℝ) : ℂ) * (starRingEnd ℂ) ((prodNat g : ℂ) ^ (-(↑t * I)))) =
      ((wt c f : ℝ) : ℂ) * ((wt c g : ℝ) : ℂ) *
        ((prodNat f : ℂ) ^ (-(↑t * I)) * (starRingEnd ℂ) ((prodNat g : ℂ) ^ (-(↑t * I)))) by ring]
  rw [G6_prod _ _ (by have := prodNat_pos hf; omega) (by have := prodNat_pos hg; omega)]
  rfl

lemma integral_osc_bound {m n M : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hmM : m ≤ M) (hnM : n ≤ M) (T : ℝ) :
    ‖(∫ t in T..2*T, osc m n t) - (if m = n then (T : ℂ) else 0)‖ ≤ 2*(M : ℝ) := by
  classical
  by_cases hmn : m = n
  · subst n
    simp [osc,intervalIntegral.integral_const, show 2*T-T=T by ring]
  simp only [if_neg hmn,sub_zero,osc]
  have hz : 1/(M : ℝ) ≤ |Real.log (n : ℝ) - Real.log (m : ℝ)| := by
    rcases lt_or_gt_of_ne hmn with hl | hg
    · exact (G6_log_gap hm hnM hl).trans (le_abs_self _)
    · rw [abs_sub_comm]
      exact (G6_log_gap hn hmM hg).trans (le_abs_self _)
  have hM : (0:ℝ) < M := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (hm.trans hmM)
  have hp := (one_div_pos.mpr hM).trans_le hz
  exact (G6_int_bound (abs_pos.mp hp) T (2*T)).trans (by
    rw [div_le_iff₀ hp]
    have h := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 2*(M:ℝ))
    simpa only [mul_one_div, mul_div_assoc, div_self hM.ne', mul_one] using h)

lemma wt_le_one {k : ℕ} (S : Finset ℕ) (c : ℕ → ℝ)
    (hc : ∀ i ∈ S, 0 ≤ c i ∧ c i ≤ 1)
    {f : Fin k → ℕ} (hf : f ∈ tuples k S) :
    0 ≤ wt c f ∧ wt c f ≤ 1 := by
  refine ⟨Finset.prod_nonneg fun i _ => (hc _ (mem_tuple.mp hf i)).1, ?_⟩
  apply Finset.prod_le_one₀
  · exact fun i _ => (hc _ (mem_tuple.mp hf i)).1
  · exact fun i _ => (hc _ (mem_tuple.mp hf i)).2

lemma mixed_integral {j l Y : ℕ} (hY : 1 ≤ Y) (c : ℕ → ℝ)
    (hc : ∀ p ∈ primesUpTo Y, 0 ≤ c p ∧ c p ≤ 1) (T : ℝ) :
    ‖(∫ t in T..2*T, primeBlock c Y t ^ j * star (primeBlock c Y t) ^ l) -
      (T : ℂ) * (diagonal (primesUpTo Y) c j l : ℂ)‖ ≤
      2 * (Y : ℝ)^(2*(j+l)) := by
  classical
  let S := primesUpTo Y
  let Z := tuples j S ×ˢ tuples l S
  let W := fun z : (Fin j → ℕ) × (Fin l → ℕ) => (wt c z.1 * wt c z.2 : ℝ)
  let J := fun z : (Fin j → ℕ) × (Fin l → ℕ) =>
    (∫ t in T..2*T, osc (prodNat z.1) (prodNat z.2) t) -
      (if prodNat z.1 = prodNat z.2 then (T:ℂ) else 0)
  have hdiag : (T : ℂ) * (diagonal S c j l : ℂ) =
      ∑ z ∈ Z, (W z : ℂ) * (if prodNat z.1 = prodNat z.2 then (T:ℂ) else 0) := by
    unfold diagonal
    push_cast
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs <;> simp [W, mul_comm]
  have hmain : (∫ t in T..2*T, primeBlock c Y t ^ j * star (primeBlock c Y t) ^ l) =
      ∑ z ∈ Z, (W z : ℂ) * ∫ t in T..2*T, osc (prodNat z.1) (prodNat z.2) t := by
    simp_rw [mixed_sum]
    rw [intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul]
      rfl
    · exact fun z _ => ((osc_cont _ _).const_mul _).intervalIntegrable _ _
  have hS : S.card ≤ Y := by
    have hsub : S ⊆ Finset.Icc 1 Y := by
      intro p hp
      have ⟨h₁,h₂⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨h₂.one_lt.le, Nat.lt_succ_iff.mp (Finset.mem_range.mp h₁)⟩
    exact (Finset.card_le_card hsub).trans (by simp [Nat.card_Icc])
  have hZ : Z.card ≤ Y^(j+l) := by
    dsimp only [Z,tuples]
    simp only [Finset.card_product,Fintype.card_piFinset,Finset.prod_const,Finset.card_univ,
      Fintype.card_fin,pow_add]
    gcongr
  change ‖_ - (T : ℂ) * (diagonal S c j l : ℂ)‖ ≤ _
  rw [hmain,hdiag,← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  change ‖∑ z ∈ Z, (W z : ℂ) * J z‖ ≤ _
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _z ∈ Z, 2*(Y : ℝ)^(j+l) := by
      apply Finset.sum_le_sum
      intro z hz
      obtain ⟨hf,hg⟩ := Finset.mem_product.mp hz
      have hW : 0 ≤ W z ∧ W z ≤ 1 := by
        have h₁ := wt_le_one S c hc hf
        have h₂ := wt_le_one S c hc hg
        exact ⟨mul_nonneg h₁.1 h₂.1, mul_le_one₀ h₁.2 h₂.1 h₂.2⟩
      have h₁ : prodNat z.1 ≤ Y^(j+l) := (prodNat_le hf).trans (Nat.pow_le_pow_right hY (by omega))
      have h₂ : prodNat z.2 ≤ Y^(j+l) := (prodNat_le hg).trans (Nat.pow_le_pow_right hY (by omega))
      have hj := integral_osc_bound (prodNat_pos hf) (prodNat_pos hg) h₁ h₂ T
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hW.1]
      calc
        W z * ‖J z‖ ≤ ‖J z‖ := mul_le_of_le_one_left (norm_nonneg _) hW.2
        _ ≤ _ := by simpa only [Nat.cast_pow] using hj
    _ = (Z.card : ℝ) * (2*(Y : ℝ)^(j+l)) := by simp
    _ ≤ (Y : ℝ)^(j+l) * (2*(Y : ℝ)^(j+l)) := by gcongr; exact_mod_cast hZ
    _ = _ := by rw [show 2*(j+l)=(j+l)+(j+l) by omega, pow_add]; ring



def momentCoeff (k j : ℕ) : ℂ :=
  ((2*Complex.I)^(2*k))⁻¹ * ((2*k).choose j : ℂ) * (-1 : ℂ)^(2*k-j)

lemma momentCoeff_norm (k j : ℕ) : ‖momentCoeff k j‖ =
    ((2*k).choose j : ℝ) / (2 : ℝ)^(2*k) := by
  simp only [momentCoeff,norm_mul,norm_inv,norm_pow,norm_neg,norm_one,one_pow,mul_one,
    Complex.norm_natCast,Complex.norm_I]
  norm_num [div_eq_mul_inv,mul_comm]

lemma momentCoeff_center (k : ℕ) : momentCoeff k k =
    ((2*k).choose k : ℂ)/(4 : ℂ)^k := by
  have hi : (2 * Complex.I)^2 = (-1 : ℂ)*4 := by
    rw [mul_pow,Complex.I_sq]; ring
  rw [momentCoeff,show 2*k-k=k by omega,pow_mul,hi,mul_pow,mul_inv,div_eq_mul_inv]
  have hs : ((-1:ℂ)^k)⁻¹ * (-1:ℂ)^k = 1 := inv_mul_cancel₀ (pow_ne_zero _ (by norm_num))
  calc
    _ = (((-1:ℂ)^k)⁻¹ * (-1:ℂ)^k) *
      (((2*k).choose k:ℂ) * ((4:ℂ)^k)⁻¹) := by ring
    _ = _ := by rw [hs,one_mul]

lemma moment_expand (k : ℕ) (z : ℂ) : ((z.im^(2*k):ℝ) : ℂ) =
    ∑ j ∈ Finset.range (2*k+1), momentCoeff k j * (z^j * star z^(2*k-j)) := by
  have hf : z - star z = (2 * Complex.I) * (z.im : ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring
  have H : (((z.im ^ (2*k) : ℝ)) : ℂ) = ((2*Complex.I)^(2*k))⁻¹ * (z-star z)^(2*k) := by
    have hn : (2*Complex.I) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    rw [hf,mul_pow (2*Complex.I) (z.im:ℂ),← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ hn),one_mul,Complex.ofReal_pow]
  rw [H,sub_eq_add_neg,add_pow,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [neg_pow]
  unfold momentCoeff
  ring

lemma even_integral {Y : ℕ} (hY : 1 ≤ Y) (c : ℕ → ℝ)
    (hc : ∀ p ∈ primesUpTo Y, 0 ≤ c p ∧ c p ≤ 1) (k : ℕ) (T : ℝ) :
    |(∫ t in T..2*T, (primeBlock c Y t).im^(2*k)) -
       T * (((2*k).choose k : ℝ)/4^k) * diagonal (primesUpTo Y) c k k| ≤
      2*(Y : ℝ)^(4*k) := by
  classical
  let P := primeBlock c Y
  let S := primesUpTo Y
  let I := Finset.range (2*k+1)
  let f := fun j : ℕ => ∫ t in T..2*T, P t ^ j * star (P t) ^ (2*k-j)
  let d := fun j : ℕ => (T : ℂ) * (diagonal S c j (2*k-j) : ℂ)
  have hS : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hdiag : ∑ j ∈ I, momentCoeff k j * d j =
      ((T * (((2*k).choose k : ℝ)/4^k) * diagonal S c k k : ℝ) : ℂ) := by
    rw [Finset.sum_eq_single k]
    · have he : 2*k-k=k := by omega
      simp only [d,he,momentCoeff_center,Complex.ofReal_mul,Complex.ofReal_div,
        Complex.ofReal_natCast,Complex.ofReal_pow,Complex.ofReal_ofNat]
      ring
    · intro j hj hjk
      have hjle : j ≤ 2*k := by have := Finset.mem_range.mp hj; omega
      have hn : j ≠ 2*k-j := by omega
      simp [d,diagonal_zero S hS c hn]
    · intro hn
      exact (hn (Finset.mem_range.mpr (by omega))).elim
  have hmain : ((∫ t in T..2*T, (P t).im^(2*k) : ℝ) : ℂ) =
      ∑ j ∈ I, momentCoeff k j * f j := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [moment_expand]
    rw [intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul]
      rfl
    · intro j _
      have hP := primeBlock_cont c Y
      exact ((((hP.pow _).mul (hP.star.pow _)).const_mul _)).intervalIntegrable _ _
  change |_ - T * (((2*k).choose k : ℝ)/4^k) * diagonal S c k k| ≤ _
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, hmain, ← hdiag,
    ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ I, ‖momentCoeff k j‖ * (2 * (Y : ℝ)^(4*k)) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [norm_mul]
      have hh := mixed_integral (j := j) (l := 2*k-j) hY c hc T
      have hjle : j ≤ 2*k := by have := Finset.mem_range.mp hj; omega
      rw [show 2*(j+(2*k-j))=4*k by omega] at hh
      exact mul_le_mul_of_nonneg_left hh (norm_nonneg _)
    _ = _ := by
      rw [← Finset.sum_mul]
      simp only [momentCoeff_norm,div_eq_mul_inv,← Finset.sum_mul]
      have hchoose : ∑ j ∈ I, ((2*k).choose j : ℝ) = (2 : ℝ)^(2*k) := by
        exact_mod_cast Nat.sum_range_choose (2*k)
      rw [hchoose,mul_inv_cancel₀ (by positivity),one_mul]




def width (T : ℝ) (k : ℕ) := Real.log T/(16*(k : ℝ))
def shortX (u : ℝ) := ⌊Real.exp (2*u)⌋₊
def shortY (u : ℝ) := ⌊Real.exp u⌋₊
def density (u : ℝ) (p : ℕ) := G8W u p * (p : ℝ)^(-sig1 u)

/- The prime-power split and tail estimate are adapted from MGWLS.Dol_im_decomp
   in the Goldbach proof library, Apache-2.0. Here the prime term stays signed. -/
lemma Dol_signed :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, 2 ≤ u → ∃ a₂ : ℕ → ℂ,
      (∀ p : ℕ, p.Prime → ‖a₂ p‖ ^ 2 ≤ 1 / (p : ℝ) ^ 2) ∧
      ∀ t : ℝ, |(Dol u ((sig1 u : ℂ) + (t : ℂ) * Complex.I)).im -
        (primePoly (G8a1 (sig1 u) ⌊Real.exp (2*u)⌋₊
          (fun n => ArithmeticFunction.vonMangoldt n / Real.log n * G8W u n))
          1 ⌊Real.exp (2*u)⌋₊ t).im| ≤
        ‖primePoly a₂ 2 ⌊Real.exp u⌋₊ t‖ + C := by
  obtain ⟨K, hK0, hK⟩ := G8_const
  refine ⟨4 * (2 * K), by positivity, ?_⟩
  intro u hu
  have hu0 : 0 < u := by linarith
  have hσ := G8_sig1_ge hu0
  have hr : ∀ n : ℕ, |ArithmeticFunction.vonMangoldt n / Real.log n| ≤ 1 := by
    intro n
    rw [abs_le]
    have h1 : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    have h2 : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
    have h3 : ArithmeticFunction.vonMangoldt n ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
    constructor
    · have := div_nonneg h1 h2
      linarith
    · exact div_le_one_of_le₀ h3 h2
  have hc1 : ∀ n : ℕ, 1 ≤ n → n ≤ ⌊Real.exp (2 * u)⌋₊ →
      |ArithmeticFunction.vonMangoldt n / Real.log n * G8W u n| ≤ 1 := by
    intro n h1 h2
    rw [abs_mul]
    have := G8_W_bound hu0 h1 h2
    calc _ ≤ 1 * 1 := mul_le_mul (hr n) this (abs_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  refine ⟨G8a2 (sig1 u) ⌊Real.exp u⌋₊
    (fun n => ArithmeticFunction.vonMangoldt n / Real.log n * G8W u n), ?_, ?_⟩
  · intro p hp
    unfold G8a2
    split_ifs with h
    · have h1 : 1 ≤ p ^ 2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
      refine (G8_coef_sq _ _ h1 hσ).trans ?_
      have hsq : (ArithmeticFunction.vonMangoldt (p ^ 2) / Real.log ((p ^ 2 : ℕ) : ℝ) *
          G8W u (p ^ 2)) ^ 2 ≤ 1 := by
        rw [← sq_abs]
        have := hc1 (p ^ 2) h1 ((G8_sq_le_iff u p).mpr h)
        nlinarith [abs_nonneg (ArithmeticFunction.vonMangoldt (p ^ 2) /
          Real.log ((p ^ 2 : ℕ) : ℝ) * G8W u (p ^ 2))]
      have hp0 : (0 : ℝ) < ((p ^ 2 : ℕ) : ℝ) := by exact_mod_cast h1
      calc _ ≤ 1 / ((p ^ 2 : ℕ) : ℝ) := div_le_div_of_nonneg_right hsq hp0.le
        _ = 1 / (p : ℝ) ^ 2 := by push_cast; ring
    · simp
  · intro t
    have hid : Dol u ((sig1 u : ℂ) + (t : ℂ) * Complex.I) =
        primePoly (G8a1 (sig1 u) ⌊Real.exp (2 * u)⌋₊
            (fun n => ArithmeticFunction.vonMangoldt n / Real.log n * G8W u n)) 1
            ⌊Real.exp (2 * u)⌋₊ t +
          primePoly (G8a2 (sig1 u) ⌊Real.exp u⌋₊
            (fun n => ArithmeticFunction.vonMangoldt n / Real.log n * G8W u n)) 2
            ⌊Real.exp u⌋₊ t +
          ∑ n ∈ G8R ⌊Real.exp (2 * u)⌋₊ ⌊Real.exp u⌋₊, G8G (sig1 u) t
            (fun n => ArithmeticFunction.vonMangoldt n / Real.log n * G8W u n) n :=
      G8_identity (fun n => ArithmeticFunction.vonMangoldt n / Real.log n) hu0 (sig1 u) t
    have htail := G8_norm_tail (fun n => ArithmeticFunction.vonMangoldt n / Real.log n)
      (sig1 u) t (fun p => 2 * Real.log (p : ℝ))
      (fun n hn => by simp [ArithmeticFunction.vonMangoldt_apply, hn])
      (fun p => mul_nonneg (by norm_num) (Real.log_natCast_nonneg p))
      (fun p k hp hk hpk => (hc1 _ (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.ne_zero))
        hpk).trans (G8_one_le_two_log p hp)) hσ
    have hK2 : 4 * ∑ p ∈ primesUpTo ⌊Real.exp (2 * u)⌋₊,
        2 * Real.log (p : ℝ) * ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ 3 ≤ 4 * (2 * K) := by
      have := hK ⌊Real.exp (2 * u)⌋₊
      have heq : ∑ p ∈ primesUpTo ⌊Real.exp (2 * u)⌋₊,
          2 * Real.log (p : ℝ) * ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ 3 =
          2 * ∑ p ∈ primesUpTo ⌊Real.exp (2 * u)⌋₊,
            Real.log (p : ℝ) * ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ 3 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        ring
      rw [heq]
      linarith
    rw [hid]
    simp only [Complex.add_im]
    convert (abs_add_le
      (primePoly (G8a2 (sig1 u) ⌊Real.exp u⌋₊
        (fun n => ArithmeticFunction.vonMangoldt n / Real.log n * G8W u n)) 2 ⌊Real.exp u⌋₊ t).im
      (∑ n ∈ G8R ⌊Real.exp (2 * u)⌋₊ ⌊Real.exp u⌋₊, G8G (sig1 u) t
        (fun n => ArithmeticFunction.vonMangoldt n / Real.log n * G8W u n) n).im).trans
      (add_le_add (Complex.abs_im_le_norm _) ((Complex.abs_im_le_norm _).trans (htail.trans hK2))) using 1
    ring_nf
lemma ranges {u : ℝ} (hu : 0 ≤ u) : 1 ≤ shortY u ∧ shortY u ≤ shortX u := by
  exact ⟨Nat.le_floor (by simpa using Real.one_le_exp hu),
    Nat.floor_mono (Real.exp_le_exp.mpr (by linarith))⟩

lemma density_nonnegative {u : ℝ} (hu : 0 < u) {p : ℕ} (hp : p.Prime) (hpx : p ≤ shortX u) :
    0 ≤ density u p := by
  have hpos : (0:ℝ) < p := by exact_mod_cast hp.pos
  unfold density
  refine mul_nonneg ?_ (Real.rpow_nonneg hpos.le _)
  unfold G8W
  split_ifs
  · norm_num
  · apply div_nonneg _ hu.le
    have hlog : Real.log p ≤ 2*u := by
      have hle := (Nat.le_floor_iff (Real.exp_pos (2*u)).le).mp hpx
      exact (Real.log_le_log hpos hle).trans_eq (Real.log_exp _)
    linarith

lemma density_sq_le {u : ℝ} (hu : 0 < u) {p : ℕ} (hp : p.Prime) (hpx : p ≤ shortX u) :
    density u p ^ 2 ≤ 1/(p:ℝ) := by
  have hpp : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hs : (G8W u p)^2 ≤ 1 := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (G8_W_bound hu hp.one_lt.le hpx) 2).trans_eq (by norm_num)
  have hcoef := G8_coef_sq (G8W u p) p hp.one_lt.le (G8_sig1_ge hu)
  rw [← Complex.ofReal_neg, ← Complex.ofReal_natCast, ← Complex.ofReal_cpow hpp.le, ← Complex.ofReal_mul,
    Complex.norm_real, Real.norm_eq_abs, sq_abs] at hcoef
  exact hcoef.trans (div_le_div_of_nonneg_right hs hpp.le)

lemma density_le_one {u : ℝ} (hu : 0 < u) {p : ℕ} (hp : p.Prime) (hpx : p ≤ shortX u) :
    0 ≤ density u p ∧ density u p ≤ 1 := by
  have h1 : (1:ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hs := (density_sq_le hu hp hpx).trans ((div_le_one (show 0 < (p:ℝ) by linarith)).mpr h1)
  refine ⟨density_nonnegative hu hp hpx, ?_⟩
  nlinarith

lemma prime_term {u : ℝ} (t : ℝ) :
    primePoly (G8a1 (sig1 u) (shortX u)
      (fun n => ArithmeticFunction.vonMangoldt n / Real.log n * G8W u n)) 1 (shortX u) t =
       primeBlock (density u) (shortX u) t := by
  unfold primeBlock primePoly
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨h0,hpr⟩ := Finset.mem_filter.mp hp
  have hpx := Nat.lt_succ_iff.mp (Finset.mem_range.mp h0)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
  have hlog : Real.log (p:ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hpr.one_lt)).ne'
  congr 1
  unfold G8a1 density
  simp only [if_pos hpx, ArithmeticFunction.vonMangoldt_apply_prime hpr, div_self hlog, one_mul]
  rw [Complex.ofReal_mul, Complex.ofReal_cpow hp0.le, Complex.ofReal_neg, Complex.ofReal_natCast]

lemma width_bounds {T : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hT : Real.exp (32*k) ≤ T) :
    10 ≤ T ∧ 2 ≤ width T k ∧ Real.exp (2*width T k) ≤ T ∧
    (shortX (width T k) : ℝ)^(4*k) ≤ Real.sqrt T ∧
    (shortY (width T k) : ℝ)^(4*k) ≤ T ∧
    (shortX (width T k) : ℝ)^(2*k) ≤ T := by
  have ht : 0 < T := (Real.exp_pos _).trans_le hT
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  have hlog : (32:ℝ)*k ≤ Real.log T := (Real.le_log_iff_exp_le ht).mpr hT
  set u := width T k
  have hu : 2 ≤ u := by
    dsimp [u,width]
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hlen : 16*(k:ℝ)*u = Real.log T := by dsimp [u,width]; field_simp
  have hT10 : 10 ≤ T := by linarith [Real.add_one_le_exp (32*(k:ℝ))]
  have hX : (shortX u : ℝ) ≤ Real.exp (2*u) := Nat.floor_le (Real.exp_pos _).le
  have hX1 : (1:ℝ) ≤ shortX u := by
    exact_mod_cast (ranges (by linarith : 0 ≤ u)).1.trans (ranges (by linarith : 0 ≤ u)).2
  have hs : (shortX u : ℝ)^(4*k) ≤ Real.sqrt T := by
    calc
      _ ≤ Real.exp (2*u)^(4*k) := pow_le_pow_left₀ (by positivity) hX _
      _ = Real.sqrt T := by
        rw [← Real.exp_nat_mul, Real.sqrt_eq_rpow, Real.rpow_def_of_pos ht]
        congr 1
        push_cast
        nlinarith only [hlen]
  have hsT : Real.sqrt T ≤ T := Real.sqrt_le_self_iff.mpr (Or.inr (by linarith))
  have hY : (shortY u : ℝ) ≤ shortX u := by exact_mod_cast (ranges (by linarith : 0 ≤ u)).2
  refine ⟨hT10,hu,?_,hs,(pow_le_pow_left₀ (by positivity) hY _).trans (hs.trans hsT),?_⟩
  · rw [← Real.exp_log ht]
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_right hk1 (show 0 ≤ u by linarith)
    nlinarith only [hh,hlen,hu]
  · exact (pow_le_pow_right₀ hX1 (by omega : 2*k ≤ 4*k)).trans (hs.trans hsT)

def corrected (t : ℝ) : ℝ := Serr t - 7/8
def principal (k : ℕ) (T t : ℝ) : ℝ :=
  let u := width T k
  (primeBlock (density u) (shortX u) t).im / Real.pi

lemma bounded_residual (hRH : RHyp) (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, Real.exp (32*k) ≤ T →
      (∫ t in T..2*T, (corrected t - principal k T t)^(2*k)) ≤ C*T := by
  obtain ⟨A,hA,hSr⟩ := Serr_sub_Sapprox
  obtain ⟨K,hK,hSel⟩ := selberg_Sapprox hRH
  obtain ⟨D,hD,hDol⟩ := Dol_signed
  obtain ⟨B,hB,hPol⟩ := Pol_decomp
  obtain ⟨C,hC,hLog⟩ := sum_log_sq_div_prime_le
  let C₀ := A + K*B + K*(32*(k:ℝ)+1) + D
  have h₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  refine ⟨4^(2*k)*((3:ℝ)*k.factorial + 3*k.factorial*(K^2*(4+C))^k + C₀^(2*k)),
    by positivity, ?_⟩
  intro T hT
  obtain ⟨hT10,hu,he,hX4,hY4,hX2⟩ := width_bounds hk hT
  set u := width T k
  have hu0 : 0 < u := by linarith
  have hT0 : 0 < T := by linarith
  have hlen : 16*(k:ℝ)*u = Real.log T := by dsimp [u,width]; field_simp
  obtain ⟨a₂,ha₂,hD'⟩ := hDol u hu
  obtain ⟨a₁,ha₁,hP⟩ := hPol u hu
  set X := shortX u
  set Y := shortY u
  let b := fun p => ((K/u : ℝ) : ℂ) * a₁ p
  let g₁ := fun t => ‖primePoly a₂ 2 Y t‖
  let g₂ := fun t => ‖primePoly b 1 X t‖
  have hX1 := (ranges hu0.le).1.trans (ranges hu0.le).2
  have hlogX : Real.log (X:ℝ) ≤ 2*u := by
    have ht : (0:ℝ) < X := by exact_mod_cast zero_lt_one.trans_le hX1
    exact (Real.log_le_log ht (Nat.floor_le (Real.exp_pos (2*u)).le)).trans_eq (Real.log_exp _)
  have hX0 : 0 ≤ Real.log (X:ℝ) := Real.log_natCast_nonneg _
  have hmass₁ : ∑ p ∈ primesUpTo Y, ‖a₂ p‖ ^ 2 ≤ 1 :=
    (Finset.sum_le_sum fun p hp => ha₂ p (Finset.mem_filter.mp hp).2).trans (sum_inv_sq_prime_le_one _)
  have hmass₂ : ∑ p ∈ primesUpTo X, ‖b p‖ ^ 2 ≤ K^2*(4+C) := by
    have hnn : 0 ≤ K/u := div_nonneg hK.le hu0.le
    have heq : ∑ p ∈ primesUpTo X, ‖b p‖ ^ 2 =
        (K/u)^2 * ∑ p ∈ primesUpTo X, ‖a₁ p‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [show ‖b p‖ = (K/u)*‖a₁ p‖ by rw [show b p = ((K/u:ℝ):ℂ)*a₁ p from rfl,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hnn],mul_pow]
    have h2 : Real.log (X:ℝ) * (Real.log (X:ℝ)+C) ≤ u^2*(4+C) := by
      have hh := mul_le_mul hlogX (show Real.log (X:ℝ)+C ≤ 2*u+C by linarith) (by positivity) (by positivity : 0 ≤ 2*u)
      have hh' : 0 ≤ u*C*(u-2) := by positivity
      nlinarith only [hh,hh']
    have hea : ∑ p ∈ primesUpTo X, ‖a₁ p‖ ^ 2 ≤ u^2*(4+C) :=
      (Finset.sum_le_sum fun p hp => ha₁ p (Finset.mem_filter.mp hp).2).trans ((hLog X hX1).trans h2)
    rw [heq]
    calc
      _ ≤ (K/u)^2 * (u^2*(4+C)) := mul_le_mul_of_nonneg_left hea (sq_nonneg _)
      _ = _ := by field_simp
  have hscale t : g₂ t = (K/u) * ‖primePoly a₁ 1 X t‖ := by
    have h : primePoly b 1 X t = ((K/u:ℝ):ℂ)* primePoly a₁ 1 X t := by
      unfold primePoly b
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    unfold g₂
    rw [h,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have hpoint : ∀ t ∈ Set.Icc T (2*T), ¬ IsOrd t →
      |corrected t - principal k T t| ≤ g₁ t + g₂ t + 0 + C₀ := by
    intro t ht hno
    have ht10 := hT10.trans ht.1
    have ht0 : 0 < t := by linarith
    have hS := hSel u t hu ht10 (he.trans ht.1) hno
    have hD'' := hD' t
    rw [show primePoly (G8a1 (sig1 u) ⌊Real.exp (2*u)⌋₊
      (fun n => ArithmeticFunction.vonMangoldt n / Real.log n * G8W u n))
      1 ⌊Real.exp (2*u)⌋₊ t = primeBlock (density u) X t from prime_term t] at hD''
    have hlogt : Real.log t / u ≤ 32*(k:ℝ) := by
      have hLog2 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
      have hLogt := Real.log_le_log ht0 ht.2
      rw [Real.log_mul (by norm_num) hT0.ne'] at hLogt
      rw [div_le_iff₀ hu0]
      linarith only [hLog2,hLogt,hlen]
    have hPi : 1 ≤ Real.pi := (by linarith [Real.pi_gt_three])
    have hA' : |corrected t - Sapprox t| ≤ A := by
      exact (hSr t (by linarith) hno).trans (div_le_self hA.le (by linarith))
    have hpol : ‖Pol u ((sig1 u : ℂ) + (t : ℂ) * Complex.I)‖ / u ≤
        ‖primePoly a₁ 1 X t‖ / u + B := by
      rw [div_add' _ _ _ hu0.ne']
      exact div_le_div_of_nonneg_right (hP t) hu0.le
    let Q := (primeBlock (density u) X t).im
    have hdiff : |Sapprox t - Q / Real.pi| ≤ g₁ t + g₂ t + K*B + K*(32*(k:ℝ)+1) + D := by
      have heq : |Sapprox t - Q / Real.pi| =
          |Real.pi * Sapprox t - Q| / Real.pi := by
        calc
          _ = |(Real.pi * Sapprox t - Q)/Real.pi| :=
            congrArg abs (by field_simp [Real.pi_ne_zero])
          _ = _ := by rw [abs_div,abs_of_pos Real.pi_pos]
      rw [heq]
      refine (div_le_self (abs_nonneg _) hPi).trans ?_
      have htri := abs_add_le
        (Real.pi * Sapprox t - (Dol u ((sig1 u : ℂ) + (t : ℂ) * Complex.I)).im)
        ((Dol u ((sig1 u : ℂ) + (t : ℂ) * Complex.I)).im - Q)
      rw [sub_add_sub_cancel] at htri
      have hb := mul_le_mul_of_nonneg_left (add_le_add_right (add_le_add hpol hlogt) 1) hK.le
      rw [hscale]
      change |(Dol u ((sig1 u : ℂ) + (t : ℂ) * Complex.I)).im - Q| ≤ g₁ t+D at hD''
      ring_nf at hS hb ⊢
      linarith only [htri,hS,hb,hD'']
    have ht' := abs_add_le (corrected t - Sapprox t) (Sapprox t - Q / Real.pi)
    rw [sub_add_sub_cancel] at ht'
    exact ht'.trans (by dsimp [C₀]; linarith only [hA',hdiff])
  have ha : ∫ t in T..2*T, g₁ t^(2*k) ≤ 3*T*k.factorial := by
    have hi := primePoly_moment a₂ 2 k Y (by decide) (show T ≤ 2*T by linarith)
    change _ ≤ _ at hi
    have hy : (Y:ℝ)^(2*(2*k)) ≤ T := by simpa only [show 2*(2*k)=4*k by ring] using hY4
    have hf := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hmass₁ k
    have hb : (2*T-T)+2*(Y:ℝ)^(2*(2*k)) ≤ 3*T := by linarith
    calc
      _ ≤ _ := hi
      _ ≤ 3*T*k.factorial*1^k := by gcongr
      _ = _ := by simp
  have hb : ∫ t in T..2*T, g₂ t^(2*k) ≤ 3*T*k.factorial*(K^2*(4+C))^k := by
    have hi := primePoly_moment b 1 k X (by decide) (show T ≤ 2*T by linarith)
    have hx : (X:ℝ)^(2*(1*k)) ≤ T := by simpa only [one_mul] using hX2
    have hf := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hmass₂ k
    have hB' : (2*T-T)+2*(X:ℝ)^(2*(1*k)) ≤ 3*T := by linarith
    exact hi.trans (by gcongr)
  have hgc₁ : Continuous g₁ := (continuous_primePoly _ _ _).norm
  have hgc₂ : Continuous g₂ := (continuous_primePoly _ _ _).norm
  have hf := integral_pow_le_of_pointwise k hT0 (fun t => corrected t - principal k T t)
    g₁ g₂ (fun _ => 0) h₀ hgc₁ hgc₂ continuous_const
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (fun _ => le_rfl)
    (ordinates_finite hT0 (2*T))
    (fun t ht hno => hpoint t ht (fun h => hno ⟨ht,h⟩))
  have hn : 2*k ≠ 0 := by omega
  simp only [zero_pow hn, intervalIntegral.integral_zero,add_zero] at hf
  calc
    _ ≤ _ := hf
    _ ≤ 4^(2*k)*(3*T*k.factorial + 3*T*k.factorial*(K^2*(4+C))^k + T*C₀^(2*k)) := by
      gcongr
    _ = _ := by ring



set_option maxHeartbeats 750000 in
lemma prime_reciprocal_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
      |(∑ p ∈ primesUpTo n, 1/(p:ℝ)) - Real.log (Real.log n)| ≤ C := by
  obtain ⟨A,hA,h⟩ := G5Mertens.ES.Mertens.mertensSecond
  let B := G5Mertens.ES.Mertens.mertensSecondConstant
  refine ⟨A / Real.log 2 + |B|, by positivity, ?_⟩
  intro n hn
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hlog := Real.log_le_log (by norm_num : (0:ℝ) < 2) hn'
  have hb := h n hn'
  rw [Nat.floor_natCast] at hb
  rw [← sub_sub] at hb
  change |(∑ p ∈ primesUpTo n, 1/(p:ℝ)) - Real.log (Real.log n) - B| ≤ A / Real.log n at hb
  calc
    _ ≤ |(∑ p ∈ primesUpTo n, 1/(p:ℝ)) - Real.log (Real.log n) - B| + |B| := by
      simpa only [sub_add_cancel] using abs_add_le
        ((∑ p ∈ primesUpTo n, 1/(p:ℝ)) - Real.log (Real.log n) - B) B
    _ ≤ _ := add_le_add_left
      (hb.trans (div_le_div_of_nonneg_left hA.le (Real.log_pos (by norm_num)) hlog)) _

lemma density_lower {u : ℝ} (hu : 0 < u) {p : ℕ} (hp : p.Prime) (hpy : p ≤ shortY u) :
    1/(p : ℝ) - (4/u)*(Real.log p / p) ≤ density u p ^ 2 := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hp' : p ≤ ⌊Real.exp u⌋₊ := hpy
  unfold density G8W
  rw [if_pos hp',one_mul,← Real.rpow_mul_natCast hp0.le,
    show (-sig1 u)*(2:ℕ)=(-1) + -(4/u) by unfold sig1; push_cast; ring,
    Real.rpow_add hp0,Real.rpow_neg_one,Real.rpow_def_of_pos hp0]
  have he := Real.add_one_le_exp (Real.log p * -(4/u))
  have hh := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (p:ℝ)⁻¹)
  convert hh using 1 <;> ring

def variance (k : ℕ) (T : ℝ) : ℝ :=
  let u := width T k
  ∑ p ∈ primesUpTo (shortX u), (density u p)^2

lemma variance_bound (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, Real.exp (32*k) ≤ T →
      |variance k T - Real.log (Real.log T)| ≤ C := by
  obtain ⟨D,hD,hRec⟩ := prime_reciprocal_bound
  obtain ⟨E,hE,hLog⟩ := sum_log_div_prime_le
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨D+4+2*E+Real.log (32*k), by
    have h : 1 ≤ (32:ℝ)*k := by linarith
    have hl := Real.log_nonneg h
    positivity, ?_⟩
  intro T hT
  obtain ⟨hT10,hu,hx,_,_,_⟩ := width_bounds hk hT
  set u := width T k
  set X := shortX u
  set Y := shortY u
  have hu0 : 0 < u := by linarith
  have ht0 : 0 < T := by linarith
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hy2 : 2 ≤ Y := by
    apply Nat.le_floor
    have h := Real.add_one_le_exp u
    norm_num
    linarith
  have hr := ranges hu0.le
  have hx2 : 2 ≤ X := hy2.trans hr.2
  have hypos : (0:ℝ) < Y := by exact_mod_cast zero_lt_two.trans_le hy2
  have hxpos : (0:ℝ) < X := by exact_mod_cast zero_lt_two.trans_le hx2
  have hylog : 0 < Real.log (Y:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hxlog : 0 < Real.log (X:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hXle : (X : ℝ) ≤ T := (Nat.floor_le (Real.exp_pos (2*u)).le).trans hx
  have hyup : Real.log (Y:ℝ) ≤ u :=
    (Real.log_le_log hypos (Nat.floor_le (Real.exp_pos u).le)).trans_eq (Real.log_exp _)
  have hylow : u/2 ≤ Real.log (Y:ℝ) := by
    have hY1 : (1:ℝ) ≤ Y := by exact_mod_cast hr.1
    have h : Real.exp u < (Y:ℝ)+1 := Nat.lt_floor_add_one (Real.exp u)
    have he : Real.exp u ≤ 2 * (Y:ℝ) := by linarith
    have hh := Real.log_le_log (Real.exp_pos u) he
    rw [Real.log_exp,Real.log_mul (by norm_num) hypos.ne'] at hh
    linarith only [hh,Real.log_two_lt_d9,hu]
  have hylo' : Real.log (Real.log T) - Real.log (32*k) ≤ Real.log (Real.log (Y:ℝ)) := by
    have he : Real.log T / (32*k) = u/2 := by dsimp [u,width]; ring
    rw [← Real.log_div hlogT.ne' (by positivity),he]
    exact Real.log_le_log (by positivity) hylow
  have hxle' : Real.log (Real.log (X:ℝ)) ≤ Real.log (Real.log T) :=
    Real.log_le_log hxlog (Real.log_le_log hxpos hXle)
  have hle : variance k T ≤ Real.log (Real.log (X:ℝ)) + D := by
    refine (show variance k T ≤ ∑ p ∈ primesUpTo X, 1/(p:ℝ) from Finset.sum_le_sum ?_).trans ?_
    · intro p hp
      obtain ⟨hh,hp'⟩ := Finset.mem_filter.mp hp
      exact density_sq_le hu0 hp' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hh))
    · have hh := (abs_le.mp (hRec X hx2)).2
      linarith
  have hge : Real.log (Real.log (Y:ℝ)) - D - (4+2*E) ≤ variance k T := by
    have hs : primesUpTo Y ⊆ primesUpTo X := by
      apply Finset.filter_subset_filter
      exact Finset.range_mono (Nat.succ_le_succ hr.2)
    have hb : (4/u)*∑ p ∈ primesUpTo Y, Real.log p / p ≤ 4+2*E := by
      calc
        _ ≤ (4/u)*(Real.log (Y:ℝ)+E) := mul_le_mul_of_nonneg_left (hLog Y) (by positivity)
        _ ≤ _ := by
          rw [div_mul_eq_mul_div,div_le_iff₀ hu0]
          nlinarith only [hyup,mul_nonneg hE (show 0 ≤ u-2 by linarith)]
    have hsum :
        ∑ p ∈ primesUpTo Y, (1/(p:ℝ) - (4/u)*(Real.log p/p)) ≤ variance k T := by
      refine (Finset.sum_le_sum ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hs fun p _ _ => sq_nonneg _)
      intro p hp
      obtain ⟨hh,hp'⟩ := Finset.mem_filter.mp hp
      exact density_lower hu0 hp' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hh))
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
    have hh := (abs_le.mp (hRec Y hy2)).1
    linarith
  rw [abs_le]
  constructor
  · linarith only [hylo',hge]
  · have h : 1 ≤ (32:ℝ)*k := by linarith
    linarith only [hle,hxle',hE,Real.log_nonneg h]



def loglog (T : ℝ) := Real.log (Real.log T)
def normalize (k : ℕ) (T : ℝ) (f : ℝ → ℝ) :=
  (∫ t in T..2*T, f t^(2*k))/(T*(loglog T)^k)
def gaussianCoeff (k : ℕ) : ℝ :=
  (((2*k).choose k : ℝ)/4^k)*(k.factorial:ℝ)/Real.pi^(2*k)

lemma loglog_atTop : Tendsto loglog atTop atTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

lemma tendsto_close {f g e : ℝ → ℝ} {l : ℝ} (hg : Tendsto g atTop (𝓝 l))
    (he : Tendsto e atTop (𝓝 0)) (h : ∀ᶠ T in atTop, |f T - g T| ≤ e T) :
    Tendsto f atTop (𝓝 l) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hg.sub he)
    (by simpa using hg.add he) ?_ ?_
  · filter_upwards [h] with T hT
    linarith [(abs_le.mp hT).1]
  · filter_upwards [h] with T hT
    linarith [(abs_le.mp hT).2]

lemma variance_ratio (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun T => variance k T / loglog T) atTop (𝓝 1) := by
  obtain ⟨C,hC,h⟩ := variance_bound k hk
  have he : Tendsto (fun T => C / loglog T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop loglog_atTop
  refine tendsto_close (g := fun _ => 1) tendsto_const_nhds he ?_
  filter_upwards [eventually_ge_atTop (Real.exp (32*k)), loglog_atTop.eventually (eventually_gt_atTop 0)] with T hT hT'
  have hh : variance k T / loglog T - 1 = (variance k T - loglog T)/loglog T := by field_simp
  rw [hh,abs_div,abs_of_pos hT']
  exact div_le_div_of_nonneg_right (h T hT) hT'.le

lemma principal_limit (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun T => normalize k T (principal k T)) atTop (𝓝 (gaussianCoeff k)) := by
  let R := fun T => variance k T / loglog T
  let B : ℝ := ((2*k).choose k : ℝ) / 4^k
  let A : ℝ := Real.pi^(2*k)
  let C : ℝ := B*(k.factorial:ℝ)*(k:ℝ)^2/A
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hR := variance_ratio k hk
  have hG : Tendsto (fun T => gaussianCoeff k * (R T)^k) atTop (𝓝 (gaussianCoeff k)) := by
    simpa using (hR.pow k).const_mul (gaussianCoeff k)
  have hz₁ : Tendsto (fun T : ℝ => (2/A)/Real.sqrt T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  have hz₂ : Tendsto (fun T => C * (R T)^(k-1)/loglog T) atTop (𝓝 0) :=
    ((hR.pow _).const_mul C).div_atTop loglog_atTop
  refine tendsto_close hG (by simpa using hz₁.add hz₂) ?_
  filter_upwards [eventually_ge_atTop (Real.exp (32*k)), loglog_atTop.eventually (eventually_ge_atTop 1)] with T hT hL
  obtain ⟨hT10,hu,_,hX4,_,_⟩ := width_bounds hk hT
  set u := width T k
  set X := shortX u
  set L := loglog T
  set H := variance k T
  have hu0 : 0 < u := by linarith
  have hL0 : 0 < L := by linarith
  have hT0 : 0 < T := by linarith
  have hTL : 0 < T*L^k := by positivity
  have hH : 0 ≤ H := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hX1 := (ranges hu0.le).1.trans (ranges hu0.le).2
  have hc : ∀ p ∈ primesUpTo X, 0 ≤ density u p ∧ density u p ≤ 1 := by
    intro p hp
    obtain ⟨hh,hp'⟩ := Finset.mem_filter.mp hp
    exact density_le_one hu0 hp' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hh))
  let D := diagonal (primesUpTo X) (density u) k k
  let J := ∫ t in T..2*T, (primeBlock (density u) X t).im^(2*k)
  have hm : |J - T*B*D| ≤ 2*Real.sqrt T := (even_integral hX1 _ hc k T).trans
    (mul_le_mul_of_nonneg_left hX4 (by norm_num))
  have hd : |D - (k.factorial : ℝ)*H^k| ≤ (k.factorial:ℝ)*(k:ℝ)^2*H^(k-1) :=
    diagonal_error (primesUpTo X) (fun p hp => (Finset.mem_filter.mp hp).2)
      (density u) (fun p hp => (pow_le_pow_left₀ (hc p hp).1 (hc p hp).2 2).trans_eq (by norm_num))
  have hJ : normalize k T (principal k T) = J/(A*(T*L^k)) := by
    unfold normalize principal
    simp_rw [div_pow,div_eq_mul_inv]
    rw [intervalIntegral.integral_mul_const]
    ring
  have hE : normalize k T (principal k T) - gaussianCoeff k * R T ^ k =
      (J-T*B*D)/(A*(T*L^k)) + B/A*(D-(k.factorial:ℝ)*H^k)/L^k := by
    rw [hJ]
    change _ - (B*(k.factorial:ℝ)/A)*(H/L)^k = _
    rw [div_pow]
    field_simp
    <;> ring
  have hb₁ : (2*Real.sqrt T)/(A*(T*L^k)) ≤ (2/A)/Real.sqrt T := by
    have hs := Real.sq_sqrt hT0.le
    have hs0 := Real.sqrt_pos.2 hT0
    have hLk : 1 ≤ L^k := one_le_pow₀ hL
    have he : (2*Real.sqrt T)/(A*(T*L^k)) = ((2/A)/Real.sqrt T)/(L^k) := by
      field_simp [hs0.ne']; nlinarith [Real.sq_sqrt hT0.le]
    rw [he]
    exact div_le_self (by positivity) hLk
  have hb₂ : (B/A)*((k.factorial:ℝ)*(k:ℝ)^2*H^(k-1))/L^k =
      C*R T^(k-1)/L := by
    change B/A*((k.factorial:ℝ)*(k:ℝ)^2*H^(k-1))/L^k = C*(H/L)^(k-1)/L
    have hpow : L^k = L^(k-1)*L := by
      simpa only [show k - 1 + 1 = k by omega] using pow_succ L (k-1)
    rw [hpow]
    rw [div_pow]
    dsimp [C]
    field_simp
    <;> ring
  rw [hE]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div,abs_of_pos (mul_pos hA hTL)]
    exact (div_le_div_of_nonneg_right hm (by positivity)).trans hb₁
  · rw [abs_div,abs_mul,abs_of_nonneg (div_nonneg hB hA.le),abs_of_pos (pow_pos hL0 k)]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by positivity)) (by positivity)).trans_eq hb₂




lemma pow_comparison {n : ℕ} (hn : n ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a b : ℝ, |a|^n ≤ (1+δ)*|b|^n + K*|a-b|^n := by
  let u := (1+δ)^((n : ℝ)⁻¹)
  have hu : 1 < u := Real.one_lt_rpow (by linarith) (by positivity)
  have hup : u^n = 1+δ := Real.rpow_inv_natCast_pow (by positivity) hn
  let q := u - 1
  have hq : 0 < q := sub_pos.mpr hu
  refine ⟨(1+1/q)^n, by positivity, ?_⟩
  intro a b
  have htri : |a| ≤ |b|+|a-b| := by
    simpa only [add_sub_cancel, add_comm] using abs_add_le (a-b) b
  by_cases h : |a-b| ≤ q*|b|
  · have hb : |a| ≤ u*|b| := by dsimp [q] at h; linarith
    have hh := pow_le_pow_left₀ (abs_nonneg a) hb n
    rw [mul_pow,hup] at hh
    exact hh.trans (le_add_of_nonneg_right (by positivity))
  · have hb : |b| ≤ (1/q)*|a-b| := by
      rw [one_div,mul_comm,← div_eq_mul_inv,le_div_iff₀ hq]
      linarith [lt_of_not_ge h]
    have hh : |a| ≤ (1+1/q)*|a-b| := by linarith
    exact (pow_le_pow_left₀ (abs_nonneg a) hh n).trans
      (by rw [mul_pow]; exact le_add_of_nonneg_left (by positivity))

lemma even_pow_comparison {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a b : ℝ, a^(2*k) ≤ (1+δ)*b^(2*k) + K*(a-b)^(2*k) := by
  obtain ⟨K,hK,h⟩ := pow_comparison (n := 2*k) (by omega) hδ
  refine ⟨K,hK,fun a b => ?_⟩
  simpa only [pow_mul _ 2 k,sq_abs] using h a b

lemma corrected_measurable : Measurable corrected := by
  unfold corrected Serr
  have hz : Monotone Nz := by
    intro a b h
    rw [G1_Nz_eq,G1_Nz_eq]
    exact_mod_cast AnalyticNumberTheory.RiemannZeta.zeroCountUpTo_mono h
  exact (hz.measurable.sub
    ((measurable_id.div_const _).mul (Real.measurable_log.comp (measurable_id.div_const _)))).sub_const _

lemma principal_cont (k : ℕ) (T : ℝ) : Continuous (principal k T) := by
  exact (Complex.continuous_im.comp (primeBlock_cont _ _)).div_const _

lemma intervalIntegrable_pow_of_bound {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : Measurable f) {M : ℝ} (hM : ∀ t ∈ Set.Icc a b, |f t| ≤ M) (j : ℕ) :
    IntervalIntegrable (fun t => f t^j) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine Measure.integrableOn_of_bounded (by simp) (hf.pow_const j).aestronglyMeasurable
    (M := M^j) ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  exact Eventually.of_forall fun t ht => by
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hM t (Set.Ioc_subset_Icc_self ht)) _

lemma moment_integrable (k : ℕ) {T : ℝ} (hT : 2 ≤ T) :
    IntervalIntegrable (fun t => corrected t^(2*k)) volume T (2*T) ∧
    IntervalIntegrable (fun t => principal k T t^(2*k)) volume T (2*T) ∧
    IntervalIntegrable (fun t => (corrected t - principal k T t)^(2*k)) volume T (2*T) := by
  have hab : T ≤ 2*T := by linarith
  obtain ⟨C,hC,hS⟩ := abs_Serr_le_log
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (principal_cont k T).continuousOn
    (s := Set.Icc T (2*T))
  have hA : ∀ t ∈ Set.Icc T (2*T), |corrected t| ≤ C * Real.log (2*T) + |(7/8 : ℝ)| := by
    intro t ht
    have ht2 : 2 ≤ t := hT.trans ht.1
    exact (abs_sub _ _).trans (add_le_add_left
      ((hS t ht2).trans (mul_le_mul_of_nonneg_left
        (Real.log_le_log (by linarith) ht.2) hC.le)) _)
  have hB : ∀ t ∈ Set.Icc T (2*T), |principal k T t| ≤ D :=
    fun t ht => by simpa only [Real.norm_eq_abs] using hD t ht
  refine ⟨intervalIntegrable_pow_of_bound hab corrected_measurable hA _, 
    intervalIntegrable_pow_of_bound hab (principal_cont k T).measurable hB _, ?_⟩
  exact intervalIntegrable_pow_of_bound hab (corrected_measurable.sub (principal_cont k T).measurable)
    (fun t ht => (abs_sub _ _).trans (add_le_add (hA t ht) (hB t ht))) _

lemma normalize_moment_comparison {k : ℕ} {T B K L : ℝ} (hT : 0 < T) (hL : 0 < loglog T)
    (hK : 0 ≤ K) {a b : ℝ → ℝ}
    (ha : IntervalIntegrable (fun t => a t^(2*k)) volume T (2*T))
    (hb : IntervalIntegrable (fun t => b t^(2*k)) volume T (2*T))
    (hd : IntervalIntegrable (fun t => (a t-b t)^(2*k)) volume T (2*T))
    (h : ∀ t, a t^(2*k) ≤ B*b t^(2*k) + K*(a t-b t)^(2*k))
    (hC : (∫ t in T..2*T, (a t-b t)^(2*k)) ≤ L*T) :
    normalize k T a ≤ B*normalize k T b + K*L/(loglog T)^k := by
  have hab : T ≤ 2*T := by linarith
  have hI := intervalIntegral.integral_mono_on hab ha
    ((hb.const_mul B).add (hd.const_mul K)) (fun t _ => h t)
  simp only [intervalIntegral.integral_add (hb.const_mul B) (hd.const_mul K),
    intervalIntegral.integral_const_mul] at hI
  have hh := hI.trans (add_le_add_right (mul_le_mul_of_nonneg_left hC hK) _)
  have hdiv : 0 < T*(loglog T)^k := by positivity
  unfold normalize
  apply (div_le_iff₀ hdiv).mpr
  convert hh using 1
  field_simp
  <;> ring

lemma corrected_limit (hRH : RHyp) (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun T => normalize k T corrected) atTop (𝓝 (gaussianCoeff k)) := by
  obtain ⟨C,hC,hres⟩ := bounded_residual hRH k hk
  let G := gaussianCoeff k
  have hG : 0 ≤ G := by dsimp [G,gaussianCoeff]; positivity
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  let δ := min 1 (ε/(8*(G+1)))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hεG : δ*G ≤ ε/8 := by
    have h : δ ≤ ε/(8*(G+1)) := min_le_right _ _
    have hh := (le_div_iff₀ (by positivity : 0 < 8*(G+1))).mp h
    nlinarith only [hh,hδ.le]
  obtain ⟨K,hK,h⟩ := even_pow_comparison hk hδ
  let E := fun T => K*C/(loglog T)^k
  have hE : Tendsto E atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by omega : k ≠ 0)).comp loglog_atTop)
  filter_upwards [eventually_ge_atTop (Real.exp (32*k)),
    loglog_atTop.eventually (eventually_gt_atTop 0),
    Metric.tendsto_nhds.1 (principal_limit k hk) (ε/8) (by positivity),
    Metric.tendsto_nhds.1 hE (ε/8) (by positivity)] with T hT hL hP hE'
  obtain ⟨hT10,_,_,_,_,_⟩ := width_bounds hk hT
  obtain ⟨hA,hB,hD⟩ := moment_integrable k (by linarith : 2 ≤ T)
  have hT0 : 0 < T := by linarith
  have hsym (t : ℝ) : (principal k T t-corrected t)^(2*k) =
      (corrected t-principal k T t)^(2*k) := by
    rw [← neg_sub, neg_pow, pow_mul (-1 : ℝ) 2 k]
    simp
  have hDR : IntervalIntegrable (fun t => (principal k T t-corrected t)^(2*k)) volume T (2*T) := by
    simpa only [hsym] using hD
  have hres' : (∫ t in T..2*T, (principal k T t-corrected t)^(2*k)) ≤ C*T := by
    simpa only [hsym] using hres T hT
  have hAB := normalize_moment_comparison hT0 hL hK hA hB hD
    (fun t => h (corrected t) (principal k T t)) (hres T hT)
  have hBA := normalize_moment_comparison hT0 hL hK hB hA hDR
    (fun t => h (principal k T t) (corrected t)) hres'
  rw [Real.dist_eq,abs_lt] at hP hE' ⊢
  simp only [sub_zero] at hE'
  let F := normalize k T corrected
  let P := normalize k T (principal k T)
  change -ε < F-G ∧ F-G < ε
  change F ≤ (1+δ)*P + E T at hAB
  change P ≤ (1+δ)*F + E T at hBA
  have hPlo : G-ε/8 < P := by linarith only [hP.1]
  have hPhi : P < G+ε/8 := by linarith only [hP.2]
  have hupper := mul_le_mul_of_nonneg_left hPhi.le (show 0 ≤ 1+δ by positivity)
  have hsmall := mul_le_mul_of_nonneg_right hδ1 (show 0 ≤ ε/8 by positivity)
  constructor
  · by_contra! hf
    have hh := mul_le_mul_of_nonneg_left (show F ≤ G-ε by linarith)
      (show 0 ≤ 1+δ by positivity)
    nlinarith only [hh,hPlo,hBA,hE'.2,hεG,mul_nonneg hδ.le hε.le,hε]
  · nlinarith only [hupper,hsmall,hAB,hE'.2,hεG,hε]

lemma frozen_count_eq (T : ℝ) :
    (∑ᶠ ρ : ℂ, if 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ riemannZeta ρ = 0
      then (analyticOrderNatAt riemannZeta ρ : ℝ) else 0) = Nz T := by
  classical
  let S := {ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ riemannZeta ρ = 0}
  let w : ℂ → ℝ := fun ρ => analyticOrderNatAt riemannZeta ρ
  have hf (ρ : ℂ) : (if 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ riemannZeta ρ = 0
      then (analyticOrderNatAt riemannZeta ρ : ℝ) else 0) = S.indicator w ρ := by
    simp only [Set.indicator_apply,S,Set.mem_setOf_eq,w]
  simp_rw [hf]
  change (∑ᶠ ρ, S.indicator w ρ) = ∑' ρ : S, w ρ
  rw [tsum_subtype S w]
  exact (tsum_eq_finsum ((zeros_finite T).subset Set.support_indicator_subset)).symm

lemma gaussianCoeff_eq (k : ℕ) :
    gaussianCoeff k =
      ((Nat.factorial (2*k) : ℝ)/((Nat.factorial k : ℝ)*(2*Real.pi)^(2*k))) := by
  have hh := Nat.choose_mul_factorial_mul_factorial (n := 2*k) (k := k) (by omega)
  rw [show 2*k-k=k by omega] at hh
  have hhc : ((2*k).choose k : ℝ)*(k.factorial:ℝ)*(k.factorial:ℝ) = ((2*k).factorial:ℝ) := by
    exact_mod_cast hh
  have hpow : (2:ℝ)^(2*k) = 4^k := by rw [pow_mul]; norm_num
  unfold gaussianCoeff
  rw [mul_pow,hpow]
  field_simp
  nlinarith only [hhc]

lemma frozen_from_rh (hRH : RHyp) :
    let N : ℝ → ℝ := fun T =>
      ∑ᶠ ρ : ℂ, if 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ riemannZeta ρ = 0
        then (analyticOrderNatAt riemannZeta ρ : ℝ) else 0
    ∀ k : ℕ, 1 ≤ k →
      Tendsto
        (fun T : ℝ =>
          (∫ t in T..(2 * T),
            (N t - ((t / (2 * Real.pi)) * Real.log (t / (2 * Real.pi * Real.exp 1)) + 7 / 8)) ^ (2 * k)) /
            (T * (Real.log (Real.log T)) ^ k))
        atTop
        (nhds ((Nat.factorial (2 * k) : ℝ) / ((Nat.factorial k : ℝ) * (2 * Real.pi) ^ (2 * k)))) := by
  classical
  dsimp only
  intro k hk
  rw [← gaussianCoeff_eq]
  have hc (t : ℝ) : Nz t - ((t / (2 * Real.pi)) *
      Real.log (t / (2 * Real.pi * Real.exp 1)) + 7 / 8) = corrected t := by
    unfold corrected Serr
    ring
  simpa only [frozen_count_eq,hc,normalize,loglog] using corrected_limit hRH k hk




lemma rhyp_of_riemannHypothesis (hRH : RiemannHypothesis) : RHyp := by
  intro s h0 h1 hz
  have ht : ¬∃ n : ℕ, s = -2 * (n + 1) := by
    rintro ⟨n, rfl⟩
    simp at h0
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hs : s ≠ 1 := by
    rintro rfl
    norm_num at h1
  exact hRH s hz ht hs


end
end SelbergMoments

theorem Conjectures.Goldbach.Selberg1946ZetaArgumentSOfTMomentsV2 : (by
  classical
  exact
    let N : ℝ → ℝ := fun T =>
      ∑ᶠ ρ : ℂ, if 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ riemannZeta ρ = 0
        then (analyticOrderNatAt riemannZeta ρ : ℝ) else 0
    ∀ k : ℕ, 1 ≤ k →
      Filter.Tendsto
        (fun T : ℝ =>
          (∫ t in T..(2 * T),
            (N t - ((t / (2 * Real.pi)) * Real.log (t / (2 * Real.pi * Real.exp 1)) + 7 / 8)) ^ (2 * k)) /
            (T * (Real.log (Real.log T)) ^ k))
        Filter.atTop
        (nhds ((Nat.factorial (2 * k) : ℝ) / ((Nat.factorial k : ℝ) * (2 * Real.pi) ^ (2 * k))))) := by
  exact SelbergMoments.frozen_from_rh
    (SelbergMoments.rhyp_of_riemannHypothesis riemannHypothesis)
