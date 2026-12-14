import Conjectures.TwinPrimes.RefinedChenCount1715218.NormalPack046
import Conjectures.TwinPrimes.RefinedChenCount1715218.BasePack047
import Conjectures.TwinPrimes.RefinedChenCount1715218.NormalPack021
import Conjectures.TwinPrimes.RefinedChenCount1715218.TailPack006

section PartNormalMarked

noncomputable section
namespace Chen1715.Normal

open Chen1715.Base ChenCore Dyadic2k.RI BuchstabSwitching Filter Finset Real

def coarse (X : ℕ) := ⌈(X:ℝ)^z⌉₊
def auxWeight (X : ℕ) (u : ℝ) := rosserArithmeticWeight (large X u) (coarse X) true

structure Regular (X : ℕ) : Prop where
  hx : 1 < (X:ℝ)
  hz : 2 ≤ (X:ℝ)^z
  hl : (X:ℝ)^z ≤ lowerLevel X
  hm : ∀ j ∈ bins X, (X:ℝ)^z ≤ markLevel X j

theorem regular : ∀ᶠ X : ℕ in atTop, Regular X := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1:ℝ)),
    ((tendsto_rpow_atTop Profile.z_pos).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (2:ℝ)), Profile.lower_window,Profile.mark_window] with X hx hz hl hm
  change 2 ≤ (X:ℝ)^z at hz
  refine ⟨hx,hz,le_trans (by nlinarith only [hz]) hl,?_⟩
  intro j hj
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hj
  exact (hm r hr).1

theorem Regular.mark {X : ℕ} (h : Regular X) {j : ℕ} (hj : j ∈ bins X) :
    2 ≤ markLevel X j := by exact_mod_cast h.hz.trans (h.hm j hj)

theorem Regular.low {X : ℕ} (h : Regular X) : 2 ≤ lowerLevel X := by
  exact_mod_cast h.hz.trans h.hl

theorem Regular.aux {X : ℕ} (h : Regular X) : 2 ≤ coarse X := by
  exact_mod_cast h.hz.trans (Nat.le_ceil _)

def initial (X : ℕ) : ℝ :=
  ∑ n ∈ range (X+1), Prime.logPrimeWeight n * sieveSetIndicator (allPrimes X) (n+2)

def marked (X j : ℕ) : ℝ :=
  ∑ n ∈ range (X+1), Prime.logPrimeWeight n *
    ∑ r ∈ markBin X j, if r ∣ n+2 then sieveSetIndicator (allPrimes X) (n+2) else 0

def markMass (X : ℕ) (u : ℝ) : ℝ :=
  ∑ r ∈ marks X, chenG r * density X (Nat.log 2 r) (markLevel X (Nat.log 2 r)) (large X u)

theorem sum_bins (X : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ bins X, ∑ r ∈ markBin X j, f r) = ∑ r ∈ marks X, f r :=
  sum_fiberwise_of_maps_to (fun _ hr => mem_image_of_mem (Nat.log 2) hr) _

theorem signal_eq (X : ℕ) :
    signal X = initial X - (∑ j ∈ bins X, marked X j) / 2 := by
  unfold signal initial marked
  rw [sum_comm (s := bins X),sum_div,← sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  rw [← mul_sum,sum_bins,← sum_filter,sum_const,nsmul_eq_mul]
  unfold allPrimes
  ring

theorem marked_le {e u : ℝ} {X U j : ℕ} {l h : ArithmeticFunction ℝ}
    (hx : Regular X) (hu : u ≤ z) (hj : j ∈ bins X) (hs : SeedPair e u X U l h) :
    marked X j ≤ markedDirect X (markBin X j) (h * markedWeight X j u) := by
  refine sum_le_sum fun n _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun r _ => ?_) (logWeight_nonneg n)
  by_cases hr : r ∣ n+2
  · rw [ite_eq_left hr,ite_eq_left hr,← primes_eq hx.hx hu]
    exact Base.rChen_complete_pointwise (X := X) (j := j)
      (fun p hp => (large_info X u p hp).1) (disjoint hx.hx u) (hx.mark hj)
      hs.high.support (fun m hm => (hs.point m hm).2) (by omega)
  · simp [hr]

theorem marked_eq {u : ℝ} {X U j : ℕ} {h : ArithmeticFunction ℝ}
    (hx : Regular X) (hu : u ≤ z) (hj : j ∈ bins X) (hs : Seed u X U h) :
    markedDirect X (markBin X j) (h * markedWeight X j u) =
      (X:ℝ) * oddTotientMass U h *
        (∑ r ∈ markBin X j, chenG r * density X (Nat.log 2 r)
          (markLevel X (Nat.log 2 r)) (large X u)) + markedErr u X U h j := by
  have hw := combined_support hx.hx hu hs
    (Base.trimmed_hasPrimeSupport X j _ (markLevel X j) (fun p hp => (large_info X u p hp).1))
  have hb := oddSupport_convolution le_rfl hs.range
    (Base.trimmed_range X j _ (markLevel X j) (large_info X u))
  rw [markedWeight,marked_expand X _ (markBin X j) hb
    (fun _ hr => mark_coprime (mem_filter.mp hr).1 hw)]
  simp only [markedErr,markedWeight,add_left_inj]
  rw [Base.rChen_complete_mass (large_info X u) (disjoint hx.hx u)
    (hx.mark hj) hs.support hs.range]
  rw [mul_sum,sum_mul,mul_sum]
  apply sum_congr rfl
  intro r hr
  obtain ⟨hr,hj⟩ := mem_filter.mp hr
  have hp := (mem_filter.mp (mem_filter.mp hr).1).2.1
  have h2 := Profile.marks_large hr
  rw [hj,chenG,ite_eq_left h2,Nat.totient_prime hp,Nat.cast_sub (by omega),Nat.cast_one]
  ring

theorem mark_total {e u : ℝ} {X U : ℕ} {l h : ArithmeticFunction ℝ}
    (hx : Regular X) (hu : u ≤ z) (hs : SeedPair e u X U l h) :
    (∑ j ∈ bins X, marked X j) ≤
      (X:ℝ) * oddTotientMass U h * markMass X u + ∑ j ∈ bins X, markedErr u X U h j := by
  unfold markMass
  rw [← sum_bins X,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun j hj => (marked_le hx hu hj hs).trans_eq (marked_eq hx hu hj hs.high)

end Chen1715.Normal
end

end PartNormalMarked

section PartNormalMinus

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors,
Conjectures.Goldbach.WeakChen17693SmallFactorTail.SieveBridge.
The even positions of the lower weight replace the upper positions.
Singletons require the additional level hypothesis.
-/

open Finset Filter
open scoped BigOperators Classical

namespace Chen1715.Normal

open private WeakChen17693.filter_ge_descPrimes_eq_image_range WeakChen17693.getD_injOn_range
  WeakChen17693.totient_prod_primes
  from Conjectures.Goldbach.WeakChen17693SmallFactorTail.SieveBridge

theorem DMinus_iff_lowerRosser (D : ℕ) (hD : 2 ≤ D) (S : Finset ℕ) (hs : ∀ p ∈ S, p < D) :
    BuchstabSwitching.DMinus (D : ℝ) S ↔
      S.prod id < D ∧ Dyadic2k.RI.LowerRosserAdmissibleSet D S := by
  set L := BuchstabSwitching.descPrimes S
  have hD1 : (1 : ℝ) < (D : ℝ) := by exact_mod_cast (show 1 < D by omega)
  constructor
  · intro hDM
    have hprod_real : (∏ p ∈ S, (p:ℝ)) < D := by
      by_cases hc : S.card = 1
      · obtain ⟨p,rfl⟩ := Finset.card_eq_one.mp hc
        simpa using (Nat.cast_lt (α := ℝ)).mpr (hs p (by simp))
      exact BuchstabSwitching.DMinus_prod_lt_of_card_ne_one (D : ℝ) S hD1 hc hDM
    have hprod_nat : S.prod id < D := by
      have hcast : ((S.prod id : ℕ) : ℝ) = ∏ p ∈ S, (p : ℝ) := by simp
      exact_mod_cast (hcast ▸ hprod_real)
    refine ⟨hprod_nat, ?_⟩
    intro p hp heven
    have hpL : p ∈ L := (Finset.mem_sort (· ≥ ·)).mpr hp
    obtain ⟨i, hi_lt, rfl⟩ := List.getElem_of_mem hpL
    have heq_p : L[i] = L.getD i 0 := (BuchstabSwitching.getD_eq_getElem hi_lt).symm
    rw [heq_p] at heven ⊢
    have hfilt := WeakChen17693.filter_ge_descPrimes_eq_image_range S hi_lt
    have hinj := WeakChen17693.getD_injOn_range S (Nat.succ_le_of_lt hi_lt)
    rw [hfilt, Finset.card_image_of_injOn hinj, Finset.card_range] at heven
    have hi_odd : i % 2 = 1 := by
      rw [Nat.even_iff] at heven
      omega
    have hall := (BuchstabSwitching.DMinus_iff_forall (D : ℝ) S).mp hDM i hi_lt hi_odd
    rw [hfilt, Finset.prod_image hinj]
    have hcast : ((((Finset.range (i + 1)).prod (fun x => id (L.getD x 0))) *
        L.getD i 0 ^ 2 : ℕ) : ℝ) =
        (∏ j ∈ Finset.range (i + 1), (L.getD j 0 : ℝ)) * (L.getD i 0 : ℝ) ^ 2 := by
      simp
    exact_mod_cast (hcast ▸ hall)
  · rintro ⟨_, hadm⟩
    rw [BuchstabSwitching.DMinus_iff_forall]
    intro i hi_lt hi_odd
    have hpS : L.getD i 0 ∈ S := by
      rw [BuchstabSwitching.getD_eq_getElem hi_lt]
      exact (Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem hi_lt)
    have hfilt := WeakChen17693.filter_ge_descPrimes_eq_image_range S hi_lt
    have hinj := WeakChen17693.getD_injOn_range S (Nat.succ_le_of_lt hi_lt)
    have heven : Even ((S.filter (fun q => L.getD i 0 ≤ q)).card) := by
      rw [hfilt, Finset.card_image_of_injOn hinj, Finset.card_range, Nat.even_iff]
      omega
    have hlt := hadm (L.getD i 0) hpS heven
    rw [hfilt, Finset.prod_image hinj] at hlt
    have hcast : ((((Finset.range (i + 1)).prod (fun x => id (L.getD x 0))) *
        L.getD i 0 ^ 2 : ℕ) : ℝ) =
        (∏ j ∈ Finset.range (i + 1), (L.getD j 0 : ℝ)) * (L.getD i 0 : ℝ) ^ 2 := by
      simp
    exact hcast ▸ (by exact_mod_cast hlt)

theorem oddTotientMass_rosser_eq_WMinus (P : Finset ℕ) (D : ℕ) (hD : 2 ≤ D)
    (hP : ∀ p ∈ P, p.Prime ∧ 2 < p) (hs : ∀ p ∈ P, p < D) :
    Dyadic2k.RI.oddTotientMass D (Dyadic2k.RI.rosserArithmeticWeight P D false) =
      BuchstabSwitching.WMinus ChenCore.chenG (D : ℝ) P := by
  unfold Dyadic2k.RI.oddTotientMass Dyadic2k.RI.oddModuli BuchstabSwitching.WMinus
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have hP_odd : ∀ p ∈ P, p.Prime ∧ Odd p := fun p hp =>
    ⟨(hP p hp).1, (hP p hp).1.odd_of_ne_two (by have := (hP p hp).2; omega)⟩
  let domL := ((Finset.Icc 1 D).filter Odd).filter
    (fun d => Dyadic2k.RI.rosserPermitted P D false d)
  have hlhs_eq :
      (∑ n ∈ (Finset.Icc 1 D).filter Odd,
        Dyadic2k.RI.rosserArithmeticWeight P D false n / (n.totient : ℝ)) =
      ∑ n ∈ domL, (-1 : ℝ) ^ n.primeFactors.card / (n.totient : ℝ) := by
    dsimp only [domL]
    conv_rhs => rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    change Dyadic2k.RI.mainRosser P D false n / (n.totient : ℝ) = _
    rw [Dyadic2k.RI.rosser_signed_indicator]
    split_ifs <;> simp
  rw [hlhs_eq]
  refine Finset.sum_bij (fun n _ => n.primeFactors) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨_, hperm⟩ := Finset.mem_filter.mp hn
    obtain ⟨hdiv, hlt, hadm⟩ := hperm
    have hpf_P : (∏ p ∈ P, p).primeFactors = P := Nat.primeFactors_prod hP_pr
    have hdvd := Nat.mem_divisors.mp hdiv
    have hsub : n.primeFactors ⊆ P := hpf_P ▸ Nat.primeFactors_mono hdvd.1 hdvd.2
    have hsq : Squarefree n := by
      have hsqP : Squarefree (∏ p ∈ P, p) := by
        have h := Nat.squarefree_prod_primeFactors (∏ p ∈ P, p)
        rwa [hpf_P] at h
      exact hsqP.squarefree_of_dvd hdvd.1
    have hprod_eq : n.primeFactors.prod id = n := Nat.prod_primeFactors_of_squarefree hsq
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, ?_⟩
    exact (DMinus_iff_lowerRosser D hD n.primeFactors
      (fun p hp => hs p (hsub hp))).mpr ⟨hprod_eq.symm ▸ hlt, hadm⟩
  · intro a ha b hb hab
    obtain ⟨_, hpa⟩ := Finset.mem_filter.mp ha
    obtain ⟨_, hpb⟩ := Finset.mem_filter.mp hb
    have hpf_P : (∏ p ∈ P, p).primeFactors = P := Nat.primeFactors_prod hP_pr
    have hsqP : Squarefree (∏ p ∈ P, p) := by
      have h := Nat.squarefree_prod_primeFactors (∏ p ∈ P, p)
      rwa [hpf_P] at h
    have hsqa : Squarefree a := hsqP.squarefree_of_dvd (Nat.mem_divisors.mp hpa.1).1
    have hsqb : Squarefree b := hsqP.squarefree_of_dvd (Nat.mem_divisors.mp hpb.1).1
    calc a = a.primeFactors.prod id := (Nat.prod_primeFactors_of_squarefree hsqa).symm
      _ = b.primeFactors.prod id := by rw [hab]
      _ = b := Nat.prod_primeFactors_of_squarefree hsqb
  · intro S hS
    obtain ⟨hsub, hDM⟩ := Finset.mem_filter.mp hS
    rw [Finset.mem_powerset] at hsub
    have hS_pr : ∀ p ∈ S, p.Prime := fun p hp => hP_pr p (hsub hp)
    have hpf_S : (S.prod id).primeFactors = S := by
      simpa only [id_eq] using Nat.primeFactors_prod hS_pr
    obtain ⟨hlt, hadm⟩ := (DMinus_iff_lowerRosser D hD S (fun p hp => hs p (hsub hp))).mp hDM
    have hpos : 1 ≤ S.prod id := Finset.prod_pos fun p hp => (hS_pr p hp).pos
    have hodd : Odd (S.prod id) := by
      have hS_odd : ∀ p ∈ S, Odd p := fun p hp => (hP_odd p (hsub hp)).2
      clear * - hS_odd
      induction S using Finset.induction_on with
      | empty => simp
      | insert p s hps ih =>
        rw [Finset.prod_insert hps]
        exact (hS_odd p (Finset.mem_insert_self p s)).mul
          (ih fun q hq => hS_odd q (Finset.mem_insert_of_mem hq))
    have hdiv : S.prod id ∈ (∏ p ∈ P, p).divisors := by
      rw [Nat.mem_divisors]
      refine ⟨?_, (Finset.prod_pos fun p hp => (hP_pr p hp).pos).ne'⟩
      simpa only [id_eq] using Finset.prod_dvd_prod_of_subset S P id hsub
    refine ⟨S.prod id, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hpos, hlt.le⟩, hodd⟩, ⟨hdiv, hlt, ?_⟩⟩, hpf_S⟩
    simpa only [hpf_S, Bool.false_eq_true, ↓reduceIte] using hadm
  · intro n hn
    obtain ⟨_, hperm⟩ := Finset.mem_filter.mp hn
    have hpf_P : (∏ p ∈ P, p).primeFactors = P := Nat.primeFactors_prod hP_pr
    have hsqP : Squarefree (∏ p ∈ P, p) := by
      have h := Nat.squarefree_prod_primeFactors (∏ p ∈ P, p)
      rwa [hpf_P] at h
    have hdvd := Nat.mem_divisors.mp hperm.1
    have hsq : Squarefree n := hsqP.squarefree_of_dvd hdvd.1
    have hsub : n.primeFactors ⊆ P := hpf_P ▸ Nat.primeFactors_mono hdvd.1 hdvd.2
    have hS_pr : ∀ p ∈ n.primeFactors, p.Prime := fun p hp => hP_pr p (hsub hp)
    have hprod_eq : n.primeFactors.prod id = n := Nat.prod_primeFactors_of_squarefree hsq
    have htot := WeakChen17693.totient_prod_primes hS_pr
    rw [hprod_eq] at htot
    rw [htot, div_eq_mul_inv, ← Finset.prod_inv_distrib]
    congr 1
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp2 : 2 < p := (hP p (hsub hp)).2
    simp [ChenCore.chenG, hp2, one_div]

end Chen1715.Normal

end PartNormalMinus

section PartNormalInitial

noncomputable section
namespace Chen1715.Normal

open Chen1715.Base ChenCore Dyadic2k.RI BuchstabSwitching Filter Finset Real

def auxErr (u : ℝ) (X U : ℕ) (s : ArithmeticFunction ℝ) : ℝ :=
  ∑ d ∈ oddModuli (U * coarse X), (s * auxWeight X u) d * Prime.logError X d

theorem direct_rosser {u : ℝ} {X U : ℕ} {s : ArithmeticFunction ℝ}
    (hx : Regular X) (hs : Seed u X U s) (D : ℕ) (t : Bool) :
    direct X (s * rosserArithmeticWeight (large X u) D t) =
      (X:ℝ) * (oddTotientMass U s * oddTotientMass D
        (rosserArithmeticWeight (large X u) D t)) +
      ∑ d ∈ oddModuli (U * D),
        (s * rosserArithmeticWeight (large X u) D t) d * Prime.logError X d := by
  rw [direct_expand X _ (oddSupport_convolution le_rfl hs.range (rosser_range X D u t)),
    oddTotientMass_convolution le_rfl hs.range (rosser_range X D u t)
      (fun _ _ => coprime_of_disjoint_prime_support (disjoint hx.hx u)
        hs.support (rosser_support X D u t))]

theorem direct_minus {u : ℝ} {X U : ℕ} {s : ArithmeticFunction ℝ}
    (hx : Regular X) (hs : Seed u X U s) :
    direct X (s * baseWeight X u) =
      (X:ℝ) * (oddTotientMass U s * WMinus chenG (lowerLevel X) (large X u)) +
      lowerErr u X U s := by
  rw [baseWeight,direct_rosser hx hs,
    oddTotientMass_rosser_eq_WMinus _ _ hx.low (large_info X u) (large_bound u hx.hl)]
  rfl

theorem direct_plus {u : ℝ} {X U : ℕ} {s : ArithmeticFunction ℝ}
    (hx : Regular X) (hs : Seed u X U s) :
    direct X (s * auxWeight X u) =
      (X:ℝ) * (oddTotientMass U s * WPlus chenG (coarse X) (large X u)) +
      auxErr u X U s := by
  rw [auxWeight,direct_rosser hx hs,
    WeakChen17693.oddTotientMass_rosser_eq_WPlus _ _ hx.aux (large_info X u)]
  rfl

theorem direct_sum (X : ℕ) (l h L H : ArithmeticFunction ℝ) :
    direct X (presievedLower l h L H) =
    direct X (h*L) + direct X (l*H) - direct X (h*H) := by
  rw [presievedLower,sub_mul]
  simp only [direct,divisorSum, add_apply, sub_apply,
    sum_add_distrib, sum_sub_distrib, mul_add, mul_sub]
  ring

theorem initial_lower {e u : ℝ} {X U : ℕ} {l h : ArithmeticFunction ℝ}
    (hx : Regular X) (hu : u ≤ z) (hs : SeedPair e u X U l h) :
    (X:ℝ) * (oddTotientMass U h * WMinus chenG (lowerLevel X) (large X u)) +
        lowerErr u X U h +
      ((X:ℝ) * (oddTotientMass U l * WPlus chenG (coarse X) (large X u)) +
        auxErr u X U l) -
      ((X:ℝ) * (oddTotientMass U h * WPlus chenG (coarse X) (large X u)) +
        auxErr u X U h) ≤ initial X := by
  rw [← direct_minus hx hs.high,← direct_plus hx hs.low,← direct_plus hx hs.high,← direct_sum]
  refine sum_le_sum fun n _ => mul_le_mul_of_nonneg_left ?_ (logWeight_nonneg n)
  have hn : n+2 ≠ 0 := by omega
  have hp := fun (p : ℕ) (h : p ∈ large X u) => (large_info X u p h).1
  rw [← primes_eq hx.hx hu]
  exact (presievedRosser_pointwise (disjoint hx.hx u) l h (baseWeight X u)
    (auxWeight X u) hs.low.support hs.high.support (rosser_support X _ u false)
    (rosser_support X _ u true) hn (hs.point _ hn)
    ⟨(rosser_divisor_sum_sandwich _ _ hn hp (large_bound u hx.hl) hx.low).1,
      (rosser_divisor_sum_sandwich _ _ hn hp (large_bound u (Nat.le_ceil _)) hx.aux).2⟩).1

def rawMain (X U : ℕ) (u : ℝ) (l h : ArithmeticFunction ℝ) : ℝ :=
  oddTotientMass U h * (WMinus chenG (lowerLevel X) (large X u) - markMass X u / 2) +
  (oddTotientMass U l - oddTotientMass U h) * WPlus chenG (coarse X) (large X u)

theorem signal_main {e u : ℝ} {X U : ℕ} {l h : ArithmeticFunction ℝ}
    (hx : Regular X) (hu : u ≤ z) (hs : SeedPair e u X U l h) :
    (X:ℝ) * rawMain X U u l h + lowerErr u X U h + auxErr u X U l -
      auxErr u X U h - (∑ j ∈ bins X, markedErr u X U h j)/2 ≤ signal X := by
  rw [signal_eq,rawMain]
  linarith only [initial_lower hx hu hs,mark_total hx hu hs]

end Chen1715.Normal
end

end PartNormalInitial

section PartNormalDensity

noncomputable section
namespace Chen1715.Normal

open Chen1715.Base ChenCore Dyadic2k.RI BuchstabSwitching Filter Finset Real
open TwinSwitch.Sieve.Cost (V_pos large_spec large_condition)
open scoped Topology

def normFactor : ℝ := exp (-eulerMascheroniConstant) / z

theorem normFactor_pos : 0 < normFactor := div_pos (exp_pos _) Profile.z_pos

def coarseBound : ℝ := (cBuchstab + 1/74 * |WeakChen17693.bjsLyapBound|) * normFactor

theorem coarseBound_nonneg : 0 ≤ coarseBound := by
  unfold coarseBound
  positivity [cBuchstab_pos, normFactor_pos]

theorem coarse_upper {u : ℝ} (hu : 0 < u) :
    ∀ᶠ X : ℕ in atTop, WPlus chenG (coarse X) (large X u) * normFactor ≤
        sieveV chenG (large X u) * coarseBound := by
  have he : (0:ℝ) < 1/74 := by norm_num
  filter_upwards [regular, large_condition hu he] with X hx hc
  have hz := one_lt_rpow hx.hx Profile.z_pos
  have hd : (X:ℝ)^z ≤ (coarse X:ℝ) := Nat.le_ceil _
  have h := WeakChen17693.WPlus_le_buchstabF (P := large X u)
    hz hd he le_rfl (fun _ hp => large_spec hp) (hc ((X:ℝ)^z))
  have hratio : 1 ≤ log (coarse X) / log ((X:ℝ)^z) :=
    (one_le_div (log_pos hz)).mpr (log_le_log (zero_lt_one.trans hz) hd)
  have hf := buchstabF_antitoneOn_one cBuchstab_pos (Set.mem_Ici.mpr le_rfl)
    (Set.mem_Ici.mpr hratio) hratio
  rw [buchstabF_on_zero_three _ zero_lt_one (by norm_num),div_one] at hf
  rw [coarseBound,← mul_assoc]
  refine mul_le_mul_of_nonneg_right (h.trans ?_) normFactor_pos.le
  exact mul_le_mul_of_nonneg_left (add_le_add hf (mul_le_mul_of_nonneg_left
    (le_abs_self _) he.le)) (V_pos _).le

def Room (e : ℝ) : Prop :=
  0 ≤ 1.95193 - 2 * e ∧
  1.95190 ≤ 1.95193 - 2 * e - (exp e - 1 + e * exp e) * coarseBound

theorem room_exists : ∃ e : ℝ, 0 < e ∧ Room e := by
  have h : ContinuousAt
      (fun t : ℝ => 1.95193 - 2 * t - (exp t - 1 + t * exp t) * coarseBound) 0 := by
    fun_prop
  have hev : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e ∧ Room e := by
    filter_upwards [eventually_mem_nhdsWithin,
      (eventually_lt_nhds (show (0:ℝ) < 1/2 by norm_num)).filter_mono nhdsWithin_le_nhds,
      (h.continuousWithinAt (s := Set.Ioi 0)).tendsto.eventually
        (eventually_gt_nhds (show (1.95190:ℝ) <
          1.95193 - 2 * 0 - (exp 0 - 1 + 0 * exp 0) * coarseBound by norm_num))]
      with e he h' h''
    exact ⟨he,by linarith only [h'],h''.le⟩
  exact hev.exists

theorem raw_lower {e u : ℝ} {X U : ℕ} {l h : ArithmeticFunction ℝ}
    (hx : Regular X) (hu : u ≤ z) (hs : SeedPair e u X U l h) (hr : Room e)
    (hl : (5.34480 - e) * sieveV chenG (large X u) ≤ WMinus chenG (lowerLevel X)
      (large X u) * exp (-eulerMascheroniConstant) / z)
    (hm : markMass X u * exp (-eulerMascheroniConstant) / (2*z) ≤
      (3.39287 + e) * sieveV chenG (large X u))
    (ha : WPlus chenG (coarse X) (large X u) * normFactor ≤
      sieveV chenG (large X u) * coarseBound) :
    sieveV chenG (allPrimes X) * 1.95190 ≤ rawMain X U u l h * normFactor := by
  have hh : sieveV chenG (large X u) * (1.95193 - 2*e) ≤
      (WMinus chenG (lowerLevel X) (large X u) - markMass X u / 2) * normFactor := by
    unfold normFactor
    convert sub_le_sub hl hm using 1 <;> ring
  have hb := (presievedRosser_density_bounds (V_pos _).le (V_pos _).le
    hr.1 coarseBound_nonneg hs.lowV hs.highV hs.main hs.order hh ha).1
  rw [V_eq hx.hx hu] at hb
  exact (mul_le_mul_of_nonneg_left hr.2 (V_pos _).le).trans
    (hb.trans_eq (by unfold rawMain; ring))

end Chen1715.Normal
end

end PartNormalDensity

section PartNormalScale

noncomputable section
namespace Chen1715.Normal

open Chen1715.Base ChenCore Dyadic2k.RI BuchstabSwitching Filter Finset Real
open scoped Topology

theorem product_limit :
    Tendsto (fun X : ℕ => log X * sieveV chenG (allPrimes X) / normFactor)
      atTop (𝓝 (2 * Tail.twinConstant)) := by
  have h := (TwinSwitch.Sieve.chen_sieveV_log_tendsto.comp
    ((tendsto_rpow_atTop Profile.z_pos).comp tendsto_natCast_atTop_atTop)).div_const
    (exp (-eulerMascheroniConstant))
  rw [mul_div_cancel_right₀ _ (exp_pos _).ne'] at h
  refine h.congr' ?_
  filter_upwards [regular] with X hx
  simp only [Function.comp_apply,allPrimes,normFactor,log_rpow (zero_lt_one.trans hx.hx)]
  field_simp [Profile.z_pos.ne']

theorem product_slack :
    ∀ᶠ X : ℕ in atTop,
      1.95185 * (2 * Tail.twinConstant) ≤
      (log X * sieveV chenG (allPrimes X) / normFactor) * 1.95190 := by
  have h : 1.95185 * (2 * Tail.twinConstant) < (2 * Tail.twinConstant) * 1.95190 := by
    linarith only [Tail.twinConstant_pos]
  exact ((product_limit.mul_const 1.95190).eventually (eventually_gt_nhds h)).mono
    fun _ hx => hx.le

theorem main_scale {X : ℕ} {m : ℝ} (hx : Regular X)
    (hp : 1.95185 * (2 * Tail.twinConstant) ≤
      (log X * sieveV chenG (allPrimes X) / normFactor) * 1.95190)
    (hm : sieveV chenG (allPrimes X) * 1.95190 ≤ m * normFactor) :
    1.95185 * Tail.scale X * log X ≤ (X:ℝ) * m := by
  have hl := log_pos hx.hx
  have hn := normFactor_pos
  have h : 1.95185 * (2 * Tail.twinConstant) ≤ m * log X := by
    refine hp.trans ?_
    convert mul_le_mul_of_nonneg_right hm (div_pos hl hn).le using 1 <;> field_simp
  unfold Tail.scale
  convert mul_le_mul_of_nonneg_right h (div_nonneg (Nat.cast_nonneg X) hl.le) using 1 <;>
    field_simp

end Chen1715.Normal
end

end PartNormalScale

section PartNormalErrors

noncomputable section
namespace Chen1715.Normal

open Chen1715.Base ChenCore Dyadic2k.RI BuchstabSwitching Filter Finset Real
open TwinSwitch.Sieve (seedLevel)

theorem short_moduli {X M : ℕ} {u : ℝ}
    (hx : Regular X) (hu : (M:ℝ)*u < 1 / 10000000) :
    ((seedLevel X M u * coarse X : ℕ) : ℝ) ≤ (X:ℝ)^(1/4:ℝ) := by
  have h₁ : (seedLevel X M u:ℝ) ≤ (X:ℝ)^((M:ℝ)*u) := Nat.floor_le (by positivity)
  have h₂ : (coarse X:ℝ) ≤ (X:ℝ)^z * (X:ℝ)^z :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ (X:ℝ)^z)).le.trans (by nlinarith only [hx.hz])
  rw [Nat.cast_mul]
  refine (mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (by positivity)).trans ?_
  rw [← rpow_add (zero_lt_one.trans hx.hx),← rpow_add (zero_lt_one.trans hx.hx)]
  apply rpow_le_rpow_of_exponent_le hx.hx.le
  unfold z
  linarith only [hu]

theorem aux_bounds {M : ℕ} {u : ℝ} (hu : (M:ℝ)*u < 1 / 10000000) :
    ∀ᶠ X : ℕ in atTop, ∀ s : ArithmeticFunction ℝ, Seed u X (seedLevel X M u) s →
      |auxErr u X (seedLevel X M u) s| ≤ (X:ℝ) / (log X)^4 := by
  filter_upwards [regular,Prime.logDistributionBelowHalf 4 1 (σ := 1/4) (by norm_num)]
    with X hx h s hs
  unfold auxErr
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp_rw [abs_mul]
  apply h _ (s * auxWeight X u : ArithmeticFunction ℝ)
  · intro q hq
    obtain ⟨hq,ho⟩ := mem_filter.mp hq
    exact ⟨ho,(Nat.cast_le.mpr (mem_Icc.mp hq).2).trans (short_moduli hx hu)⟩
  · intro q _
    exact convolution_abs_le_divisors_pow (f := s) (g := auxWeight X u) (J := 0) (K := 0)
      (fun d => by rw [pow_zero]; exact hs.bounded d)
      (fun d => by rw [pow_zero]; exact rosserArithmeticWeight_abs_le_one _ _ _ _) q

theorem bins_card {X : ℕ} (hx : Regular X) :
    ((bins X).card:ℝ) ≤ log X / log 2 + 1 := by
  have hb : bins X ⊆ range (Nat.log 2 X + 1) := by
    intro j hj
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hj
    have h₁ := (TwinSwitch.Sieve.Cost.large_spec hr).2.2
    have h₂ : (X:ℝ)^b ≤ X :=
      (rpow_le_rpow_of_exponent_le hx.hx.le (show b ≤ 1 by norm_num [b])).trans_eq (rpow_one _)
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (Nat.cast_le.mp (h₁.le.trans h₂))))
  have hX : 0 < X := Nat.cast_pos.mp (zero_lt_one.trans hx.hx)
  have hpow : (2:ℝ)^(Nat.log 2 X) ≤ X := by exact_mod_cast Nat.pow_log_le_self 2 hX.ne'
  have hlog := log_le_log (by positivity) hpow
  rw [log_pow] at hlog
  refine (Nat.cast_le.mpr (card_le_card hb)).trans ?_
  rw [card_range,Nat.cast_add,Nat.cast_one]
  exact add_le_add_left ((le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).mpr hlog) _

theorem err_budget :
    ∀ᶠ X : ℕ in atTop, (3 + ((bins X).card:ℝ) / 2) * ((X:ℝ) / (log X)^4) ≤
      0.00005 * Tail.scale X * log X := by
  have hc : 0 < 0.00005 * (2 * Tail.twinConstant) := by positivity [Tail.twinConstant_pos]
  have hlog := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [regular, hlog.eventually (eventually_ge_atTop (1:ℝ)),
    hlog.eventually (eventually_ge_atTop ((4 + 1 / log 2) / (0.00005 * (2 * Tail.twinConstant))))]
    with X hx h₁ h₂
  change 1 ≤ log X at h₁
  have hl := log_pos hx.hx
  have hl₂ := log_pos (by norm_num : (1:ℝ) < 2)
  have h₂ : 4 + 1 / log 2 ≤ log X * (0.00005 * (2 * Tail.twinConstant)) :=
    (div_le_iff₀ hc).mp h₂
  have hb : 3 + ((bins X).card:ℝ) / 2 ≤ (4 + 1 / log 2) * log X := by
    rw [add_mul,one_div,inv_mul_eq_div]
    linarith only [h₁,bins_card hx,Nat.cast_nonneg (α := ℝ) (bins X).card]
  have hh : 3 + ((bins X).card:ℝ) / 2 ≤
      log X * (0.00005 * (2 * Tail.twinConstant)) * log X * log X :=
    hb.trans ((mul_le_mul_of_nonneg_right h₂ hl.le).trans
      (le_mul_of_one_le_right (by positivity) h₁))
  refine (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (X:ℝ) / (log X)^4)).trans_eq ?_
  unfold Tail.scale
  field_simp

end Chen1715.Normal
end

end PartNormalErrors
