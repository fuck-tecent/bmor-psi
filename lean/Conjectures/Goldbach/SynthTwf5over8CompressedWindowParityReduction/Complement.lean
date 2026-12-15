import Mathlib
import Conjectures.Goldbach.Maier1985ShortIntervalPrimeOscillations.RoughAsymptotic
import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.Rectangle
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxMultiplicity

section

/-! Uniform estimates in a moving interval. We use the quantitative
Buchstab theorem of the Maier1985ShortIntervalPrimeOscillations package.
The zeros statement follows from the common strip estimate. -/

open Finset Filter Real
open Conjectures.Goldbach.Maier1985.Buchstab
open Conjectures.Goldbach.Maier1985.RoughAsymptotic
open scoped Classical
noncomputable section
namespace Compressed.Switch

lemma omega_one (u : ℝ) (hu : 1 ≤ u) : buchstab u ≤ 1 := by
  apply buchstab_le_of_Icc (a:=1) le_rfl _ u hu
  intro t ht
  rw [buchstab_eq_inv ht.1 (by linarith only [ht.2])]
  exact one_div_le_one_div_of_le (by norm_num) ht.1 |>.trans (by norm_num)

lemma omega_two (u : ℝ) (hu : 2 ≤ u) : buchstab u ≤ 0.569 := by
  apply buchstab_le_of_Icc (a:=2) (by norm_num) _ u hu
  intro t ht
  have hp : 0 < t-1 := by linarith only [ht.1]
  have h : log (1/0.569) ≤ 0.569 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 4)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have ht' := Real.log_le_sub_one_of_pos (mul_pos hp (by norm_num : (0:ℝ) < 0.569))
  rw [Real.log_mul hp.ne' (by norm_num)] at ht'
  rw [Real.log_div (by norm_num) (by norm_num),Real.log_one] at h
  rw [buchstab_eq_log_on_Icc_two_three ht.1 (by linarith only [ht.2]),
    div_le_iff₀ (by linarith only [ht.1] : 0 < t)]
  linarith only [ht',h]

def unsieved (Z : ℝ) (m : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → (p:ℝ) ≤ Z → ¬ p ∣ m

def interval (a b X Z : ℝ) : Finset ℕ :=
  (Ioc ⌊a*X⌋₊ ⌊b*X⌋₊).filter (unsieved Z)

lemma interval_eq {a b X Z : ℝ} (hab : a ≤ b) (hx : 0 ≤ X) :
    ((interval a b X Z).card:ℝ) = roughCount (b*X) Z - (roughCount (a*X) Z:ℝ) := by
  let f (t : ℝ) := (Icc 1 ⌊t*X⌋₊).filter (unsieved Z)
  have hm := Nat.floor_mono (mul_le_mul_of_nonneg_right hab hx)
  have he : f b = f a ∪ interval a b X Z := by
    ext m
    simp only [f,interval,mem_filter,mem_Icc,mem_union,mem_Ioc]
    by_cases h : unsieved Z m <;> simp [h]
    omega
  have hd : Disjoint (f a) (interval a b X Z) := by
    refine disjoint_left.mpr fun m hm hn => ?_
    exact (mem_Ioc.mp (mem_filter.mp hn).1).1.not_ge (mem_Icc.mp (mem_filter.mp hm).1).2
  change _ = ((f b).card:ℝ) - ((f a).card:ℝ)
  rw [he,card_union_of_disjoint hd,Nat.cast_add]
  ring

variable {a b X Z c ε u : ℝ}

private lemma err_at (hx : 0 < X) (hz : 2 ≤ Z) {C t : ℝ} (hc : 0 < C)
    (he : 0 < ε) (_ht : 0 < t) (ht' : t ≤ 2)
    (hlog : 16*C/ε ≤ log Z) (hr : 8*C*Z ≤ ε*X) :
    C * (t*X / log Z ^ 2 + Z / log Z) ≤ ε/4 * (X/log Z) := by
  have hpos : 0 < log Z := Real.log_pos (by linarith)
  have h₁ : C * (t*X / log Z^2) ≤ ε/8 * (X/log Z) := by
    field_simp
    nlinarith only [(div_le_iff₀ he).mp hlog,mul_le_mul_of_nonneg_left ht' hc.le]
  have h₂ : C * (Z / log Z) ≤ ε/8 * (X/log Z) := by
    field_simp
    linarith only [hr]
  linarith only [h₁,h₂]

set_option maxHeartbeats 600000 in
lemma window (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 2)
    (hu : 1 ≤ u) (hc : ∀ v, u ≤ v → buchstab v ≤ c) (he : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ Z X : ℝ, 2 ≤ Z → K ≤ log Z → K*Z ≤ X →
      Z^u ≤ a*X → b*X ≤ Z^(100000+1:ℕ) →
      ((interval a b X Z).card:ℝ) ≤ ((b-a)*c+ε) * (X / log Z) := by
  obtain ⟨C,hC,H⟩ := roughCount_asymp_of_RH zetaRH 100000 (by decide)
  have huC := isCompact_Icc.uniformContinuousOn_of_continuous
    (continuousOn_buchstab_Ici.mono (show Set.Icc (1:ℝ) 100001 ⊆ Set.Ici 1 from
      fun _ h => h.1))
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuousOn_iff_le.mp huC
    (ε/4) (by positivity)
  let K := max 1 (max (16*C/ε) ((log b-log a)/δ))
  refine ⟨K,le_max_left _ _,?_⟩
  intro Z X hz hk hXZ haX hbX
  have hZ : 0 < Z := by linarith
  have hx : 0 < X := lt_of_lt_of_le (mul_pos (zero_lt_one.trans_le (le_max_left ..)) hZ) hXZ
  have hl : 0 < log Z := Real.log_pos (by linarith)
  have hb' : 0 < b := ha.trans_le hab
  have hm := mul_le_mul_of_nonneg_right hab hx.le
  have hz' : Z ≤ a*X := by
    exact (le_trans (Real.rpow_one Z).ge
      (Real.rpow_le_rpow_of_exponent_le (by linarith) hu)).trans haX
  have ha₁ : u ≤ log (a*X) / log Z := by
    rw [le_div_iff₀ hl]
    have h := Real.log_le_log (by positivity) haX
    rwa [Real.log_rpow hZ] at h
  have hb₁ : log (b*X) / log Z ≤ 100001 := by
    rw [div_le_iff₀ hl]
    have h := Real.log_le_log (by positivity) hbX
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  have hv := div_le_div_of_nonneg_right (Real.log_le_log (mul_pos ha hx) hm) hl.le
  have dist : dist (log (b*X) / log Z) (log (a*X) / log Z) ≤ δ := by
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hv),← sub_div,div_le_iff₀ hl,
      Real.log_mul hb'.ne' hx.ne',Real.log_mul ha.ne' hx.ne']
    have h' : (log b-log a)/δ ≤ log Z :=
      (le_max_right ..).trans ((le_max_right ..).trans hk)
    linarith only [(div_le_iff₀ hδ).mp h']
  have hω := hmod _ (show log (b*X) / log Z ∈ Set.Icc (1:ℝ) 100001 from
    ⟨(hu.trans ha₁).trans hv,hb₁⟩) _ ⟨hu.trans ha₁,hv.trans hb₁⟩ dist
  rw [Real.dist_eq] at hω
  have hl' : 16*C/ε ≤ log Z := (le_max_left ..).trans ((le_max_right ..).trans hk)
  have hr : 8*C*Z ≤ ε*X := by
    have e : 16*C/ε ≤ K := (le_max_left ..).trans (le_max_right ..)
    have e' := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp e) hZ.le
    linarith only [e',mul_le_mul_of_nonneg_left hXZ he.le,mul_pos hC hZ]
  have h₁ := abs_le.mp ((H Z _ hz hz' (hm.trans hbX)).trans
    (err_at hx hz hC he ha (hab.trans hb) hl' hr))
  have h₂ := abs_le.mp ((H Z _ hz (hz'.trans hm) hbX).trans
    (err_at hx hz hC he hb' hb hl' hr))
  have hw : b * buchstab (log (b*X)/log Z) - a * buchstab (log (a*X)/log Z) ≤
      (b-a)*c + ε/2 := by
    linarith only [mul_le_mul_of_nonneg_left (hc _ ha₁) (sub_nonneg.mpr hab),
      mul_le_mul_of_nonneg_left (abs_le.mp hω).2 hb'.le, mul_le_mul_of_nonneg_right hb he.le]
  rw [interval_eq hab hx.le]
  have hw' := mul_le_mul_of_nonneg_right hw (div_nonneg hx.le hl.le)
  simp only [div_eq_mul_inv] at h₁ h₂ hw' ⊢
  linarith only [h₁.1,h₂.2,hw']

end Compressed.Switch

end
end

section

/-! Factor the unmarked part of a point into all its orderings. For
squarefree points the full factorial is available. For total volumes
the reverse bound holds even if some primes coincide. -/

open Finset Filter
open EXBrick (brPrice)
open scoped Classical
noncomputable section
namespace Compressed.Switch
variable {L m r n : ℕ} {S : Fin m → Finset ℕ} {Z a b A B C ε : ℝ}

open EXBrick (val)

def large (L : ℕ) (Z : ℝ) : Finset ℕ :=
  (Icc 1 L).filter fun p => p.Prime ∧ L.Coprime p ∧ Z < (p:ℝ)

def join (S : Fin m → Finset ℕ) (r L : ℕ) (Z : ℝ) : Fin (m+r) → Finset ℕ :=
  Fin.append S (fun _ => large L Z)

lemma Box.join (hs : Box L S) (hz : (L:ℝ)^(0.00004:ℝ) ≤ Z) (r : ℕ) :
    Box L (Switch.join S r L Z) := by
  constructor
  · intro j
    induction j using Fin.addCases with
    | left i =>
      rw [Switch.join,Fin.append_left]
      exact hs.sides _
    | right i =>
      rw [Switch.join,Fin.append_right]
      constructor
      · intro p hp
        obtain ⟨hm,h₁,h₂,h₃⟩ := mem_filter.mp hp
        exact ⟨h₁,h₂,hz.trans h₃.le,(mem_Icc.mp hm).2⟩
      · intro a ha b hb p hp hc h₁ h₂
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,h₂.trans (mem_Icc.mp
          (mem_filter.mp hb).1).2⟩,hp,hc,(mem_filter.mp ha).2.2.2.trans_le (Nat.cast_le.mpr h₁)⟩
  · obtain ⟨j,hj⟩ := hs.mid
    refine ⟨Fin.castAdd r j,?_⟩
    rwa [Switch.join,Fin.append_left]

def head (q : Fin (m+r) → ℕ) := fun i : Fin m => q (Fin.castAdd r i)
def tail (q : Fin (m+r) → ℕ) := fun i : Fin r => q (Fin.natAdd m i)

abbrev Point (m : ℕ) := (Fin m → ℕ) × ℕ

def forget (m r : ℕ) (q : Fin (m+r) → ℕ) : Point m := (head q, val (tail q))

def weight (x : Point m) := val x.1 * x.2

lemma weight_forget (q : Fin (m+r) → ℕ) : weight (forget m r q) = val q :=
  (Fin.prod_univ_add q).symm

lemma forget_append (x : Fin m → ℕ) (y : Fin r → ℕ) :
    forget m r (Fin.append x y) = (x,val y) := by
  unfold forget head tail
  simp only [Fin.append_left,Fin.append_right]

lemma mem_join {q : Fin (m+r) → ℕ} :
    q ∈ Fintype.piFinset (join S r L Z) ↔
      head q ∈ Fintype.piFinset S ∧ ∀ i, tail q i ∈ large L Z := by
  constructor
  · intro h
    constructor
    · exact Fintype.mem_piFinset.mpr fun i => by
        simpa only [join,Fin.append_left,head] using Fintype.mem_piFinset.mp h (Fin.castAdd r i)
    · intro i
      simpa only [join,Fin.append_right,tail] using Fintype.mem_piFinset.mp h (Fin.natAdd m i)
  · rintro ⟨hx,hy⟩
    refine Fintype.mem_piFinset.mpr fun i => ?_
    induction i using Fin.addCases with
    | left j =>
      rw [join, Fin.append_left]
      exact Fintype.mem_piFinset.mp hx j
    | right j =>
      rw [join, Fin.append_right]
      exact hy j

lemma val_pos {x : Fin m → ℕ} (hs : Box L S) (hx : x ∈ Fintype.piFinset S) :
    0 < val x :=
  prod_pos fun j _ => ((hs.sides j).mem _ (Fintype.mem_piFinset.mp hx j)).1.pos

lemma fact_rough {y : Fin r → ℕ} (hy : ∀ i, y i ∈ large L Z) :
    0 < val y ∧ (val y).primeFactorsList.length = r ∧ unsieved Z (val y) := by
  have h (i : Fin r) := (mem_filter.mp (hy i)).2
  have hv : 0 < val y := prod_pos fun j _ => (h j).1.pos
  have hperm : (List.ofFn y).Perm (val y).primeFactorsList := by
    apply Nat.primeFactorsList_unique (Fin.prod_ofFn y)
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    exact (h i).1
  refine ⟨hv,hperm.length_eq.symm.trans List.length_ofFn,?_⟩
  intro p hp hle hd
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (hperm.mem_iff.mpr
    ((Nat.mem_primeFactorsList hv.ne').mpr ⟨hp,hd⟩))
  exact (h i).2.2.not_ge hle

lemma ordering (hn : 0 < n) (hL : n ≤ L) (hc : L.Coprime n) (hz : unsieved Z n)
    (hs : Squarefree n) (hr : n.primeFactorsList.length = r) :
    ∃ y : Fin r → ℕ, Function.Injective y ∧ (∀ i, y i ∈ large L Z) ∧ val y = n := by
  subst r
  refine ⟨n.primeFactorsList.get,List.nodup_iff_injective_get.mp
    ((Nat.squarefree_iff_nodup_primeFactorsList hn.ne').mp hs),?_,?_⟩
  · intro i
    obtain ⟨hp,hd⟩ := (Nat.mem_primeFactorsList hn.ne').mp (n.primeFactorsList.get_mem i)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,(Nat.le_of_dvd hn hd).trans hL⟩,
      hp,hc.of_dvd_right hd,lt_of_not_ge fun h => hz _ hp h hd⟩
  · rw [EXBrick.val,← Fin.prod_ofFn,List.ofFn_get,Nat.prod_primeFactorsList hn.ne']

lemma upper_fiber (V : Finset (Fin (m+r) → ℕ)) (hv : V ⊆ Fintype.piFinset (join S r L Z))
    (x : Point m) :
    (V.filter fun q => forget m r q = x).card ≤ Nat.factorial r := by
  let T := V.filter fun q => forget m r q = x
  have h (q) (hq : q ∈ T) : head q = x.1 ∧ val (tail q) = x.2 :=
    ⟨congrArg Prod.fst (mem_filter.mp hq).2,congrArg Prod.snd (mem_filter.mp hq).2⟩
  have hi : Set.InjOn (tail (m:=m) (r:=r)) T := by
    intro u hu v hv' he
    have hh : head u = head v := (h u hu).1.trans (h v hv').1.symm
    have e := congrArg₂ Fin.append hh he
    unfold head tail at e
    simpa only [Fin.append_castAdd_natAdd] using e
  have ht := EXBrick.card_ordered_le (T.image (tail (m:=m) (r:=r))) x.2 (by
    intro y hy
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    exact ⟨fun i => (mem_filter.mp ((mem_join.mp (hv (mem_filter.mp hq).1)).2 i)).2.1,
      (h q hq).2⟩)
  rwa [Fintype.card_fin,card_image_of_injOn hi] at ht

lemma lower_fiber {x : Point m} (hx : x.1 ∈ Fintype.piFinset S)
    (hn : 0 < x.2) (hL : x.2 ≤ L) (hc : L.Coprime x.2) (hz : unsieved Z x.2)
    (hs : Squarefree x.2) (hr : x.2.primeFactorsList.length = r)
    (hw : A*L ≤ weight x ∧ (weight x:ℝ) ≤ B*L ∧ Meets L (weight x)) :
    Nat.factorial r ≤
      ((rect L (join S r L Z) A B).filter fun q => forget m r q = x).card := by
  obtain ⟨y,hi,hy,he⟩ := ordering hn hL hc hz hs hr
  let f (σ : Equiv.Perm (Fin r)) := Fin.append x.1 (y ∘ σ)
  rw [show Nat.factorial r = (univ : Finset (Equiv.Perm (Fin r))).card by
    rw [card_univ,Fintype.card_perm,Fintype.card_fin]]
  refine card_le_card_of_injOn f ?_ ?_
  · intro σ _
    have hv : forget m r (f σ) = x := by
      unfold f
      rw [forget_append]
      exact Prod.ext rfl ((Equiv.prod_comp σ y).trans he)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_join.mpr ⟨?_,?_⟩,?_⟩,hv⟩
    · unfold head f
      simpa only [Fin.append_left] using hx
    · intro i
      simpa only [tail,f,Fin.append_right,Function.comp_apply] using hy (σ i)
    · rwa [← weight_forget,hv]
  · intro σ _ τ _ heq
    apply Equiv.ext
    intro i
    apply hi
    simpa only [f,Fin.append_right,Function.comp_apply] using congrFun heq (Fin.natAdd m i)

end Compressed.Switch

end
end

section

/-! Adapted from @tazocin, WeakChenUnrestrictedComplementMass/ChenSquaresCount.lean,
Goldbach-Proofs 1b36afb29 (Apache-2.0). We need uniformity in the length of
the residual interval. -/

open Finset Filter
open EXBrick (brPrice)
open scoped Classical
noncomputable section
namespace Compressed.Switch
variable {L m r n : ℕ} {S : Fin m → Finset ℕ} {Z a b A B C ε : ℝ}

def repeated (D : ℕ) (Z : ℝ) :=
  (Ioc 0 D).filter fun v => unsieved Z v ∧ ¬ Squarefree v

private lemma large_square {D : ℕ} (ht : n ∈ repeated D Z) :
    ∃ p ∈ Ioc 0 D, Z < (p:ℝ) ∧ p^2 ∣ n := by
  obtain ⟨h,hz,hns⟩ := mem_filter.mp ht
  obtain ⟨hn,hd⟩ := mem_Ioc.mp h
  rw [Nat.squarefree_iff_prime_squarefree] at hns
  push Not at hns
  obtain ⟨p,hp,hpn⟩ := hns
  have hdiv : p ∣ n := (dvd_mul_right p p).trans hpn
  exact ⟨p,mem_Ioc.mpr ⟨hp.pos,(Nat.le_of_dvd hn hdiv).trans hd⟩,
    lt_of_not_ge fun h => hz _ hp h hdiv,by rwa [sq]⟩

private lemma repeated_power :
    ∃ C : ℝ, 0 < C ∧ ∀ L D : ℕ, ∀ Z : ℝ, (L:ℝ)^(0.00004:ℝ) ≤ Z →
      ((repeated D Z).card:ℝ) * (L:ℝ)^(0.00002:ℝ) ≤ (D:ℝ) * C := by
  let f (q : ℕ) := (q:ℝ)^(-(3/2:ℝ))
  have hf : Summable f := Real.summable_nat_rpow.mpr (by norm_num)
  have hz (q : ℕ) : 0 ≤ f q := by unfold f; positivity
  refine ⟨1 + ∑' q, f q, add_pos_of_pos_of_nonneg zero_lt_one (tsum_nonneg hz),?_⟩
  intro L D Z hZ
  let T := (Ioc 0 D).filter (fun p : ℕ => Z < (p:ℝ))
  let V (p : ℕ) := (Ioc 0 D).filter (fun n => p^2 ∣ n)
  have hc : ((repeated D Z).card:ℝ) ≤ ∑ p ∈ T, ((D / p^2:ℕ):ℝ) := by
    have hsub : repeated D Z ⊆ T.biUnion V := by
      intro n hn
      obtain ⟨p,hp,hz',hd⟩ := large_square hn
      exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨hp,hz'⟩,mem_filter.mpr ⟨(mem_filter.mp hn).1,hd⟩⟩
    have hcard := (card_le_card hsub).trans card_biUnion_le
    simp only [V,Nat.Ioc_filter_dvd_card_eq_div] at hcard
    exact_mod_cast hcard
  refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (L:ℝ)^(0.00002:ℝ))).trans ?_
  rw [sum_mul]
  calc
    _ ≤ ∑ p ∈ T, (D:ℝ) * f p := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hm,hp'⟩ := mem_filter.mp hp
      have hp₀ : 0 < (p:ℝ) := Nat.cast_pos.mpr (mem_Ioc.mp hm).1
      have hs : (L:ℝ)^(0.00002:ℝ) ≤ (p:ℝ)^(1/2:ℝ) := by
        rw [show (0.00002:ℝ) = 0.00004 * (1/2) by norm_num, Real.rpow_mul (by positivity)]
        exact Real.rpow_le_rpow (by positivity) (hZ.trans hp'.le) (by norm_num)
      have he : (p:ℝ)^(1/2:ℝ) = (p:ℝ)^2 * f p := by
        unfold f
        rw [← Real.rpow_two, ← Real.rpow_add hp₀]
        norm_num
      have hdiv : ((D/p^2:ℕ):ℝ) * (p:ℝ)^2 ≤ D := by
        exact_mod_cast Nat.div_mul_le_self D (p^2)
      refine (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)).trans ?_
      rw [he, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hdiv (hz _)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ((hf.sum_le_tsum _ (fun q _ => hz q)).trans
        (le_add_of_nonneg_left zero_le_one)) (by positivity)

theorem repeated_small (he : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ Z : ℝ, (L:ℝ)^(0.00004:ℝ) ≤ Z → ∀ D : ℕ,
      ((repeated D Z).card:ℝ) ≤ (ε * D) / Real.log L ^ 2 := by
  obtain ⟨C,hC,h⟩ := repeated_power
  have ho := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ) < 0.00002)).bound
    (show (0:ℝ) < ε / C by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ho, eventually_gt_atTop 1] with L hn hL Z hZ D
  simp only [Real.rpow_two, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg L) (0.00002:ℝ))] at hn
  have hl : 0 < Real.log L := Real.log_pos (by exact_mod_cast hL)
  rw [le_div_iff₀ (sq_pos_of_pos hl)]
  calc
    _ ≤ ((repeated D Z).card : ℝ) * ((ε/C) * (L:ℝ)^(0.00002:ℝ)) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans hn) (by positivity)
    _ = (ε/C) * (((repeated D Z).card : ℝ) * (L:ℝ)^(0.00002:ℝ)) := mul_left_comm _ _ _
    _ ≤ (ε/C) * ((D:ℝ) * C) := mul_le_mul_of_nonneg_left (h L D Z hZ) (by positivity)
    _ = _ := by field_simp

end Compressed.Switch

end
end

section

/-! Summing the rectangular bound over the possible numbers of residual
factors. The constants in the error may depend on the fixed dimension. -/

open Finset Filter
open EXBrick (brPrice)
open scoped Classical
noncomputable section
namespace Compressed.Switch
variable {L m r n : ℕ} {S : Fin m → Finset ℕ} {Z a b A B C ε : ℝ}

open Micro

def counted (L : ℕ) (S : Fin m → Finset ℕ) (Z A B : ℝ) :=
  ((Fintype.piFinset S) ×ˢ Icc 1 L).filter fun x : Point m =>
    unsieved Z x.2 ∧ L.Coprime x.2 ∧ A*L ≤ weight x ∧ (weight x:ℝ) ≤ B*L ∧ Meets L (weight x)

def volume (L : ℕ) (S : Fin m → Finset ℕ) (Z a b : ℝ) :=
  ((Fintype.piFinset S) ×ˢ Icc 1 (2*L)).filter fun x : Point m =>
    unsieved Z x.2 ∧ a*L < weight x ∧ (weight x:ℝ) ≤ b*L

def rank (x : Point m) := x.2.primeFactorsList.length

def clean (L : ℕ) (S : Fin m → Finset ℕ) (Z A B : ℝ) :=
  (counted L S Z A B).filter fun x => Squarefree x.2

lemma clear_cost (L : ℕ) (S : Fin m → Finset ℕ) (Z A B : ℝ) (r : ℕ) :
    Nat.factorial r * ((clean L S Z A B).filter fun x => rank x = r).card ≤
      (rect L (join S r L Z) A B).card := by
  let W := (clean L S Z A B).filter fun x => rank x = r
  let V := rect L (join S r L Z) A B
  have hh (x) (hx : x ∈ W) : Nat.factorial r ≤ (V.filter fun q => forget m r q = x).card := by
    obtain ⟨hc,hr⟩ := mem_filter.mp hx
    obtain ⟨he,hs⟩ := mem_filter.mp hc
    obtain ⟨hm,hz,hc',hw⟩ := mem_filter.mp he
    obtain ⟨hp,hv⟩ := mem_product.mp hm
    obtain ⟨hn,hL⟩ := mem_Icc.mp hv
    exact lower_fiber hp hn hL hc' hz hs hr hw
  calc
    _ = ∑ _x ∈ W, Nat.factorial r := by rw [sum_const,smul_eq_mul,mul_comm]
    _ ≤ ∑ x ∈ W, (V.filter fun q => forget m r q = x).card := sum_le_sum hh
    _ ≤ _ := by rw [sum_card_fiberwise_eq_card_filter]; exact card_le_card (filter_subset _ _)

lemma wide_cost (hs : Box L S) (hb : b ≤ 2) (a Z : ℝ) (r : ℕ) :
    (spread L (join S r L Z) a b).card ≤ Nat.factorial r *
      ((volume L S Z a b).filter fun x => rank x = r).card := by
  refine card_le_mul_card_image_of_maps_to (f:=forget m r) ?_ _ fun x _ =>
    upper_fiber _ (S:=S) (L:=L) (Z:=Z) (filter_subset _ _) x
  intro q hq
  obtain ⟨hm,ha,hb'⟩ := mem_filter.mp hq
  obtain ⟨hx,hy⟩ := mem_join.mp hm
  obtain ⟨hp,hl,hr⟩ := fact_rough hy
  have hu : EXBrick.val q ≤ 2*L := by
    exact_mod_cast hb'.trans (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg L))
  have hv := val_pos hs hx
  rw [← weight_forget] at hu ha hb'
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
    ⟨hx,mem_Icc.mpr ⟨hp,?_⟩⟩,hr,ha,hb'⟩,hl⟩
  exact (Nat.le_mul_of_pos_left _ hv).trans hu

lemma rank_limit (hL : 1 < L) (hz : (L:ℝ)^(0.00004:ℝ) ≤ Z)
    (hn : 0 < n) (hn' : n ≤ L) (hu : unsieved Z n) :
    n.primeFactorsList.length < 25001 := by
  have h (i : Fin n.primeFactorsList.length) :
      (L:ℝ)^(0.00004:ℝ) ≤ n.primeFactorsList.get i := by
    obtain ⟨hp,hd⟩ := (Nat.mem_primeFactorsList hn.ne').mp (n.primeFactorsList.get_mem i)
    exact hz.trans (le_of_not_ge (fun h => hu _ hp h hd))
  have he : ∏ i, n.primeFactorsList.get i = n := by
    rw [← Fin.prod_ofFn,List.ofFn_get,Nat.prod_primeFactorsList hn.ne']
  have hv := prod_le_prod₀ (s:=univ) (fun i _ => Real.rpow_nonneg
    (Nat.cast_nonneg L) (0.00004:ℝ)) (fun i _ => h i)
  rw [prod_const,card_univ,Fintype.card_fin,← Nat.cast_prod,he,← Real.rpow_mul_natCast (Nat.cast_nonneg L)] at hv
  have ht : 0.00004*(n.primeFactorsList.length:ℝ) ≤ 1 := by
    apply (Real.rpow_le_rpow_left_iff
      (show 1 < (L:ℝ) by exact_mod_cast hL)).mp
    rw [Real.rpow_one]
    exact hv.trans (Nat.cast_le.mpr hn')
  exact_mod_cast (show (n.primeFactorsList.length:ℝ) < 25001 by linarith)

lemma scale_nn (L : ℕ) : 0 ≤ WangSieve.H L :=
  div_nonneg (mul_nonneg (by linarith [WangSieve.sing_half L]) (Nat.cast_nonneg _))
    (sq_nonneg _)

theorem clean_le (m : ℕ) (he : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, Even L → ∀ S : Fin m → Finset ℕ, Box L S →
    ∀ Z : ℝ, (L:ℝ)^(0.00004:ℝ) ≤ Z → ∀ {A B a b C : ℝ}, Narrow A B a b C → b ≤ 2 →
    ((clean L S Z A B).card:ℝ) ≤
      C * brPrice L * ((volume L S Z a b).card:ℝ) + ε * WangSieve.H L := by
  let R := range 25001
  have he' : 0 < ε/25001 := by positivity
  have hready : ∀ᶠ L : ℕ in atTop, ∀ r ∈ R, Even L →
      ∀ S : Fin (m+r) → Finset ℕ, Box L S → ∀ {A B a b C : ℝ}, Narrow A B a b C →
      ((rect L S A B).card:ℝ) ≤ C * brPrice L * ((spread L S a b).card:ℝ) +
        ε/25001 * WangSieve.H L :=
    (eventually_all_finset R).mpr fun r _ => rectangles (m+r) he'
  filter_upwards [hready,eventually_gt_atTop 1] with L h hL hev S hs Z hz A B a b C w hb
  let U := clean L S Z A B
  let V := volume L S Z a b
  have hc : 0 ≤ C * brPrice L := by
    apply mul_nonneg _ (price_nn _)
    rcases w.2.2.2.2 with h|⟨h,_⟩ <;> linarith
  have herr := mul_nonneg he'.le (scale_nn L)
  have hr (r) (hr : r ∈ R) :
      ((U.filter fun x => rank x = r).card:ℝ) ≤
      C * brPrice L * ((V.filter fun x => rank x = r).card:ℝ) +
        ε/25001 * WangSieve.H L := by
    let M := (Nat.factorial r : ℝ)
    have hM : 1 ≤ M := Nat.one_le_cast.mpr (Nat.factorial_pos r)
    have h₁ : M * ((U.filter fun x => rank x = r).card:ℝ) ≤
        (rect L (join S r L Z) A B).card := by
      unfold M U
      exact_mod_cast clear_cost L S Z A B r
    have h₂ := h r hr hev _ (hs.join hz r) w
    have h₃ : ((spread L (join S r L Z) a b).card:ℝ) ≤
        M * ((V.filter fun x => rank x = r).card:ℝ) := by
      unfold M V
      exact_mod_cast wide_cost hs hb a Z r
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hM)
    rw [mul_add,mul_left_comm M]
    exact (h₁.trans h₂).trans (add_le_add (mul_le_mul_of_nonneg_left h₃ hc)
      (le_mul_of_one_le_left herr hM))
  have hidx : (U : Set (Point m)).MapsTo rank R := by
    intro x hx
    obtain ⟨hm,hu,_⟩ := mem_filter.mp (mem_filter.mp hx).1
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_product.mp hm).2
    exact mem_range.mpr (rank_limit hL hz h₁ h₂ hu)
  change (U.card:ℝ) ≤ _
  rw [card_eq_sum_card_fiberwise hidx,Nat.cast_sum]
  refine (sum_le_sum hr).trans ?_
  rw [sum_add_distrib,← mul_sum,← Nat.cast_sum,sum_card_fiberwise_eq_card_filter,
    sum_const,nsmul_eq_mul,show R.card = 25001 from card_range _,Nat.cast_ofNat]
  refine add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card
    (filter_subset _ _))) hc) ?_
  linarith

end Compressed.Switch

end
end

section

/-! Uniformity in the marked product D up to L^s with s + y u < 1. -/

open Finset Filter
open EXBrick (brPrice)
open scoped Classical
noncomputable section
namespace Compressed.Switch
variable {L m r n : ℕ} {S : Fin m → Finset ℕ} {Z a b A B C ε : ℝ}

open Conjectures.Goldbach.Maier1985.Buchstab
variable {s y u c : ℝ}

structure Residual (s y u c : ℝ) : Prop where
  hy : 0.00004 ≤ y
  hu : 1 ≤ u
  hc : 1/2 ≤ c
  gap : s+y*u < 1
  omega : ∀ v, u ≤ v → buchstab v ≤ c

lemma Residual.yp (h : Residual s y u c) : 0 < y := by linarith [h.hy]

lemma Residual.low (h : Residual s y u c) (hL : 1 ≤ L) :
    (L:ℝ)^(0.00004:ℝ) ≤ (L:ℝ)^y :=
  Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hL) h.hy

lemma Residual.interval_bound (h : Residual s y u c)
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 2) (he : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ d : ℝ, 1 ≤ d → d ≤ (L:ℝ)^s →
    ((interval a b (L/d) ((L:ℝ)^y)).card:ℝ) ≤
      ((b-a)*c+ε)/y * ((L:ℝ)/Real.log L) * (1/d) := by
  obtain ⟨K,hK,hcount⟩ := window ha hab hb h.hu h.omega he
  have ht (v : ℝ) (hv : 0 < v) : Tendsto (fun L : ℕ => (L:ℝ)^v) atTop atTop :=
    (tendsto_rpow_atTop hv).comp tendsto_natCast_atTop_atTop
  have hv : 0 < 1-(s+y*u) := sub_pos.mpr h.gap
  have hy := h.yp
  have ht' : Tendsto (fun L : ℕ => Real.log ((L:ℝ)^y)) atTop atTop :=
    Real.tendsto_log_atTop.comp (ht y hy)
  filter_upwards [(ht y hy).eventually_ge_atTop 2,ht'.eventually_ge_atTop K,
    (ht _ hv).eventually_ge_atTop (max K (1/a)),eventually_ge_atTop 2] with L hz hk ht hL d hd dh
  have hp : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hd' := zero_lt_one.trans_le hd
  have h₁ : (2:ℝ) ≤ L := by exact_mod_cast hL
  have hl : 1 ≤ (L:ℝ) := by linarith
  have hZ : 0 < (L:ℝ)^y := by positivity
  have hpow : max K (1/a) * ((L:ℝ)^y)^u ≤ L/d := by
    rw [le_div_iff₀ hd',← Real.rpow_mul hp.le]
    calc
      _ ≤ (L:ℝ)^(1-(s+y*u)) * (L:ℝ)^(y*u) * (L:ℝ)^s := by
        have h0 := zero_le_one.trans (hK.trans (le_max_left K (1/a)))
        exact mul_le_mul (mul_le_mul_of_nonneg_right ht (by positivity)) dh hd'.le (by positivity)
      _ = _ := by
        rw [← Real.rpow_add hp,← Real.rpow_add hp,show 1-(s+y*u)+y*u+s = 1 by ring,
          Real.rpow_one]
  have hx : K * (L:ℝ)^y ≤ L/d := by
    refine le_trans ?_ hpow
    exact mul_le_mul (le_max_left ..) ((Real.rpow_one _).ge.trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) h.hu)) hZ.le
      (zero_le_one.trans (hK.trans (le_max_left ..)))
  have hlow : ((L:ℝ)^y)^u ≤ a*(L/d) := by
    rw [mul_comm a,← div_le_iff₀ ha,div_eq_mul_one_div,mul_comm _ (1/a)]
    exact (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)).trans hpow
  have hhigh : b*(L/d) ≤ ((L:ℝ)^y)^(100000+1:ℕ) := by
    calc
      _ ≤ (L:ℝ)^2 := by
        rw [sq]
        exact mul_le_mul (hb.trans h₁) (div_le_self hp.le hd) (by positivity) hp.le
      _ ≤ _ := by
        rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_two]
        exact Real.rpow_le_rpow_of_exponent_le hl (by push_cast; linarith [h.hy])
  refine (hcount _ _ hz hk hx hlow hhigh).trans_eq ?_
  rw [Real.log_rpow hp]
  ring

def fee (S : Fin m → Finset ℕ) :=
  ∑ x ∈ Fintype.piFinset S, 1 / (EXBrick.val x:ℝ)

lemma fee_nn (S : Fin m → Finset ℕ) : 0 ≤ fee S :=
  sum_nonneg fun _ _ => by positivity

def Capped (L : ℕ) (S : Fin m → Finset ℕ) (s : ℝ) :=
  ∀ x ∈ Fintype.piFinset S, (EXBrick.val x:ℝ) ≤ (L:ℝ)^s

lemma volume_fiber (ha : 0 < a) (hs : Box L S) {x : Fin m → ℕ} (hx : x ∈ Fintype.piFinset S) :
    ((volume L S Z a b).filter fun q => q.1 = x).card ≤
      (interval a b (L/(EXBrick.val x:ℝ)) Z).card := by
  have hd := val_pos hs hx
  have hd' : 0 < (EXBrick.val x:ℝ) := Nat.cast_pos.mpr hd
  refine card_le_card_of_injOn Prod.snd ?_ ?_
  · rintro ⟨y,n⟩ h
    obtain ⟨hq,he⟩ := mem_filter.mp h
    change y = x at he
    subst y
    obtain ⟨_,hu,h₁,h₂⟩ := mem_filter.mp hq
    simp only [weight, Nat.cast_mul] at h₁ h₂
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,?_⟩,hu⟩
    · rw [← mul_div_assoc]
      exact Nat.floor_lt (by positivity) |>.mpr ((div_lt_iff₀ hd').mpr (by linarith))
    · rw [← mul_div_assoc]
      exact Nat.le_floor ((le_div_iff₀ hd').mpr (by linarith))
  · intro x hx y hy he
    exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he

end Compressed.Switch

end
end

section

/-! Price of the main volume and of residuals divisible by a square. -/

open Finset Filter
open EXBrick (brPrice)
open scoped Classical
noncomputable section
namespace Compressed.Switch
variable {L m r n : ℕ} {S : Fin m → Finset ℕ} {Z a b A B C ε : ℝ}

variable {s y u c : ℝ}
open WangSieve (H sing)

theorem Residual.volume_le (h : Residual s y u c) (m : ℕ)
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 2) :
    ∀ᶠ L : ℕ in atTop, ∀ S : Fin m → Finset ℕ, Box L S → Capped L S s →
    brPrice L * ((volume L S ((L:ℝ)^y) a b).card:ℝ) ≤
      ((b-a)*c+0.000001)/y * fee S * H L := by
  filter_upwards [h.interval_bound ha hab hb (by norm_num : (0:ℝ)<0.000001)]
    with L hw S hs hd
  have hmap : (volume L S ((L:ℝ)^y) a b : Set (Point m)).MapsTo Prod.fst
      (Fintype.piFinset S) :=
    fun _ hx => (mem_product.mp (mem_filter.mp hx).1).1
  rw [card_eq_sum_card_fiberwise hmap,Nat.cast_sum]
  calc
    _ ≤ brPrice L * ∑ x ∈ Fintype.piFinset S,
          ((b-a)*c+0.000001)/y * ((L:ℝ)/Real.log L) * (1/(EXBrick.val x:ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (price_nn _)
      exact sum_le_sum fun x hx => (Nat.cast_le.mpr (volume_fiber ha hs hx)).trans
        (hw _ (Nat.one_le_cast.mpr (val_pos hs hx)) (hd x hx))
    _ = _ := by
      rw [← mul_sum,fee,EXBrick.brPrice,WangSieve.H]
      ring

def doubles (L : ℕ) (S : Fin m → Finset ℕ) (Z : ℝ) :=
  ((Fintype.piFinset S) ×ˢ Icc 1 L).filter fun x : Point m =>
    unsieved Z x.2 ∧ weight x ≤ L ∧ ¬ Squarefree x.2

lemma double_fiber {x : Fin m → ℕ} (hs : Box L S) (hx : x ∈ Fintype.piFinset S) :
    ((doubles L S Z).filter fun q => q.1 = x).card ≤
      (repeated (L / EXBrick.val x) Z).card := by
  refine card_le_card_of_injOn Prod.snd ?_ ?_
  · rintro ⟨y,n⟩ hh
    obtain ⟨hq,he⟩ := mem_filter.mp hh
    change y = x at he
    subst y
    obtain ⟨hm,hu,h₁,h₂⟩ := mem_filter.mp hq
    have hp := (mem_Icc.mp (mem_product.mp hm).2).1
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp,?_⟩,hu,h₂⟩
    rw [Nat.le_div_iff_mul_le (val_pos hs hx),mul_comm]
    exact h₁
  · intro x hx y hy he
    exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he

lemma double_le (m : ℕ) (hy : 0 < y) :
    ∀ᶠ L : ℕ in atTop, ∀ S : Fin m → Finset ℕ, Box L S →
    ∀ Z : ℝ, (L:ℝ)^(0.00004:ℝ) ≤ Z →
    ((doubles L S Z).card:ℝ) ≤ 0.000002/y * fee S * H L := by
  filter_upwards [repeated_small (by positivity : 0 < 0.000001/y)] with L h S hs Z hz
  have hmap : (doubles L S Z : Set (Point m)).MapsTo Prod.fst (Fintype.piFinset S) :=
    fun _ hx => (mem_product.mp (mem_filter.mp hx).1).1
  rw [card_eq_sum_card_fiberwise hmap,Nat.cast_sum]
  calc
    _ ≤ ∑ x ∈ Fintype.piFinset S, 0.000001/y * ((L:ℝ)/Real.log L ^ 2) *
        (1/(EXBrick.val x:ℝ)) := by
      refine sum_le_sum fun x hx => (Nat.cast_le.mpr (double_fiber hs hx)).trans
        ((h Z hz _).trans ?_)
      have hv : 0 < (EXBrick.val x:ℝ) := Nat.cast_pos.mpr (val_pos hs hx)
      have he : ((L / EXBrick.val x : ℕ):ℝ) ≤ (L:ℝ) / EXBrick.val x := by
        rw [le_div_iff₀ hv]
        exact_mod_cast Nat.div_mul_le_self L (EXBrick.val x)
      refine (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 0.000001/y)) (sq_nonneg _)).trans_eq ?_
      ring
    _ ≤ _ := by
      rw [← mul_sum]
      change _ * fee S ≤ _
      refine le_trans (le_of_eq (show _ =
        0.000002/y * fee S * ((1/2)*(L:ℝ)/Real.log L ^ 2) by ring)) ?_
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (WangSieve.sing_half L) (Nat.cast_nonneg _)) (sq_nonneg _))
        (mul_nonneg (by positivity) (fee_nn _))

lemma split_count (L : ℕ) (S : Fin m → Finset ℕ) (Z : ℝ) :
    ((counted L S Z 0.5 1).card:ℝ) ≤
    ((clean L S Z 0.5 0.99898).card:ℝ) + ((clean L S Z 0.99898 1).card:ℝ) +
    ((doubles L S Z).card:ℝ) := by
  have hs : counted L S Z 0.5 1 ⊆ clean L S Z 0.5 0.99898 ∪
      clean L S Z 0.99898 1 ∪ doubles L S Z := by
    intro x hx
    obtain ⟨hm,hu,hc,ha,hb,ht⟩ := mem_filter.mp hx
    by_cases he : Squarefree x.2
    · apply mem_union_left
      rcases le_total (weight x:ℝ) (0.99898*L) with hl|hl
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hm,hu,hc,ha,hl,ht⟩,he⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hm,hu,hc,hl,hb,ht⟩,he⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hm,hu,ht.1.le,he⟩)
  exact_mod_cast (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

end Compressed.Switch

end
end

section

/-! The two product intervals, with exact rational slack. -/

open Finset Filter
open EXBrick (brPrice)
open scoped Classical
noncomputable section
namespace Compressed.Switch
variable {L m r n : ℕ} {S : Fin m → Finset ℕ} {Z a b A B C ε : ℝ}

variable {s y u c : ℝ}
open WangSieve (H sing)

theorem Residual.count_le (h : Residual s y u c) (m : ℕ) (he : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, Even L → ∀ S : Fin m → Finset ℕ, Box L S → Capped L S s →
    ((counted L S ((L:ℝ)^y) 0.5 1).card : ℝ) ≤
      3.392*c/y * fee S * H L + ε * H L := by
  filter_upwards [h.volume_le m (by norm_num : (0:ℝ) < 0.49999)
      (by norm_num : (0.49999:ℝ) ≤ 0.998995) (by norm_num),
    h.volume_le m (by norm_num : (0:ℝ) < 0.99896)
      (by norm_num : (0.99896:ℝ) ≤ 1.00002) (by norm_num),
    clean_le m (half_pos he),double_le m h.yp,eventually_ge_atTop 1]
    with L hv₁ hv₂ hl hd h1 hev S hs hcap
  have hlow := h.low h1
  have hc₁ := hl hev S hs _ hlow centre (by norm_num)
  have hc₂ := hl hev S hs _ hlow edge (by norm_num)
  have hb₁ := mul_le_mul_of_nonneg_left (hv₁ S hs hcap) (by norm_num : (0:ℝ) ≤ 6.7771)
  have hb₂ := mul_le_mul_of_nonneg_left (hv₂ S hs hcap) (by norm_num : (0:ℝ) ≤ 9)
  have hcost :
      6.7771 * ((0.998995-0.49999)*c+0.000001) +
      9 * ((1.00002-0.99896)*c+0.000001) + 0.000002 ≤ 3.392*c := by linarith [h.hc]
  have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hcost h.yp.le) (fee_nn S)) (scale_nn L)
  refine (split_count L S ((L:ℝ)^y)).trans ?_
  simp only [div_eq_mul_inv] at hb₁ hb₂ ht ⊢
  have hr := hd S hs _ hlow
  simp only [div_eq_mul_inv] at hr hc₁ hc₂
  linarith only [hc₁,hc₂,hb₁,hb₂,hr,ht]

end Compressed.Switch

end
end
