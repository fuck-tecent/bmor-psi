import Mathlib

open Finset Filter MeasureTheory Real
open scoped Classical Topology
noncomputable section
namespace PrimeSimplex
variable {k m d : ℕ}

def S (δ : ℝ) (A : Fin m → Fin d → ℝ) (c : Fin m → ℝ) (v : Fin d → ℝ) :=
  (∀ i, δ ≤ v i) ∧ (∑ i, v i) = 1 ∧ ∀ j, (∑ i, A j i * v i) ≤ c j

def Sym (P : (Fin d → ℝ) → Prop) := ∀ v (σ : Equiv.Perm (Fin d)), P v ↔ P (v ∘ σ)
def lift (w : Fin k → ℝ) (i : Fin (k+1)) :=
  if h : i.val < k then w ⟨i.val,h⟩ else 1-∑ j : Fin k, w j

def region (P : (Fin (k+1) → ℝ) → Prop) := {w | P (lift w)}
def mass (P : (Fin (k+1) → ℝ) → Prop) :=
  (∫ w in region P, (∏ i : Fin (k+1), lift w i)⁻¹) / ((k+1).factorial:ℝ)
def coords (p : Fin d → ℕ) (n : ℕ) (i : Fin d) := log (p i) / log n
def select (P : (Fin d → ℝ) → Prop) (x : ℕ) :=
  (Ioc (x/2) x).filter (fun n => Squarefree n ∧
    ∃ p : Fin d → ℕ, Function.Injective p ∧ (∏ i, p i) = n ∧ (∀ i, (p i).Prime) ∧ P (coords p n))

@[simp] lemma lift_cast (w : Fin k → ℝ) (i : Fin k) : lift w i.castSucc = w i := by
  simp [lift,i.isLt]

@[simp] lemma lift_last (w : Fin k → ℝ) : lift w (Fin.last k) = 1 - ∑ i, w i := by
  simp [lift]

lemma lift_sum (w : Fin k → ℝ) : ∑ i, lift w i = 1 := by
  rw [Fin.sum_univ_castSucc]
  simp

lemma lift_back {v : Fin (k+1) → ℝ} (h : (∑ i, v i) = 1) :
    lift (fun i : Fin k => v i.castSucc) = v := by
  rw [Fin.sum_univ_castSucc] at h
  funext i
  induction i using Fin.lastCases with
  | last => rw [lift_last];linarith
  | cast i => exact lift_cast _ _

lemma lift_cont (i : Fin (k+1)) : Continuous (fun w : Fin k → ℝ => lift w i) := by
  induction i using Fin.lastCases with
  | last => simp only [lift_last];fun_prop
  | cast i => simp only [lift_cast];fun_prop

variable {δ : ℝ} {A : Fin m → Fin (k+1) → ℝ} {c : Fin m → ℝ}

lemma region_closed : IsClosed (region (S δ A c)) := by
  have he : region (S δ A c) = {w | ∀ i, δ ≤ lift w i} ∩
      {w | ∀ j, (∑ i, A j i * lift w i) ≤ c j} := by
    ext w
    simp only [region,S,Set.mem_ofPred_eq,Set.mem_inter_iff,lift_sum,true_and]
  rw [he,Set.ofPred_forall,Set.ofPred_forall]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (lift_cont i)).inter
    (isClosed_iInter fun j => isClosed_le (continuous_finsetSum _ fun i _ =>
      continuous_const.mul (lift_cont i)) continuous_const)

lemma upper_coord (hd : 0 < δ) {w : Fin k → ℝ} (hw : w ∈ region (S δ A c)) (i : Fin (k+1)) :
    lift w i ≤ 1 :=
  (single_le_sum (s:=univ) (f:=lift w) (fun j _ => hd.le.trans (hw.1 j)) (mem_univ i)).trans_eq
    (lift_sum w)

lemma small_volume (hd : 0 < δ) : volume (region (S δ A c)) < ⊤ := by
  apply lt_of_le_of_lt (measure_mono (t:=Set.Icc (0 : Fin k → ℝ) 1) ?_) measure_Icc_lt_top
  intro w hw
  exact ⟨fun i => by simpa using hd.le.trans (hw.1 i.castSucc),
    fun i => by simpa using upper_coord hd hw i.castSucc⟩

lemma density_bounds (hd : 0 < δ) {w : Fin k → ℝ} (hw : w ∈ region (S δ A c)) :
    1 ≤ (∏ i, lift w i)⁻¹ ∧ (∏ i, lift w i)⁻¹ ≤ (δ^(k+1))⁻¹ := by
  have h : δ^(k+1) ≤ ∏ i, lift w i := by
    simpa using prod_le_prod₀ (s:=univ) (f:=fun _ : Fin (k+1) => δ)
      (g:=lift w) (fun _ _ => hd.le) (fun i _ => hw.1 i)
  have h' : (∏ i, lift w i) ≤ 1 := by
    simpa using prod_le_prod₀ (s:=univ) (f:=lift w) (g:=fun _ => (1:ℝ))
      (fun i _ => hd.le.trans (hw.1 i)) (fun i _ => upper_coord hd hw i)
  exact ⟨(one_le_inv₀ ((by positivity : 0 < δ^(k+1)).trans_le h)).mpr h',
    inv_anti₀ (by positivity) h⟩

lemma volume_bound (hd : 0 < δ) :
    (volume (region (S δ A c))).toReal / ((k+1).factorial : ℝ) ≤ mass (S δ A c) := by
  have hm := region_closed (δ:=δ) (A:=A) (c:=c) |>.measurableSet
  have hf := (small_volume (A:=A) (c:=c) hd).ne
  have hi : IntegrableOn (fun w => (∏ i, lift w i)⁻¹) (region (S δ A c)) := by
    have hg : Measurable (fun w : Fin k → ℝ => (∏ i, lift w i)⁻¹) :=
      (continuous_finsetProd _ (fun i _ => lift_cont i)).measurable.inv
    refine (integrableOn_const (C:=(δ^(k+1))⁻¹) hf).mono' hg.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hm] with w hw
    obtain ⟨hh,h⟩ := density_bounds hd hw
    rwa [Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans hh)]
  have h := setIntegral_mono_on (integrableOn_const (C:=(1:ℝ)) hf) hi hm
    (fun _ hw => (density_bounds hd hw).1)
  rw [setIntegral_const,smul_eq_mul,mul_one] at h
  exact div_le_div_of_nonneg_right h (by positivity)

lemma swap_rigid {v a : Fin d → ℝ} (hv : Function.Injective v)
    (h : ∀ σ : Equiv.Perm (Fin d), (∑ i, a i * v (σ i)) = ∑ i, a i * v i) :
    ∀ i j, a i = a j := by
  intro i j
  by_cases hij : i = j
  · rw [hij]
  let σ := Equiv.swap i j
  have he := h σ
  have hi : i ∈ (univ : Finset (Fin d)) := mem_univ _
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨(Ne.symm hij),mem_univ _⟩
  have hr : (∑ s ∈ (univ.erase i).erase j, a s * v (σ s)) =
      ∑ s ∈ (univ.erase i).erase j, a s * v s := by
    refine sum_congr rfl fun s hs => ?_
    rw [show σ s = s from Equiv.swap_apply_of_ne_of_ne
      (mem_erase.mp (mem_erase.mp hs).2).1 (mem_erase.mp hs).1]
  rw [←add_sum_erase _ _ hi,←add_sum_erase _ (fun s => a s * v s) hi,
    ←add_sum_erase _ _ hj,←add_sum_erase _ (fun s => a s * v s) hj,hr] at he
  simp only [σ,Equiv.swap_apply_left,Equiv.swap_apply_right] at he
  apply sub_eq_zero.mp
  exact (mul_eq_zero.mp (show (a i-a j)*(v j-v i)=0 by linarith only [he])).resolve_right
    (sub_ne_zero.mpr (hv.ne (Ne.symm hij)))

end PrimeSimplex
end

open Finset Filter MeasureTheory Real
open scoped Classical Topology
noncomputable section
namespace PrimeSimplex
variable {k m : ℕ} {δ : ℝ} {A : Fin m → Fin (k+1) → ℝ} {c : Fin m → ℝ}

lemma interior (hk : 1 ≤ k) (hs : Sym (S δ A c)) {v : Fin (k+1) → ℝ}
    (hv : Function.Injective v) (h : S δ A c v) :
    ∃ w, region (S δ A c) ∈ 𝓝 w := by
  let R := (Fintype.card (Equiv.Perm (Fin (k+1))):ℝ)
  have hr : 0 < R := by unfold R;positivity
  let z := fun i : Fin (k+1) => (∑ e : Equiv.Perm (Fin (k+1)), v (e i))/R
  let w := fun i : Fin k => z i.castSucc
  have hz : ∑ i, z i = 1 := by
    unfold z
    rw [←sum_div,sum_comm]
    simp_rw [Equiv.sum_comp _ v,h.2.1]
    rw [sum_const,nsmul_eq_mul,mul_one,card_univ]
    exact div_self hr.ne'
  have hw : lift w = z := lift_back hz
  have hsym (e : Equiv.Perm (Fin (k+1))) := (hs v e).mp h
  have hgt : ∃ i, δ < v i := by
    by_contra! ht
    have hh (i) : v i = δ := le_antisymm (ht i) (h.1 i)
    have he := hv ((hh (0 : Fin (k+1))).trans (hh (Fin.last k)).symm)
    have he' := congrArg Fin.val he
    simp only [Fin.val_zero,Fin.val_last] at he'
    omega
  have hlo (i) : δ < z i := by
    obtain ⟨j,hj⟩ := hgt
    have hh : (∑ _e : Equiv.Perm (Fin (k+1)), δ) <
        ∑ e : Equiv.Perm (Fin (k+1)), v (e i) := by
      apply sum_lt_sum (fun e _ => (hsym e).1 i)
      exact ⟨Equiv.swap i j,mem_univ _,by simpa using hj⟩
    rw [sum_const,nsmul_eq_mul,card_univ,mul_comm] at hh
    exact (lt_div_iff₀ hr).mpr hh
  have hrow (j) : ∀ᶠ x in 𝓝 w, ∑ i, A j i * lift x i ≤ c j := by
    by_cases ht : ∃ e : Equiv.Perm (Fin (k+1)), (∑ i, A j i * v (e i)) < c j
    · obtain ⟨e,he⟩ := ht
      have hh : (∑ e : Equiv.Perm (Fin (k+1)), ∑ i, A j i * v (e i)) <
          ∑ _e : Equiv.Perm (Fin (k+1)), c j :=
        sum_lt_sum (fun σ _ => (hsym σ).2.2 j) ⟨e,mem_univ _,he⟩
      rw [sum_const,nsmul_eq_mul,card_univ,mul_comm,sum_comm] at hh
      have hg : ∑ i, A j i * lift w i < c j := by
        rw [hw]
        simp only [z,←mul_div_assoc,mul_sum,←sum_div]
        exact (div_lt_iff₀ hr).mpr hh
      have hu : Continuous (fun x : Fin k → ℝ => ∑ i, A j i * lift x i) :=
        continuous_finsetSum _ fun i _ => continuous_const.mul (lift_cont i)
      exact (hu.continuousAt.tendsto.eventually_lt_const hg).mono fun _ hx => hx.le
    push Not at ht
    have eq (e : Equiv.Perm (Fin (k+1))) : (∑ i, A j i * v (e i)) = c j :=
      le_antisymm ((hsym e).2.2 j) (ht e)
    have hc : (∑ i, A j i * v i) = c j := eq (Equiv.refl _)
    have ha (i) : A j i = A j 0 := swap_rigid (a:=A j) hv (fun e => (eq e).trans hc.symm) i 0
    have id (u : Fin (k+1) → ℝ) (hu : (∑ i, u i) = 1) :
        (∑ i, A j i * u i) = A j 0 := by
      calc
        _ = ∑ i, A j 0 * u i := sum_congr rfl fun i _ => by rw [ha i]
        _ = _ := by rw [←mul_sum,hu,mul_one]
    exact Filter.Eventually.of_forall fun x =>
      ((id _ (lift_sum x)).trans ((id _ h.2.1).symm.trans hc)).le
  have hlow : ∀ᶠ x in 𝓝 w, ∀ i, δ ≤ lift x i := by
    refine eventually_all.mpr fun i => ?_
    have hg : δ < lift w i := by rw [hw];exact hlo i
    exact ((lift_cont i).continuousAt.tendsto.eventually_const_lt hg).mono fun _ hx => hx.le
  refine ⟨w,?_⟩
  change ∀ᶠ x in 𝓝 w, S δ A c (lift x)
  filter_upwards [hlow,eventually_all.mpr hrow] with x hx h'
  exact ⟨hx,lift_sum _,h'⟩

lemma pos_of_distinct (hk : 1 ≤ k) (hd : 0 < δ) (hs : Sym (S δ A c))
    {v : Fin (k+1) → ℝ} (hv : Function.Injective v) (h : S δ A c v) :
    0 < mass (S δ A c) := by
  obtain ⟨w,hw⟩ := interior hk hs hv h
  have h0 := volume.measure_pos_of_mem_nhds hw
  have hm := ENNReal.toReal_pos h0.ne' (small_volume (A:=A) (c:=c) hd).ne
  exact lt_of_lt_of_le (div_pos hm (by exact_mod_cast (k+1).factorial_pos)) (volume_bound hd)

lemma absent (hk : 1 ≤ k) (hd : 0 < δ) (hs : Sym (S δ A c))
    (h0 : mass (S δ A c) = 0) (x : ℕ) : select (S δ A c) x = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr ?_
  intro n hn
  obtain ⟨_,_,p,hi,hp,hpr,h⟩ := mem_filter.mp hn
  have hn' : 1 < n := by
    have hp' : 0 < ∏ i, p i := prod_pos fun i _ => (hpr i).pos
    rw [← hp]
    exact (hpr 0).one_lt.trans_le (Nat.le_of_dvd hp' (dvd_prod_of_mem p (mem_univ _)))
  have hlog : 0 < log n := log_pos (by exact_mod_cast hn')
  have hin : Function.Injective (coords p n) := by
    intro i j he
    have hev := (div_left_inj₀ hlog.ne').mp he
    apply hi
    exact_mod_cast Real.log_injOn_pos (by exact Set.mem_Ioi.mpr (by exact_mod_cast (hpr i).pos) : (p i:ℝ) ∈ Set.Ioi 0)
      (by exact Set.mem_Ioi.mpr (by exact_mod_cast (hpr j).pos) : (p j:ℝ) ∈ Set.Ioi 0) hev
  exact h0.not_gt (pos_of_distinct hk hd hs hin h)

end PrimeSimplex
end

open Finset
open scoped Classical
namespace PrimeSimplex
theorem zero_mass : (by
  classical
  exact ∀ (k m : ℕ) (δ : ℝ) (A : Fin m → Fin (k+1) → ℝ) (c : Fin m → ℝ),
    1 ≤ k → 0 < δ →
    let S₀ := fun v : Fin (k+1) → ℝ =>
      (∀ i, δ ≤ v i) ∧ (∑ i, v i) = 1 ∧ ∀ j, (∑ i, A j i * v i) ≤ c j
    (∀ (v : Fin (k+1) → ℝ) (σ : Equiv.Perm (Fin (k+1))),
      S₀ v ↔ S₀ (fun i => v (σ i))) →
    let lift := fun (w : Fin k → ℝ) (i : Fin (k+1)) =>
      if h : i.val < k then w ⟨i.val,h⟩ else 1-∑ j : Fin k, w j
    let G : Set (Fin k → ℝ) := {w | S₀ (lift w)}
    let μ := (∫ w in G, (∏ i : Fin (k+1), lift w i)⁻¹) / (Nat.factorial (k+1) : ℝ)
    μ = 0 → ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℕ, 2 ≤ x₀ ∧ ∀ x ≥ x₀,
      let N := 2*x
      let L := Real.log (x : ℝ)
      let S := 2 * (∏' l : ℕ, if l.Prime ∧ 2 < l then
        1 - 1 / ((l : ℝ)-1)^2 else 1) *
        ∏ l ∈ N.primeFactors.filter (fun l => 2 < l), ((l : ℝ)-1)/((l : ℝ)-2)
      let a := fun n : ℕ => if (N-n).Prime then Real.log (N-n : ℕ) / S else 0
      let y := Real.exp (Real.rpow L (1/10))
      let Y := (Finset.range (Nat.ceil y)).filter Nat.Prime
      let C₀ := ∏ l ∈ Y, (1-1/(l : ℝ))⁻¹
      let b := fun n : ℕ => if ∀ l ∈ Y, ¬ l ∣ N-n then C₀/S else 0
      let I := (Finset.Ioc (x/2) x).filter (fun n =>
        Squarefree n ∧ ∃ p : Fin (k+1) → ℕ, Function.Injective p ∧
          (∏ i, p i)=n ∧ (∀ i, (p i).Prime) ∧
          S₀ (fun i => Real.log (p i : ℝ) / Real.log (n : ℝ)))
      let Z := (x : ℝ)/(2*L)
      |(I.card : ℝ)/Z-μ| ≤ ε ∧ |(∑ n ∈ I, b n)/Z-μ| ≤ ε ∧
        (∑ n ∈ I, a n)/Z ≤ 4*μ+ε) := by
  classical
  intro k m δ A c hk hd S₀ hs lift₀ G μ hz ε hε
  refine ⟨2,le_rfl,?_⟩
  intro x _ N L ss a y Y C₀ b I Z
  have hi : I = ∅ := absent (A:=A) (c:=c) hk hd hs hz x
  simp only [hi,hz,card_empty,Nat.cast_zero,zero_div,sub_zero,abs_zero,
    sum_empty,mul_zero,zero_add,and_self]
  exact hε.le
end PrimeSimplex

open Finset Filter MeasureTheory Real
open scoped Classical Topology
noncomputable section
namespace PrimeSimplex
variable {d x n : ℕ} {P : (Fin d → ℝ) → Prop}

def num (p : Fin d → ℕ) : ℕ := ∏ i, p i
def primes (p : Fin d → ℕ) := ∀ i, (p i).Prime
def rows (x d : ℕ) := Fintype.piFinset (fun _ : Fin d => Icc 1 x)
def ordered (P : (Fin d → ℝ) → Prop) (x : ℕ) := (rows x d).filter (fun p =>
  primes p ∧ num p ∈ Ioc (x/2) x ∧ P (coords p (num p)))
def distinct (P : (Fin d → ℝ) → Prop) (x : ℕ) :=
  (ordered P x).filter Function.Injective
def multiple (P : (Fin d → ℝ) → Prop) (x : ℕ) :=
  (ordered P x).filter (fun p => ¬Function.Injective p)

lemma num_pos {p : Fin d → ℕ} (hp : primes p) : 0 < num p :=
  prod_pos fun i _ => (hp i).pos

lemma ofFn {p : Fin d → ℕ} (hp : primes p) :
    (List.ofFn p).Perm (num p).primeFactorsList := by
  apply Nat.primeFactorsList_unique List.prod_ofFn
  intro q hq
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
  exact hp i

lemma num_sqfree {p : Fin d → ℕ} (hp : primes p) :
    Squarefree (num p) ↔ Function.Injective p := by
  rw [Nat.squarefree_iff_nodup_primeFactorsList (num_pos hp).ne',
    ←(ofFn hp).nodup_iff,List.nodup_ofFn]

lemma perm_of_num {p q : Fin d → ℕ} (hp : primes p) (hq : primes q)
    (he : num q = num p) : ∃ e : Equiv.Perm (Fin d), p ∘ e = q := by
  have hq' := ofFn hq
  rw [he] at hq'
  have hperm := (ofFn hp).trans hq'.symm
  have hsort : p ∘ Tuple.sort p = q ∘ Tuple.sort q := List.ofFn_injective <|
    ((((Tuple.sort p).ofFn_comp_perm p).trans hperm).trans
      ((Tuple.sort q).ofFn_comp_perm q).symm).eq_of_pairwise'
      (Tuple.monotone_sort p).sortedLE_ofFn.pairwise (Tuple.monotone_sort q).sortedLE_ofFn.pairwise
  refine ⟨(Tuple.sort q).symm.trans (Tuple.sort p),?_⟩
  funext i
  simpa using congrFun hsort ((Tuple.sort q).symm i)

lemma mem_ordered {p : Fin d → ℕ} :
    p ∈ ordered P x ↔ primes p ∧ num p ∈ Ioc (x/2) x ∧ P (coords p (num p)) := by
  rw [ordered,mem_filter]
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  exact Fintype.mem_piFinset.mpr fun i => mem_Icc.mpr ⟨(h.1 i).one_le,
    (Nat.le_of_dvd (num_pos h.1) (dvd_prod_of_mem p (mem_univ i))).trans (mem_Ioc.mp h.2.1).2⟩

lemma num_sel {p : Fin d → ℕ} (hp : p ∈ distinct P x) : num p ∈ select P x := by
  obtain ⟨hp,hi⟩ := mem_filter.mp hp
  obtain ⟨hpr,hx,hS⟩ := mem_ordered.mp hp
  exact mem_filter.mpr ⟨hx,(num_sqfree hpr).mpr hi,p,hi,rfl,hpr,hS⟩

lemma fibre_le (T : Finset (Fin d → ℕ)) (ht : T ⊆ ordered P x) (n : ℕ) :
    (T.filter (fun p => num p = n)).card ≤ d.factorial := by
  rcases (T.filter (fun p => num p = n)).eq_empty_or_nonempty with he|⟨p,hp⟩
  · simp [he]
  let f := fun e : Equiv.Perm (Fin d) => p ∘ e
  have hsub : T.filter (fun p => num p = n) ⊆ univ.image f := by
    intro q hq
    obtain ⟨e,he'⟩ := perm_of_num (mem_ordered.mp (ht (mem_filter.mp hp).1)).1
      (mem_ordered.mp (ht (mem_filter.mp hq).1)).1
      ((mem_filter.mp hq).2.trans (mem_filter.mp hp).2.symm)
    exact mem_image.mpr ⟨e,mem_univ _,he'⟩
  exact ((card_le_card hsub).trans card_image_le).trans_eq (by simp [Fintype.card_perm])

lemma fibre_eq (hs : Sym P) (hn : n ∈ select P x) :
    ((distinct P x).filter (fun p => num p = n)).card = d.factorial := by
  apply le_antisymm (fibre_le _ (filter_subset _ _) _)
  obtain ⟨hx,_,p,hi,he,hpr,hS⟩ := mem_filter.mp hn
  let f := fun e : Equiv.Perm (Fin d) => p ∘ e
  have hf : Function.Injective f := by
    intro e r h
    exact Equiv.ext fun i => hi (congrFun h i)
  have hsub : univ.image f ⊆ (distinct P x).filter (fun p => num p = n) := by
    intro q hq
    obtain ⟨e,_,rfl⟩ := mem_image.mp hq
    have hn : num (f e) = n := (Equiv.prod_comp e p).trans he
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_ordered.mpr ⟨fun i => hpr (e i),?_,?_⟩,
      hi.comp e.injective⟩,hn⟩
    · rwa [hn]
    rw [hn]
    exact (hs _ e).mp hS
  have h := card_le_card hsub
  simpa only [card_image_of_injective _ hf,card_univ,Fintype.card_perm,Fintype.card_fin] using! h

theorem accounting (hs : Sym P) (x : ℕ) (f : ℕ → ℝ) :
    (∑ p ∈ distinct P x, f (num p)) = (d.factorial:ℝ) * ∑ n ∈ select P x, f n := by
  rw [←sum_fiberwise_of_maps_to' (g:=num) (t:=select P x) (fun _ hp => num_sel hp) f,mul_sum]
  exact sum_congr rfl fun n hn => by rw [sum_const,nsmul_eq_mul,fibre_eq hs hn]

lemma partition (hs : Sym P) (x : ℕ) (f : ℕ → ℝ) :
    (∑ p ∈ ordered P x, f (num p)) =
    (d.factorial:ℝ) * (∑ n ∈ select P x, f n) + ∑ p ∈ multiple P x, f (num p) := by
  rw [←accounting hs]
  exact (sum_filter_add_sum_filter_not _ Function.Injective _).symm

end PrimeSimplex
end

open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace PrimeSimplex
variable {d m x z : ℕ} {P : (Fin d → ℝ) → Prop}

def hit (x z : ℕ) := (Ico z x).biUnion (fun p =>
  ((range x).filter (fun j => (p+1)^2 ∣ j+1)).image (fun j => j+1))

lemma hit_count (hz : 0 < z) (x : ℕ) : ((hit x z).card:ℝ) ≤ x/(z:ℝ) := by
  by_cases hx : z ≤ x
  · unfold hit
    apply (Nat.cast_le.mpr card_biUnion_le).trans
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ p ∈ Ico z x, (-(x:ℝ)/(p+1) - (-(x:ℝ)/p)) := by
        refine sum_le_sum fun p hp => ?_
        apply (Nat.cast_le.mpr card_image_le).trans
        rw [Nat.card_multiples]
        apply Nat.cast_div_le.trans
        have hp' : 0 < (p:ℝ) := by exact_mod_cast hz.trans_le (mem_Ico.mp hp).1
        push_cast
        field_simp
        linarith
      _ = -(x:ℝ)/x - (-(x:ℝ)/z) := by
        simpa [Nat.cast_add_one] using sum_Ico_sub (fun p : ℕ => -(x:ℝ)/p) hx
      _ ≤ _ := by rw [neg_div,neg_div];linarith [show (0:ℝ)≤x/(x:ℝ) by positivity]
  simp [hit,Ico_eq_empty_of_le (not_le.mp hx).le,show 0≤(x:ℝ)/z by positivity]

lemma repeated_in {p : Fin d → ℕ} (hp : p ∈ multiple P x)
    (hl : ∀ i, z < p i) : num p ∈ hit x z := by
  obtain ⟨h,hh⟩ := mem_filter.mp hp
  obtain ⟨i,j,he,hij⟩ := Function.not_injective_iff.mp hh
  have hn := num_pos (mem_ordered.mp h).1
  have hx := (mem_Ioc.mp (mem_ordered.mp h).2.1).2
  have hh' : p j ≤ x := (Nat.le_of_dvd hn (dvd_prod_of_mem p (mem_univ _))).trans hx
  have hd : (p j)^2 ∣ num p := by
    have hd := prod_dvd_prod_of_subset {i,j} univ p (subset_univ _)
    rw [prod_pair hij,he,←sq] at hd
    exact hd
  have hj := hl j
  refine mem_biUnion.mpr ⟨p j-1,mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
  exact mem_image.mpr ⟨num p-1,mem_filter.mpr ⟨mem_range.mpr (by omega),
    by rwa [Nat.sub_add_cancel (by omega : 1≤p j),Nat.sub_add_cancel hn]⟩,Nat.sub_add_cancel hn⟩

lemma multiple_count (hz : 0 < z) (hl : ∀ p ∈ multiple P x, ∀ i, z < p i) :
    ((multiple P x).card:ℝ) ≤ (d.factorial:ℝ)*(x/(z:ℝ)) := by
  have hh : Set.MapsTo num ↑(multiple P x) ↑(hit x z) :=
    fun p hp => repeated_in hp (hl p hp)
  have hc : (multiple P x).card ≤ (hit x z).card*d.factorial := by
    rw [card_eq_sum_card_fiberwise hh,←smul_eq_mul,←sum_const]
    exact sum_le_sum fun n _ => fibre_le _ (filter_subset _ _) n
  apply ((Nat.cast_le.mpr hc):((multiple P x).card:ℝ) ≤ _).trans
  rw [Nat.cast_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (hit_count hz x) (by positivity)

variable {δ : ℝ} {A : Fin m → Fin d → ℝ} {c : Fin m → ℝ}
lemma size_coord (hx : 4 ≤ x) (hd : 0 < δ) {p : Fin d → ℕ}
    (hp : p ∈ ordered (S δ A c) x) (i : Fin d) : (x:ℝ)^(δ/2) < p i := by
  obtain ⟨hpr,hn,h⟩ := mem_ordered.mp hp
  have hn' : (x:ℝ) < 2*num p := by exact_mod_cast (show x < 2*num p by have := (mem_Ioc.mp hn).1;omega)
  have hk : 2 < (num p:ℝ) := by linarith [show (4:ℝ) ≤ x by exact_mod_cast hx]
  have hlog : 0 < log (num p) := log_pos (by linarith)
  have hl : log x < 2*log (num p) := by
    have hx' : (0:ℝ)<x := by positivity
    have hh := log_lt_log hx' (show (x:ℝ) < (num p:ℝ)^2 by nlinarith)
    rwa [log_pow,Nat.cast_ofNat] at hh
  have hi := (le_div_iff₀ hlog).mp (h.1 i)
  rw [Real.rpow_def_of_pos (by positivity : (0:ℝ)<x)]
  apply (lt_log_iff_exp_lt (by exact_mod_cast (hpr i).pos : (0:ℝ)<p i)).mp
  nlinarith only [hi,mul_lt_mul_of_pos_right hl hd]

lemma diagonal (hs : Sym (S δ A c)) (hx : 4 ≤ x) (hd : 0 < δ)
    (hh : 2 ≤ (x:ℝ)^(δ/2)) (f : ℕ → ℝ) (C : ℝ) (hc : 0 ≤ C)
    (hf : ∀ n ∈ Ioc (x/2) x, |f n| ≤ C) :
    |(∑ p ∈ ordered (S δ A c) x, f (num p)) / d.factorial -
      (∑ n ∈ select (S δ A c) x, f n)| ≤ 2*x*C / (x:ℝ)^(δ/2) := by
  let z := ⌊(x:ℝ)^(δ/2)⌋₊
  let T := multiple (S δ A c) x
  have hz : (x:ℝ)^(δ/2) ≤ 2*z := by
    have h : (x:ℝ)^(δ/2) < z + (1:ℝ) := Nat.lt_floor_add_one _
    linarith
  have hz' : 0 < z := by exact_mod_cast (show 0 < (z:ℝ) by linarith)
  have hc' : (T.card:ℝ) ≤ (d.factorial:ℝ)*(x/(z:ℝ)) :=
    multiple_count hz' fun _ hp i =>
      Nat.floor_lt (by positivity) |>.mpr (size_coord hx hd (mem_filter.mp hp).1 i)
  have hfac : (0:ℝ)<d.factorial := by exact_mod_cast Nat.factorial_pos d
  rw [partition hs,add_div,mul_div_cancel_left₀ _ hfac.ne',add_sub_cancel_left,abs_div,abs_of_pos hfac]
  apply (div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) hfac.le).trans
  rw [div_le_iff₀ hfac]
  calc
    _ ≤ ∑ _p ∈ T, C := sum_le_sum fun p hp => hf (num p) (mem_ordered.mp (mem_filter.mp hp).1).2.1
    _ = (T.card:ℝ)*C := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_right hc' hc).trans
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_left hz hc]
end PrimeSimplex
end

open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace PrimeSimplex

def base := 2 * (∏' l : ℕ, if l.Prime ∧ 2 < l then
  1 - 1 / ((l : ℝ)-1)^2 else 1)
def series (N : ℕ) := base *
  ∏ l ∈ N.primeFactors.filter (fun l => 2 < l), ((l : ℝ)-1)/((l : ℝ)-2)
def scale := |base⁻¹| + 1
def u (x : ℕ) := (log x)^(1/10:ℝ)
def y (x : ℕ) := exp (u x)
def small (x : ℕ) := (range ⌈y x⌉₊).filter Nat.Prime
def weight (x : ℕ) := ∏ l ∈ small x, (1-1/(l:ℝ))⁻¹
def a (x n : ℕ) := if (2*x-n).Prime then log (2*x-n : ℕ) / series (2*x) else 0
def b (x n : ℕ) := if ∀ l ∈ small x, ¬ l ∣ 2*x-n then weight x / series (2*x) else 0
def Z (x : ℕ) := (x:ℝ)/(2*log x)
def score {d : ℕ} (P : (Fin d → ℝ) → Prop) (x : ℕ) (f : ℕ → ℝ) :=
  ((∑ p ∈ ordered P x, f (num p))/d.factorial)/Z x

lemma scale_le : 1 ≤ scale := by unfold scale; linarith [abs_nonneg base⁻¹]

lemma normalize (N : ℕ) : |(series N)⁻¹| ≤ scale := by
  unfold scale series
  rw [mul_inv,abs_mul]
  apply le_trans _ (le_add_of_nonneg_right zero_le_one)
  apply mul_le_of_le_one_right (abs_nonneg _)
  have h : 1 ≤ ∏ l ∈ N.primeFactors.filter (fun l => 2 < l), ((l:ℝ)-1)/((l:ℝ)-2) := by
    refine one_le_prod₀ fun p hp => ?_
    have hp' : 2 < (p:ℝ) := by exact_mod_cast (mem_filter.mp hp).2
    exact (one_le_div (by linarith : 0 < (p:ℝ)-2)).mpr (by linarith)
  rw [abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans h))]
  exact inv_le_one_of_one_le₀ h

lemma primitive (n : ℕ) (hn : 1 ≤ n) : (∏ l ∈ Ioc 1 n, (1-1/(l:ℝ))⁻¹) = n := by
  induction n,hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [prod_Ioc_succ_top hn,ih,Nat.cast_add_one]
    have hp : (0:ℝ)<n := by exact_mod_cast hn
    have hh : 1 - 1/((n:ℝ)+1) = n/((n:ℝ)+1) := by field_simp;ring
    rw [hh,inv_div]
    field_simp

lemma weight_bound (x : ℕ) (hx : 2 ≤ x) : |weight x| ≤ 2*y x := by
  have h0 : 0 < log x := log_pos (by exact_mod_cast hx)
  have h1 : 1 ≤ y x := Real.one_le_exp (by unfold u; positivity)
  have hsub : small x ⊆ Ioc 1 ⌈y x⌉₊ := by
    intro l hl
    obtain ⟨hh,hp⟩ := mem_filter.mp hl
    exact mem_Ioc.mpr ⟨hp.one_lt,(mem_range.mp hh).le⟩
  have h (l : ℕ) (hl : l ∈ Ioc 1 ⌈y x⌉₊) : 1 ≤ (1-1/(l:ℝ))⁻¹ := by
    have hp : (1:ℝ)<l := by exact_mod_cast (mem_Ioc.mp hl).1
    exact one_le_inv_iff₀.mpr ⟨sub_pos.mpr ((div_lt_one (by linarith : (0:ℝ)<l)).mpr hp),
      sub_le_self _ (by positivity)⟩
  have h2 : 1 ≤ weight x := one_le_prod₀ fun l hl => h l (hsub hl)
  rw [abs_of_nonneg (zero_le_one.trans h2)]
  apply le_trans (prod_le_prod_of_subset_of_one_le₀ hsub (fun l hl => zero_le_one.trans (h l (hsub hl)))
    (fun l hl _ => h l hl)) _
  rw [primitive _ (by exact_mod_cast h1.trans (Nat.le_ceil (y x)))]
  linarith [Nat.ceil_lt_add_one (zero_le_one.trans h1)]

lemma small_power {s : ℝ} (hs : 0 < s) :
    ∀ᶠ x : ℕ in atTop, log x ≤ (x:ℝ)^s ∧ y x ≤ (x:ℝ)^s := by
  have hl : Tendsto (fun x : ℕ => log x) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog := (isLittleO_log_rpow_atTop hs).bound (by norm_num : (0:ℝ)<1)
  filter_upwards [eventually_ge_atTop 2,hl.eventually_ge_atTop 2,
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<9/10)).comp hl).eventually_ge_atTop (1/s),
    tendsto_natCast_atTop_atTop.eventually hlog] with x hx hL hu ht
  have h0 : 0 < log x := log_pos (by exact_mod_cast hx)
  change 1/s ≤ (log x)^(9/10:ℝ) at hu
  have h1 := (div_le_iff₀ hs).mp hu
  constructor
  · simpa [Real.norm_eq_abs,abs_of_pos h0,abs_of_nonneg (by positivity : 0≤(x:ℝ)^s)] using ht
  rw [Real.rpow_def_of_pos (by positivity : (0:ℝ)<x),y,u]
  apply Real.exp_le_exp.mpr
  calc
    _ = (log x)^(1/10:ℝ)*1 := by ring
    _ ≤ (log x)^(1/10:ℝ)*((log x)^(9/10:ℝ)*s) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by rw [←mul_assoc,←Real.rpow_add h0];norm_num

lemma major {s : ℝ} (hs : 0 < s) :
    ∀ᶠ x : ℕ in atTop, ∀ n ∈ Ioc (x/2) x,
      |a x n| ≤ 2*scale*(x:ℝ)^s ∧ |b x n| ≤ 2*scale*(x:ℝ)^s ∧ 1 ≤ 2*scale*(x:ℝ)^s := by
  filter_upwards [eventually_ge_atTop 2,small_power hs] with x hx h
  intro n _
  have h1 : (1:ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  have h2 := Real.one_le_rpow h1 hs.le
  have h3 : 1 ≤ 2*scale*(x:ℝ)^s :=
    one_le_mul_of_one_le_of_one_le (by linarith [scale_le]) h2
  have ht : 0 ≤ scale := zero_le_one.trans scale_le
  refine ⟨?_,?_,h3⟩
  · unfold a
    split
    · rename_i hp
      rw [div_eq_mul_inv,abs_mul,abs_of_nonneg (log_nonneg (by exact_mod_cast hp.one_le))]
      have hl : log (2*x-n:ℕ) ≤ 2*(x:ℝ)^s := by
        apply (log_le_log (by exact_mod_cast hp.pos : (0:ℝ)<(2*x-n:ℕ))
          (Nat.cast_le.mpr (Nat.sub_le (2*x) n))).trans
        rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by positivity)]
        linarith [log_two_lt_d9,h.1]
      exact (mul_le_mul hl (normalize _) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    rw [abs_zero];exact zero_le_one.trans h3
  unfold b
  split
  · rw [div_eq_mul_inv,abs_mul]
    have hw := (weight_bound x hx).trans (mul_le_mul_of_nonneg_left h.2 (by norm_num : (0:ℝ)≤2))
    exact (mul_le_mul hw (normalize _) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  rw [abs_zero];exact zero_le_one.trans h3
end PrimeSimplex
end

open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace PrimeSimplex
variable {d m x : ℕ} {δ : ℝ} {A : Fin m → Fin d → ℝ} {c : Fin m → ℝ}

def err (P : (Fin d → ℝ) → Prop) (x : ℕ) (f : ℕ → ℝ) :=
  |score P x f - (∑ n ∈ select P x, f n)/Z x|

lemma Z_pos (hx : 2 ≤ x) : 0 < Z x := by
  have hl := log_pos (by exact_mod_cast hx : (1:ℝ)<x)
  unfold Z
  positivity

lemma err_bound (hd : 0 < δ) (hs : Sym (S δ A c)) :
    ∀ᶠ x : ℕ in atTop, ∀ f : ℕ → ℝ,
      (∀ n ∈ Ioc (x/2) x, |f n| ≤ 2*scale*(x:ℝ)^(δ/8)) →
      err (S δ A c) x f ≤ 1/(x:ℝ)^(δ/8) := by
  have hδ : 0 < δ/8 := by positivity
  filter_upwards [eventually_ge_atTop 4,small_power hδ,
    ((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (8*scale)]
    with x hx hL hz
  intro f hf
  let z := (x:ℝ)^(δ/8)
  change 8*scale ≤ z at hz
  have hz0 : 0 < z := by unfold z; positivity
  have hs0 : 0 < scale := zero_lt_one.trans_le scale_le
  have hlog : 0 < log x := log_pos (by exact_mod_cast (show 1 < x by omega))
  have hz4 : (x:ℝ)^(δ/2) = z^4 := by
    unfold z
    rw [←Real.rpow_mul_natCast (by positivity : 0≤(x:ℝ))]
    congr 1
    push_cast
    ring
  have hx2 : 2 ≤ (x:ℝ)^(δ/2) := by
    rw [hz4]
    have h2 : 2 ≤ z := by linarith [scale_le]
    exact h2.trans (le_self_pow₀ (by linarith) (by decide))
  have hh := diagonal hs hx hd hx2 f (2*scale*z) (by positivity) hf
  have hZ := Z_pos (show 2 ≤ x by omega)
  unfold err score
  rw [←sub_div,abs_div,abs_of_pos hZ]
  apply (div_le_div_of_nonneg_right hh hZ.le).trans
  rw [hz4,Z]
  change 2*x*(2*scale*z)/z^4 / ((x:ℝ)/(2*log x)) ≤ 1/z
  have hl : log x ≤ z := hL.1
  field_simp
  nlinarith only [mul_le_mul hz hl hlog.le hz0.le]

theorem three_errors (hd : 0 < δ) (hs : Sym (S δ A c)) :
    ∀ᶠ x : ℕ in atTop,
      |score (S δ A c) x (fun _ => 1) - ((select (S δ A c) x).card:ℝ)/Z x| ≤ 1/(x:ℝ)^(δ/8) ∧
      err (S δ A c) x (b x) ≤ 1/(x:ℝ)^(δ/8) ∧ err (S δ A c) x (a x) ≤ 1/(x:ℝ)^(δ/8) := by
  filter_upwards [err_bound hd hs,major (by positivity : 0 < δ/8)] with x he hm
  refine ⟨?_, he _ (fun n hn => (hm n hn).2.1),he _ (fun n hn => (hm n hn).1)⟩
  simpa [err] using he (fun _ => 1) (fun n hn => by simpa only [abs_one] using (hm n hn).2.2)

def Result (P : (Fin d → ℝ) → Prop) (μ : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℕ, 2 ≤ x₀ ∧ ∀ x ≥ x₀,
    |((select P x).card:ℝ)/Z x-μ| ≤ ε ∧ |(∑ n ∈ select P x,b x n)/Z x-μ| ≤ ε ∧
      (∑ n ∈ select P x,a x n)/Z x ≤ 4*μ+ε

def OrderedResult (P : (Fin d → ℝ) → Prop) (μ : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop,
    |score P x (fun _ => 1) - μ| ≤ ε ∧ |score P x (b x) - μ| ≤ ε ∧
      score P x (a x) ≤ 4*μ + ε

lemma err_tiny (hd : 0 < δ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, 1/(x:ℝ)^(δ/8) ≤ ε/2 := by
  filter_upwards [eventually_ge_atTop 1,((tendsto_rpow_atTop
      (by positivity : 0 < δ/8)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (2/ε)]
    with x hx ht
  have h : 2/ε ≤ (x:ℝ)^(δ/8) := ht
  rw [div_le_iff₀ he] at h
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem ordered_iff (hd : 0 < δ) (hs : Sym (S δ A c)) (μ : ℝ) :
    Result (S δ A c) μ ↔ OrderedResult (S δ A c) μ := by
  constructor
  · intro h ε he
    obtain ⟨N,_,hN⟩ := h (ε/2) (by positivity)
    filter_upwards [three_errors hd hs,eventually_ge_atTop N,err_tiny hd he]
      with x ⟨h1,h2,h3⟩ hx ht
    obtain ⟨h4,h5,h6⟩ := hN x hx
    unfold err at h2 h3
    rw [abs_le] at h1 h2 h3 h4 h5
    rw [abs_le,abs_le]
    exact ⟨⟨by linarith only [h1,h4,ht],by linarith only [h1,h4,ht]⟩,
      ⟨by linarith only [h2,h5,ht],by linarith only [h2,h5,ht]⟩,by linarith only [h3,h6,ht]⟩
  intro h ε he
  have hh : ∀ᶠ x : ℕ in atTop,
      |((select (S δ A c) x).card:ℝ)/Z x-μ| ≤ ε ∧
      |(∑ n ∈ select (S δ A c) x,b x n)/Z x-μ| ≤ ε ∧
      (∑ n ∈ select (S δ A c) x,a x n)/Z x ≤ 4*μ+ε := by
    filter_upwards [three_errors hd hs,h (ε/2) (by positivity),err_tiny hd he]
      with x ⟨h1,h2,h3⟩ ⟨h4,h5,h6⟩ ht
    unfold err at h2 h3
    rw [abs_le] at h1 h2 h3 h4 h5
    rw [abs_le,abs_le]
    exact ⟨⟨by linarith only [h1,h4,ht],by linarith only [h1,h4,ht]⟩,
      ⟨by linarith only [h2,h5,ht],by linarith only [h2,h5,ht]⟩,by linarith only [h3,h6,ht]⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp hh
  exact ⟨max 2 N,le_max_left _ _,fun x hx => hN x (by omega)⟩

end PrimeSimplex
end

open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace PrimeSimplex
variable {k m x q q₁ q₂ : ℕ} {δ : ℝ} {A : Fin m → Fin (k+1) → ℝ} {c : Fin m → ℝ}

def put (p : Fin k → ℕ) (q : ℕ) : Fin (k+1) → ℕ := Fin.snoc p q
@[simp] lemma put_cast (p : Fin k → ℕ) (q : ℕ) (i : Fin k) :
    put p q i.castSucc = p i := Fin.snoc_castSucc (α:=fun _ => ℕ) q p i
@[simp] lemma put_last (p : Fin k → ℕ) (q : ℕ) : put p q (Fin.last k) = q :=
  Fin.snoc_last (α:=fun _ : Fin (k+1) => ℕ) q p

lemma put_num (p : Fin k → ℕ) (q : ℕ) : num (put p q) = num p * q := by
  rw [num,Fin.prod_univ_castSucc]
  simp [num]

lemma put_primes (p : Fin k → ℕ) (q : ℕ) : primes (put p q) ↔ primes p ∧ q.Prime := by
  unfold primes
  rw [Fin.forall_iff_succAbove (Fin.last k)]
  simp [and_comm]

def segment (P : (Fin (k+1) → ℝ) → Prop) (x : ℕ) (p : Fin k → ℕ) :=
  (Icc 2 x).filter fun q => num p * q ∈ Ioc (x/2) x ∧ P (coords (put p q) (num p * q))

lemma put_ordered {P : (Fin (k+1) → ℝ) → Prop} (p : Fin k → ℕ) (q : ℕ) :
    put p q ∈ ordered P x ↔ primes p ∧ q.Prime ∧ q ∈ segment P x p := by
  rw [mem_ordered,put_primes,put_num,segment,mem_filter,mem_Icc]
  constructor
  · rintro ⟨⟨hp,hq⟩,hm,h⟩
    have hle := Nat.le_mul_of_pos_left q (num_pos hp)
    exact ⟨hp,hq,⟨hq.two_le,hle.trans (mem_Ioc.mp hm).2⟩,hm,h⟩
  rintro ⟨hp,hq,_,hm,h⟩
  exact ⟨⟨hp,hq⟩,hm,h⟩

lemma log_pos_mul {p : Fin k → ℕ} (hp : primes p) (hq : 2 ≤ q) :
    0 < log (num p * q:ℕ) := by
  apply log_pos
  exact_mod_cast (show 1 < num p * q from lt_of_lt_of_le hq (Nat.le_mul_of_pos_left _ (num_pos hp)))

def den (p : Fin k → ℕ) (t : ℝ) := log (num p) + t
lemma plane {p : Fin k → ℕ} (hp : primes p) (hq : 2 ≤ q) :
    S δ A c (coords (put p q) (num p*q)) ↔
    (∀ i, δ*den p (log q) ≤ log (p i)) ∧ δ*den p (log q) ≤ log q ∧
       ∀ j, (∑ i : Fin k, A j i.castSucc * log (p i)) + A j (Fin.last k) * log q ≤
         c j * den p (log q) := by
  have hd := log_pos_mul hp hq
  have he : log (num p * q:ℕ) = den p (log q) := by
    rw [Nat.cast_mul,log_mul (by exact_mod_cast (num_pos hp).ne') (by positivity)]
    rfl
  have hsum : (∑ i, coords (put p q) (num p*q) i) = 1 := by
    unfold coords
    rw [←sum_div,←Real.log_prod (fun i _ => by
      induction i using Fin.lastCases with
      | last => simp only [put_last];positivity
      | cast i => simp only [put_cast];exact_mod_cast (hp i).ne_zero),
      ←Nat.cast_prod,←show num (put p q) = ∏ i, put p q i from rfl,put_num,div_self hd.ne']
  rw [S,and_iff_right hsum,Fin.forall_iff_succAbove (Fin.last k)]
  rw [he] at hd
  simp only [coords,put_last,Fin.succAbove_last_apply,put_cast,le_div_iff₀ hd,←mul_div_assoc,←sum_div,
    div_le_iff₀ hd,he]
  rw [and_assoc,and_left_comm]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  exact forall_congr' fun j => by rw [Fin.sum_univ_castSucc];simp

lemma affine_between {s t u a b c d : ℝ} (hst : s ≤ t) (htu : t ≤ u)
    (hs : a + b*s ≤ c + d*s) (hu : a + b*u ≤ c + d*u) : a + b*t ≤ c + d*t := by
  rcases le_total b d with h|h
  · nlinarith only [hs,mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hst)]
  nlinarith only [hu,mul_le_mul_of_nonneg_right h (sub_nonneg.mpr htu)]

lemma between {p : Fin k → ℕ} (hp : primes p)
    (h₁ : q₁ ∈ segment (S δ A c) x p) (h₂ : q₂ ∈ segment (S δ A c) x p)
    (hl : q₁ ≤ q) (hr : q ≤ q₂) : q ∈ segment (S δ A c) x p := by
  obtain ⟨h₁,hx₁,h₁'⟩ := mem_filter.mp h₁
  obtain ⟨h₂,hx₂,h₂'⟩ := mem_filter.mp h₂
  obtain ⟨hq₁,_⟩ := mem_Icc.mp h₁
  obtain ⟨hq₂,hx'⟩ := mem_Icc.mp h₂
  have hq := hq₁.trans hl
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hq,hr.trans hx'⟩,mem_Ioc.mpr
    ⟨(mem_Ioc.mp hx₁).1.trans_le (Nat.mul_le_mul_left _ hl),
      (Nat.mul_le_mul_left _ hr).trans (mem_Ioc.mp hx₂).2⟩,?_⟩
  obtain ⟨ha,hb,hc⟩ := (plane hp hq₁).mp h₁'
  obtain ⟨ha',hb',hc'⟩ := (plane hp hq₂).mp h₂'
  have hl' := log_le_log (by positivity : (0:ℝ)<q₁) (Nat.cast_le.mpr hl)
  have hr' := log_le_log (by positivity : (0:ℝ)<q) (Nat.cast_le.mpr hr)
  apply (plane hp hq).mpr
  unfold den at *
  refine ⟨fun i => ?_,?_,fun j => ?_⟩
  · have H := affine_between (a:=δ*log (num p)) (b:=δ)
      (c:=log (p i)) (d:=0) hl' hr' (by linarith only [ha i]) (by linarith only [ha' i])
    linarith only [H]
  · have H := affine_between (a:=δ*log (num p)) (b:=δ) (c:=0) (d:=1) hl' hr'
      (by linarith only [hb]) (by linarith only [hb'])
    linarith only [H]
  have H := affine_between (a:=∑ i : Fin k, A j i.castSucc * log (p i)) (b:=A j (Fin.last k))
    (c:=c j * log (num p)) (d:=c j) hl' hr' (by linarith only [hc j]) (by linarith only [hc' j])
  linarith only [H]

end PrimeSimplex
end

open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace PrimeSimplex
variable {k m x q d : ℕ} {P : (Fin (k+1) → ℝ) → Prop}

def endings (P : (Fin (k+1) → ℝ) → Prop) (x : ℕ) (p : Fin k → ℕ) :=
  (segment P x p).filter Nat.Prime
def active (P : (Fin (k+1) → ℝ) → Prop) (x : ℕ) :=
  (rows x k).filter fun p => primes p ∧ (endings P x p).Nonempty
def labels (P : (Fin (k+1) → ℝ) → Prop) (x : ℕ) := (active P x).image num
def β (P : (Fin (k+1) → ℝ) → Prop) (x d : ℕ) : ℝ :=
  (((active P x).filter (fun p => num p=d)).card:ℝ)/k.factorial
def pick (P : (Fin (k+1) → ℝ) → Prop) (x d : ℕ) :=
  if h : d ∈ labels P x then (mem_image.mp h).choose else fun _ : Fin k => 1
def choices (P : (Fin (k+1) → ℝ) → Prop) (x d : ℕ) := endings P x (pick P x d)
def lo (P : (Fin (k+1) → ℝ) → Prop) (x d : ℕ) :=
  if h : (choices P x d).Nonempty then (choices P x d).min' h-1 else 0
def hi (P : (Fin (k+1) → ℝ) → Prop) (x d : ℕ) :=
  if h : (choices P x d).Nonempty then (choices P x d).max' h else 0

lemma classified {p : Fin k → ℕ} : put p q ∈ ordered P x ↔ p ∈ active P x ∧ q ∈ endings P x p := by
  constructor
  · intro h
    obtain ⟨hp,hq,hs⟩ := (put_ordered _ _).mp h
    have hr := (mem_filter.mp h).1
    have hh : p ∈ rows x k := Fintype.mem_piFinset.mpr fun i =>
      by simpa only [put_cast] using Fintype.mem_piFinset.mp hr i.castSucc
    have he : q ∈ endings P x p := mem_filter.mpr ⟨hs,hq⟩
    exact ⟨mem_filter.mpr ⟨hh,hp,q,he⟩,he⟩
  rintro ⟨hp,hq⟩
  exact (put_ordered _ _).mpr ⟨(mem_filter.mp hp).2.1,(mem_filter.mp hq).2,(mem_filter.mp hq).1⟩

lemma decompose (P : (Fin (k+1) → ℝ) → Prop) (x : ℕ) (f : ℕ → ℝ) :
    (∑ p ∈ ordered P x, f (num p)) =
      ∑ p ∈ active P x, ∑ q ∈ endings P x p, f (num p * q) := by
  symm
  rw [sum_sigma']
  apply sum_bij (fun v _ => put v.1 v.2)
  · intro v hv
    exact classified.mpr (mem_sigma.mp hv)
  · rintro ⟨p,q⟩ _ ⟨p',q'⟩ _ h
    change put p q = put p' q' at h
    have h1 : p = p' := funext fun i => by simpa using congrFun h i.castSucc
    have h2 : q = q' := by simpa using congrFun h (Fin.last k)
    rw [h1,h2]
  · intro v hv
    let p := fun i : Fin k => v i.castSucc
    have he : put p (v (Fin.last k)) = v := by
      funext i
      induction i using Fin.lastCases with
      | last => simp
      | cast i => simp [p]
    exact ⟨⟨p,v (Fin.last k)⟩,mem_sigma.mpr (classified.mp (he.symm ▸ hv)),he⟩
  intro v _
  rw [put_num]

lemma pick_spec (hd : d ∈ labels P x) : pick P x d ∈ active P x ∧ num (pick P x d) = d := by
  rw [pick,dite_eq_left hd]
  exact (mem_image.mp hd).choose_spec

lemma choices_ne (hd : d ∈ labels P x) : (choices P x d).Nonempty :=
  (mem_filter.mp (pick_spec hd).1).2.2

lemma same_endings (hs : Sym P) {p p' : Fin k → ℕ}
    (hp : p ∈ active P x) (hp' : p' ∈ active P x) (hn : num p=num p') :
    endings P x p = endings P x p' := by
  ext t
  have go (s r : Fin k → ℕ) (hm : num s = num r)
      (hs' : s ∈ active P x) (hr' : r ∈ active P x) (ht : t ∈ endings P x s) :
      t ∈ endings P x r := by
    have h := classified.mpr ⟨hs',ht⟩
    obtain ⟨hp₀,hx₀,h₀⟩ := mem_ordered.mp h
    have hp₁ : primes (put r t) :=
      (put_primes _ _).mpr ⟨(mem_filter.mp hr').2.1,(mem_filter.mp ht).2⟩
    have he : num (put r t) = num (put s t) := by rw [put_num,put_num,hm]
    obtain ⟨e,he'⟩ := perm_of_num hp₀ hp₁ he
    refine (classified.mp (mem_ordered.mpr ⟨hp₁,he.symm ▸ hx₀,?_⟩)).2
    rw [he,←he']
    exact (hs _ e).mp h₀
  exact ⟨go p p' hn hp hp',go p' p hn.symm hp' hp⟩

lemma β_bounds (hd : d ∈ labels P x) : 0 < β P x d ∧ β P x d ≤ 1 := by
  obtain ⟨p,hp,he⟩ := mem_image.mp hd
  let F := (active P x).filter fun p => num p = d
  have h₁ : 0 < F.card := card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,he⟩⟩
  let g := fun e : Equiv.Perm (Fin k) => p ∘ e
  have h₂ : F ⊆ univ.image g := by
    intro q hq
    obtain ⟨ha,hb⟩ := mem_filter.mp hq
    obtain ⟨e,he'⟩ := perm_of_num (mem_filter.mp hp).2.1 (mem_filter.mp ha).2.1 (hb.trans he.symm)
    exact mem_image.mpr ⟨e,mem_univ _,he'⟩
  have hc : F.card ≤ k.factorial := ((card_le_card h₂).trans card_image_le).trans_eq
    (by simp [Fintype.card_perm])
  have h₃ : (0:ℝ)<k.factorial := by exact_mod_cast k.factorial_pos
  change 0 < (F.card:ℝ)/k.factorial ∧ (F.card:ℝ)/k.factorial ≤ 1
  exact ⟨by positivity,div_le_one_of_le₀ (by exact_mod_cast hc) h₃.le⟩

lemma grouped (hs : Sym P) (x : ℕ) (f : ℕ → ℝ) :
    (∑ p ∈ ordered P x, f (num p)) =
      (k.factorial:ℝ)*∑ d ∈ labels P x, β P x d * ∑ q ∈ choices P x d, f (d*q) := by
  rw [decompose,←sum_fiberwise_of_maps_to (g:=num) (t:=labels P x)
    (fun p hp => mem_image_of_mem _ hp),mul_sum]
  refine sum_congr rfl fun d hd => ?_
  let F := (active P x).filter (fun p => num p=d)
  calc
    _ = ∑ _p ∈ F, ∑ q ∈ choices P x d, f (d*q) := by
      refine sum_congr rfl fun p hp => ?_
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      rw [choices,he,same_endings hs hp (pick_spec hd).1 (he.trans (pick_spec hd).2.symm)]
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,β,←mul_assoc,mul_div_cancel₀ _ (by exact_mod_cast k.factorial_ne_zero)]

end PrimeSimplex
end

open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace PrimeSimplex
variable {k m x q d : ℕ} {δ : ℝ} {A : Fin m → Fin (k+1) → ℝ} {c : Fin m → ℝ}
variable {P : (Fin (k+1) → ℝ) → Prop}

lemma chosen (hd : d ∈ labels P x) (hq : q ∈ choices P x d) :
    put (pick P x d) q ∈ ordered P x := classified.mpr ⟨(pick_spec hd).1,hq⟩

lemma chosen_size (hd : d ∈ labels P x) (hq : q ∈ choices P x d) :
    2 ≤ q ∧ x/2 < d*q ∧ d*q ≤ x := by
  have hv := (mem_ordered.mp (chosen hd hq)).2.1
  rw [put_num,(pick_spec hd).2] at hv
  exact ⟨(mem_filter.mp hq).2.two_le,mem_Ioc.mp hv⟩

lemma bounds (hd : d ∈ labels P x) :
    1 ≤ lo P x d ∧ lo P x d < hi P x d ∧ lo P x d + 1 ∈ choices P x d ∧ hi P x d ∈ choices P x d := by
  have he := choices_ne hd
  have hl := min'_mem _ he
  have hu := max'_mem _ he
  have h := (chosen_size hd hl).1
  rw [lo,hi,dite_eq_left he,dite_eq_left he]
  have hm := min'_le _ _ hu
  exact ⟨by omega,by omega,by rwa [Nat.sub_add_cancel (by omega)],hu⟩

lemma span (hd : d ∈ labels (S δ A c) x) :
    choices (S δ A c) x d =
      (Ioc (lo (S δ A c) x d) (hi (S δ A c) x d)).filter Nat.Prime := by
  let P := S δ A c
  let p := pick P x d
  have hp : primes p := (mem_filter.mp (pick_spec hd).1).2.1
  have he : (choices P x d).Nonempty := choices_ne hd
  ext q
  constructor
  · intro hq
    have hl := min'_le _ _ hq
    have hu := le_max' _ _ hq
    have hmin := (chosen_size hd (min'_mem _ he)).1
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,?_⟩,(mem_filter.mp hq).2⟩
    · rw [lo,dite_eq_left he]
      change (choices P x d).min' he-1 < q
      have h' : (choices P x d).min' he ≤ q := hl
      omega
    rwa [hi,dite_eq_left he]
  intro hq
  obtain ⟨hlo,hpr⟩ := mem_filter.mp hq
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hlo
  obtain ⟨_,_,h1,h2⟩ := bounds hd
  exact mem_filter.mpr ⟨between hp (mem_filter.mp h1).1 (mem_filter.mp h2).1 hl hu,hpr⟩

lemma power_bounds (hk : 1 ≤ k) (hδ : 0 < δ) (hx : 4 ≤ x)
    (hd : d ∈ labels (S δ A c) x) (hq : q ∈ choices (S δ A c) x d) :
    (x:ℝ)^(δ/2) < d ∧ (x:ℝ)^(δ/2) < q ∧ (d:ℝ) ≤ (x:ℝ)^(1-δ/2) ∧ (q:ℝ) ≤ (x:ℝ)^(1-δ/2) := by
  let p := pick (S δ A c) x d
  have hp : primes p := (mem_filter.mp (pick_spec hd).1).2.1
  have he : num p = d := (pick_spec hd).2
  have hs := size_coord hx hδ (chosen hd hq)
  have h1 := hs (Fin.last k)
  rw [put_last] at h1
  let i : Fin k := ⟨0,hk⟩
  have h2 : (x:ℝ)^(δ/2) < d := by
    apply (hs i.castSucc).trans_le
    rw [put_cast]
    exact_mod_cast (Nat.le_of_dvd (num_pos hp) (dvd_prod_of_mem p (mem_univ i))).trans_eq he
  have heq : (x:ℝ)^(1-δ/2) = x/(x:ℝ)^(δ/2) := by
    rw [Real.rpow_sub (by positivity : (0:ℝ)<x),Real.rpow_one]
  have ht : (d:ℝ)*q ≤ x := by exact_mod_cast (chosen_size hd hq).2.2
  rw [heq]
  exact ⟨h2,h1,(le_div_iff₀ (by positivity)).mpr
    ((mul_le_mul_of_nonneg_left h1.le (by positivity)).trans ht),
    (le_div_iff₀ (by positivity)).mpr ((mul_le_mul_of_nonneg_left h2.le (by positivity)).trans
      ((mul_comm _ _).le.trans ht))⟩

lemma windows (hk : 1 ≤ k) (hδ : 0 < δ) (hx : 4 ≤ x)
    (hd : d ∈ labels (S δ A c) x) :
    let l := lo (S δ A c) x d
    let r := hi (S δ A c) x d
    let z := (x:ℝ)^(δ/2)
    1 ≤ l ∧ l < r ∧ z < d ∧ z < (l:ℝ) + 1 ∧
      (d:ℝ) ≤ (x:ℝ)^(1-δ/2) ∧ (r:ℝ) ≤ (x:ℝ)^(1-δ/2) ∧ x/2 < d*(l+1) ∧ d*r ≤ x := by
  obtain ⟨hl,hr,h1,h2⟩ := bounds hd
  obtain ⟨hd',hl',hh,_⟩ := power_bounds hk hδ hx hd h1
  exact ⟨hl,hr,hd',by simpa using hl',hh,(power_bounds hk hδ hx hd h2).2.2.2,
    (chosen_size hd h1).2.1,(chosen_size hd h2).2.2⟩

def slice (P : (Fin (k+1) → ℝ) → Prop) (x : ℕ) (f : ℕ → ℝ) :=
  (∑ d ∈ labels P x, β P x d *
    ∑ q ∈ (Ioc (lo P x d) (hi P x d)).filter Nat.Prime, f (d*q)) / (((k+1:ℕ):ℝ)*Z x)

lemma exact_slice (hs : Sym (S δ A c)) (x : ℕ) (f : ℕ → ℝ) :
    score (S δ A c) x f = slice (S δ A c) x f := by
  unfold score slice
  rw [grouped hs,Nat.factorial_succ,Nat.cast_mul]
  have hf : (k.factorial:ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  rw [mul_comm ((k+1:ℕ):ℝ) (k.factorial:ℝ),mul_div_mul_left _ _ hf,div_div]
  refine congrArg (fun r : ℝ => r / (((k+1:ℕ):ℝ)*Z x)) ?_
  apply sum_congr rfl
  intro d hd
  rw [span hd]

end PrimeSimplex
end

open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace PrimeSimplex
variable {k m : ℕ} {δ : ℝ} {A : Fin m → Fin (k+1) → ℝ} {c : Fin m → ℝ}

def Statement : Prop := (
by
  classical
  exact ∀ (k m : ℕ) (δ : ℝ) (A : Fin m → Fin (k+1) → ℝ) (c : Fin m → ℝ),
    1 ≤ k → 0 < δ →
    let S₀ := fun v : Fin (k+1) → ℝ =>
      (∀ i, δ ≤ v i) ∧ (∑ i, v i) = 1 ∧ ∀ j, (∑ i, A j i * v i) ≤ c j
    (∀ (v : Fin (k+1) → ℝ) (σ : Equiv.Perm (Fin (k+1))),
      S₀ v ↔ S₀ (fun i => v (σ i))) →
    let lift := fun (w : Fin k → ℝ) (i : Fin (k+1)) =>
      if h : i.val < k then w ⟨i.val,h⟩ else 1-∑ j : Fin k, w j
    let G : Set (Fin k → ℝ) := {w | S₀ (lift w)}
    let μ := (∫ w in G, (∏ i : Fin (k+1), lift w i)⁻¹) / (Nat.factorial (k+1) : ℝ)
    ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℕ, 2 ≤ x₀ ∧ ∀ x ≥ x₀,
      let N := 2*x
      let L := Real.log (x : ℝ)
      let S := 2 * (∏' l : ℕ, if l.Prime ∧ 2 < l then
        1 - 1 / ((l : ℝ)-1)^2 else 1) *
        ∏ l ∈ N.primeFactors.filter (fun l => 2 < l), ((l : ℝ)-1)/((l : ℝ)-2)
      let a := fun n : ℕ => if (N-n).Prime then Real.log (N-n : ℕ) / S else 0
      let y := Real.exp (Real.rpow L (1/10))
      let Y := (Finset.range (Nat.ceil y)).filter Nat.Prime
      let C₀ := ∏ l ∈ Y, (1-1/(l : ℝ))⁻¹
      let b := fun n : ℕ => if ∀ l ∈ Y, ¬ l ∣ N-n then C₀/S else 0
      let I := (Finset.Ioc (x/2) x).filter (fun n =>
        Squarefree n ∧ ∃ p : Fin (k+1) → ℕ, Function.Injective p ∧
          (∏ i, p i)=n ∧ (∀ i, (p i).Prime) ∧
          S₀ (fun i => Real.log (p i : ℝ) / Real.log (n : ℝ)))
      let Z := (x : ℝ)/(2*L)
      |(I.card : ℝ)/Z-μ| ≤ ε ∧ |(∑ n ∈ I, b n)/Z-μ| ≤ ε ∧
        (∑ n ∈ I, a n)/Z ≤ 4*μ+ε)

def Solution : Prop :=
  ∀ (k m : ℕ) (δ : ℝ) (A : Fin m → Fin (k+1) → ℝ) (c : Fin m → ℝ),
    1 ≤ k → 0 < δ → Sym (S δ A c) → Result (S δ A c) (mass (S δ A c))

def InteriorSlices : Prop :=
  ∀ (k m : ℕ) (δ : ℝ) (A : Fin m → Fin (k+1) → ℝ) (c : Fin m → ℝ),
    1 ≤ k → 0 < δ → Sym (S δ A c) →
    let P := S δ A c
    let μ := mass P
    0 < μ → ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop,
      |slice P x (fun _ => 1) - μ| ≤ ε ∧ |slice P x (b x) - μ| ≤ ε ∧
        slice P x (a x) ≤ 4*μ + ε

lemma frozen : Statement ↔ Solution := by rfl

lemma zero (hk : 1 ≤ k) (hd : 0 < δ) (hs : Sym (S δ A c)) (h : mass (S δ A c) = 0) :
    Result (S δ A c) (mass (S δ A c)) := zero_mass k m δ A c hk hd hs h

theorem slice_err (hd : 0 < δ) (hs : Sym (S δ A c)) :
    let P := S δ A c
    ∀ᶠ x : ℕ in atTop,
      |slice P x (fun _ => 1) - ((select P x).card:ℝ)/Z x| ≤ 1/(x:ℝ)^(δ/8) ∧
      |slice P x (b x) - (∑ n ∈ select P x,b x n)/Z x| ≤ 1/(x:ℝ)^(δ/8) ∧
      |slice P x (a x) - (∑ n ∈ select P x,a x n)/Z x| ≤ 1/(x:ℝ)^(δ/8) := by
  simpa only [err,exact_slice hs] using three_errors hd hs

theorem exact_reduction : Statement ↔ InteriorSlices := by
  rw [frozen]
  constructor
  · intro h k m δ A c hk hd hs P μ _ ε he
    have hh := (ordered_iff hd hs _).mp (h k m δ A c hk hd hs) ε he
    simpa only [exact_slice hs] using hh
  intro h k m δ A c hk hd hs
  have hm : 0 ≤ mass (S δ A c) := by
    apply le_trans _ (volume_bound hd)
    positivity
  rcases hm.eq_or_lt with hz|hp
  · exact zero hk hd hs hz.symm
  apply (ordered_iff hd hs _).mpr
  intro ε he
  simpa only [exact_slice hs] using h k m δ A c hk hd hs hp ε he
end PrimeSimplex
end

open Finset Filter Real MeasureTheory
open scoped Classical Topology
noncomputable section
namespace PrimeSimplex

def primeLog (p : ℕ) := if p.Prime then log p else 0
def H (n : ℕ) := ∑ p ∈ range (n+1), (p:ℝ)⁻¹ * primeLog p

lemma theta_eq (x : ℝ) : Chebyshev.theta x = ∑ p ∈ Icc 0 ⌊x⌋₊, primeLog p := by
  rw [Chebyshev.theta_eq_sum_Icc,sum_filter]
  rfl

lemma abel {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    H ⌊b⌋₊ - H ⌊a⌋₊ = Chebyshev.theta b / b - Chebyshev.theta a / a +
      ∫ t in Set.Ioc a b, Chebyshev.theta t / t * t⁻¹ := by
  have hder : IntegrableOn (deriv fun t : ℝ => t⁻¹) (Set.Icc a b) := by
    rw [deriv_inv']
    exact ContinuousOn.integrableOn_Icc fun z hz => ContinuousAt.continuousWithinAt (by
      have h : z ≠ 0 := (ha.trans_le hz.1).ne'
      have h' := pow_ne_zero 2 h
      fun_prop)
  have h := sum_mul_eq_sub_sub_integral_mul primeLog (f:=fun t : ℝ => t⁻¹) ha.le hab
    (fun z hz => by
      have h : z ≠ 0 := (ha.trans_le hz.1).ne'
      fun_prop) hder
  unfold H
  rw [←sum_Ico_eq_sub _ (Nat.succ_le_succ (Nat.floor_le_floor hab)),Nat.succ_eq_add_one,Nat.succ_eq_add_one,Ico_add_one_add_one_eq_Ioc,h]
  simp_rw [←theta_eq,deriv_inv,neg_mul,integral_neg,sub_neg_eq_add,div_eq_mul_inv]
  congr 1
  · ring
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t _
  ring

lemma theta_integrable {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t => Chebyshev.theta t / t * t⁻¹) (Set.Ioc a b) := by
  have hi : IntegrableOn (fun t : ℝ => t⁻¹ * t⁻¹) (Set.Icc a b) :=
    ContinuousOn.integrableOn_Icc fun z hz => ContinuousAt.continuousWithinAt (by
      have h : z ≠ 0 := (ha.trans_le hz.1).ne'
      fun_prop)
  have h := integrableOn_mul_sum_Icc primeLog (m:=0) ha.le hi
  simp_rw [←theta_eq] at h
  exact (h.mono_set Set.Ioc_subset_Icc_self).congr_fun (fun z _ => by ring) measurableSet_Ioc

theorem mertens_bounds {L U : ℝ} (hl : L < 1) (hu : 1 < U) :
    ∃ C D : ℝ, ∀ᶠ x : ℝ in atTop, L * log x + C ≤ H ⌊x⌋₊ ∧ H ⌊x⌋₊ ≤ U * log x + D := by
  have hh := Chebyshev.tendsto_theta_div_atTop
  obtain ⟨a,ha⟩ := eventually_atTop.1 ((eventually_gt_atTop (0:ℝ)).and
    ((hh.eventually (lt_mem_nhds hl)).and (hh.eventually (gt_mem_nhds hu))))
  have ha0 := (ha a le_rfl).1
  refine ⟨H ⌊a⌋₊ + L - Chebyshev.theta a / a - L*log a,
    H ⌊a⌋₊ + U - Chebyshev.theta a / a - U*log a,?_⟩
  filter_upwards [eventually_ge_atTop a] with b hb
  have hi (r : ℝ) : IntegrableOn (fun t => r * t⁻¹) (Set.Ioc a b) := by
    refine IntegrableOn.mono_set (t:=Set.Icc a b) ?_ Set.Ioc_subset_Icc_self
    exact ContinuousOn.integrableOn_Icc fun z hz => ContinuousAt.continuousWithinAt (by
      have h : z ≠ 0 := (ha0.trans_le hz.1).ne'
      fun_prop)
  have hb0 := ha0.trans_le hb
  have h1 := setIntegral_mono_on (hi L) (theta_integrable ha0) measurableSet_Ioc
    (fun t ht => mul_le_mul_of_nonneg_right (ha t ht.1.le).2.1.le (inv_nonneg.mpr (ha0.trans ht.1).le))
  have h2 := setIntegral_mono_on (theta_integrable ha0) (hi U) measurableSet_Ioc
    (fun t ht => mul_le_mul_of_nonneg_right (ha t ht.1.le).2.2.le (inv_nonneg.mpr (ha0.trans ht.1).le))
  rw [integral_const_mul,←intervalIntegral.integral_of_le (f:=fun x => x⁻¹) hb,integral_inv_of_pos ha0 hb0,
    log_div hb0.ne' ha0.ne'] at h1 h2
  obtain ⟨h3,h4⟩ := (ha b hb).2
  constructor <;> linarith [abel ha0 hb]

theorem mertens : Tendsto (fun x : ℝ => H ⌊x⌋₊ / log x) atTop (𝓝 1) := by
  have ht (C : ℝ) : Tendsto (fun x => C / log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_atTop
  refine tendsto_order.2 ⟨fun l hl => ?_,fun u hu => ?_⟩
  · obtain ⟨m,hm,hml⟩ := exists_between hl
    obtain ⟨C,D,h⟩ := mertens_bounds hml (show (1:ℝ)<2 by norm_num)
    filter_upwards [h,eventually_gt_atTop 1,(ht C).eventually
      (lt_mem_nhds (sub_neg.mpr hm))] with x hx hx' hC
    have hlog := log_pos hx'
    apply lt_of_lt_of_le _ (div_le_div_of_nonneg_right hx.1 hlog.le)
    rw [add_div,mul_div_cancel_right₀ _ hlog.ne']
    linarith
  obtain ⟨m,hmu,hm⟩ := exists_between hu
  obtain ⟨C,D,h⟩ := mertens_bounds zero_lt_one hmu
  filter_upwards [h,eventually_gt_atTop 1,(ht D).eventually
    (gt_mem_nhds (sub_pos.mpr hm))] with x hx hx' hD
  have hlog := log_pos hx'
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right hx.2 hlog.le)
  rw [add_div,mul_div_cancel_right₀ _ hlog.ne']
  linarith

theorem H_ratio : Tendsto (fun x : ℕ => H x / log x) atTop (𝓝 1) := by
  simpa [Function.comp_def] using mertens.comp (tendsto_natCast_atTop_atTop (R:=ℝ))

theorem H_cdf {u : ℝ} (hu : 0 < u) :
    Tendsto (fun x : ℕ => H ⌊(x:ℝ)^u⌋₊ / H x) atTop (𝓝 u) := by
  have h := (mertens.comp ((tendsto_rpow_atTop hu).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ)))).div H_ratio one_ne_zero
  have hv := h.mul_const u
  rw [div_one,one_mul] at hv
  apply hv.congr'
  filter_upwards [eventually_ge_atTop 2] with x hx
  have hl := log_pos (by exact_mod_cast hx : (1:ℝ)<x)
  change H ⌊(x:ℝ)^u⌋₊ / log ((x:ℝ)^u) / (H x / log x) * u = _
  rw [log_rpow (by positivity : (0:ℝ)<x),div_div_eq_mul_div]
  field_simp

end PrimeSimplex
end

open Finset Filter Real MeasureTheory
open scoped Classical Topology
noncomputable section
namespace PrimeSimplex
variable {x p : ℕ} {u : ℝ}

lemma H_zero : H 0 = 0 := by simp [H]
lemma H_mono : Monotone H := by
  apply monotone_nat_of_le_succ
  intro n
  rw [H,H,sum_range_succ _ (n+1)]
  apply le_add_of_nonneg_right
  apply mul_nonneg (by positivity : (0:ℝ) ≤ ((n+1:ℕ):ℝ)⁻¹)
  unfold primeLog
  split_ifs
  · exact log_nonneg (by exact_mod_cast (show (1:ℕ) ≤ n+1 by omega))
  exact le_rfl

lemma H_pos (hx : 2 ≤ x) : 0 < H x := by
  apply lt_of_lt_of_le _ (H_mono hx)
  have h : 0 < log 2 := log_pos (by norm_num)
  norm_num [H,primeLog,Nat.prime_two,sum_range_succ]
  positivity

lemma H_step (hp : 1 ≤ p) : H p - H (p-1) = (p:ℝ)⁻¹ * primeLog p := by
  rw [H,H,sum_range_succ,Nat.sub_add_cancel hp,add_sub_cancel_left]

def quant (x : ℕ) (u : ℝ) :=
  if h : ∃ n : ℕ, u ≤ H n / H x then Nat.find h else 0

def bin (x p : ℕ) := Set.Ioc (H (p-1)/H x) (H p/H x)

lemma quant_spec (hx : 2 ≤ x) (hu : u ∈ Set.Ioc (0:ℝ) 1) :
    (quant x u).Prime ∧ quant x u ≤ x ∧ u ∈ bin x (quant x u) := by
  have hx' := H_pos hx
  have hx1 : u ≤ H x / H x := by rw [div_self hx'.ne'];exact hu.2
  have he : ∃ n : ℕ, u ≤ H n / H x := ⟨x,hx1⟩
  rw [quant,dite_eq_left he]
  have ht : u ≤ H (Nat.find he) / H x := Nat.find_spec he
  have hp : 1 ≤ Nat.find he := by
    by_contra! hh
    rw [show Nat.find he=0 by omega,H_zero,zero_div] at ht
    exact hu.1.not_ge ht
  have hl : H (Nat.find he-1)/H x < u := not_le.mp (Nat.find_min he (by omega))
  refine ⟨?_,Nat.find_min' he hx1,hl,ht⟩
  have hn := (div_lt_div_iff_of_pos_right hx').mp (hl.trans_le ht)
  have h := sub_pos.mpr hn
  rw [H_step hp,primeLog] at h
  by_contra hh
  simp [hh] at h

lemma unique_bin (hx : 2 ≤ x) {p q : ℕ} (hp : u ∈ bin x p) (hq : u ∈ bin x q) : p=q := by
  have hh {i j : ℕ} (hi : u ∈ bin x i) (hj : u ∈ bin x j) : j ≤ i := by
    by_contra! he
    exact (hj.1.trans_le hi.2).not_ge
      (div_le_div_of_nonneg_right (H_mono (by omega)) (H_pos hx).le)
  exact le_antisymm (hh hq hp) (hh hp hq)

theorem quant_limit (hu : u ∈ Set.Ioc (0:ℝ) 1) :
    Tendsto (fun x : ℕ => log (quant x u) / log x) atTop (𝓝 u) := by
  refine tendsto_order.2 ⟨fun l hl => ?_,fun v hv => ?_⟩
  · obtain ⟨t,ht,htu⟩ := exists_between (max_lt hl hu.1)
    filter_upwards [eventually_ge_atTop 2,(H_cdf (lt_of_le_of_lt (le_max_right _ _) ht)).eventually
      (gt_mem_nhds htu)] with x hx hh
    obtain ⟨hp,_,hbin⟩ := quant_spec hx hu
    have hl' : ⌊(x:ℝ)^t⌋₊ < quant x u := by
      by_contra! he
      exact hh.not_ge (hbin.2.trans (div_le_div_of_nonneg_right (H_mono he) (H_pos hx).le))
    have hlog := log_lt_log (by positivity) ((Nat.floor_lt (by positivity)).mp hl')
    rw [log_rpow (by positivity)] at hlog
    exact (lt_of_le_of_lt (le_max_left _ _) ht).trans
      ((lt_div_iff₀ (log_pos (by exact_mod_cast hx : (1:ℝ)<x))).mpr hlog)
  obtain ⟨t,htu,ht⟩ := exists_between hv
  filter_upwards [eventually_ge_atTop 2,(H_cdf (hu.1.trans htu)).eventually
    (lt_mem_nhds htu)] with x hx hh
  obtain ⟨hp,_,hbin⟩ := quant_spec hx hu
  have hl' : quant x u ≤ ⌊(x:ℝ)^t⌋₊ := by
    by_contra! he
    exact hh.not_ge ((div_le_div_of_nonneg_right (H_mono (by omega :
      ⌊(x:ℝ)^t⌋₊ ≤ quant x u-1)) (H_pos hx).le).trans hbin.1.le)
  have hlog := log_le_log (by exact_mod_cast hp.pos) ((Nat.le_floor_iff (by positivity)).mp hl')
  rw [log_rpow (by positivity)] at hlog
  exact ((div_le_iff₀ (log_pos (by exact_mod_cast hx : (1:ℝ)<x))).mpr hlog).trans_lt ht
end PrimeSimplex
end

open Finset Filter Real MeasureTheory
open scoped Classical Topology
noncomputable section
namespace PrimeSimplex
variable {k x : ℕ} {p : Fin k → ℕ} {u : Fin k → ℝ} {P : (Fin (k+1) → ℝ) → Prop}

def cube (k : ℕ) := Set.univ.pi fun _ : Fin k => Set.Ioc (0:ℝ) 1
def box (x : ℕ) (p : Fin k → ℕ) := Set.univ.pi fun i => bin x (p i)
def vector (x : ℕ) (u : Fin k → ℝ) := fun i => quant x (u i)
def jac (x : ℕ) (p : Fin k → ℕ) := ∏ i, log (p i) / H x
def dataValue (P : (Fin (k+1) → ℝ) → Prop) (x : ℕ) (p : Fin k → ℕ) :=
  ((endings P x p).card:ℝ) / Z x * num p / jac x p
def dataMap (P : (Fin (k+1) → ℝ) → Prop) (x : ℕ) (u : Fin k → ℝ) :=
  ∑ p ∈ active P x, (box x p).indicator (fun _ => dataValue P x p) u

lemma meas_cube : MeasurableSet (cube k) := (measurableSet_pi (Set.to_countable _)).mpr
  (Or.inl (fun _ _ => measurableSet_Ioc))
lemma meas_box : MeasurableSet (box x p) := (measurableSet_pi (Set.to_countable _)).mpr
  (Or.inl (fun _ _ => measurableSet_Ioc))

lemma in_cube (hx : 2 ≤ x) (hp : p ∈ active P x) : box x p ⊆ cube k := by
  refine Set.pi_mono fun i _ => Set.Ioc_subset_Ioc ?_ ?_
  · have h : 0 ≤ H (p i - 1) := H_zero ▸ H_mono (Nat.zero_le _)
    exact div_nonneg h (H_pos hx).le
  have hi := (mem_Icc.mp (Fintype.mem_piFinset.mp (mem_filter.mp hp).1 i)).2
  exact div_le_one_of_le₀ (H_mono hi) (H_pos hx).le

lemma jac_pos (hx : 2 ≤ x) (hp : primes p) : 0 < jac x p :=
  prod_pos fun i _ => div_pos (log_pos (by exact_mod_cast (hp i).one_lt)) (H_pos hx)

lemma box_vol (hx : 2 ≤ x) (hp : primes p) :
    volume.real (box x p) = jac x p / num p := by
  rw [Measure.real_def,box,volume_pi_pi,ENNReal.toReal_prod,jac,num,Nat.cast_prod,←prod_div_distrib]
  apply prod_congr rfl
  intro i _
  rw [bin,volume_Ioc,←sub_div,ENNReal.toReal_ofReal (div_nonneg
    (sub_nonneg.mpr (H_mono (Nat.sub_le _ _))) (H_pos hx).le),H_step (hp i).one_le,
    primeLog,ite_eq_left (hp i)]
  ring

lemma vector_spec (hx : 2 ≤ x) (hu : u ∈ cube k) :
    primes (vector x u) ∧ vector x u ∈ rows x k ∧ u ∈ box x (vector x u) := by
  have hh := fun i => quant_spec hx (Set.mem_univ_pi.mp hu i)
  exact ⟨fun i => (hh i).1,Fintype.mem_piFinset.mpr (fun i => mem_Icc.mpr
    ⟨(hh i).1.one_le,(hh i).2.1⟩), Set.mem_univ_pi.mpr fun i => (hh i).2.2⟩

lemma data_value (P : (Fin (k+1) → ℝ) → Prop) (hx : 2 ≤ x) (hu : u ∈ cube k) :
    dataMap P x u = dataValue P x (vector x u) := by
  obtain ⟨hp,hr,hb⟩ := vector_spec hx hu
  unfold dataMap
  rw [sum_eq_single (vector x u)]
  · exact Set.indicator_of_mem hb _
  · intro p _ hn
    apply Set.indicator_of_notMem
    intro hh
    apply hn
    exact funext fun i => unique_bin hx (Set.mem_univ_pi.mp hh i) (Set.mem_univ_pi.mp hb i)
  intro hn
  rw [active,mem_filter,not_and] at hn
  have he := not_nonempty_iff_eq_empty.mp (fun h => hn hr ⟨hp,h⟩)
  rw [Set.indicator_of_mem hb,dataValue,he]
  simp

lemma data_outside (P : (Fin (k+1) → ℝ) → Prop) (hx : 2 ≤ x) (hu : u ∉ cube k) :
    dataMap P x u = 0 := by
  exact sum_eq_zero fun _ hp => Set.indicator_of_notMem (fun h => hu (in_cube hx hp h)) _

lemma meas_data (P : (Fin (k+1) → ℝ) → Prop) (x : ℕ) : Measurable (dataMap P x) := by
  unfold dataMap
  exact Finset.measurable_fun_sum _ fun p _ => measurable_const.indicator meas_box

lemma cube_finite : volume (cube k) ≠ ⊤ := by
  simp [cube,volume_pi_pi,volume_Ioc]

theorem data_integral (P : (Fin (k+1) → ℝ) → Prop) (hx : 2 ≤ x) :
    (∫ u, dataMap P x u) / ((k+1).factorial:ℝ) = score P x (fun _ => 1) := by
  have fi (p : Fin k → ℕ) (hp : p ∈ active P x) :
      Integrable ((box x p).indicator (fun _ => dataValue P x p)) volume :=
    (integrableOn_const (ne_top_of_le_ne_top cube_finite
      (measure_mono (in_cube hx hp)))).integrable_indicator meas_box
  unfold dataMap score
  rw [integral_finsetSum _ fi,decompose P x (fun _ => 1),div_right_comm]
  congr 1
  rw [sum_div]
  apply sum_congr rfl
  intro p hp
  have h := (mem_filter.mp hp).2.1
  have hn : 0 < (num p:ℝ) := by exact_mod_cast num_pos h
  have hj := jac_pos hx h
  rw [integral_indicator meas_box,setIntegral_const,smul_eq_mul,box_vol hx h,dataValue,
    sum_const,nsmul_eq_mul,mul_one]
  field_simp

end PrimeSimplex
end

open Finset Filter Real MeasureTheory Asymptotics
open scoped Classical Topology
noncomputable section
namespace PrimeSimplex
variable {k x d q : ℕ} {p : Fin k → ℕ} {P : (Fin (k+1) → ℝ) → Prop}

def piCount (t : ℝ) := (⌊t⌋₊.primeCounting:ℝ)
def whole (t : ℝ) := ⌊t⌋₊.primesLE \ ⌊t/2⌋₊.primesLE
def dyadic (t : ℝ) := (piCount t - piCount (t/2)) * 2 * log t / t
def endScale (x : ℕ) (p : Fin k → ℕ) := (x:ℝ) / num p

lemma piLimit : Tendsto (fun t => piCount t * log t / t) atTop (𝓝 1) := by
  have h := Nat.isEquivalent_primeCounting
  rw [isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
    exact div_ne_zero (by linarith) (log_pos ht).ne')] at h
  exact h.congr (fun _ => div_div_eq_mul_div _ _ _)

lemma logConst (c : ℝ) : Tendsto (fun t => c / log t) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_log_atTop

lemma logHalf : Tendsto (fun t : ℝ => log (t/2) / log t) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x:=(1:ℝ))).sub (logConst (log 2))
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
  rw [log_div (by linarith) (by norm_num),sub_div,div_self (log_pos ht).ne']

lemma dyadicLimit : Tendsto dyadic atTop (𝓝 1) := by
  have h := ((piLimit.mul_const 2).sub
    ((piLimit.comp (tendsto_id.atTop_div_const (by norm_num : (0:ℝ)<2))).div logHalf one_ne_zero))
  norm_num at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (2:ℝ)] with t ht
  have hh := log_pos (show 1 < t/2 by linarith)
  have h0 : 0<t := by linarith
  simp only [dyadic]
  field_simp

lemma whole_card {t : ℝ} (ht : 0 ≤ t) : ((whole t).card:ℝ) = piCount t - piCount (t/2) := by
  have h := Nat.primesLE_mono (Nat.floor_le_floor (show t/2 ≤ t by linarith))
  rw [whole,card_sdiff_of_subset h,Nat.cast_sub (card_le_card h)]
  simp only [Nat.primesLE_card_eq_primeCounting,piCount]

lemma inWhole (x : ℕ) (hd : 0 < d) :
    q ∈ whole ((x:ℝ)/d) ↔ q.Prime ∧ d*q ∈ Ioc (x/2) x := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [whole,Finset.mem_sdiff,Nat.mem_primesLE,Nat.mem_primesLE,
    Nat.le_floor_iff (by positivity),Nat.le_floor_iff (by positivity),
    le_div_iff₀ hd',le_div_iff₀ (by norm_num : (0:ℝ)<2),le_div_iff₀ hd',
    mul_comm (q:ℝ) (d:ℝ),show (q:ℝ)*2*d=2*(d*q:ℕ) by push_cast;ring,mem_Ioc]
  norm_cast
  constructor
  · rintro ⟨⟨hi,hq⟩,hh⟩
    have hn : ¬2*(d*q) ≤ x := fun h => hh ⟨h,hq⟩
    exact ⟨hq,by omega,hi⟩
  rintro ⟨hq,hl,hi⟩
  exact ⟨⟨hi,hq⟩,fun h => by have := h.1;omega⟩

lemma mem_endings (hp : primes p) :
    q ∈ endings P x p ↔ q ∈ whole (endScale x p) ∧ P (coords (put p q) (num p*q)) := by
  rw [endScale,inWhole _ (num_pos hp),endings,mem_filter,segment,mem_filter,mem_Icc]
  constructor
  · rintro ⟨⟨_,hs,ht⟩,hq⟩
    exact ⟨⟨hq,hs⟩,ht⟩
  rintro ⟨⟨hq,hs⟩,ht⟩
  exact ⟨⟨⟨hq.two_le,(Nat.le_mul_of_pos_left _ (num_pos hp)).trans (mem_Ioc.mp hs).2⟩,
    hs,ht⟩,hq⟩

lemma endings_le (P : (Fin (k+1) → ℝ) → Prop) (x : ℕ) (hp : primes p) :
    ((endings P x p).card:ℝ) ≤ piCount (endScale x p) := by
  rw [piCount,←Nat.primesLE_card_eq_primeCounting]
  apply Nat.cast_le.mpr
  exact card_le_card fun _ h => (mem_sdiff.mp ((mem_endings hp).mp h).1).1

end PrimeSimplex
end

open Finset Filter Real MeasureTheory
open scoped Classical Topology
noncomputable section
namespace PrimeSimplex
variable {k x : ℕ} {p : Fin k → ℕ} {u : Fin k → ℝ} {P : (Fin (k+1) → ℝ) → Prop}

lemma data_scaled (P : (Fin (k+1) → ℝ) → Prop) (hx : 2 ≤ x) (hp : primes p)
    (hy : 1 < endScale x p) :
    let y := endScale x p
    dataValue P x p = (((endings P x p).card:ℝ) * 2 * log y / y) / (log y / log x) / jac x p := by
  have hl := log_pos hy
  have hlx := log_pos (by exact_mod_cast hx : (1:ℝ)<x)
  have hn : 0 < (num p:ℝ) := by exact_mod_cast num_pos hp
  have hx' : 0 < (x:ℝ) := by positivity
  dsimp only [endScale] at hl
  dsimp only [endScale,dataValue,Z]
  field_simp

lemma jac_limit (hu : u ∈ cube k) :
    Tendsto (fun x => jac x (vector x u)) atTop (𝓝 (∏ i, u i)) := by
  refine tendsto_finsetProd (f:=fun i x => log (quant x (u i)) / H x) univ fun i _ => ?_
  have h := (quant_limit (Set.mem_univ_pi.mp hu i)).div H_ratio one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with x hx
  have hl := log_pos (by exact_mod_cast hx : (1:ℝ)<x)
  rw [Pi.div_apply,div_div_eq_mul_div,div_mul_cancel₀ _ hl.ne']

lemma scale_limit (hu : u ∈ cube k) :
    Tendsto (fun x => log (endScale x (vector x u)) / log x) atTop (𝓝 (lift u (Fin.last k))) := by
  rw [lift_last]
  have h := tendsto_finsetSum (f:=fun i x => log (quant x (u i))/log x) univ
    (fun i _ => quant_limit (Set.mem_univ_pi.mp hu i))
  apply ((tendsto_const_nhds (x:=(1:ℝ))).sub h).congr'
  filter_upwards [eventually_ge_atTop 2] with x hx
  have hl := log_pos (by exact_mod_cast hx : (1:ℝ)<x)
  have hp := (vector_spec hx hu).1
  rw [endScale,log_div (by positivity) (by exact_mod_cast (num_pos hp).ne'),sub_div,div_self hl.ne',
    num,Nat.cast_prod,Real.log_prod (fun i _ => by exact_mod_cast (hp i).ne_zero),sum_div]
  rfl

lemma scale_infinite (hu : u ∈ cube k) (hl : 0 < lift u (Fin.last k)) :
    Tendsto (fun x => endScale x (vector x u)) atTop atTop := by
  have hh := (scale_limit hu).pos_mul_atTop hl
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  apply (tendsto_exp_atTop.comp hh).congr'
  filter_upwards [eventually_ge_atTop 2] with x hx
  have hlog := log_pos (by exact_mod_cast hx : (1:ℝ)<x)
  have hn : 0 < (num (vector x u):ℝ) := by exact_mod_cast num_pos (vector_spec hx hu).1
  simp only [Function.comp_apply,div_mul_cancel₀ _ hlog.ne',endScale, exp_log (by positivity :
    (0:ℝ)<x/(num (vector x u):ℝ))]

lemma interior_limit (hu : u ∈ cube k) (hl : 0 < lift u (Fin.last k))
    (he : ∀ᶠ x : ℕ in atTop, endings P x (vector x u) = whole (endScale x (vector x u))) :
    Tendsto (fun x => dataMap P x u) atTop (𝓝 ((∏ i, lift u i)⁻¹)) := by
  have ht := scale_infinite hu hl
  have hp : 0 < ∏ i, u i := prod_pos fun i _ => (Set.mem_univ_pi.mp hu i).1
  have hh := ((dyadicLimit.comp ht).div (scale_limit hu) hl.ne').div (jac_limit hu) hp.ne'
  rw [Fin.prod_univ_castSucc]
  simp only [lift_cast]
  rw [show ((∏ i, u i) * lift u (Fin.last k))⁻¹ = 1 / lift u (Fin.last k) / (∏ i,u i) by ring]
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 2,ht.eventually_gt_atTop 1,he] with x hx hy he
  change 1 < endScale x (vector x u) at hy
  rw [data_value P hx hu,data_scaled P hx (vector_spec hx hu).1 hy,he,whole_card (by linarith)]
  rfl

end PrimeSimplex
end

open Finset Filter Real MeasureTheory
open scoped Classical Topology
noncomputable section
namespace PrimeSimplex
variable {k m x q : ℕ} {p : Fin k → ℕ} {u : Fin k → ℝ}
variable {δ : ℝ} {A : Fin m → Fin (k+1) → ℝ} {c : Fin m → ℝ}

lemma convex_region : Convex ℝ (region (S δ A c)) := by
  intro v hv w hw a b ha hb hab
  have he (i : Fin (k+1)) : lift (a • v + b • w) i = a * lift v i + b * lift w i := by
    induction i using Fin.lastCases with
    | cast j => simp
    | last =>
      simp only [lift_last,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,←mul_sum]
      linarith
  refine ⟨fun i => ?_,lift_sum _,fun j => ?_⟩
  · rw [he]
    linarith only [congrArg (· * δ) hab, mul_le_mul_of_nonneg_left (hv.1 i) ha,
      mul_le_mul_of_nonneg_left (hw.1 i) hb]
  have h (i : Fin (k+1)) : A j i * lift (a • v + b • w) i =
      a * (A j i * lift v i) + b * (A j i * lift w i) := by rw [he]; ring
  simp_rw [h,sum_add_distrib,←mul_sum]
  linarith only [congrArg (· * c j) hab,mul_le_mul_of_nonneg_left (hv.2.2 j) ha,
    mul_le_mul_of_nonneg_left (hw.2.2 j) hb]

lemma lift_coords (hp : primes p) (hq : q.Prime) :
    lift (coords p (num p*q)) = coords (put p q) (num p*q) := by
  have hh : (∑ i, coords (put p q) (num p*q) i) = 1 := by
    unfold coords
    rw [←sum_div,←Real.log_prod (fun i _ => by
      exact_mod_cast ((put_primes _ _).mpr ⟨hp,hq⟩ i).ne_zero),
      ←Nat.cast_prod,←show num (put p q) = ∏ i, put p q i from rfl,
      put_num,div_self (log_pos_mul hp hq.two_le).ne']
  simpa only [coords,put_cast] using! lift_back hh

lemma coords_uniform (hu : u ∈ cube k) {V : Set (Fin k → ℝ)} (hV : V ∈ 𝓝 u) :
    ∀ᶠ x : ℕ in atTop, ∀ n ∈ Ioc (x/2) x, coords (vector x u) n ∈ V := by
  let g := fun z : ℕ × ℝ => fun i => log (quant z.1 (u i)) / log z.1 / z.2
  have ht : Tendsto g (atTop ×ˢ 𝓝 (1:ℝ)) (𝓝 u) := by
    refine tendsto_pi_nhds.2 (fun i => ?_)
    have h := (((quant_limit (Set.mem_univ_pi.mp hu i)).comp
      (tendsto_fst (g:=𝓝 (1:ℝ)))).div tendsto_snd one_ne_zero)
    rw [div_one] at h
    exact h
  obtain ⟨s,hs,t,ht,hst⟩ := mem_prod_iff.mp (ht hV)
  obtain ⟨l,r,hlr,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp ht
  filter_upwards [hs,eventually_ge_atTop 2,(logHalf.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (lt_mem_nhds hlr.1)] with x hs hx hl
  intro n hn
  obtain ⟨hn,hx'⟩ := mem_Ioc.mp hn
  have hlog := log_pos (by exact_mod_cast hx : (1:ℝ)<x)
  have hlo : (x:ℝ)/2 < n := by
    rw [div_lt_iff₀ (by norm_num : (0:ℝ)<2)]
    exact_mod_cast (show x < n*2 by omega)
  have ht : log n / log x ∈ t := hsub ⟨lt_of_lt_of_le hl
    (div_le_div_of_nonneg_right (log_le_log (by positivity) hlo.le) hlog.le),
    lt_of_le_of_lt (div_le_one_of_le₀
      (log_le_log (by exact_mod_cast (show 0<n by omega) : (0:ℝ)<n) (Nat.cast_le.mpr hx')) hlog.le) hlr.2⟩
  have hh : g (x,log n/log x) ∈ V := hst (Set.mk_mem_prod hs ht)
  simpa only [g,coords,vector,div_div_eq_mul_div,div_mul_cancel₀ _ hlog.ne'] using! hh

lemma away (hu : u ∈ cube k) (hf : u ∉ frontier (region (S δ A c))) :
    ∀ᶠ x : ℕ in atTop, ∀ q ∈ whole (endScale x (vector x u)),
      S δ A c (coords (put (vector x u) q) (num (vector x u)*q)) ↔ u ∈ region (S δ A c) := by
  let G := region (S δ A c)
  have hV : {v | v ∈ G ↔ u ∈ G} ∈ 𝓝 u := by
    by_cases h : u ∈ G
    · simp only [h,iff_true,Set.ofPred_mem_eq]
      exact mem_interior_iff_mem_nhds.mp (by
        by_contra hh
        exact hf ⟨subset_closure h,hh⟩)
    simp only [h,iff_false]
    exact region_closed.isOpen_compl.mem_nhds h
  filter_upwards [coords_uniform hu hV,eventually_ge_atTop 2] with x hh hx
  intro q hq
  have hp := (vector_spec hx hu).1
  obtain ⟨hq,hn⟩ := (inWhole _ (num_pos hp)).mp hq
  rw [←lift_coords hp hq]
  exact hh _ hn

end PrimeSimplex
end

open Finset Filter Real MeasureTheory
open scoped Classical Topology
noncomputable section
namespace PrimeSimplex
variable {k m x : ℕ} {p : Fin k → ℕ} {u : Fin k → ℝ}
variable {δ : ℝ} {A : Fin m → Fin (k+1) → ℝ} {c : Fin m → ℝ}

lemma region_cube (hd : 0 < δ) : region (S δ A c) ⊆ cube k := by
  intro v hv
  apply Set.mem_univ_pi.mpr
  intro i
  simpa only [Set.mem_Ioc,lift_cast] using
    And.intro (hd.trans_le (hv.1 i.castSucc)) (upper_coord hd hv i.castSucc)

def target (P : (Fin (k+1) → ℝ) → Prop) :=
  (region P).indicator (fun v => (∏ i, lift v i)⁻¹)

theorem pointwise (hd : 0 < δ) (hf : u ∉ frontier (region (S δ A c))) :
    Tendsto (fun x => dataMap (S δ A c) x u) atTop (𝓝 (target (S δ A c) u)) := by
  by_cases hu : u ∈ cube k
  · by_cases hg : u ∈ region (S δ A c)
    · rw [target,Set.indicator_of_mem hg]
      apply interior_limit hu (hd.trans_le (hg.1 _))
      filter_upwards [eventually_ge_atTop 2,away hu hf] with x hx ha
      ext q
      rw [mem_endings (vector_spec hx hu).1]
      exact ⟨And.left,fun h => ⟨h,(ha _ h).mpr hg⟩⟩
    rw [target,Set.indicator_of_notMem hg]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 2,away hu hf] with x hx ha
    have he : endings (S δ A c) x (vector x u) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun q hq => ?_
      obtain ⟨h,h'⟩ := (mem_endings (vector_spec hx hu).1).mp hq
      exact hg ((ha _ h).mp h')
    rw [data_value _ hx hu,dataValue,he]
    simp
  rw [target,Set.indicator_of_notMem (fun h => hu (region_cube hd h))]
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop 2] with x hx
  exact (data_outside _ hx hu).symm

lemma pointwise_ae (hd : 0 < δ) :
    ∀ᵐ u ∂volume, Tendsto (fun x => dataMap (S δ A c) x u) atTop (𝓝 (target (S δ A c) u)) := by
  have h : ∀ᵐ u ∂volume, u ∉ frontier (region (S δ A c)) := by
    rw [ae_iff]
    simpa using convex_region.addHaar_frontier (s:=region (S δ A c)) volume
  exact h.mono (fun _ hf => pointwise hd hf)

lemma coord_jac (hd : 0 < δ) (hx : 4 ≤ x) (hh : H x / log x ≤ 2)
    (hp : p ∈ active (S δ A c) x) :
    (δ/4)^k ≤ jac x p ∧ (x:ℝ)^(δ/2) < endScale x p := by
  obtain ⟨q,hq⟩ := (mem_filter.mp hp).2.2
  have h := (classified (P:=S δ A c) (p:=p) (q:=q) (x:=x)).mpr ⟨hp,hq⟩
  have hs := size_coord hx hd h
  have hx' : 2 ≤ x := by omega
  have hl := log_pos (by exact_mod_cast hx' : (1:ℝ)<x)
  constructor
  · have hi (i : Fin k) : δ/4 ≤ log (p i)/H x := by
      have hb := hs i.castSucc
      rw [put_cast] at hb
      have hb' := log_lt_log (by positivity) hb
      rw [log_rpow (by positivity)] at hb'
      apply (le_div_iff₀ (H_pos hx')).mpr
      nlinarith only [hb',mul_le_mul_of_nonneg_left ((div_le_iff₀ hl).mp hh) hd.le]
    simpa only [jac,prod_const,card_univ,Fintype.card_fin] using prod_le_prod₀ (s:=univ) (f:=fun _ : Fin k => δ/4) (g:=fun i => log (p i) / H x)
      (fun _ _ => by positivity) (fun i _ => hi i)
  have hn := num_pos (mem_filter.mp hp).2.1
  have hb := hs (Fin.last k)
  rw [put_last] at hb
  apply lt_of_lt_of_le hb
  rw [endScale,le_div_iff₀ (by exact_mod_cast hn : (0:ℝ)<num p),mul_comm]
  have ht := (mem_Ioc.mp (mem_ordered.mp h).2.1).2
  rw [put_num] at ht
  exact_mod_cast ht

end PrimeSimplex
end

open Finset Filter Real MeasureTheory
open scoped Classical Topology
noncomputable section
namespace PrimeSimplex
variable {k m x : ℕ} {p : Fin k → ℕ} {u : Fin k → ℝ}
variable {δ : ℝ} {A : Fin m → Fin (k+1) → ℝ} {c : Fin m → ℝ}

def majorant (k : ℕ) (δ : ℝ) := 4 / (δ/2) / (δ/4)^k

lemma uniform_value (hd : 0 < δ) :
    ∀ᶠ x : ℕ in atTop, ∀ p : Fin k → ℕ, primes p →
      ‖dataValue (S δ A c) x p‖ ≤ majorant k δ := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (piLimit.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2)))
  have ht := (tendsto_rpow_atTop (by positivity : 0<δ/2)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 4,ht.eventually_ge_atTop (max T 1),
    H_ratio.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2))] with x hx hT' hh
  intro p hp
  have hx' : 2 ≤ x := by omega
  have hl := log_pos (by exact_mod_cast hx' : (1:ℝ)<x)
  have hj := jac_pos hx' hp
  have hz := Z_pos hx'
  have hnn : 0 ≤ dataValue (S δ A c) x p := by unfold dataValue; positivity
  rw [Real.norm_eq_abs,abs_of_nonneg hnn]
  rcases (endings (S δ A c) x p).eq_empty_or_nonempty with he|⟨q,hq⟩
  · rw [dataValue,he]
    simp only [Finset.card_empty,Nat.cast_zero,zero_div,zero_mul,majorant]
    positivity
  have hp' := (classified.mp ((put_ordered _ q).mpr
    ⟨hp,(mem_filter.mp hq).2,(mem_filter.mp hq).1⟩)).1
  obtain ⟨hjac,hpow⟩ := coord_jac hd hx hh.le hp'
  have hstep : max T 1 < endScale x p := hT'.trans_lt hpow
  obtain ⟨ht',hy⟩ := max_lt_iff.mp hstep
  have hy' := log_pos hy
  have hy0 : 0 < endScale x p := zero_lt_one.trans hy
  have hr : δ/2 ≤ log (endScale x p) / log x := by
    have h := log_lt_log (by positivity) hpow
    rw [log_rpow (by positivity)] at h
    exact (le_div_iff₀ hl).mpr h.le
  rw [data_scaled _ hx' hp hy,majorant]
  refine div_le_div₀ (by positivity) ?_ (by positivity) hjac
  refine div_le_div₀ (by positivity) ?_ (by positivity) hr
  calc
    _ ≤ piCount (endScale x p) * 2 * log (endScale x p) / endScale x p := by
      gcongr
      exact endings_le _ _ hp
    _ = piCount (endScale x p) * log (endScale x p) / endScale x p * 2 := by ring
    _ ≤ 4 := by linarith [hT _ ht'.le]

theorem ordered_limit (hd : 0 < δ) :
    Tendsto (fun x => score (S δ A c) x (fun _ => 1)) atTop (𝓝 (mass (S δ A c))) := by
  let P := S δ A c
  let B := (cube k).indicator (fun _ => majorant k δ)
  have hB : Integrable B volume := (integrableOn_const cube_finite).integrable_indicator meas_cube
  have hb : ∀ᶠ x : ℕ in atTop, ∀ᵐ u ∂volume, ‖dataMap P x u‖ ≤ B u := by
    filter_upwards [eventually_ge_atTop 2,uniform_value (A:=A) (c:=c) hd] with x hx hh
    apply Eventually.of_forall
    intro u
    by_cases hu : u ∈ cube k
    · rw [data_value _ hx hu]
      exact (hh _ (vector_spec hx hu).1).trans_eq (Set.indicator_of_mem hu (fun _ => majorant k δ)).symm
    rw [data_outside _ hx hu,norm_zero]
    exact (Set.indicator_of_notMem hu (fun _ => majorant k δ)).symm.le
  have ht := tendsto_integral_filter_of_dominated_convergence B
    (Eventually.of_forall (fun x => (meas_data P x).aestronglyMeasurable))
    hb hB (pointwise_ae (A:=A) (c:=c) hd)
  have hc := ht.div_const ((k+1).factorial:ℝ)
  rw [target,integral_indicator region_closed.measurableSet] at hc
  apply hc.congr'
  filter_upwards [eventually_ge_atTop 2] with x hx
  exact data_integral _ hx

theorem count_limit (hd : 0 < δ) (hs : Sym (S δ A c)) :
    Tendsto (fun x => ((select (S δ A c) x).card:ℝ)/Z x) atTop (𝓝 (mass (S δ A c))) := by
  have hh : Tendsto (fun x : ℕ => 1/(x:ℝ)^(δ/8)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by positivity : 0<δ/8)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have ht := ordered_limit (A:=A) (c:=c) hd
  have hl := ht.sub hh
  have hu := ht.add hh
  rw [sub_zero] at hl
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [three_errors hd hs] with x he
    exact sub_le_comm.mp (abs_le.mp he.1).2
  filter_upwards [three_errors hd hs] with x he
  have h := (abs_le.mp he.1).1
  linarith

end PrimeSimplex
end

open Finset Filter Real MeasureTheory
open scoped Classical Topology
noncomputable section
namespace PrimeSimplex
variable {k m : ℕ} {δ : ℝ} {A : Fin m → Fin (k+1) → ℝ} {c : Fin m → ℝ}

theorem first_conclusion (hd : 0 < δ) (hs : Sym (S δ A c)) :
    ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℕ, 2 ≤ x₀ ∧ ∀ x ≥ x₀,
      |((select (S δ A c) x).card:ℝ)/Z x - mass (S δ A c)| ≤ ε := by
  intro ε hε
  obtain ⟨M,hM⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp (count_limit hd hs) _ hε)
  exact ⟨max 2 M,le_max_left _ _,fun x hx => by
    simpa only [Real.dist_eq] using (hM x (by omega)).le⟩

def Reflections : Prop :=
  ∀ (k m : ℕ) (δ : ℝ) (A : Fin m → Fin (k+1) → ℝ) (c : Fin m → ℝ),
    1 ≤ k → 0 < δ → Sym (S δ A c) →
    let P := S δ A c
    let μ := mass P
    0 < μ → ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop,
      |slice P x (b x) - μ| ≤ ε ∧ slice P x (a x) ≤ 4*μ + ε

theorem reflections_iff : Statement ↔ Reflections := by
  rw [exact_reduction]
  constructor
  · intro h k m δ A c hk hd hs P μ hμ ε he
    exact (h k m δ A c hk hd hs hμ ε he).mono (fun _ hx => hx.2)
  intro h k m δ A c hk hd hs P μ hμ ε he
  filter_upwards [h k m δ A c hk hd hs hμ ε he, Metric.tendsto_nhds.mp
    (ordered_limit (A:=A) (c:=c) hd) _ he] with x hx ht
  refine ⟨?_,hx⟩
  simpa only [Real.dist_eq,exact_slice hs] using ht.le

end PrimeSimplex
end
