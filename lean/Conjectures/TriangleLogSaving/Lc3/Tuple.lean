import Conjectures.TriangleLogSaving.Lc3.TupleBase

noncomputable section
namespace LC3
open Finset
open scoped Classical

namespace Tuple

def fiber (N : ℕ) (Y : ℝ) (k n : ℕ) :=
  (univ : Finset (Fin k → ↥(primes N Y))).filter fun t => tn t = n

def span (N : ℕ) (Y : ℝ) :=
  (Icc 2 (N^43)).filter (fun n => Y < (n.minFac:ℝ))

def coeff (N : ℕ) (Y : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 43, ((fiber N Y k n).card:ℝ) / k.factorial

variable {N : ℕ} {Y : ℝ} {k n : ℕ}

theorem prop (p : ↥(primes N Y)) : p.val ≤ N ∧ p.val.Prime ∧ Y < (p.val:ℝ) := by
  exact ⟨Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp p.property).1),
    (mem_filter.mp p.property).2⟩

theorem perm (t : Fin k → ↥(primes N Y)) (ht : tn t = n) :
    (List.ofFn fun i => (t i).val).Perm n.primeFactorsList := by
  refine Nat.primeFactorsList_unique (by rw [List.prod_ofFn]; exact ht) ?_
  intro p hp
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
  exact (prop _).2.1

theorem size_eq (t : Fin k → ↥(primes N Y)) (ht : tn t = n) :
    k = n.primeFactorsList.length := by
  simpa only [List.length_ofFn] using (perm t ht).length_eq

theorem fiber_le (N : ℕ) (Y : ℝ) (k n : ℕ) : (fiber N Y k n).card ≤ k.factorial := by
  by_cases h : (fiber N Y k n).Nonempty
  · obtain ⟨t,ht⟩ := h
    let g (u : Fin k → ↥(primes N Y)) := List.ofFn fun i => (u i).val
    have hsub : ∀ u ∈ fiber N Y k n, g u ∈ n.primeFactorsList.permutations.toFinset := by
      intro u hu
      exact List.mem_toFinset.mpr (List.mem_permutations.mpr (perm u (mem_filter.mp hu).2))
    have hi : Set.InjOn g (fiber N Y k n) := by
      intro u _ v _ huv
      funext i
      exact Subtype.ext (congrFun (List.ofFn_injective huv) i)
    refine (card_le_card_of_injOn g hsub hi).trans ?_
    apply (List.toFinset_card_le _).trans
    rw [List.length_permutations,← size_eq t (mem_filter.mp ht).2]
  · simp [not_nonempty_iff_eq_empty.mp h]

theorem fiber_eq (t : Fin k → ↥(primes N Y)) (ht : tn t = n)
    (hs : Squarefree n) : (fiber N Y k n).card = k.factorial := by
  have hi : Function.Injective (fun i => (t i).val) :=
    List.nodup_ofFn.mp ((perm t ht).nodup_iff.mpr hs.nodup_primeFactorsList)
  let g (σ : Equiv.Perm (Fin k)) := t ∘ σ
  have hsub : ∀ σ ∈ (univ : Finset (Equiv.Perm (Fin k))), g σ ∈ fiber N Y k n := by
    intro σ _
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    exact (Equiv.prod_comp σ (fun i => (t i).val)).trans ht
  have hgi : Set.InjOn g (univ : Finset (Equiv.Perm (Fin k))) := by
    intro a _ b _ hab
    ext i
    exact congrArg Fin.val (hi (congrArg Subtype.val (congrFun hab i)))
  refine le_antisymm (fiber_le _ _ _ _) ?_
  simpa only [card_univ,Fintype.card_perm,Fintype.card_fin] using
    card_le_card_of_injOn g hsub hgi

theorem coeff_eq (N : ℕ) (Y : ℝ) (n : ℕ) :
    coeff N Y n =
      if n.primeFactorsList.length ∈ Icc 1 43 then
        ((fiber N Y n.primeFactorsList.length n).card:ℝ) / n.primeFactorsList.length.factorial
      else 0 := by
  have hzero (k : ℕ) (hk : k ≠ n.primeFactorsList.length) :
      ((fiber N Y k n).card:ℝ) / k.factorial = 0 := by
    have he : fiber N Y k n = ∅ := by
      by_contra hh
      obtain ⟨t,ht⟩ := nonempty_iff_ne_empty.mpr hh
      exact hk (size_eq t (mem_filter.mp ht).2)
    simp [he]
  unfold coeff
  split_ifs with h
  · exact sum_eq_single_of_mem _ h fun k _ hk => hzero k hk
  · exact sum_eq_zero fun k hk => hzero k (fun he => h (he ▸ hk))

theorem coeff_bound (N : ℕ) (Y : ℝ) (n : ℕ) : coeff N Y n ∈ Set.Icc 0 1 := by
  rw [coeff_eq]
  split_ifs
  · refine ⟨by positivity,?_⟩
    rw [div_le_iff₀ (by exact_mod_cast Nat.factorial_pos _),one_mul]
    exact_mod_cast fiber_le N Y n.primeFactorsList.length n
  · exact ⟨le_rfl,zero_le_one⟩

theorem value_lt (t : Fin k → ↥(primes N Y)) (hk : 1 ≤ k) (hy : 2 ≤ Y) :
    Y^k < (tn t:ℝ) := by
  have hp : 0 < Y := by linarith only [hy]
  have h₁ : Y^k < ((⌊Y⌋₊+1:ℕ):ℝ)^k :=
    pow_lt_pow_left₀ (by push_cast; exact Nat.lt_floor_add_one Y) hp.le (by omega)
  apply h₁.trans_le
  have h₂ : ∀ i : Fin k, ⌊Y⌋₊ + 1 ≤ (t i).val :=
    fun i => Nat.succ_le_of_lt ((Nat.floor_lt hp.le).mpr (prop (t i)).2.2)
  have h := Finset.prod_le_prod (s := (univ : Finset (Fin k))) (fun i _ => h₂ i)
  have hl : (⌊Y⌋₊+1)^k ≤ tn t := by simpa [tn] using h
  exact_mod_cast hl

theorem mem_span (t : Fin k → ↥(primes N Y)) (hk : k ∈ Icc 1 43)
    (hy : 2 ≤ Y) (hN : 4 ≤ N) : tn t ∈ span N Y := by
  obtain ⟨hk,hk'⟩ := mem_Icc.mp hk
  have ha : (2:ℝ) < (tn t:ℝ) :=
    lt_of_le_of_lt (hy.trans (le_self_pow₀ (by linarith only [hy]) (by omega : k ≠ 0)))
      (value_lt t hk hy)
  have h : 2 < tn t := by exact_mod_cast ha
  have hp : (tn t).minFac ∈ (tn t).primeFactorsList :=
    (Nat.mem_primeFactorsList (by omega)).mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _⟩
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp ((perm t rfl).mem_iff.mpr hp)
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨h.le,?_⟩, by rw [← hi]; exact (prop _).2.2⟩
  apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < N) hk')
  have hu := Finset.prod_le_prod (s := (univ : Finset (Fin k))) (fun i _ => (prop (t i)).1)
  simpa [tn] using hu

theorem tuple_of_mem (_hy : 2 ≤ Y) (hN : 4 ≤ N) (hn : n ∈ rough N Y) :
    ∃ t : Fin n.primeFactorsList.length → ↥(primes N Y), tn t = n := by
  obtain ⟨hn,hm⟩ := mem_filter.mp hn
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hn
  have hp : 0 < n := by omega
  have h (p : ℕ) (h : p ∈ n.primeFactorsList) : p ∈ primes N Y := by
    obtain ⟨hpr,hd⟩ := (Nat.mem_primeFactorsList hp.ne').mp h
    have hf := Nat.minFac_le_of_dvd hpr.two_le hd
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_of_dvd hp hd).trans h₂)),
      hpr,hm.trans_le (by exact_mod_cast hf)⟩
  refine ⟨fun i => ⟨n.primeFactorsList.get i,h _ (List.get_mem _ _)⟩,?_⟩
  change (∏ i, n.primeFactorsList.get i) = n
  rw [← List.prod_ofFn, List.ofFn_get]
  exact Nat.prod_primeFactorsList hp.ne'

theorem coeff_one (hy : 2 ≤ Y) (hN : 4 ≤ N) (hNY : (N:ℝ) ≤ Y^44)
    (hn : n ∈ rough N Y) (hs : Squarefree n) : coeff N Y n = 1 := by
  obtain ⟨t,ht⟩ := tuple_of_mem hy hN hn
  obtain ⟨ha,hb⟩ := mem_Icc.mp (mem_filter.mp hn).1
  have hl : 1 ≤ n.primeFactorsList.length := by
    rw [Nat.succ_le_iff,List.length_pos_iff]
    exact mt (Nat.primeFactorsList_eq_nil n).mp (by omega)
  have hu : n.primeFactorsList.length ≤ 43 := by
    by_contra h
    have hh : Y^44 ≤ Y^n.primeFactorsList.length :=
      pow_le_pow_right₀ (by linarith only [hy]) (by omega)
    have hlt := value_lt t hl hy
    rw [ht] at hlt
    exact not_lt_of_ge ((show (n:ℝ) ≤ N by exact_mod_cast hb).trans (hNY.trans hh)) hlt
  rw [coeff_eq,ite_eq_left (mem_Icc.mpr ⟨hl,hu⟩),fiber_eq t ht hs,div_self]
  exact_mod_cast Nat.factorial_ne_zero _


theorem agg_eq (N : ℕ) (Y : ℝ) (c : ℕ → ℂ) (hY : 2 ≤ Y) (hN : 4 ≤ N) :
    agg N Y c = ∑ n ∈ span N Y, (coeff N Y n : ℂ) * c n := by
  have hf (k : ℕ) (hk : k ∈ Icc 1 43) :
      (∑ t : Fin k → ↥(primes N Y), c (tn t))/(k.factorial:ℂ) =
        ∑ n ∈ span N Y, ((fiber N Y k n).card:ℂ) / k.factorial * c n := by
    have h : ∀ t ∈ (univ : Finset (Fin k → ↥(primes N Y))), tn t ∈ span N Y :=
      fun t _ => mem_span t hk hY hN
    rw [← sum_fiberwise_of_maps_to h (fun t => c (tn t)),sum_div]
    refine sum_congr rfl fun n _ => ?_
    have he : (∑ t ∈ fiber N Y k n, c (tn t)) = ∑ _ ∈ fiber N Y k n, c n := by
      exact sum_congr rfl fun _ ht => congrArg c (mem_filter.mp ht).2
    change (∑ t ∈ fiber N Y k n, c (tn t))/(k.factorial:ℂ) = _
    rw [he,sum_const,nsmul_eq_mul]
    ring
  rw [agg,sum_congr rfl hf,sum_comm]
  refine sum_congr rfl fun n _ => ?_
  simp only [coeff,Complex.ofReal_sum,Complex.ofReal_div,Complex.ofReal_natCast,sum_mul]

theorem span_rough (N : ℕ) (Y : ℝ) (hN : 4 ≤ N) : rough N Y ⊆ span N Y := by
  intro n hn
  obtain ⟨h,hy⟩ := mem_filter.mp hn
  obtain ⟨ha,hb⟩ := mem_Icc.mp h
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hb.trans (le_self_pow₀ (by omega) (by norm_num))⟩,hy⟩

theorem agg_rough (N : ℕ) (Y : ℝ) (c : ℕ → ℂ) (hY : 2 ≤ Y) (hN : 4 ≤ N)
    (hc : ∀ n ∉ Icc (N/2) N, c n = 0) :
    agg N Y c = ∑ n ∈ rough N Y, (coeff N Y n:ℂ) * c n := by
  rw [agg_eq N Y c hY hN]
  symm
  apply sum_subset (span_rough N Y hN)
  intro n hn hnr
  rw [hc n (fun hin => hnr (mem_filter.mpr ⟨hin,(mem_filter.mp hn).2⟩)),mul_zero]

theorem count_bad (N : ℕ) (Y : ℝ) (hY : 2 ≤ Y) (hN : 4 ≤ N) :
    (((rough N Y).filter (fun n => ¬Squarefree n)).card:ℝ) ≤ 2*N/Y := by
  let J := ⌊Y⌋₊
  have hY' : 0 < Y := by linarith only [hY]
  have hj0 : Y < (J:ℝ)+1 := Nat.lt_floor_add_one Y
  have hj : 0 < (J:ℝ) := by linarith only [hj0,hY]
  let bad := (rough N Y).filter (fun n => ¬Squarefree n)
  let S (i : ℕ) := (range N).filter fun e => (i+1)*(i+1) ∣ e+1
  have ha : Set.MapsTo (fun n : ℕ => n-1) (↑bad : Set ℕ)
      ((Ico J (max N J)).biUnion S) := by
    intro n hn
    obtain ⟨hn,hs⟩ := mem_filter.mp hn
    obtain ⟨hn,hy⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Icc.mp hn
    rw [Nat.squarefree_iff_prime_squarefree] at hs
    push Not at hs
    obtain ⟨p,hp,hd⟩ := hs
    have hp' := hp.two_le
    have hd' := dvd_trans (dvd_mul_right p p) hd
    have ha' := Nat.le_of_dvd (by omega : 0 < n) hd'
    have hb : J < p :=
      (Nat.floor_lt hY'.le).mpr (hy.trans_le (by exact_mod_cast Nat.minFac_le_of_dvd hp' hd'))
    refine mem_biUnion.mpr ⟨p-1,mem_Ico.mpr ⟨by omega,by omega⟩,mem_filter.mpr
      ⟨mem_range.mpr (by dsimp only; omega),?_⟩⟩
    dsimp only
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ p), Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have hi : Set.InjOn (fun n : ℕ => n-1) (↑bad : Set ℕ) := by
    intro n hn m hm he
    have ha' := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hn).1).1).1
    have hb' := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hm).1).1).1
    dsimp only at he
    omega
  have hcard := (card_le_card_of_injOn _ ha hi).trans card_biUnion_le
  have hstep (i : ℕ) (hi : i ∈ Ico J (max N J)) :
      ((S i).card:ℝ) ≤ -(N:ℝ)/((i:ℝ)+1) - (-(N:ℝ)/i) := by
    have hi' : 0 < (i:ℝ) := hj.trans_le (by exact_mod_cast (mem_Ico.mp hi).1)
    rw [show (S i).card = N/((i+1)*(i+1)) from Nat.card_multiples _ _]
    refine (Nat.cast_div_le (α:=ℝ)).trans ?_
    push_cast
    field_simp
    linarith only [Nat.cast_nonneg (α:=ℝ) N]
  apply le_trans (b := ∑ i ∈ Ico J (max N J), ((S i).card:ℝ)) (by exact_mod_cast hcard)
  let f (i : ℕ) := -(N:ℝ)/i
  have he : ∀ i ∈ Ico J (max N J), ((S i).card:ℝ) ≤ f (i+1) - f i := by
    intro i hi
    simpa [f] using hstep i hi
  apply (sum_le_sum he).trans
  rw [sum_Ico_sub f (le_max_right _ _)]
  have hf : f (max N J) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity)
  have hb : (N:ℝ)/J ≤ 2*N/Y := by
    rw [div_le_div_iff₀ hj hY']
    nlinarith only [mul_le_mul_of_nonneg_left
      (show Y ≤ 2*J by linarith only [hj0,hY]) (Nat.cast_nonneg (α:=ℝ) N)]
  unfold f at hf ⊢
  rw [neg_div (J:ℝ) N]
  linarith only [hb,hf]

end Tuple
open LC3.Tuple

theorem agg_norm (N : ℕ) (Y : ℝ) (c : ℕ → ℂ) (hY : 2 ≤ Y) (hN : 4 ≤ N) :
    ‖agg N Y c‖ ≤ ∑ n ∈ (Icc 2 (N^43)).filter (fun n => Y < (n.minFac:ℝ)), ‖c n‖ := by
  rw [agg_eq N Y c hY hN]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
  obtain ⟨h,h'⟩ := coeff_bound N Y n
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h]
  exact mul_le_of_le_one_left (norm_nonneg _) h'

theorem tuple_err (N : ℕ) (Y : ℝ) (hN : 4 ≤ N) (hY : 2 ≤ Y) (hNY : (N:ℝ) ≤ Y^44)
    (c : ℕ → ℂ) (hc : ∀ n ∉ Icc (N/2) N, c n = 0) (hn : ∀ n, ‖c n‖ ≤ 1) :
    ‖(∑ n ∈ rough N Y, c n) - agg N Y c‖ ≤ 2*N/Y := by
  rw [agg_rough N Y c hY hN hc,← sum_sub_distrib]
  apply le_trans (norm_sum_le _ _)
  apply le_trans _ (count_bad N Y hY hN)
  rw [← sum_boole]
  refine sum_le_sum fun n h => ?_
  split_ifs with hs
  · simp [coeff_one hY hN hNY h hs]
  · obtain ⟨ha,hb⟩ := coeff_bound N Y n
    rw [← one_sub_mul,← Complex.ofReal_one,← Complex.ofReal_sub,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hb)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ ha)).trans (hn n)

end LC3
end
