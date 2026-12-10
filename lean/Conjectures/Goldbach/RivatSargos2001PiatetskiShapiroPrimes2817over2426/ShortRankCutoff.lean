import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RankTypeICompletion
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.TypeIWeightedCutoff

/-! Exact interface between the rank cell and a physical Type I′ rectangle. -/
namespace RivatSargos2001
open Finset
noncomputable section
open scoped Classical

set_option maxHeartbeats 1500000 in
private theorem log_fibre (e n : ℕ) (hn : 0 < n) :
    Nat.log 2 n=e ↔ 2^e ≤ n ∧ n < 2*2^e := by
  constructor
  · rintro rfl
    exact ⟨Nat.pow_log_le_self _ hn.ne',by simpa only [pow_succ'] using Nat.lt_pow_succ_log_self (by decide : 1<2) n⟩
  · rintro ⟨ha,hb⟩
    apply le_antisymm
    · apply Nat.lt_succ_iff.mp
      apply (Nat.log_lt_iff_lt_pow (by decide : 1<2) hn.ne').mpr
      simpa only [pow_succ'] using hb
    · exact (Nat.le_log_iff_pow_le (by decide : 1<2) hn.ne').mpr ha

def rsRankCutLow (X m : ℕ) := X/2/m
def rsRankCutHigh (N r m : ℕ) := min (2*N-1) (r/m)
def rsFreeFactor (logarithmic : Bool) (n : ℕ) : ℂ := if logarithmic then (Real.log n:ℂ) else 1

set_option maxHeartbeats 1500000 in
private theorem rank_inner_partition {e n X r m : ℕ} (hn : n=2^e) (hM : 0 < m)
    (hnX : 2*n ≤ X) (a : ℕ → ℂ) (logarithmic : Bool) (g : ℝ) (h : ℕ) :
    let cut := (Ioc n (2*n)).filter (fun j => rsRankCutLow X m<j ∧ j≤rsRankCutHigh n r m)
    let f (j : ℕ) := typeIPhase ((h:ℝ)*((m:ℝ)*j)^g)
    (∑ j ∈ Icc 1 X, if m*j ∈ Ioc (X/2) r then
      a m*hbFreeWeight e logarithmic j*circlePhase ((h:ℝ)*((m*j:ℕ):ℝ)^g) else 0) =
      a m*((if m*n ∈ Ioc (X/2) r then rsFreeFactor logarithmic n*f n else 0)+
        ∑ j ∈ cut,rsFreeFactor logarithmic j*f j) := by
  intro cut f
  let S := (Icc 1 X).filter (fun j => Nat.log 2 j=e ∧ m*j ∈ Ioc (X/2) r)
  let E : Finset ℕ := if m*n ∈ Ioc (X/2) r then {n} else ∅
  have hn0 : 0 < n := hn ▸ by positivity
  have hset : S=E ∪ cut := by
    ext j
    dsimp only [S,cut,rsRankCutLow,rsRankCutHigh]
    simp only [mem_filter,mem_Icc,mem_Ioc,mem_union,le_min_iff,Nat.div_lt_iff_lt_mul hM,
      Nat.le_div_iff_mul_le hM,Nat.mul_comm j m]
    by_cases hj : 0 < j
    · rw [log_fibre e j hj,←hn]
      by_cases hx : m*n ∈ Ioc (X/2) r
      · have hx' := mem_Ioc.mp hx
        simp only [E,hx,ite_true,mem_singleton]
        by_cases eq : j=n
        · subst j; omega
        · omega
      · simp only [E,hx,ite_false,Finset.notMem_empty,false_or]
        have hx' : ¬(X/2 < m*n ∧ m*n≤r) := fun h => hx (mem_Ioc.mpr h)
        by_cases eq : j=n
        · subst j; omega
        · omega
    · have hj' : j=0 := by omega
      subst j
      by_cases hx : m*n ∈ Ioc (X/2) r <;> simp [E,hx,Ne.symm hn0.ne']
  have hdis : Disjoint E cut := by
    apply Finset.disjoint_left.mpr
    intro j hj hj'
    have h := (mem_Ioc.mp (mem_filter.mp hj').1).1
    by_cases hx : m*n ∈ Ioc (X/2) r <;> simp [E,hx] at hj
    omega
  have hp (j : ℕ) : circlePhase ((h:ℝ)*((m*j:ℕ):ℝ)^g)=f j := by
    dsimp [f,circlePhase,typeIPhase]
    push_cast
    rw [mul_comm Complex.I]
  have hsum : (∑ j ∈ Icc 1 X, if m*j ∈ Ioc (X/2) r then a m*hbFreeWeight e logarithmic j*
      circlePhase ((h:ℝ)*((m*j:ℕ):ℝ)^g) else 0)=a m*∑ j ∈ S,rsFreeFactor logarithmic j*f j := by
    dsimp only [S]
    rw [sum_filter,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [hp j]
    by_cases h1 : Nat.log 2 j=e <;> by_cases h2 : m*j ∈ Ioc (X/2) r <;>
      simp [hbFreeWeight,rsFreeFactor,h1,h2,mul_assoc]
  rw [hsum,hset,sum_union hdis]
  by_cases hx : m*n ∈ Ioc (X/2) r <;> simp [E,hx]

set_option maxHeartbeats 1500000 in
private theorem free_factor_bound (v : Bool) (N : ℕ) (h : 0≤Real.log (N:ℝ)) :
    ‖rsFreeFactor v N‖ ≤ 1+Real.log (N:ℝ) := by
  cases v
  · change ‖(1:ℂ)‖ ≤ _
    rw [norm_one]
    linarith only [h]
  · change ‖((Real.log (N:ℝ):ℝ):ℂ)‖ ≤ _
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h]
    linarith

set_option maxHeartbeats 1500000 in
private theorem rank_bulk_bound (K I B : Finset ℕ) (g : ℝ) (w a : ℕ → ℂ) (lo hi : ℕ → ℕ)
    {Q : ℕ} (hQ : 1≤Q) (hB : ∀ n ∈ B,n<Q) (hhi : ∀ m ∈ K,hi m<Q)
    (ha : ∀ m ∈ K,‖a m‖≤1) (v : Bool) (T : ℝ) (hT : 0≤T)
    (ht : ∀ ξ : ℝ, ∑ m ∈ K, ‖∑ h ∈ I,∑ n ∈ B,
      w h*typeIPhase ((h:ℝ)*((m:ℝ)*n)^g+(n:ℝ)*ξ)‖≤T) :
    ‖∑ h ∈ I,w h*∑ m ∈ K,a m*∑ n ∈ B.filter (fun n => lo m<n ∧ n≤hi m),
      rsFreeFactor v n*typeIPhase ((h:ℝ)*((m:ℝ)*n)^g)‖≤(2+Real.log (Q:ℝ))^2*T := by
  have hlog := Real.log_nonneg (show (1:ℝ)≤Q by exact_mod_cast hQ)
  cases v
  · simp only [rsFreeFactor,Bool.false_eq_true,ite_false,one_mul]
    apply (typeI_remove_cutoff K I B g w a lo hi hQ hB hhi ha T hT ht).trans
    apply mul_le_mul_of_nonneg_right _ hT
    nlinarith only [hlog,sq_nonneg (Real.log (Q:ℝ))]
  · have hp := rs_weighted_remove_cutoff K I B g w a lo hi hQ hB hhi ha
        (fun n => Real.log (n:ℝ)) rs_log_weight_mono (by simp) T hT ht
    apply hp.trans
    nlinarith only [hT,mul_nonneg hlog hT]


set_option maxHeartbeats 1500000 in
/-- The single missing left endpoint is counted explicitly. All other points
of the rank cell have exactly the physical hyperbolic cutoffs. -/
theorem hb_short_cell_from_rectangle {g : ℝ} {X r H M e : ℕ} (hM : 1 ≤ M)
    (hMX : 2*M ≤ X) (hNX : 2*(2^e) ≤ X) (a : ℕ → ℂ) (ha : hbUnit X a)
    (logarithmic : Bool) {T : ℝ} (hT : 0 ≤ T)
    (ht : ∀ w : ℕ → ℂ, (∀ h ∈ Ico H (2*H), ‖w h‖ ≤ 1) → ∀ ξ : ℝ,
      ∑ m ∈ Ioc M (2*M), ‖∑ h ∈ Ico H (2*H), ∑ n ∈ Ioc (2^e:ℕ) (2*2^e),
        w h*typeIPhase ((h:ℝ)*((m:ℝ)*n)^g+(n:ℝ)*ξ)‖ ≤ T) :
    let N := (2^e:ℕ)
    let Q := 2*N+1
    hbCellNorm g X r H M a (hbFreeWeight e logarithmic) ≤
      (H:ℝ)*M*(1+Real.log (N:ℝ))+(2+Real.log (Q:ℝ))^2*T := by
  intro N Q
  have hn : 0 < N := by dsimp [N]; positivity
  have hQr : (1:ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by dsimp [Q]; omega)
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hlog := Real.log_nonneg hQr
  have hlogN := Real.log_nonneg hNr
  let K := Ioc M (2*M)
  let I := Ico H (2*H)
  let B := Ioc N (2*N)
  let f := fun (h m n : ℕ) => typeIPhase ((h:ℝ)*((m:ℝ)*n)^g)
  let edge := fun (h m : ℕ) => if m*N ∈ Ioc (X/2) r then rsFreeFactor logarithmic N*f h m N else 0
  let cut := fun m => B.filter (fun j => rsRankCutLow X m<j ∧ j≤rsRankCutHigh N r m)
  let bulk := fun (h m : ℕ) => ∑ j ∈ cut m,rsFreeFactor logarithmic j*f h m j
  have hak (m : ℕ) (hm : m ∈ K) : ‖a m‖ ≤ 1 := by
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hm
    exact ha m (mem_Icc.mpr ⟨by omega,hhi.trans hMX⟩)
  have he (h : ℕ) : hbCellSum g X r M h a (hbFreeWeight e logarithmic)=
      (∑ m ∈ K,a m*edge h m)+(∑ m ∈ K,a m*bulk h m) := by
    dsimp only [hbCellSum,hbOuterInterval]
    rw [ite_eq_right (show M≠0 by omega),←sum_add_distrib]
    apply sum_congr rfl
    intro m hm
    have hpos : 0 < m := by have := (mem_Ioc.mp hm).1; omega
    rw [←mul_add]
    exact rank_inner_partition (e := e) rfl hpos hNX a logarithmic g h
  have hed (h m : ℕ) : ‖edge h m‖ ≤ 1+Real.log (N:ℝ) := by
    dsimp only [edge]
    split_ifs
    · have hnrm : ‖f h m N‖=1 := Complex.norm_exp_ofReal_mul_I _
      rw [norm_mul,hnrm,mul_one]
      exact free_factor_bound logarithmic N hlogN
    · simp only [norm_zero]; linarith only [hlogN]
  obtain ⟨w,hw,heq⟩ := hb_mode_phase_linearize I (fun h => hbCellSum g X r M h a (hbFreeWeight e logarithmic))
  change (∑ h ∈ I,_) ≤ _
  rw [heq]
  simp_rw [he,mul_add]
  rw [sum_add_distrib]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · have hK : K.card=M := by dsimp [K]; rw [Nat.card_Ioc]; omega
    have hI : I.card=H := by dsimp [I]; rw [Nat.card_Ico]; omega
    calc
      _ ≤ ∑ h ∈ I, 1*∑ m ∈ K,1*(1+Real.log (N:ℝ)) := by
        apply (norm_sum_le _ _).trans
        apply sum_le_sum
        intro h _
        rw [norm_mul]
        apply mul_le_mul (hw h) _ (norm_nonneg _) zero_le_one
        apply (norm_sum_le _ _).trans
        apply sum_le_sum
        intro m hm
        rw [norm_mul]
        exact mul_le_mul (hak m hm) (hed h m) (norm_nonneg _) zero_le_one
      _ = _ := by simp [hI,hK]; ring
  · have hQ : 1 ≤ Q := Nat.succ_pos _
    have hB (n : ℕ) (hn' : n ∈ B) : n<Q :=
      Nat.lt_succ_of_le (mem_Ioc.mp (show n ∈ Ioc N (2*N) from hn')).2
    have hhi (m : ℕ) (_ : m ∈ K) : rsRankCutHigh N r m<Q := lt_of_le_of_lt (min_le_left _ _) (Nat.lt_succ_of_le (Nat.sub_le _ _))
    exact rank_bulk_bound K I B g w a (rsRankCutLow X) (rsRankCutHigh N r)
      hQ hB hhi hak logarithmic T hT (ht w (fun h _ => hw h))

end
end RivatSargos2001