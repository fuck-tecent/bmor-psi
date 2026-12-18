import Conjectures.Goldbach.B22PrimeDenseProductsExceptionalV3.Part07

namespace B22V3Proof

/- Source unit RetainedTone.lean -/
section UnitRetainedTone
noncomputable section
namespace B22V2
open Finset B22Mob
open scoped Classical ComplexConjugate

def keptBare (n D : ℕ) (a : Atom) :=
  if longStart n D ≤ ((a.1/a.2.1:ℕ):ℝ) then bare n a else 0

lemma keptBare_le (n D : ℕ) (a : Atom) : ‖keptBare n D a‖ ≤ ‖bare n a‖ := by
  unfold keptBare
  split
  · exact le_rfl
  · rw [norm_zero]; exact norm_nonneg _


def keptTone (n D : ℕ) (θ : ℝ) :=
  ∑ a ∈ pool n, ∑ b ∈ pool n,
    ratio n a b * keptBare n D a * keptBare n D b * E (((a.1:ℝ)+b.1-n)*θ)

theorem kept_period (n D : ℕ) : ContPeriod (keptTone n D) := by
  refine ⟨?_ ,?_⟩
  · apply continuous_finsetSum
    intro a _
    apply continuous_finsetSum
    intro b _
    exact continuous_const.mul (E_cont.comp (continuous_const.mul continuous_id'))
  intro θ
  unfold keptTone
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  have h : E (-(n:ℝ)) = 1 := by rw [← E_conj,E_nat,map_one]
  rw [mul_add,mul_one,E_add,sub_eq_add_neg,E_add _ (-(n:ℝ)),h,E_add _ (b.1:ℝ),E_nat,E_nat,
    one_mul,mul_one,mul_one]

end B22V2
end
end UnitRetainedTone

/- Source unit RetainedPhase.lean -/
section UnitRetainedPhase
noncomputable section
namespace B22V2
open Finset MeasureTheory Filter
open scoped Classical

def keptForms (n D : ℕ) (z w : ℕ → ℂ) := forms n (retain n D z) (retain n D w)
def keptAt (p D : ℕ) (k : ZMod (modulus p)) :=
  keptForms (target p) D (leftPhase p k) (rightPhase p k)

lemma retain_kept (n D : ℕ) (z : ℕ → ℂ) (x : ℕ) :
    retain n D z x = ∑ a ∈ atPos n x, z a.2.1 * keptBare n D a := by
  simp only [retain,keptBare,mul_ite,mul_zero]

lemma keptForms_sum (n D : ℕ) (z w : ℕ → ℂ) (θ : ℝ) :
    keptForms n D z w θ = ∑ a ∈ pool n, ∑ b ∈ pool n,
       z a.2.1 * keptBare n D a * (w b.2.1 * keptBare n D b) * E (((a.1:ℝ)+b.1-n)*θ) := by
  rw [keptForms,forms_sum,double_atPos,grid,sum_product]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [retain_kept,retain_kept,sum_mul,sum_mul]
  refine sum_congr rfl fun a ha => ?_
  rw [mul_sum,sum_mul]
  exact sum_congr rfl fun b hb => by
    simp only [(mem_filter.mp ha).2,(mem_filter.mp hb).2,offset,Int.cast_sub,Int.cast_add,
      Int.cast_natCast]

variable {p : ℕ} {β : Beta p}

theorem kept_phase (hr : ratioOK p β) (D : ℕ) :
    keptTone (target p) D = fun θ => ∑ k, β k * keptAt p D k θ := by
  funext θ
  simp only [keptTone,keptAt,keptForms_sum]
  rw [B22Finite.swapPair]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  rw [hr a ha b hb,sum_mul,sum_mul,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

lemma keptAt_cont (p D : ℕ) (k : ZMod (modulus p)) :
    Continuous (keptAt p D k) := forms_cont _ _ _

lemma kept_mass_one (p D : ℕ) (k : ZMod (modulus p)) :
    unitMass (fun θ => ‖keptAt p D k θ‖) ≤ (target p:ℝ)*logs (target p)^17 := by
  simp only [keptAt,keptForms,forms,wave,norm_mul (E _) _,E_norm,one_mul]
  have hl := logs_pos (target p)
  exact (series_cauchy _ _ _).trans ((mul_le_mul
    (Real.sqrt_le_sqrt (retain_dom (left_ok p k)).energy_le)
    (Real.sqrt_le_sqrt (retain_dom (right_ok p k)).energy_le)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans (Real.mul_self_sqrt (by positivity)).le)

theorem kept_mass (p : ℕ) [Fact p.Prime] (D : ℕ) :
    unitMass (fun θ => ‖keptTone (target p) D θ‖) ≤ 41*(target p:ℝ) * logs (target p)^18 := by
  obtain ⟨β,hr,hβ⟩ := beta_norm (p := p)
  have hi := (kept_period (target p) D).cont.norm
  have ht : Continuous (fun θ => ∑ k, ‖β k‖ * ‖keptAt p D k θ‖) :=
    continuous_finsetSum _ fun k _ => continuous_const.mul (keptAt_cont p D k).norm
  rw [unitMass]
  refine (intervalIntegral.integral_mono_on zero_le_one (hi.intervalIntegrable _ _)
    (ht.intervalIntegrable _ _) ?_).trans ?_
  · intro θ _
    rw [kept_phase hr]
    exact (norm_sum_le _ _).trans (sum_le_sum fun _ _ => (norm_mul _ _).le)
  rw [intervalIntegral.integral_finsetSum (f := fun k θ => ‖β k‖ * ‖keptAt p D k θ‖)
    (fun k _ => (continuous_const.mul (keptAt_cont p D k).norm).intervalIntegrable _ _)]
  have hl := logs_pos (target p)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right hβ
    (by positivity : 0 ≤ (target p:ℝ)*logs (target p)^17)).trans (le_of_eq (by ring)))
  rw [sum_mul]
  refine sum_le_sum fun k _ => ?_
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (kept_mass_one p D k) (norm_nonneg _)

lemma beta_bound {s : ZMod (modulus p) → ℂ} {C : ℝ}
    (hβ : (∑ k, ‖β k‖) ≤ 41*logs (target p)) (hc : 0 ≤ C) (h : ∀ k, ‖s k‖ ≤ C) :
    ‖∑ k, β k * s k‖ ≤ 41*logs (target p) * C := by
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hβ hc))
  rw [sum_mul]
  exact sum_le_sum fun k _ =>
    (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (h k) (norm_nonneg _))

end B22V2
end
end UnitRetainedPhase

/- Source unit Modulation.lean -/
section UnitModulation
noncomputable section
namespace B22V2
open Finset MeasureTheory
open scoped Classical

def modulate (δ : ℝ) (f : ℕ → ℂ) (x : ℕ) := f x * E ((x:ℝ)*δ)

lemma Dominated.modulated {n : ℕ} {f : ℕ → ℂ} (h : Dominated n f) (δ : ℝ) :
    Dominated n (modulate δ f) := by
  intro x hx
  rw [modulate,norm_mul,E_norm,mul_one]
  exact h x hx

lemma mod_series (n : ℕ) (δ θ : ℝ) (f : ℕ → ℂ) :
    series n f (θ+δ) = series n (modulate δ f) θ := by
  unfold series
  refine sum_congr rfl fun x _ => ?_
  rw [modulate,mul_add,E_add]
  ring

lemma mod_wide (n : ℕ) (δ : ℝ) (f g : ℕ → ℂ) :
    movedWide (forms n f g) n δ =
    wave n δ * wideForm n (modulate δ f) (modulate δ g) := by
  rw [movedWide,wideForm,bilinear,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with θ
  rw [forms,forms,mod_series,mod_series,wave,mul_add,E_add,wave,wave]
  ring

def twistKernel (p : ℕ) (δ : ℝ) (x y : ℕ) :=
  if passPair p x y then E ((offset (target p) x y:ℝ)*δ)*kernelW (target p) x y else 0

def twistedW (p : ℕ) (δ : ℝ) := contract (target p) (twistKernel p δ)

lemma mod_discrete (p : ℕ) (δ : ℝ) (f g : ℕ → ℂ) :
    discrete (target p) f g (twistKernel p δ) = wave (target p) δ *
      filteredForm (target p) (starred p (modulate δ f)) (starred p (modulate δ g)) := by
  rw [← star_contract,discrete,discrete,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases hp : passPair p x y
  · simp only [twistKernel,hp,ite_true,modulate,wave,offset,Int.cast_sub,Int.cast_add,Int.cast_natCast]
    rw [show ((x:ℝ)+y-target p)*δ = -(target p:ℝ)*δ + ((x:ℝ)*δ + (y:ℝ)*δ) by ring,
      E_add,E_add]
    ring
  · simp [twistKernel,hp]

lemma moved_kept_phase {p : ℕ} {β : Beta p} (hr : ratioOK p β) (D : ℕ) (δ : ℝ) :
    movedWide (keptTone (target p) D) (target p) δ =
      ∑ k, β k * movedWide (keptAt p D k) (target p) δ := by
  have hi (k : ZMod (modulus p)) : IntegrableOn (fun θ => β k * keptAt p D k (θ+δ))
      (unitWide (target p)) volume := in_unit_integrable (continuous_const.mul
        ((keptAt_cont p D k).comp (continuous_id'.add continuous_const))) Set.inter_subset_left
  rw [kept_phase hr,movedWide,integral_finsetSum _ (f := fun k θ => β k * keptAt p D k (θ+δ))
    (fun k _ => hi k)]
  exact sum_congr rfl fun k _ => integral_const_mul _ _

end B22V2
end
end UnitModulation

/- Source unit NearGate.lean -/
section UnitNearGate
/- The near window contains h=0, always with kernelW, hence J_W(0).
No complete coefficient at zero is introduced. -/
noncomputable section
namespace B22V2
open Finset Filter
open scoped Classical

def inWindow (n x y : ℕ) : Prop := (offset n x y).natAbs ≤ interiorGap n

def nearWide (p : ℕ) :=
  contract (target p) (fun x y => if passPair p x y ∧ inWindow (target p) x y
    then kernelW (target p) x y else 0)

lemma window_omitted {p x y : ℕ} (hw : inWindow (target p) x y) : ¬retained p x y := by
  intro h
  have ht := h.2
  unfold totalGate at ht
  dsimp only at ht
  unfold inWindow offset at hw
  omega

lemma spare_le (p : ℕ) :
    ‖supplement p - nearWide p‖ ≤ lineBill p + endBill (target p) := by
  rw [supplement,nearWide,contract_sub]
  apply (contract_le _ _).trans
  unfold lineBill endBill
  simp only [sum_filter,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have h := bill_nonneg (target p) i
  have h₁ : 0 ≤ (if pairIndex i ∈ mults (2 * target p) p then pairBill (target p) i else 0) := by
    split <;> first | assumption | exact le_rfl
  have h₂ : 0 ≤ (if endGap (target p) i then pairBill (target p) i else 0) := by
    split <;> first | assumption | exact le_rfl
  by_cases hm : passPair p i.1 i.2 ∧ inWindow (target p) i.1 i.2
  · have hs : passPair p i.1 i.2 ∧ ¬retained p i.1 i.2 := ⟨hm.1,window_omitted hm.2⟩
    rw [ite_eq_left hs,ite_eq_left hm,sub_self,norm_zero,mul_zero]
    exact add_nonneg h₁ h₂
  rw [ite_eq_right hm,sub_zero]
  by_cases he : passPair p i.1 i.2 ∧ ¬retained p i.1 i.2
  · rw [ite_eq_left he]
    change pairBill (target p) i ≤ _
    rcases lost_cover p hi he.2 with h' | h' | h'
    · rw [ite_eq_left h']
      exact le_add_of_nonneg_right h₂
    · exact (hm ⟨he.1,(mem_Icc.mp h').2⟩).elim
    · rw [ite_eq_left h']
      exact le_add_of_nonneg_left h₁
  · rw [ite_eq_right he,norm_zero,mul_zero]
    exact add_nonneg h₁ h₂

theorem saving_spare : LogSaving (fun p _ => supplement p - nearWide p) := by
  intro m
  apply saving_at (E := fun n => (4*widthConst+16/Real.pi)/logs n^(m+1)) _ (log_extra _ _)
  filter_upwards [lineBill_log (m+1),target_tendsto.eventually (endBill_log (m+1))] with p ha hb
  intro hp
  exact (spare_le p).trans ((add_le_add (ha hp) hb).trans (le_of_eq (by ring)))

theorem near_fourier {p : ℕ} (hg : interiorGap (target p) ≤ target p) :
    nearWide p = ∑ k : GateFreq (target p),
      swingCoeff (interiorGap (target p)) k * twistedW p (turn k) := by
  unfold nearWide twistedW contract
  rw [B22Finite.swapPair]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  by_cases h : passPair p a.1 b.1
  · simp only [twistKernel,h,ite_true,true_and,inWindow]
    have hw := swing_gate (mem_Icc.mp (pool_facts ha).1).2 (mem_Icc.mp (pool_facts hb).1).2 hg
    rw [show (if (offset (target p) a.1 b.1).natAbs ≤ interiorGap (target p)
        then kernelW (target p) a.1 b.1 else 0) =
      (if (offset (target p) a.1 b.1).natAbs ≤ interiorGap (target p) then (1:ℂ) else 0) *
        kernelW (target p) a.1 b.1 by simp only [ite_mul,one_mul,zero_mul],
      ← hw,sum_mul,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · simp [twistKernel,h]

end B22V2
end
end UnitNearGate

/- Source unit RetainedAway.lean -/
section UnitRetainedAway
noncomputable section
namespace B22V2
open Finset Filter
open scoped Classical

lemma high_norm {n B : ℕ} {F : ℝ → ℂ} (hF : ContPeriod F) (hw : WideRegular n) :
    ‖turnSum (highTurns n B) F‖ ≤
      turnPrice F (interiorGap n) n (highTurns n B) (Icc 1 (B₂ n)) := by
  rw [turnPrice,sum_comm]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
  rw [norm_mul,moved_unwrap hF hw,← mul_sum]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)

lemma turns_add (n B : ℕ) (F : ℝ → ℂ) :
    turnSum (n := n) univ F = turnSum (lowTurns n B) F + turnSum (highTurns n B) F :=
  (sum_filter_add_sum_filter_not _ _ _).symm

end B22V2
end
end UnitRetainedAway

/- Source unit TurnRestore.lean -/
section UnitTurnRestore
noncomputable section
namespace B22V2
open Finset Filter Topology
open scoped Classical

lemma decay_restore : LogDecay (fun n => 4*logs n*restorationRate n) := by
  have h : LogDecay restorationRate :=
    ((((logDecay_pow 82 (by norm_num : (0:ℝ)<1/24)).const_mul 36).add
    ((logDecay_pow 84 (by norm_num : (0:ℝ)<1/3)).const_mul (45*widthConst))).add
    ((logDecay_pow 10 (by norm_num : (0:ℝ)<1/192)).const_mul 6)).const_mul 41
  intro m
  apply ((h.const_mul 4) (m+1)).congr'
  filter_upwards with n
  rw [pow_succ]
  ring

end B22V2
end
end UnitTurnRestore

/- Source unit ShiftCount.lean -/
section UnitShiftCount
/- Control a *fixed* exceptional set throughout the enlarged frequency
   interval. The small and large moduli use moments 4 and 32, respectively.
   In both branches the same spikeCap as in the compact proof suffices. -/
noncomputable section
namespace B22Shift
open B22V2 B22Finite B22Direct Finset Filter
open scoped Classical

variable {n r h q K : ℕ} {V : ℝ} {a : ℕ → ℂ}

def Room (n K : ℕ) : Prop :=
   sparseConst 16 * logs n^(K*33+1028) ≤ sparseCoeff * (n:ℝ)^(1/960:ℝ)

lemma eventual_room (K : ℕ) : ∀ᶠ n : ℕ in atTop, Room n K := by
  filter_upwards [logs_tendsto.eventually (eventually_ge_atTop (sparseConst 16 / sparseCoeff)),
    logs_lt_power (by norm_num : (0:ℝ)<1/960) (K*33+1029)] with n hc hs
  have ht := (div_le_iff₀ coeff_pos).mp hc
  have hl := logs_pos n
  refine (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ logs n^(K*33+1028))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs coeff_pos.le)
  rw [show K*33+1029 = K*33+1028+1 by omega,pow_succ]
  exact le_of_eq (by ring)

lemma branch (hs : Room n K) (hq : (n:ℝ)^(1/24:ℝ) ≤ q) :
    sparseConst 16 * logs n^(K*(2*16+1)+3+((2*16)*(2*16)+1)) ≤ sparseMass n K q := by
  have he : (n:ℝ)^(1/960:ℝ) ≤ (q:ℝ)^(1/40:ℝ) := by
    refine le_trans ?_ (Real.rpow_le_rpow (by positivity) hq (by norm_num : (0:ℝ) ≤ 1/40))
    rw [←Real.rpow_mul (by positivity)]
    norm_num
  rw [show K*(2*16+1)+3+((2*16)*(2*16)+1) = K*33+1028 by omega]
  refine le_trans hs ?_
  rw [sparseMass]
  exact mul_le_mul (le_mul_of_one_le_right coeff_pos.le (one_le_pow₀ (logs_ge n)))
    he (by positivity) (mul_nonneg coeff_pos.le (pow_nonneg (logs_pos _).le _))

lemma short_range (hn : 1 ≤ n) (hv : 0 < V)
    (hq : (q:ℝ) ≤ (n:ℝ)^(1/24:ℝ)) (hV : V+1 ≤ (n:ℝ)^(5/12:ℝ)) :
    (q:ℝ)^2*(V+1) ≤ (n:ℝ)^(1/2:ℝ) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hq 2) hV (by positivity)
    (by positivity)).trans ?_
  rw [← Real.rpow_mul_natCast hn'.le,←Real.rpow_add hn']
  norm_num

lemma long_range (hn : 1 ≤ n) (hv : 0 < V)
    (hq : (q:ℝ) ≤ (n:ℝ)^(1/3:ℝ)) (hV : V+1 ≤ (n:ℝ)^(5/12:ℝ)) :
    (q:ℝ)^2*(V+1) ≤ (n:ℝ)^(6/5:ℝ) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hq 2) hV (by positivity)
    (by positivity)).trans ?_
  rw [← Real.rpow_mul_natCast hn'.le,←Real.rpow_add hn']
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)

theorem primitive (ha : SupportedDir a n 2 2 ((n:ℝ)^(1/4:ℝ))) (hs : Room n K)
    (hr : 0 < r) (hh : 0 < h) (hn : 1 ≤ n) (hv : 0 < V)
    (hq : (↑(r*h:ℕ):ℝ) ≤ (n:ℝ)^(1/3:ℝ))
    (hV : V+1 ≤ (n:ℝ)^(5/12:ℝ)) :
    ((primForbidden a n K r h V).card:ℝ) ≤
       ((r*h:ℕ):ℝ)^(2/5:ℝ) + divCount (r*h)^2 * sparseMass n K (r*h) := by
  have hpq := Nat.mul_pos hr hh
  have hst := sparseMass_pos n K hpq
  unfold primForbidden
  split
  · next he =>
    apply le_add_of_nonneg_of_le (by positivity)
    refine (union_card_real _ _).trans ?_
    have h₀ : divCount h ≤ divCount (r*h) :=
      divCount_dvd hpq.ne' (dvd_mul_left h r)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (divCount_nonneg _) h₀ 2) hst.le)
    refine le_trans (sum_le_sum fun k hk => union_card_real k.divisors
      (fun l => largeList (extracted a n l (k/l)) n r V (divCount l / logs n^K))) ?_
    refine divisor_double_bound hst.le (fun k hk l hl => ?_)
    have hp := Nat.pos_of_mem_divisors hl
    have hd := (Nat.le_of_dvd (Nat.pos_of_mem_divisors hk) (Nat.dvd_of_mem_divisors hl)).trans
      (Nat.le_of_dvd hh (Nat.dvd_of_mem_divisors hk))
    have ht := ha.extract hp (k/l)
    rcases le_total (↑(r*h:ℕ):ℝ) ((n:ℝ)^(1/24:ℝ)) with h₁ | h₂
    · exact (large_primitive ht (divCount_pos hp) K 2 hr hv
        (span_two hp hd hv (short_range hn hv h₁ hV))).trans (small_branch n K hpq)
    · exact (large_primitive ht (divCount_pos hp) K 16 hr hv
        (spike_span hr hp hd hv hq le_rfl he (long_range hn hv hq hV))).trans (branch hs h₂)
  · next he =>
    exact (prim_count hr).trans ((small_source hr hh he).trans (le_add_of_nonneg_right (by positivity)))

theorem count (ha : SupportedDir a n 2 2 ((n:ℝ)^(1/4:ℝ))) (hs : Room n K)
    (hq : 0 < q) (hn : 1 ≤ n) (hv : 0 < V)
    (hu : (q:ℝ) ≤ (n:ℝ)^(1/3:ℝ)) (hV : V+1 ≤ (n:ℝ)^(5/12:ℝ)) :
    ((spikes a n K V q).card:ℝ) ≤ spikeCap n K q := by
  unfold spikes
  refine (union_card_real _ _).trans ?_
  refine le_trans (sum_le_card_nsmul _ _ ((q:ℝ)^(2/5:ℝ)+divCount q^2*sparseMass n K q) ?_) ?_
  · intro r hr
    have hp := Nat.pos_of_mem_divisors hr
    have ht := Nat.div_pos (Nat.le_of_dvd hq (Nat.dvd_of_mem_divisors hr)) hp
    have he := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hr)
    refine (Nat.cast_le.mpr card_image_le).trans ?_
    have hl := primitive ha hs hp ht hn hv (by rw [he]; exact hu) hV
    rwa [he] at hl
  · rw [nsmul_eq_mul]
    unfold spikeCap divCount
    exact le_of_eq (by ring)

end B22Shift
end
end UnitShiftCount

/- Source unit ShiftEnergy.lean -/
section UnitShiftEnergy
/- The extension to τ has no factor 2π. The cutoff in the dual variable
   contains that factor and an additional margin independent of q. -/
noncomputable section
namespace B22Shift
open B22V2 B22Finite B22Direct Finset Filter
open B22Smooth (Band)
open scoped Classical

def time (n B : ℕ) : ℝ := 2 * (H n:ℝ) * logs n^B
def moveConst : ℝ := 16*Real.pi^3*(1+2^25)

lemma moveConst_pos : 0 < moveConst := by unfold moveConst; positivity

variable {n B j : ℕ} {I : Finset ℕ} {P : Band n}

lemma time_pos (h : MovedScale n B) : 1 ≤ time n B := by
  have hh : (1:ℝ) ≤ H n := by
    exact_mod_cast (cap_pos 0 h.toScaleGood).trans ((binCap_le n 0).trans (H_lower n))
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hh) (one_le_pow₀ (logs_ge _))

lemma time_le (n B : ℕ) : time n B ≤ movingSpan n B := by
  have hl := logs_pos n
  refine le_trans (le_mul_of_one_le_left (show 0 ≤ time n B by unfold time; positivity)
    (show 1 ≤ 2*Real.pi by linarith [Real.pi_gt_three])) ?_
  exact le_of_eq (by unfold time movingSpan; ring)

lemma freq_pos (h : MovedScale n B) : 0 < movingFreq n B :=
  zero_lt_one.trans_le (h.span_ge.trans h.span_le_freq)

lemma penalty (n B : ℕ) : 100 * (logs n * time n B) ≤ movingFreq n B := by
  have hl := logs_pos n
  have ht : 0 ≤ time n B := by unfold time; positivity
  rw [movingFreq,cutoffFreq,←mul_assoc]
  exact mul_le_mul (by linarith) (time_le n B) ht (by positivity)

lemma sweep_tail (h : MovedScale n B) (K : ℕ) :
    time n B * (1/movingFreq n B^(K+1))^2 ≤ (1/logs n^K)^2 := by
  have hl := logs_pos n
  have hv := freq_pos h
  have hp := zero_lt_one.trans_le (time_pos h)
  have hv' := (le_mul_of_one_le_left (mul_nonneg hl.le hp.le)
    (show (1:ℝ) ≤ 100 by norm_num)).trans (penalty n B)
  have hlv := (le_mul_of_one_le_right hl.le (time_pos h)).trans hv'
  have htv := (le_mul_of_one_le_left hp.le (logs_ge n)).trans hv'
  have ht := htv.trans (le_self_pow₀ ((time_pos h).trans htv) (by decide : 2 ≠ 0))
  rw [div_pow,one_pow,div_pow,one_pow,mul_one_div,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,pow_succ (movingFreq n B) K,mul_pow,mul_comm]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity)
    (pow_le_pow_left₀ hl.le hlv K) _) ht hp.le (by positivity)

lemma height_moved (h : MovedScale n B) (ha : Admissible P) (j : ℕ) :
    P.A*((binCap n j:ℝ)^2*movingFreq n B) ≤
      (binCap n j:ℝ)*n*logs n^(B+6) := by
  have hn := h.toScaleGood.real0
  have hv := freq_pos h
  have hq := cap_real n j
  have hh := ha.high.trans (B₂_le n)
  have he := (le_add_of_nonneg_right zero_le_one).trans h.freq_bound
  rw [show P.A*((binCap n j:ℝ)^2*movingFreq n B) =
    (binCap n j:ℝ)*(P.A*binCap n j*movingFreq n B) by ring,mul_assoc (↑(binCap n j):ℝ) (n:ℝ)]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul
    (mul_le_mul hh hq (Nat.cast_nonneg _) (by positivity)) he hv.le (by positivity)).trans ?_)
    (Nat.cast_nonneg _)
  rw [← Real.rpow_add hn,← mul_assoc,←Real.rpow_add hn]
  norm_num

theorem moved_average (h : MovedScale n B) (ha : Admissible P) (j : ℕ) (b : ℝ) :
    P.scale⁻¹ * ((2*P.len)^2 * average n (binCap n j) (movingFreq n B) P.B b) ≤
      moveConst*(binCap n j:ℝ)*n^2 * logs n^(B+40) * b^2 := by
  have hs := P.positive
  have hb := P.long.positive
  have hn := P.npos
  have hl := logs_pos n
  have hq : (1:ℝ) ≤ binCap n j := by exact_mod_cast cap_pos j h.toScaleGood
  have hu : P.len * (logs n^25 + (binCap n j:ℝ)^2*movingFreq n B/P.B * 2^25) ≤
      (1+2^25)*(binCap n j:ℝ)*n*logs n^(B+31) := by
    have he := (height_moved h ha j).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (logs_ge n) (by omega : B+6 ≤ B+31)) (by positivity))
    have hf := mul_le_mul (P.upper.trans (le_mul_of_one_le_left hn.le hq))
      (pow_le_pow_right₀ (logs_ge n) (by omega : 25 ≤ B+31)) (by positivity) (by positivity)
    rw [mul_add,show P.len*((binCap n j:ℝ)^2*movingFreq n B/P.B * 2^25) =
      P.A*((binCap n j:ℝ)^2*movingFreq n B)*2^25 by unfold Band.len; field_simp]
    exact (add_le_add hf (mul_le_mul_of_nonneg_right he
      (by positivity : (0:ℝ) ≤ 2^25))).trans (le_of_eq (by ring))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hu
    (by positivity : 0 ≤ 16*Real.pi^3*n*logs n^9*b^2)).trans (le_of_eq ?_))
  · unfold Band.scale average
    field_simp
    exact le_of_eq (by ring)
  · rw [moveConst,show B+40 = B+31+9 by omega,pow_add (logs n) (B+31) 9]
    ring

end B22Shift
end
end UnitShiftEnergy

/- Source unit ShiftQuiet.lean -/
section UnitShiftQuiet
noncomputable section
namespace B22Shift
open B22V2 B22Finite B22Direct Finset Filter
open B22Smooth (Band)
open scoped Classical

variable {n B j : ℕ} {I : Finset ℕ} {P : Band n}

lemma norm_48 (h : MovedScale n B) (ha : Admissible P) (hi : I ⊆ Icc 1 (binCap n j)) (K : ℕ) :
    P.scale⁻¹ * bandEnergy I (quietSet P K (movingFreq n B)) (sM P) (fun _ => movingFreq n B) ≤
      moveConst*(binCap n j:ℝ)*n^2 * logs n^(B+40) * (1/logs n^K)^2 := by
  have hv := freq_pos h
  have hb := cap_le (binCap_le n j) h.toScaleGood.nat1
  refine le_trans ?_ (moved_average h ha j (1/logs n^K))
  rw [fourier_energy]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    (inv_nonneg.mpr P.lengths.1.le)
  exact (sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ =>
    sum_nonneg fun _ _ => freqInt_nonneg _ _ _ hv.le _ _)).trans
    (weighted_average (long_support P) (quiet_control _ _ _ K _) hb hv)

lemma tail_49 (h : MovedScale n B) (j K : ℕ) (C : ℝ) :
    4*time n B*(C/movingFreq n B^(K+1))^2*(allConst*n^2*logs n^17) ≤
    (4*C^2*allConst)*(binCap n j:ℝ)*n^2 * logs n^(B+40) * (1/logs n^K)^2 := by
  have ha := allConst_pos
  have hl := logs_pos n
  have ht := zero_lt_one.trans_le (time_pos h)
  have hq : (1:ℝ) ≤ binCap n j := by exact_mod_cast cap_pos j h.toScaleGood
  have he := mul_le_mul ((pow_le_pow_right₀ (logs_ge n) (by omega : 17 ≤ B+40)).trans
    (le_mul_of_one_le_left (pow_nonneg hl.le _) hq))
    (sweep_tail h K) (by positivity) (by positivity)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ 4*C^2*allConst*n^2)).trans (le_of_eq (by ring)))
  exact le_of_eq (by ring)

lemma log_49 {m K B : ℕ} (hk : B+m+40 ≤ K) (n : ℕ) :
    logs n^(B+40)*(1/logs n^K)^2 ≤ 1/logs n^(2*m+30) := by
  have hl := logs_pos n
  rw [div_pow,one_pow,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul,←pow_add,←pow_mul]
  exact pow_le_pow_right₀ (logs_ge n) (by omega)

/-- Enlarging the range loses one power of the dyadic denominator, paid
    from the weighted overlap of the translates, not from a log saving. -/
theorem shifted_49 (B m K : ℕ) (hk : B+m+40 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n j : ℕ} {I : Finset ℕ} {P : Band n},
      MovedScale n B → Admissible P → I ⊆ Icc 1 (binCap n j) →
      bandEnergy I (quietSet P K (movingFreq n B)) (sP P) (fun _ => time n B) ≤
        C*(binCap n j:ℝ)*n^2/logs n^(2*m+30) := by
  obtain ⟨D,C,hD,hC,hg⟩ := truncation K
  have ha := allConst_pos
  have he := moveConst_pos
  refine ⟨D*moveConst + 4*C^2*allConst,by positivity,?_⟩
  intro n j I P h hp hi
  have ht := zero_lt_one.trans_le (time_pos h)
  have hu := (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left ht.le (logs_ge n))
    (by norm_num : (0:ℝ) ≤ 100)).trans (penalty n B)
  refine (hg n _ I _ P _ _ hi (binCap_le _ _) ht hu).trans ?_
  rw [div_eq_mul_inv D, mul_assoc D]
  refine (add_le_add (mul_le_mul_of_nonneg_left (norm_48 h hp hi K) hD.le)
    (tail_49 h j K C)).trans ?_
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (log_49 hk n)
    (by positivity : 0 ≤ (D*moveConst + 4*C^2*allConst)*(binCap n j:ℝ)*n^2)).trans
    (le_of_eq (by ring)))
  exact le_of_eq (by ring)

end B22Shift
end
end UnitShiftQuiet

/- Source unit ShiftMass.lean -/
section UnitShiftMass
/- The enlarged arcs need not be disjoint. Pack their positive masses
   with the larger radii 1/q before using the ordinary coefficient energy. -/
noncomputable section
namespace B22Shift
open B22V2 B22Finite B22Direct Finset Filter
open B22Smooth (Band)
open scoped Classical

variable {n B j q : ℕ} {I : Finset ℕ} {P : Band n}

lemma time_cap (h : MovedScale n B) (j : ℕ) :
    time n B * binCap n j ≤ n := by
  have hn := h.toScaleGood.real0
  have hh := ((time_le n B).trans h.span_le_freq).trans
    ((le_add_of_nonneg_right zero_le_one).trans h.freq_space)
  refine (mul_le_mul hh (cap_real n j) (Nat.cast_nonneg _) (by positivity)).trans ?_
  rw [←Real.rpow_add hn]
  exact Real.rpow_le_self_of_one_le h.toScaleGood.real1 (by norm_num)

lemma move_energy (P : Band n) [NeZero q] (T : ℝ) :
    (∫ t in -T..T, vectorMass univ (fun χ => sP P q χ t)) =
      (n:ℝ) * ∑ c ∈ reduced q, arcMass (fun x => ‖physical P x‖^2) ((c:ℝ)/q) (T/n) := by
  have hp := (physical_period P).cont
  have he (t : ℝ) : vectorMass univ (fun χ => sP P q χ t) =
      ∑ c ∈ reduced q, ‖physical P (t/n+(c:ℝ)/q)‖^2 :=
    analysis_energy q (fun θ => physical P (t/n+θ))
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (s := reduced q)
    (f := fun (c : ℕ) t => ‖physical P (t/n+(c:ℝ)/q)‖^2)
    (fun c _ => ((hp.comp (show Continuous (fun t : ℝ => t/n+(c:ℝ)/q) by fun_prop)).norm.pow
      2).intervalIntegrable _ _),mul_sum]
  refine sum_congr rfl fun c _ => ?_
  have hu := intervalIntegral.integral_comp_div (a := -T) (b := T)
    (fun t => ‖physical P (t+(c:ℝ)/q)‖^2) P.npos.ne'
  have ht := intervalIntegral.integral_comp_add_right (a := -(T/n)) (b := T/n)
    (fun x => ‖physical P x‖^2) ((c:ℝ)/q)
  rw [neg_add_eq_sub,add_comm (T/n)] at ht
  rw [neg_div,smul_eq_mul,ht] at hu
  exact hu

theorem shifted_53 (P : Band n) (h : MovedScale n B) (hi : I ⊆ Icc 1 (binCap n j)) :
    bandEnergy I (fun _ => univ) (sP P) (fun _ => time n B) ≤
      18*energyConst*(binCap n j:ℝ)*n^2 * logs n^17 := by
  have hp : PositivePeriod (fun θ => ‖physical P θ‖^2) :=
    ⟨(physical_period P).cont.norm.pow 2,fun θ => by simp only [(physical_period P).periodic θ],
      fun _ => sq_nonneg _⟩
  have hn := P.npos
  have he : unitMass (fun θ => ‖physical P θ‖^2) ≤ energyConst*n*logs n^17 := by
    unfold B22Direct.physical
    rw [series_parseval]
    exact coeff_energy P
  have hu := (hp.pack (binCap n j) zero_le_one).trans
    (mul_le_mul_of_nonneg_left he (by positivity))
  have hl := logs_pos n
  have hc := energyConst_pos
  have ht := zero_le_one.trans (time_pos h)
  have hq : (1:ℝ) ≤ binCap n j := by exact_mod_cast cap_pos j h.toScaleGood
  refine (band_total I (fun _ => univ) hi (fun _ => ht)).trans ?_
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hu hn.le).trans ?_)
  · rw [bandEnergy,mul_sum]
    refine sum_le_sum fun q hq' => ?_
    let _ : NeZero q := ⟨(show 0 < q from (mem_Icc.mp hq').1).ne'⟩
    have hv : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
    have hw : time n B/n ≤ 1/(q:ℝ) := by
      rw [div_le_div_iff₀ hn hv,one_mul]
      exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mem_Icc.mp hq').2) ht).trans (time_cap h j)
    rw [move_energy]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => hp.arc_mono _ (by positivity) hw) hn.le
  · have hb : (3:ℝ)+15*1*binCap n j ≤ 18*binCap n j := by linarith
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb
      (by positivity : 0 ≤ energyConst*n*logs n^17)) hn.le).trans (le_of_eq (by ring))

end B22Shift
end
end UnitShiftMass

/- Source unit ShiftDensity.lean -/
section UnitShiftDensity
noncomputable section
namespace B22Shift
open B22V2 B22Finite B22Direct Finset Filter MeasureTheory
open B22Smooth (Band)
open scoped Classical

variable {n p j K q B J m : ℕ} {I : Finset ℕ} {P P' : Band n}

structure Ready (n B K J m : ℕ) : Prop extends MovedScale n B where
  space : Room n K
  ratio : ∀ q : ℕ, 0 < q → q ≤ n → logs n^J ≤ (q:ℝ) →
    spikeCap n K q * (2*Real.sqrt (q:ℝ)) / q.totient ≤ 1/logs n^(m+20)

lemma eventual_ready (B : ℕ) (e : Level K J (m+20)) : ∀ᶠ n : ℕ in atTop, Ready n B K J m := by
  filter_upwards [eventual_moved B,eventual_room K,e.eventual_ratio] with n h h₁ h₂
  exact ⟨h,h₁,h₂⟩

theorem shifted_50 [Fact p.Prime] (hp : n = 2*p) (hd : Ready n B K J m)
    (ha : Admissible P) (hb : Admissible P') (hq : q ∈ bigDen n J) (t : ℝ) :
    ‖merged P P' q t‖ ≤ density P K (movingFreq n B) (logs n^(m+20)) q t +
      density P' K (movingFreq n B) (logs n^(m+20)) q t := by
  obtain ⟨hq0,hQ⟩ := mem_Icc.mp (big_subset n J hq)
  let _ : NeZero q := ⟨(show 0 < q from hq0).ne'⟩
  have hn := hd.toScaleGood.nat1
  have hu := (Nat.cast_le.mpr hQ).trans (B₂_le n)
  have he := hd.ratio q hq0 (hQ.trans (B₂_small hn)) (big_lower hq)
  have hv := freq_pos hd.toMovedScale
  have ht := capped_quiet (hQ.trans_lt (hd.toScaleGood.den_lt hp)) he
    (fun χ => sP P q χ t) (fun χ => sP P' q χ t) _ _
    (count ha.support hd.space hq0 hn hv hu hd.freq_space)
    (count hb.support hd.space hq0 hn hv hu hd.freq_space) (pow_pos (logs_pos _) _)
  rw [review_50,norm_mul,E_norm,one_mul]
  have eq_set (g : ℕ → ℂ) : (univ \ spikes g n K (movingFreq n B) q) =
      quiet g n K (movingFreq n B) q := by
    ext χ
    simp only [quiet,Finset.mem_sdiff]
  rw [← hp,eq_set (shortSide P),eq_set (shortSide P')] at ht
  exact ht

def spent (P : Band n) (K B m q : ℕ) :=
  ∫ t in -time n B..time n B, density P K (movingFreq n B) (logs n^(m+20)) q t

lemma sum_spent (P : Band n) (K B m : ℕ) (I : Finset ℕ) :
    (∑ q ∈ I, spent P K B m q) =
      logs n^(m+20)*bandEnergy I (quietSet P K (movingFreq n B)) (sP P) (fun _ => time n B) +
       2/logs n^(m+20)*bandEnergy I (fun _ => univ) (sP P) (fun _ => time n B) := by
  rw [bandEnergy,bandEnergy,mul_sum,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  have hi (S : (q : ℕ) → Finset (X q)) := (vector_cont S (sP_cont P q)).intervalIntegrable
    (-time n B) (time n B) (μ := volume)
  unfold spent density
  rw [intervalIntegral.integral_add ((hi (quietSet P K (movingFreq n B))).const_mul _)
    ((hi (fun _ => univ)).const_mul _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

lemma total_spent (h : MovedScale n B) (hi : I ⊆ Icc 1 (binCap n j))
    {C : ℝ} (hc : 0 < C) (hq : bandEnergy I (quietSet P K (movingFreq n B)) (sP P)
      (fun _ => time n B) ≤ C*(binCap n j:ℝ)*n^2/logs n^(2*m+30)) :
    (∑ q ∈ I, spent P K B m q) ≤
      (C+36*energyConst)*(binCap n j:ℝ)*n^2/logs n^(m+3) := by
  have hl := logs_pos n
  rw [sum_spent]
  refine (add_le_add (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ logs n^(m+20)))
    (mul_le_mul_of_nonneg_left (shifted_53 P h hi) (by positivity : 0 ≤ 2/logs n^(m+20)))).trans ?_
  rw [add_mul,add_mul,add_div]
  refine add_le_add ?_ (le_of_eq ?_)
  · refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity : 0 ≤ C*(binCap n j:ℝ)*n^2)
      (by positivity) (pow_le_pow_right₀ (logs_ge n) (by omega : m+3 ≤ m+10)))
    rw [show 2*m+30 = (m+20)+(m+10) by omega,pow_add (logs n) (m+20) (m+10)]
    exact le_of_eq (by field_simp)
  · rw [show m+20 = (m+3)+17 by omega,pow_add (logs n) (m+3) 17]
    field_simp
    ring

lemma arc_estimate [Fact p.Prime] (hp : n = 2*p) (hd : Ready n B K J m)
    (ha : Admissible P) (hb : Admissible P') (hq : q ∈ bigDen n J) :
    (n:ℝ)*arcCharge (form P P') q (movingRadius n B) ≤
      spent P K B m q + spent P' K B m q := by
  have h₁ := density_cont P K (movingFreq n B) (logs n^(m+20)) q
  have h₂ := density_cont P' K (movingFreq n B) (logs n^(m+20)) q
  have ht := intervalIntegral.integral_comp_div (a := -time n B) (b := time n B)
    (fun t => ‖numeratorWave (form P P') q t‖) P.npos.ne'
  rw [neg_div,smul_eq_mul] at ht
  change (n:ℝ)*arcCharge (form P P') q (time n B / n) ≤ _
  rw [arcCharge,←ht]
  change (∫ t in -time n B..time n B, ‖merged P P' q t‖) ≤ _
  refine (intervalIntegral.integral_mono_on (neg_le_self (zero_le_one.trans (time_pos hd.toMovedScale)))
    ((merged_cont P P' q).norm.intervalIntegrable _ _) ((h₁.add h₂).intervalIntegrable _ _)
    (fun t _ => shifted_50 hp hd ha hb hq t)).trans ?_
  exact le_of_eq (intervalIntegral.integral_add (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _))

end B22Shift
end
end UnitShiftDensity

/- Source unit ShiftLarge.lean -/
section UnitShiftLarge
noncomputable section
namespace B22Shift
open B22V2 B22Finite B22Direct Finset Filter
open B22Smooth (Band)
open scoped Classical

variable {n p K B J m : ℕ} {P P' : Band n}

lemma weighted_bin [Fact p.Prime] (hp : n = 2*p) (hd : Ready n B K J m)
    (ha : Admissible P) (hb : Admissible P') (j : ℕ)
    {C : ℝ} (hc : 0 < C)
    (hq : ∀ {R : Band n}, Admissible R →
      bandEnergy (qBin (bigDen n J) j) (quietSet R K (movingFreq n B)) (sP R) (fun _ => time n B) ≤
        C*(binCap n j:ℝ)*n^2/logs n^(2*m+30)) :
    turnPrice (form P P') (interiorGap n) n (lowTurns n B) (qBin (bigDen n J) j) ≤
      84*(C+36*energyConst)*n/logs n^(m+3) := by
  have hl := logs_pos n
  have hn := P.npos
  have hc' : (0:ℝ) < binCap n j := by exact_mod_cast cap_pos j hd.toScaleGood
  have hi := qBin_sub (big_subset n J) j
  have ha' := total_spent hd.toMovedScale hi hc (hq ha)
  have hb' := total_spent hd.toMovedScale hi hc (hq hb)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (add_le_add ha' hb')
    (by positivity : 0 ≤ 42/((binCap n j:ℝ)*n))).trans (le_of_eq (by field_simp; ring)))
  rw [turnPrice,←sum_add_distrib,mul_sum]
  refine sum_le_sum fun q hu => ?_
  have hv := (mem_filter.mp hu).1
  refine (low_charge hd.toMovedScale (big_subset n J hv) (mem_filter.mp hu).2
    (form_period P P').cont).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (arc_estimate hp hd ha hb hv)
    (by positivity : 0 ≤ 42/((binCap n j:ℝ)*n)))
  exact le_of_eq (by field_simp)

def upper (n B J : ℕ) (F : ℝ → ℂ) :=
  (jac n:ℂ)⁻¹ * sliceSum n B (bigDen n J) wholeSlice F

lemma upper_bound (hn : 1 ≤ n) (B J : ℕ) (F : ℝ → ℂ) :
    ‖upper n B J F‖ ≤ turnPrice F (interiorGap n) n (lowTurns n B) (bigDen n J) := by
  have hj := jac_pos hn
  rw [upper,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hj]
  exact (mul_le_mul_of_nonneg_left (whole_bound hn _ _ _) (inv_nonneg.mpr hj.le)).trans
    (inv_mul_cancel_left₀ hj.ne' _).le

/-- The factor binCap in (49) and (53) is canceled by the weighted
    multiplicity of the original translates, separately in each bin. -/
theorem upper_saving (B m K J : ℕ) (hk : B+m+40 ≤ K) (he : Level K J (m+20)) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop, ∀ (p : ℕ) [Fact p.Prime], n = 2*p →
      ∀ {P P' : Band n}, Admissible P → Admissible P' →
        ‖upper n B J (form P P')‖ ≤ D*n/logs n^(m+2) := by
  obtain ⟨C,hC,hq⟩ := shifted_49 B m K hk
  have hc := energyConst_pos
  refine ⟨168*(C+36*energyConst),by positivity,?_⟩
  filter_upwards [eventual_ready B he] with n hd
  intro p _ hp P P' ha hb
  have hn := hd.toScaleGood.nat1
  have hl := logs_pos n
  refine (upper_bound hn _ _ _).trans ?_
  rw [price_by_q hn (big_subset n J)]
  refine (sum_log_bound (by positivity : 0 ≤ 84*(C+36*energyConst)*n/logs n^(m+3))
    (fun j => weighted_bin hp hd ha hb j hC (fun h =>
      hq hd.toMovedScale h (qBin_sub (big_subset _ _) j)))).trans ?_
  exact le_of_eq (by rw [pow_succ _ (m+2)]; field_simp; ring)

end B22Shift
end
end UnitShiftLarge

/- Source unit ShiftArc.lean -/
section UnitShiftArc
/- The enlarged interval reaches n^(5/12), so the unshifted restriction
   T ≤ H cannot be imposed. Keep the short-length condition only. -/
noncomputable section
namespace B22Shift
open B22V2 B22Direct Finset Filter
open B22Smooth (Band)
open scoped Classical

variable {n q J d : ℕ} {C T a b : ℝ}

lemma time_length (hn : 1 ≤ n) (hT : T ≤ (n:ℝ)^(5/12:ℝ)) :
    T*(n:ℝ)^(1/4:ℝ) ≤ n := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine (mul_le_mul_of_nonneg_right hT (by positivity : 0 ≤ (n:ℝ)^(1/4:ℝ))).trans ?_
  rw [←Real.rpow_add (zero_lt_one.trans_le hn')]
  exact Real.rpow_le_self_of_one_le hn' (by norm_num)

lemma height_loss (hn : 1 ≤ n) (ht : logs n^(2*d) ≤ T) (hT : T ≤ (n:ℝ)^(5/12:ℝ))
    (hl : logs n^d ≤ (n:ℝ)^(1/24:ℝ)) :
    1/Real.sqrt T + Real.sqrt T/(n:ℝ)^(1/4:ℝ) ≤ 2/logs n^d := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp := logs_pos n
  have ht' := (pow_pos hp (2*d)).trans_le ht
  have h1 : logs n^d ≤ Real.sqrt T := by
    apply Real.le_sqrt_of_sq_le
    rw [←pow_mul,mul_comm d]
    exact ht
  have h2 : Real.sqrt T*logs n^d ≤ (n:ℝ)^(1/4:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt ht'.le]
    refine (mul_le_mul hT (pow_le_pow_left₀ (by positivity) hl 2) (by positivity)
      (by positivity)).trans ?_
    rw [←Real.rpow_mul_natCast hn'.le,←Real.rpow_add hn',←Real.rpow_mul_natCast hn'.le]
    norm_num
  have h3 : Real.sqrt T/(n:ℝ)^(1/4:ℝ) ≤ 1/logs n^d := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact h2
  exact (add_le_add (one_div_le_one_div_of_le (by positivity) h1) h3).trans
    (le_of_eq (by ring))

def PieceBound (n d : ℕ) (C : ℝ) := ∀ (a b T : ℝ) (P P' : Band n),
  logs n^(2*(d+8)) ≤ T → T ≤ (n:ℝ)^(5/12:ℝ) → a ≤ b →
  (∀ s ∈ Set.Icc a b, T ≤ |s| ∧ |s| ≤ 2*T) →
  ((n:ℝ)^(1/4:ℝ) ≤ 2*P.A ∧ P.A ≤ H n) →
  ((n:ℝ)^(1/4:ℝ) ≤ 2*P'.A ∧ P'.A ≤ H n) →
  ‖B22Smooth.arc P P' a b‖ ≤ C*n/logs n^d

theorem shifted_56 :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, ∀ᶠ n : ℕ in atTop, PieceBound n d C := by
  obtain ⟨C,hC,hg⟩ := B22Real.all_56
  refine ⟨2*C,by positivity,fun d => ?_⟩
  filter_upwards [eventual_scale,logs_lt_power (by norm_num : (0:ℝ)<1/24) (d+8)] with n h hl
  intro a b T P P' ht hT hab hs hP hQ
  have hn := h.real0
  have hh := time_length h.nat1 hT
  have hw := logs_pos n
  refine (hg n T ((n:ℝ)^(1/4:ℝ)) a b P P' ((one_le_pow₀ (logs_ge _)).trans ht)
    (by positivity) hab hs ⟨hP.1,B22Real.band_top h hP.2,hh⟩
    ⟨hQ.1,B22Real.band_top h hQ.2,hh⟩).trans ?_
  refine (mul_le_mul_of_nonneg_left (height_loss h.nat1 ht hT hl)
    (by positivity : 0 ≤ C*n*logs n^8)).trans (le_of_eq ?_)
  rw [pow_add _ d 8]
  field_simp

lemma segment [NeZero q] {P P' : Band n} (hp : Every.Proper P) (hp' : Every.Proper P')
    (hc : 0 < C) (h : PieceBound n d C)
    (ht : logs n^(2*(d+8)) ≤ T) (hT : T ≤ (n:ℝ)^(5/12:ℝ)) (hab : a ≤ b)
    (hs : ∀ s ∈ Set.Icc a b, T ≤ |s| ∧ |s| ≤ 2*T) :
    ‖(n:ℂ)⁻¹ * (∫ τ in a..b, merged P P' q τ)‖ ≤ (q:ℝ)^3 * (C*n/logs n^d) := by
  have hf := form_period P P'
  have hl := logs_pos n
  let M := C*n/logs n^d
  have hm : 0 ≤ M := by unfold M; positivity
  unfold merged
  rw [intervalIntegral.integral_finsetSum (s := B22V2.reduced q)
      (f := fun (c : ℕ) τ => form P P' (τ/n+(c:ℝ)/q))
      (fun c _ => (hf.cont.comp (show Continuous (fun τ : ℝ => τ/n+(c:ℝ)/q) by
        fun_prop)).intervalIntegrable _ _),mul_sum]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_card_nsmul (B22V2.reduced q) _ ((q:ℝ)^2*M) ?_).trans ?_
  · intro c _
    rw [split_arc,norm_mul,E_norm,one_mul]
    exact Every.classes_le (fun v w => h a b T _ _ ht hT hab hs
      (hp.twisted v c) (hp'.twisted w c))
  · rw [nsmul_eq_mul,show (q:ℝ)^3 = ↑q * (q:ℝ)^2 by ring,mul_assoc]
    have he : (B22V2.reduced q).card ≤ q := (card_le_card (filter_subset _ _)).trans (card_range _).le
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) (by positivity)

end B22Shift
end
end UnitShiftArc

/- Source unit ShiftEnds.lean -/
section UnitShiftEnds
noncomputable section
namespace B22Shift
open B22V2 B22Direct Finset
open B22Smooth (Band)
open scoped Classical

variable {n q d : ℕ} {C x T a b : ℝ} {P P' : Band n}

def normWave (P P' : Band n) (q : ℕ) (s : ℝ) :=
  (jac n:ℂ)⁻¹ * scaledWave n q (form P P') s

lemma norm_integral (P P' : Band n) (q : ℕ) (a b : ℝ) :
    (∫ s in a..b, normWave P P' q s) =
      (n:ℂ)⁻¹ * (∫ τ in a/(2*Real.pi)..b/(2*Real.pi), merged P P' q τ) := by
  have he (s : ℝ) : scaledWave n q (form P P') s = merged P P' q (s/(2*Real.pi)) := by
    rw [scaledWave,jac,numeratorWave,merged,
      show s/(2*Real.pi*n) = s/(2*Real.pi)/n by ring]
  have hπ : 0 < 2*Real.pi := by positivity
  have hπ' : ((2*Real.pi:ℝ):ℂ) ≠ 0 := by exact_mod_cast hπ.ne'
  unfold normWave
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_div
    (merged P P' q) hπ.ne',Complex.real_smul,jac,Complex.ofReal_mul,Complex.ofReal_natCast,
    mul_inv_rev, mul_assoc,inv_mul_cancel_left₀ hπ']

lemma scaled_piece [NeZero q] (hp : Every.Proper P) (hp' : Every.Proper P')
    (hc : 0 < C) (h : PieceBound n d C)
    (ht : centerSpan n (2*(d+8)) ≤ T) (hT : T ≤ (n:ℝ)^(5/12:ℝ)) (hab : a ≤ b)
    (hs : ∀ s ∈ Set.Icc a b, T ≤ |s| ∧ |s| ≤ 2*T) :
    ‖∫ s in a..b, normWave P P' q s‖ ≤ (q:ℝ)^3 * (C*n/logs n^d) := by
  have hπ : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
  have hπ' := zero_lt_one.trans_le hπ
  have h₁ : logs n^(2*(d+8)) ≤ T / (2*Real.pi) := by
    rw [le_div_iff₀ hπ',mul_comm]
    exact ht
  have h₂ := (div_le_self ((zero_le_one.trans (centerSpan_ge _ _)).trans ht) hπ).trans hT
  rw [norm_integral]
  refine segment hp hp' hc h h₁ h₂ (div_le_div_of_nonneg_right hab hπ'.le) ?_
  intro t ht'
  have hh := hs (t*(2*Real.pi))
    ⟨(div_le_iff₀ hπ').mp ht'.1,(le_div_iff₀ hπ').mp ht'.2⟩
  rw [abs_mul,abs_of_pos hπ'] at hh
  rw [div_le_iff₀ hπ',←mul_div_assoc,le_div_iff₀ hπ']
  exact hh

theorem end_charge [NeZero q] (hp : Every.Proper P) (hp' : Every.Proper P')
    (hc : 0 < C) (h : PieceBound n d C) (hx : |x| ≤ (n:ℝ)^(5/12:ℝ)) :
    ‖(jac n:ℂ)⁻¹ * (∫ s in clipped (centerSpan n (2*(d+8))) x..x, scaledWave n q (form P P') s)‖ ≤
      2*logs n*((q:ℝ)^3 * (C*n/logs n^d)) := by
  have hn₀ : 1 ≤ n := by exact_mod_cast P.npos
  have hn : (1:ℝ) ≤ n := by exact_mod_cast hn₀
  have h₁ := centerSpan_ge n (2*(d+8))
  have h₂ := hx.trans (Real.rpow_le_self_of_one_le hn (by norm_num))
  have hl := logs_pos n
  have hk : |x| ≤ (2:ℝ)^(Nat.log 2 n+1)*centerSpan n (2*(d+8)) :=
    h₂.trans ((show (n:ℝ) ≤ (2:ℝ)^(Nat.log 2 n+1) by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le).trans
        (le_mul_of_one_le_right (by positivity) h₁))
  have hf : Continuous (normWave P P' q) :=
    continuous_const.mul (scaled_cont (form_period P P').cont n q)
  rw [←intervalIntegral.integral_const_mul]
  refine (clipped_end hf (zero_lt_one.trans_le h₁)
    (by positivity : 0 ≤ (q:ℝ)^3*(C*n/logs n^d)) _ hk
    (fun T _ _ hT hT' => scaled_piece hp hp' hc h hT (hT'.trans hx))).trans ?_
  have hm := logRange_size n
  rw [logRange,card_range] at hm
  exact mul_le_mul_of_nonneg_right hm (by positivity)

end B22Shift
end
end UnitShiftEnds

/- Source unit ShiftSmall.lean -/
section UnitShiftSmall
noncomputable section
namespace B22Shift
open B22V2 B22Direct Finset Filter
open B22Smooth (Band)
open scoped Classical

variable {n B J d q : ℕ} {P P' : Band n} {C : ℝ}

lemma outer_estimate (hg : MovedScale n B)
    (hp : Every.Proper P) (hp' : Every.Proper P') (hc : 0 < C) (h : PieceBound n d C)
    {k : GateFreq n} (hk : k ∈ lowTurns n B) (hq : q ∈ Icc 1 (centerQ n J)) :
    ‖(jac n:ℂ)⁻¹ * outerSlice (2*(d+8)) q k (form P P')‖ ≤
      4*logs n*((logs n^J)^3*(C*n/logs n^d)) := by
  obtain ⟨hq0,hq'⟩ := mem_Icc.mp hq
  let _ : NeZero q := ⟨(show 0 < q from hq0).ne'⟩
  have hl := logs_pos n
  obtain ⟨hx,hy⟩ := turn_limits hg hq0 hk
  rw [outer_eq (form_period P P').cont,mul_sub]
  refine (norm_sub_le _ _).trans ((add_le_add
    (end_charge hp hp' hc h hy) (end_charge hp hp' hc h hx)).trans ?_)
  have hQ := (Nat.cast_le.mpr hq').trans (centerQ_le n J)
  refine le_trans (b := 4*logs n*((q:ℝ)^3*(C*n/logs n^d))) (le_of_eq (by ring)) ?_
  gcongr

def lower (n B J U : ℕ) (F : ℝ → ℂ) :=
  (jac n:ℂ)⁻¹ * sliceSum n B (Icc 1 (centerQ n J)) (outerSlice U) F

lemma lower_eq (n B J U : ℕ) (F : ℝ → ℂ) :
    lower n B J U F = sliceSum n B (Icc 1 (centerQ n J))
      (fun q k G => (jac n:ℂ)⁻¹ * outerSlice U q k G) F := by
  rw [lower,sliceSum,sliceSum,mul_sum]
  exact sum_congr rfl fun k _ => by rw [mul_left_comm,mul_sum]

def height (J m : ℕ) := 2*(m+4*J+4+8)

lemma lower_cost (C : ℝ) (n m J : ℕ) :
    4*logs n * (logs n^J*(4*logs n*((logs n^J)^3*(C*n/logs n^(m+4*J+4))))) =
      16*C*n/logs n^(m+2) := by
  have hl := logs_pos n
  rw [show m+4*J+4 = m+2+J*4+2 by omega,pow_add _ (m+2+J*4) 2,
    pow_add _ (m+2) (J*4),pow_mul _ J 4]
  field_simp
  ring

theorem lower_saving (B m J : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {P P' : Band n}, Every.Proper P → Every.Proper P' →
        ‖lower n B J (height J m) (form P P')‖ ≤ D*n/logs n^(m+2) := by
  obtain ⟨C,hC,h⟩ := shifted_56
  refine ⟨16*C,by positivity,?_⟩
  filter_upwards [eventual_moved B,h (m+4*J+4)] with n hg he
  intro P P' hp hq
  have hl := logs_pos n
  rw [lower_eq,height]
  exact (sliceSum_bound (J := J) (F := form P P')
    (I := fun q k G => (jac n:ℂ)⁻¹ * outerSlice (2*(m+4*J+4+8)) q k G)
    hg (by positivity : 0 ≤ 4*logs n*((logs n^J)^3*(C*n/logs n^(m+4*J+4))))
    (fun _ hk _ hq' => outer_estimate hg hp hq hC he hk hq')).trans (lower_cost C n m J).le

end B22Shift
end
end UnitShiftSmall

/- Source unit ShiftSplit.lean -/
section UnitShiftSplit
noncomputable section
namespace B22Shift
open B22V2 B22Direct Finset Filter
open B22Smooth (Band)
open scoped Classical

def sides (n B J U : ℕ) (F : ℝ → ℂ) := upper n B J F + lower n B J U F

theorem split_low {n J U : ℕ} (h : NestedCenter n J U)
    (B : ℕ) {F : ℝ → ℂ} (hF : ContPeriod F) :
    turnSum (lowTurns n B) F = sides n B J U F + closeToCenter n B J U F := by
  have hs : Icc 1 (centerQ n J) ⊆ Icc 1 (B₂ n) :=
    fun _ hx => mem_Icc.mpr ⟨(mem_Icc.mp hx).1,(mem_Icc.mp hx).2.trans h.den⟩
  have hj : (jac n:ℂ) ≠ 0 := by exact_mod_cast (jac_pos h.pos).ne'
  apply mul_left_cancel₀ hj
  rw [sides,upper,lower,closeToCenter,← mul_add,← mul_add,
    mul_inv_cancel_left₀ hj,turnSum,mul_sum,smallSliceSum,sliceSum,sliceSum,sliceSum,
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [bigDen,sum_sdiff_eq_sub hs,moved_unwrap hF h.wide]
  simp only [outerSlice,whole_moved h.pos,← mul_sum,sum_sub_distrib]
  ring

lemma linear_sides (n B J U : ℕ) : respects (sides n B J U) := by
  have hw (q : ℕ) (k : GateFreq n) : respects (wholeSlice q k) :=
    respects.scaled n q _ _
  have ht (q : ℕ) (k : GateFreq n) : respects (outerSlice U q k) :=
    (hw q k).sub (respects.scaled n q _ _)
  exact ((respects.slices B (bigDen n J) hw).mul _).add
    ((respects.slices B (Icc 1 (centerQ n J)) ht).mul _)

def logK (B m : ℕ) := B+m+40
def logJ (B m : ℕ) := 20*(logK B m*5+20+(m+23))

lemma level (B m : ℕ) : Level (logK B m) (logJ B m) (m+20) := by
  constructor <;> unfold logJ <;> omega

def outer (n B m : ℕ) :=
  sides n B (logJ B m) (height (logJ B m) m)

theorem pair (B m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ (p : ℕ) [Fact p.Prime], n = 2*p →
      ∀ {P P' : Band n}, Every.Proper P → Every.Proper P' →
        ‖outer n B m (form P P')‖ ≤ C*n/logs n^(m+2) := by
  obtain ⟨C₁,h₁,hg₁⟩ := upper_saving B m (logK B m) (logJ B m) le_rfl (level B m)
  obtain ⟨C₂,h₂,hg₂⟩ := lower_saving B m (logJ B m)
  refine ⟨C₁+C₂,by positivity,?_⟩
  filter_upwards [hg₁,hg₂] with n hu hl
  intro p _ hp P P' ha hb
  rw [outer,sides]
  exact (norm_add_le _ _).trans ((add_le_add (hu p hp ha.toAdmissible hb.toAdmissible)
    (hl ha hb)).trans (le_of_eq (by ring)))

end B22Shift
end
end UnitShiftSplit

/- Source unit ShiftRecover.lean -/
section UnitShiftRecover
/- Retain all dependence on d until the complete finite expansion has been
   folded. Constants, cutoffs and thresholds below are independent of d. -/
noncomputable section
namespace B22Shift
open B22V2 B22Direct Finset Filter
open B22Smooth (Band)
open scoped Classical

variable {n : ℕ} {z w : ℕ → ℂ}

lemma on_grid (hn : 1 ≤ n) (d : ℕ) (hz : PhaseOK z) (hw : PhaseOK w)
    {F : (ℝ → ℂ) → ℂ} (h : respects F) :
    F (keptForms n d z w) =
      ∑ x : Every.Tile n, ∑ y : Every.Tile n, Every.price x * Every.price y *
        F (form (Every.box d hz x) (Every.box d hw y)) := by
  let M := fun x : Every.Tile n × Every.Tile n => Every.price x.1 * Every.price x.2
  let G := fun x : Every.Tile n × Every.Tile n =>
    form (Every.box d hz x.1) (Every.box d hw x.2)
  have hg (x) : Continuous (G x) := (form_period _ _).cont
  have he : keptForms n d z w = fun θ => ∑ x, M x * G x θ := by
    funext θ
    rw [Fintype.sum_prod_type,keptForms,Every.restore_form hn hz hw]
  rw [he,h univ M G hg,Fintype.sum_prod_type]

lemma bill (n m : ℕ) (C : ℝ) :
    (64*logs n^4)^2*(C*n/logs n^(m+8+2)) =
      (4096*C)*n/logs n^(m+2) := by
  have hl := logs_pos n
  rw [show m+8+2 = m+2+8 by omega,pow_add _ (m+2) 8]
  field_simp
  ring

theorem on_phases (B m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℕ in atTop, p.Prime → ∀ (d : ℕ) (z w : ℕ → ℂ),
      PhaseOK z → PhaseOK w →
      ‖outer (target p) B (m+8) (keptForms (target p) d z w)‖ ≤
        C*(target p:ℝ)/logs (target p)^(m+2) := by
  obtain ⟨C,hC,hg⟩ := pair B (m+8)
  refine ⟨4096*C,by positivity,?_⟩
  filter_upwards [target_tendsto.eventually hg] with p h
  intro hp d z w hz hw
  let _ : Fact p.Prime := ⟨hp⟩
  have hn := target_pos p
  have hl := logs_pos (target p)
  have hi : respects (outer (target p) B (m+8)) := linear_sides _ _ _ _
  rw [on_grid hn d hz hw hi]
  refine (Every.price_pair Every.price (Every.price_sum hn)
    (by positivity : 0 ≤ C*(target p:ℝ)/logs (target p)^(m+8+2)) ?_).trans (bill _ _ _).le
  exact fun x y => h p rfl (Every.box_proper d hz x) (Every.box_proper d hw y)

theorem on_tone (B m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℕ in atTop, p.Prime → ∀ d : ℕ,
      ‖outer (target p) B (m+8) (keptTone (target p) d)‖ ≤
        (target p:ℝ)*(C/logs (target p)^(m+1)) := by
  obtain ⟨C,hC,hg⟩ := on_phases B m
  refine ⟨41*C,by positivity,?_⟩
  filter_upwards [hg] with p ht
  intro hp d
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨β,hr,hβ⟩ := beta_norm (p := p)
  have hi : respects (outer (target p) B (m+8)) := linear_sides _ _ _ _
  have hl := logs_pos (target p)
  rw [kept_phase hr,hi univ β (keptAt p d) (keptAt_cont p d)]
  refine (beta_bound hβ (by positivity : 0 ≤ C*(target p:ℝ)/logs (target p)^(m+2))
    (fun k => ht hp d _ _ (left_ok p k) (right_ok p k))).trans ?_
  exact le_of_eq (by rw [pow_succ _ (m+1)]; field_simp)

end B22Shift
end
end UnitShiftRecover

/- Source unit ShiftTone.lean -/
section UnitShiftTone
noncomputable section
namespace B22Shift
open B22V2 B22Direct Finset Filter
open scoped Classical


theorem high_saving (d : ℕ → ℕ) (m : ℕ) :
    primeBound (fun p _ => turnSum (highTurns (target p) (m+20))
      (keptTone (target p) (d (target p)))) (fun n => 164000/logs n^m) := by
  filter_upwards [target_tendsto.eventually (height_decay (m+20)),
    target_tendsto.eventually gap_le_n,target_tendsto.eventually eventual_wide] with p hh hg hw
  intro hp
  let _ : Fact p.Prime := ⟨hp⟩
  have hl := logs_pos (target p)
  have ht := kept_period (target p) (d (target p))
  refine (high_norm ht hw).trans ((price_high ht (target_pos p) hg hh).trans ?_)
  refine (mul_le_mul_of_nonneg_left (kept_mass p (d (target p))) (by positivity)).trans ?_
  exact le_of_eq (by rw [pow_add]; field_simp; ring)

end B22Shift
end
end UnitShiftTone

/- Source unit ShiftRestore.lean -/
section UnitShiftRestore
/- The depth below makes the long-product condition vacuous. No estimate
   for discarded terms is used, even in the near-offset contribution. -/
noncomputable section
namespace B22Shift
open B22V2 Finset Filter
open scoped Classical

def depth (n : ℕ) : ℕ :=
  if h : 1 < logs n then Classical.choose (B22Real.unchanged n h) else 0

lemma use_all {n : ℕ} (h : 1 < logs n) (z : ℕ → ℂ) :
    signal n z = retain n (depth n) z := by
  rw [depth,dite_eq_left h]
  exact (Classical.choose_spec (B22Real.unchanged n h)).2 z

def exactTurns (p : ℕ) :=
  turnSum (n := target p) univ (keptTone (target p) (depth (target p)))

variable {p : ℕ} [Fact p.Prime]

lemma transfer_one (P : 8 ≤ p) (hw : WideRegular (target p))
    (hy : 2 ≤ Y (target p)) (hm : UniformMass (target p)) (hl : 1 < logs (target p))
    (δ : ℝ) (k : ZMod (modulus p)) :
    ‖discrete (target p) (leftInput p k) (rightInput p k) (twistKernel p δ) -
      movedWide (keptAt p (depth (target p)) k) (target p) δ‖ ≤
        commonCost (target p) + starCost (target p) := by
  have hf := (left_dom p k).modulated δ
  have hg := (right_dom p k).modulated δ
  have hc := common_tail P hw hf.starredDom hg.starredDom
  have hs := star_removal hy hm hf hg
  rw [norm_sub_rev] at hc hs
  rw [mod_discrete,keptAt,keptForms,←use_all hl,←use_all hl,mod_wide,←mul_sub,
    norm_mul,wave,E_norm,one_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hc hs)

lemma transfer_twist (P : 8 ≤ p) (hw : WideRegular (target p))
    (hy : 2 ≤ Y (target p)) (hm : UniformMass (target p)) (hl : 1 < logs (target p)) (δ : ℝ) :
    ‖twistedW p δ - movedWide (keptTone (target p) (depth (target p))) (target p) δ‖ ≤
      (target p:ℝ)*restorationRate (target p) := by
  obtain ⟨β,hr,hb⟩ := beta_norm (p := p)
  rw [twistedW,contract_phase hr,moved_kept_phase hr,← sum_sub_distrib]
  simp only [← mul_sub]
  exact (beta_bound hb (add_nonneg (commonCost_nonneg _) (starCost_nonneg _))
    (transfer_one P hw hy hm hl δ)).trans (restoration_rate (target_pos p))

theorem transfer_all (P : 8 ≤ p) (hw : WideRegular (target p))
    (hy : 2 ≤ Y (target p)) (hm : UniformMass (target p)) (hl : 1 < logs (target p))
    (hg : interiorGap (target p) ≤ target p) :
    ‖nearWide p - exactTurns p‖ ≤
      (target p:ℝ)*(4*logs (target p)*restorationRate (target p)) := by
  have hu := (norm_nonneg _).trans (transfer_twist P hw hy hm hl 0)
  rw [near_fourier hg,exactTurns,turnSum,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans ?_
    ((mul_le_mul_of_nonneg_right (swing_budget (target_pos p) hg) hu).trans (le_of_eq (by ring))))
  rw [sum_mul]
  refine sum_le_sum fun k _ => ?_
  rw [← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_left (transfer_twist P hw hy hm hl (turn k)) (norm_nonneg _)

theorem no_discard : LogSaving (fun p _ => nearWide p - exactTurns p) := by
  refine saving_of_bound ?_ decay_restore
  filter_upwards [eventually_ge_atTop 8,target_tendsto.eventually eventual_wide,
    target_tendsto.eventually Y_large,target_tendsto.eventually eventual_uniform,
    target_tendsto.eventually (logs_tendsto.eventually (eventually_gt_atTop 1)),
    target_tendsto.eventually gap_le_n] with p P hw hy hm hl hg
  intro hp
  let _ : Fact p.Prime := ⟨hp⟩
  exact transfer_all P hw hy hm hl hg

end B22Shift
end
end UnitShiftRestore

/- Source unit ShiftFinish.lean -/
section UnitShiftFinish
noncomputable section
namespace B22Shift
open B22V2 B22Direct Finset Filter

def ordinaryJ (m : ℕ) := 20*((m+52)*5+20+(m+43))

lemma ordinary_plan (m : ℕ) :
    Every.Plan (m+52) (ordinaryJ m) m (Every.timeExponent (ordinaryJ m) m) := by
  refine ⟨⟨?_,?_⟩,by omega,le_rfl⟩ <;> unfold ordinaryJ <;> omega

end B22Shift
end
end UnitShiftFinish

/- Source unit PrimeFinite.lean -/
section UnitPrimeFinite
/- Finite identities for every prime, even below the validation threshold 8.
   For a closed scale gate there are no contributions, with or without
   projection. The unexpanded model F also vanishes for the same reason. -/
noncomputable section
namespace B22V2
open Finset
open scoped Classical

def ClosedScale (n : ℕ) : Prop :=
  ∀ a ∈ pool n, ∀ b ∈ pool n, selected n a b

theorem closedScale_of_log {n : ℕ} (hn : 1 ≤ n)
    (h : Real.log n / 12 ≤ (1 + Real.log n) ^ (3/50 : ℝ)) : ClosedScale n := by
  intro a ha b hb
  have pos : (0:ℝ) < n := by exact_mod_cast hn
  have lower {u : Atom} (hu : u ∈ pool n) : (n:ℝ)^(1/4:ℝ) ≤ (u.2.1:ℝ) := by
    have hlo := (mem_filter.mp (mem_sigma.mp (mem_sigma.mp hu).2).1).2.1
    have hs : B₁ n + 1 ≤ u.2.1 := hlo
    have hr : (B₁ n : ℝ) + 1 ≤ u.2.1 := by exact_mod_cast hs
    exact (Nat.lt_floor_add_one _).le.trans hr
  have upper {u : Atom} (hu : u ∈ pool n) : (u.2.1:ℝ) ≤ (n:ℝ)^(1/3:ℝ) :=
    (Nat.cast_le.mpr (mem_Icc.mp (pool_facts hu).2.1).2).trans
      (Nat.floor_le (Real.rpow_nonneg pos.le _))
  have hq : (n:ℝ)^(1/3:ℝ) ≤ Real.exp ((1 + Real.log n) ^ (3/50:ℝ)) * (n:ℝ)^(1/4:ℝ) := by
    rw [Real.rpow_def_of_pos pos, Real.rpow_def_of_pos pos, ← Real.exp_add, Real.exp_le_exp]
    linarith
  unfold selected
  exact (max_le (upper ha) (upper hb)).trans
    (hq.trans (mul_le_mul_of_nonneg_left (le_min (lower ha) (lower hb)) (Real.exp_pos _).le))

theorem closedScale_initial {n : ℕ} (hn : 1 ≤ n) (hl : Real.log n ≤ 12) : ClosedScale n := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact closedScale_of_log hn ((show Real.log n / 12 ≤ 1 by linarith).trans
    (Real.one_le_rpow (le_add_of_nonneg_right (Real.log_nonneg h)) (by norm_num)))

theorem ClosedScale.original {n : ℕ} (h : ClosedScale n) (u v : ℕ → ℕ → ℝ) :
    G n u v = 0 := by
  refine sum_eq_zero fun a ha => sum_eq_zero fun b hb => ?_
  exact ite_eq_right (not_not.mpr (h a ha b hb))

theorem exceptional_scale {X n : ℕ} (hX : 1 ≤ X) (h : n ∈ exceptional X) :
    (1 + Real.log n) ^ (3/50:ℝ) < Real.log n / 12 ∧ 12 < Real.log n := by
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hn : 1 ≤ n := hX.trans (mem_Icc.mp (mem_filter.mp (mem_filter.mp h).1).1).1
  have hF : 0 < ‖F n‖ := by
    have hl := Real.log_nonneg hx
    have hp : (0:ℝ) < X := zero_lt_one.trans_le hx
    exact (show 0 < (X : ℝ) / (2 * (1+Real.log X)) by positivity).trans_le (mem_filter.mp h).2
  have nh : ¬ClosedScale n := by
    intro hs
    have h₀ : F n = 0 := hs.original _ _
    simp [h₀] at hF
  exact ⟨lt_of_not_ge (fun hc => nh (closedScale_of_log hn hc)),
    lt_of_not_ge (fun hc => nh (closedScale_initial hn hc))⟩

theorem ClosedScale.no_raw {n : ℕ} (h : ClosedScale n) :
    independent n = 0 := by
  rw [independent_raw]
  refine sum_eq_zero fun a ha => sum_eq_zero fun b hb => ?_
  simp [raw, h a ha b hb]

variable {p : ℕ} [hp : Fact p.Prime] {β : Beta p} {γ : Gamma p}

theorem ClosedScale.no_terms (h : ClosedScale (target p)) (flag : Bool) :
    (∑ a ∈ active p, ∑ b ∈ active p, term p flag a b) = 0 := by
  refine sum_eq_zero fun a ha => sum_eq_zero fun b hb => ?_
  have s := h a (mem_filter.mp ha).1 b (mem_filter.mp hb).1
  simp [term, ratio, s]

omit hp in
theorem ClosedScale.no_physical (h : ClosedScale (target p)) (K : ℕ → ZMod p → ZMod p → ℂ) :
    physicalSum p K = 0 := by
  refine sum_eq_zero fun a ha => sum_eq_zero fun b hb => ?_
  have s := h a (mem_filter.mp ha).1 b (mem_filter.mp hb).1
  simp [mass, ratio, s]

theorem ClosedScale.both (h : ClosedScale (target p)) (hβ : ratioOK p β) (hγ : carryOK p γ) :
    independent (target p) = 0 ∧ fullBlock p β γ = 0 ∧ lastBlock p β γ ∅ = 0 := by
  refine ⟨h.no_raw, (recover_both false hβ hγ).trans (h.no_terms false), ?_⟩
  exact (empty_value hβ hγ).trans (h.no_terms true)

lemma closedScale_small (hp8 : p < 8) : ClosedScale (target p) := by
  have pp := hp.out.pos
  refine closedScale_initial (by unfold target; omega) ?_
  have hl := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
  have hr := Real.log_le_sub_one_of_pos (show (0:ℝ)<p by positivity)
  have ub : (p:ℝ) ≤ 7 := by exact_mod_cast (show p ≤ 7 by omega)
  rw [target,Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity)]
  linarith

theorem full_identity_all (hβ : ratioOK p β) (hγ : carryOK p γ) :
    independent (target p) = fullBlock p β γ := by
  rcases le_or_gt 8 p with hp8 | hp8
  · exact full_identity hp8 hβ hγ
  have h := (closedScale_small hp8).both hβ hγ
  exact h.1.trans h.2.1.symm

theorem projection_all_primes :
    projectedValue p = independent (target p) - principal p + correction p := by
  rcases le_or_gt 8 p with hp8 | hp8
  · exact projection_formula hp8
  have h := closedScale_small hp8
  rw [projectedValue, h.no_terms, h.no_raw, principal, correction, h.no_physical, h.no_physical]
  simp

theorem witnesses_all_primes (p : ℕ) [Fact p.Prime] :
    Witness p (fun _ _ S => S = ∅) := by
  obtain ⟨β, γ, hb, hg, hβ, hγ⟩ := gates p
  refine ⟨β, γ, ∅, hb, hg, hβ, hγ, full_identity_all hβ hγ, notMem_empty _, ?_, rfl⟩
  rw [card_empty, Nat.cast_zero]
  exact Real.rpow_nonneg (Nat.cast_nonneg _) _

end B22V2
end
end UnitPrimeFinite

/- Source unit EmptyEquivalence.lean -/
section UnitEmptyEquivalence
/- Exact reduction for the original quantifiers after imposing S = ∅.
   No estimate is assumed in the iff statements. -/
noncomputable section
namespace B22V2
open Finset B22Finite

def EmptyAt (p : ℕ) [Fact p.Prime] (e : ℝ) : Prop :=
  Witness p (fun β γ S => S = ∅ ∧ ‖lastBlock p β γ S‖ ≤ e * (target p : ℝ))

def physicalRemainder (p : ℕ) [Fact p.Prime] : ℂ :=
  independent (target p) - principal p + correction p

theorem empty_iff (p : ℕ) [Fact p.Prime] (e : ℝ) :
    EmptyAt p e ↔ ‖physicalRemainder p‖ ≤ e * (target p : ℝ) := by
  rw [physicalRemainder, ← projection_all_primes]
  constructor
  · rintro ⟨β,γ,S,_,_,hβ,hγ,_,_,_,rfl,b⟩
    rwa [empty_value hβ hγ] at b
  · intro b
    obtain ⟨β,γ,S,hb,hg,hβ,hγ,hf,h1,hc,rfl⟩ := witnesses_all_primes p
    refine ⟨β,γ,∅,hb,hg,hβ,hγ,hf,h1,hc,rfl,?_⟩
    rwa [empty_value hβ hγ]

def OnExceptions (E : ∀ p : ℕ, [Fact p.Prime] → ℝ → Prop) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ X₀ : ℕ, ∀ k n : ℕ, X₀ ≤ 2^k →
    n ∈ exceptional (2^k) → ∀ p : ℕ, ∀ hp : p.Prime, n = 2*p →
      letI : Fact p.Prime := ⟨hp⟩
      E p e

theorem frozen_empty_iff :
    FrozenEmpty ↔ OnExceptions (fun p _ e => ‖physicalRemainder p‖ ≤ e * (target p : ℝ)) := by
  have h : OnExceptions EmptyAt ↔ OnExceptions
      (fun p _ e => ‖physicalRemainder p‖ ≤ e * (target p : ℝ)) := by
    have eq : EmptyAt = fun (p : ℕ) (_ : Fact p.Prime) (e : ℝ) =>
        ‖physicalRemainder p‖ ≤ e * (target p : ℝ) := by
      funext p hp e
      exact propext (empty_iff p e)
    rw [eq]
  refine Iff.trans ?_ h
  change (∀ e : ℝ, 0 < e → ∃ X₀ : ℕ, ∀ k n : ℕ, X₀ ≤ 2^k →
    n ∈ exceptional (2^k) → ∀ p : ℕ, ∀ hp : p.Prime, n = 2*p →
      letI : Fact p.Prime := ⟨hp⟩
      ∃ (β : Beta p) (γ : Gamma p) (S : Finset (X p)),
        (∑ k, ‖β k‖) ≤ 2 + Real.log 37 + 3 * Real.log (B₂ (target p) : ℝ) ∧
        (∀ c ∈ range 2, (∑ l, ‖γ c l‖) ≤ 3 + Real.log (2*p+1 : ℕ)) ∧
        ratioOK p β ∧ carryOK p γ ∧ independent (target p) = fullBlock p β γ ∧
        1 ∉ S ∧ (S.card : ℝ) ≤ (n : ℝ) ^ (1/6 : ℝ) ∧
        S = ∅ ∧ ‖lastBlock p β γ S‖ ≤ e * (n : ℝ)) ↔ OnExceptions EmptyAt
  constructor
  · intro he e hpos
    obtain ⟨N,hN⟩ := he e hpos
    refine ⟨N,?_⟩
    rintro k _ hk hn p hp rfl
    exact hN k _ hk hn p hp rfl
  · intro he e hpos
    obtain ⟨N,hN⟩ := he e hpos
    refine ⟨N,?_⟩
    rintro k _ hk hn p hp rfl
    exact hN k _ hk hn p hp rfl

theorem frozen_empty_of_sublinear (H : Sublinear projectedValue) : FrozenEmpty := by
  apply frozen_empty_iff.mpr
  intro e he
  obtain ⟨N,hN⟩ := H e he
  refine ⟨N,?_⟩
  rintro k _ hk hn p hp rfl
  let _ : Fact p.Prime := ⟨hp⟩
  rw [physicalRemainder, ← projection_all_primes]
  exact hN p hp (hk.trans (mem_Icc.mp (mem_filter.mp (mem_filter.mp hn).1).1).1)

theorem finite_all_primes : FrozenFiniteAll := by
  change ∀ p : ℕ, ∀ hp : p.Prime,
    letI : Fact p.Prime := ⟨hp⟩
    Witness p (fun _ _ S => S = ∅)
  intro p hp
  let _ : Fact p.Prime := ⟨hp⟩
  exact witnesses_all_primes p

end B22V2
end
end UnitEmptyEquivalence

/- Source unit SmoothHarmonic.lean -/
section UnitSmoothHarmonic
/- A finite identity for the extra factor 1/r in the review, independent
of the core proof. No convergence of Euler products is needed. -/
noncomputable section
namespace B22Mob
open Finset
open scoped Classical

def supportedOn (r t : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ t → p ∣ r
def smoothSum (r X : ℕ) (f : ℕ → ℝ) :=
  ∑ t ∈ Icc 1 X, if supportedOn r t then f t else 0

lemma supported_one (t : ℕ) : supportedOn 1 t ↔ t = 1 := by
  constructor
  · intro h
    by_contra ht
    obtain ⟨p,hp,hpt⟩ := Nat.exists_prime_and_dvd ht
    exact hp.not_dvd_one (h p hp hpt)
  · rintro rfl p _ hd
    exact hd

lemma supported_prime {p : ℕ} (_hp : p.Prime) (r t : ℕ) :
    supportedOn (p*r) (p*t) ↔ supportedOn (p*r) t := by
  constructor
  · exact fun h q hq hd => h q hq (dvd_mul_of_dvd_right hd p)
  · intro h q hq hd
    rcases hq.dvd_mul.mp hd with hd|hd
    · exact dvd_mul_of_dvd_left hd r
    exact h q hq hd

lemma supported_skip {p t : ℕ} (hp : p.Prime) (ht : ¬ p ∣ t) (r : ℕ) :
    supportedOn (p*r) t ↔ supportedOn r t := by
  constructor
  · intro h q hq hd
    rcases hq.dvd_mul.mp (h q hq hd) with he|he
    · have he' := (Nat.prime_dvd_prime_iff_eq hq hp).mp he
      exact (ht (he' ▸ hd)).elim
    exact he
  exact fun h q hq hd => dvd_mul_of_dvd_right (h q hq hd) _

lemma smooth_eq_one (X : ℕ) (f : ℕ → ℝ) :
    smoothSum 1 X f = if 1 ≤ X then f 1 else 0 := by
  simp [smoothSum,supported_one]

lemma smooth_repeat {p : ℕ} (_hp : p.Prime) {r : ℕ} (hr : p ∣ r) (X : ℕ) (f : ℕ → ℝ) :
    smoothSum (p*r) X f = smoothSum r X f := by
  unfold smoothSum
  refine sum_congr rfl fun t _ => if_congr ?_ rfl rfl
  refine ⟨?_, fun h q hq hd => dvd_mul_of_dvd_right (h q hq hd) _⟩
  intro h q hq hd
  exact (hq.dvd_mul.mp (h q hq hd)).elim (fun hqp => hqp.trans hr) id

lemma smooth_step {p : ℕ} (hp : p.Prime) {r : ℕ} (hr : ¬p ∣ r) (X : ℕ) (f : ℕ → ℝ) :
    smoothSum (p*r) X f =
      smoothSum r X f + smoothSum (p*r) (X/p) (fun t => f (p*t)) := by
  have he := multiples X p hp.pos (fun t => if supportedOn (p*r) t then f t else 0)
  simp only [supported_prime hp] at he
  unfold smoothSum
  rw [← he,← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  by_cases ht : p ∣ t
  · have hx : ¬supportedOn r t := fun h => hr (h p hp ht)
    simp only [ht,ite_true,ite_eq_right hx,zero_add]
  · simp only [ite_eq_right ht,add_zero,supported_skip hp ht]

def smoothHarm (r X : ℕ) := smoothSum r X (fun t => harm (X/t)/t)

lemma smoothHarm_one (X : ℕ) : smoothHarm 1 X = harm X := by
  rw [smoothHarm,smooth_eq_one]
  cases X <;> simp [harm]

lemma smoothHarm_step {p : ℕ} (hp : p.Prime) {r : ℕ} (hr : ¬p ∣ r) (X : ℕ) :
    smoothHarm (p*r) X = smoothHarm r X + smoothHarm (p*r) (X/p) / p := by
  rw [smoothHarm,smooth_step hp hr]
  congr 1
  rw [smoothHarm,smoothSum,smoothSum,sum_div]
  apply sum_congr rfl
  intro t _
  rw [Nat.div_div_eq_div_mul,Nat.cast_mul]
  split
  · rw [div_div,mul_comm (t:ℝ)]
  · rw [zero_div]

/-- Formula (107) with a natural upper cutoff and every positive modulus. -/
theorem harmonic_identity (X : ℕ) :
    ∀ r : ℕ, 1 ≤ r → restricted X r = mu r/r * smoothHarm r (X/r) := by
  induction X using Nat.strong_induction_on with
  | ind X ih =>
    intro r hr
    by_cases hX : X < r
    · rw [restricted_large hX,Nat.div_eq_of_lt hX]
      simp [smoothHarm,smoothSum]
    by_cases he : r = 1
    · subst r
      simp [restricted_one,smoothHarm_one,mu]
    obtain ⟨p,hp,s,rfl⟩ := Nat.exists_prime_and_dvd he
    by_cases hs : p ∣ s
    · rw [restricted_square hp hs,mu_square hp (mul_dvd_mul_left p hs),zero_div,zero_mul]
    have hs' : 1 ≤ s := Nat.pos_of_ne_zero (by rintro rfl; simp at hr)
    have hpX := (Nat.le_of_dvd hr (dvd_mul_right p s)).trans (le_of_not_gt hX)
    have hy := Nat.div_lt_self (hp.pos.trans_le hpX) hp.one_lt
    have hd : X/p/(p*s) = X/(p*s)/p := by rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,mul_comm p]
    have hp' : (0:ℝ)<p := by exact_mod_cast hp.pos
    have ht : (0:ℝ)<s := by exact_mod_cast hs'
    rw [recurse hp hs,ih _ hy _ hr,ih _ hy _ hs',hd,Nat.div_div_eq_div_mul X p s,
      mu_prime hp hs,Nat.cast_mul,smoothHarm_step hp hs (X/(p*s))]
    field_simp
    ring

end B22Mob
end
end UnitSmoothHarmonic

/- Source unit SmoothWeight.lean -/
section UnitSmoothWeight
noncomputable section
namespace B22Mob
open Finset
open scoped Classical

def smoothWeight (r X : ℕ) := smoothSum r X (fun t => 1/√(t:ℝ))

lemma weight_nonneg (r X : ℕ) : 0 ≤ smoothWeight r X := by
  unfold smoothWeight smoothSum
  exact sum_nonneg fun t _ => by split <;> positivity

lemma weight_mono (r : ℕ) {X Y : ℕ} (h : X ≤ Y) : smoothWeight r X ≤ smoothWeight r Y :=
  sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right h) fun t _ _ => by split <;> positivity

lemma weight_step {p : ℕ} (hp : p.Prime) {r : ℕ} (hr : ¬p ∣ r) (X : ℕ) :
    smoothWeight (p*r) X =
      smoothWeight r X + (1/√(p:ℝ))*smoothWeight (p*r) (X/p) := by
  rw [smoothWeight,smooth_step hp hr]
  congr 1
  rw [smoothWeight,smoothSum,smoothSum,mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [Nat.cast_mul,Real.sqrt_mul (by positivity)]
  split <;> simp [mul_comm]

lemma weight_ratio {p : ℕ} (hp : p.Prime) : 1/√(p:ℝ) ≤ 3/4 := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have ht : (4:ℝ)/3 ≤ √(p:ℝ) :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  exact (div_le_iff₀ (by linarith : 0 < √(p:ℝ))).mpr (by linarith)

theorem smoothWeight_le (r X : ℕ) (hr : 1 ≤ r) : smoothWeight r X ≤ (r:ℝ)^2 := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases he : r = 1
    · subst r
      rw [smoothWeight,smooth_eq_one]
      split <;> norm_num
    obtain ⟨p,hp,s,rfl⟩ := Nat.exists_prime_and_dvd he
    have hs : 1 ≤ s := Nat.pos_of_ne_zero (by rintro rfl; simp at hr)
    have he := ih s (by nlinarith [hp.two_le]) hs
    have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hh : 4*(s:ℝ)^2 ≤ ((p*s:ℕ):ℝ)^2 := by
      rw [Nat.cast_mul,mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    refine le_trans ?_ hh
    by_cases hd : p ∣ s
    · rw [smoothWeight,smooth_repeat hp hd]
      exact he.trans (by linarith [sq_nonneg (s:ℝ)])
    have hx := mul_le_mul (weight_ratio hp) (weight_mono (p*s) (Nat.div_le_self X p))
      (weight_nonneg _ _) (by norm_num : (0:ℝ) ≤ 3/4)
    linarith [weight_step hp hd X]

end B22Mob
end
end UnitSmoothWeight

/- Source unit SmoothScale.lean -/
section UnitSmoothScale
noncomputable section
namespace B22V2
open Finset B22Mob Filter
open scoped Classical

lemma harm_absolute (X : ℕ) : |harm X| ≤ logs X := by
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (sum_one_div_le X))
  refine sum_le_sum fun d _ => ?_
  rw [abs_div,Nat.abs_cast]
  exact div_le_div_of_nonneg_right (mu_le d) (Nat.cast_nonneg _)

lemma U_small {n : ℕ} (hn : 1 ≤ n) : U n ≤ n :=
  Nat.floor_le_of_le (Real.rpow_le_self_of_one_le (by exact_mod_cast hn) (by norm_num))

lemma smooth_log {n r t : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (ht : 1 ≤ t)
    (hr' : (r:ℝ) ≤ (n:ℝ)^(1/192:ℝ)) (ht' : (t:ℝ) ≤ (n:ℝ)^(5/192:ℝ)) :
    logs n ≤ 33 * logs (U n / r / t) := by
  let Y := ⌊(n:ℝ)^(1/32:ℝ)⌋₊
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hy : (1:ℝ) ≤ Y := by
    have hh : 1 ≤ Y := Nat.le_floor (by
      rw [Nat.cast_one]
      exact Real.one_le_rpow (by exact_mod_cast hn) (by norm_num))
    exact_mod_cast hh
  have hy' : Y ≤ U n / r / t := by
    rw [Nat.div_div_eq_div_mul,Nat.le_div_iff_mul_le (Nat.mul_pos hr ht)]
    apply Nat.le_floor
    rw [Nat.cast_mul,Nat.cast_mul]
    refine (mul_le_mul (Nat.floor_le (by positivity : 0 ≤ (n:ℝ)^(1/32:ℝ)))
      (mul_le_mul hr' ht' (by positivity) (by positivity)) (by positivity) (by positivity)).trans ?_
    rw [← Real.rpow_add hn',← Real.rpow_add hn']
    norm_num
  have hi : (n:ℝ)^(1/32:ℝ) ≤ 2*Y := by
    have ht : (n:ℝ)^(1/32:ℝ) < (Y:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have hd := Real.log_le_log (by positivity) hi
  rw [Real.log_rpow hn',Real.log_mul (by norm_num) (by linarith)] at hd
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (logs_mono hy') (by norm_num : (0:ℝ) ≤ 33))
  unfold logs
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),Real.log_natCast_nonneg Y]

lemma smooth_tail {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t)
    (ht' : (n:ℝ)^(5/192:ℝ) ≤ (t:ℝ)) :
    (1:ℝ)/t ≤ 1/(n:ℝ)^(5/384:ℝ) * (1/√(t:ℝ)) := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hx : (n:ℝ)^(5/384:ℝ) ≤ √(t:ℝ) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    rw [← Real.rpow_mul_natCast hn'.le,show (5/384:ℝ)*↑(2:ℕ)=5/192 by norm_num]
    exact ht'
  have ht₀ : (0:ℝ)<t := by exact_mod_cast ht
  rw [div_mul_div_comm,one_mul]
  exact one_div_le_one_div_of_le (by positivity)
    ((mul_le_mul_of_nonneg_right hx (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt ht₀.le))

end B22V2
end
end UnitSmoothScale

/- Source unit SmoothTotient.lean -/
section UnitSmoothTotient
noncomputable section
namespace B22Mob
open Finset
open scoped Classical

def smoothRecip (r X : ℕ) := smoothSum r X (fun t => 1/t)

lemma recip_mono (r : ℕ) {X Y : ℕ} (h : X ≤ Y) : smoothRecip r X ≤ smoothRecip r Y :=
  sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right h) fun _ _ _ => by split <;> positivity

lemma recip_step {p : ℕ} (hp : p.Prime) {r : ℕ} (hr : ¬p ∣ r) (X : ℕ) :
    smoothRecip (p*r) X = smoothRecip r X + smoothRecip (p*r) (X/p) / p := by
  rw [smoothRecip,smooth_step hp hr]
  congr 1
  rw [smoothRecip,smoothSum,smoothSum,sum_div]
  refine sum_congr rfl fun t _ => ?_
  rw [Nat.cast_mul]
  split
  · rw [div_div,mul_comm (t:ℝ)]
  · rw [zero_div]

theorem smoothRecip_le (r X : ℕ) (hr : 1 ≤ r) : smoothRecip r X ≤ (r:ℝ)/r.totient := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases he : r = 1
    · subst r
      rw [smoothRecip,smooth_eq_one]
      split <;> norm_num
    obtain ⟨p,hp,s,rfl⟩ := Nat.exists_prime_and_dvd he
    have hs : 1 ≤ s := Nat.pos_of_ne_zero (by rintro rfl; simp at hr)
    have he := ih s (by nlinarith [hp.two_le]) hs
    have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hp₀ : (0:ℝ) < p := by linarith
    have hφ : (0:ℝ) < s.totient := by exact_mod_cast Nat.totient_pos.mpr hs
    by_cases hd : p ∣ s
    · rw [smoothRecip,smooth_repeat hp hd,Nat.totient_mul_of_dvd hd,
        Nat.cast_mul,Nat.cast_mul,mul_div_mul_left _ _ hp₀.ne']
      exact he
    have hx := div_le_div_of_nonneg_right (recip_mono (p*s) (Nat.div_le_self X p)) hp₀.le
    have hw := recip_step hp hd X
    rw [Nat.totient_mul_of_prime_of_not_dvd hp hd,Nat.cast_mul,Nat.cast_mul,
      Nat.cast_sub (by have := hp.two_le; omega),Nat.cast_one]
    have ht : smoothRecip (p*s) X * ((p:ℝ)-1) ≤ (s:ℝ)/s.totient * p := by
      linarith [mul_le_mul_of_nonneg_right (show smoothRecip (p*s) X ≤
        (s:ℝ)/s.totient + smoothRecip (p*s) X/p by linarith) hp₀.le,
        div_mul_cancel₀ (smoothRecip (p*s) X) hp₀.ne']
    rw [le_div_iff₀ (mul_pos (by linarith) hφ),← mul_assoc]
    exact (mul_le_mul_of_nonneg_right ht hφ.le).trans (le_of_eq (by field_simp))

end B22Mob
end
end UnitSmoothTotient

/- Source unit OrderRational.lean -/
section UnitOrderRational
/- Explicit order and the interval version of the rational short sum. -/
noncomputable section
namespace B22V2
open Finset B22Mob
open scoped Classical

lemma reduced_dvd {q : ℕ} (hq : 1 ≤ q) (j d : ℕ) :
    q / q.gcd j ∣ d ↔ q ∣ j*d := by
  have h := Nat.gcd_pos_of_pos_left j hq
  have hp := Nat.coprime_div_gcd_div_gcd h
  have he : q / q.gcd j ∣ j / q.gcd j * d ↔ q ∣ j*d := by
    rw [Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left _ _) h, ← mul_assoc,
      Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  exact ⟨fun hd => he.mp (dvd_mul_of_dvd_right hd _),
    fun hd => hp.dvd_of_dvd_mul_left (he.mpr hd)⟩

lemma rational_order {q : ℕ} (hq : 1 ≤ q) (j : ℕ) :
    orderOf (E ((j:ℝ)/q)) = q / q.gcd j := by
  let _ : NeZero q := ⟨by omega⟩
  have ho (d : ℕ) : orderOf (E ((j:ℝ)/q)) ∣ d ↔ q / q.gcd j ∣ d := by
    have e : E ((d:ℝ)*(j/q:ℝ)) = ZMod.stdAddChar ((j*d:ℕ) : ZMod q) := by
      rw [← Int.cast_natCast (R := ZMod q), ZMod.stdAddChar_coe]
      unfold E
      push_cast
      ring_nf
    rw [orderOf_dvd_iff_pow_eq_one,E_pow,e,← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := q)),
      ZMod.injective_stdAddChar.eq_iff,ZMod.natCast_eq_zero_iff,reduced_dvd hq]
  exact Nat.dvd_antisymm ((ho _).mpr dvd_rfl) ((ho _).mp dvd_rfl)

theorem rational_prefix {q : ℕ} (hq : 1 ≤ q) (U N c m : ℕ) :
    ‖first U N (E ((m:ℝ)*c/q)) + (N:ℂ) *
      (restricted U (q / q.gcd (m*c)) : ℂ)‖ ≤ (U:ℝ)*q := by
  have h : 0 < (q:ℝ) := by exact_mod_cast hq
  rw [← rational_order hq, Nat.cast_mul]
  apply first_error hq
  rw [E_pow,show (q:ℝ)*(m*c/q) = ((m*c:ℕ):ℝ) by push_cast; field_simp,E_nat]

theorem rational_interval {q : ℕ} (hq : 1 ≤ q) (U l b c m : ℕ) :
    ‖(∑ a ∈ Ioc l b, (short U a : ℂ) * E ((a:ℝ)*m*c/q)) +
      ((Ioc l b).card:ℂ) * (restricted U (q / q.gcd (m*c)) : ℂ)‖ ≤
    2*(U:ℝ)*q := by
  rcases le_total l b with h|h
  · let z := E ((m:ℝ)*c/q)
    let A : ℂ := restricted U (q / q.gcd (m*c))
    have hf : first U b z = first U l z +
        ∑ a ∈ Ioc l b, (short U a : ℂ) * E ((a:ℝ)*m*c/q) := by
      have hu : Icc 1 l ∪ Ioc l b = Icc 1 b := by
        ext a
        simp only [mem_union,mem_Icc,mem_Ioc]
        omega
      have hd : Disjoint (Icc 1 l) (Ioc l b) := by
        simp only [disjoint_left,mem_Icc,mem_Ioc]
        omega
      rw [first,← hu,sum_union hd,first]
      refine congrArg (_ + ·) (sum_congr rfl fun a _ => ?_)
      unfold z
      rw [E_pow,show (a:ℝ)*((m:ℝ)*c/q) = (a:ℝ)*m*c/q by ring]
    calc
      _ = ‖(first U b z + b*A) - (first U l z + l*A)‖ := by
        rw [hf,Nat.card_Ioc,Nat.cast_sub h]
        change ‖_ + _ * A‖ = _
        congr 1
        ring
      _ ≤ _ := (norm_sub_le _ _).trans
        ((add_le_add (rational_prefix hq U b c m) (rational_prefix hq U l c m)).trans
          (le_of_eq (by ring)))
  · rw [Ioc_eq_empty_of_le h,sum_empty,card_empty,Nat.cast_zero,zero_mul,zero_add,norm_zero]
    positivity

end B22V2
end
end UnitOrderRational

/- Source unit TiltedInterval.lean -/
section UnitTiltedInterval
/- Abel summation applied only to the zero-main-term error. -/
noncomputable section
namespace B22V2
open Finset B22Mob
open scoped Classical

theorem tilted_error {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) (U l b c m : ℕ)
    (τ : ℝ) (hm : b*m ≤ n) :
    ‖(∑ a ∈ Ioc l b, (short U a : ℂ)*E ((a:ℝ)*m*((c:ℝ)/q+τ/n))) +
      (restricted U (q / q.gcd (m*c)) : ℂ) *
        ∑ a ∈ Ioc l b, E ((a:ℝ)*m*τ/n)‖ ≤
    (2 + 4*Real.pi*|τ|) * (U * (q:ℝ)) := by
  let z := E ((m:ℝ)*c/q)
  let v := E ((m:ℝ)*τ/n)
  let A : ℂ := restricted U (q / q.gcd (m*c))
  let g := fun a : ℕ => if a = 0 then (0:ℂ) else (short U a : ℂ) * z^a + A
  have hg (i : ℕ) (_ : i ≤ b) :
      ‖∑ j ∈ range (i+1), g j‖ ≤ U * (q:ℝ) := by
    have he : (∑ j ∈ range (i+1), g j) = first U i z + i*A := by
      have hs : range (i+1) = insert 0 (Icc 1 i) := by ext x; simp; omega
      rw [hs,sum_insert (by simp),show g 0 = 0 by simp [g],zero_add]
      have hf : (∑ j ∈ Icc 1 i, A) = i*A := by simp [Nat.card_Icc]
      rw [← hf,first,← sum_add_distrib]
      exact sum_congr rfl fun j hj => ite_eq_right (Nat.ne_of_gt (mem_Icc.mp hj).1)
    rw [he]
    exact rational_prefix hq U i c m
  have hv : ‖v‖ = 1 := E_norm _
  have hv' (i : ℕ) : ‖v^i‖ ≤ 1 := by simp [norm_pow,hv]
  have hd (i : ℕ) : ‖v^(i+1) - v^i‖ ≤ ‖v-1‖ := by
    rw [pow_succ,← mul_sub_one,norm_mul,norm_pow,hv,one_pow,one_mul]
  have h := abel_bound (l := l) (f := fun i => v^i) (by positivity) (norm_nonneg (v-1)) hv' hd hg
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hτ : b * ‖v-1‖ ≤ 4*Real.pi*|τ| := by
    apply (mul_le_mul_of_nonneg_left (E_small _) (Nat.cast_nonneg b)).trans
    rw [abs_div,abs_mul,abs_of_pos hp,abs_of_nonneg (Nat.cast_nonneg m)]
    have hm' : (b:ℝ)*m ≤ n := by exact_mod_cast hm
    calc
      _ = (4*Real.pi*|τ|) * ((b:ℝ)*m/n) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one hp).mpr hm')
  apply le_trans (le_of_eq (congrArg norm ?_))
    (h.trans (mul_le_mul_of_nonneg_right (add_le_add_right hτ _) (by positivity)))
  rw [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hi0 : i ≠ 0 := Nat.ne_of_gt (Nat.zero_le l |>.trans_lt (mem_Ioc.mp hi).1)
  simp only [g,hi0,ite_false,A,v,z,E_pow]
  rw [show (i:ℝ)*m*((c:ℝ)/q+τ/n) = i*(m*c/q)+i*(m*τ/n) by ring,
    show (i:ℝ)*m*τ/n = i*(m*τ/n) by ring,E_add]
  ring

theorem tilted_bound {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) (U l b c m : ℕ)
    (τ : ℝ) (hm : b*m ≤ n) :
    ‖∑ a ∈ Ioc l b, (short U a : ℂ)*E ((a:ℝ)*m*((c:ℝ)/q+τ/n))‖ ≤
    (Ioc l b).card * |restricted U (q / q.gcd (m*c))| +
      (2 + 4*Real.pi*|τ|) * (U * (q:ℝ)) := by
  let F := ∑ a ∈ Ioc l b, (short U a : ℂ)*E ((a:ℝ)*m*((c:ℝ)/q+τ/n))
  let P := ∑ a ∈ Ioc l b, E ((a:ℝ)*m*τ/n)
  let A : ℂ := restricted U (q / q.gcd (m*c))
  have he := norm_sub_le (F + A*P) (A*P)
  rw [add_sub_cancel_right] at he
  rw [add_comm ((Ioc l b).card * |restricted U (q / q.gcd (m*c))|) _]
  refine he.trans (add_le_add (tilted_error hq hn U l b c m τ hm) ?_)
  rw [norm_mul,mul_comm,Complex.norm_real,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  simp [E_norm]

end B22V2
end
end UnitTiltedInterval

/- Source unit FifthGcd.lean -/
section UnitFifthGcd
noncomputable section
namespace B22Fifth
open Finset B22V2 B22Mob Filter
open scoped Classical

variable {n q c m d a : ℕ} {C : ℝ}

def average (n q m : ℕ) : ℝ := - restricted (U n) (q / q.gcd m)

end B22Fifth
end
end UnitFifthGcd

/- Source unit FifthChord.lean -/
section UnitFifthChord
/- Preserve one full factor 1/(1+|τ|) in the main term. -/
noncomputable section
namespace B22Fifth
open Finset B22V2 Filter

variable {n m l r : ℕ} {τ : ℝ}

lemma chord_abs {x : ℝ} (hx : |x| ≤ 1/2) : 4*|x| ≤ ‖E x-1‖ := by
  have h := chord_real (abs_nonneg x) (by linarith : |x| ≤ 1)
  rw [min_eq_left (by linarith : |x| ≤ 1-|x|)] at h
  rcases le_total 0 x with e|e
  · simpa only [abs_of_nonneg e] using h
  · refine h.trans_eq ?_
    rw [abs_of_nonpos e,← mul_one ‖E (-x)-1‖,← E_norm x,← norm_mul,sub_mul,
      ← E_add,neg_add_cancel,one_mul,show E 0 = 1 by simp [E],norm_sub_rev]

lemma cancel_small {A x : ℝ} (hp : 0 < (n:ℝ)) (hm : 0 < (m:ℝ))
    (hl : A ≤ (n:ℝ)/m) (hg : A * (4*|x|) ≤ 2) (he : x = (m:ℝ)*τ/n) :
    A ≤ 2*((n:ℝ)/m)/(1+|τ|) := by
  rw [he,abs_div,abs_mul,abs_of_pos hp,abs_of_pos hm] at hg
  have ht : A*|τ| ≤ (n:ℝ)/m := by
    rw [le_div_iff₀ hm]
    rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hp] at hg
    nlinarith
  rw [le_div_iff₀ (by positivity),mul_add,mul_one]
  linarith

theorem small_geom (hn : 1 ≤ n) (hm : 1 ≤ m) (hr : r*m ≤ n)
    (ht : |(m:ℝ)*τ/n| ≤ 1/2) :
    ‖∑ j ∈ Ioc l r, E ((j:ℝ)*m*τ/n)‖ ≤ 2*((n:ℝ)/m)/(1+|τ|) := by
  let x := (m:ℝ)*τ/n
  have h (j : ℕ) : E ((j:ℝ)*m*τ/n) = E x^j := by rw [E_pow]; unfold x; ring_nf
  simp_rw [h]
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  apply cancel_small (x := x) hp hm' _ _ rfl
  · refine (norm_sum_le _ _).trans ?_
    simp only [norm_pow,E_norm,one_pow,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ioc]
    rw [le_div_iff₀ hm']
    exact_mod_cast (Nat.mul_le_mul_right m (Nat.sub_le r l)).trans hr
  · refine (mul_le_mul_of_nonneg_left (chord_abs ht) (norm_nonneg _)).trans ?_
    refine geom_interval (fun j hj => (Nat.zero_le l).trans_lt (mem_Ioc.mp hj).1) ?_ x
    intro i j k hi hj hl hr
    exact mem_Ioc.mpr ⟨(mem_Ioc.mp hl).1.trans_le hi,hj.trans (mem_Ioc.mp hr).2⟩

lemma small_phase (hn : 1 ≤ n) (hm : m ∈ mRange n) (ht : 2*|τ| ≤ B₁ n) :
    |(m:ℝ)*τ/n| ≤ 1/2 := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have he : (m:ℝ) * B₁ n ≤ n := by
    exact_mod_cast (Nat.mul_le_mul_right (B₁ n) (mem_Ioc.mp hm).2).trans
      (Nat.div_mul_le_self n (B₁ n))
  rw [abs_div,abs_mul,abs_of_pos hp,abs_of_nonneg (Nat.cast_nonneg m),
    div_le_div_iff₀ hp (by norm_num),one_mul]
  exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg m)).trans he)

lemma phase_room (T : ℕ) : ∀ᶠ n : ℕ in atTop, 2*logs n^T ≤ B₁ n := by
  filter_upwards [logs_lt_power (by norm_num : (0:ℝ)<1/8) T,
    logs_lt_power (by norm_num : (0:ℝ)<1/8) 1,logs_tendsto.eventually (eventually_ge_atTop 4),
    eventually_ge_atTop 1] with n ht hh hl hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [pow_one] at hh
  have h := mul_le_mul (hl.trans hh) ht (by positivity : 0 ≤ logs n^T) (by positivity)
  rw [← Real.rpow_add hp,show (1/8:ℝ)+1/8=1/4 by norm_num] at h
  have hu : (n:ℝ)^(1/4:ℝ) < (B₁ n:ℝ)+1 := Nat.lt_floor_add_one _
  linarith [one_le_pow₀ (logs_ge n) (n := T)]

end B22Fifth
end
end UnitFifthChord

/- Source unit FifthSlice.lean -/
section UnitFifthSlice
/- A reusable polarisation of the unstarred sum after merging the
   strict ratio gate. Both the constant mean and the remainder fit. -/
noncomputable section
namespace B22Fifth
open Finset B22V2 B22Mob
open scoped Classical

abbrev Wave := ℕ → ℕ → ℂ

def Seg (n m : ℕ) (f : Wave) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ l r : ℕ, r*m ≤ n → ‖∑ a ∈ Ioc l r, f m a‖ ≤ B

def line (n m b : ℕ) (f : Wave) (P : ℕ → Prop) : ℂ :=
  ∑ a ∈ aRange n m, if P (a*m) ∧ apart n a b then (R n a m : ℂ) * f m a else 0

variable {n m : ℕ} {B : ℝ} {f : Wave}

lemma band_estimate (hs : Seg n m f B) (P : ℕ → Prop) (hP : IntervalOn P) :
    ‖∑ a ∈ aRange n m, if P a then f m a else 0‖ ≤ B := by
  rw [← sum_filter]
  let s := (aRange n m).filter P
  change ‖∑ a ∈ s, _‖ ≤ _
  by_cases h : s.Nonempty
  · have prop (x : ℕ) : x ∈ s ↔
        (B₁ n < x ∧ x ≤ min (B₂ n) (n/m)) ∧ P x := by simp only [s,aRange,mem_filter,mem_Ioc]
    have hpos (x : ℕ) (hx : x ∈ s) : 0 < x := (Nat.zero_le _).trans_lt ((prop x).mp hx).1.1
    have hc : IntervalOn (· ∈ s) := by
      intro x y z hxy hyz hx hz
      rw [prop] at hx hz ⊢
      exact ⟨⟨hx.1.1.trans_le hxy,hyz.trans hz.1.2⟩,hP hxy hyz hx.2 hz.2⟩
    have hm := ((prop _).mp (s.max'_mem h)).1.2.trans (min_le_right _ _)
    rw [interval_eq h hpos hc]
    exact hs.2 _ _ ((Nat.mul_le_mul_right m hm).trans (Nat.div_mul_le_self n m))
  · rw [not_nonempty_iff_eq_empty.mp h,sum_empty,norm_zero]
    exact hs.1

lemma two_pieces (hs : Seg n m f B) (b j v : ℕ) (P : ℕ → Prop) (hP : IntervalOn P) :
    ‖∑ a ∈ aRange n m, if (P (a*m) ∧ apart n a b) ∧ (D n a < j ∧ D n a < v)
          then f m a else 0‖ ≤ 2 * B := by
  let base := fun a : ℕ => P (a*m) ∧ cap n < a * min j v ^ 2
  have hbase : IntervalOn base := by
    intro x y z hxy hyz hx hz
    exact ⟨hP (Nat.mul_le_mul_right _ hxy) (Nat.mul_le_mul_right _ hyz) hx.1 hz.1,
      hx.2.trans_le (Nat.mul_le_mul_right _ hxy)⟩
  let lo := fun a : ℕ => base a ∧ cutRatio n * (a:ℝ) < b
  let hi := fun a : ℕ => base a ∧ cutRatio n * (b:ℝ) < a
  have hlo : IntervalOn lo := by
    intro x y z hxy hyz hx hz
    have hp : 0 ≤ cutRatio n := (zero_le_one.trans (cutRatio_ge _))
    exact ⟨hbase hxy hyz hx.1 hz.1,
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hyz) hp) hz.2⟩
  have hhi : IntervalOn hi := by
    intro x y z hxy hyz hx hz
    exact ⟨hbase hxy hyz hx.1 hz.1,hx.2.trans_le (Nat.cast_le.mpr hxy)⟩
  rw [two_mul]
  apply le_trans _ (add_le_add (band_estimate hs lo hlo)
    (band_estimate hs hi hhi))
  apply le_trans _ (norm_add_le _ _)
  rw [← sum_add_distrib]
  apply le_of_eq
  congr 1
  refine sum_congr rfl fun a ha => ?_
  have ha' := (Nat.zero_le _).trans_lt (mem_Ioc.mp ha).1
  have hD : (D n a < j ∧ D n a < v) ↔ cap n < a * min j v ^ 2 :=
    B22Finite.varying_truncation ha'
  simp only [hD,lo,hi,base,apart]
  by_cases h : cutRatio n * (a:ℝ) < b
  · simp [h,apart_exclusive _ _ _ h]
  · simp [h,and_assoc,and_left_comm,and_comm]

lemma line_eq (n m b : ℕ) (f : Wave) (P : ℕ → Prop) :
    line n m b f P =
    ∑ j ∈ m.divisors, ∑ v ∈ (m/j).divisors, ((mu j * mangoldt v : ℝ) : ℂ) *
      ∑ a ∈ aRange n m, if (P (a*m) ∧ apart n a b) ∧ (D n a < j ∧ D n a < v)
          then f m a else 0 := by
  simp only [line,rest_expand,Complex.ofReal_sum,sum_mul,ite_sum_zero]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : P (a*m) ∧ apart n a b <;>
    by_cases h' : D n a < j ∧ D n a < v <;> simp [h,h']

lemma line_bound (hs : Seg n m f B) (b : ℕ) (P : ℕ → Prop) (hP : IntervalOn P)
    (hm : m ≤ n) :
    ‖line n m b f P‖ ≤ divCount m * logs n * (2 * B) := by
  rw [line_eq]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (rest_mass hm)
    (mul_nonneg (by norm_num) hs.1))
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  apply (norm_sum_le _ _).trans
  rw [sum_mul]
  refine sum_le_sum fun v _ => ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (two_pieces hs b j v P hP)
    (abs_nonneg _)

end B22Fifth
end
end UnitFifthSlice

/- Source unit FifthMix.lean -/
section UnitFifthMix
/- A bilinear identity with different functions of the short and
   long labels on the two sides. All admissibility gates stay inside. -/
noncomputable section
namespace B22Fifth
open Finset B22V2 B22Mob
open scoped Classical

abbrev Index := Σ _ : ℕ, ℕ
def sites (n : ℕ) : Finset Index := (mRange n).sigma (aRange n)
def coord (i : Index) := i.2*i.1
def val (n : ℕ) (f : Wave) (i : Index) : ℂ := (R n i.2 i.1:ℂ)*f i.1 i.2
def mass (n : ℕ) (f : Wave) := ∑ i ∈ sites n, ‖val n f i‖
def inner (n b : ℕ) (f : Wave) (P : ℕ → Prop) := ∑ m ∈ mRange n, line n m b f P
def mix (n : ℕ) (P : ℕ → ℕ → Prop) (f g : Wave) : ℂ :=
  ∑ j ∈ sites n, inner n j.2 f (fun x => P x (coord j)) * val n g j

def ConvexGate (P : ℕ → ℕ → Prop) : Prop :=
  (∀ x y, P x y ↔ P y x) ∧ ∀ y, IntervalOn (fun x => P x y)
def Rows (n : ℕ) (f : Wave) (B : ℝ) : Prop :=
  ∀ b : ℕ, ∀ P : ℕ → Prop, IntervalOn P → ‖inner n b f P‖ ≤ B

variable {n : ℕ} {P : ℕ → ℕ → Prop} {f g : Wave} {B : ℝ}

lemma gate_all : ConvexGate (fun _ _ => True) := ⟨fun _ _ => Iff.rfl,fun _ => interval_all⟩

lemma gate_strip (p t : ℕ) : ConvexGate (strip p t) :=
  ⟨fun x y => by simp only [strip,add_comm x y],fun y => interval_strip t p y⟩

lemma if_product {S : Prop} {d e : Decidable S} (u v : ℂ) :
    (@ite ℂ S d u 0) * v = @ite ℂ S e (u*v) 0 := by
  have eq := Subsingleton.elim d e
  subst e
  split <;> simp

lemma mix_eq (n : ℕ) (P : ℕ → ℕ → Prop) (f g : Wave) :
    mix n P f g = ∑ j ∈ sites n, ∑ i ∈ sites n,
      if P (coord i) (coord j) ∧ apart n i.2 j.2 then val n f i * val n g j else 0 := by
  unfold mix
  refine sum_congr rfl fun j _ => ?_
  simp only [sites,sum_sigma,inner,line,coord,val,sum_mul]
  refine sum_congr rfl fun m _ => sum_congr rfl fun a _ => ?_
  exact if_product _ _

theorem mix_swap (n : ℕ) (hg : ConvexGate P) (f g : Wave) :
    mix n P f g = mix n P g f := by
  rw [mix_eq,mix_eq,sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_comm,hg.1 (coord i) (coord j)]
  exact if_congr (and_congr Iff.rfl or_comm) rfl rfl

theorem split_mix (n : ℕ) (hg : ConvexGate P) (f g : Wave) :
    mix n P f f = mix n P (f-g) f + mix n P (f-g) g + mix n P g g := by
  rw [mix_swap n hg (f-g) g]
  simp only [mix_eq,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split
  · simp only [val,Pi.sub_apply]
    ring
  · ring

theorem mix_bound (hg : ConvexGate P) (hr : Rows n f B) (g : Wave) :
    ‖mix n P f g‖ ≤ B * mass n g := by
  rw [mix,mass,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hr j.2 _ (hg.2 _)) (norm_nonneg _)

lemma rows_by_segments {w : ℕ → ℝ} (hw : ∀ m ∈ mRange n, Seg n m f (w m))
    (hc : (∑ m ∈ mRange n, divCount m * logs n * (2*w m)) ≤ B) : Rows n f B := by
  intro b Q hQ
  refine (norm_sum_le _ _).trans (le_trans ?_ hc)
  exact sum_le_sum fun m hm => line_bound (hw m hm) b Q hQ (mRange_mem hm).2

end B22Fifth
end
end UnitFifthMix

/- Source unit FifthWaves.lean -/
section UnitFifthWaves
/- Replace each rational factor by its true constant mean, keeping
   the slow oscillating exponential. The subtracted error is uniform
   over every interval that can arise when the other side is fixed. -/
noncomputable section
namespace B22Fifth
open Finset B22V2 B22Mob
open scoped Classical

def original (n q c : ℕ) (τ : ℝ) : Wave := fun m => shortTone n m q c τ
def leading (n q : ℕ) (τ : ℝ) : Wave := fun m t =>
  (average n q m : ℂ) * E ((t:ℝ)*m*τ/n)
def err (n q : ℕ) (τ : ℝ) := (2+4*Real.pi*|τ|) * (U n * (q:ℝ))
def amp (n q m : ℕ) := |average n q m| * ((n:ℝ)/m)

variable {n m c q a : ℕ} {C τ : ℝ}

lemma tone_eq (hn : 1 ≤ n) (q c : ℕ) (τ : ℝ) (P : ℕ → ℕ → Prop) :
    pairTone n ((c:ℝ)/q+τ/n) P =
      mix n P (original n q c τ) (original n q c τ) * E (-(n:ℝ)*((c:ℝ)/q+τ/n)) := by
  rw [pairTone_eq,sum_pool hn,mix,sites,sum_sigma,sum_mul]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun t ht => ?_
  have hp := (aRange_mem ht).1
  have he (x : ℝ) : ((↑(t*m:ℕ):ℝ)-n)*x = (t:ℝ)*m*x + (-(n:ℝ))*x := by push_cast; ring
  simp only [leftSum_eq hn,bare,Nat.mul_div_cancel_left _ hp]
  rw [← sum_mul,← mul_sum,← Complex.ofReal_sum,← sum_mul,labelsD_sum hp,
    Complex.ofReal_mul,he,E_add]
  have hi : (∑ k ∈ mRange n, fixedLong n k t q c τ (fun x => P x (t*m))) =
      inner n t (original n q c τ) (fun x => P x (t*m)) := rfl
  rw [hi]
  simp only [val,coord,original,shortTone]
  ring

lemma seg_error (hn : 1 ≤ n) (hq : 1 ≤ q) (hc : c.Coprime q) (m : ℕ) (τ : ℝ) :
    Seg n m (original n q c τ - leading n q τ) (err n q τ) := by
  refine ⟨by unfold err; positivity,?_⟩
  intro l b hb
  have h := tilted_error hq hn (U n) l b c m τ hb
  rw [hc.gcd_mul_right_cancel_right] at h
  simp only [Pi.sub_apply,original,shortTone,leading,average,Complex.ofReal_neg,neg_mul,sub_neg_eq_add,
    sum_add_distrib,← mul_sum]
  exact h

lemma seg_main (hn : 1 ≤ n) (hm : m ∈ mRange n) (ht : 2*|τ| ≤ B₁ n) (q : ℕ) :
    Seg n m (leading n q τ) (2 * amp n q m / (1+|τ|)) := by
  refine ⟨by unfold amp; positivity,?_⟩
  intro l b hb
  simp only [leading,← mul_sum,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (small_geom hn (mRange_mem hm).1 hb
    (small_phase hn hm ht)) (abs_nonneg _)).trans (le_of_eq (by unfold amp; ring))

end B22Fifth
end
end UnitFifthWaves

/- Source unit FifthMass.lean -/
section UnitFifthMass
/- Both the original line and the one with the averaged coefficient
   have an absolute mass ≤ n L⁴. Only the second uses a sharper
   estimate in the product of two averaged coefficients. -/
noncomputable section
namespace B22Fifth
open Finset B22V2 B22Mob
open scoped Classical

variable {n a m q : ℕ} {C τ : ℝ}

lemma weight_mass {f : Wave} {B : ℕ → ℝ}
    (h : ∀ m ∈ mRange n, (∑ t ∈ aRange n m, ‖f m t‖) ≤ B m) :
    mass n f ≤ ∑ m ∈ mRange n, divCount m * logs n * B m := by
  rw [mass,sites,sum_sigma]
  refine sum_le_sum fun m hm => ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (h m hm)
    (mul_nonneg (divCount_nonneg _) (logs_pos _).le))
  rw [mul_sum]
  refine sum_le_sum fun t _ => ?_
  rw [val,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (rest_abs _ (mRange_mem hm).2) (norm_nonneg _)

lemma weight_crude {f : Wave}
    (h : ∀ m ∈ mRange n, (∑ t ∈ aRange n m, ‖f m t‖) ≤ (n:ℝ)/m*logs n) :
    mass n f ≤ (n:ℝ) * logs n^4 := by
  refine (weight_mass h).trans ?_
  rw [show (n:ℝ) * logs n ^ 4 = (n:ℝ) * logs n^2 * logs n^2 by ring]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mRange_harm n) (by positivity))
  rw [mul_sum]
  exact sum_le_sum fun _ _ => le_of_eq (by ring)

lemma orig_mass (n q c : ℕ) (τ : ℝ) :
    mass n (original n q c τ) ≤ (n:ℝ) * logs n^4 := by
  refine weight_crude fun m _ => ?_
  refine le_trans ?_ (divCount_a n m)
  refine sum_le_sum fun t ht => ?_
  rw [original,shortTone,norm_mul,E_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
    ← labelsD_sum (aRange_mem ht).1]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  unfold divCount
  refine le_trans ?_ (Nat.cast_le.mpr (card_le_card (filter_subset (· ≤ U n) t.divisors)))
  simpa only [sum_const,nsmul_eq_mul,mul_one,labelsD] using
    (sum_le_sum (s := labelsD n t) (fun d _ => by rw [abs_neg]; exact mu_le d :
      ∀ d ∈ labelsD n t, |-μ d| ≤ (1:ℝ)))

lemma mean_abs (hn : 1 ≤ n) (q m : ℕ) : |average n q m| ≤ logs n := by
  rw [average,abs_neg,restricted]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    ((sum_one_div_le _).trans (logs_mono (U_small hn))))
  refine sum_le_sum fun d _ => ?_
  split
  · rw [abs_div,Nat.abs_cast]
    exact div_le_div_of_nonneg_right (mu_le d) (Nat.cast_nonneg _)
  · rw [abs_zero]
    positivity

lemma lead_amount (n q m : ℕ) (τ : ℝ) :
    (∑ t ∈ aRange n m, ‖leading n q τ m t‖) ≤ amp n q m := by
  simp only [leading,norm_mul,E_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
    sum_const,nsmul_eq_mul,amp]
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left (le_trans (Nat.cast_le.mpr ?_) Nat.cast_div_le)
    (abs_nonneg _)
  rw [aRange,Nat.card_Ioc]
  exact (Nat.sub_le _ _).trans (min_le_right _ _)

lemma lead_mass (hn : 1 ≤ n) (q : ℕ) (τ : ℝ) :
    mass n (leading n q τ) ≤ (n:ℝ) * logs n^4 := by
  refine weight_crude fun m _ => (lead_amount n q m τ).trans ?_
  rw [amp,mul_comm]
  exact mul_le_mul_of_nonneg_left (mean_abs hn q m) (by positivity)

end B22Fifth
end
end UnitFifthMass

/- Source unit FifthRows.lean -/
section UnitFifthRows
noncomputable section
namespace B22Fifth
open Finset B22V2 B22Mob
open scoped Classical

variable {n q c a : ℕ} {C τ : ℝ}

def errorRow (n q : ℕ) (τ : ℝ) :=
  4 * (2 + 4 * Real.pi * |τ|) * q * (n:ℝ)^(13/16:ℝ) * logs n ^ 2


lemma errorRow_nn (n q : ℕ) (τ : ℝ) : 0 ≤ errorRow n q τ := by
  unfold errorRow
  positivity


theorem rows_err (hn : 1 ≤ n) (hq : 1 ≤ q) (hc : c.Coprime q) (τ : ℝ) :
    Rows n (original n q c τ - leading n q τ) (errorRow n q τ) := by
  apply rows_by_segments (fun m _ => seg_error hn hq hc m τ)
  have hl := logs_pos n
  rw [← sum_mul,← sum_mul]
  have hh : 0 ≤ 2 * err n q τ := by unfold err; positivity
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mRange_div n) hl.le) hh).trans ?_
  refine le_trans (le_of_eq ?_)
    ((mul_le_mul_of_nonneg_right (quotient_scale hn)
      (by positivity : 0 ≤ 2 * (2 + 4*Real.pi*|τ|) * q * logs n^2)).trans (le_of_eq ?_))
  · unfold err
    ring
  · unfold errorRow
    ring

end B22Fifth
end
end UnitFifthRows

/- Source unit FifthPair.lean -/
section UnitFifthPair
noncomputable section
namespace B22Fifth
open Finset B22V2 B22Mob

variable {n q c a : ℕ} {C τ : ℝ}

def lost (n q : ℕ) (τ : ℝ) :=
  8 * (2 + 4 * Real.pi * |τ|) * q * (n:ℝ)^(13/16:ℝ) * n * logs n ^ 6

end B22Fifth
end
end UnitFifthPair

/- Source unit FifthCover.lean -/
section UnitFifthCover
/- A positive integral can be charged to a finite cover even if many
   of its intervals overlap. No Farey disjointness is needed here. -/
noncomputable section
namespace B22Fifth
open Finset B22V2 B22Mob MeasureTheory Filter
open scoped Classical

lemma charge {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (s : Finset ℕ) (E : ℕ → Set ℝ)
    (he : ∀ i, MeasurableSet (E i)) (hi : ∀ i, IntegrableOn f (E i) volume) :
    (∫ x in ⋃ i ∈ s, E i, f x) ≤ ∑ i ∈ s, ∫ x in E i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hm : MeasurableSet (⋃ i ∈ s, E i) := MeasurableSet.biUnion (Set.to_countable _)
      (fun i _ => he i)
    have hv : IntegrableOn f (⋃ i ∈ s, E i) volume :=
      integrableOn_finset_iUnion.mpr (fun i _ => hi i)
    rw [set_biUnion_insert,sum_insert ha,← Set.sdiff_union_self,
      setIntegral_union Set.disjoint_sdiff_left hm ((hi a).mono_set Set.sdiff_subset) hv]
    exact add_le_add (setIntegral_mono_set (hi a) (Eventually.of_forall hf)
      (Eventually.of_forall fun _ hx => hx.1)) ih

lemma charge_arcs {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (hc : Continuous f) (Q : ℕ)
    (r : ℕ → ℝ) :
    (∫ x in arcs Q r, f x) ≤ ∑ q ∈ Icc 1 Q, ∑ c ∈ numerators q,
      ∫ x in arc (r q) q c, f x := by
  have hi (q c : ℕ) : IntegrableOn f (arc (r q) q c) volume := hc.integrableOn_Icc
  apply le_trans (charge hf (Icc 1 Q) (fun q => ⋃ c ∈ numerators q, arc (r q) q c)
    (fun _ => MeasurableSet.biUnion (Set.to_countable _) fun _ _ => measurableSet_Icc)
    (fun q => integrableOn_finset_iUnion.mpr fun c _ => hi q c))
  exact sum_le_sum fun q _ => charge hf _ _ (fun _ => measurableSet_Icc) (hi q)

lemma integrable_cover {α : Type*} [NormedAddCommGroup α]
    {f : ℝ → α} (hc : Continuous f) (Q : ℕ) (r : ℕ → ℝ) :
    IntegrableOn f (arcs Q r) volume :=
  integrableOn_finset_iUnion.mpr fun _ _ => integrableOn_finset_iUnion.mpr
    fun _ _ => hc.integrableOn_Icc

end B22Fifth
end
end UnitFifthCover

/- Source unit FifthIntegral.lean -/
section UnitFifthIntegral
/- Exact integral of the decay factor on the unwrapped real arc. -/
noncomputable section
namespace B22Fifth
open Finset B22V2 MeasureTheory
open scoped Classical

def decay (x : ℝ) := (1+|x|)⁻¹

lemma decay_cont : Continuous decay := by
  unfold decay
  exact (continuous_const.add continuous_id.abs).inv₀ (fun x => by change (1:ℝ)+|x| ≠ 0; positivity)

lemma half_decay {b : ℝ} (hb : 0 ≤ b) :
    (∫ x in (0:ℝ)..b, decay x) = Real.log (1+b) := by
  have he : Set.EqOn decay (fun x : ℝ => (1+x)⁻¹) (Set.uIcc 0 b) := by
    rw [Set.uIcc_of_le hb]
    intro x hx
    simp only [decay,abs_of_nonneg hx.1]
  rw [intervalIntegral.integral_congr he,
    intervalIntegral.integral_comp_add_left (fun x : ℝ => x⁻¹) 1,add_zero,
    integral_inv,div_one]
  rw [Set.uIcc_of_le (by linarith : (1:ℝ) ≤ 1+b)]
  exact fun h => (by norm_num : ¬ (1:ℝ) ≤ 0) h.1

lemma symm_decay {b : ℝ} (hb : 0 ≤ b) :
    (∫ x in -b..b, decay x) = 2 * Real.log (1+b) := by
  have he := intervalIntegral.integral_comp_neg (a:=0) (b:=b) decay
  simp only [neg_zero,decay,abs_neg] at he
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (decay_cont.intervalIntegrable (-b) 0) (decay_cont.intervalIntegrable 0 b),
    show (∫ x in -b..0, decay x) = ∫ x in (0:ℝ)..b, decay x from he.symm,
    half_decay hb,two_mul]

lemma arc_decay {b : ℝ} (hb : 0 ≤ b) {n : ℕ} (hn : 1 ≤ n) (q c : ℕ) :
    (∫ x in arc (b/n) q c, decay ((x - (c:ℝ)/q) * n)) =
      2 * Real.log (1+b) / n := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have h : (c:ℝ)/q - b/n ≤ (c:ℝ)/q + b/n := by
    have hr : 0 ≤ b/(n:ℝ) := by positivity
    linarith
  rw [arc,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le h,
    intervalIntegral.integral_comp_sub_right (fun y => decay (y*n)) ((c:ℝ)/q),
    intervalIntegral.integral_comp_mul_right decay hp.ne',
    sub_right_comm,sub_self,zero_sub,add_sub_cancel_left,neg_mul,
    div_mul_cancel₀ _ hp.ne',symm_decay hb,smul_eq_mul,div_eq_inv_mul]

end B22Fifth
end
end UnitFifthIntegral

/- Source unit FifthArc.lean -/
section UnitFifthArc
noncomputable section
namespace B22Fifth
open Finset B22V2 B22Mob MeasureTheory Filter
open scoped Classical

variable {a n q c J T : ℕ} {C τ : ℝ}

def ceilingLoss (J T n : ℕ) :=
  8 * (2 + 4 * Real.pi) * (n:ℝ)^(13/16:ℝ) * n * logs n^(J+T+6)

lemma cap_loss (hq : (q:ℝ) ≤ logs n^J) (ht : |τ| ≤ logs n^T) :
    lost n q τ ≤ ceilingLoss J T n := by
  have hl := logs_pos n
  have he : 2 + 4 * Real.pi * |τ| ≤ (2+4*Real.pi)*logs n^T := by
    linarith [one_le_pow₀ (logs_ge n) (n := T),mul_le_mul_of_nonneg_left ht Real.pi_pos.le]
  rw [lost,ceilingLoss,pow_add,pow_add]
  refine le_trans ?_
    (le_of_eq (show 8 * ((2 + 4 * Real.pi)*logs n^T) * logs n^J *
      (n:ℝ)^(13/16:ℝ) * n * logs n^6 = _ by ring))
  gcongr


end B22Fifth
end
end UnitFifthArc

/- Source unit FifthLimit.lean -/
section UnitFifthLimit
noncomputable section
namespace B22Fifth
open Finset B22V2 B22Mob Filter Topology Asymptotics MeasureTheory

variable {a n J T : ℕ} {C : ℝ}

lemma log_floor (J : ℕ) (h : 1 ≤ Real.log (logs n)) :
    logs ⌊logs n ^ J⌋₊ ≤ ((J:ℝ)+1) * Real.log (logs n) := by
  have hl := logs_pos n
  have hh : 1 ≤ ⌊logs n^J⌋₊ := Nat.le_floor (by rw [Nat.cast_one]; exact one_le_pow₀ (logs_ge n))
  have hp : 0 < (⌊logs n^J⌋₊:ℝ) := by exact_mod_cast hh
  have he := Real.log_le_log hp (Nat.floor_le (by positivity : 0 ≤ logs n^J))
  rw [Real.log_pow] at he
  change 1 + Real.log (⌊logs n ^ J⌋₊:ℝ) ≤ _
  linarith

lemma log_time (T : ℕ) (h : 1 ≤ Real.log (logs n)) :
    Real.log (1+logs n^T) ≤ ((T:ℝ)+1) * Real.log (logs n) := by
  have hl := logs_pos n
  have he := Real.log_le_log (by positivity : 0 < 1+logs n^T)
    (by linarith [one_le_pow₀ (logs_ge n) (n:=T)] : 1+logs n^T ≤ 2*logs n^T)
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at he
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]


end B22Fifth
end
end UnitFifthLimit

/- Source unit FifthClipped.lean -/
section UnitFifthClipped
/- A clipped slice can be charged to its own translation band inside
   the central interval. This retains the overlap count 7 H / q
   instead of using the full harmonic budget for the Fourier gate. -/
noncomputable section
namespace B22Fifth
open Finset B22V2 MeasureTheory Filter
open scoped Classical

variable {n q J T : ℕ} {F : ℝ → ℂ}

lemma clip_between {A x y : ℝ} (ha : 0 ≤ A)
    (h : clipped A x < clipped A y) :
    x ≤ clipped A x ∧ clipped A y ≤ y := by
  have hl := (clipped_mem ha x).1
  have hu := (clipped_mem ha y).2
  unfold clipped at *
  constructor
  · rcases le_total x A with hx|hx
    · rw [min_eq_right hx]
      exact le_max_right _ _
    · rw [min_eq_left hx] at h
      exact False.elim ((not_le.mpr h) (hu.trans (le_max_right _ _)))
  · rcases le_total (-A) y with hy|hy
    · exact max_le hy (min_le_right _ _)
    · exact False.elim ((not_le.mpr h) ((max_le le_rfl ((min_le_right _ _).trans hy)).trans hl))

lemma center_ratio (hn : 1 ≤ n) (T : ℕ) : centerSpan n T / jac n = logs n^T/n := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  rw [centerSpan,jac]
  field_simp

theorem clip_charge (hF : Continuous F) (hn : 1 ≤ n) (T q : ℕ) (k : GateFreq n) :
    ‖centralSlice T q k F‖ ≤ jac n * (∫ t in Set.Icc (-(logs n^T/n)) (logs n^T/n),
      (turnBand q k).indicator (fun u => ‖numeratorWave F q u‖) t) := by
  let l := clipped (centerSpan n T) (lowerTurn q k)
  let r := clipped (centerSpan n T) (upperTurn q k)
  let D := Set.Icc (-(logs n^T/n)) (logs n^T/n)
  have hj := jac_pos hn
  have hr := clipped_le (centerSpan n T) (turn_order hn q k)
  have hc := zero_le_one.trans (centerSpan_ge n T)
  have hh := (numerator_cont hF q).norm
  have hm : MeasurableSet (turnBand q k) := measurableSet_Icc
  rw [integral_indicator hm,Measure.restrict_restrict hm]
  rcases hr.eq_or_lt with he|ht
  · rw [centralSlice,he,intervalIntegral.integral_same,norm_zero]
    exact mul_nonneg hj.le (integral_nonneg fun _ => norm_nonneg _)
  obtain ⟨hx,hy⟩ := clip_between hc ht
  have hs : Set.Icc (l/jac n) (r/jac n) ⊆ turnBand q k ∩ D := by
    refine Set.subset_inter ?_ ?_
    · refine Set.Icc_subset_Icc ((le_div_iff₀ hj).mpr ?_) ((div_le_iff₀ hj).mpr ?_)
      · rw [mul_comm]; exact hx
      · rw [mul_comm]; exact hy
    · unfold D
      rw [←center_ratio hn,←neg_div]
      exact Set.Icc_subset_Icc (div_le_div_of_nonneg_right (clipped_mem hc _).1 hj.le)
        (div_le_div_of_nonneg_right (clipped_mem hc _).2 hj.le)
  have hi : IntegrableOn (fun u => ‖numeratorWave F q u‖) (turnBand q k ∩ D) volume :=
    hh.integrableOn_Icc.mono_set Set.inter_subset_right
  have hb := setIntegral_mono_set hi (Eventually.of_forall fun _ => norm_nonneg _)
    (Filter.Eventually.of_forall fun _ hx => hs hx)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb hj.le)
  unfold centralSlice scaledWave
  rw [intervalIntegral.integral_comp_div (numeratorWave F q) hj.ne',
    norm_smul,Real.norm_eq_abs,abs_of_pos hj,integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (div_le_div_of_nonneg_right hr hj.le)]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hj.le

end B22Fifth
end
end UnitFifthClipped

/- Source unit FifthPacking.lean -/
section UnitFifthPacking
/- First integrate, then count the translation windows at a fixed
   displacement. The near-gap factor cancels H uniformly in B. -/
noncomputable section
namespace B22Fifth
open Finset B22V2 MeasureTheory
open scoped Classical

variable {n B q J T : ℕ} {F : ℝ → ℂ}

lemma packing (hF : Continuous F) (hn : 1 ≤ n) (hq : q ∈ Icc 1 (B₂ n))
    (s : Finset (GateFreq n)) (T : ℕ) :
    (∑ k ∈ s, ‖centralSlice T q k F‖) ≤
      jac n * (7*H n/q * arcCharge F q (logs n^T/n)) := by
  let R := logs n^T / n
  have hl := logs_pos n
  have hR : 0 ≤ R := by unfold R; positivity
  have hf : IntegrableOn (fun t => ‖numeratorWave F q t‖) (Set.Icc (-R) R) volume :=
    (numerator_cont hF q).norm.integrableOn_Icc
  have hi (k : GateFreq n) (_ : k ∈ s) :
      IntegrableOn ((turnBand q k).indicator (fun t => ‖numeratorWave F q t‖))
        (Set.Icc (-R) R) volume := hf.indicator measurableSet_Icc
  refine (sum_le_sum fun k _ => clip_charge hF hn T q k).trans ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (jac_pos hn).le
  rw [← integral_finsetSum _ hi,arcCharge,intervalIntegral.integral_of_le (neg_le_self hR),
    ← integral_Icc_eq_integral_Ioc,← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ hi) (hf.const_mul _) ?_
  intro t
  simp only [Set.indicator,← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (count_turns hn hq s t) (norm_nonneg _)

theorem weighted (hF : Continuous F) (h : MovedScale n B) (hq : q ∈ Icc 1 (B₂ n))
    (s : Finset (GateFreq n)) (T : ℕ) :
    (∑ k ∈ s, ‖swingCoeff (interiorGap n) k‖ * ‖centralSlice T q k F‖) ≤
      jac n * (21 * arcCharge F q (logs n^T/n)) := by
  have hn := h.toScaleGood.nat1
  have hn' := h.toScaleGood.real0
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast (mem_Icc.mp hq).1
  have hg : 1 ≤ interiorGap n := (B₁_pos hn).trans (le_max_left _ _)
  have hl := logs_pos n
  have hj := jac_pos hn
  have hh : 3*(interiorGap n:ℝ)/n*(7*H n/q) ≤ 21 := by
    refine (mul_le_mul_of_nonneg_left (div_le_self (by positivity) hq') (by positivity)).trans ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ hn']
    linarith [h.gap_height]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (packing hF hn hq s T)
    (by positivity : 0 ≤ 3*(interiorGap n:ℝ)/n)).trans ?_)
  · rw [mul_sum]
    exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (swing_low hg h.gap_le k) (norm_nonneg _)
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh
      (arcCharge_nonneg F q (by positivity : 0 ≤ logs n^T / n))) hj.le)
    ring

theorem close_bound (hF : Continuous F) (h : MovedScale n B)
    (hc : NestedCenter n J T) :
    ‖closeToCenter n B J T F‖ ≤
      21 * ∑ q ∈ Icc 1 (centerQ n J), arcCharge F q (logs n^T/n) := by
  have hj := jac_pos hc.pos
  rw [closeToCenter,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hj,
    inv_mul_le_iff₀ hj,smallSliceSum,sliceSum]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (sum_le_sum fun k _ => (norm_mul _ _).trans_le
    (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _))) ?_
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_le_sum fun q hq => weighted hF h
    (mem_Icc.mpr ⟨(mem_Icc.mp hq).1,(mem_Icc.mp hq).2.trans hc.den⟩) _ _

end B22Fifth
end
end UnitFifthPacking

/- Source unit FifthUnwrap.lean -/
section UnitFifthUnwrap
noncomputable section
namespace B22Fifth
open Finset B22V2 MeasureTheory Filter
open scoped Classical

variable {n q B J T a : ℕ} {C : ℝ} {F : ℝ → ℂ} {R : ℝ}

lemma charge_le (h : Continuous F) (hr : 0 ≤ R) (q : ℕ) :
    arcCharge F q R ≤ ∑ c ∈ reduced q,
      ∫ x in -R..R, ‖F (x+(c:ℝ)/q)‖ := by
  have ht (c : ℕ) (_ : c ∈ reduced q) :
      IntervalIntegrable (fun x : ℝ => ‖F (x+(c:ℝ)/q)‖) volume (-R) R :=
    (h.comp (continuous_id'.add continuous_const)).norm.intervalIntegrable _ _
  rw [← intervalIntegral.integral_finsetSum ht]
  exact intervalIntegral.integral_mono_on (neg_le_self hr)
    ((numerator_cont h q).norm.intervalIntegrable _ _)
    ((continuous_finsetSum _ fun c _ => (h.comp (continuous_id'.add continuous_const)).norm).intervalIntegrable _ _)
    (fun _ _ => norm_sum_le _ _)

def sections (n J T : ℕ) := ⋃ q ∈ Icc 1 (centerQ n J), band (fun _ => logs n^T/n) q

lemma sections_sub (n J T : ℕ) : sections n J T ⊆ centers J T n := by
  intro x hx
  simp only [sections,band,Set.mem_iUnion,clip,Set.mem_inter_iff] at hx
  obtain ⟨q,hq,c,hc,_,he⟩ := hx
  simp only [centers,arcs,Set.mem_iUnion]
  exact ⟨q,hq,c,hc,he⟩

lemma charge_total (hc : NestedCenter n J T) (hp : ContPeriod F) :
    (∑ q ∈ Icc 1 (centerQ n J), arcCharge F q (logs n^T/n)) ≤
      ∫ x in sections n J T, ‖F x‖ := by
  let g := fun x => (‖F x‖:ℂ)
  have hg : Continuous g := Complex.continuous_ofReal.comp hp.cont.norm
  have ht : Function.Periodic g 1 := by intro x; simp only [g,hp.periodic x]
  have he : (∫ x in sections n J T, ‖F x‖) =
      ∑ q ∈ Icc 1 (centerQ n J), ∑ c ∈ reduced q,
        ∫ x in -(logs n^T/n)..(logs n^T/n), ‖F (x+(c:ℝ)/q)‖ := by
    apply Complex.ofReal_injective
    have hh := hc.separated.integral_bands hg
    rw [← integral_complex_ofReal]
    refine hh.trans ?_
    simp only [Complex.ofReal_sum]
    refine sum_congr rfl fun q hq => ?_
    rw [hc.separated.unwrap hg ht hq]
    exact sum_congr rfl fun _ _ => intervalIntegral.integral_ofReal
  rw [he]
  have hl := logs_pos n
  exact sum_le_sum fun _ _ => charge_le hp.cont (by positivity) _


end B22Fifth
end
end UnitFifthUnwrap

/- Source unit FifthBounds.lean -/
section UnitFifthBounds
/- Arithmetic of bounds at a single, fixed logarithmic power. -/
noncomputable section
namespace B22Fifth
open B22V2 B22Mob Filter Topology

def Bound (m : ℕ) (f : PrimeExpr) : Prop :=
  ∃ C : ℝ, 0 < C ∧ primeBound f (fun n => C / logs n^m)

namespace Bound
variable {f g : PrimeExpr} {m k : ℕ} {C : ℝ}

lemma of_one (h : primeBound f (fun n => 1/logs n^m)) : Bound m f := ⟨1,zero_lt_one,h⟩

lemma of_log (h : LogSaving f) (m : ℕ) : Bound m f := of_one (h m)

lemma of_le (h : Bound k f) (hk : m ≤ k) : Bound m f := by
  obtain ⟨A,hA,ha⟩ := h
  refine ⟨A,hA,?_⟩
  filter_upwards [ha] with p hf
  intro hp
  exact (hf hp).trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hA.le
    (pow_pos (logs_pos _) _) (pow_le_pow_right₀ (logs_ge _) hk)) (Nat.cast_nonneg _))

lemma add (h : Bound m f) (k : Bound m g) : Bound m (fun p _ => f p + g p) := by
  obtain ⟨A,hA,ha⟩ := h
  obtain ⟨D,hD,hd⟩ := k
  refine ⟨A+D,by positivity,?_⟩
  filter_upwards [ha,hd] with p hf hg
  intro hp
  let _ : Fact p.Prime := ⟨hp⟩
  rw [add_div,mul_add]
  exact (norm_add_le _ _).trans (add_le_add (hf hp) (hg hp))

lemma neg (h : Bound m f) : Bound m (fun p _ => - f p) := by
  simpa only [Bound,primeBound,norm_neg] using h

lemma sub (h : Bound m f) (k : Bound m g) : Bound m (fun p _ => f p - g p) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

lemma transfer (h : Bound m f)
    (he : ∀ p : ℕ, ∀ [Fact p.Prime], 8 ≤ p → f p = g p) : Bound m g := by
  obtain ⟨A,hA,ha⟩ := h
  refine ⟨A,hA,?_⟩
  filter_upwards [ha,eventually_ge_atTop 8] with p hf hp
  intro hp'
  let _ : Fact p.Prime := ⟨hp'⟩
  rw [←he p hp]
  exact hf hp'

lemma smaller (h : Bound k f) (hk : m < k) : primeBound f (fun n => 1/logs n^m) := by
  obtain ⟨A,_,ha⟩ := h.of_le (show m+1 ≤ k from hk)
  exact saving_at ha (log_extra _ _)

lemma small (h : Bound m f) (hm : 1 ≤ m) : Sublinear f := by
  obtain ⟨A,_,ha⟩ := h.of_le hm
  apply sublinear_of_bound ha
  simpa only [pow_one] using logs_tendsto.const_div_atTop A

end Bound
end B22Fifth
end
end UnitFifthBounds

/- Source unit MeanTriangle.lean -/
section UnitMeanTriangle
/- A finite triangular weight transfers ordinary cancellation to
   harmonic cancellation without losing a logarithm. The identity
   uses no Dirichlet series or limit of finite harmonic sums. -/
noncomputable section
namespace B22Mean
open Finset B22V2 B22Mob
open scoped Classical

def gap (X d : ℕ) := (X:ℝ) / d - ((X/d:ℕ):ℝ)
def ripple (X d : ℕ) := gap X d * (1 - gap X d)
def weight (X d : ℕ) := 1 - (d:ℝ) / X * ripple X d
def triangle (X j : ℕ) := 2 * (1 - (j:ℝ) / X)

variable {X d : ℕ}

theorem inversion (f : ℕ → ℝ) (hX : 1 ≤ X) :
    (∑ d ∈ Icc 1 X, mu d * ∑ k ∈ Icc 1 (X/d), f (d*k)) = f 1 := by
  have h (d : ℕ) (hd : d ∈ Icc 1 X) :
      (∑ k ∈ Icc 1 (X/d), f (d*k)) = ∑ m ∈ Icc 1 X, if d ∣ m then f m else 0 :=
    (multiples X d (mem_Icc.mp hd).1 f).symm
  rw [sum_congr rfl (fun d hd => congrArg (mu d * ·) (h d hd))]
  simp only [mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  have ht (m : ℕ) (hm : m ∈ Icc 1 X) :
      (∑ d ∈ Icc 1 X, if d ∣ m then mu d * f m else 0) = if m = 1 then f m else 0 := by
    rw [← sum_filter,div_filter hm,← sum_mul]
    have h' := DFunLike.congr_fun (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ)) m
    rw [ArithmeticFunction.coe_mul_zeta_apply,ArithmeticFunction.one_apply] at h'
    change (∑ d ∈ m.divisors, mu d) = (if m = 1 then 1 else 0) at h'
    rw [h']
    split <;> simp
  rw [sum_congr rfl ht]
  simp [hX]

lemma triangle_sum (X d a : ℕ) :
    (∑ k ∈ Icc 1 a, triangle X (d*k)) = 2*(a:ℝ) - (d:ℝ)/X*a*(a+1) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ a+1),ih,triangle]
    push_cast
    ring

lemma triangle_div (hX : 1 ≤ X) (hd : 1 ≤ d) :
    (∑ k ∈ Icc 1 (X/d), triangle X (d*k)) = (X:ℝ)/d - weight X d := by
  have hx : 0 < (X:ℝ) := by exact_mod_cast hX
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [triangle_sum,weight,ripple,gap]
  field_simp
  ring

theorem mean_identity (hX : 1 ≤ X) :
    (X:ℝ)*harm X = 2*(1-(1:ℝ)/X) + ∑ d ∈ Icc 1 X, mu d * weight X d := by
  have he := inversion (triangle X) hX
  have hw (d : ℕ) (hd : d ∈ Icc 1 X) :
      mu d * (∑ k ∈ Icc 1 (X/d), triangle X (d*k)) =
      (X:ℝ) * (mu d / d) - mu d * weight X d := by
    rw [triangle_div hX (mem_Icc.mp hd).1]
    ring
  rw [sum_congr rfl hw,sum_sub_distrib,←mul_sum,triangle,Nat.cast_one] at he
  exact sub_eq_iff_eq_add.mp he

end B22Mean
end
end UnitMeanTriangle

end B22V3Proof
