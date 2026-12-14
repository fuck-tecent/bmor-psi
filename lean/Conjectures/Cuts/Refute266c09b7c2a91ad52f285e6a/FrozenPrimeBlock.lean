import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ArithmeticFamily
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.SparseScaleFit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter Finset CofactorDensity
namespace SignedArcs
noncomputable def frozenQ (X : ℝ) : ℕ := ⌊(Real.log X)^(1000:ℕ)⌋₊

noncomputable def frozenY (X : ℝ) : ℝ := SignedRamanujan.cutoffWindowCenter 10000 (frozenQ X)

noncomputable def frozenPrimeBlock (b X : ℝ) : Finset ℕ := primeBlock 1 b (frozenY X) 0

theorem frozenQ_tendsto : Tendsto frozenQ atTop atTop := by
  have h := (tendsto_pow_atTop (n:=1000) (by decide)).comp Real.tendsto_log_atTop
  apply tendsto_atTop.2
  intro n
  filter_upwards [h.eventually_ge_atTop (n:ℝ)] with X hX
  exact (Nat.le_floor_iff (by
    change (n:ℝ)≤(Real.log X)^(1000:ℕ) at hX
    exact (Nat.cast_nonneg n).trans hX)).2 hX

theorem frozenY_tendsto : Tendsto frozenY atTop atTop := by
  have hQ : Tendsto (fun X : ℝ => (frozenQ X:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp frozenQ_tendsto
  have hm := ((tendsto_const_mul_atTop_of_pos (by norm_num : (0:ℝ)<3/8)).mpr tendsto_id).comp hQ
  exact (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/10000)).comp hm

theorem frozenY_le_log_scale {X : ℝ} (hL : 0≤Real.log X) :
    frozenY X≤(Real.log X)^(1/10:ℝ) := by
  have h := Nat.floor_le (pow_nonneg hL 1000)
  have hm : ((3/8:ℝ)*(frozenQ X:ℝ))≤(Real.log X)^1000 := by
    exact (mul_le_of_le_one_left (Nat.cast_nonneg (frozenQ X)) (by norm_num : (3/8:ℝ)≤1)).trans h
  change ((3/8:ℝ)*(frozenQ X:ℝ))^(1/10000:ℝ)≤_
  apply (Real.rpow_le_rpow (by positivity) hm (by norm_num : (0:ℝ)≤1/10000)).trans_eq
  rw [← Real.rpow_natCast,← Real.rpow_mul hL]
  norm_num

theorem eventual_frozenPrimeBlock_bounds (b : ℝ) (hb : 1<b) :
    ∀ᶠ X : ℝ in atTop,
      let B := frozenPrimeBlock b X
      let M := ∏ p∈B, p
      3<frozenY X ∧ 2∉B ∧ (∀ p∈B, p.Prime ∧ (p:ℝ)≤b*(Real.log X)^(1/10:ℝ)) ∧
      (∑ p∈B, 1/((p:ℝ)-1))≤1 ∧
      1≤M ∧ (M:ℝ)≤Real.exp ((Real.log X)^(3/20:ℝ)/4) := by
  have hm := frozenY_tendsto.eventually (prime_block_reciprocal_mass 1 b one_pos hb)
  have hl := (Real.tendsto_log_atTop.comp frozenY_tendsto).eventually_ge_atTop (4*(b-1))
  have hh := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/20)).comp
    Real.tendsto_log_atTop).eventually_ge_atTop (4*Real.log 4*b)
  filter_upwards [frozenY_tendsto.eventually_gt_atTop 3,hm,hl,hh,Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with X hY hMass hlogY hLL hL
  let B := frozenPrimeBlock b X
  let M := ∏ p∈B,p
  let y := frozenY X
  have hy0 : 0<y := by dsimp [y]; linarith
  have hL0 : 0<Real.log X := by linarith
  have ha : ∀ p∈B, p.Prime ∧ y<(p:ℝ) ∧ (p:ℝ)≤b*y := by
    intro p hp
    change p∈(((Ioc ⌊1*y⌋₊ ⌊b*y⌋₊).filter Nat.Prime).erase 0) at hp
    obtain ⟨hi,hpr⟩ := mem_filter.mp (mem_erase.mp hp).2
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hi
    refine ⟨hpr,?_,(Nat.cast_le.mpr hhi).trans (Nat.floor_le (by positivity))⟩
    simpa only [one_mul] using (Nat.floor_lt (by positivity : 0≤1*y)).1 hlo
  have h2 : 2∉B := by
    intro hp
    have hlo := (ha 2 hp).2.1
    change (3:ℝ)<y at hY
    norm_num at hlo
    linarith only [hY,hlo]
  have hap : ∀ p∈B, p.Prime ∧ (p:ℝ)≤b*(Real.log X)^(1/10:ℝ) :=
    fun p hp => ⟨(ha p hp).1,(ha p hp).2.2.trans
      (mul_le_mul_of_nonneg_left (frozenY_le_log_scale hL0.le) (by linarith))⟩
  have hsum := (hMass 0).2
  rw [div_one] at hsum
  change (∑ p∈B, recipWeight p) * Real.log y ≤ 4*(b-1) at hsum
  have hLs : Real.log y>0 := Real.log_pos (by dsimp [y]; linarith)
  have hsum' : ∑ p∈B, 1/((p:ℝ)-1)≤1 := by
    change ∑ p∈B, recipWeight p≤1
    have hhh : 4*(b-1)≤Real.log y := hlogY
    exact (le_of_mul_le_mul_right ((hsum.trans hhh).trans_eq (one_mul _).symm) hLs)
  have hM1 : 1≤M := one_le_prod' fun p hp => (ha p hp).1.one_le
  have hM0 : (0:ℝ)<M := by exact_mod_cast hM1
  have hML : Real.log M≤Real.log 4*(b*(Real.log X)^(1/10:ℝ)) := by
    simpa only [M,Nat.cast_prod] using prime_product_log_bound B _ (by positivity) hap
  have hLexp : Real.log 4*(b*(Real.log X)^(1/10:ℝ))≤(Real.log X)^(3/20:ℝ)/4 := by
    change 4*Real.log 4*b ≤ (Real.log X)^(1/20:ℝ) at hLL
    have ht := mul_le_mul_of_nonneg_right hLL (Real.rpow_nonneg hL0.le (1/10:ℝ))
    rw [← Real.rpow_add hL0,show (1/20:ℝ)+1/10=3/20 by norm_num] at ht
    nlinarith only [ht]
  exact ⟨hY,h2,hap,hsum',hM1,(Real.log_le_iff_le_exp hM0).1 (hML.trans hLexp)⟩

end SignedArcs
