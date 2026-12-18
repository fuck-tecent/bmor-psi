import Conjectures.Goldbach.B22PrimeDenseProductsExceptionalV3.Part02

namespace B22V3Proof

/- Source unit BadCounts.lean -/
section UnitBadCounts
/- Counting thin exceptional sets before applying Cauchy to the actual absolute masses. -/
noncomputable section
namespace B22V2
open Finset B22Mob
open scoped Classical

lemma tail_inv_sq {Y : ℕ} (hY : 1 ≤ Y) (n : ℕ) :
    (∑ d ∈ Ioc Y n, 1 / (d:ℝ)^2) ≤ 1 / (Y:ℝ) := by
  by_cases hn : Y ≤ n
  · have hi : Ioc Y n = Ico (Y+1) (n+1) := by ext; simp only [mem_Ioc,mem_Ico]; omega
    rw [hi,← sum_Ico_add' (fun d : ℕ => 1/(d:ℝ)^2) Y n 1]
    have ht := sum_Ico_sub (fun d : ℕ => -(1/(d:ℝ))) hn
    apply le_trans _ (show -(1/(n:ℝ)) - -(1/(Y:ℝ)) ≤ 1 / Y by
      linarith [show (0:ℝ) ≤ 1/n by positivity])
    rw [← ht]
    refine sum_le_sum fun d hd => ?_
    have hp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d from hY.trans (mem_Ico.mp hd).1)
    push_cast
    field_simp
    linarith
  · rw [Ioc_eq_empty_of_le (le_of_not_ge hn),sum_empty]
    positivity

def mults (n d : ℕ) := (Icc 1 n).filter (fun x => d ∣ x)

lemma mult_count (n : ℕ) {d : ℕ} (hd : 0 < d) :
    (mults n d).card = n/d := by
  have h := multiples n d hd (fun _ => (1:ℕ))
  rw [← sum_filter] at h
  simpa only [mults,sum_const,smul_eq_mul,mul_one,Nat.card_Icc, Nat.add_sub_cancel] using h

def largeSquares (n K : ℕ) := (Ioc K n).biUnion (fun d => mults n (d^2))
def largeCommon (n K : ℕ) := (Ioc K n).biUnion (fun d => mults n d ×ˢ mults n d)

lemma square_count (n : ℕ) {K : ℕ} (hK : 1 ≤ K) :
    ((largeSquares n K).card:ℝ) ≤ (n:ℝ) / K := by
  unfold largeSquares
  apply (Nat.cast_le.mpr card_biUnion_le).trans
  rw [Nat.cast_sum,← mul_one_div]
  apply le_trans _ (mul_le_mul_of_nonneg_left (tail_inv_sq hK n) (Nat.cast_nonneg n))
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  have hp := (Nat.zero_le _).trans_lt (mem_Ioc.mp hd).1
  rw [mult_count n (pow_pos hp 2),mul_one_div,← Nat.cast_pow]
  exact Nat.cast_div_le

lemma common_count (n : ℕ) {K : ℕ} (hK : 1 ≤ K) :
    ((largeCommon n K).card:ℝ) ≤ (n:ℝ)^2 / K := by
  unfold largeCommon
  apply (Nat.cast_le.mpr card_biUnion_le).trans
  rw [Nat.cast_sum,← mul_one_div]
  apply le_trans _ (mul_le_mul_of_nonneg_left (tail_inv_sq hK n) (sq_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  have hp := (Nat.zero_le _).trans_lt (mem_Ioc.mp hd).1
  rw [card_product,mult_count n hp,Nat.cast_mul,← sq,mul_one_div,← div_pow]
  exact pow_le_pow_left₀ (by positivity) Nat.cast_div_le _

lemma square_mem {x n K d : ℕ} (hx : x ∈ Icc 1 n) (hd : K < d) (h : d^2 ∣ x) :
    x ∈ largeSquares n K := by
  have hle := (Nat.le_of_dvd (mem_Icc.mp hx).1 h).trans (mem_Icc.mp hx).2
  exact mem_biUnion.mpr ⟨d,mem_Ioc.mpr ⟨hd,by nlinarith⟩,mem_filter.mpr ⟨hx,h⟩⟩

lemma common_mem {x y n K : ℕ} (hx : x ∈ Icc 1 n) (hy : y ∈ Icc 1 n)
    (h : K < x.gcd y) : (x,y) ∈ largeCommon n K := by
  have hle := (Nat.gcd_le_left y (mem_Icc.mp hx).1).trans (mem_Icc.mp hx).2
  exact mem_biUnion.mpr ⟨x.gcd y,mem_Ioc.mpr ⟨h,hle⟩,mem_product.mpr
    ⟨mem_filter.mpr ⟨hx,Nat.gcd_dvd_left _ _⟩,mem_filter.mpr ⟨hy,Nat.gcd_dvd_right _ _⟩⟩⟩

lemma Y_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ Y n := by
  apply Nat.le_floor
  rw [Nat.cast_one]
  exact Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)

lemma Y_le {n : ℕ} (hn : 1 ≤ n) : Y n ≤ n := by
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hh : (Y n:ℝ) ≤ (n:ℝ) :=
    (Nat.floor_le (by positivity : (0:ℝ) ≤ (n:ℝ)^(1/48:ℝ))).trans
      (Real.rpow_le_self_of_one_le hp (by norm_num))
  exact_mod_cast hh

lemma low_mul_Y {n : ℕ} (hn : 1 ≤ n) : (low n:ℝ) * Y n ≤ (n:ℝ) := by
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp' : 0 < (n:ℝ) := by linarith
  have hx : (low n:ℝ) ≤ (n:ℝ)^(5/8:ℝ) := Nat.floor_le (by positivity)
  have hy : (Y n:ℝ) ≤ (n:ℝ)^(1/48:ℝ) := Nat.floor_le (by positivity)
  apply (mul_le_mul hx hy (Nat.cast_nonneg _) (by positivity)).trans
  rw [← Real.rpow_add hp']
  exact Real.rpow_le_self_of_one_le hp (by norm_num)

def badX (p : ℕ) :=
    (Icc 1 (low (target p)) ∪ mults (target p) p) ∪ largeSquares (target p) (Y (target p))

def badPairs (p : ℕ) :=
    ((badX p ×ˢ Icc 1 (target p)) ∪ (Icc 1 (target p) ×ˢ badX p)) ∪
    largeCommon (target p) (Y (target p))

lemma union_card_bound {α : Type*} [DecidableEq α] (s t : Finset α) :
    ((s ∪ t).card:ℝ) ≤ (s.card:ℝ) + t.card := by exact_mod_cast card_union_le s t

variable {p : ℕ} [hp : Fact p.Prime]

lemma badX_count (p : ℕ) [h : Fact p.Prime] :
    ((badX p).card:ℝ) ≤ 4 * (target p:ℝ) / Y (target p) := by
  have hn := target_pos p
  have hY := Y_pos hn
  have hy : (0:ℝ) < Y (target p) := by exact_mod_cast (show 0 < Y (target p) from hY)
  have hh := (le_div_iff₀ hy).mpr (low_mul_Y hn)
  have h₁ : (1:ℝ) ≤ (target p:ℝ) / Y (target p) :=
    (one_le_div hy).mpr (by exact_mod_cast Y_le hn)
  unfold badX
  apply (union_card_bound _ _).trans
  apply (add_le_add (union_card_bound _ _) (square_count _ hY)).trans
  rw [Nat.card_Icc,Nat.add_sub_cancel,mult_count _ h.out.pos,
    show target p / p = 2 by rw [target,Nat.mul_div_cancel _ h.out.pos],Nat.cast_ofNat,
    mul_div_assoc]
  linarith

lemma badPairs_count (p : ℕ) [Fact p.Prime] :
    ((badPairs p).card:ℝ) ≤ 9 * (target p:ℝ)^2 / Y (target p) := by
  unfold badPairs
  apply (union_card_bound _ _).trans
  apply (add_le_add (union_card_bound _ _) (common_count _ (Y_pos (target_pos p)))).trans
  rw [card_product,card_product,Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_mul,Nat.cast_mul]
  apply (add_le_add_left (add_le_add (mul_le_mul_of_nonneg_right (badX_count p) (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left (badX_count p) (Nat.cast_nonneg _))) _).trans
  exact le_of_eq (by ring)

end B22V2
end
end UnitBadCounts

/- Source unit PhysicalMass.lean -/
section UnitPhysicalMass
noncomputable section
namespace B22V2
open Finset B22Finite
open scoped Classical

def pairCore (n : ℕ) (a b : Atom) : ℂ := ratio n a b * bare n a * bare n b

def contract (n : ℕ) (F : ℕ → ℕ → ℂ) : ℂ :=
  ∑ a ∈ pool n, ∑ b ∈ pool n, pairCore n a b * F a.1 b.1

def passX (p x : ℕ) : Prop :=
  (x : ZMod p) ≠ 0 ∧ low (target p) < x ∧ goodPhysical (target p) x
def passPair (p x y : ℕ) : Prop :=
  passX p x ∧ passX p y ∧ x.gcd y ≤ Y (target p)^2

lemma ratio_le (n : ℕ) (a b : Atom) : ‖ratio n a b‖ ≤ 1 := by
  unfold ratio
  split <;> simp

lemma wt_bare {n : ℕ} {a : Atom} (h : a ∈ pool n) :
    wt n a = if goodPhysical n a.1 then bare n a else 0 := by
  simp only [wt,goodRest,Nat.mul_div_cancel' (pool_facts h).2.2,bare]
  split <;> simp

lemma physical_contract (p : ℕ) (J : ℕ → ZMod p → ZMod p → ℂ) :
    physicalSum p J = contract (target p) (fun x y =>
      if passPair p x y then J ((x+y)/p) x y else 0) := by
  simp only [physicalSum,contract,active,sum_filter,ite_sum_zero]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  simp only [mass,wt_bare ha,wt_bare hb,valid,pairCore,res,
    ite_mul,mul_ite,mul_zero,zero_mul,one_mul,← ite_and]
  apply if_congr _ rfl rfl
  unfold passPair passX
  tauto

lemma contract_sub (n : ℕ) (F G : ℕ → ℕ → ℂ) :
    contract n F - contract n G = contract n (fun x y => F x y - G x y) := by
  simp only [contract,← sum_sub_distrib,mul_sub]

lemma contract_add (n : ℕ) (F G : ℕ → ℕ → ℂ) :
    contract n F + contract n G = contract n (fun x y => F x y + G x y) := by
  simp only [contract,← sum_add_distrib,mul_add]

lemma contract_neg (n : ℕ) (F : ℕ → ℕ → ℂ) :
    -contract n F = contract n (fun x y => - F x y) := by
  simp only [contract,mul_neg,sum_neg_distrib]

lemma contract_congr {n : ℕ} {F G : ℕ → ℕ → ℂ}
    (h : ∀ x ∈ Icc 1 n, ∀ y ∈ Icc 1 n, F x y = G x y) : contract n F = contract n G := by
  exact sum_congr rfl fun a ha => sum_congr rfl fun b hb =>
    congrArg (pairCore n a b * ·) (h _ (pool_facts ha).1 _ (pool_facts hb).1)

def grid (n : ℕ) := Icc 1 n ×ˢ Icc 1 n
def joint (n : ℕ) (i : ℕ × ℕ) := rawMass n i.1 * rawMass n i.2
lemma joint_nonneg (n : ℕ) (i : ℕ × ℕ) : 0 ≤ joint n i :=
  mul_nonneg (mass_positive _ _) (mass_positive _ _)

lemma double_atPos {α : Type*} [AddCommMonoid α] (n : ℕ) (f : Atom → Atom → α) :
    (∑ a ∈ pool n, ∑ b ∈ pool n, f a b) =
    ∑ i ∈ grid n, ∑ a ∈ atPos n i.1, ∑ b ∈ atPos n i.2, f a b := by
  rw [grid,sum_product,sum_atPos n (fun a => ∑ b ∈ pool n, f a b)]
  refine sum_congr rfl fun x _ => ?_
  simp only
  rw [sum_comm (s := Icc 1 n)]
  exact sum_congr rfl fun a _ => sum_atPos n (f a)

theorem contract_le (n : ℕ) (F : ℕ → ℕ → ℂ) :
    ‖contract n F‖ ≤ ∑ i ∈ grid n, joint n i * ‖F i.1 i.2‖ := by
  rw [contract,double_atPos]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun i _ => ?_
  unfold joint rawMass
  rw [sum_mul,sum_mul]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun a ha => ?_
  rw [mul_sum,sum_mul]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun b hb => ?_
  simp only [pairCore,norm_mul,(mem_filter.mp ha).2,(mem_filter.mp hb).2]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (norm_nonneg _) (ratio_le _ _ _)) (norm_nonneg _)

lemma joint_energy (n : ℕ) :
    (∑ i ∈ grid n, joint n i ^ 2) ≤ ((n:ℝ)*logs n ^ 66)^2 := by
  rw [grid,sum_product]
  simp only [joint]
  have h := pow_le_pow_left₀ (sum_nonneg (fun _ _ => sq_nonneg _)) (mass_energy n) 2
  simpa only [mul_pow,← mul_sum,← sum_mul,← sq] using h

lemma joint_mass {n : ℕ} (hn : 1 ≤ n) :
    (∑ i ∈ grid n, joint n i) ≤ ((n:ℝ)*logs n ^ 4)^2 := by
  rw [grid,sum_product]
  simp only [joint,← mul_sum,← sum_mul,← sq]
  exact pow_le_pow_left₀ (sum_nonneg (fun _ _ => mass_positive _ _)) (rawMass_sum hn) _

lemma joint_sparse {n : ℕ} {s : Finset (ℕ × ℕ)} (hs : s ⊆ grid n) :
    (∑ i ∈ s, joint n i) ≤ Real.sqrt s.card * ((n:ℝ)*logs n ^ 66) := by
  have h := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (joint n)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at h
  have hm := sum_le_sum_of_subset_of_nonneg (f := fun i => joint n i ^ 2) hs
    (fun _ _ _ => sq_nonneg _)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  exact h.trans (mul_le_mul_of_nonneg_left (hm.trans (joint_energy _)) (Nat.cast_nonneg _))

theorem contract_sparse {n : ℕ} {F : ℕ → ℕ → ℂ} {s : Finset (ℕ × ℕ)} {B : ℝ}
    (hb : 0 ≤ B) (h : ∀ x ∈ Icc 1 n, ∀ y ∈ Icc 1 n, ‖F x y‖ ≤ if (x,y) ∈ s then B else 0) :
    ‖contract n F‖ ≤ Real.sqrt s.card * ((n:ℝ)*logs n ^ 66) * B := by
  apply (contract_le _ _).trans
  let t := (grid n).filter (· ∈ s)
  have ht : (∑ i ∈ t, joint n i) ≤ Real.sqrt s.card * ((n:ℝ)*logs n ^ 66) := by
    apply (joint_sparse (filter_subset _ _ : t ⊆ grid n)).trans
    exact mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (Nat.cast_le.mpr (card_le_card (fun i hi => (mem_filter.mp hi).2))))
      (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_right ht hb)
  rw [sum_mul]
  unfold t
  rw [sum_filter]
  refine sum_le_sum fun i hi => ?_
  rw [← mul_ite_zero]
  exact mul_le_mul_of_nonneg_left
    (h _ (mem_product.mp hi).1 _ (mem_product.mp hi).2) (joint_nonneg _ _)

end B22V2
end
end UnitPhysicalMass

/- Source unit CenterDomain.lean -/
section UnitCenterDomain
/- The central set is the intersection of the frozen W with the small
rational neighborhoods. All upper bounds also hold for every subset. -/
noncomputable section
namespace B22V2
open Finset Filter MeasureTheory
open scoped Classical

def unitWide (n : ℕ) := Set.Ioc (0:ℝ) 1 ∩ W n
def centers (J T n : ℕ) :=
  arcs ⌊logs n ^ J⌋₊ (fun _ => logs n ^ T / n)
def centerPart (J T n : ℕ) := unitWide n ∩ centers J T n
def exteriorPart (J T n : ℕ) := unitWide n \ centers J T n

lemma wide_measurable (n : ℕ) : MeasurableSet (unitWide n) := measurableSet_Ioc.inter (measurable_W n)
lemma centers_measurable (J T n : ℕ) : MeasurableSet (centers J T n) := arcs_measurable _ _
lemma center_measurable (J T n : ℕ) : MeasurableSet (centerPart J T n) :=
  (wide_measurable _).inter (centers_measurable _ _ _)
lemma exterior_measurable (J T n : ℕ) : MeasurableSet (exteriorPart J T n) :=
  (wide_measurable _).diff (centers_measurable _ _ _)

lemma centers_volume (J T n : ℕ) :
    volume.real (centers J T n) ≤
      logs n ^ J * (4*(logs n ^ J * (logs n ^ T / (n:ℝ)))) := by
  have hl := logs_pos n
  have hf := Nat.floor_le (show 0 ≤ logs n ^ J by positivity)
  unfold centers
  apply le_trans _ (mul_le_mul_of_nonneg_right hf (by positivity))
  apply volume_arcs (fun _ _ => by positivity)
  intro q hq
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (mem_Icc.mp hq).2).trans hf) (by positivity)

lemma centers_rep {J T n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (h : θ ∈ centers J T n) :
    ∃ q c : ℕ, ∃ τ : ℝ, 1 ≤ q ∧ (q:ℝ) ≤ logs n ^ J ∧ |τ| ≤ logs n ^ T ∧
      θ = (c:ℝ)/q + τ/n := by
  have hl := logs_pos n
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  obtain ⟨q,c,hq,hd,_,_,h'⟩ := mem_arcs.mp h
  refine ⟨q,c,(θ-(c:ℝ)/q)*n,hq,(Nat.cast_le.mpr hd).trans (Nat.floor_le (by positivity)),?_,?_⟩
  · rw [abs_mul,abs_of_pos hp]
    exact (le_div_iff₀ hp).mp h'
  · rw [mul_div_cancel_right₀ _ hp.ne']; ring

lemma allTone_contract (n : ℕ) (θ : ℝ) :
    allTone n θ = contract n (fun x y => E (((x:ℝ)+y-n)*θ)) := by
  simp only [allTone,pairTone,ite_true,contract,pairCore]

lemma allTone_cont (n : ℕ) : Continuous (allTone n) := by
  unfold allTone pairTone
  simp only [ite_true]
  apply continuous_finsetSum
  intro a _
  apply continuous_finsetSum
  intro b _
  exact continuous_const.mul (E_cont.comp (continuous_const.mul continuous_id'))

def wideTotal (n : ℕ) := ∫ θ in unitWide n, allTone n θ
def centerTotal (J T n : ℕ) := ∫ θ in centerPart J T n, allTone n θ
def exteriorTotal (J T n : ℕ) := ∫ θ in exteriorPart J T n, allTone n θ

lemma integrable_wide (n : ℕ) : IntegrableOn (allTone n) (unitWide n) volume :=
  ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    ((allTone_cont n).intervalIntegrable 0 1)).mono_set Set.inter_subset_left

lemma center_split (J T n : ℕ) : wideTotal n = centerTotal J T n + exteriorTotal J T n := by
  have he : exteriorPart J T n = unitWide n \ centerPart J T n := by
    ext x
    simp only [exteriorPart,centerPart,Set.mem_sdiff,Set.mem_inter_iff]
    tauto
  unfold wideTotal centerTotal exteriorTotal
  rw [he,setIntegral_sdiff (center_measurable J T n) (integrable_wide n) Set.inter_subset_left]
  abel

end B22V2
end
end UnitCenterDomain

/- Source unit Completion.lean -/
section UnitCompletion
/- Fill only the wide-arc kernel. No exact zero-offset pairing is estimated. -/
noncomputable section
namespace B22V2
open Finset MeasureTheory
open scoped Classical

def offset (n x y : ℕ) := (x:ℤ) + y - n
def kernelW (n x y : ℕ) := major n (offset n x y)
def retained (p x y : ℕ) :=
  ((x+y:ℕ) : ZMod p) ≠ 0 ∧ totalGate (target p) (x+y)
def restrictedW (p : ℕ) :=
  contract (target p) (fun x y => if passPair p x y then kernelW (target p) x y else 0)
def supplement (p : ℕ) :=
  contract (target p) (fun x y => if passPair p x y ∧ ¬ retained p x y
    then kernelW (target p) x y else 0)

lemma major_set (n : ℕ) (h : ℤ) :
    major n h = ∫ θ in unitWide n, E ((h:ℝ)*θ) := by
  unfold major unitWide
  rw [intervalIntegral.integral_of_le zero_le_one,integral_indicator (measurable_W n),
    Measure.restrict_restrict (measurable_W n),Set.inter_comm]

lemma wide_contract (n : ℕ) : wideTotal n = contract n (kernelW n) := by
  let f := fun (a b : Atom) (θ : ℝ) =>
    pairCore n a b * E (((offset n a.1 b.1):ℝ)*θ)
  have he : allTone n = fun θ => ∑ a ∈ pool n, ∑ b ∈ pool n, f a b θ := by
    funext θ
    simp only [allTone_contract,contract,f,offset,Int.cast_sub,Int.cast_add,Int.cast_natCast]
  have hi : ∀ a b, IntegrableOn (f a b) (unitWide n) volume := by
    intro a b
    have hc : Continuous (f a b) :=
      continuous_const.mul (E_cont.comp (continuous_const.mul continuous_id'))
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (hc.intervalIntegrable 0 1)).mono_set Set.inter_subset_left
  rw [wideTotal,he,integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => hi a b))]
  apply sum_congr rfl
  intro a _
  rw [integral_finsetSum _ (fun b _ => hi a b)]
  refine sum_congr rfl fun b _ => ?_
  rw [kernelW,major_set,← integral_const_mul]

variable {p : ℕ} [hp : Fact p.Prime]

theorem independent_contract (P : 8 ≤ p) :
    independent (target p) = contract (target p)
      (fun x y => if passPair p x y ∧ retained p x y then -kernelW (target p) x y else 0) := by
  have hI : independent (target p) = physicalSum p (fun t u v => sheet p t (u+v)) := by
    rw [independent_raw]
    simp only [physicalSum,active,sum_filter,ite_sum_zero]
    exact sum_congr rfl fun a ha => sum_congr rfl fun b hb => raw_term P ha hb
  rw [hI,physical_contract]
  apply contract_congr
  intro x _ y _
  rw [← Nat.cast_add,sheet_integer,← ite_and]
  by_cases h : passPair p x y ∧ retained p x y
  · have hh := h.2.2.2.2
    have hne : (x:ℤ) + y - (target p:ℤ) ≠ 0 := by omega
    rw [ite_eq_left h]
    unfold retained at h
    rw [ite_eq_left h,kernelW,offset,Nat.cast_add,complement_formula,ite_eq_right hne,zero_sub]
  · rw [ite_eq_right h]
    unfold retained at h
    rw [ite_eq_right h]

theorem completion (P : 8 ≤ p) :
    independent (target p) = supplement p - restrictedW p := by
  rw [independent_contract P,supplement,restrictedW,contract_sub]
  apply contract_congr
  intro x _ y _
  by_cases hx : passPair p x y <;> by_cases hy : retained p x y <;> simp [hx,hy]

end B22V2
end
end UnitCompletion

/- Source unit HigherDivisor.lean -/
section UnitHigherDivisor
/- Exact higher divisor coefficients τ_k = ζ^k, for the sharp logarithmic
exponents in (15), (19) and the large-value moments. -/
noncomputable section
namespace B22V2
open Finset B22Mob
open scoped Classical

def tau (k x : ℕ) : ℝ := (zeta ^ k) x

lemma tau_zero (x : ℕ) : tau 0 x = if x = 1 then 1 else 0 := by
  rw [tau,pow_zero,ArithmeticFunction.one_apply]

lemma tau_succ (k x : ℕ) :
    tau (k+1) x = ∑ d ∈ x.divisors, tau k d := by
  unfold tau zeta
  rw [pow_succ,ArithmeticFunction.coe_mul_zeta_apply]

lemma tau_one {x : ℕ} (hx : x ≠ 0) : tau 1 x = 1 := by
  unfold tau zeta
  rw [pow_one,ArithmeticFunction.natCoe_apply,ArithmeticFunction.zeta_apply_ne hx,Nat.cast_one]

lemma tau_two (x : ℕ) : tau 2 x = divCount x := by
  rw [tau_succ 1]
  have he : (∑ d ∈ x.divisors, tau 1 d) = ∑ _d ∈ x.divisors, (1:ℝ) :=
    sum_congr rfl fun _ hd => tau_one (Nat.pos_of_mem_divisors hd).ne'
  rw [he]
  simp [divCount]

lemma tau_add (i j x : ℕ) :
    tau (i+j) x = ∑ d ∈ x.divisors, tau i d * tau j (x/d) := by
  unfold tau
  rw [pow_add,ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal
    (fun a b => (zeta ^ i) a * (zeta ^ j) b)]

lemma tau_nonneg (k x : ℕ) : 0 ≤ tau k x := by
  induction k generalizing x with
  | zero => rw [tau_zero]; split <;> simp
  | succ k ih => rw [tau_succ]; exact sum_nonneg fun _ _ => ih _

lemma sum_surject_le {α β : Type*} [DecidableEq β] {s : Finset α} {t : Finset β}
    (e : α → β) {f : β → ℝ} {g : α → ℝ}
    (hg : ∀ x ∈ s, 0 ≤ g x)
    (h : ∀ y ∈ t, ∃ x ∈ s, e x = y ∧ f y ≤ g x) :
    (∑ y ∈ t, f y) ≤ ∑ x ∈ s, g x := by
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun x => e x ∈ t) s) (fun x hx _ => hg x hx))
  rw [← sum_fiberwise_eq_sum_filter]
  refine sum_le_sum fun y hy => ?_
  obtain ⟨x,hx,he,hf⟩ := h y hy
  exact hf.trans (single_le_sum (fun z hz => hg z (mem_filter.mp hz).1) (mem_filter.mpr ⟨hx,he⟩))

theorem tau_mul (k a b : ℕ) : tau k (a*b) ≤ tau k a * tau k b := by
  induction k generalizing a b with
  | zero =>
    by_cases he : a*b = 1
    · have ha : a = 1 := Nat.eq_one_of_dvd_one (he ▸ dvd_mul_right a b)
      have hb : b = 1 := Nat.eq_one_of_dvd_one (he ▸ dvd_mul_left b a)
      simp [ha,hb,tau_zero]
    · apply le_trans (b := (0:ℝ)) _ (mul_nonneg (tau_nonneg _ _) (tau_nonneg _ _))
      simp [tau_zero,he]
  | succ k ih =>
    rw [tau_succ,tau_succ,tau_succ,sum_mul]
    simp_rw [mul_sum]
    rw [← sum_product']
    apply sum_surject_le (fun i => i.1*i.2)
      (fun _ _ => mul_nonneg (tau_nonneg _ _) (tau_nonneg _ _))
    intro x hx
    obtain ⟨hd,hp⟩ := Nat.mem_divisors.mp hx
    obtain ⟨i,j,hi,hj,he⟩ := Nat.dvd_mul.mp hd
    obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hp
    exact ⟨(i,j),mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hi,ha⟩,Nat.mem_divisors.mpr ⟨hj,hb⟩⟩,
      he,he ▸ ih i j⟩

theorem tau_pointwise (i j x : ℕ) : tau i x * tau j x ≤ tau (i*j) x := by
  induction i generalizing x with
  | zero =>
    by_cases hx : x = 1
    · subst x
      have he : tau j 1 = 1 := by
        induction j with
        | zero => simp [tau_zero]
        | succ j ih => simp [tau_succ,ih]
      simp [tau_zero,he]
    · simp [tau_zero,hx]
  | succ i ih =>
    rw [tau_succ,sum_mul,Nat.succ_mul,tau_add]
    refine sum_le_sum fun d hd => ?_
    have hb := tau_mul j d (x/d)
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)] at hb
    apply (mul_le_mul_of_nonneg_left hb (tau_nonneg i d)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ih _) (tau_nonneg _ _)

theorem tau_harm (k n : ℕ) :
    (∑ x ∈ Icc 1 n, tau k x / x) ≤ logs n ^ k := by
  induction k generalizing n with
  | zero =>
    simp only [tau_zero,ite_div,zero_div,sum_ite_eq',Nat.cast_one,pow_zero]
    split <;> norm_num
  | succ k ih =>
    simp only [tau_succ,sum_div]
    rw [div_swap n (fun x d => tau k d / x),pow_succ]
    apply le_trans _ (mul_le_mul_of_nonneg_right (ih n) (logs_pos _).le)
    rw [sum_mul]
    refine sum_le_sum fun d _ => ?_
    apply le_trans _ (mul_le_mul_of_nonneg_left
      ((sum_one_div_le (n/d)).trans (logs_mono (Nat.div_le_self _ _)))
      (div_nonneg (tau_nonneg k d) (Nat.cast_nonneg d)))
    rw [mul_sum]
    exact sum_le_sum fun j _ => by rw [Nat.cast_mul,div_mul_div_comm,mul_one]

theorem tau_sum (k n : ℕ) :
    (∑ x ∈ Icc 1 n, tau (k+1) x) ≤ (n:ℝ)*logs n ^ k := by
  simp_rw [tau_succ]
  rw [div_swap n (fun _ d => tau k d)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (tau_harm k n) (Nat.cast_nonneg n))
  rw [mul_sum]
  refine sum_le_sum fun d _ => ?_
  simp only [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  apply (mul_le_mul_of_nonneg_right Nat.cast_div_le (tau_nonneg k d)).trans
  exact le_of_eq (by ring)

end B22V2
end
end UnitHigherDivisor

/- Source unit SharpMass.lean -/
section UnitSharpMass
noncomputable section
namespace B22V2
open Finset B22Mob
open scoped Classical

lemma sharp_mass (n x : ℕ) : rawMass n x ≤ tau 4 x * logs n := by
  let s : Finset (Σ _ : ℕ, ℕ) := x.divisors.sigma fun a => a.divisors
  let F := fun i : Σ _ : ℕ, ℕ => divCount (x/i.1) * logs n
  have he : (∑ i ∈ s, F i) = tau 4 x * logs n := by
    unfold s F
    rw [sum_sigma,tau_add 2 2,sum_mul]
    refine sum_congr rfl fun a _ => ?_
    simp only [tau_two,sum_const,nsmul_eq_mul,divCount,mul_assoc]
  rw [← he]
  unfold rawMass
  apply sum_le_sum_of_injOn (fun i => i.2)
  · rintro ⟨m,a,d⟩ h ⟨l,b,e⟩ h' he
    have hm : m = x := (mem_filter.mp h).2
    have hl : l = x := (mem_filter.mp h').2
    simp only at he
    rw [hm,hl,he]
  · intro i hi
    obtain ⟨⟨m,a,d⟩,ht,rfl⟩ := mem_image.mp hi
    obtain ⟨hm,rfl⟩ := mem_filter.mp ht
    obtain ⟨_,ha,_,_,_,hd⟩ := (mem_pool_iff _ _ _ _).mp hm
    exact mem_sigma.mpr ⟨ha,(mem_filter.mp hd).1⟩
  · intro a ha
    obtain ⟨h₁,h₂⟩ := mem_filter.mp ha
    subst x
    have hle := (Nat.div_le_self a.1 a.2.1).trans (mem_Icc.mp (pool_facts h₁).1).2
    simp only [bare,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_neg]
    exact (mul_le_of_le_one_left (abs_nonneg _) (mu_le a.2.2)).trans (rest_abs _ hle)
  · exact fun _ _ _ => mul_nonneg (divCount_nonneg _) (logs_pos _).le

theorem sharp_square (n x : ℕ) : rawMass n x ^ 2 ≤ tau 16 x * logs n ^ 2 := by
  apply (pow_le_pow_left₀ (mass_positive _ _) (sharp_mass n x) 2).trans
  rw [mul_pow,sq (tau 4 x)]
  exact mul_le_mul_of_nonneg_right (tau_pointwise 4 4 x) (sq_nonneg _)

theorem sharp_energy (n : ℕ) :
    (∑ x ∈ Icc 1 n, rawMass n x ^ 2) ≤ (n:ℝ) * logs n ^ 17 := by
  apply (sum_le_sum fun x _ => sharp_square n x).trans
  rw [← sum_mul]
  apply (mul_le_mul_of_nonneg_right (tau_sum 15 n) (sq_nonneg _)).trans
  rw [mul_assoc,← pow_add]

end B22V2
end
end UnitSharpMass

/- Source unit LineMass.lean -/
section UnitLineMass
noncomputable section
namespace B22V2
open Finset
open scoped Classical

def lineEnergy (n : ℕ) := (n:ℝ)*logs n ^ 17
def pairIndex (i : ℕ × ℕ) := i.1+i.2
def shiftSize (n : ℕ) (i : ℕ × ℕ) := (offset n i.1 i.2).natAbs

lemma lineEnergy_nonneg (n : ℕ) : 0 ≤ lineEnergy n := by
  unfold lineEnergy
  have h := logs_pos n
  positivity

lemma joint_line {n : ℕ} {s : Finset (ℕ × ℕ)} (hs : s ⊆ grid n) {m : ℕ}
    (hf : ∀ i ∈ s, pairIndex i = m) :
    (∑ i ∈ s, joint n i) ≤ lineEnergy n := by
  have hl : Set.InjOn Prod.fst (↑s : Set (ℕ × ℕ)) := by
    intro a ha b hb h
    have hu := hf a ha
    have hv := hf b hb
    unfold pairIndex at hu hv
    exact Prod.ext h (by omega)
  have hr : Set.InjOn Prod.snd (↑s : Set (ℕ × ℕ)) := by
    intro a ha b hb h
    have hu := hf a ha
    have hv := hf b hb
    unfold pairIndex at hu hv
    exact Prod.ext (by omega) h
  have hd (e : ℕ × ℕ → ℕ) (hi : Set.InjOn e (↑s : Set (ℕ × ℕ)))
      (h : ∀ i ∈ grid n, e i ∈ Icc 1 n) :
      (∑ i ∈ s, rawMass n (e i)^2) ≤ lineEnergy n := by
    apply le_trans _ (sharp_energy n)
    apply sum_le_sum_of_injOn e hi _ (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _)
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact h i (hs hi)
  have h₁ := hd _ hl (fun _ hi => (mem_product.mp hi).1)
  have h₂ := hd _ hr (fun _ hi => (mem_product.mp hi).2)
  have h : 2 * (∑ i ∈ s, joint n i) ≤ lineEnergy n + lineEnergy n := by
    apply le_trans _ (add_le_add h₁ h₂)
    rw [mul_sum,← sum_add_distrib]
    exact sum_le_sum fun i _ => by unfold joint; nlinarith [sq_nonneg (rawMass n i.1-rawMass n i.2)]
  linarith

lemma joint_lines (n : ℕ) (t : Finset ℕ) :
    (∑ i ∈ grid n with pairIndex i ∈ t, joint n i) ≤ (t.card:ℝ) * lineEnergy n := by
  rw [← sum_fiberwise_eq_sum_filter,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun m _ => joint_line (filter_subset _ _) (m := m)
    (fun _ hi => (mem_filter.mp hi).2)

lemma joint_shift (n h : ℕ) :
    (∑ i ∈ grid n with shiftSize n i = h, joint n i) ≤ 2 * lineEnergy n := by
  let t := ({n-h,n+h} : Finset ℕ)
  have he : (t.card:ℝ) ≤ 2 := by
    exact_mod_cast (show t.card ≤ 2 by
      apply (card_insert_le _ _).trans
      simp)
  apply le_trans _ ((joint_lines n t).trans (mul_le_mul_of_nonneg_right he (lineEnergy_nonneg n)))
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => joint_nonneg _ _)
  intro i hi
  obtain ⟨hi,hu⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hi,?_⟩
  simp only [t,pairIndex,mem_insert,mem_singleton]
  unfold shiftSize offset at hu
  omega

lemma joint_shifts (n K : ℕ) :
    (∑ i ∈ grid n with shiftSize n i ∈ Icc 1 K, joint n i * divCount (shiftSize n i)) ≤
      2 * lineEnergy n * ((K:ℝ)*logs K) := by
  rw [← sum_fiberwise_eq_sum_filter]
  apply le_trans _ (mul_le_mul_of_nonneg_left (divCount_sum K)
    (mul_nonneg (by norm_num) (lineEnergy_nonneg n)))
  rw [mul_sum]
  refine sum_le_sum fun h _ => ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right (joint_shift n h) (divCount_nonneg _))
  rw [sum_mul]
  exact le_of_eq (sum_congr rfl fun _ hi => by rw [(mem_filter.mp hi).2])

end B22V2
end
end UnitLineMass

/- Source unit Ramanujan.lean -/
section UnitRamanujan
/- Signed frequencies, including q = 1. Only the original finite lemmas
for all residues and Möbius inversion are used. -/
noncomputable section
namespace B22V2
open Finset B22Finite B22Mob
open scoped Classical

def reduced (q : ℕ) := (range q).filter (fun a => a.Coprime q)
def ram (q : ℕ) (h : ℤ) : ℂ :=
  ∑ a ∈ reduced q, E ((h:ℝ)*((a:ℝ)/q))

lemma E_std {q : ℕ} [NeZero q] (h : ℤ) (a : ℕ) :
    E ((h:ℝ)*((a:ℝ)/q)) = ZMod.stdAddChar ((h:ZMod q) * (a:ZMod q)) := by
  rw [← Int.cast_natCast (R := ZMod q),← Int.cast_mul,ZMod.stdAddChar_coe]
  unfold E
  push_cast
  ring_nf

lemma signed_orth (h : ℤ) {k : ℕ} (hk : 0 < k) :
    (∑ j ∈ range k, E ((h:ℝ)*((j:ℝ)/k))) = if k ∣ h.natAbs then (k:ℂ) else 0 := by
  let _ : NeZero k := ⟨hk.ne'⟩
  simp_rw [E_std]
  rw [range_to_zmod k (fun j => ZMod.stdAddChar ((h:ZMod k) * j)),ortha]
  simp only [ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_dvd]

lemma signed_mult (h : ℤ) {q s : ℕ} (hs : s ∈ q.divisors) :
    (∑ a ∈ range q, if s ∣ a then E ((h:ℝ)*((a:ℝ)/q)) else 0) =
      if q/s ∣ h.natAbs then ((q/s:ℕ):ℂ) else 0 := by
  have hp := Nat.pos_of_mem_divisors hs
  have hq := (Nat.mem_divisors.mp hs).2
  have he := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hs)
  have hk : 0 < q/s := Nat.pos_of_ne_zero (by intro e; rw [e,mul_zero] at he; exact hq he.symm)
  rw [← signed_orth h hk]
  have ht := range_mult (q/s) hp (fun a => E ((h:ℝ)*((a:ℝ)/q)))
  rw [he] at ht
  rw [ht]
  refine sum_congr rfl fun a _ => ?_
  have he' : (s:ℝ)*((q/s:ℕ):ℝ) = q := by exact_mod_cast he
  have hr : (s:ℝ) ≠ 0 := by positivity
  rw [Nat.cast_mul,← he',mul_div_mul_left _ _ hr]

theorem ram_formula {q : ℕ} (hq : 1 ≤ q) (h : ℤ) :
    ram q h = ∑ k ∈ q.divisors, if k ∣ h.natAbs then mob (q/k) * (k:ℂ) else 0 := by
  rw [ram,reduced,sum_filter]
  have he (a : ℕ) :
      (if a.Coprime q then E ((h:ℝ)*(a/q:ℝ)) else 0) =
      ∑ s ∈ q.divisors, mob s * (if s ∣ a then E ((h:ℝ)*(a/q:ℝ)) else 0) := by
    have hu := congrArg (fun c => c * E ((h:ℝ)*(a/q:ℝ))) (sieve_coprime a q hq).symm
    simpa only [mob,sum_mul,ite_mul,mul_ite,one_mul,mul_zero,zero_mul] using hu
  simp_rw [he]
  rw [sum_comm,← switch_lift (h := q)
    (fun j k => if k ∣ h.natAbs then mob j * (k:ℂ) else 0)]
  refine sum_congr rfl fun s hs => ?_
  rw [← mul_sum,signed_mult h hs,mul_ite,mul_zero]

lemma mob_norm (s : ℕ) : ‖mob s‖ ≤ 1 := by
  simpa only [mob,Complex.norm_intCast,mu] using mu_le s

def ramMass (q : ℕ) (h : ℤ) : ℝ := ∑ k ∈ q.divisors, if k ∣ h.natAbs then (k:ℝ) else 0

lemma ram_le {q : ℕ} (hq : 1 ≤ q) (h : ℤ) : ‖ram q h‖ ≤ ramMass q h := by
  rw [ram_formula hq]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun k _ => ?_
  split
  · rw [norm_mul,Complex.norm_natCast]
    exact mul_le_of_le_one_left (by positivity) (mob_norm _)
  · simp

end B22V2
end
end UnitRamanujan

/- Source unit HeightBounds.lean -/
section UnitHeightBounds
noncomputable section
namespace B22V2
open Finset Filter Real
open scoped Classical

def widthConst : ℝ := 4 * (256 * (2 / Real.log 2)^2)

lemma widthConst_pos : 0 < widthConst := by
  have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold widthConst
  positivity

lemma base2_log {n : ℕ} (hn : 1 ≤ n) :
    (Nat.log 2 (n+2):ℝ) ≤ 2 / Real.log 2 * logs n := by
  let k := Nat.log 2 (n+2)
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp' : (0:ℝ) < n := by linarith
  have hk : (2:ℝ)^k ≤ n+2 := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : n+2 ≠ 0)
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := Real.log_le_log (by positivity : (0:ℝ)<2^k) (hk.trans (show (n:ℝ)+2 ≤ 3*n by linarith))
  rw [Real.log_pow,Real.log_mul (by norm_num) hp'.ne'] at h
  rw [div_mul_eq_mul_div,le_div_iff₀ h₂]
  change (k:ℝ) * Real.log 2 ≤ 2*logs n
  unfold logs
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3),Real.log_natCast_nonneg n]

lemma B₂_le (n : ℕ) : (B₂ n:ℝ) ≤ (n:ℝ)^(1/3:ℝ) := Nat.floor_le (by positivity)

lemma height_bound {n : ℕ} (hn : 1 ≤ n) :
    (H n:ℝ) ≤ 256 * (n:ℝ)^(1/3:ℝ) * (2 / Real.log 2 * logs n)^2 := by
  unfold H
  push_cast
  exact mul_le_mul (mul_le_mul_of_nonneg_left (B₂_le _) (by norm_num))
    (pow_le_pow_left₀ (by positivity) (base2_log hn) _) (by positivity) (by positivity)

lemma width_bound {n : ℕ} (hn : 1 ≤ n) :
    (B₂ n:ℝ) * (4*((H n:ℝ)/n)) ≤ widthConst * logs n ^ 2 / (n:ℝ)^(1/3:ℝ) := by
  have hp : (0:ℝ)< n := by exact_mod_cast (show 0 < n from hn)
  apply (mul_le_mul (B₂_le _) (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (height_bound hn) hp.le) (by norm_num))
    (by positivity) (by positivity)).trans
  apply le_of_eq
  have he : ((n:ℝ)^(1/3:ℝ))^3 = (n:ℝ) := by
    rw [← Real.rpow_mul_natCast hp.le,show (1/3:ℝ)*((3:ℕ):ℝ) = 1 by norm_num,Real.rpow_one]
  unfold widthConst
  field_simp
  ring_nf
  rw [he, mul_comm]

lemma denominator_bound (p : ℕ) [Fact p.Prime] :
    1 / ((p-1:ℕ):ℝ) ≤ 4 / (target p:ℝ) := by
  have hp := prime_ge_two p
  rw [denom_real, target_real,div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

lemma oneker_div (p : ℕ) [Fact p.Prime] (t : ℕ) :
    ‖kernelCoeff p t 1 / ((p-1:ℕ):ℂ)‖ ≤ 32 * logs (target p) / (target p:ℝ) := by
  rw [norm_div,Complex.norm_natCast,← mul_one_div]
  exact (mul_le_mul (kernel_bound _) (denominator_bound p) (by positivity)
    (mul_nonneg (by norm_num) (logs_pos _).le)).trans (le_of_eq (by ring))

end B22V2
end
end UnitHeightBounds

/- Source unit FareyArcs.lean -/
section UnitFareyArcs
/- Separation on the real line. Both endpoint representatives are still here. -/
noncomputable section
namespace B22V2
open Finset Filter MeasureTheory
open scoped Classical

structure SeparatedArcs (Q : ℕ) (r : ℕ → ℝ) (B : ℝ) : Prop where
  nonneg : 0 ≤ B
  sep : 2 * (Q:ℝ) * B < 1
  widths : ∀ q ∈ Icc 1 Q, 0 ≤ r q ∧ r q * q ≤ B

def width (n q : ℕ) := (H n:ℝ)/((q:ℝ)*n)
def WideRegular (n : ℕ) := SeparatedArcs (B₂ n) (width n) (H n/n:ℝ)

theorem eventual_wide : ∀ᶠ n : ℕ in atTop, WideRegular n := by
  have ht := (powError_limit 2 (by norm_num : (0:ℝ)<1/3)).const_mul widthConst
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),eventually_ge_atTop 1]
    with n h hn
  have hn' : (0:ℝ)< n := by exact_mod_cast (show 0 < n from hn)
  refine ⟨by positivity,?_,?_⟩
  · change widthConst * powError 2 (1/3) n < 1 at h
    rw [powError,← mul_div_assoc] at h
    have hh := (width_bound hn).trans_lt h
    linarith [show (0:ℝ) ≤ (B₂ n:ℝ) * ((H n:ℝ)/n) by positivity]
  · intro q hq
    have hq' : (0:ℝ)< q := by exact_mod_cast (show 0 < q from (mem_Icc.mp hq).1)
    unfold width
    exact ⟨by positivity,le_of_eq (by field_simp)⟩

def clip (r : ℕ → ℝ) (q a : ℕ) := Set.Ioc (0:ℝ) 1 ∩ arc (r q) q a
def band (r : ℕ → ℝ) (q : ℕ) := ⋃ a ∈ numerators q, clip r q a

lemma clip_meas (r : ℕ → ℝ) (q a : ℕ) : MeasurableSet (clip r q a) :=
  measurableSet_Ioc.inter measurableSet_Icc

lemma band_meas (r : ℕ → ℝ) (q : ℕ) : MeasurableSet (band r q) :=
  (numerators q).measurableSet_biUnion (fun _ _ => clip_meas _ _ _)

lemma band_subset (r : ℕ → ℝ) (q : ℕ) : band r q ⊆ Set.Ioc 0 1 := by
  intro θ h
  simp only [band,Set.mem_iUnion] at h
  obtain ⟨_,_,hh⟩ := h
  exact hh.1

lemma unitWide_bands (n : ℕ) : unitWide n = ⋃ q ∈ Icc 1 (B₂ n), band (width n) q := by
  rw [unitWide,W_arcs,arcs]
  simp only [band,clip,width,Set.inter_iUnion]

variable {Q : ℕ} {r : ℕ → ℝ} {B : ℝ}

lemma SeparatedArcs.control (hs : SeparatedArcs Q r B) {q a : ℕ}
    (hq : q ∈ Icc 1 Q) {θ : ℝ} (hθ : θ ∈ arc (r q) q a) :
    |θ*q-a| ≤ B := by
  have hp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q from (mem_Icc.mp hq).1)
  have h : |θ - (a:ℝ)/q| ≤ r q := by
    obtain ⟨h₁,h₂⟩ := hθ
    rw [abs_le]
    constructor <;> linarith
  have he := (mul_le_mul_of_nonneg_right h hp.le).trans (hs.widths q hq).2
  rwa [← abs_of_pos hp,← abs_mul,abs_of_pos hp,sub_mul,div_mul_cancel₀ _ hp.ne'] at he

lemma SeparatedArcs.tiny (hs : SeparatedArcs Q r B) {q : ℕ} (hq : q ∈ Icc 1 Q) :
    B < 1 := by
  have he : (1:ℝ) ≤ Q := by exact_mod_cast (mem_Icc.mp hq).1.trans (mem_Icc.mp hq).2
  nlinarith [hs.sep,hs.nonneg]

lemma SeparatedArcs.unique (hs : SeparatedArcs Q r B)
    {q a s b : ℕ} (hq : q ∈ Icc 1 Q) (ha : a.Coprime q)
    (ht : s ∈ Icc 1 Q) (hb : b.Coprime s) {θ : ℝ}
    (h : θ ∈ arc (r q) q a) (g : θ ∈ arc (r s) s b) :
    q = s ∧ a = b := by
  have h₁ := (mul_le_mul_of_nonneg_right (hs.control hq h) (Nat.cast_nonneg s)).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mem_Icc.mp ht).2) hs.nonneg)
  have h₂ := (mul_le_mul_of_nonneg_right (hs.control ht g) (Nat.cast_nonneg q)).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mem_Icc.mp hq).2) hs.nonneg)
  rw [← Nat.abs_cast (R := ℝ) s,← abs_mul] at h₁
  rw [← Nat.abs_cast (R := ℝ) q,← abs_mul] at h₂
  rw [abs_le] at h₁ h₂
  have hab : a*s < b*q+1 := by
    exact_mod_cast (show (a:ℝ)*s < (b:ℝ)*q+1 by linarith [hs.sep])
  have hba : b*q < a*s+1 := by
    exact_mod_cast (show (b:ℝ)*q < (a:ℝ)*s+1 by linarith [hs.sep])
  have he : a*s = b*q := by omega
  have hqs : q = s := Nat.dvd_antisymm
    (ha.symm.dvd_of_dvd_mul_left (he.symm ▸ dvd_mul_left q b : q ∣ a*s))
    (hb.symm.dvd_of_dvd_mul_left (he ▸ dvd_mul_left s a : s ∣ b*q))
  exact ⟨hqs,Nat.eq_of_mul_eq_mul_right (mem_Icc.mp hq).1 (by rw [hqs] at he ⊢; assumption)⟩

lemma SeparatedArcs.interior (hs : SeparatedArcs Q r B) {q a : ℕ}
    (hq : q ∈ Icc 1 Q) (ha : 1 ≤ a) (haq : a < q) :
    clip r q a = arc (r q) q a := by
  apply Set.inter_eq_right.mpr
  intro θ hθ
  obtain ⟨h₁,h₂⟩ := abs_lt.mp ((hs.control hq hθ).trans_lt (hs.tiny hq))
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (a:ℝ)+1 ≤ q := by exact_mod_cast haq
  have hp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q from (mem_Icc.mp hq).1)
  constructor
  · apply lt_of_mul_lt_mul_right _ hp.le
    linarith
  · exact le_of_mul_le_mul_right (by linarith) hp

end B22V2
end
end UnitFareyArcs

/- Source unit ArcUnwrap.lean -/
section UnitArcUnwrap
/- Integral decomposition for every continuous periodic function. The two
endpoint representatives at q = 1 are joined before using reduced residues. -/
noncomputable section
namespace B22V2
open Finset Filter MeasureTheory
open scoped Classical

variable {Q : ℕ} {r : ℕ → ℝ} {B : ℝ}
  {f : ℝ → ℂ} {q : ℕ}

lemma in_unit_integrable (hf : Continuous f) {s : Set ℝ} (hs : s ⊆ Set.Ioc 0 1) :
    IntegrableOn f s volume :=
  ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (hf.intervalIntegrable 0 1)).mono_set hs

lemma SeparatedArcs.integral_band (h : SeparatedArcs Q r B) (hf : Continuous f)
    (hq : q ∈ Icc 1 Q) :
    (∫ θ in band r q, f θ) = ∑ a ∈ numerators q, ∫ θ in clip r q a, f θ := by
  apply integral_biUnion_finset _ (fun _ _ => clip_meas _ _ _) _
    (fun _ _ => in_unit_integrable hf Set.inter_subset_left)
  intro a ha b hb hne
  exact Set.disjoint_left.mpr fun _ h₁ h₂ =>
    hne (h.unique hq (mem_filter.mp ha).2 hq (mem_filter.mp hb).2 h₁.2 h₂.2).2

lemma SeparatedArcs.integral_bands (h : SeparatedArcs Q r B) (hf : Continuous f) :
    (∫ θ in ⋃ q ∈ Icc 1 Q, band r q, f θ) =
    ∑ q ∈ Icc 1 Q, ∫ θ in band r q, f θ := by
  apply integral_biUnion_finset _ (fun _ _ => band_meas _ _) _
    (fun _ _ => in_unit_integrable hf (band_subset _ _))
  intro q hq s hs hne
  apply Set.disjoint_left.mpr
  intro θ h₁ h₂
  simp only [band,Set.mem_iUnion] at h₁ h₂
  obtain ⟨a,ha,ha'⟩ := h₁
  obtain ⟨b,hb,hb'⟩ := h₂
  exact hne (h.unique hq (mem_filter.mp ha).2 hs (mem_filter.mp hb).2 ha'.2 hb'.2).1

lemma numerators_eq (hq : q ≠ 1) : numerators q = reduced q := by
  ext a
  simp only [numerators,reduced,mem_filter,mem_range,Nat.lt_succ_iff]
  exact ⟨fun ⟨hle,hc⟩ => ⟨hle.lt_of_ne (by
    intro he
    rw [he,Nat.coprime_self] at hc
    contradiction),hc⟩,fun h => ⟨h.1.le,h.2⟩⟩

lemma wrap_left (_hr : 0 ≤ r 1) (hb : r 1 < 1) :
    clip r 1 0 = Set.Ioc 0 (r 1) := by
  ext θ
  simp only [clip,arc,Set.mem_inter_iff,Set.mem_Ioc,Set.mem_Icc,Nat.cast_zero,zero_div]
  exact ⟨fun h => ⟨h.1.1,by linarith [h.2.2]⟩,fun h =>
    ⟨⟨h.1,by linarith [h.2]⟩,by constructor <;> linarith [h.1,h.2]⟩⟩

lemma wrap_right (hr : 0 ≤ r 1) (hb : r 1 < 1) :
    clip r 1 1 = Set.Icc (1-r 1) 1 := by
  ext θ
  simp only [clip,arc,Set.mem_inter_iff,Set.mem_Ioc,Set.mem_Icc,Nat.cast_one,div_one]
  exact ⟨fun h => ⟨h.2.1,h.1.2⟩,fun h => ⟨⟨by linarith [h.1],h.2⟩,
    ⟨h.1,by linarith [h.2]⟩⟩⟩

lemma wrap_integral (hf : Continuous f) (hf' : Function.Periodic f 1)
    (hr : 0 ≤ r 1) (hb : r 1 < 1) :
    (∑ a ∈ numerators 1, ∫ θ in clip r 1 a, f θ) = ∫ b in -r 1..r 1, f b := by
  have he : numerators 1 = {0,1} := by decide
  rw [he,sum_pair (by decide : (0:ℕ) ≠ 1),wrap_left hr hb,wrap_right hr hb,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hr,
    ← intervalIntegral.integral_of_le (show 1-r 1 ≤ 1 by linarith)]
  have h := intervalIntegral.integral_comp_add_right (a := -r 1) (b := 0) f 1
  simp only [hf' _,zero_add,neg_add_eq_sub] at h
  rw [← h,add_comm,intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]

lemma SeparatedArcs.unwrap (h : SeparatedArcs Q r B) (hf : Continuous f)
    (hf' : Function.Periodic f 1) (hq : q ∈ Icc 1 Q) :
    (∫ θ in band r q, f θ) =
      ∑ a ∈ reduced q, ∫ b in -r q..r q, f (b + (a:ℝ)/q) := by
  have hr := (h.widths q hq).1
  rw [h.integral_band hf hq]
  by_cases he : q = 1
  · subst q
    have hb := (h.widths 1 hq).2.trans_lt (h.tiny hq)
    simp only [Nat.cast_one,mul_one] at hb
    rw [wrap_integral hf hf' hr hb,show reduced 1 = {0} by decide]
    simp only [sum_singleton,Nat.cast_zero,zero_div,add_zero]
  rw [numerators_eq he]
  refine sum_congr rfl fun a ha => ?_
  obtain ⟨ha,hc⟩ := mem_filter.mp ha
  have hpos : 1 ≤ a := Nat.pos_of_ne_zero (by intro ho; simp [ho,he] at hc)
  rw [h.interior hq hpos (mem_range.mp ha),arc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : (a:ℝ)/q-r q ≤ (a:ℝ)/q+r q),
    intervalIntegral.integral_comp_add_right,neg_add_eq_sub,add_comm (r q)]

theorem unwrap_wide {n : ℕ} (hn : WideRegular n) (hf : Continuous f)
    (hf' : Function.Periodic f 1) :
    (∫ θ in unitWide n, f θ) = ∑ q ∈ Icc 1 (B₂ n), ∑ a ∈ reduced q,
      ∫ b in -width n q..width n q, f (b+(a:ℝ)/q) := by
  rw [unitWide_bands,hn.integral_bands hf]
  exact sum_congr rfl fun _ hq => hn.unwrap hf hf' hq

def arcWave (r : ℝ) (h : ℤ) : ℂ := ∫ b in -r..r, E ((h:ℝ)*b)

theorem major_decomposition {n : ℕ} (hn : WideRegular n) (h : ℤ) :
    major n h = ∑ q ∈ Icc 1 (B₂ n), ram q h * arcWave (width n q) h := by
  have hf : Continuous (fun θ => E ((h:ℝ)*θ)) := E_cont.comp (continuous_const.mul continuous_id')
  have hf' : Function.Periodic (fun θ => E ((h:ℝ)*θ)) 1 := by
    intro θ
    simp only [mul_add,mul_one,E_add,int_E]
  rw [major_set,unwrap_wide hn hf hf']
  refine sum_congr rfl fun q _ => ?_
  rw [ram,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  simp only [mul_add,E_add,arcWave,intervalIntegral.integral_mul_const]
  exact mul_comm _ _

end B22V2
end
end UnitArcUnwrap

/- Source unit RamanujanAverage.lean -/
section UnitRamanujanAverage
noncomputable section
namespace B22V2
open Finset B22Mob
open scoped Classical

theorem ram_avg {Q : ℕ} {h : ℤ} (hh : h ≠ 0) {f : ℕ → ℝ} {T : ℝ}
    (hf : ∀ q ∈ Icc 1 Q, 0 ≤ f q) (hT : 0 ≤ T)
    (ht : ∀ k ∈ Icc 1 Q, (∑ j ∈ Icc 1 (Q/k), (k:ℝ) * f (k*j)) ≤ T) :
    (∑ q ∈ Icc 1 Q, ‖ram q h‖ * f q) ≤ divCount h.natAbs * T := by
  let F := fun q k => (if k ∣ h.natAbs then (k:ℝ) else 0) * f q
  have hb (q : ℕ) (hq : q ∈ Icc 1 Q) : ‖ram q h‖ * f q ≤ ∑ k ∈ q.divisors, F q k := by
    simpa only [F,ramMass,sum_mul] using mul_le_mul_of_nonneg_right
      (ram_le (mem_Icc.mp hq).1 h) (hf q hq)
  apply (sum_le_sum hb).trans
  rw [div_swap Q F]
  let t := (Icc 1 Q).filter (fun k => k ∣ h.natAbs)
  have hc : t ⊆ h.natAbs.divisors := fun k hk => Nat.mem_divisors.mpr
    ⟨(mem_filter.mp hk).2,Int.natAbs_ne_zero.mpr hh⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hc)) hT)
  rw [← nsmul_eq_mul,← sum_const]
  unfold t
  rw [sum_filter]
  refine sum_le_sum fun k hk => ?_
  by_cases h : k ∣ h.natAbs
  · simpa only [F,ite_eq_left h] using ht k hk
  · simp [F,h]

lemma ram_plain {Q : ℕ} {h : ℤ} (hh : h ≠ 0) :
    (∑ q ∈ Icc 1 Q, ‖ram q h‖) ≤ divCount h.natAbs * Q := by
  have hu (k : ℕ) (_ : k ∈ Icc 1 Q) :
      (∑ _j ∈ Icc 1 (Q/k), (k:ℝ)*1) ≤ Q := by
    simp only [mul_one,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
    exact_mod_cast Nat.div_mul_le_self Q k
  simpa only [mul_one] using ram_avg (Q := Q) hh (f := fun _ => 1)
    (fun _ _ => zero_le_one) (Nat.cast_nonneg _) hu

lemma ram_harm {Q : ℕ} {h : ℤ} (hh : h ≠ 0) :
    (∑ q ∈ Icc 1 Q, ‖ram q h‖ / q) ≤ divCount h.natAbs * logs Q := by
  have hu (k : ℕ) (hk : k ∈ Icc 1 Q) :
      (∑ j ∈ Icc 1 (Q/k), (k:ℝ)*(1 / ((k*j:ℕ):ℝ))) ≤ logs Q := by
    have hp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k from (mem_Icc.mp hk).1)
    apply le_trans _ ((sum_one_div_le (Q/k)).trans (logs_mono (Nat.div_le_self _ _)))
    refine sum_le_sum fun j _ => le_of_eq ?_
    rw [Nat.cast_mul,← mul_div_assoc]
    exact mul_div_mul_left 1 _ hp.ne'
  simpa only [mul_one_div] using ram_avg (Q := Q) hh (f := fun q => 1/(q:ℝ))
    (fun _ _ => by positivity) (logs_pos _).le hu

end B22V2
end
end UnitRamanujanAverage

/- Source unit MajorBound.lean -/
section UnitMajorBound
noncomputable section
namespace B22V2
open Finset MeasureTheory
open scoped Classical

lemma arcWave_short {r : ℝ} (hr : 0 ≤ r) (h : ℤ) : ‖arcWave r h‖ ≤ 2*r := by
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (fun _ _ => (E_norm _).le)).trans
  rw [one_mul,sub_neg_eq_add,abs_of_nonneg (by positivity),two_mul]

lemma arcWave_osc {h : ℤ} (hh : h ≠ 0) (r : ℝ) :
    ‖arcWave r h‖ ≤ 1/(Real.pi*h.natAbs) := by
  let c := ((2 * Real.pi * (h:ℝ) : ℝ):ℂ) * Complex.I
  have hc : c ≠ 0 := by
    unfold c
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) Complex.I_ne_zero
  have he : (fun x : ℝ => E ((h:ℝ)*x)) = (fun x : ℝ => Complex.exp (c*x)) := by
    funext x
    unfold E c
    push_cast
    ring_nf
  have hm (x : ℝ) : ‖Complex.exp (c*x)‖ = 1 := by
    rw [← congrFun he x]
    exact E_norm _
  have hcn : ‖c‖ = 2 * (Real.pi*h.natAbs) := by
    unfold c
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_mul,abs_of_pos (by positivity),Nat.cast_natAbs,Int.cast_abs,mul_assoc]
  rw [arcWave,he,integral_exp_mul_complex hc,norm_div,hcn]
  apply (div_le_div_of_nonneg_right (norm_sub_le _ _) (by positivity)).trans
  rw [hm,hm,show (1:ℝ)+1 = 2 by norm_num,
    div_mul_eq_div_div,div_self (by norm_num : (2:ℝ) ≠ 0)]

lemma B₂_small {n : ℕ} (hn : 1 ≤ n) : B₂ n ≤ n := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  apply Nat.cast_le (α := ℝ) |>.mp
  exact (B₂_le n).trans ((Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (1/3:ℝ)≤1)).trans_eq
    (Real.rpow_one _))

theorem major_short {n : ℕ} (hn : 1 ≤ n) (hw : WideRegular n) {h : ℤ} (hh : h ≠ 0) :
    ‖major n h‖ ≤ divCount h.natAbs * (2*H n*logs n/n) := by
  have hb := (ram_harm (Q := B₂ n) hh).trans
    (mul_le_mul_of_nonneg_left (logs_mono (B₂_small hn)) (divCount_nonneg _))
  rw [major_decomposition hw]
  apply (norm_sum_le _ _).trans
  rw [show divCount h.natAbs * (2*H n*logs n/n) =
    divCount h.natAbs * logs n * (2*H n/n) by ring]
  apply le_trans _ (mul_le_mul_of_nonneg_right hb (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun q _ => ?_
  rw [norm_mul]
  apply (mul_le_mul_of_nonneg_left (arcWave_short (by unfold width; positivity) h)
    (norm_nonneg _)).trans
  unfold width
  exact le_of_eq (by simp only [div_eq_mul_inv,mul_inv_rev]; ring)

theorem major_osc {n : ℕ} (hw : WideRegular n) {h : ℤ} (hh : h ≠ 0) :
    ‖major n h‖ ≤ divCount h.natAbs * B₂ n / (Real.pi*h.natAbs) := by
  rw [major_decomposition hw]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (div_le_div_of_nonneg_right (ram_plain hh) (by positivity))
  rw [sum_div]
  refine sum_le_sum fun q _ => ?_
  rw [norm_mul,← mul_one_div]
  exact mul_le_mul_of_nonneg_left (arcWave_osc hh _) (norm_nonneg _)

end B22V2
end
end UnitMajorBound

/- Source unit Subpower.lean -/
section UnitSubpower
/- Pointwise power losses only on sets with power savings.
The moment number is chosen *after* the fixed exponent. -/
noncomputable section
namespace B22V2
open Finset Filter Topology
open scoped Classical

theorem logs_lt_power {a : ℝ} (ha : 0 < a) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, logs n ^ k ≤ (n:ℝ)^a := by
  filter_upwards [(powError_limit k ha).eventually (ge_mem_nhds zero_lt_one),
    eventually_ge_atTop 1] with n h hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  exact (div_le_one (by positivity : (0:ℝ)< (n:ℝ)^a)).mp h

theorem divisor_subpower {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ Icc 1 n, divCount x ≤ (n:ℝ)^a := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2/a)
  have hk' := (div_lt_iff₀' ha).mp hk
  have hk₀ : k ≠ 0 := by intro h; subst k; norm_num at hk'
  filter_upwards [logs_lt_power zero_lt_one (2^k),eventually_ge_atTop 1] with n h hn
  intro x hx
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.rpow_one] at h
  apply (pow_le_pow_iff_left₀ (divCount_nonneg _) (by positivity) hk₀).mp
  have he := (single_le_sum (f := fun y => divCount y ^ k)
    (fun y _ => pow_nonneg (divCount_nonneg _) _) hx).trans (moment_sum k n)
  apply (he.trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))).trans
  rw [← sq,← Real.rpow_mul_natCast (Nat.cast_nonneg n),← Real.rpow_two]
  exact Real.rpow_le_rpow_of_exponent_le hn' hk'.le

theorem mass_subpower {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ Icc 1 n, rawMass n x ≤ (n:ℝ)^a := by
  have ha' : 0 < a/4 := by positivity
  filter_upwards [divisor_subpower ha',logs_lt_power ha' 1] with n hd hl
  intro x hx
  rw [pow_one] at hl
  apply (mass_bound n x).trans
  apply (mul_le_mul (pow_le_pow_left₀ (divCount_nonneg _) (hd x hx) 3) hl
    (logs_pos n).le (by positivity)).trans
  rw [← pow_succ,← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  exact le_of_eq (by push_cast; ring_nf)

theorem joint_subpower {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, ∀ i ∈ grid n, joint n i ≤ (n:ℝ)^a := by
  filter_upwards [mass_subpower (show 0 < a/2 by positivity),eventually_ge_atTop 1] with n h hn
  intro i hi
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  obtain ⟨hx,hy⟩ := mem_product.mp hi
  apply (mul_le_mul (h _ hx) (h _ hy) (mass_positive _ _) (by positivity)).trans
  rw [← Real.rpow_add hp,add_halves]

end B22V2
end
end UnitSubpower

/- Source unit SupplementSets.lean -/
section UnitSupplementSets
noncomputable section
namespace B22V2
open Finset Filter Topology
open scoped Classical

def corners (n : ℕ) :=
  (Icc 0 (edge n) ×ˢ Icc 0 (edge n)) ∪ (Icc (n-edge n) n ×ˢ Icc (n-edge n) n)

lemma edge_le (n : ℕ) : (edge n:ℝ) ≤ (n:ℝ)^(4/5:ℝ) := Nat.floor_le (by positivity)

lemma corners_count {n : ℕ} (hn : 1 ≤ n) :
    ((corners n).card:ℝ) ≤ 8 * (n:ℝ)^(8/5:ℝ) := by
  have he : (edge n:ℝ)+1 ≤ 2*(n:ℝ)^(4/5:ℝ) := by
    linarith [edge_le n, Real.one_le_rpow (show (1:ℝ) ≤ n by exact_mod_cast hn)
      (by norm_num : (0:ℝ) ≤ 4/5)]
  have ht : (corners n).card ≤ (edge n+1)*(edge n+1) + (edge n+1)*(edge n+1) := by
    unfold corners
    apply (card_union_le _ _).trans
    rw [card_product,card_product,Nat.card_Icc,Nat.card_Icc,Nat.sub_zero]
    exact Nat.add_le_add le_rfl (Nat.mul_le_mul (by omega) (by omega))
  apply (Nat.cast_le (α := ℝ) |>.mpr ht).trans
  push_cast
  have hh := mul_self_le_mul_self (by positivity) he
  rw [show (8/5:ℝ) = 4/5+4/5 by norm_num,Real.rpow_add
    (by exact_mod_cast (show 0 < n from hn) : 0 < (n:ℝ))]
  linarith

def middleGap (n : ℕ) (i : ℕ × ℕ) := shiftSize n i ∈ Icc 1 (interiorGap n)
def endGap (n : ℕ) (i : ℕ × ℕ) :=
  i.1+i.2 ≤ edge n ∨ 2*n-edge n ≤ i.1+i.2

lemma end_mem {n : ℕ} {i : ℕ × ℕ} (hi : i ∈ grid n) (h : endGap n i) :
    i ∈ corners n := by
  obtain ⟨hx,hy⟩ := mem_product.mp hi
  simp only [mem_Icc] at hx hy
  simp only [corners,mem_union,mem_product,mem_Icc]
  unfold endGap at h
  omega

lemma end_shift {n : ℕ} {i : ℕ × ℕ} (hi : i ∈ grid n) (h : endGap n i) :
    n-edge n ≤ shiftSize n i ∧ shiftSize n i ≤ n := by
  obtain ⟨hx,hy⟩ := mem_product.mp hi
  simp only [mem_Icc] at hx hy
  unfold endGap at h
  unfold shiftSize offset
  omega

lemma lost_cover (p : ℕ) {i : ℕ × ℕ} (hi : i ∈ grid (target p))
    (h : ¬ retained p i.1 i.2) :
    pairIndex i ∈ mults (2*target p) p ∨ middleGap (target p) i ∨ endGap (target p) i := by
  obtain ⟨hx,hy⟩ := mem_product.mp hi
  simp only [mem_Icc] at hx hy
  by_cases hz : ((i.1+i.2 : ℕ):ZMod p) = 0
  · exact Or.inl (mem_filter.mpr ⟨mem_Icc.mpr (by unfold pairIndex; omega),
      (ZMod.natCast_eq_zero_iff _ _).mp hz⟩)
  have hg : ¬ totalGate (target p) (i.1+i.2) := fun ht => h ⟨hz,ht⟩
  have he : i.1+i.2 ≠ target p := by
    intro he
    apply hz
    rw [he,ZMod.natCast_eq_zero_iff]
    exact dvd_mul_left _ _
  unfold totalGate at hg
  dsimp only at hg
  right
  simp only [middleGap,shiftSize,offset,mem_Icc,endGap,edge]
  omega

theorem edge_eventual : ∀ᶠ n : ℕ in atTop, 2*edge n ≤ n := by
  filter_upwards [(powError_limit 0 (by norm_num : (0:ℝ)<1/5)).eventually
    (ge_mem_nhds (by norm_num : (0:ℝ)<1/2)),eventually_ge_atTop 1] with n h hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  change powError 0 (1/5) n ≤ 1/2 at h
  rw [powError,pow_zero,div_le_div_iff₀ (by positivity) (by norm_num),one_mul,one_mul] at h
  have he := mul_le_mul h (edge_le n) (Nat.cast_nonneg _) (by positivity)
  rw [← Real.rpow_add hp,show (1/5:ℝ)+4/5=1 by norm_num,Real.rpow_one] at he
  exact_mod_cast he

lemma gap_small : ∀ᶠ n : ℕ in atTop,
    (interiorGap n:ℝ) ≤ (n:ℝ)^(2/3:ℝ)/logs n^262 := by
  filter_upwards [logs_lt_power (by norm_num : (0:ℝ)<1/24) 262,eventually_ge_atTop 1] with n h hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  have hl := logs_pos n
  have hu : (n:ℝ)^(5/8:ℝ) ≤ (n:ℝ)^(2/3:ℝ)/logs n^262 := by
    rw [le_div_iff₀ (by positivity)]
    apply (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ (n:ℝ)^(5/8:ℝ))).trans
    rw [← Real.rpow_add hp,show (5/8:ℝ)+1/24=2/3 by norm_num]
  have hb : logs n ≤ logBudget n := add_le_add_right (Real.log_le_log hp (by linarith : (n:ℝ) ≤ n+2)) _

  have hbb := hl.trans_le hb
  unfold interiorGap B₁ logCutoff
  rw [Nat.cast_max,Nat.cast_max,max_le_iff,max_le_iff]
  exact ⟨(Nat.floor_le (by positivity)).trans
    ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num : (1/4:ℝ) ≤ 5/8)).trans hu),
    (Nat.floor_le (by positivity)).trans hu,
    (Nat.floor_le (by positivity)).trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hl.le hb _))⟩

end B22V2
end
end UnitSupplementSets

/- Source unit SupplementBounds.lean -/
section UnitSupplementBounds
noncomputable section
namespace B22V2
open Filter Finset Topology
open scoped Classical

def pairBill (n : ℕ) (i : ℕ × ℕ) := joint n i * ‖kernelW n i.1 i.2‖
def lineBill (p : ℕ) :=
  ∑ i ∈ grid (target p) with pairIndex i ∈ mults (2*target p) p, pairBill (target p) i
def middleBill (n : ℕ) := ∑ i ∈ grid n with middleGap n i, pairBill n i
def endBill (n : ℕ) := ∑ i ∈ grid n with endGap n i, pairBill n i

lemma bill_nonneg (n : ℕ) (i : ℕ × ℕ) : 0 ≤ pairBill n i :=
  mul_nonneg (joint_nonneg _ _) (norm_nonneg _)

lemma supplement_le (p : ℕ) :
    ‖supplement p‖ ≤ lineBill p + middleBill (target p) + endBill (target p) := by
  apply (contract_le _ _).trans
  unfold lineBill middleBill endBill
  simp only [sum_filter,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have h := bill_nonneg (target p) i
  have h₁ : 0 ≤ (if pairIndex i ∈ mults (2 * target p) p then pairBill (target p) i else 0) := by
    split <;> first | assumption | exact le_rfl
  have h₂ : 0 ≤ (if middleGap (target p) i then pairBill (target p) i else 0) := by
    split <;> first | assumption | exact le_rfl
  have h₃ : 0 ≤ (if endGap (target p) i then pairBill (target p) i else 0) := by
    split <;> first | assumption | exact le_rfl
  by_cases he : passPair p i.1 i.2 ∧ ¬retained p i.1 i.2
  · rw [ite_eq_left he]
    change pairBill (target p) i ≤ _
    rcases lost_cover p hi he.2 with h' | h' | h'
    · rw [ite_eq_left h']
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_right h₂) h₃
    · rw [ite_eq_left h']
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_left h₁) h₃
    · rw [ite_eq_left h']
      exact le_add_of_nonneg_left (add_nonneg h₁ h₂)
  · rw [ite_eq_right he,norm_zero,mul_zero]
    exact add_nonneg (add_nonneg h₁ h₂) h₃

lemma lineBill_le (p : ℕ) [h : Fact p.Prime] :
    lineBill p ≤ 4 * lineEnergy (target p) *
      (widthConst * logs (target p)^2 / (target p:ℝ)^(1/3:ℝ)) := by
  have ht := joint_lines (target p) (mults (2*target p) p)
  have hc : (mults (2*target p) p).card = 4 := by
    rw [mult_count _ h.out.pos,show 2*target p = 4*p by unfold target; ring,
      Nat.mul_div_cancel _ h.out.pos]
  rw [hc,Nat.cast_ofNat] at ht
  unfold lineBill pairBill kernelW
  have hw := widthConst_pos
  apply le_trans _ (mul_le_mul_of_nonneg_right ht (by positivity))
  rw [sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    ((major_volume (target_pos p) _).trans (width_bound (target_pos p))) (joint_nonneg _ _)

lemma middleBill_le {n : ℕ} (hn : 1 ≤ n) (hw : WideRegular n) :
    middleBill n ≤ 2 * lineEnergy n * ((interiorGap n:ℝ) * logs (interiorGap n)) *
      (2*H n*logs n/(n:ℝ)) := by
  have h := logs_pos n
  apply le_trans _ (mul_le_mul_of_nonneg_right (joint_shifts n (interiorGap n)) (by positivity))
  have he : (grid n).filter (middleGap n) =
      (grid n).filter (fun i => shiftSize n i ∈ Icc 1 (interiorGap n)) := by
    ext i
    simp [middleGap]
  rw [sum_mul,middleBill,he]
  refine sum_le_sum fun i hi => ?_
  have hpos : 1 ≤ (offset n i.1 i.2).natAbs := (mem_Icc.mp (mem_filter.mp hi).2).1
  have hne : offset n i.1 i.2 ≠ 0 := by omega
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (major_short hn hw hne) (joint_nonneg _ _)

def endCost (n : ℕ) :=
  (n:ℝ)^(1/60:ℝ) * ((n:ℝ)^(1/60:ℝ)*(n:ℝ)^(1/3:ℝ)/(Real.pi*((n:ℝ)/2)))

lemma endCost_nonneg (n : ℕ) : 0 ≤ endCost n := by unfold endCost; positivity

theorem endpoint_uniform :
    ∀ᶠ n : ℕ in atTop, ∀ i ∈ grid n, endGap n i → pairBill n i ≤ endCost n := by
  filter_upwards [eventual_wide,edge_eventual,eventually_ge_atTop 1,
    divisor_subpower (by norm_num : (0:ℝ)<1/60),joint_subpower (by norm_num : (0:ℝ)<1/60)]
    with n hw he hn hd hj
  intro i hi hg
  obtain ⟨hl,hu⟩ := end_shift hi hg
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  have h' : 1 ≤ shiftSize n i := by omega
  have hne : offset n i.1 i.2 ≠ 0 := by unfold shiftSize at h'; omega
  have hh : (n:ℝ)/2 ≤ ((offset n i.1 i.2).natAbs:ℝ) := by
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (show n ≤ shiftSize n i * 2 by omega)
  apply mul_le_mul (hj i hi) _ (norm_nonneg _) (by positivity)
  apply (major_osc hw hne).trans
  exact div_le_div₀ (by positivity) (mul_le_mul (hd _ (mem_Icc.mpr ⟨h',hu⟩)) (B₂_le n)
    (Nat.cast_nonneg _) (by positivity)) (by positivity)
      (mul_le_mul_of_nonneg_left hh Real.pi_pos.le)

theorem endBill_le : ∀ᶠ n : ℕ in atTop,
    endBill n ≤ 8 * (n:ℝ)^(8/5:ℝ) * endCost n := by
  filter_upwards [endpoint_uniform,eventually_ge_atTop 1] with n he hn
  have hc : (grid n).filter (endGap n) ⊆ corners n := by
    intro i hi
    exact end_mem (mem_filter.mp hi).1 (mem_filter.mp hi).2
  have hb := (Nat.cast_le.mpr (card_le_card hc)).trans (corners_count hn)
  apply le_trans _ (mul_le_mul_of_nonneg_right hb (endCost_nonneg n))
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun i hi => he i (mem_filter.mp hi).1 (mem_filter.mp hi).2

end B22V2
end
end UnitSupplementBounds

/- Source unit SupplementRate.lean -/
section UnitSupplementRate
/- The sharp budget is charged after folding both outer masks. -/
noncomputable section
namespace B22V2
open Filter Finset Topology
open scoped Classical

lemma lineBill_rate : ∀ᶠ p : ℕ in atTop, ∀ _hp : p.Prime,
    lineBill p ≤ (target p:ℝ) * (4*widthConst/logs (target p)^241) := by
  filter_upwards [target_tendsto.eventually
    (logs_lt_power (by norm_num : (0:ℝ)<1/3) 260)] with p h
  intro hp
  let _ : Fact p.Prime := ⟨hp⟩
  have hl := logs_pos (target p)
  have hw := widthConst_pos
  apply (lineBill_le p).trans
  apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
    (by positivity : 0 ≤ widthConst * logs (target p)^2) (by positivity) h)
    (mul_nonneg (by norm_num) (lineEnergy_nonneg (target p)))).trans
  unfold lineEnergy
  exact le_of_eq (by field_simp)

lemma gap_le_n : ∀ᶠ n : ℕ in atTop, interiorGap n ≤ n := by
  filter_upwards [gap_small,eventually_ge_atTop 1] with n h hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hh := div_le_self (by positivity : 0 ≤ (n:ℝ)^(2/3:ℝ)) (one_le_pow₀ (logs_ge n) (n:=262))
  exact Nat.cast_le.mp ((h.trans hh).trans (Real.rpow_le_self_of_one_le hn' (by norm_num)))

lemma middleBill_rate : ∀ᶠ n : ℕ in atTop, middleBill n ≤ (n:ℝ) * (widthConst/logs n ^ 241) := by
  filter_upwards [eventual_wide,gap_small,gap_le_n,eventually_ge_atTop 1] with n hw hg hle hn
  have hl := logs_pos n
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  have hq := height_bound hn
  have hb := mul_le_mul hg (logs_mono hle) (logs_pos _).le (by positivity)
  have h₁ := mul_le_mul_of_nonneg_left hb (mul_nonneg
    (by norm_num : (0:ℝ) ≤ 2) (lineEnergy_nonneg n))
  have h₂ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ) ≤ 2)) hl.le) hn'.le
  apply (middleBill_le hn hw).trans
  apply (mul_le_mul h₁ h₂ (by positivity) (mul_nonneg
    (mul_nonneg (by norm_num) (lineEnergy_nonneg n)) (by positivity))).trans
  have he : (n:ℝ)^(2/3:ℝ)*(n:ℝ)^(1/3:ℝ) = (n:ℝ) := by
    rw [← Real.rpow_add hn',show (2/3:ℝ)+1/3 = 1 by norm_num,Real.rpow_one]
  unfold lineEnergy widthConst
  apply le_of_eq
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  field_simp
  linear_combination 4 * he

lemma endBill_rate : ∀ᶠ n : ℕ in atTop,
    endBill n ≤ (n:ℝ) * ((16/Real.pi)/logs n ^ 241) := by
  filter_upwards [endBill_le,logs_lt_power (by norm_num : (0:ℝ)<1/30) 241,
    eventually_ge_atTop 1] with n he hg hn
  have hl := logs_pos n
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  apply he.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hg) hn'.le)
  have hu : (n:ℝ)^(8/5:ℝ)*(n:ℝ)^(1/60:ℝ)*(n:ℝ)^(1/60:ℝ)*
      (n:ℝ)^(1/3:ℝ)*(n:ℝ)^(1/30:ℝ) = (n:ℝ)^2 := by
    rw [← Real.rpow_add hn',← Real.rpow_add hn',← Real.rpow_add hn',← Real.rpow_add hn',
      show (8/5:ℝ)+1/60+1/60+1/3+1/30 = 2 by norm_num,Real.rpow_two]
  unfold endCost
  apply le_of_eq
  field_simp
  linear_combination 16 * hu

def supplementConst := 5*widthConst + 16/Real.pi

theorem supplement_rate : primeBound (fun p _ => supplement p)
    (fun n => supplementConst / logs n ^ 241) := by
  filter_upwards [lineBill_rate,target_tendsto.eventually middleBill_rate,
    target_tendsto.eventually endBill_rate] with p ha hb hc
  intro hp
  apply (supplement_le p).trans
  apply (add_le_add (add_le_add (ha hp) hb) hc).trans
  unfold supplementConst
  exact le_of_eq (by ring)

theorem supplement_small : Sublinear (fun p _ => supplement p) := by
  apply sublinear_of_bound supplement_rate
  exact (logs_tendsto.atTop_pow₀ (by decide : 241 ≠ 0)).const_div_atTop supplementConst

end B22V2
end
end UnitSupplementRate

/- Source unit DiffRules.lean -/
section UnitDiffRules
/- Scaled forward differences on polynomial frequency windows.
   All constants may depend on the fixed order and the window exponent.
   The scaling d is chosen so that log X = d^16 at the last step. -/
noncomputable section
namespace B22Diff

abbrev Family := ℝ → ℝ → ℂ

def len (d : ℝ) := d^16
def step (d : ℝ) := 1/(2*len d)
def shift (F : Family) : Family := fun d t => F d (t+step d)
def diff (F : Family) : Family := fun d t => (d:ℂ)*(F d (t+step d)-F d t)

def iter : ℕ → Family → Family
  | 0,F => F
  | k+1,F => diff (iter k F)

def Control (F : Family) : Prop :=
  ∀ b : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, 2 ≤ d → ∀ t : ℝ, |t| ≤ d^b → ‖F d t‖ ≤ C

def Order (k : ℕ) (F : Family) := ∀ j ≤ k, Control (iter j F)
def Stable (F : Family) := ∀ k, Order k F

variable {F G : Family} {k b : ℕ} {d t : ℝ}

lemma len_ge (hd : 2 ≤ d) : 1 ≤ len d := one_le_pow₀ (by linarith : 1 ≤ d)
lemma len_pos (hd : 2 ≤ d) : 0 < len d := zero_lt_one.trans_le (len_ge hd)
lemma step_pos (hd : 2 ≤ d) : 0 < step d :=
  one_div_pos.mpr (mul_pos (by norm_num) (len_pos hd))

lemma bump (hd : 2 ≤ d) (ht : |t| ≤ d^b) : |t+step d| ≤ d^(b+1) := by
  have hh : step d ≤ 1 := (div_le_one (by linarith [len_ge hd] : 0 < 2*len d)).mpr
    (by linarith [len_ge hd])
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_pos (step_pos hd),pow_succ]
  nlinarith [one_le_pow₀ (by linarith : 1 ≤ d) (n := b)]

lemma Control.const (c : ℂ) : Control (fun _ _ => c) := by
  intro b
  exact ⟨‖c‖+1,by positivity,fun _ _ _ _ => le_add_of_nonneg_right zero_le_one⟩

lemma Control.add (h : Control F) (g : Control G) :
    Control (fun d t => F d t + G d t) := by
  intro b
  obtain ⟨A,hA,ha⟩ := h b
  obtain ⟨B,hB,hb⟩ := g b
  exact ⟨A+B,by positivity,fun d hd t ht =>
    (norm_add_le _ _).trans (add_le_add (ha d hd t ht) (hb d hd t ht))⟩

lemma Control.mul (h : Control F) (g : Control G) :
    Control (fun d t => F d t * G d t) := by
  intro b
  obtain ⟨A,hA,ha⟩ := h b
  obtain ⟨B,hB,hb⟩ := g b
  exact ⟨A*B,by positivity,fun d hd t ht =>
    (norm_mul _ _).trans_le (mul_le_mul (ha d hd t ht) (hb d hd t ht) (norm_nonneg _) hA.le)⟩

lemma Control.move (h : Control F) : Control (shift F) := by
  intro b
  obtain ⟨C,hC,he⟩ := h (b+1)
  exact ⟨C,hC,fun d hd t ht => he d hd _ (bump hd ht)⟩

lemma next (k : ℕ) (F : Family) : iter (k+1) F = iter k (diff F) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg diff ih

lemma diff_mul (F G : Family) :
    diff (fun d t => F d t * G d t) =
      fun d t => shift F d t * diff G d t + diff F d t * G d t := by
  funext d t
  unfold diff shift
  ring

lemma split (F : Family) (k : ℕ) :
    Order (k+1) F ↔ Control F ∧ Order k (diff F) := by
  constructor
  · intro h
    exact ⟨h 0 (Nat.zero_le _),fun j hj => by rw [←next]; exact h _ (by omega)⟩
  · rintro ⟨h,g⟩ (_|j) hj
    · exact h
    · rw [next]; exact g _ (by omega)

end B22Diff
end
end UnitDiffRules

/- Source unit DiffClass.lean -/
section UnitDiffClass
/- A discrete reciprocal lemma. No inversion is needed outside d ≥ 2. -/
noncomputable section
namespace B22Diff

variable {F G A B : Family} {k : ℕ}

def Agree (F G : Family) := ∀ d : ℝ, 2 ≤ d → ∀ t : ℝ, F d t = G d t

lemma Agree.move (e : Agree F G) (k : ℕ) : Agree (iter k F) (iter k G) := by
  induction k with
  | zero => exact e
  | succ k ih =>
    intro d hd t
    rw [iter,iter,diff,diff,ih d hd,ih d hd]

lemma Control.congr (h : Control F) (e : Agree F G) : Control G := by
  intro b
  obtain ⟨C,hC,hb⟩ := h b
  exact ⟨C,hC,fun d hd t ht => (congrArg norm (e d hd t)).symm.trans_le (hb _ hd _ ht)⟩

namespace Order

lemma congr (h : Order k F) (e : Agree F G) : Order k G :=
  fun j hj => (h _ hj).congr (e.move j)

lemma down (h : Order (k+1) F) : Order k F :=
  fun j hj => h _ (by omega)

lemma move (h : Order k F) : Order k (shift F) := by
  have eq (j : ℕ) : iter j (shift F) = shift (iter j F) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [iter,ih]; rfl
  intro j hj
  rw [eq]
  exact (h j hj).move

lemma add (h : Order k F) (g : Order k G) :
    Order k (fun d t => F d t + G d t) := by
  have eq (j : ℕ) :
      iter j (fun d t => F d t + G d t) = fun d t => iter j F d t + iter j G d t := by
    induction j with
    | zero => rfl
    | succ j ih => rw [iter,ih,iter,iter]; funext; unfold diff; ring
  intro j hj
  rw [eq]
  exact (h j hj).add (g j hj)

lemma mul (h : Order k F) (g : Order k G) :
    Order k (fun d t => F d t * G d t) := by
  induction k generalizing F G with
  | zero =>
    intro j hj
    obtain rfl := Nat.eq_zero_of_le_zero hj
    exact (h 0 le_rfl).mul (g 0 le_rfl)
  | succ k ih =>
    rw [split,diff_mul]
    exact ⟨((split _ _).mp h).1.mul ((split _ _).mp g).1,
      (ih h.down.move ((split _ _).mp g).2).add
        (ih ((split _ _).mp h).2 g.down)⟩

end Order

namespace Stable

lemma const (c : ℂ) : Stable (fun _ _ => c) := by
  intro k
  induction k generalizing c with
  | zero =>
    intro j hj
    obtain rfl := Nat.eq_zero_of_le_zero hj
    exact Control.const _
  | succ k ih =>
    rw [split]
    exact ⟨Control.const c,(ih 0).congr (by intro d _ t; simp [diff])⟩

lemma congr (h : Stable F) (e : Agree F G) : Stable G := fun k => (h k).congr e

lemma mul (h : Stable F) (g : Stable G) : Stable (fun d t => F d t * G d t) :=
  fun k => (h k).mul (g k)

lemma add (h : Stable F) (g : Stable G) : Stable (fun d t => F d t + G d t) :=
  fun k => (h k).add (g k)

lemma sub (h : Stable F) (g : Stable G) : Stable (fun d t => F d t - G d t) :=
  (h.add ((const (-1)).mul g)).congr (by intro d _ t; ring)

lemma move (h : Stable F) : Stable (shift F) := fun k => (h k).move

theorem reciprocal (hB : Control B) (hA : Stable (diff A))
    (h : ∀ d : ℝ, 2 ≤ d → ∀ t : ℝ, A d t * B d t = 1) : Stable B := by
  intro k
  induction k with
  | zero =>
    intro j hj
    obtain rfl := Nat.eq_zero_of_le_zero hj
    exact hB
  | succ k ih =>
    rw [split]
    refine ⟨hB,((((const (-1) k).mul ih.move).mul ih).mul (hA k)).congr ?_⟩
    intro d hd t
    dsimp only [shift,diff]
    linear_combination (d:ℂ) * B d (t+step d) * h d hd t - (d:ℂ) * B d t * h d hd (t+step d)

end Stable
end B22Diff
end
end UnitDiffClass

/- Source unit DiffSeries.lean -/
section UnitDiffSeries
/- Only absolutely convergent L-series are used in these identities. -/
noncomputable section
namespace B22Diff
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

def w (t : ℝ) : ℝ := -2*Real.pi*t
def s (d t : ℝ) : ℂ := 1 + ((1/len d:ℝ):ℂ) + Complex.I * (w t:ℂ)
def Z : Family := fun d t => LSeries 1 (s d t)
def G : Family := fun d t => LSeries (fun n => (μ n:ℂ)) (s d t)
def H : Family := fun d t => Z d t - 1/(s d t-1)
def P : Family := fun d t => 1-1/s d t

variable {d t : ℝ}

lemma s_re (d t : ℝ) : (s d t).re = 1+1/len d := by simp [s]
lemma s_im (d t : ℝ) : (s d t).im = w t := by simp [s]

lemma line (hd : 2 ≤ d) (t : ℝ) : 1 < (s d t).re := by
  rw [s_re]
  exact lt_add_of_pos_right _ (one_div_pos.mpr (len_pos hd))

lemma s_size (hd : 2 ≤ d) (t : ℝ) : 1 < ‖s d t‖ :=
  (line hd t).trans_le (Complex.re_le_norm _)

lemma s_ne (hd : 2 ≤ d) (t : ℝ) : s d t ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans (s_size hd t))

lemma pole_ne (hd : 2 ≤ d) (t : ℝ) : s d t - 1 ≠ 0 := by
  intro e
  have ht := line hd t
  rw [sub_eq_zero.mp e,Complex.one_re] at ht
  exact lt_irrefl _ ht

lemma inverse (hd : 2 ≤ d) (t : ℝ) : Z d t * G d t = 1 :=
  LSeries_one_mul_Lseries_moebius (line hd t)

lemma trigonometric (hd : 2 ≤ d) (t : ℝ) :
    1 ≤ ‖Z d 0‖^3 * ‖Z d t‖^4 * ‖Z d (2*t)‖ := by
  have hh := DirichletCharacter.norm_LSeries_product_ge_one
    (1 : DirichletCharacter ℂ 1) (one_div_pos.mpr (len_pos hd)) (w t)
  have he : s d 0 = 1 + ((1/len d:ℝ):ℂ) := by simp [s,w]
  have hi : s d (2*t) = 1 + ((1/len d:ℝ):ℂ) + 2*Complex.I*(w t:ℂ) := by
    unfold s w
    push_cast
    ring
  rw [Z,Z,Z,he,hi]
  simpa only [s,one_pow,DirichletCharacter.LSeries_modOne_eq,norm_mul,norm_pow,ge_iff_le] using hh

lemma fourth (hd : 2 ≤ d) (t : ℝ) :
    ‖G d t‖^4 ≤ ‖Z d 0‖^3 * ‖Z d (2*t)‖ := by
  have h := mul_le_mul_of_nonneg_right (trigonometric hd t)
    (by positivity : 0 ≤ ‖G d t‖^4)
  rw [one_mul] at h
  refine h.trans_eq ?_
  rw [show ‖Z d 0‖^3 * ‖Z d t‖^4 * ‖Z d (2*t)‖ * ‖G d t‖^4 =
    ‖Z d 0‖^3 * ‖Z d (2*t)‖ * (‖Z d t‖*‖G d t‖)^4 by ring,
    ←norm_mul,inverse hd,norm_one,one_pow,mul_one]

end B22Diff
end
end UnitDiffSeries

/- Source unit DiffPole.lean -/
section UnitDiffPole
/- Control the reciprocal using the pole-subtracted series alone.
   At a point where |G| ≥ 1 the unshifted |Z| is already ≤ 1.
   Doubling the height can only decrease the norm of the pole term. -/
noncomputable section
namespace B22Diff

variable {d t C : ℝ}

lemma double_pole (hd : 2 ≤ d) (t : ℝ) :
    ‖1/(s d (2*t)-1)‖ ≤ ‖1/(s d t-1)‖ := by
  rw [norm_div,norm_div,norm_one]
  apply one_div_le_one_div_of_le (norm_pos_iff.mpr (pole_ne hd t))
  rw [←sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),←Complex.normSq_eq_norm_sq,
    ←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,s_re,s_im,w]
  nlinarith [sq_nonneg (Real.pi*t)]

lemma at_double (hd : 2 ≤ d) (t : ℝ) :
    ‖Z d (2*t)‖ ≤ ‖H d (2*t)‖ + (‖Z d t‖ + ‖H d t‖) := by
  have h1 := norm_sub_le (Z d t) (H d t)
  rw [H,sub_sub_cancel] at h1
  have h2 := (norm_add_le (H d (2*t)) (1/(s d (2*t)-1))).trans
    (add_le_add le_rfl ((double_pole hd t).trans h1))
  simpa only [H,sub_add_cancel] using h2

lemma at_origin (hd : 2 ≤ d) : ‖Z d 0‖ ≤ ‖H d 0‖ + len d := by
  have hp := len_pos hd
  have he : s d 0-1 = ((1/len d:ℝ):ℂ) := by simp [s,w]
  have hh := norm_add_le (H d 0) (1/(s d 0-1))
  have e : ‖1/(s d 0-1)‖ = len d := by
    rw [he,←Complex.ofReal_one,←Complex.ofReal_div,one_div_one_div,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  rw [e,H,sub_add_cancel] at hh
  exact hh

lemma at_large (hd : 2 ≤ d) (hg : 1 ≤ ‖G d t‖) : ‖Z d t‖ ≤ 1 := by
  refine (le_mul_of_one_le_right (norm_nonneg _) hg).trans_eq ?_
  rw [←norm_mul,inverse hd,norm_one]

lemma len_base (hd : 2 ≤ d) : d ≤ len d := by
  simpa only [len,pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ d) (show 1 ≤ 16 by norm_num)

lemma fourth_root (hd : 2 ≤ d) (hC : 0 < C) (h0 : ‖H d 0‖ ≤ C*d)
    (h1 : ‖H d t‖ ≤ C*d) (h2 : ‖H d (2*t)‖ ≤ C*d) :
    ‖G d t‖ ≤ (2*C+1)*d^13 := by
  have hD : 1 ≤ d := by linarith
  have hp : 0 < d := by linarith
  by_cases hg : 1 ≤ ‖G d t‖
  · have hz : ‖Z d 0‖ ≤ (2*C+1)*d^16 := by
      apply (at_origin hd).trans
      rw [len]
      nlinarith [show d ≤ d^16 from len_base hd]
    have hu : ‖Z d (2*t)‖ ≤ (2*C+1)*d^4 := by
      apply (at_double hd t).trans
      have ha : d ≤ d^4 := by simpa using pow_le_pow_right₀ hD (show 1 ≤ 4 by decide)
      nlinarith [at_large hd hg]
    apply le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity)
    exact (fourth hd t).trans ((mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz 3)
      hu (norm_nonneg _) (by positivity)).trans_eq (by ring))
  · exact (not_le.mp hg).le.trans (one_le_mul_of_one_le_of_one_le
      (by linarith) (one_le_pow₀ hD))

end B22Diff
end
end UnitDiffPole

/- Source unit DiffScale.lean -/
section UnitDiffScale
/- A single Euler summation estimate will supply all the analytic
   information. It is quantified separately over the order and height. -/
noncomputable section
namespace B22Diff

def RemainderBound : Prop :=
  ∀ k b : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, 2 ≤ d → ∀ t : ℝ, |t| ≤ d^b →
    d^(15*k) * ‖iter k H d t‖ ≤ C*d

def lowH : Family := fun d t => H d t / (d:ℂ)
def highH : Family := fun d t => (d:ℂ)^14 * diff H d t

lemma iter_mul (k : ℕ) (F : Family) (a : ℝ → ℂ) :
    iter k (fun d t => a d * F d t) = fun d t => a d * iter k F d t := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iter,ih,iter]; funext d t; unfold diff; ring

lemma iter_div (k : ℕ) (F : Family) (a : ℝ → ℂ) :
    iter k (fun d t => F d t / a d) = fun d t => iter k F d t / a d := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iter,ih,iter]; funext d t; unfold diff; ring

namespace RemainderBound

variable (h : RemainderBound)
include h

lemma low : Stable lowH := by
  intro k j _ b
  obtain ⟨C,hC,hb⟩ := h j b
  refine ⟨C,hC,fun d hd t ht => ?_⟩
  have hp : 0 < d := by linarith
  unfold lowH
  rw [iter_div,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,div_le_iff₀ hp]
  exact (le_mul_of_one_le_left (norm_nonneg _)
    (one_le_pow₀ (by linarith : 1 ≤ d))).trans (hb _ hd _ ht)

lemma high : Stable highH := by
  intro k j _ b
  obtain ⟨C,hC,hb⟩ := h (j+1) b
  refine ⟨C,hC,fun d hd t ht => ?_⟩
  have hp : 0 < d := by linarith
  unfold highH
  rw [iter_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,←next]
  apply le_of_mul_le_mul_right _ hp
  rw [mul_right_comm,←pow_succ]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith : 1 ≤ d)
    (show 15 ≤ 15*(j+1) by omega)) (norm_nonneg _)).trans (hb _ hd _ ht)

lemma reciprocal_bound (b : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, 2 ≤ d → ∀ t : ℝ, |t| ≤ d^b → ‖G d t‖ ≤ C*d^13 := by
  obtain ⟨C,hC,hb⟩ := h 0 (b+1)
  simp only [iter,mul_zero,pow_zero,one_mul] at hb
  refine ⟨2*C+1,by positivity,fun d hd t ht => ?_⟩
  have hp : 0 < d := by linarith
  have hu : 2*|t| ≤ d^(b+1) := by
    rw [pow_succ,mul_comm _ d]
    exact mul_le_mul hd ht (abs_nonneg _) hp.le
  exact fourth_root hd hC (hb d hd 0 (by rw [abs_zero]; positivity))
    (hb d hd t (by linarith [abs_nonneg t]))
    (hb d hd (2*t) (by rwa [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]))

end RemainderBound
end B22Diff
end
end UnitDiffScale

/- Source unit DiffRatio.lean -/
section UnitDiffRatio
/- Clearing the simple pole by P = (s-1)/s keeps the regularised
   function bounded on long vertical intervals. -/
noncomputable section
namespace B22Diff

def V : Family := fun d t => 1/s d t
def rootC := -(Real.pi:ℂ)*Complex.I

lemma s_step (d t : ℝ) (hd : 2 ≤ d) : diff s d t = rootC / d^15 := by
  have hp : (d:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  unfold diff s w step len rootC
  push_cast
  field_simp
  ring

lemma flat (a : ℝ → ℂ) (h : Control (fun d _ => a d)) : Stable (fun d _ => a d) := by
  intro k
  cases k with
  | zero =>
    intro j hj
    obtain rfl := Nat.eq_zero_of_le_zero hj
    exact h
  | succ k =>
    rw [split]
    exact ⟨h,((Stable.const 0) k).congr (by intro d _ t; simp [diff])⟩

lemma short_const : Stable (fun d _ => 1/(d:ℂ)) := by
  refine flat _ fun b => ⟨1,zero_lt_one,fun d hd t _ => ?_⟩
  have hp : 0 < d := by linarith
  rw [norm_div,norm_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,div_le_one hp]
  linarith

lemma s_change : Stable (diff s) := by
  refine (flat (fun d => rootC/(d:ℂ)^15) ?_).congr (fun d hd t => (s_step d t hd).symm)
  refine fun b => ⟨‖rootC‖+1,by positivity,fun d hd t _ => ?_⟩
  have hp : 0 < d := by linarith
  rw [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  exact (div_le_self (norm_nonneg _) (one_le_pow₀ (by linarith : 1 ≤ d))).trans
    (le_add_of_nonneg_right zero_le_one)

lemma velocity : Stable V := by
  refine Stable.reciprocal ?_ s_change (fun d hd t => ?_)
  · intro b
    refine ⟨1,zero_lt_one,fun d hd t _ => ?_⟩
    rw [V,norm_div,norm_one]
    exact div_le_self zero_le_one (s_size hd _).le
  · rw [V,mul_one_div,div_self (s_ne hd t)]

lemma tilt : Stable P := (Stable.const 1).sub velocity

lemma fast_tilt : Stable (fun d t => (d:ℂ)^15 * diff P d t) := by
  refine (((Stable.const rootC).mul velocity.move).mul velocity).congr ?_
  intro d hd t
  have hp : (d:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hs := s_ne hd t
  have ht := s_ne hd (t+step d)
  have hh := s_step d t hd
  unfold diff at hh
  rw [eq_div_iff (pow_ne_zero _ hp)] at hh
  dsimp only [P,V,diff,shift]
  field_simp
  linear_combination -hh

end B22Diff
end
end UnitDiffRatio

/- Source unit DiffClear.lean -/
section UnitDiffClear
/- These factors are inverse on the whole domain in use. The
   subtraction H = Z − 1/(s−1) eliminates division by a small
   distance in the estimates for the inverse. -/
noncomputable section
namespace B22Diff

def cleared : Family := fun d t => (d:ℂ)^14 * (P d t * Z d t)
def back : Family := fun d t => (1 + G d t * (1-H d t))/(d:ℂ)^14

variable {d : ℝ} (hd : 2 ≤ d) (t : ℝ)
include hd

lemma clear_eq : cleared d t = (d:ℂ)^14 * (1 + P d t*(H d t-1)) := by
  have hs := s_ne hd t
  have he := pole_ne hd t
  rw [cleared,P,H]
  field_simp
  ring

lemma back_eq : P d t * back d t = G d t/(d:ℂ)^14 := by
  have hs := s_ne hd t
  have he := pole_ne hd t
  have eq : 1 + G d t * (1-H d t) = G d t * (1 + 1/(s d t-1)) := by
    rw [H]
    linear_combination -(inverse hd t)
  rw [back,eq,←mul_div_assoc,P]
  congr 1
  field_simp
  ring

lemma clear_inverse : cleared d t * back d t = 1 := by
  have hp : (d:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  rw [cleared,mul_assoc,mul_comm (P d t),mul_assoc,back_eq hd,←mul_div_assoc,inverse hd,
    mul_one_div,div_self (pow_ne_zero _ hp)]

omit hd

lemma RemainderBound.base (h : RemainderBound) : Control back := by
  intro b
  obtain ⟨A,hA,ha⟩ := h.reciprocal_bound b
  obtain ⟨B,hB,hb⟩ := h 0 b
  simp only [iter,mul_zero,pow_zero,one_mul] at hb
  refine ⟨1+A*(1+B),by positivity,fun d hd t ht => ?_⟩
  have hp : 0 < d := by linarith
  rw [back,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
    div_le_iff₀ (by positivity)]
  have hu : ‖1-H d t‖ ≤ (1+B)*d := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    linarith [hb d hd t ht]
  refine (norm_add_le _ _).trans ?_
  rw [norm_one,norm_mul]
  refine (add_le_add (one_le_pow₀ (by linarith : 1 ≤ d) (n:=14))
    (mul_le_mul (ha d hd t ht) hu (norm_nonneg _) (by positivity))).trans_eq ?_
  ring

end B22Diff
end
end UnitDiffClear

/- Source unit DiffGain.lean -/
section UnitDiffGain
noncomputable section
namespace B22Diff

def Gain : Prop :=
  ∀ k b : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, 2 ≤ d → ∀ t : ℝ, |t| ≤ d^b →
    ‖iter k G d t‖ ≤ C*d^14

namespace RemainderBound

variable (h : RemainderBound)
include h

lemma forward : Stable (diff cleared) := by
  refine ((tilt.move.mul h.high).add
    (fast_tilt.mul (h.low.sub short_const))).congr ?_
  intro d hd t
  have hp : (d:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  dsimp only [diff,shift,lowH,highH]
  rw [clear_eq hd,clear_eq hd]
  field_simp
  ring

lemma normalized : Stable (fun d t => G d t/(d:ℂ)^14) := by
  have hh := Stable.reciprocal h.base h.forward fun d hd t => clear_inverse hd t
  exact (tilt.mul hh).congr fun d hd t => back_eq hd t

theorem gain : Gain := by
  intro k b
  obtain ⟨C,hC,he⟩ := h.normalized k k le_rfl b
  refine ⟨C,hC,fun d hd t ht => ?_⟩
  have hp : 0 < d := by linarith
  have hh := he d hd t ht
  rw [iter_div,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
    div_le_iff₀ (by positivity)] at hh
  exact hh

end RemainderBound
end B22Diff
end
end UnitDiffGain

/- Source unit DiffCells.lean -/
section UnitDiffCells
/- Unit cells on the positive half-line. The pole is the exact
   integral, so no analytic continuation is needed. -/
noncomputable section
namespace B22Diff
open MeasureTheory Finset
open scoped Function

def left (n : ℕ) := (n:ℝ)+1
def cell (n : ℕ) := Set.Ioc (left n) (left (n+1))
def kern (y : ℝ) : Family := fun d t => (y:ℂ)^(-s d t)

lemma left_ge (n : ℕ) : 1 ≤ left n := le_add_of_nonneg_left (Nat.cast_nonneg _)
lemma left_pos (n : ℕ) : 0 < left n := zero_lt_one.trans_le (left_ge n)
lemma left_step (n : ℕ) : left (n+1) = left n+1 := by simp [left]
lemma left_mono : Monotone left := by
  intro i j h
  exact add_le_add_left (Nat.cast_le.mpr h) _

lemma cells : (⋃ n : ℕ, cell n) = Set.Ioi 1 := by
  have hu : ¬BddAbove (Set.range left) := by
    rintro ⟨M,hM⟩
    obtain ⟨n,hn⟩ := exists_nat_gt M
    have he : left n ≤ M := hM (Set.mem_range_self n)
    unfold left at he
    linarith
  simpa only [cell,Nat.succ_eq_add_one,Order.succ_eq_add_one,Nat.bot_eq_zero,
    show left 0 = 1 by simp [left]] using
    (iUnion_Ioc_map_succ_eq_Ioi (f := left) (fun _ => left_mono bot_le) hu)

lemma cells_pairwise : Pairwise (Disjoint on cell) :=
  left_mono.pairwise_disjoint_on_Ioc_succ

lemma cell_size (n : ℕ) : volume.real (cell n) = 1 := by
  rw [cell,Real.volume_real_Ioc_of_le (left_mono (Nat.le_succ n)),left_step]
  ring

variable {d : ℝ} (hd : 2 ≤ d) (t : ℝ)
include hd

lemma kern_integrable : IntegrableOn (fun y => kern y d t) (Set.Ioi 1) volume :=
  integrableOn_Ioi_cpow_of_lt (by rw [Complex.neg_re]; linarith [line hd t]) zero_lt_one

lemma kern_cell (n : ℕ) : IntegrableOn (fun y => kern y d t) (cell n) volume :=
  (kern_integrable hd t).mono_set fun _ hy => (left_ge n).trans_lt hy.1

lemma integral_pole : (∫ y in Set.Ioi (1:ℝ), kern y d t) = 1 / (s d t-1) := by
  unfold kern
  rw [integral_Ioi_cpow_of_lt (by rw [Complex.neg_re]; linarith [line hd t]) zero_lt_one,
    Complex.ofReal_one,Complex.one_cpow,show -s d t + 1 = -(s d t-1) by ring,neg_div_neg_eq]

lemma pole_series :
    HasSum (fun n : ℕ => ∫ y in cell n, kern y d t) (1/(s d t-1)) := by
  have he := kern_integrable hd t
  rw [←cells] at he
  have hh := hasSum_integral_iUnion (s := cell) (fun _ => measurableSet_Ioc)
    cells_pairwise he
  rwa [cells,integral_pole hd] at hh

omit hd

lemma series (f : ℕ → ℂ) (h : LSeriesSummable f (s d t)) :
    HasSum (fun n : ℕ => f (n+1) * kern (left n) d t) (LSeries f (s d t)) := by
  have he : HasSum (LSeries.term f (s d t)) (LSeries f (s d t)) := h.LSeriesHasSum
  have ht : HasSum (fun n : ℕ => LSeries.term f (s d t) (n+1)) (LSeries f (s d t)) := by
    rw [hasSum_nat_add_iff]
    simpa only [sum_range_one,LSeries.term_zero,add_zero] using he
  apply ht.congr_fun
  intro n
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n),kern,left,Complex.cpow_neg,div_eq_mul_inv]
  push_cast
  rfl

end B22Diff
end
end UnitDiffCells

/- Source unit DiffEuler.lean -/
section UnitDiffEuler
noncomputable section
namespace B22Diff
open MeasureTheory Finset

def defect (n k : ℕ) (d t y : ℝ) :=
  iter k (kern (left n)) d t - iter k (kern y) d t

lemma defect_step (n k : ℕ) (d t y : ℝ) :
    defect n (k+1) d t y = (d:ℂ)*(defect n k d (t+step d) y-defect n k d t y) := by
  simp only [defect,iter,diff]
  ring

variable {d : ℝ} (hd : 2 ≤ d)
include hd

lemma defect_ok (n k : ℕ) (t : ℝ) : IntegrableOn (defect n k d t) (cell n) volume := by
  induction k generalizing t with
  | zero =>
    exact (integrableOn_const (C := kern (left n) d t) measure_Ioc_lt_top.ne).sub
      (kern_cell hd t n)
  | succ k ih =>
    rw [funext (defect_step n k d t)]
    exact ((ih (t+step d)).sub (ih t)).const_mul _

lemma euler (t : ℝ) :
    HasSum (fun n => ∫ y in cell n, defect n 0 d t y) (H d t) := by
  have hz := series t 1 (LSeriesSummable_one_iff.mpr (line hd t))
  simp only [Pi.one_apply,one_mul] at hz
  apply (hz.sub (pole_series hd t)).congr_fun
  intro n
  have hr : IntegrableOn (fun _ => kern (left n) d t) (cell n) volume :=
    integrableOn_const measure_Ioc_lt_top.ne
  simp only [defect,iter]
  rw [integral_sub hr (kern_cell hd t n),setIntegral_const,cell_size,one_smul]

lemma differentiated (k : ℕ) (t : ℝ) :
    HasSum (fun n => ∫ y in cell n, defect n k d t y) (iter k H d t) := by
  induction k generalizing t with
  | zero => exact euler hd t
  | succ k ih =>
    refine (((ih (t+step d)).sub (ih t)).mul_left (d:ℂ)).congr_fun ?_
    intro n
    rw [funext (defect_step n k d t),integral_const_mul,
      integral_sub (defect_ok hd _ _ _) (defect_ok hd _ _ _)]

end B22Diff
end
end UnitDiffEuler

/- Source unit DiffPhase.lean -/
section UnitDiffPhase
/- Phase conventions for the scaled differences and for Fourier
   recovery at the end. The sign in the definition of s is negative. -/
noncomputable section
namespace B22Diff
open Complex

def osc (u : ℝ) := Complex.exp (((2*Real.pi*u:ℝ):ℂ)*I)
def mult (d y : ℝ) := (d:ℂ)*(osc (step d * Real.log y)-1)
def adjust (d y : ℝ) := (len d:ℂ)*(osc (step d * Real.log y)-1)

lemma osc_zero : osc 0 = 1 := by simp [osc]
lemma osc_unit (u : ℝ) : ‖osc u‖ = 1 := Complex.norm_exp_ofReal_mul_I _
lemma osc_add (u v : ℝ) : osc (u+v) = osc u*osc v := by
  unfold osc
  rw [←Complex.exp_add]
  push_cast
  ring_nf

lemma osc_pow (u : ℝ) (j : ℕ) : osc u ^ j = osc (j*u) := by
  induction j with
  | zero => simp [osc_zero]
  | succ j ih =>
    rw [pow_succ,ih,←osc_add,Nat.cast_succ,add_mul,one_mul]

lemma close_exp {x : ℂ} (h : x.re ≤ 0) : ‖Complex.exp x - 1‖ ≤ 2*‖x‖ := by
  by_cases he : ‖x‖ ≤ 1
  · exact Complex.norm_exp_sub_one_le he
  · refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_exp,norm_one]
    linarith [Real.exp_le_one_iff.mpr h]

lemma osc_small (u : ℝ) : ‖osc u - 1‖ ≤ 4*Real.pi*|u| := by
  unfold osc
  refine (close_exp (by simp)).trans_eq ?_
  rw [norm_mul,Complex.norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_mul,
    abs_of_pos (by positivity : 0 < 2*Real.pi)]
  ring

lemma osc_diff (u v : ℝ) : ‖osc u - osc v‖ ≤ 4*Real.pi*|u-v| := by
  have he : osc u - osc v = (osc (u-v)-1)*osc v := by
    rw [sub_mul,one_mul,←osc_add,sub_add_cancel]
  rw [he,norm_mul,osc_unit,mul_one]
  exact osc_small _

variable {y : ℝ}

lemma kern_exp (hy : 0 < y) (d t : ℝ) :
    kern y d t = Complex.exp ((Real.log y:ℂ)*(-s d t)) := by
  rw [kern,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
    Complex.ofReal_log hy.le]

lemma kern_shift (hy : 0 < y) (d t u : ℝ) :
    kern y d (t+u) = kern y d t * osc (u*Real.log y) := by
  rw [kern_exp hy,kern_exp hy,osc,←Complex.exp_add]
  unfold s w
  push_cast
  ring_nf

lemma kern_iter (hy : 0 < y) (d t : ℝ) (k : ℕ) :
    iter k (kern y) d t = kern y d t * mult d y ^ k := by
  induction k generalizing t with
  | zero => simp [iter]
  | succ k ih =>
    rw [iter,diff,ih,ih,kern_shift hy,pow_succ,mult]
    ring

lemma adjusted (hy : 0 < y) (d t : ℝ) (k : ℕ) :
    (d:ℂ)^(15*k)*iter k (kern y) d t = kern y d t * adjust d y ^ k := by
  rw [kern_iter hy,pow_mul,mult,adjust,len,Complex.ofReal_pow,
    ←mul_assoc,mul_comm _ (kern y d t),mul_assoc,←mul_pow]
  ring_nf

end B22Diff
end
end UnitDiffPhase

/- Source unit DiffLocal.lean -/
section UnitDiffLocal
noncomputable section
namespace B22Diff

variable {x y d t : ℝ} {b : ℕ}

lemma log_step (hx : 1 ≤ x) (h : x ≤ y) (he : y ≤ x+1) :
    0 ≤ Real.log y-Real.log x ∧ Real.log y-Real.log x ≤ 1/x := by
  have hp := zero_lt_one.trans_le hx
  have hy := hp.trans_le h
  refine ⟨sub_nonneg.mpr (Real.log_le_log hp h),?_⟩
  rw [←Real.log_div hy.ne' hp.ne']
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [sub_le_iff_le_add,div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
  linarith

lemma kern_norm (hd : 2 ≤ d) (hx : 1 ≤ x) (t : ℝ) : ‖kern x d t‖ ≤ 1/x := by
  have hp := zero_lt_one.trans_le hx
  rw [kern,Complex.norm_cpow_eq_rpow_re_of_pos hp,Complex.neg_re,Real.rpow_neg hp.le,←one_div]
  exact one_div_le_one_div_of_le hp (Real.self_le_rpow_of_one_le hx (line hd t).le)


lemma size (hd : 2 ≤ d) (ht : |t| ≤ d^b) : ‖s d t‖ ≤ (2+2*Real.pi)*d^b := by
  have hp := len_pos hd
  have h0 := one_le_pow₀ (by linarith : 1 ≤ d) (n := b)
  have hl : 1/len d ≤ 1 := (div_le_one hp).mpr (len_ge hd)
  rw [s]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),
    norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,w,
    abs_mul,abs_of_neg (by have := Real.pi_pos; linarith : -2*Real.pi < 0)]
  linarith [mul_le_mul_of_nonneg_left ht Real.pi_pos.le]

lemma kern_diff (hd : 2 ≤ d) (hx : 1 ≤ x) (h : x ≤ y) (he : y ≤ x+1) (t : ℝ) :
    ‖kern x d t - kern y d t‖ ≤ 1/x*(2*(1/x*‖s d t‖)) := by
  have hp := zero_lt_one.trans_le hx
  have hy := hp.trans_le h
  obtain ⟨ha,hb⟩ := log_step hx h he
  let z := ((Real.log y-Real.log x:ℝ):ℂ)*(-s d t)
  have hz : z.re ≤ 0 := by
    unfold z
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
      sub_zero,Complex.neg_re]
    exact mul_nonpos_of_nonneg_of_nonpos ha (neg_nonpos.mpr (zero_lt_one.trans (line hd t)).le)
  have hu : ‖z‖ ≤ 1/x*‖s d t‖ := by
    unfold z
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha,norm_neg]
    exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  have eq : kern y d t - kern x d t = kern x d t * (Complex.exp z - 1) := by
    rw [kern_exp hp,kern_exp hy,mul_sub,mul_one,←Complex.exp_add]
    unfold z
    push_cast
    ring_nf
  rw [norm_sub_rev,eq,norm_mul]
  exact mul_le_mul (kern_norm hd hx t)
    ((close_exp hz).trans (mul_le_mul_of_nonneg_left hu (by norm_num)))
    (norm_nonneg _) (by positivity)

end B22Diff
end
end UnitDiffLocal

/- Source unit DiffWeight.lean -/
section UnitDiffWeight
noncomputable section
namespace B22Diff

def wt (x : ℝ) := 2*Real.pi*(1+Real.log x)

variable {x y d : ℝ}

lemma wt_nn (hx : 1 ≤ x) : 0 ≤ wt x := by
  have := Real.log_nonneg hx
  unfold wt
  positivity

lemma wt_low (hx : 1 ≤ x) : 2*Real.pi ≤ wt x :=
  le_mul_of_one_le_right (by positivity)
    (le_add_of_nonneg_right (Real.log_nonneg hx))

lemma adjust_bound (hd : 2 ≤ d) (hy : 1 ≤ y) :
    ‖adjust d y‖ ≤ 2*Real.pi*Real.log y := by
  have hp := len_pos hd
  rw [adjust,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  refine (mul_le_mul_of_nonneg_left (osc_small _) hp.le).trans_eq ?_
  rw [abs_mul,abs_of_pos (step_pos hd),abs_of_nonneg (Real.log_nonneg hy),step]
  field_simp
  ring

lemma adjust_wt (hd : 2 ≤ d) (hx : 1 ≤ x) (h : x ≤ y) (he : y ≤ x+1) :
    ‖adjust d y‖ ≤ wt x := by
  have hu : 1/x ≤ 1 := (div_le_one (zero_lt_one.trans_le hx)).mpr hx
  exact (adjust_bound hd (hx.trans h)).trans (mul_le_mul_of_nonneg_left
    (by linarith [(log_step hx h he).2]) (by positivity))

lemma adjust_step (hd : 2 ≤ d) (hx : 1 ≤ x) (h : x ≤ y) (he : y ≤ x+1) :
    ‖adjust d x - adjust d y‖ ≤ wt x / x := by
  have hp := len_pos hd
  have hu := zero_lt_one.trans_le hx
  obtain ⟨ha,hb⟩ := log_step hx h he
  rw [norm_sub_rev,adjust,adjust,←mul_sub,sub_sub_sub_cancel_right,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  refine (mul_le_mul_of_nonneg_left (osc_diff _ _) hp.le).trans ?_
  rw [←mul_sub,abs_mul,abs_of_pos (step_pos hd),abs_of_nonneg ha]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hb (step_pos hd).le) (by positivity)) hp.le).trans ?_
  apply le_trans _ (div_le_div_of_nonneg_right (wt_low hx) hu.le)
  rw [step]
  field_simp
  linarith

lemma pow_diff {A : ℝ} {u v : ℂ} (hA : 0 ≤ A) (hx : 0 < x)
    (hu : ‖u‖ ≤ A) (hv : ‖v‖ ≤ A) (hh : ‖u-v‖ ≤ A/x) (k : ℕ) :
    ‖u^k-v^k‖ ≤ (k:ℝ)*A^k/x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he : u^(k+1)-v^(k+1) = u^k*(u-v)+(u^k-v^k)*v := by ring
    rw [he]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,norm_pow]
    refine (add_le_add (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hu _) hh
      (norm_nonneg _) (by positivity)) (mul_le_mul ih hv (norm_nonneg _) (by positivity))).trans_eq ?_
    push_cast
    ring

lemma adjust_pow (hd : 2 ≤ d) (hx : 1 ≤ x) (h : x ≤ y) (he : y ≤ x+1) (k : ℕ) :
    ‖adjust d x^k - adjust d y^k‖ ≤ (k:ℝ)*wt x^k/x :=
  pow_diff (wt_nn hx) (zero_lt_one.trans_le hx)
    (adjust_wt hd hx le_rfl (by linarith)) (adjust_wt hd hx h he) (adjust_step hd hx h he) k

end B22Diff
end
end UnitDiffWeight

/- Source unit DiffDefect.lean -/
section UnitDiffDefect
/- Two complementary estimates on the same unit cell. -/
noncomputable section
namespace B22Diff

def coeff (k : ℕ) := 2*(2+2*Real.pi)+(k:ℝ)
def profile (k : ℕ) (d t x : ℝ) := kern x d t * adjust d x ^ k

lemma coeff_ge (k : ℕ) : 2 ≤ coeff k := by
  unfold coeff
  linarith [Real.pi_pos,Nat.cast_nonneg (α := ℝ) k]
lemma coeff_pos (k : ℕ) : 0 < coeff k := lt_of_lt_of_le (by norm_num) (coeff_ge k)

variable {x y d t : ℝ} {b : ℕ}

lemma profile_norm (hd : 2 ≤ d) (hx : 1 ≤ x) (h : x ≤ y) (he : y ≤ x+1) (k : ℕ) (t : ℝ) :
    ‖profile k d t y‖ ≤ wt x^k/x := by
  rw [profile,norm_mul,norm_pow]
  have hp := zero_lt_one.trans_le hx
  exact (mul_le_mul ((kern_norm hd (hx.trans h) t).trans (one_div_le_one_div_of_le hp h))
    (pow_le_pow_left₀ (norm_nonneg _) (adjust_wt hd hx h he) _) (by positivity)
    (by positivity)).trans_eq (by ring)

lemma profile_plain (hd : 2 ≤ d) (hx : 1 ≤ x) (h : x ≤ y) (he : y ≤ x+1) (k : ℕ) (t : ℝ) :
    ‖profile k d t x - profile k d t y‖ ≤ coeff k * wt x^k / x := by
  have hp := zero_lt_one.trans_le hx
  have hw := wt_nn hx
  refine (norm_sub_le _ _).trans ((add_le_add (profile_norm hd hx le_rfl (by linarith) k t)
    (profile_norm hd hx h he k t)).trans ?_)
  rw [←add_div,←two_mul]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (coeff_ge _) (by positivity)) hp.le

lemma profile_fine (hd : 2 ≤ d) (hx : 1 ≤ x) (h : x ≤ y) (he : y ≤ x+1) (k : ℕ)
    (ht : |t| ≤ d^b) :
    ‖profile k d t x - profile k d t y‖ ≤ (coeff k * wt x^k / x) * (d^b/x) := by
  have hp := zero_lt_one.trans_le hx
  have hw := wt_nn hx
  have hu := one_le_pow₀ (by linarith : 1 ≤ d) (n := b)
  have hv : (k:ℝ) ≤ k*d^b := le_mul_of_one_le_right (Nat.cast_nonneg _) hu
  rw [profile,profile,show kern x d t * adjust d x ^ k - kern y d t * adjust d y ^ k =
    (kern x d t-kern y d t)*adjust d y^k + kern x d t*(adjust d x^k-adjust d y^k) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_pow]
  have h1 := (kern_diff hd hx h he t).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (size hd ht) (by positivity))
      (by norm_num)) (by positivity))
  have h2 := (adjust_pow hd hx h he k).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hv (by positivity)) hp.le)
  have hD : 0 < d := by linarith
  exact (add_le_add (mul_le_mul h1
    (pow_le_pow_left₀ (norm_nonneg _) (adjust_wt hd hx h he) k) (by positivity) (by positivity))
    (mul_le_mul (kern_norm hd hx t) h2 (norm_nonneg _) (by positivity))).trans_eq
    (by unfold coeff; ring)

lemma exact_defect (hd : 2 ≤ d) (n k : ℕ) (t : ℝ) (hy : y ∈ cell n) :
    d^(15*k) * ‖defect n k d t y‖ = ‖profile k d t (left n)-profile k d t y‖ := by
  have hp : 0 < d := by linarith
  rw [show d^(15*k) = ‖(d:ℂ)^(15*k)‖ by
    rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp],←norm_mul,
    defect,mul_sub,adjusted (left_pos _),adjusted ((left_pos _).trans hy.1)]
  rfl

end B22Diff
end
end UnitDiffDefect

/- Source unit DiffMajor.lean -/
section UnitDiffMajor
/- Interpolate absolute and adjacent-point bounds by taking a
   fixed root of the index. The result costs only one power d
   for each fixed polynomial height d^b. -/
noncomputable section
namespace B22Diff

def root (b : ℕ) : ℝ := 1/((b:ℝ)+1)
def loss (k : ℕ) (ε : ℝ) := (2*Real.pi*(1+1/(ε/(k+1:ℝ))))^k

lemma root_pos (b : ℕ) : 0 < root b := by unfold root; positivity
lemma loss_pos (k : ℕ) {ε : ℝ} (h : 0 < ε) : 0 < loss k ε := by
  unfold loss; positivity

variable {x d u a : ℝ} {b : ℕ}

lemma root_eq (hx : 0 < x) (b : ℕ) : (x^root b)^(b+1) = x := by
  rw [←Real.rpow_mul_natCast hx.le,root,Nat.cast_add,Nat.cast_one,
    one_div_mul_cancel (by positivity : (b:ℝ)+1 ≠ 0),Real.rpow_one]

lemma interpolate (hd : 2 ≤ d) (hx : 0 < x) (ha : 0 ≤ a)
    (h : u ≤ a) (g : u ≤ a * (d^b/x)) : u ≤ a*(d/x^root b) := by
  have hr : 0 < x^root b := Real.rpow_pos_of_pos hx _
  rcases le_total (x^root b) d with e|e
  · exact h.trans (le_mul_of_one_le_right ha ((one_le_div hr).mpr e))
  refine g.trans (mul_le_mul_of_nonneg_left ?_ ha)
  rw [div_le_div_iff₀ hx hr]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith : 0 ≤ d) e b) hr.le).trans
    (by rw [←pow_succ,root_eq hx]; exact le_mul_of_one_le_left hx.le (by linarith))

lemma logs_tiny (hx : 1 ≤ x) {ε : ℝ} (he : 0 < ε) :
    1+Real.log x ≤ (1+1/ε)*x^ε := by
  have hp := zero_lt_one.trans_le hx
  have ha := Real.one_le_rpow hx he.le
  have hh := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hp ε)
  rw [Real.log_rpow hp] at hh
  rw [add_mul,one_mul,one_div,inv_mul_eq_div]
  exact add_le_add ha ((le_div_iff₀ he).mpr (by linarith))

lemma wt_tiny (hx : 1 ≤ x) {ε : ℝ} (he : 0 < ε) (k : ℕ) :
    wt x^k ≤ loss k ε * x^ε := by
  have hp := zero_lt_one.trans_le hx
  let δ := ε/((k:ℝ)+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have h := mul_le_mul_of_nonneg_left (logs_tiny hx hδ) (by positivity : 0 ≤ 2*Real.pi)
  rw [←mul_assoc] at h
  refine (pow_le_pow_left₀ (wt_nn hx) h k).trans ?_
  rw [mul_pow,←Real.rpow_mul_natCast hp.le]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx ?_) (by positivity)
  unfold δ
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith

end B22Diff
end
end UnitDiffMajor

/- Source unit DiffPower.lean -/
section UnitDiffPower
noncomputable section
namespace B22Diff
open MeasureTheory

def exponent (b : ℕ) := root b/2 - 1 - root b
def guide (b k n : ℕ) := coeff k * loss k (root b/2) * left n ^ exponent b

lemma guide_sum (b k : ℕ) : Summable (guide b k) := by
  have hp : exponent b < -1 := by unfold exponent; linarith [root_pos b]
  have hs := Real.summable_nat_rpow.mpr hp
  have he := (summable_nat_add_iff 1).mpr hs
  unfold guide left
  simpa only [Nat.cast_add,Nat.cast_one] using
    he.mul_left (coeff k * loss k (root b/2))

lemma guide_pos (b k n : ℕ) : 0 < guide b k n :=
  mul_pos (mul_pos (coeff_pos _) (loss_pos _ (half_pos (root_pos _))))
    (Real.rpow_pos_of_pos (left_pos _) _)

variable {b n : ℕ} {d t y : ℝ}

theorem adjusted_bound (hd : 2 ≤ d) (ht : |t| ≤ d^b) (hy : y ∈ cell n) (k : ℕ) :
    d^(15*k) * ‖defect n k d t y‖ ≤ d * guide b k n := by
  have hx := left_pos n
  have h₁ := left_ge n
  have hu : y ≤ left n+1 := hy.2.trans_eq (left_step n)
  have hw := wt_nn h₁
  have hp := coeff_pos k
  have hD : 0 < d := by linarith
  rw [exact_defect hd n k t hy]
  refine (interpolate hd hx (by positivity)
    (profile_plain hd h₁ hy.1.le hu k t) (profile_fine hd h₁ hy.1.le hu k ht)).trans ?_
  have hh := mul_le_mul_of_nonneg_left (wt_tiny h₁ (half_pos (root_pos b)) k) hp.le
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hh hx.le)
    (by positivity)).trans_eq ?_
  rw [guide,exponent,Real.rpow_sub hx,Real.rpow_sub hx,Real.rpow_one]
  ring

lemma cell_bound (hd : 2 ≤ d) (ht : |t| ≤ d^b) (k n : ℕ) :
    d^(15*k) * ‖∫ y in cell n, defect n k d t y‖ ≤ d * guide b k n := by
  have hp : 0 < d := by linarith
  rw [mul_comm,←le_div_iff₀ (by positivity)]
  have he (y : ℝ) (hy : y ∈ cell n) : ‖defect n k d t y‖ ≤ d * guide b k n / d^(15*k) := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact adjusted_bound hd ht hy k
  have hh := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := cell n)
    measure_Ioc_lt_top he
  simpa only [cell_size,mul_one,one_mul] using hh

end B22Diff
end
end UnitDiffPower

/- Source unit DiffDone.lean -/
section UnitDiffDone
/- The whole finite-difference estimate follows in the region
   of absolute convergence, with no contour displacement. -/
noncomputable section
namespace B22Diff
open MeasureTheory

theorem remainder : RemainderBound := by
  intro k b
  have hs := guide_sum b k
  have hp : 0 ≤ ∑' n, guide b k n := tsum_nonneg fun n => (guide_pos _ _ n).le
  refine ⟨1+∑' n, guide b k n,by positivity,fun d hd t ht => ?_⟩
  have hd' : 0 < d := by linarith
  have hu := differentiated hd k t
  have hf := hu.summable.norm
  rw [←hu.tsum_eq]
  apply (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hf) (by positivity)).trans
  rw [←tsum_mul_left]
  exact ((hf.mul_left (d^(15*k))).tsum_le_tsum (cell_bound hd ht k) (hs.mul_left d)).trans
    (by rw [tsum_mul_left]; linarith)

theorem difference_gain : Gain := remainder.gain

end B22Diff
end
end UnitDiffDone

/- Source unit DiffDamp.lean -/
section UnitDiffDamp
noncomputable section
namespace B22Diff
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

def sigma (d : ℝ) := 1+1/len d
def damp (d y : ℝ) := Real.exp (-(sigma d)*Real.log y)
def token (d y : ℝ) : ℂ := (1-osc (step d*Real.log y))/2
def mass (d : ℝ) (k n : ℕ) : ℂ :=
  (μ (n+1):ℂ)*(damp d (left n):ℂ)*token d (left n)^k

lemma damp_pos (d y : ℝ) : 0 < damp d y := Real.exp_pos _

lemma kern_damp {y : ℝ} (hy : 0 < y) (d t : ℝ) :
    kern y d t = (damp d y:ℂ)*osc (t*Real.log y) := by
  rw [kern_exp hy,damp,Complex.ofReal_exp,osc,←Complex.exp_add]
  unfold s w sigma
  push_cast
  ring_nf

lemma token_le (d y : ℝ) : ‖token d y‖ ≤ 1 := by
  rw [token,norm_div,Complex.norm_ofNat]
  apply (div_le_one (by norm_num : (0:ℝ)<2)).mpr
  exact (norm_sub_le _ _).trans (by rw [norm_one,osc_unit]; norm_num)

lemma mob_le (m : ℕ) : ‖(μ m:ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast]
  exact_mod_cast abs_moebius_le_one (n:=m)

lemma mass_le (d : ℝ) (k n : ℕ) : ‖mass d k n‖ ≤ damp d (left n) := by
  rw [mass,norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (damp_pos _ _)]
  exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (damp_pos _ _).le) (pow_le_one₀ (norm_nonneg _) (token_le _ _))).trans
    (mul_le_of_le_one_left (damp_pos _ _).le (mob_le _))

variable {d : ℝ} (hd : 2 ≤ d)
include hd

lemma damp_series : HasSum (fun n => damp d (left n)) (Z d 0).re := by
  have hz := series 0 1 (LSeriesSummable_one_iff.mpr (line hd 0))
  apply (Complex.hasSum_re hz).congr_fun
  intro n
  simp [kern_damp (left_pos n),osc_zero]

lemma mob_iterated (k : ℕ) (t : ℝ) :
    HasSum (fun n => (μ (n+1):ℂ)*iter k (kern (left n)) d t) (iter k G d t) := by
  induction k generalizing t with
  | zero =>
    simp only [iter,G]
    exact series (d := d) t (fun m => (μ m:ℂ))
      (LSeriesSummable_moebius_iff.mpr (line hd t))
  | succ k ih =>
    refine (((ih (t+step d)).sub (ih t)).mul_left (d:ℂ)).congr_fun ?_
    intro n
    simp only [iter,diff]
    ring

lemma mass_series (k : ℕ) (t : ℝ) :
    HasSum (fun n => mass d k n * osc (t*Real.log (left n)))
      ((-1/(2*(d:ℂ)))^k * iter k G d t) := by
  apply ((mob_iterated hd k t).mul_left ((-1/(2*(d:ℂ)))^k)).congr_fun
  intro n
  have hp : (d:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have he : token d (left n) = -1/(2*(d:ℂ))*mult d (left n) := by
    unfold token mult
    field_simp
    ring
  rw [mass,he,mul_pow,kern_iter (left_pos _),kern_damp (left_pos _)]
  ring

end B22Diff
end
end UnitDiffDamp

/- Source unit DiffBands.lean -/
section UnitDiffBands
noncomputable section
namespace B22Diff

def Tests (a : ℕ → ℂ) (x : ℕ → ℝ) (T E : ℝ) : Prop :=
  ∀ t : ℝ, |t| ≤ T → ∃ z : ℂ, HasSum (fun n => a n * osc (t*x n)) z ∧ ‖z‖ ≤ E

lemma mass_tests (k b : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, 2 ≤ d →
    Tests (mass d k) (fun n => Real.log (left n)) (d^b) (C*d^14/d^k) := by
  obtain ⟨C,hC,h⟩ := difference_gain k b
  refine ⟨C,hC,fun d hd t ht => ⟨_,mass_series hd k t,?_⟩⟩
  have hp : 0 < d := by linarith
  rw [norm_mul,norm_pow,norm_div,norm_neg,norm_one,norm_mul,Complex.norm_ofNat,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,div_pow,one_pow,
    one_div,inv_mul_eq_div]
  exact (div_le_div_of_nonneg_right (h d hd t ht) (by positivity)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hp.le (by linarith : d ≤ 2*d) _))

lemma damp_total : ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, 2 ≤ d →
    ∑' n, damp d (left n) ≤ C*len d := by
  obtain ⟨C,hC,h⟩ := remainder 0 0
  refine ⟨C+1,by positivity,fun d hd => ?_⟩
  have hu := h d hd 0 (by norm_num)
  simp only [mul_zero,pow_zero,one_mul,iter] at hu
  rw [(damp_series hd).tsum_eq]
  exact (Complex.re_le_norm _).trans ((at_origin hd).trans (by nlinarith [len_base hd]))

lemma len_double (d : ℝ) : len (2*d) = 65536*len d := by
  unfold len
  ring

lemma sigma_gap {d : ℝ} (hd : 2 ≤ d) :
    1/(2*len d) ≤ sigma d - sigma (2*d) := by
  have hp := len_pos hd
  unfold sigma
  rw [len_double]
  field_simp
  linarith

lemma damp_tail {d y : ℝ} (hd : 2 ≤ d) (hy : 2*(len d)^2 ≤ Real.log y) :
    damp d y ≤ Real.exp (-len d) * damp (2*d) y := by
  have hp := len_pos hd
  have hr := mul_le_mul (sigma_gap hd) hy (by positivity)
    ((show 0 < 1/(2*len d) by positivity).le.trans (sigma_gap hd))
  rw [show 1/(2*len d)*(2*len d^2)=len d by field_simp] at hr
  rw [damp,damp,←Real.exp_add,Real.exp_le_exp]
  linarith

end B22Diff
end
end UnitDiffBands

/- Source unit DiffChord.lean -/
section UnitDiffChord
/- A finite circle kernel. We will use both its concentration and
   its finite Fourier expansion, including its exact normalization. -/
noncomputable section
namespace B22Diff
open Finset

lemma chord_real {x : ℝ} (h₁ : 0 ≤ x) (h₂ : x ≤ 1) :
    4 * min x (1-x) ≤ ‖osc x - 1‖ := by
  have aux {y : ℝ} (hy : 0 ≤ y) (hy' : 2*y ≤ 1) :
      2*y ≤ Real.sin (Real.pi*y) := by
    have h := Real.le_sin_mul (x := 2*y) (by positivity) hy'
    rwa [show Real.pi/2*(2*y)=Real.pi*y by ring] at h
  have hs : 2 * min x (1-x) ≤ Real.sin (Real.pi*x) := by
    by_cases h : x ≤ 1-x
    · rw [min_eq_left h]
      exact aux h₁ (by linarith)
    · rw [min_eq_right (le_of_not_ge h)]
      have he := aux (y := 1-x) (by linarith) (by linarith)
      rwa [show Real.pi*(1-x)=Real.pi-Real.pi*x by ring,Real.sin_pi_sub] at he
  have he : osc x = Complex.exp (Complex.I * (↑(2*(Real.pi*x)):ℂ)) := by
    unfold osc; push_cast; ring_nf
  rw [he,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,
    mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact le_trans (by linarith : 4 * min x (1-x) ≤ 2 * Real.sin (Real.pi*x)) (le_abs_self _)


lemma osc_chord {x : ℝ} (hx : |x| ≤ 1) :
    4*min |x| (1-|x|) ≤ ‖osc x-1‖ := by
  have h := chord_real (abs_nonneg x) hx
  rcases le_total 0 x with e|e
  · simpa only [abs_of_nonneg e] using h
  · apply h.trans_eq
    rw [abs_of_nonpos e,← mul_one ‖osc (-x)-1‖,← osc_unit x,← norm_mul,sub_mul,
      ← osc_add,neg_add_cancel,one_mul,osc_zero,norm_sub_rev]

def geometric (M : ℕ) (x : ℝ) : ℂ := ∑ j ∈ range M, osc ((j:ℝ)*x)

lemma geometric_mul (M : ℕ) (x : ℝ) :
    geometric M x * (osc x-1) = osc (M*x)-1 := by
  unfold geometric
  simp_rw [←osc_pow]
  exact geom_sum_mul _ _

lemma geometric_bound (M : ℕ) {x δ : ℝ} (hp : 0 < δ)
    (h₁ : δ ≤ |x|) (h₂ : |x| ≤ 1-δ) : ‖geometric M x‖ ≤ 1/δ := by
  have h : 2*δ ≤ ‖osc x-1‖ :=
    (by linarith [le_min h₁ (show δ ≤ 1-|x| by linarith)] :
      2*δ ≤ 4*min |x| (1-|x|)).trans (osc_chord (by linarith))
  have he := mul_le_mul_of_nonneg_left h (norm_nonneg (geometric M x))
  rw [←norm_mul,geometric_mul] at he
  have hf := he.trans (norm_sub_le _ _)
  rw [norm_one,osc_unit] at hf
  rw [le_div_iff₀ hp]
  linarith

lemma osc_one : osc 1 = 1 := by
  unfold osc
  push_cast
  rw [mul_one,Complex.exp_two_pi_mul_I]

lemma osc_nat (m : ℕ) : osc m = 1 := by
  simpa only [osc_one,one_pow,mul_one] using (osc_pow 1 m).symm

lemma osc_sub (u v : ℝ) : osc (u-v) = osc u / osc v := by
  have hv : osc v ≠ 0 := norm_pos_iff.mp (by rw [osc_unit]; norm_num)
  rw [eq_div_iff hv,←osc_add,sub_add_cancel]

end B22Diff
end
end UnitDiffChord

/- Source unit DiffGrid.lean -/
section UnitDiffGrid
noncomputable section
namespace B22Diff
open Finset
open scoped ComplexConjugate

lemma osc_neg (x : ℝ) : osc (-x) = conj (osc x) := by
  apply mul_left_cancel₀ (a := osc x) (norm_pos_iff.mp (by rw [osc_unit]; norm_num))
  rw [←osc_add,add_neg_cancel,osc_zero,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,osc_unit,one_pow,Complex.ofReal_one]

lemma osc_pair (x y : ℝ) : osc x * conj (osc y) = osc (x-y) := by
  rw [←osc_neg,←osc_add,sub_eq_add_neg]

lemma norm_geometric (M : ℕ) (x : ℝ) :
    ((‖geometric M x‖^2:ℝ):ℂ) =
      ∑ j ∈ range M, ∑ k ∈ range M, osc (((j:ℝ)-k)*x) := by
  rw [←Complex.normSq_eq_norm_sq,←Complex.mul_conj,geometric,map_sum,sum_mul]
  apply sum_congr rfl
  intro j _
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  rw [osc_pair,sub_mul]

def spot (M i : ℕ) : ℝ := (i:ℝ)/M
def bead (M i : ℕ) (u : ℝ) : ℝ := ‖geometric M (u-spot M i)‖^2 / (M:ℝ)^2

lemma bead_nn (M i : ℕ) (u : ℝ) : 0 ≤ bead M i u := by unfold bead; positivity

variable {M j k : ℕ}

lemma nat_gap (hj : j ∈ range M) (hk : k ∈ range M) :
    |(j:ℝ)-k| < M := by
  have hj' : (j:ℝ) < M := by exact_mod_cast mem_range.mp hj
  have hk' : (k:ℝ) < M := by exact_mod_cast mem_range.mp hk
  exact abs_lt.mpr ⟨by linarith [Nat.cast_nonneg (α:=ℝ) j],
    by linarith [Nat.cast_nonneg (α:=ℝ) k]⟩

lemma circle_orth (hj : j ∈ range M) (hk : k ∈ range M) (hne : j ≠ k) :
    geometric M (((j:ℝ)-k)/M) = 0 := by
  have hm : 0 < (M:ℝ) := (abs_nonneg _).trans_lt (nat_gap hj hk)
  have he : |((j:ℝ)-k)/M| < 1 := by
    rw [abs_div,abs_of_pos hm,div_lt_one hm]
    exact nat_gap hj hk
  have hv : 0 < |((j:ℝ)-k)/M| := abs_pos.mpr
    (div_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hne)) hm.ne')
  have ha : 0 < ‖osc (((j:ℝ)-k)/M)-1‖ := lt_of_lt_of_le
    (mul_pos (by norm_num) (lt_min hv (by linarith))) (osc_chord he.le)
  have ht := geometric_mul M (((j:ℝ)-k)/M)
  rw [mul_div_cancel₀ _ hm.ne',osc_sub,osc_nat,osc_nat,div_one,sub_self] at ht
  exact (mul_eq_zero.mp ht).resolve_right (norm_pos_iff.mp ha)

end B22Diff
end
end UnitDiffGrid

/- Source unit DiffTest.lean -/
section UnitDiffTest
noncomputable section
namespace B22Diff
open Finset

def SmallSum (f : ℕ → ℂ) (E : ℝ) := ∃ z : ℂ, HasSum f z ∧ ‖z‖ ≤ E

namespace SmallSum

variable {M : ℕ} {E : ℝ} {f : ℕ → ℂ}

lemma mul_const (h : SmallSum f E) (c : ℂ) :
    SmallSum (fun n => f n*c) (E*‖c‖) := by
  obtain ⟨z,hz,he⟩ := h
  exact ⟨_,hz.mul_right c,by rw [norm_mul]; gcongr⟩

lemma contract (h : SmallSum f E) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    SmallSum (fun n => f n*c) E := by
  obtain ⟨z,hz,he⟩ := h
  exact ⟨_,hz.mul_right c,by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hc).trans he⟩

lemma equal (h : SmallSum f E) {g : ℕ → ℂ} (he : ∀ n, f n = g n) : SmallSum g E :=
  (funext he) ▸ h

lemma sum {a : ℕ → ℕ → ℂ} (h : ∀ j ∈ range M, SmallSum (a j) E) :
    SmallSum (fun n => ∑ j ∈ range M, a j n) (M*E) := by
  have hs (j) (hj : j ∈ range M) := (h j hj).choose_spec.1.summable
  refine ⟨_,hasSum_sum (fun j hj => (hs j hj).hasSum), (norm_sum_le _ _).trans ?_⟩
  refine (sum_le_sum (g := fun _ => E) (fun j hj => ?_)).trans_eq (by simp)
  rw [(h j hj).choose_spec.1.tsum_eq]
  exact (h j hj).choose_spec.2

end SmallSum

variable {M j k : ℕ} {T E D : ℝ} {a : ℕ → ℂ} {x : ℕ → ℝ}

lemma test_pair (h : Tests a x T E) (hD : 1 ≤ D) (hT : (M:ℝ) ≤ T)
    (hj : j ∈ range M) (hk : k ∈ range M) (v : ℝ) :
    SmallSum (fun n => a n * osc (((j:ℝ)-k)*(x n/D-v))) E := by
  have h₀ : 0 < D := by linarith
  have ht : |((j:ℝ)-k)/D| ≤ T := by
    rw [abs_div,abs_of_pos h₀]
    exact (div_le_self (abs_nonneg _) hD).trans ((nat_gap hj hk).le.trans hT)
  have hh : SmallSum (fun n => a n * osc ((((j:ℝ)-k)/D)*x n)) E := h _ ht
  apply (hh.contract (osc_unit (-((j:ℝ)-k)*v)).le).equal
  intro n
  rw [mul_assoc,←osc_add]
  ring_nf

end B22Diff
end
end UnitDiffTest

/- Source unit DiffPartition.lean -/
section UnitDiffPartition
noncomputable section
namespace B22Diff
open Finset

variable {M j k : ℕ}

lemma cross_off (hj : j ∈ range M) (hk : k ∈ range M) (hkj : k ≠ j) (u : ℝ) :
    ∑ i ∈ range M, osc (((j:ℝ)-k)*(u-spot M i)) = 0 := by
  have e (i : ℕ) : ((j:ℝ)-k)*(u-spot M i) = ((j:ℝ)-k)*u+i*(((k:ℝ)-j)/M) := by
    unfold spot
    ring
  simp_rw [e,osc_add]
  rw [←mul_sum,←geometric,circle_orth hk hj hkj,mul_zero]

lemma center_row (hj : j ∈ range M) (u : ℝ) :
    ∑ k ∈ range M, ∑ i ∈ range M, osc (((j:ℝ)-k)*(u-spot M i)) = (M:ℂ) := by
  rw [sum_eq_single_of_mem j hj (fun k hk hkj => cross_off hj hk hkj u)]
  simp [osc_zero]

lemma partition_raw (M : ℕ) (u : ℝ) :
    ∑ i ∈ range M, ‖geometric M (u-spot M i)‖^2 = (M:ℝ)^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [norm_geometric]
  rw [sum_comm]
  calc
    _ = ∑ _j ∈ range M, (M:ℂ) := by
      apply sum_congr rfl
      intro j hj
      rw [sum_comm]
      exact center_row hj u
    _ = _ := by simp [sq]

lemma partition (hm : 1 ≤ M) (u : ℝ) :
    ∑ i ∈ range M, bead M i u = 1 := by
  have hp : (0:ℝ) < M := by exact_mod_cast hm
  unfold bead
  rw [←sum_div,partition_raw,div_self (by positivity)]

lemma bead_far (hm : 1 ≤ M) {i : ℕ} {u δ : ℝ} (hp : 0 < δ)
    (h₁ : δ ≤ |u-spot M i|) (h₂ : |u-spot M i| ≤ 1-δ) :
    bead M i u ≤ 1/((M:ℝ)^2*δ^2) := by
  have hm' : (0:ℝ) < M := by exact_mod_cast hm
  apply (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
    (geometric_bound M hp h₁ h₂) 2) (sq_nonneg (M:ℝ))).trans_eq
  field_simp

end B22Diff
end
end UnitDiffPartition

/- Source unit DiffInterpolate.lean -/
section UnitDiffInterpolate
noncomputable section
namespace B22Diff
open Finset

def blend (M : ℕ) (D : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  ∑ i ∈ range M, bead M i (x/D)*f (D*spot M i)

variable {M : ℕ} {T E D : ℝ} {a : ℕ → ℂ} {x : ℕ → ℝ}

lemma test_geom (h : Tests a x T E) (hD : 1 ≤ D) (hT : (M:ℝ) ≤ T) (v : ℝ) :
    SmallSum (fun n => a n * ((‖geometric M (x n/D-v)‖^2:ℝ):ℂ)) (M*(M*E)) := by
  have ht := SmallSum.sum (M := M) (fun j hj => SmallSum.sum (M := M)
    (fun k hk => test_pair h hD hT hj hk v))
  apply ht.equal
  intro n
  simp only [norm_geometric,Finset.mul_sum]

lemma test_bead (h : Tests a x T E) (hD : 1 ≤ D) (hT : (M:ℝ) ≤ T)
    (hm : 1 ≤ M) (i : ℕ) :
    SmallSum (fun n => a n * (bead M i (x n/D):ℂ)) E := by
  have hp : (0:ℝ) < M := by exact_mod_cast hm
  have hh := (test_geom h hD hT (spot M i)).mul_const ((M:ℂ)^2)⁻¹
  rw [norm_inv,norm_pow,Complex.norm_natCast,
    show (M:ℝ)*(M*E)*(M^2:ℝ)⁻¹ = E by field_simp] at hh
  apply hh.equal
  intro n
  rw [bead,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_pow,
    Complex.ofReal_natCast,mul_assoc,←div_eq_mul_inv]

lemma test_blend (h : Tests a x T E) (hD : 1 ≤ D) (hT : (M:ℝ) ≤ T)
    (hm : 1 ≤ M) {f : ℝ → ℝ} (hf : ∀ y, |f y| ≤ 1) :
    SmallSum (fun n => a n * (blend M D f (x n):ℂ)) (M*E) := by
  have hc (i : ℕ) : ‖(f (D*spot M i):ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hf _
  apply (SmallSum.sum (M := M)
    (fun i _ => (test_bead h hD hT hm i).contract (hc i))).equal
  intro n
  simp only [blend,Complex.ofReal_sum,Complex.ofReal_mul,Finset.mul_sum,mul_assoc]

end B22Diff
end
end UnitDiffInterpolate

end B22V3Proof
