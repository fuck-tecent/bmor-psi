import Conjectures.Cuts.Task489a40c6a852ca12aefaa364
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared1
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared3
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared4
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared9

section

namespace B33CappedReindex
open Finset Complex ArithmeticFunction HalfW T33 B33RecordWave B33ArithmeticSupport B33CappedTypeI
noncomputable section

def shortCoeff (a U k : ℕ) : ℂ :=
  ((∑ d∈a.divisors.filter (fun d => d ≤ U),-((moebius d:ℤ):ℝ)*vonMangoldt k:ℝ):ℂ)

theorem shortDiv_eq (a U : ℕ) (ha : 0 < a) :
    a.divisors.filter (fun d => d ≤ U)=(Icc 1 U).filter (fun d => d ∣ a) := by
  ext d
  simp only [mem_filter]
  constructor
  · rintro ⟨hd,hU⟩
    exact ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,hU⟩,(Nat.mem_divisors.mp hd).1⟩
  · rintro ⟨hd,hda⟩
    exact ⟨Nat.mem_divisors.mpr ⟨hda,ha.ne'⟩,(mem_Icc.mp hd).2⟩

theorem shortCoeff_eq (a U k : ℕ) (ha : 0 < a) :
    shortCoeff a U k= -∑ d∈Icc 1 U,
      if d ∣ a then (vonMangoldt k:ℂ)*(((moebius d:ℤ):ℝ):ℂ) else 0 := by
  rw [shortCoeff,shortDiv_eq a U ha,sum_filter,Complex.ofReal_sum,← sum_neg_distrib]
  apply sum_congr rfl
  intro d hd
  by_cases hdv : d ∣ a
  · simp only [hdv,ite_true,Complex.ofReal_mul,Complex.ofReal_neg]
    ring
  · simp only [hdv,ite_false,Complex.ofReal_zero,neg_zero]

theorem row_eq_arrays (n L H U k : ℕ) (t : ℝ) (hL : 0 < L) :
    (∑ a∈Ioc L H,if a*k ≤ n then shortCoeff a U k*ee (((a*k:ℕ):ℝ)*t) else 0)=
      -∑ d∈Icc 1 U,(vonMangoldt k:ℂ)*(((moebius d:ℤ):ℝ):ℂ)*tyI_X L H n k d t := by
  symm
  unfold tyI_X
  simp_rw [mul_sum]
  rw [sum_comm,← sum_neg_distrib]
  apply sum_congr rfl
  intro a ha
  have ha0 : 0 < a := hL.trans (mem_Ioc.mp ha).1
  by_cases hc : a*k ≤ n
  · rw [if_pos hc,shortCoeff_eq a U k ha0,neg_mul,sum_mul]
    congr 1
    apply sum_congr rfl
    intro d hd
    by_cases hdv : d ∣ a <;> simp [hc,hdv]
  · simp [hc]

theorem capped_wave_eq_X (n L H U cap : ℕ) (t : ℝ) (hL : 0 < L) :
    recordWave (capped n L H U H cap) t=X n U L H (min cap (n/L)) t := by
  rw [capped_eq_coeff]
  change (∑ m∈range (n+1),(coeff m L H U H cap:ℂ)*ee ((m:ℝ)*t))=_
  let G : ℕ → ℕ → ℕ → ℂ := fun m a k => shortCoeff a U k*ee ((m:ℝ)*t)
  have hset (m : ℕ) : divisorsIn m L H U H cap=
      m.divisors.filter (fun a => L < a ∧ a ≤ H ∧ U < m / a ∧ m / a ≤ cap) := by
    ext a
    simp only [divisorsIn,mem_filter]
    tauto
  calc
    _ = ∑ m∈range (n+1),∑ a∈m.divisors.filter
        (fun a => L < a ∧ a ≤ H ∧ U < m / a ∧ m / a ≤ cap),G m a (m / a) := by
      apply sum_congr rfl
      intro m hm
      rw [coeff,Complex.ofReal_sum,sum_mul,hset]
      rfl
    _ = ∑ k∈Ioc U (min cap (n/L)),∑ a∈Ioc L H,
        if a*k ≤ n then G (a*k) a k else 0 := B33CofactorReindex.reindex n L H U cap hL G
    _ = _ := by
      dsimp only [G]
      simp_rw [row_eq_arrays n L H U _ t hL]
      simp only [X,sum_neg_distrib]

end
end B33CappedReindex

end

section

namespace B33SupportBudget
open Finset Real B33FourierSupport
noncomputable section

theorem energy_le (S : Finset ℕ) (c : ℕ → ℂ) {C K : ℝ}
    (hcard : (S.card:ℝ)≤K) (hC : 0≤C) (hc : ∀ m∈S,‖c m‖≤C) :
    ∑ m ∈ S,‖c m‖^2 ≤ K*C^2 := by
  calc
    _ ≤ ∑ _m ∈ S,C^2 := by
      apply sum_le_sum
      intro m hm
      exact pow_le_pow_left₀ (norm_nonneg _) (hc m hm) 2
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (sq_nonneg C)

theorem short_support_budget {x C : ℝ} (hx : 1≤x) (hC : 0≤C)
    (S T : Finset ℕ) (c d : ℕ → ℂ) (mask : ℝ → ℂ)
    (hS : (S.card:ℝ)≤x^(123/128:ℝ)) (hT : (T.card:ℝ)≤x)
    (hc : ∀ m∈S,‖c m‖≤C) (hd : ∀ m∈T,‖d m‖≤C)
    (hm : ∀ t,‖mask t‖≤1) :
    ‖∫ t in (0:ℝ)..1,mask t*wave S c t*wave T d t‖ ≤ C^2*x^(251/256:ℝ) := by
  have hx0 : 0<x := by linarith
  let v := x^(5/256:ℝ)
  have hv : 0<v := Real.rpow_pos_of_pos hx0 _
  have he1 : v^2*x^(123/128:ℝ)=x := by
    dsimp [v]
    rw [← Real.rpow_natCast,← Real.rpow_mul hx0.le,← Real.rpow_add hx0]
    norm_num
  have he2 : x^(251/256:ℝ)*v=x := by
    dsimp [v]
    rw [← Real.rpow_add hx0]
    norm_num
  calc
    _ ≤ (v^2*(∑ m∈S,‖c m‖^2)+(∑ m∈T,‖d m‖^2))/(2*v) :=
      masked_product_bound S T c d mask hm hv
    _ ≤ (v^2*(x^(123/128:ℝ)*C^2)+x*C^2)/(2*v) := by
      exact div_le_div_of_nonneg_right
        (add_le_add (mul_le_mul_of_nonneg_left (energy_le S c hS hC hc) (sq_nonneg v))
          (energy_le T d hT hC hd)) (by positivity)
    _ = C^2*x^(251/256:ℝ) := by
      apply (div_eq_iff (by positivity : 2*v≠0)).mpr
      calc
        _ = 2*C^2*x := by rw [← mul_assoc,he1]; ring
        _ = 2*C^2*(x^(251/256:ℝ)*v) := by rw [he2]
        _ = _ := by ring

end
end B33SupportBudget

end

section

namespace B33ShortBranch
open Finset Filter Real B33ArithmeticSupport B33FourierSupport B33SupportBudget
open scoped Topology
noncomputable section

def A (n : ℕ) : ℕ := ⌊(n:ℝ)^(1/2:ℝ)⌋₊
def B (n : ℕ) : ℕ := ⌊(n:ℝ)^(59/128:ℝ)⌋₊

theorem support_size {n b : ℕ} (hn : 1 ≤ n) (hb : b ≤ B n) :
    ((A n*b:ℕ):ℝ) ≤ (n:ℝ)^(123/128:ℝ) ∧ A n*b ≤ n := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have ha : (A n:ℝ) ≤ (n:ℝ)^(1/2:ℝ) := Nat.floor_le (by positivity)
  have hb' : (b:ℝ) ≤ (n:ℝ)^(59/128:ℝ) :=
    (by exact_mod_cast hb : (b:ℝ) ≤ B n).trans (Nat.floor_le (by positivity))
  have hmul := mul_le_mul ha hb' (Nat.cast_nonneg b) (by positivity)
  have he : (n:ℝ)^(1/2:ℝ)*(n:ℝ)^(59/128:ℝ) = (n:ℝ)^(123/128:ℝ) := by
    rw [← Real.rpow_add hn0]
    norm_num
  rw [he] at hmul
  have h : ((A n*b:ℕ):ℝ) ≤ (n:ℝ)^(123/128:ℝ) := by simpa only [Nat.cast_mul] using hmul
  refine ⟨h,?_⟩
  exact_mod_cast h.trans (Real.rpow_le_self_of_one_le hn1 (by norm_num))

theorem short_branch_power_bound : ∃ C : ℝ,1 ≤ C ∧ ∀ n b lo hi U lo' hi' U' A' B' : ℕ,
    1 ≤ n → b ≤ B n → ∀ mask : ℝ → ℂ,(∀ t,‖mask t‖ ≤ 1) →
      ‖∫ t in (0:ℝ)..1,mask t*
        wave (Icc 1 (A n*b)) (fun m => (coeff m lo hi U (A n) b:ℂ)) t*
        wave (Icc 1 n) (fun m => (coeff m lo' hi' U' A' B':ℂ)) t‖ ≤
      C^4*(n:ℝ)^(253/256:ℝ)*(Real.log n)^2 := by
  obtain ⟨C,hC,hcoeff⟩ := coeff_uniform_power
  refine ⟨C,hC,?_⟩
  intro n b lo hi U lo' hi' U' A' B' hn hb mask hmask
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  obtain ⟨hsize,hsub⟩ := support_size hn hb
  have hS : ((Icc 1 (A n*b)).card:ℝ) ≤ (n:ℝ)^(123/128:ℝ) := by simpa using hsize
  have hT : ((Icc 1 n).card:ℝ) ≤ (n:ℝ) := by simp
  have hpoint : 0 ≤ C^2*(n:ℝ)^(1/256:ℝ)*Real.log n :=
    mul_nonneg (by positivity) (Real.log_nonneg hn1)
  have hc (m : ℕ) (hm : m∈Icc 1 (A n*b)) :
      ‖(coeff m lo hi U (A n) b:ℂ)‖ ≤ C^2*(n:ℝ)^(1/256:ℝ)*Real.log n := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hcoeff m n lo hi U (A n) b (mem_Icc.mp hm).1
      ((mem_Icc.mp hm).2.trans hsub)
  have hd (m : ℕ) (hm : m∈Icc 1 n) :
      ‖(coeff m lo' hi' U' A' B':ℂ)‖ ≤ C^2*(n:ℝ)^(1/256:ℝ)*Real.log n := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hcoeff m n lo' hi' U' A' B' (mem_Icc.mp hm).1 (mem_Icc.mp hm).2
  have h := short_support_budget hn1 hpoint (Icc 1 (A n*b)) (Icc 1 n)
    (fun m => (coeff m lo hi U (A n) b:ℂ)) (fun m => (coeff m lo' hi' U' A' B':ℂ))
    mask hS hT hc hd hmask
  have he : ((n:ℝ)^(1/256:ℝ))^(2:ℕ)*(n:ℝ)^(251/256:ℝ) = (n:ℝ)^(253/256:ℝ) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hn0.le,← Real.rpow_add hn0]
    norm_num
  apply h.trans_eq
  calc
    _ = C^4*(((n:ℝ)^(1/256:ℝ))^2*(n:ℝ)^(251/256:ℝ))*(Real.log n)^2 := by ring
    _ = _ := by rw [he]

theorem power_budget_small (C ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,C^4*(n:ℝ)^(253/256:ℝ)*(Real.log n)^2 ≤ ε*n := by
  have hl : (fun x : ℝ => (Real.log x)^(2:ℕ)) =o[atTop] (fun x => x^(3/256:ℝ)) := by
    simpa using isLittleO_log_rpow_rpow_atTop (s:=3/256) 2 (by norm_num)
  have hev := (hl.const_mul_left (C^4)).bound hε
  have hnat := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hev
  filter_upwards [hnat,eventually_ge_atTop 1] with n hn hn1
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)] at hn
  have he : (n:ℝ)^(253/256:ℝ)*(n:ℝ)^(3/256:ℝ) = (n:ℝ) := by
    rw [← Real.rpow_add hn0]
    norm_num
  calc
    _ = (n:ℝ)^(253/256:ℝ)*(C^4*(Real.log n)^2) := by ring
    _ ≤ (n:ℝ)^(253/256:ℝ)*(ε*(n:ℝ)^(3/256:ℝ)) :=
      mul_le_mul_of_nonneg_left hn (by positivity)
    _ = ε*n := by rw [← mul_assoc,mul_comm _ ε,mul_assoc,he]

theorem short_branch_small (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,∀ b lo hi U lo' hi' U' A' B' : ℕ,b ≤ B n →
      ∀ mask : ℝ → ℂ,(∀ t,‖mask t‖ ≤ 1) →
      ‖∫ t in (0:ℝ)..1,mask t*
        wave (Icc 1 (A n*b)) (fun m => (coeff m lo hi U (A n) b:ℂ)) t*
        wave (Icc 1 n) (fun m => (coeff m lo' hi' U' A' B':ℂ)) t‖ ≤ ε*n := by
  obtain ⟨C,hC,hbound⟩ := short_branch_power_bound
  filter_upwards [power_budget_small C ε hε,eventually_ge_atTop 1] with n hn hn1
  intro b lo hi U lo' hi' U' A' B' hb mask hmask
  exact (hbound n b lo hi U lo' hi' U' A' B' hn1 hb mask hmask).trans hn

end
end B33ShortBranch

end

section

namespace B33FrozenData
open Finset B33RecordWave
noncomputable section

def U (n : ℕ) : ℕ := ⌊(n:ℝ)^(1/16:ℝ)⌋₊
def B2 (n : ℕ) : ℕ := ⌊(n:ℝ)^(1/3:ℝ)⌋₊
def B3 (n : ℕ) : ℕ := ⌊(n:ℝ)^(2/3:ℝ)⌋₊
def H (n : ℕ) : ℕ := 256*B2 n*(Nat.log 2 (n+2))^2
def W (n : ℕ) : Set ℝ := {t | ∃ q a : ℕ,1 ≤ q ∧ q ≤ B2 n ∧ a ≤ q ∧
  a.Coprime q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}
def small (n : ℕ) : ℕ := ⌊(n:ℝ)^(7/16:ℝ)⌋₊
def big (n : ℕ) : ℕ := ⌊(n:ℝ)^(59/128:ℝ)⌋₊
def frozenRecords (n : ℕ) : Finset Record := records n (B2 n) (B3 n) (U n)

theorem W_measurable (n : ℕ) : MeasurableSet (W n) := by
  classical
  unfold W
  simp only [Set.setOf_exists]
  apply MeasurableSet.iUnion
  intro q
  apply MeasurableSet.iUnion
  intro a
  by_cases h : 1 ≤ q ∧ q ≤ B2 n ∧ a ≤ q ∧ a.Coprime q
  · obtain ⟨h1,h2,h3,h4⟩ := h
    simp only [h1,h2,h3,true_and]
    exact (MeasurableSet.const (a.Coprime q)).inter
      (isClosed_le (show Continuous (fun t : ℝ => |t-(a:ℝ)/(q:ℝ)|) by fun_prop)
        continuous_const).measurableSet
  · have he : {t : ℝ | 1 ≤ q ∧ q ≤ B2 n ∧ a ≤ q ∧ a.Coprime q ∧
        |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}=∅ := by
      ext t
      simp only [Set.mem_setOf_eq,Set.mem_empty_iff_false,iff_false]
      tauto
    rw [he]
    exact MeasurableSet.empty

theorem small_le_big {n : ℕ} (hn : 1 ≤ n) : small n ≤ big n := by
  apply Nat.floor_mono
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)

theorem record_bounds {n lo hi V : ℕ} {r : Record} (hr : r∈records n lo hi V) :
    r.1 ≤ n ∧ r.2.1 ≤ n ∧ r.1 / r.2.1 ≤ n := by
  have hr' := hr
  unfold records at hr'
  obtain ⟨hm,ha⟩ := mem_sigma.mp hr'
  have hmn : r.1 ≤ n := by have hh := mem_range.mp hm; omega
  have had := (mem_filter.mp (mem_sigma.mp ha).1).1
  obtain ⟨hdvd,hm0⟩ := Nat.mem_divisors.mp had
  have ha_le : r.2.1 ≤ r.1 := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd
  exact ⟨hmn,ha_le.trans hmn,(Nat.div_le_self _ _).trans hmn⟩

def prefixSet (n b : ℕ) : Finset Record :=
  (frozenRecords n).filter (fun r => r.1 / r.2.1 ≤ b)

def high (n b : ℕ) : Finset Record :=
  (frozenRecords n).filter (fun r => b < r.1 / r.2.1)

def short (n b : ℕ) : Finset Record :=
  (prefixSet n b).filter (fun r => r.2.1 ≤ B33ShortBranch.A n)

def long (n b : ℕ) : Finset Record :=
  (prefixSet n b).filter (fun r => B33ShortBranch.A n < r.2.1)

theorem prefixSet_eq_capped (n b : ℕ) : prefixSet n b=capped n (B2 n) (B3 n) (U n) n b := by
  ext r
  simp only [prefixSet,capped,frozenRecords,mem_filter]
  constructor
  · rintro ⟨hr,hb⟩
    exact ⟨hr,(record_bounds hr).2.1,hb⟩
  · rintro ⟨hr,ha,hb⟩
    exact ⟨hr,hb⟩

theorem short_eq_capped (n b : ℕ) :
    short n b=capped n (B2 n) (B3 n) (U n) (B33ShortBranch.A n) b := by
  ext r
  simp only [short,prefixSet,capped,frozenRecords,mem_filter]
  tauto

theorem full_eq_capped (n : ℕ) : frozenRecords n=capped n (B2 n) (B3 n) (U n) n n := by
  ext r
  simp only [capped,frozenRecords,mem_filter]
  constructor
  · intro hr
    exact ⟨hr,(record_bounds hr).2⟩
  · exact fun h => h.1

end
end B33FrozenData

end

section

namespace B33CappedSetup
open Finset Real ArithmeticFunction HalfW T33 B33RecordWave B33FrozenData B33CappedTypeI
noncomputable section

def Kcap (n c : ℕ) : ℕ := min c (n/pA0 n)
def V (n c : ℕ) (t : ℝ) : ℂ := X n (pU n) (pA0 n) (pB3 n) (Kcap n c) t
def P (n c q : ℕ) (b : ℝ) : ℂ := M n (pU n) (pA0 n) (pB3 n) (Kcap n c) q b
def amp (n c q : ℕ) : ℝ := T33.kap (pU n) (Kcap n c) q

theorem Kcap_le_n (n c : ℕ) : Kcap n c ≤ n :=
  (min_le_right _ _).trans (Nat.div_le_self _ _)

theorem A0_pos {n : ℕ} (hn : 1 ≤ n) : 0 < pA0 n := by
  apply Nat.floor_pos.mpr
  exact Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)

theorem B2_le_A0 {n : ℕ} (hn : 1 ≤ n) : B2 n ≤ B33ShortBranch.A n := by
  apply Nat.floor_mono
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)

set_option maxHeartbeats 1000000 in
theorem long_eq_capped {n : ℕ} (hn : 1 ≤ n) (c : ℕ) :
    long n c=capped n (pA0 n) (pB3 n) (pU n) (pB3 n) c := by
  change long n c=capped n (B33ShortBranch.A n) (B3 n) (U n) (B3 n) c
  ext r
  simp only [long,prefixSet,frozenRecords,capped,mem_filter]
  constructor
  · rintro ⟨⟨hr,hcap⟩,hA⟩
    obtain ⟨hm,hs⟩ := mem_sigma.mp hr
    obtain ⟨ha,hd⟩ := mem_sigma.mp hs
    obtain ⟨had,hlo,hhi,hmark⟩ := mem_filter.mp ha
    refine ⟨mem_sigma.mpr ⟨hm,mem_sigma.mpr ⟨mem_filter.mpr ⟨had,hA,hhi,hmark⟩,hd⟩⟩,hhi,hcap⟩
  · rintro ⟨hr,haH,hcap⟩
    obtain ⟨hm,hs⟩ := mem_sigma.mp hr
    obtain ⟨ha,hd⟩ := mem_sigma.mp hs
    obtain ⟨had,hA,hhi,hmark⟩ := mem_filter.mp ha
    refine ⟨⟨mem_sigma.mpr ⟨hm,mem_sigma.mpr ⟨mem_filter.mpr
      ⟨had,(B2_le_A0 hn).trans_lt hA,hhi,hmark⟩,hd⟩⟩,hcap⟩,hA⟩

theorem long_wave_eq_V {n : ℕ} (hn : 1 ≤ n) (c : ℕ) (t : ℝ) :
    recordWave (long n c) t=V n c t := by
  rw [long_eq_capped hn]
  exact B33CappedReindex.capped_wave_eq_X n (pA0 n) (pB3 n) (pU n) c t (A0_pos hn)

theorem Kcap_le_big {n c : ℕ} (hc : c ≤ big n) : Kcap n c ≤ big n :=
  (min_le_left _ _).trans hc

theorem kap_nonneg (u k q : ℕ) : 0 ≤ T33.kap u k q := by
  unfold T33.kap
  apply sum_nonneg
  intro j hj
  positivity

theorem amp_nonneg (n c q : ℕ) : 0 ≤ amp n c q := kap_nonneg _ _ _

end
end B33CappedSetup

end

section

namespace B33CappedModel
open Finset Complex Real Set Filter MeasureTheory ArithmeticFunction HalfW T33 B33CappedTypeI
open scoped Topology Interval ENNReal
noncomputable section

def rhoCap (n U A1 A2 K q m : ℕ) : ℝ :=
  ∑ k∈Ioc U K,if A1*k < m ∧ m ≤ A2*k then vonMangoldt k/k*Ecoef U q k else 0

def N (n U A1 A2 K q : ℕ) (b : ℝ) : ℂ :=
  ∑ m∈Icc 1 n,(rhoCap n U A1 A2 K q m:ℂ)*ee ((m:ℝ)*b)

theorem N_eq_M (n U A1 A2 K q : ℕ) (b : ℝ) :
    N n U A1 A2 K q b=M n U A1 A2 K q b := by
  unfold N rhoCap M tyI_J
  have h1 : ∀ m ∈ Finset.Icc 1 n,
      (((∑ k ∈ Finset.Ioc U K, if A1*k < m ∧ m ≤ A2*k then vonMangoldt k / k * Ecoef U q k else 0 : ℝ) : ℝ) : ℂ) *
        ee ((m:ℝ)*b) =
      ∑ k ∈ Finset.Ioc U K, ((vonMangoldt k / k * Ecoef U q k : ℝ) : ℂ) *
        (if A1*k < m ∧ m ≤ A2*k then ee ((m:ℝ)*b) else 0) := by
    intro m _
    rw [Complex.ofReal_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hc : A1*k < m ∧ m ≤ A2*k
    · rw [ite_eq_left hc, ite_eq_left hc]
    · rw [ite_eq_right hc, ite_eq_right hc, Complex.ofReal_zero, zero_mul, mul_zero]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.mul_sum]
  generalize (∑ m ∈ Finset.Icc 1 n, if A1*k < m ∧ m ≤ A2*k then ee ((m:ℝ)*b) else 0) = J
  unfold Ecoef
  have h2 : ∀ d ∈ Finset.Icc 1 U, ((vonMangoldt k : ℝ) : ℂ) * ((((moebius : ℕ → ℤ) d : ℤ) : ℝ) : ℂ) *
      (if q ∣ d*k then J / ((d:ℂ)*(k:ℂ)) else 0) =
      if q ∣ d*k then ((vonMangoldt k : ℝ) : ℂ) * ((((moebius : ℕ → ℤ) d : ℤ) : ℝ) : ℂ) *
        (J / ((d:ℂ)*(k:ℂ))) else 0 := by
    intro d _
    by_cases hc : q ∣ d*k
    · rw [ite_eq_left hc, ite_eq_left hc]
    · rw [ite_eq_right hc, ite_eq_right hc, mul_zero]
  rw [Finset.sum_congr rfl h2, ← Finset.sum_filter, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_sum,
    mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  push_cast
  ring

theorem N_cont (n U A1 A2 K q : ℕ) : Continuous (N n U A1 A2 K q) := by
  unfold N
  exact continuous_finsetSum _ fun m _ =>
    continuous_const.mul (ee_cont.comp (continuous_const.mul continuous_id))

theorem M_cont (n U A1 A2 K q : ℕ) : Continuous (M n U A1 A2 K q) := by
  rw [show M n U A1 A2 K q=N n U A1 A2 K q from
    funext (fun b => (N_eq_M n U A1 A2 K q b).symm)]
  exact N_cont n U A1 A2 K q

theorem rho_bound (n U A1 A2 K q m : ℕ) : |rhoCap n U A1 A2 K q m| ≤ kap U K q := by
  unfold rhoCap T33.kap
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro k hk
  split_ifs
  · rw [abs_mul,abs_of_nonneg (div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg k))]
  · simp only [abs_zero]
    positivity

theorem N_main_L2 (n U A1 A2 K q : ℕ) {ξ : ℝ} (hξ : ξ ≤ 1/2) :
    (∫ b in Icc (-ξ) ξ,‖N n U A1 A2 K q b‖^2) ≤ n*(kap U K q)^2 := by
  have hc : Continuous (fun b => ‖N n U A1 A2 K q b‖^2) := (N_cont n U A1 A2 K q).norm.pow 2
  have hsub : Icc (-ξ) ξ ⊆ Icc (-(1/2):ℝ) (1/2) := by
    intro b hb
    exact ⟨by linarith [hb.1],by linarith [hb.2]⟩
  have h1 : (∫ b in Icc (-ξ) ξ,‖N n U A1 A2 K q b‖^2) ≤
      ∫ b in Icc (-(1/2):ℝ) (1/2),‖N n U A1 A2 K q b‖^2 := by
    apply setIntegral_mono_set
    · exact hc.integrableOn_Icc
    · exact Eventually.of_forall (fun b => sq_nonneg _)
    · exact Eventually.of_forall hsub
  have h2 : (∫ b in Icc (-(1/2):ℝ) (1/2),‖N n U A1 A2 K q b‖^2) =
      ∑ m∈Icc 1 n,‖(rhoCap n U A1 A2 K q m:ℂ)‖^2 := by
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num)]
    exact elm_ml_parseval (Icc 1 n) (fun m => (rhoCap n U A1 A2 K q m:ℂ))
  have h3 : (∑ m∈Icc 1 n,‖(rhoCap n U A1 A2 K q m:ℂ)‖^2) ≤ n*(kap U K q)^2 := by
    calc
      _ ≤ ∑ m∈Icc 1 n,(kap U K q)^2 := by
        apply sum_le_sum
        intro m hm
        apply pow_le_pow_left₀ (norm_nonneg _)
        rw [Complex.norm_real,Real.norm_eq_abs]
        exact rho_bound n U A1 A2 K q m
      _ = _ := by rw [sum_const,Nat.card_Icc,nsmul_eq_mul,Nat.add_sub_cancel]
  rw [h2] at h1
  exact h1.trans h3

theorem M_main_L2 (n U A1 A2 K q : ℕ) {ξ : ℝ} (hξ : ξ ≤ 1/2) :
    (∫ b in Icc (-ξ) ξ,‖M n U A1 A2 K q b‖^2) ≤ n*(kap U K q)^2 := by
  simp_rw [← N_eq_M]
  exact N_main_L2 n U A1 A2 K q hξ

theorem X_cont (n U A1 A2 K : ℕ) : Continuous (X n U A1 A2 K) := by
  unfold X tyI_X
  apply Continuous.neg
  apply continuous_finsetSum
  intro k hk
  apply continuous_finsetSum
  intro d hd
  apply continuous_const.mul
  apply continuous_finsetSum
  intro a ha
  by_cases h : a*k ≤ n ∧ d ∣ a
  · simp only [h,ite_true]
    exact ee_cont.comp (continuous_const.mul continuous_id)
  · simp only [h,ite_false]
    exact continuous_const

theorem ee_nat_period (m : ℕ) (t : ℝ) : ee ((m:ℝ)*(t+1))=ee ((m:ℝ)*t) := by
  simpa using tyI_ee_shift m t 1

theorem X_period (n U A1 A2 K : ℕ) (t : ℝ) : X n U A1 A2 K (t+1)=X n U A1 A2 K t := by
  unfold X tyI_X
  simp_rw [ee_nat_period]

end
end B33CappedModel

end

section

namespace B33CappedScales
open Real Filter T33 B33CappedSetup B33CappedTypeI
open scoped Topology
noncomputable section

def L (n : ℕ) : ℝ := 1+Real.log n

theorem log_two_bound {n : ℕ} (hn : 2 ≤ n) :
    (Nat.log 2 (n+2):ℝ) ≤ 4*Real.log n := by
  let lg := Nat.log 2 (n+2)
  have h1 : 2^lg ≤ n+2 := Nat.pow_log_le_self 2 (by omega)
  have h2 : (2:ℝ)^lg ≤ (n:ℝ)+2 := by exact_mod_cast h1
  have h3 := Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at h3
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h4 : Real.log ((n:ℝ)+2) ≤ 2*Real.log n := by
    have h5 : (n:ℝ)+2 ≤ (n:ℝ)^2 := by nlinarith
    have h6 := Real.log_le_log (by linarith) h5
    rwa [Real.log_pow] at h6
  have hl0 : (0:ℝ) ≤ lg := Nat.cast_nonneg _
  have hh := Real.log_two_gt_d9
  change (lg:ℝ) ≤ _
  nlinarith

theorem Kcap_root_bound {n : ℕ} (hn : 1 ≤ n) (hs : 2 ≤ (n:ℝ)^(1/2:ℝ)) (c : ℕ) :
    (Kcap n c:ℝ) ≤ 2*(n:ℝ)^(1/2:ℝ) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hhalf : (n:ℝ)^(1/2:ℝ)/2 ≤ (pA0 n:ℝ) := B33ScaleFacts.floor_ge_half hs
  have ha0 : (0:ℝ) < pA0 n := by exact_mod_cast A0_pos hn
  have hpow : (n:ℝ)^(1/2:ℝ)*(n:ℝ)^(1/2:ℝ)=(n:ℝ) := by
    rw [← Real.rpow_add hn0]
    norm_num
  calc
    _ ≤ ((n/pA0 n:ℕ):ℝ) := by exact_mod_cast (min_le_right c (n/pA0 n))
    _ ≤ (n:ℝ)/(pA0 n:ℝ) := Nat.cast_div_le
    _ ≤ _ := by
      apply (div_le_iff₀ ha0).mpr
      have hh := mul_le_mul_of_nonneg_left hhalf (Real.rpow_nonneg hn0.le (1/2:ℝ))
      nlinarith

theorem pr_power_bound {n : ℕ} (hn : 2 ≤ n)
    (hlog : 4096*(L n)^2 ≤ (n:ℝ)^(1/30:ℝ)) : pr n ≤ (n:ℝ)^(-(3/5):ℝ) := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0:ℝ) < n := by linarith
  have hQ : (pB2 n:ℝ) ≤ (n:ℝ)^(1/3:ℝ) := Nat.floor_le (by positivity)
  have hlg : (Nat.log 2 (n+2):ℝ) ≤ 4*L n := by
    have hh := log_two_bound hn
    unfold L
    linarith
  unfold pr
  apply (div_le_iff₀ hn0).mpr
  push_cast
  calc
    _ ≤ 256*(n:ℝ)^(1/3:ℝ)*(4*L n)^2 := by gcongr
    _ = (n:ℝ)^(1/3:ℝ)*(4096*(L n)^2) := by ring
    _ ≤ (n:ℝ)^(1/3:ℝ)*(n:ℝ)^(1/30:ℝ) := by gcongr
    _ = (n:ℝ)^(11/30:ℝ) := by rw [← Real.rpow_add hn0]; norm_num
    _ ≤ _ := by
      rw [← Real.rpow_add_one hn0.ne']
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)

set_option maxHeartbeats 2000000 in
theorem capped_point_error : ∀ᶠ n : ℕ in atTop,∀ c q : ℕ,1 ≤ q → q ≤ pB2 n →
    ∀ h : ℕ,h.Coprime q → ∀ b : ℝ,|b| ≤ pr n/q →
      ‖V n c ((h:ℝ)/q+b)-P n c q b‖ ≤ (n:ℝ)^(3/5:ℝ) := by
  have cast := tendsto_natCast_atTop_atTop (R:=ℝ)
  have evH := cast.eventually (km_ev_log (1/30) (by norm_num) 4096 2)
  have evE := cast.eventually (km_ev_log (3/80) (by norm_num) 21 2)
  have evP := cast.eventually ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/80)).eventually_ge_atTop 4)
  have evS := cast.eventually ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).eventually_ge_atTop 2)
  filter_upwards [evH,evE,evP,evS,eventually_ge_atTop 2] with n hH hE hPow hS hn
  change 21*(L n)^2 ≤ (n:ℝ)^(3/80:ℝ) at hE
  intro c q hq hqQ h hh b hb
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0:ℝ) < n := by linarith
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hU : (pU n:ℝ) ≤ (n:ℝ)^(1/16:ℝ) := Nat.floor_le (by positivity)
  have hK := Kcap_root_bound (by omega : 1 ≤ n) hS c
  have hqN : (q:ℝ) ≤ n := by
    have hh : (q:ℝ) ≤ (pB2 n:ℝ) := by exact_mod_cast hqQ
    exact hh.trans ((Nat.floor_le (by positivity)).trans
      (Real.rpow_le_self_of_one_le hn1 (by norm_num)))
  have hqS : (q:ℝ) ≤ (n:ℝ)^(1/2:ℝ) := by
    have hh : (q:ℝ) ≤ (pB2 n:ℝ) := by exact_mod_cast hqQ
    exact hh.trans ((Nat.floor_le (by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)))
  have hsum : (Kcap n c:ℝ)+(q:ℝ) ≤ 3*(n:ℝ)^(1/2:ℝ) := by linarith
  have hePow : (n:ℝ)^(1/16:ℝ)*(n:ℝ)^(1/2:ℝ)=(n:ℝ)^(9/16:ℝ) := by
    rw [← Real.rpow_add hn0]
    norm_num
  have hUK : (pU n:ℝ)*(Kcap n c:ℝ) ≤ 2*(n:ℝ)^(9/16:ℝ) := by
    calc
      _ ≤ (n:ℝ)^(1/16:ℝ)*(2*(n:ℝ)^(1/2:ℝ)) := by gcongr
      _ = _ := by rw [← mul_assoc,mul_comm _ 2,mul_assoc,hePow]
  have hpr : pr n ≤ (n:ℝ)^(-(3/5):ℝ) := pr_power_bound hn hH
  have hpr0 : 0 ≤ pr n := by unfold pr; positivity
  have hphase : (pU n:ℝ)*(Kcap n c:ℝ)*pr n ≤ 1/2 := by
    calc
      _ ≤ 2*(n:ℝ)^(9/16:ℝ)*(n:ℝ)^(-(3/5):ℝ) := by gcongr
      _ = 2/(n:ℝ)^(3/80:ℝ) := by
        rw [mul_assoc,← Real.rpow_add hn0]
        norm_num
        simp only [Real.rpow_neg hn0.le,div_eq_mul_inv]
      _ ≤ _ := (div_le_iff₀ (by positivity : 0 < (n:ℝ)^(3/80:ℝ))).mpr (by linarith)
  have hbphase : (pU n:ℝ)*(Kcap n c:ℝ)*|b| ≤ 1/(2*(q:ℝ)) := by
    calc
      _ ≤ (pU n:ℝ)*(Kcap n c:ℝ)*(pr n/q) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      _ = ((pU n:ℝ)*(Kcap n c:ℝ)*pr n)/q := by ring
      _ ≤ (1/2)/(q:ℝ) := div_le_div_of_nonneg_right hphase hq0.le
      _ = _ := by ring
  have hlog : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hL : Real.log n ≤ L n := by unfold L; linarith
  have hL0 : 0 ≤ L n := hlog.trans hL
  have hLq : 1+Real.log q ≤ L n := by
    have hh := Real.log_le_log hq0 hqN
    unfold L
    linarith
  have heval := eval_arrays n (pU n) (pA0 n) (pB3 n) (Kcap n c) q h b hn
    (Kcap_le_n n c) hq hh hbphase
  unfold V P
  apply heval.trans
  calc
    _ ≤ 7*(n:ℝ)^(1/16:ℝ)*(3*(n:ℝ)^(1/2:ℝ))*L n*L n := by gcongr
    _ = (n:ℝ)^(9/16:ℝ)*(21*(L n)^2) := by
      calc
        _ = 21*((n:ℝ)^(1/16:ℝ)*(n:ℝ)^(1/2:ℝ))*(L n)^2 := by ring
        _ = _ := by rw [hePow]; ring
    _ ≤ (n:ℝ)^(9/16:ℝ)*(n:ℝ)^(3/80:ℝ) := by gcongr
    _ = _ := by rw [← Real.rpow_add hn0]; norm_num

end
end B33CappedScales

end

section

namespace B33BalancedDyadicAssembly

open Finset Filter Real ArithmeticFunction B33BalancedFirstMoment B33BalancedLogRates
open B33NonzeroAggregation B33RHKernelMain
open scoped Classical
noncomputable section

def goodPrimes (n : ℕ) : Finset ℕ :=
  (Ioc (U n) (B33FrozenData.big n)).filter (fun p => p.Prime ∧ p.Coprime n)

def goodPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  ((goodPrimes n).product (goodPrimes n)).filter (fun j => j.1.Coprime j.2)

def orderedPairs (n : ℕ) : Finset (ℕ × ℕ) := (goodPairs n).filter (fun j => j.2 < j.1)

def term (n : ℕ) (j : ℕ × ℕ) : ℝ :=
  vonMangoldt j.2*vonMangoldt j.1*
    B33BoxRows.row n (B33FrozenData.B2 n) (B33FrozenData.B3 n) (U n) j.1 j.2

private def label (j : ℕ × ℕ) : ℕ × ℕ := (Nat.log 2 j.1,Nat.log 2 j.2)

theorem big_le (n : ℕ) (hn : 1 ≤ n) : B33FrozenData.big n ≤ n := by
  have h : (B33FrozenData.big n:ℝ) ≤ (n:ℝ)^(59/128:ℝ) := Nat.floor_le (by positivity)
  exact_mod_cast h.trans (Real.rpow_le_self_of_one_le (by exact_mod_cast hn) (by norm_num))

theorem hi_le (n : ℕ) (hn : 1 ≤ n) : B33FrozenData.B3 n ≤ n := by
  have h : (B33FrozenData.B3 n:ℝ) ≤ (n:ℝ)^(2/3:ℝ) := Nat.floor_le (by positivity)
  exact_mod_cast h.trans (Real.rpow_le_self_of_one_le (by exact_mod_cast hn) (by norm_num))

private theorem lo_div {n P : ℕ} (hn : 1 ≤ n) (hP : 0 < P)
    (hPm : (P:ℝ) ≤ (n:ℝ)^(59/128:ℝ)) : B33FrozenData.B2 n ≤ n/P := by
  have hB : (B33FrozenData.B2 n:ℝ) ≤ (n:ℝ)^(1/3:ℝ) := Nat.floor_le (by positivity)
  have hnR : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hm : (B33FrozenData.B2 n:ℝ)*P ≤ n := by
    calc
      _ ≤ ((n:ℝ)^(1/3:ℝ))*((n:ℝ)^(59/128:ℝ)) := mul_le_mul hB hPm (by positivity) (by positivity)
      _ ≤ _ := by
        rw [←Real.rpow_add hnR]
        exact Real.rpow_le_self_of_one_le (by exact_mod_cast hn) (by norm_num)
  exact (Nat.le_div_iff_mul_le hP).2 (by exact_mod_cast hm)

private theorem dyadic_interval {m a : ℕ} (hm : 0 < m) (h : Nat.log 2 m = a) :
    m ∈ Ico (2^a) (2^a+2^a) := by
  rw [←h]
  apply mem_Ico.mpr
  refine ⟨Nat.pow_log_le_self 2 hm.ne',?_⟩
  simpa only [pow_succ,Nat.mul_two] using Nat.lt_pow_succ_log_self (by decide : 1<2) m

private theorem good_mem {n p : ℕ} (hp : p ∈ goodPrimes n) :
    U n < p ∧ p ≤ B33FrozenData.big n ∧ p.Prime ∧ p.Coprime n := by
  obtain ⟨h,hr⟩ := mem_filter.mp hp
  exact ⟨(mem_Ioc.mp h).1,(mem_Ioc.mp h).2,hr⟩

theorem term_symm (n : ℕ) (j : ℕ × ℕ) : term n j.swap = term n j := by
  rcases j with ⟨p,q⟩
  unfold term B33BoxRows.row
  dsimp only [Prod.swap]
  rw [mul_comm (vonMangoldt p) (vonMangoldt q)]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro e _
  rw [B33BoxSymmetry.count_swap n q p e d,mul_comm (moebius e:ℝ)]

theorem sum_goodPairs (n : ℕ) : ∑ j ∈ goodPairs n,term n j = 2*∑ j ∈ orderedPairs n,term n j := by
  let S := goodPairs n
  have hswap (j : ℕ × ℕ) (hj : j ∈ S) : j.swap ∈ S := by
    obtain ⟨h,hc⟩ := mem_filter.mp hj
    obtain ⟨hp,hq⟩ := mem_product.mp h
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hq,hp⟩,hc.symm⟩
  have hne (j : ℕ × ℕ) (hj : j ∈ S) : j.1 ≠ j.2 := by
    obtain ⟨h,hc⟩ := mem_filter.mp hj
    have hq := (good_mem (mem_product.mp h).2).2.2.1.one_lt
    intro he
    rw [he,Nat.coprime_self] at hc
    omega
  unfold orderedPairs
  rw [←sum_filter_add_sum_filter_not S (fun j : ℕ × ℕ => j.2 < j.1)]
  have h : (∑ j ∈ S.filter (fun j => ¬j.2<j.1),term n j) =
      ∑ j ∈ S.filter (fun j => j.2<j.1),term n j := by
    apply sum_bij (fun j _ => j.swap)
    · intro j hj
      obtain ⟨hj',h⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨hswap j hj',by
        change j.1 < j.2
        have := hne j hj'
        omega⟩
    · intro j hj k hk hk'
      simpa using congrArg Prod.swap hk'
    · intro j hj
      obtain ⟨hj',h⟩ := mem_filter.mp hj
      exact ⟨j.swap,mem_filter.mpr ⟨hswap j hj',by
        change ¬j.1<j.2
        omega⟩,Prod.swap_swap _⟩
    · exact fun j _ => (term_symm n j).symm
  rw [h]
  ring

set_option maxHeartbeats 1600000 in
theorem goodPairs_log_rates (hRH : RiemannHypothesis) (a : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      |∑ j ∈ goodPairs n,term n j| ≤
        (32*(6+4*(2*3^16:ℝ)))*(n:ℝ)/(L n)^a := by
  filter_upwards [balanced_first_log_rates hRH (a+2),eventually_ge_atTop (2:ℕ)] with n hblock hn
  have hn₁ : 1 ≤ n := by omega
  have hbig := big_le n hn₁
  have hL : 0 < L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  let I := range (Nat.log 2 n+1)
  let S := orderedPairs n
  let K := (6+4*(2*3^16:ℝ))
  let X := K*(n:ℝ)/(L n)^(a+2)
  let cell (i : ℕ × ℕ) := S.filter (fun j => label j=i)
  have hX : 0 ≤ X := by dsimp only [X,K]; positivity
  have hmap (j : ℕ × ℕ) (hj : j ∈ S) : label j ∈ I.product I := by
    obtain ⟨h,_⟩ := mem_filter.mp hj
    obtain ⟨h,_⟩ := mem_filter.mp h
    obtain ⟨hp,hq⟩ := mem_product.mp h
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) ((good_mem hp).2.1.trans hbig))),
      mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) ((good_mem hq).2.1.trans hbig)))⟩
  have hcell (i : ℕ × ℕ) : |∑ j ∈ cell i,term n j| ≤ X := by
    by_cases hE : (cell i).Nonempty
    · obtain ⟨j,hj⟩ := hE
      obtain ⟨hjS,hJ⟩ := mem_filter.mp hj
      obtain ⟨hjG,hord⟩ := mem_filter.mp hjS
      obtain ⟨hjR,_⟩ := mem_filter.mp hjG
      obtain ⟨hjp,hjq⟩ := mem_product.mp hjR
      let P := 2^i.1
      let Q₀ := 2^i.2
      let Q := (goodPrimes n).filter (fun q => Nat.log 2 q=i.2)
      have hP : 0 < P := by dsimp [P]; positivity
      have hQ₀ : 0 < Q₀ := by dsimp [Q₀]; positivity
      have hQP : Q₀ ≤ P := by
        apply Nat.pow_le_pow_right (by decide : 0<2)
        simpa only [←hJ,label] using Nat.log_mono_right (b := 2) hord.le
      have hPm : (P:ℝ) ≤ (n:ℝ)^(59/128:ℝ) := by
        have hp₀ : 0 < j.1 := by have := (good_mem hjp).1; omega
        have hp := (mem_Ico.mp (dyadic_interval hp₀ (congrArg Prod.fst hJ))).1
        exact (show (P:ℝ) ≤ (B33FrozenData.big n:ℝ) by
          exact_mod_cast hp.trans (good_mem hjp).2.1).trans (Nat.floor_le (by positivity))
      have hQbox : Q ⊆ Ico Q₀ (Q₀+Q₀) := fun q hq => dyadic_interval
        (by have := (good_mem (mem_filter.mp hq).1).1; omega) (mem_filter.mp hq).2
      have hQ (q : ℕ) (hq : q ∈ Q) : q.Prime ∧ U n < q ∧ q.Coprime n ∧ q ≤ n := by
        obtain ⟨hU,hqb,hqp,hqn⟩ := good_mem (mem_filter.mp hq).1
        exact ⟨hqp,hU,hqn,hqb.trans hbig⟩
      let T := markerPairs n P Q
      have hT : cell i ⊆ T := by
        intro m hm
        obtain ⟨hmS,hI⟩ := mem_filter.mp hm
        obtain ⟨hmG,_⟩ := mem_filter.mp hmS
        obtain ⟨hmR,hcop⟩ := mem_filter.mp hmG
        obtain ⟨hp,hq⟩ := mem_product.mp hmR
        have hp₀ : 0 < m.1 := by have := (good_mem hp).1; omega
        have hqIdx : Nat.log 2 m.2=i.2 := by
          have hproj := congrArg (fun z : ℕ × ℕ => z.2) hI
          simpa only [label] using hproj
        exact mem_filter.mpr ⟨mem_product.mpr
          ⟨dyadic_interval hp₀ (congrArg Prod.fst hI),mem_filter.mpr ⟨hq,hqIdx⟩⟩,
          (good_mem hp).2.2.2,hcop⟩
      let c (m : ℕ × ℕ) := if m ∈ cell i then vonMangoldt m.1 else 0
      have hc (m : ℕ × ℕ) (_ : m ∈ T) : |c m| ≤ L n := by
        unfold c
        split_ifs with hm
        · obtain ⟨hmS,_⟩ := mem_filter.mp hm
          obtain ⟨hmG,_⟩ := mem_filter.mp hmS
          obtain ⟨hmR,_⟩ := mem_filter.mp hmG
          have hp := good_mem (mem_product.mp hmR).1
          have hp₀ : (0:ℝ) < m.1 := by exact_mod_cast (show 0 < m.1 by omega)
          have hpn : (m.1:ℝ) ≤ n := by exact_mod_cast hp.2.1.trans hbig
          rw [abs_of_nonneg vonMangoldt_nonneg]
          exact (vonMangoldt_le_log.trans (Real.log_le_log hp₀ hpn)).trans (by unfold L; linarith)
        · rw [abs_zero]; exact hL.le
      have he : firstMoment n (B33FrozenData.B2 n) (B33FrozenData.B3 n) T c =
          ∑ j ∈ cell i,term n j := by
        have hh : T.filter (fun j => j ∈ cell i) = cell i := by
          ext m; simp only [mem_filter]; exact ⟨fun h => h.2,fun h => ⟨hT h,h⟩⟩
        simp only [firstMoment,c,mul_ite,mul_zero,ite_mul,zero_mul]
        rw [←sum_filter,hh]
        rfl
      rw [←he]
      exact hblock P Q₀ _ _ Q c hQ₀ hQP hPm (lo_div hn₁ hP hPm) (hi_le n hn₁) hQbox hQ hc
    · rw [not_nonempty_iff_eq_empty.mp hE,sum_empty,abs_zero]
      exact hX
  have heq : ∑ i ∈ I.product I,∑ j ∈ cell i,term n j = ∑ j ∈ S,term n j :=
    sum_fiberwise_of_maps_to hmap _
  have hl : (Nat.log 2 n:ℝ) ≤ 4*Real.log n :=
    (show (Nat.log 2 n:ℝ) ≤ Nat.log 2 (n+2) by exact_mod_cast Nat.log_mono_right (by omega : n ≤ n+2)).trans
      (B33CappedScales.log_two_bound hn)
  have hI : (I.card:ℝ) ≤ 4*L n := by dsimp [I,L]; rw [card_range,Nat.cast_add,Nat.cast_one]; linarith
  have hC : (((I.product I).card:ℕ):ℝ) ≤ (4*L n)^2 := by
    have hII : (I.product I).card=I.card*I.card := Finset.card_product I I
    rw [hII,Nat.cast_mul,pow_two]
    gcongr
  rw [sum_goodPairs,←heq,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  calc
    _ ≤ 2*(∑ i ∈ I.product I,|∑ j ∈ cell i,term n j|) :=
      mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num)
    _ ≤ 2*(∑ _i ∈ I.product I,X) :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => hcell i)) (by norm_num)
    _ = 2*(((I.product I).card:ℝ)*X) := by simp
    _ ≤ 2*((4*L n)^2*X) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC hX) (by norm_num)
    _ = _ := by
      dsimp only [X,K]
      rw [pow_add]
      field_simp
      <;> ring

end
end B33BalancedDyadicAssembly

end

section

namespace B33CappedEnergy
open Finset Real Set Filter MeasureTheory T33 B33CappedSetup B33CappedModel B33CappedScales
open scoped Topology ENNReal
noncomputable section

def errSum (V P : ℝ → ℂ) (q : ℕ) (b : ℝ) : ℝ :=
  ∑ h∈(range q).filter (fun h => h.Coprime q),‖V ((h:ℝ)/q+b)-P b‖^2

def energy (V P : ℝ → ℂ) (q : ℕ) (ξ : ℝ) : ℝ :=
  ∫ b in Icc (-ξ) ξ,errSum V P q b

def energyInf (V P : ℝ → ℂ) (q : ℕ) (ξ : ℝ) : ℝ≥0∞ :=
  ∫⁻ b in Icc (-ξ) ξ,∑ h∈(range q).filter (fun h => h.Coprime q),
    ENNReal.ofReal (‖V ((h:ℝ)/q+b)-P b‖^2)

theorem errSum_cont (V P : ℝ → ℂ) (hV : Continuous V) (hP : Continuous P) (q : ℕ) :
    Continuous (errSum V P q) := by
  unfold errSum
  exact continuous_finsetSum _ fun h hh =>
    ((hV.comp (continuous_const.add continuous_id)).sub hP).norm.pow 2

theorem energy_encoding (V P : ℝ → ℂ) (hV : Continuous V) (hP : Continuous P) (q : ℕ) (ξ : ℝ) :
    ENNReal.ofReal (energy V P q ξ)=energyInf V P q ξ := by
  unfold energy energyInf
  have hh := ofReal_integral_eq_lintegral_ofReal
    ((errSum_cont V P hV hP q).integrableOn_Icc (a := -ξ) (b := ξ) (μ := volume))
    (Eventually.of_forall (fun b => Finset.sum_nonneg (fun h hh => sq_nonneg _) :
      ∀ b,0 ≤ errSum V P q b))
  rw [hh]
  unfold errSum
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun h hh => sq_nonneg _)]

theorem energy_bound_iff (V P : ℝ → ℂ) (hV : Continuous V) (hP : Continuous P)
    (q : ℕ) (ξ B : ℝ) (hB : 0 ≤ B) :
    energyInf V P q ξ ≤ ENNReal.ofReal B ↔ energy V P q ξ ≤ B := by
  rw [← energy_encoding V P hV hP q ξ]
  exact ENNReal.ofReal_le_ofReal_iff hB

theorem pointwise_energy (V P : ℝ → ℂ) (hV : Continuous V) (hP : Continuous P)
    (q : ℕ) (ξ B : ℝ) (hξ : 0 ≤ ξ) (hB : 0 ≤ B)
    (hb : ∀ h∈(range q).filter (fun h => h.Coprime q),∀ b∈Icc (-ξ) ξ,
      ‖V ((h:ℝ)/q+b)-P b‖ ≤ B) : energy V P q ξ ≤ 2*ξ*q*B^2 := by
  have hc := errSum_cont V P hV hP q
  have hconst : IntegrableOn (fun _ : ℝ => (q:ℝ)*B^2) (Icc (-ξ) ξ) :=
    continuous_const.integrableOn_Icc
  have hs (b : ℝ) (hbI : b∈Icc (-ξ) ξ) : errSum V P q b ≤ (q:ℝ)*B^2 := by
    unfold errSum
    calc
      _ ≤ ∑ h∈(range q).filter (fun h => h.Coprime q),B^2 :=
        sum_le_sum (fun h hh => pow_le_pow_left₀ (norm_nonneg _) (hb h hh b hbI) 2)
      _ ≤ _ := by
        simp only [sum_const,nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg B)
        have hcard : ((Finset.range q).filter (fun h : ℕ => h.Coprime q)).card ≤ q :=
          (card_filter_le _ _).trans_eq (card_range q)
        exact_mod_cast hcard
  unfold energy
  calc
    _ ≤ ∫ _b in Icc (-ξ) ξ,(q:ℝ)*B^2 := by
      apply integral_mono_ae hc.integrableOn_Icc hconst
      filter_upwards [ae_restrict_mem measurableSet_Icc] with b hbI
      exact hs b hbI
    _ = _ := by
      rw [setIntegral_const,Real.volume_real_Icc_of_le (by linarith),smul_eq_mul]
      ring

theorem capped_energy : ∀ᶠ n : ℕ in atTop,∀ c q : ℕ,1 ≤ q → q ≤ pB2 n →
    energyInf (V n c) (P n c q) q (pr n/q) ≤ ENNReal.ofReal (2*(n:ℝ)^(61/100:ℝ)) := by
  have cast := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [capped_point_error,cast.eventually (km_ev_log (1/30) (by norm_num) 4096 2),
    eventually_ge_atTop 2] with n hn hH hn2
  intro c q hq hqQ
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0:ℝ) < n := by linarith
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  have hpr := pr_power_bound hn2 hH
  have hpr0 : 0 ≤ pr n := by unfold pr; positivity
  have hV : Continuous (V n c) := X_cont n (pU n) (pA0 n) (pB3 n) (Kcap n c)
  have hP : Continuous (P n c q) := M_cont n (pU n) (pA0 n) (pB3 n) (Kcap n c) q
  apply (energy_bound_iff (V n c) (P n c q) hV hP q (pr n/q)
    (2*(n:ℝ)^(61/100:ℝ)) (by positivity)).2
  have he := pointwise_energy (V n c) (P n c q) hV hP q (pr n/q) ((n:ℝ)^(3/5:ℝ))
    (by positivity) (by positivity) (by
      intro h hh b hbI
      exact hn c q hq hqQ h (mem_filter.mp hh).2 b (abs_le.mpr hbI))
  have hpw : ((n:ℝ)^(3/5:ℝ))^(2:ℕ)=(n:ℝ)^(6/5:ℝ) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hn0.le]
    norm_num
  calc
    _ ≤ 2*(pr n/q)*(q:ℝ)*((n:ℝ)^(3/5:ℝ))^2 := he
    _ = 2*pr n*(n:ℝ)^(6/5:ℝ) := by rw [hpw]; field_simp <;> ring
    _ ≤ 2*(n:ℝ)^(-(3/5):ℝ)*(n:ℝ)^(6/5:ℝ) := by gcongr
    _ = 2*(n:ℝ)^(3/5:ℝ) := by rw [mul_assoc,← Real.rpow_add hn0]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (3/5:ℝ) ≤ 61/100)) (by norm_num)

end
end B33CappedEnergy

end

section

namespace B33CappedBounds
open Real Filter ArithmeticFunction HalfW T33 B33CappedSetup
open scoped Topology
noncomputable section

theorem amp_large : ∀ᶠ n : ℕ in atTop,∀ c q : ℕ,1 ≤ q → q ≤ pB2 n →
    amp n c q ≤ (n:ℝ)^(1/250:ℝ)/q := by
  obtain ⟨C,hC,hdiv⟩ := B33ArithmeticSupport.divisor_growth_512
  have cast := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [cast.eventually (km_ev_log (1/1000) (by norm_num) C 3),
    eventually_ge_atTop 2] with n hlog hn
  intro c q hq hqQ
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0:ℝ) < n := by linarith
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  have hqn : (q:ℝ) ≤ n := by
    have hh : (q:ℝ) ≤ (pB2 n:ℝ) := by exact_mod_cast hqQ
    exact hh.trans ((Nat.floor_le (by positivity)).trans
      (Real.rpow_le_self_of_one_le hn1 (by norm_num)))
  have hUn : pU n ≤ n := Nat.floor_le_of_le (Real.rpow_le_self_of_one_le hn1 (by norm_num))
  have hc0 : 0 ≤ C := by linarith
  have ht := kap_triv n (pU n) (Kcap n c) q hn (Kcap_le_n n c) hUn hq
  have hd : (q.divisors.card:ℝ) ≤ C*(n:ℝ)^(1/512:ℝ) :=
    (hdiv q hq).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg q) hqn (by norm_num)) hc0)
  have hL : 0 ≤ 1+Real.log n := by have hh := Real.log_nonneg hn1; linarith
  unfold amp
  calc
    _ ≤ (q.divisors.card:ℝ)*(1+Real.log n)^3/q := ht
    _ ≤ (C*(n:ℝ)^(1/512:ℝ))*(1+Real.log n)^3/q := by gcongr
    _ = ((n:ℝ)^(1/512:ℝ)*(C*(1+Real.log n)^3))/q := by ring
    _ ≤ ((n:ℝ)^(1/512:ℝ)*(n:ℝ)^(1/1000:ℝ))/q := by gcongr
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hq0.le
      rw [← Real.rpow_add hn0]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)

def mixAmp (n ca cb q : ℕ) : ℝ := (Kq n q+amp n ca q+amp n cb q)/3

theorem Kq_nonneg (n q : ℕ) : 0 ≤ Kq n q := by
  unfold Kq
  exact add_nonneg (norm_nonneg _) (kap_nonneg _ _ _)

theorem mixAmp_nonneg (n ca cb q : ℕ) : 0 ≤ mixAmp n ca cb q := by
  have h0 := Kq_nonneg n q
  have h1 := amp_nonneg n ca q
  have h2 := amp_nonneg n cb q
  unfold mixAmp
  positivity

theorem mix_bounds (hGRH : GRHyp) (hRH : RiemannHypothesis) :
    ∀ᶠ n : ℕ in atTop,∀ ca cb q : ℕ,1 ≤ q → q ≤ pB2 n →
      mixAmp n ca cb q ≤ (n:ℝ)^(1/250:ℝ)/q ∧
      ((q:ℝ) ≤ (n:ℝ)^(1/20:ℝ) →
        mixAmp n ca cb q ≤ 6/(q*(1+Real.log n)^4)+(n:ℝ)^(-(1/5):ℝ)) := by
  obtain ⟨Nk,hK⟩ := Kq_bound hGRH hRH
  obtain ⟨Nm,hmob⟩ := kap_mob hRH 4
  filter_upwards [amp_large,eventually_ge_atTop Nk,eventually_ge_atTop Nm,
    eventually_ge_atTop 1] with n ha hnK hnM hn1
  intro ca cb q hq hqQ
  have h0 := hK n hnK q hq hqQ
  have h1 := ha ca q hq hqQ
  have h2 := ha cb q hq hqQ
  constructor
  · unfold mixAmp
    linarith [h0.1]
  · intro hqsmall
    have h0s := h0.2 hqsmall
    have h1s : amp n ca q ≤ 1/(q*(1+Real.log n)^4) :=
      hmob n hnM q hq hqsmall (Kcap n ca) (Kcap_le_n n ca)
    have h2s : amp n cb q ≤ 1/(q*(1+Real.log n)^4) :=
      hmob n hnM q hq hqsmall (Kcap n cb) (Kcap_le_n n cb)
    have he : 0 ≤ (n:ℝ)^(-(1/5):ℝ) := by positivity
    have hden : 0 ≤ 1/((q:ℝ)*(1+Real.log n)^4) := by positivity
    have h6 : (6:ℝ)/(q*(1+Real.log n)^4)=6*(1/(q*(1+Real.log n)^4)) := by ring
    rw [h6] at h0s ⊢
    unfold mixAmp
    linarith

end
end B33CappedBounds

end

section

namespace B33CappedMix
open Finset Complex Real Set Filter MeasureTheory ArithmeticFunction HalfW T33
open B33CappedSetup B33CappedModel B33CappedBounds
open scoped Topology Interval ENNReal
noncomputable section

def mixWave (n ca cb : ℕ) (z : Fin 3 → ℂ) (t : ℝ) : ℂ :=
  (z 0*ST (pU n) (pB2 n) (pB3 n) n t+z 1*V n ca t+z 2*V n cb t)/3

def mixModel (n ca cb : ℕ) (z : Fin 3 → ℂ) (q : ℕ) (t : ℝ) : ℂ :=
  (z 0*Pq n q t+z 1*P n ca q t+z 2*P n cb q t)/3

def fullCoef (n q m : ℕ) : ℂ :=
  Dq q (pA0 n) (betaT (pU n) (pB2 n) (pA0 n))+
    (T33.rho (pU n) (pA0 n) (pB3 n) n q m:ℂ)

def mixCoef (n ca cb : ℕ) (z : Fin 3 → ℂ) (q m : ℕ) : ℂ :=
  (z 0*fullCoef n q m+
    z 1*(rhoCap n (pU n) (pA0 n) (pB3 n) (Kcap n ca) q m:ℂ)+
    z 2*(rhoCap n (pU n) (pA0 n) (pB3 n) (Kcap n cb) q m:ℂ))/3

theorem three_norm (z : Fin 3 → ℂ) (hz : ∀ i,‖z i‖ ≤ 1) (a b c : ℂ) :
    ‖z 0*a+z 1*b+z 2*c‖ ≤ ‖a‖+‖b‖+‖c‖ := by
  have h0 : ‖z 0*a‖ ≤ ‖a‖ := by
    simpa only [norm_mul,one_mul] using mul_le_mul_of_nonneg_right (hz 0) (norm_nonneg a)
  have h1 : ‖z 1*b‖ ≤ ‖b‖ := by
    simpa only [norm_mul,one_mul] using mul_le_mul_of_nonneg_right (hz 1) (norm_nonneg b)
  have h2 : ‖z 2*c‖ ≤ ‖c‖ := by
    simpa only [norm_mul,one_mul] using mul_le_mul_of_nonneg_right (hz 2) (norm_nonneg c)
  calc
    _ ≤ ‖z 0*a+z 1*b‖+‖z 2*c‖ := norm_add_le _ _
    _ ≤ (‖z 0*a‖+‖z 1*b‖)+‖z 2*c‖ := by gcongr; exact norm_add_le _ _
    _ ≤ _ := by gcongr

theorem mixCoef_bound (n ca cb : ℕ) (z : Fin 3 → ℂ) (hz : ∀ i,‖z i‖ ≤ 1) (q m : ℕ) :
    ‖mixCoef n ca cb z q m‖ ≤ mixAmp n ca cb q := by
  have h0 : ‖fullCoef n q m‖ ≤ Kq n q := elm_ml_coef n q m
  have h1 : ‖(rhoCap n (pU n) (pA0 n) (pB3 n) (Kcap n ca) q m:ℂ)‖ ≤ amp n ca q := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact rho_bound _ _ _ _ _ _ _
  have h2 : ‖(rhoCap n (pU n) (pA0 n) (pB3 n) (Kcap n cb) q m:ℂ)‖ ≤ amp n cb q := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact rho_bound _ _ _ _ _ _ _
  unfold mixCoef mixAmp
  rw [norm_div,show ‖(3:ℂ)‖=(3:ℝ) by norm_num]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact (three_norm z hz _ _ _).trans (by gcongr)

theorem mixModel_as_poly (n ca cb : ℕ) (z : Fin 3 → ℂ) (q : ℕ) (t : ℝ) :
    mixModel n ca cb z q t=∑ m∈Icc 1 n,mixCoef n ca cb z q m*ee ((m:ℝ)*t) := by
  unfold mixModel P
  simp_rw [← N_eq_M]
  rw [elm_ml_Pq]
  unfold N
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib,sum_div]
  apply sum_congr rfl
  intro m hm
  unfold mixCoef fullCoef
  ring

theorem mixModel_cont (n ca cb : ℕ) (z : Fin 3 → ℂ) (q : ℕ) :
    Continuous (mixModel n ca cb z q) := by
  exact (((continuous_const.mul (Pq_cont n q)).add
    (continuous_const.mul (M_cont n (pU n) (pA0 n) (pB3 n) (Kcap n ca) q))).add
    (continuous_const.mul (M_cont n (pU n) (pA0 n) (pB3 n) (Kcap n cb) q))).div_const 3

theorem mixWave_cont (n ca cb : ℕ) (z : Fin 3 → ℂ) : Continuous (mixWave n ca cb z) := by
  exact (((continuous_const.mul (ST_cont _ _ _ n)).add
    (continuous_const.mul (X_cont n (pU n) (pA0 n) (pB3 n) (Kcap n ca)))).add
    (continuous_const.mul (X_cont n (pU n) (pA0 n) (pB3 n) (Kcap n cb)))).div_const 3

theorem mixWave_period (n ca cb : ℕ) (z : Fin 3 → ℂ) (t : ℝ) :
    mixWave n ca cb z (t+1)=mixWave n ca cb z t := by
  unfold mixWave V
  simp_rw [ST_period,X_period]

theorem mixMain_L2 (n ca cb : ℕ) (z : Fin 3 → ℂ) (hz : ∀ i,‖z i‖ ≤ 1)
    (q : ℕ) {ξ : ℝ} (hξ : ξ ≤ 1/2) :
    (∫ b in Icc (-ξ) ξ,‖mixModel n ca cb z q b‖^2) ≤ n*(mixAmp n ca cb q)^2 := by
  have hc : Continuous (fun b => ‖mixModel n ca cb z q b‖^2) :=
    (mixModel_cont n ca cb z q).norm.pow 2
  have hsub : Icc (-ξ) ξ ⊆ Icc (-(1/2):ℝ) (1/2) := by
    intro b hb
    exact ⟨by linarith [hb.1],by linarith [hb.2]⟩
  have h1 : (∫ b in Icc (-ξ) ξ,‖mixModel n ca cb z q b‖^2) ≤
      ∫ b in Icc (-(1/2):ℝ) (1/2),‖mixModel n ca cb z q b‖^2 := by
    apply setIntegral_mono_set
    · exact hc.integrableOn_Icc
    · exact Eventually.of_forall (fun b => sq_nonneg _)
    · exact Eventually.of_forall hsub
  have h2 : (∫ b in Icc (-(1/2):ℝ) (1/2),‖mixModel n ca cb z q b‖^2) =
      ∑ m∈Icc 1 n,‖mixCoef n ca cb z q m‖^2 := by
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num)]
    simp_rw [mixModel_as_poly]
    exact elm_ml_parseval (Icc 1 n) (mixCoef n ca cb z q)
  have h3 : (∑ m∈Icc 1 n,‖mixCoef n ca cb z q m‖^2) ≤ n*(mixAmp n ca cb q)^2 := by
    calc
      _ ≤ ∑ m∈Icc 1 n,(mixAmp n ca cb q)^2 := by
        apply sum_le_sum
        intro m hm
        exact pow_le_pow_left₀ (norm_nonneg _) (mixCoef_bound n ca cb z hz q m) 2
      _ = _ := by rw [sum_const,Nat.card_Icc,nsmul_eq_mul,Nat.add_sub_cancel]
  rw [h2] at h1
  exact h1.trans h3

end
end B33CappedMix

end

section

namespace B33WideAbstract
open Complex Real Set Filter MeasureTheory ArithmeticFunction HalfW T33
open scoped Topology Interval ENNReal
noncomputable section

set_option maxHeartbeats 4000000 in
theorem wide_small_generic (V : ℕ → ℝ → ℂ) (P : ℕ → ℕ → ℝ → ℂ) (K : ℕ → ℕ → ℝ)
    (hV : ∀ n,Continuous (V n)) (hPeriod : ∀ n t,V n (t+1)=V n t)
    (hP : ∀ n q,Continuous (P n q)) (hKnonneg : ∀ n q,0 ≤ K n q)
    (hEnergy : ∃ Ce : ℝ,0 < Ce ∧ ∃ Ne : ℕ,∀ n : ℕ,Ne ≤ n → ∀ q : ℕ,1 ≤ q → q ≤ pB2 n →
      (∫⁻ b in Icc (-(pr n/q)) (pr n/q),∑ h∈(Finset.range q).filter (fun h => h.Coprime q),
        ENNReal.ofReal (‖V n ((h:ℝ)/q+b)-P n q b‖^2)) ≤
        ENNReal.ofReal (Ce*((n:ℝ)^(87/100:ℝ)/q+(n:ℝ)^(61/100:ℝ))))
    (hBounds : ∃ Nk : ℕ,∀ n : ℕ,Nk ≤ n → ∀ q : ℕ,1 ≤ q → q ≤ pB2 n →
      K n q ≤ (n:ℝ)^(1/250:ℝ)/q ∧
      ((q:ℝ) ≤ (n:ℝ)^(1/20:ℝ) → K n q ≤ 6/(q*(1+Real.log n)^4)+(n:ℝ)^(-(1/5):ℝ)))
    (hMain : ∀ n q : ℕ,1 ≤ n → ∀ ξ : ℝ,ξ ≤ 1/2 →
      (∫ b in Icc (-ξ) ξ,‖P n q b‖^2) ≤ n*(K n q)^2)
    (ε : ℝ) (hε : 0 < ε) : ∃ N₀ : ℕ,∀ n : ℕ,N₀ ≤ n →
      ‖∫ t in (0:ℝ)..1,(wideW (pB2 n) (pr n)).indicator
        (fun t => V n t^2*ee (-(n:ℝ)*t)) t‖ ≤ ε*n := by
  classical
  obtain ⟨Ce,hCe,Ne,hen⟩ := hEnergy
  obtain ⟨Nk,hKq⟩ := hBounds
  obtain ⟨Cd, hCd1, hCd⟩ := divisorPower 1000 (by norm_num)

  have cast := tendsto_natCast_atTop_atTop (R := ℝ)
  have ev1 : ∀ᶠ x : ℝ in atTop, Cd ≤ x := eventually_ge_atTop _
  have hlogpow : ∀ c : ℝ, ∀ᶠ x : ℝ in atTop, c*Real.log x ≤ x^(1/400:ℝ) := by
    intro c
    have h := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/400 by norm_num)).bound (show 0 < 1/(|c|+1) by positivity)
    filter_upwards [h, eventually_ge_atTop 1] with x hx hx1
    have hl : 0 ≤ Real.log x := Real.log_nonneg hx1
    rw [Real.norm_of_nonneg hl, Real.norm_of_nonneg (by positivity)] at hx
    have h2 : (|c|+1)*Real.log x ≤ x^(1/400:ℝ) := by
      have := mul_le_mul_of_nonneg_left hx (show 0 ≤ |c|+1 by positivity)
      rwa [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at this
    have h3 : c*Real.log x ≤ (|c|+1)*Real.log x := mul_le_mul_of_nonneg_right (by linarith [le_abs_self c]) hl
    linarith
  have ev2 : ∀ᶠ x : ℝ in atTop, 256*(4*Real.log x)^2 ≤ x^(1/100:ℝ) := by
    filter_upwards [hlogpow 64, eventually_ge_atTop 1] with x hx hx1
    have hl : 0 ≤ Real.log x := Real.log_nonneg hx1
    have h1 := pow_le_pow_left₀ (by positivity) hx 2
    have h2 : (x^(1/400:ℝ))^2 = x^(1/200:ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    rw [h2] at h1
    have h3 : x^(1/200:ℝ) ≤ x^(1/100:ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    nlinarith
  have ev3 : ∀ᶠ x : ℝ in atTop, 1+Real.log (2*x+2) ≤ x^(1/100:ℝ) := by
    filter_upwards [hlogpow 10, eventually_ge_atTop 10] with x hx hx1
    have h1 : Real.log (2*x+2) ≤ Real.log x + 2 := by
      have h2 : 2*x+2 ≤ 4*x := by linarith
      have h3 := Real.log_le_log (by linarith) h2
      rw [Real.log_mul (by norm_num) (by linarith)] at h3
      have h4 : Real.log 4 = 2*Real.log 2 := by
        rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
      have := Real.log_two_lt_d9
      linarith
    have hl : 1 ≤ Real.log x := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have h3 : x^(1/400:ℝ) ≤ x^(1/100:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    linarith
  have ev4 : ∀ᶠ x : ℝ in atTop, (8+8*Ce)/ε ≤ x^(7/1000:ℝ) := (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  have ev5 : ∀ᶠ x : ℝ in atTop, (100:ℝ) ≤ x^(1/4:ℝ) := (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  have ev6 : ∀ᶠ x : ℝ in atTop, 288/ε ≤ 1 + Real.log x := by
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (288/ε)] with x hx
    linarith
  have ev : ∀ᶠ x : ℝ in atTop, Cd ≤ x ∧ 256*(4*Real.log x)^2 ≤ x^(1/100:ℝ) ∧ 1+Real.log (2*x+2) ≤ x^(1/100:ℝ) ∧
      (8+8*Ce)/ε ≤ x^(7/1000:ℝ) ∧ (100:ℝ) ≤ x^(1/4:ℝ) ∧ 288/ε ≤ 1 + Real.log x ∧ 10 ≤ x :=
    ev1.and (ev2.and (ev3.and (ev4.and (ev5.and (ev6.and (eventually_ge_atTop 10))))))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (cast.eventually ev)
  refine ⟨max N₀ (max Ne Nk), fun n hnN => ?_⟩
  have hnN0 : N₀ ≤ n := le_trans (le_max_left _ _) hnN
  have hnNe : Ne ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hnN
  have hnNk : Nk ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hnN
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hN₀ n hnN0
  have hx10 : (10:ℝ) ≤ n := g7
  have hn10 : 10 ≤ n := by exact_mod_cast hx10
  have hx0 : (0:ℝ) < n := by linarith
  have hx1 : (1:ℝ) ≤ n := by linarith
  have hn0 : 0 < n := by omega
  have hp (a : ℝ) : 0 < (n:ℝ)^a := Real.rpow_pos_of_pos hx0 a
  have hmono {a b : ℝ} (h : a ≤ b) : (n:ℝ)^a ≤ (n:ℝ)^b := Real.rpow_le_rpow_of_exponent_le hx1 h

  let Q := pB2 n
  let r := pr n
  have hQle : (Q:ℝ) ≤ (n:ℝ)^(1/3:ℝ) := Nat.floor_le (hp _).le
  have h13 : 1 ≤ (n:ℝ)^(1/3:ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hQ1 : 1 ≤ Q := Nat.le_floor (by simpa using h13)
  have hQr : (1:ℝ) ≤ Q := by exact_mod_cast hQ1
  have hQ0 : (0:ℝ) < Q := by linarith
  let lg := Nat.log 2 (n+2)
  have hlg1 : 1 ≤ lg := Nat.log_pos (by norm_num) (by omega)
  have hlg : (lg:ℝ) ≤ 4*Real.log (n:ℝ) := by
    have h1 : 2^lg ≤ n+2 := Nat.pow_log_le_self 2 (by omega)
    have h2 : (2:ℝ)^lg ≤ (n:ℝ)+2 := by exact_mod_cast h1
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at h3
    have h4 : Real.log ((n:ℝ)+2) ≤ 2*Real.log (n:ℝ) := by
      have h5 : (n:ℝ)+2 ≤ (n:ℝ)^2 := by nlinarith
      have h6 := Real.log_le_log (by linarith) h5
      rwa [Real.log_pow] at h6
    have := Real.log_two_gt_d9
    have hl0 : (0:ℝ) ≤ lg := Nat.cast_nonneg _
    nlinarith
  let H : ℝ := ((256*Q*lg^2 : ℕ):ℝ)
  have hHeq : H = 256*Q*(lg:ℝ)^2 := by dsimp only [H]; push_cast; ring
  have hHQ : (Q:ℝ) ≤ H := by
    have : (1:ℝ) ≤ lg := by exact_mod_cast hlg1
    have h2 : (1:ℝ) ≤ (lg:ℝ)^2 := one_le_pow₀ this
    have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) Q)
    rw [hHeq]; linarith
  have hHle : H ≤ Q*(n:ℝ)^(1/100:ℝ) := by
    have h1 : (lg:ℝ)^2 ≤ (4*Real.log (n:ℝ))^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hlg 2
    rw [hHeq]
    calc
      _ = Q*(256*(lg:ℝ)^2) := by ring
      _ ≤ Q*(256*(4*Real.log (n:ℝ))^2) := by gcongr
      _ ≤ _ := by gcongr
  have hH0 : 0 < H := by linarith
  have hrdef : r = H/(n:ℝ) := rfl
  have hr0 : 0 < r := by rw [hrdef]; positivity
  have hHX : H ≤ (n:ℝ)^(1/3+1/100:ℝ) := by
    rw [Real.rpow_add hx0]
    exact hHle.trans (mul_le_mul_of_nonneg_right hQle (hp _).le)
  have hsep : 2*((Q:ℝ)+1)*r < 1 := by
    rw [hrdef, mul_div_assoc', div_lt_one hx0]
    have h1 : 2*((Q:ℝ)+1) ≤ 4*(n:ℝ)^(1/3:ℝ) := by linarith
    calc
      _ ≤ 4*(n:ℝ)^(1/3:ℝ)*(n:ℝ)^(1/3+1/100:ℝ) := mul_le_mul h1 hHX hH0.le (by positivity)
      _ = 4*(n:ℝ)^(2/3+1/100:ℝ) := by rw [mul_assoc, ← Real.rpow_add hx0]; norm_num
      _ ≤ 4*(n:ℝ)^(3/4:ℝ) := by
        have := hmono (show (2/3+1/100:ℝ) ≤ 3/4 by norm_num)
        linarith
      _ < 100*(n:ℝ)^(3/4:ℝ) := by
        have := hp (3/4)
        linarith
      _ ≤ (n:ℝ)^(1/4:ℝ)*(n:ℝ)^(3/4:ℝ) := mul_le_mul_of_nonneg_right g5 (hp _).le
      _ = (n:ℝ) := by rw [← Real.rpow_add hx0]; norm_num
  have hr2 : r ≤ 1/2 := by nlinarith
  have h2Qn : 2*Q ≤ n := by
    have h1 : 2*(Q:ℝ) < (n:ℝ) := by
      have h2 : 2*(Q:ℝ) ≤ 2*(n:ℝ)^(3/4:ℝ) := by
        have := hmono (show (1/3:ℝ) ≤ 3/4 by norm_num)
        linarith
      have h3 : (n:ℝ)^(1/4:ℝ)*(n:ℝ)^(3/4:ℝ) = (n:ℝ) := by rw [← Real.rpow_add hx0]; norm_num
      have := hp (3/4)
      nlinarith
    exact_mod_cast h1.le
  have hr' : r ≤ (n:ℝ)^(1/3+1/100-1:ℝ) := by
    rw [hrdef, div_le_iff₀ hx0, ← Real.rpow_add_one hx0.ne']
    refine hHX.trans (hmono (by norm_num))

  let τ := (n:ℝ)^(1/500:ℝ)
  have hτ1 : 1 ≤ τ := Real.one_le_rpow hx1 (by norm_num)
  have hdiv (a : ℕ) (ha : a ≤ n) : (a.divisors.card:ℝ) ≤ τ := by
    rcases Nat.eq_zero_or_pos a with h | h
    · rw [h]; simp; linarith
    · have h1 := hCd a h
      have h2 : (a.divisors.card:ℝ)^1000 ≤ (n:ℝ)^2 := by
        calc
          _ ≤ Cd*a := h1
          _ ≤ (n:ℝ)*(n:ℝ) := mul_le_mul g1 (by exact_mod_cast ha) (Nat.cast_nonneg _) hx0.le
          _ = _ := by ring
      have h3 : τ^1000 = (n:ℝ)^2 := by
        dsimp only [τ]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_natCast]
        norm_num
      rw [← h3] at h2
      exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by linarith) (by norm_num)).mp h2

  let S := V n
  let G := fun t : ℝ => S t ^ 2 * ee (-(n:ℝ)*t)
  have hSc : Continuous S := hV n
  have hGc : Continuous G := (hSc.pow 2).mul (ee_cont.comp (continuous_const.mul continuous_id))
  have hGper (t : ℝ) : G (t+1) = G t := by
    dsimp only [G, S]
    rw [hPeriod n]
    congr 1
    rw [mul_add, ee_add, mul_one]
    have h1 := ee_int (-(n:ℤ))
    push_cast at h1
    rw [h1, mul_one]
  change ‖∫ t in (0:ℝ)..1, (wideW Q r).indicator G t‖ ≤ ε*n
  rw [wide_integral hGc hGper hQ1 hr0 hsep]
  let lam := (n:ℝ)^(1/40:ℝ)
  have hlam : 0 < lam := hp _
  have hlam1 : 1 ≤ lam := Real.one_le_rpow hx1 (by norm_num)
  let LL := 1 + Real.log (n:ℝ)
  have hLL1 : 1 ≤ LL := by
    have := Real.log_nonneg hx1
    dsimp only [LL]; linarith
  have hLL0 : 0 < LL := by linarith
  let E := fun q : ℕ => Ce * ((n:ℝ)^(87/100:ℝ)/q + (n:ℝ)^(61/100:ℝ))
  have hE0 (q : ℕ) : 0 ≤ E q := by dsimp only [E]; positivity
  have hK0 (q : ℕ) : 0 ≤ K n q := hKnonneg n q

  have hpiece (q : ℕ) (hq : 1 ≤ q) (hqQ : q ≤ Q) :
      ‖TA G q (Icc (-(r/q)) (r/q))‖ ≤ (‖cq q n‖ + q/lam) * (n * (K n q)^2) + (1+lam) * E q := by
    have hq0 : (0:ℝ) < q := by exact_mod_cast hq
    have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
    have hξ2 : r/q ≤ 1/2 := (div_le_self hr0.le hq1).trans hr2
    have he := hen n hnNe q hq hqQ
    have hqp := q_piece_gen S (P n q) hSc (hP n q) n q (A := Icc (-(r/q)) (r/q)) (ξ := r/q) (E := E q)
      (lam := lam) (subset_refl _) hlam (hE0 q) he
    have hTA : TA G q (Icc (-(r/q)) (r/q)) = ∑ h ∈ (Finset.range q).filter (fun h => h.Coprime q),
        ∫ b in Icc (-(r/q)) (r/q), S ((h:ℝ)/q + b)^2 * ee (-((n:ℝ)*((h:ℝ)/q + b))) := by
      unfold TA red
      apply Finset.sum_congr rfl
      intro h _
      congr 1
      ext b
      dsimp only [G]
      rw [neg_mul]
    rw [hTA]
    apply hqp.trans
    have hm := hMain n q (by omega) _ hξ2
    have hc0 : 0 ≤ ‖cq q n‖ + q/lam := by positivity
    have := mul_le_mul_of_nonneg_left hm hc0
    linarith
  have hsum : ‖∑ q ∈ Finset.Icc 1 Q, TA G q (Icc (-(r/q)) (r/q))‖ ≤
      ∑ q ∈ Finset.Icc 1 Q, ((‖cq q n‖ + q/lam) * (n * (K n q)^2) + (1+lam) * E q) := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro q hq
    obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp hq
    exact hpiece q hq1 hqQ
  apply hsum.trans
  have hlogQ1 : 1+Real.log ((Q:ℝ)+1) ≤ (n:ℝ)^(1/100:ℝ) := by
    refine le_trans ?_ g3
    have h3 : (Q:ℝ)+1 ≤ 2*(n:ℝ)+2 := by
      have : (2:ℝ)*Q ≤ (n:ℝ) := by exact_mod_cast h2Qn
      linarith
    have := Real.log_le_log (by positivity) h3
    linarith
  have hharm : ∑ q ∈ Finset.Icc 1 Q, (q:ℝ)⁻¹ ≤ (n:ℝ)^(1/100:ℝ) := (harm_Icc Q).trans hlogQ1

  have hK2 (q : ℕ) (hq : 1 ≤ q) (hqQ : q ≤ Q) : (K n q)^2 ≤ (n:ℝ)^(1/125:ℝ)/(q:ℝ)^2 := by
    have h1 := (hKq n hnNk q hq hqQ).1
    have h2 := pow_le_pow_left₀ (hK0 q) h1 2
    have h3 : ((n:ℝ)^(1/250:ℝ)/q)^2 = (n:ℝ)^(1/125:ℝ)/(q:ℝ)^2 := by
      rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
    rw [h3] at h2; exact h2
  have hterm1 (q : ℕ) (hq : 1 ≤ q) (hqQ : q ≤ Q) : ‖cq q n‖ * (n * (K n q)^2) ≤
      72*n/LL^8 * (‖cq q n‖/(q:ℝ)^2) + 2*(n:ℝ)^(13/20:ℝ) + (n:ℝ)^(958/1000:ℝ) * (‖cq q n‖/q) := by
    have hq0 : (0:ℝ) < q := by exact_mod_cast hq
    have hc0 : 0 ≤ ‖cq q n‖ := norm_nonneg _
    have hcq : ‖cq q n‖ ≤ q := cq_le q n
    by_cases hsmall : (q:ℝ) ≤ (n:ℝ)^(1/20:ℝ)
    · have h1 := (hKq n hnNk q hq hqQ).2 hsmall
      have h2 : (K n q)^2 ≤ 72/((q:ℝ)^2*LL^8) + 2*(n:ℝ)^(-(2/5):ℝ) := by
        have h3 := pow_le_pow_left₀ (hK0 q) h1 2
        have h4 : (6/(q*LL^4) + (n:ℝ)^(-(1/5):ℝ))^2 ≤ 2*(6/(q*LL^4))^2 + 2*((n:ℝ)^(-(1/5):ℝ))^2 := by
          nlinarith [sq_nonneg (6/(q*LL^4) - (n:ℝ)^(-(1/5):ℝ))]
        have h5 : (6/(q*LL^4))^2 = 36/((q:ℝ)^2*LL^8) := by
          rw [div_pow, mul_pow, ← pow_mul]; norm_num
        have h6 : ((n:ℝ)^(-(1/5):ℝ))^2 = (n:ℝ)^(-(2/5):ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
        rw [h5, h6] at h4
        have h7 : 2*(36/((q:ℝ)^2*LL^8)) = 72/((q:ℝ)^2*LL^8) := by ring
        linarith
      have h8 : ‖cq q n‖ * (n * (K n q)^2) ≤ ‖cq q n‖ * (n * (72/((q:ℝ)^2*LL^8) + 2*(n:ℝ)^(-(2/5):ℝ))) := by gcongr
      have h9 : ‖cq q n‖ * (n * (72/((q:ℝ)^2*LL^8) + 2*(n:ℝ)^(-(2/5):ℝ))) =
          72*n/LL^8 * (‖cq q n‖/(q:ℝ)^2) + 2*(‖cq q n‖*((n:ℝ)*(n:ℝ)^(-(2/5):ℝ))) := by
        field_simp
      have h10 : ‖cq q n‖*((n:ℝ)*(n:ℝ)^(-(2/5):ℝ)) ≤ (n:ℝ)^(13/20:ℝ) := by
        have e1 : (n:ℝ)*(n:ℝ)^(-(2/5):ℝ) = (n:ℝ)^(3/5:ℝ) := by
          rw [← Real.rpow_one_add' hx0.le (by norm_num)]; norm_num
        rw [e1]
        calc
          _ ≤ (n:ℝ)^(1/20:ℝ) * (n:ℝ)^(3/5:ℝ) := mul_le_mul_of_nonneg_right (hcq.trans hsmall) (hp _).le
          _ = _ := by rw [← Real.rpow_add hx0]; norm_num
      have h11 : 0 ≤ (n:ℝ)^(958/1000:ℝ) * (‖cq q n‖/q) := by positivity
      linarith
    · have hbig : (n:ℝ)^(1/20:ℝ) < q := not_le.mp hsmall
      have h2 := hK2 q hq hqQ
      have h3 : ‖cq q n‖ * (n * (K n q)^2) ≤ ‖cq q n‖ * (n * ((n:ℝ)^(1/125:ℝ)/(q:ℝ)^2)) := by gcongr
      have h4 : ‖cq q n‖ * (n * ((n:ℝ)^(1/125:ℝ)/(q:ℝ)^2)) = ((n:ℝ)*(n:ℝ)^(1/125:ℝ)/q) * (‖cq q n‖/q) := by
        field_simp
      have h5 : (n:ℝ)*(n:ℝ)^(1/125:ℝ)/q ≤ (n:ℝ)^(958/1000:ℝ) := by
        rw [div_le_iff₀ hq0]
        calc
          _ = (n:ℝ)^(1+1/125:ℝ) := by rw [Real.rpow_add hx0, Real.rpow_one]
          _ = (n:ℝ)^(958/1000:ℝ) * (n:ℝ)^(1/20:ℝ) := by rw [← Real.rpow_add hx0]; norm_num
          _ ≤ _ := mul_le_mul_of_nonneg_left hbig.le (hp _).le
      have h6 : 0 ≤ ‖cq q n‖/q := by positivity
      have h7 := mul_le_mul_of_nonneg_right h5 h6
      have h8 : 0 ≤ 72*n/LL^8 * (‖cq q n‖/(q:ℝ)^2) := by positivity
      have h9 : 0 ≤ 2*(n:ℝ)^(13/20:ℝ) := by positivity
      linarith
  have hsplit : ∑ q ∈ Finset.Icc 1 Q, ((‖cq q n‖ + q/lam) * (n * (K n q)^2) + (1+lam) * E q) ≤
      ∑ q ∈ Finset.Icc 1 Q, (72*n/LL^8 * (‖cq q n‖/(q:ℝ)^2) + 2*(n:ℝ)^(13/20:ℝ) + (n:ℝ)^(958/1000:ℝ) * (‖cq q n‖/q)
        + (n:ℝ)^(983/1000:ℝ) * (q:ℝ)⁻¹ + 2*lam*E q) := by
    apply Finset.sum_le_sum
    intro q hq
    obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp hq
    have hq0 : (0:ℝ) < q := by exact_mod_cast hq1
    have a1 := hterm1 q hq1 hqQ
    have a2 : q/lam * (n * (K n q)^2) ≤ (n:ℝ)^(983/1000:ℝ) * (q:ℝ)⁻¹ := by
      have h2 := hK2 q hq1 hqQ
      calc
        _ ≤ q/lam * (n * ((n:ℝ)^(1/125:ℝ)/(q:ℝ)^2)) := by gcongr
        _ = ((n:ℝ)*(n:ℝ)^(1/125:ℝ)/lam) * (q:ℝ)⁻¹ := by field_simp
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [div_le_iff₀ hlam]
          dsimp only [lam]
          rw [← Real.rpow_one_add' hx0.le (by norm_num), ← Real.rpow_add hx0]
          exact hmono (by norm_num)
    have a3 : (1+lam) * E q ≤ 2*lam*E q := by
      have := hE0 q
      nlinarith
    have e : (‖cq q n‖ + q/lam) * (n * (K n q)^2) = ‖cq q n‖ * (n * (K n q)^2) + q/lam * (n * (K n q)^2) := by ring
    rw [e]
    linarith
  apply hsplit.trans
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]

  have s1 : ∑ q ∈ Finset.Icc 1 Q, 72*n/LL^8 * (‖cq q n‖/(q:ℝ)^2) ≤ ε/2*n := by
    rw [← Finset.mul_sum]
    have h1 := cq_sum_sq hn0 Q
    have h2 : 72*(n:ℝ)/LL^8 * (∑ q ∈ Finset.Icc 1 Q, ‖cq q n‖/(q:ℝ)^2) ≤ 72*(n:ℝ)/LL^8 * (2*LL) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    apply h2.trans
    have h3 : 288 ≤ ε*LL := by
      have := (div_le_iff₀ hε).mp g6
      linarith
    have h4 : LL ≤ LL^7 := by
      calc LL = LL^1 := (pow_one _).symm
        _ ≤ LL^7 := pow_le_pow_right₀ hLL1 (by norm_num)
    have h5 : 72*(n:ℝ)/LL^8 * (2*LL) = 144*(n:ℝ)/LL^7 := by
      field_simp
      norm_num
    rw [h5, div_le_iff₀ (by positivity)]
    have h6 : 288 ≤ ε*LL^7 := h3.trans (mul_le_mul_of_nonneg_left h4 hε.le)
    nlinarith
  have s2 : ∑ q ∈ Finset.Icc 1 Q, 2*(n:ℝ)^(13/20:ℝ) ≤ 2*(n:ℝ)^(993/1000:ℝ) := by
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
    calc
      _ ≤ (n:ℝ)^(1/3:ℝ) * (2*(n:ℝ)^(13/20:ℝ)) := mul_le_mul_of_nonneg_right hQle (by positivity)
      _ = 2*((n:ℝ)^(1/3:ℝ) * (n:ℝ)^(13/20:ℝ)) := by ring
      _ ≤ _ := by
        rw [← Real.rpow_add hx0]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact hmono (by norm_num)
  have s3 : ∑ q ∈ Finset.Icc 1 Q, (n:ℝ)^(958/1000:ℝ) * (‖cq q n‖/q) ≤ (n:ℝ)^(993/1000:ℝ) := by
    rw [← Finset.mul_sum]
    have h1 : ∑ q ∈ Finset.Icc 1 Q, ‖cq q n‖/q ≤ τ*(n:ℝ)^(1/100:ℝ) := by
      apply (cq_sum hn0 Q).trans
      exact mul_le_mul (hdiv n le_rfl) hlogQ1
        (by have := Real.log_nonneg (show (1:ℝ) ≤ (Q:ℝ)+1 by linarith); linarith) (by linarith)
    calc
      _ ≤ (n:ℝ)^(958/1000:ℝ) * (τ*(n:ℝ)^(1/100:ℝ)) := mul_le_mul_of_nonneg_left h1 (hp _).le
      _ ≤ _ := by
        dsimp only [τ]
        rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
        exact hmono (by norm_num)
  have s4 : ∑ q ∈ Finset.Icc 1 Q, (n:ℝ)^(983/1000:ℝ) * (q:ℝ)⁻¹ ≤ (n:ℝ)^(993/1000:ℝ) := by
    rw [← Finset.mul_sum]
    calc
      _ ≤ (n:ℝ)^(983/1000:ℝ) * (n:ℝ)^(1/100:ℝ) := mul_le_mul_of_nonneg_left hharm (hp _).le
      _ = _ := by rw [← Real.rpow_add hx0]; norm_num
  have s5 : ∑ q ∈ Finset.Icc 1 Q, 2*lam*E q ≤ 4*Ce*(n:ℝ)^(993/1000:ℝ) := by
    have h1 : ∑ q ∈ Finset.Icc 1 Q, 2*lam*E q =
        2*lam*Ce*((n:ℝ)^(87/100:ℝ) * ∑ q ∈ Finset.Icc 1 Q, (q:ℝ)⁻¹) + 2*lam*Ce*(Q*(n:ℝ)^(61/100:ℝ)) := by
      have h2 : ∀ q ∈ Finset.Icc 1 Q, 2*lam*E q = 2*lam*Ce*(n:ℝ)^(87/100:ℝ)*(q:ℝ)⁻¹ + 2*lam*Ce*(n:ℝ)^(61/100:ℝ) := by
        intro q _
        dsimp only [E]
        rw [div_eq_mul_inv]; ring
      rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
        nsmul_eq_mul, Nat.add_sub_cancel]
      ring
    rw [h1]
    have t1 : 2*lam*Ce*((n:ℝ)^(87/100:ℝ) * ∑ q ∈ Finset.Icc 1 Q, (q:ℝ)⁻¹) ≤ 2*Ce*(n:ℝ)^(993/1000:ℝ) := by
      calc
        _ ≤ 2*lam*Ce*((n:ℝ)^(87/100:ℝ) * (n:ℝ)^(1/100:ℝ)) := by gcongr
        _ = 2*Ce*(lam*(n:ℝ)^(87/100:ℝ) * (n:ℝ)^(1/100:ℝ)) := by ring
        _ ≤ _ := by
          dsimp only [lam]
          rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact hmono (by norm_num)
    have t2 : 2*lam*Ce*(Q*(n:ℝ)^(61/100:ℝ)) ≤ 2*Ce*(n:ℝ)^(993/1000:ℝ) := by
      calc
        _ ≤ 2*lam*Ce*((n:ℝ)^(1/3:ℝ)*(n:ℝ)^(61/100:ℝ)) := by gcongr
        _ = 2*Ce*(lam*(n:ℝ)^(1/3:ℝ)*(n:ℝ)^(61/100:ℝ)) := by ring
        _ ≤ _ := by
          dsimp only [lam]
          rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact hmono (by norm_num)
    linarith
  have hfin : (4+4*Ce)*(n:ℝ)^(993/1000:ℝ) ≤ ε/2*(n:ℝ) := by
    have h1 : 8+8*Ce ≤ ε*(n:ℝ)^(7/1000:ℝ) := (div_le_iff₀ hε).mp g4 |>.trans_eq (mul_comm _ _)
    calc
      _ ≤ (ε/2*(n:ℝ)^(7/1000:ℝ))*(n:ℝ)^(993/1000:ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (hp _).le
        linarith
      _ = ε/2*((n:ℝ)^(7/1000:ℝ)*(n:ℝ)^(993/1000:ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add hx0]; norm_num
  have hp993 := hp (993/1000)
  nlinarith [mul_pos hCe hp993]

end
end B33WideAbstract

end

section

namespace B33CappedMixEnergy
open Finset Complex Real Set Filter MeasureTheory ArithmeticFunction HalfW T33
open B33CappedSetup B33CappedModel B33CappedBounds B33CappedMix B33CappedEnergy
open scoped Topology Interval ENNReal
noncomputable section

theorem normalized_three_sq (z : Fin 3 → ℂ) (hz : ∀ i,‖z i‖ ≤ 1) (a b c : ℂ) :
    ‖(z 0*a+z 1*b+z 2*c)/3‖^2 ≤ 3*(‖a‖^2+‖b‖^2+‖c‖^2) := by
  have hh := three_norm z hz a b c
  have hn : ‖(z 0*a+z 1*b+z 2*c)/3‖ ≤ ‖a‖+‖b‖+‖c‖ := by
    rw [norm_div,show ‖(3:ℂ)‖=(3:ℝ) by norm_num]
    exact (div_le_div_of_nonneg_right hh (by norm_num)).trans
      (div_le_self (by positivity) (by norm_num))
  have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
  nlinarith [sq_nonneg (‖a‖-‖b‖),sq_nonneg (‖b‖-‖c‖),sq_nonneg (‖a‖-‖c‖)]

theorem mix_error_sq (n ca cb : ℕ) (z : Fin 3 → ℂ) (hz : ∀ i,‖z i‖ ≤ 1)
    (q h : ℕ) (b : ℝ) :
    ‖mixWave n ca cb z ((h:ℝ)/q+b)-mixModel n ca cb z q b‖^2 ≤
      3*(‖ST (pU n) (pB2 n) (pB3 n) n ((h:ℝ)/q+b)-Pq n q b‖^2+
        ‖V n ca ((h:ℝ)/q+b)-P n ca q b‖^2+
        ‖V n cb ((h:ℝ)/q+b)-P n cb q b‖^2) := by
  have he : mixWave n ca cb z ((h:ℝ)/q+b)-mixModel n ca cb z q b=
      (z 0*(ST (pU n) (pB2 n) (pB3 n) n ((h:ℝ)/q+b)-Pq n q b)+
        z 1*(V n ca ((h:ℝ)/q+b)-P n ca q b)+
        z 2*(V n cb ((h:ℝ)/q+b)-P n cb q b))/3 := by
    unfold mixWave mixModel
    ring
  rw [he]
  exact normalized_three_sq z hz _ _ _

theorem energy_mix_le (n ca cb : ℕ) (z : Fin 3 → ℂ) (hz : ∀ i,‖z i‖ ≤ 1)
    (q : ℕ) (ξ : ℝ) :
    energy (mixWave n ca cb z) (mixModel n ca cb z q) q ξ ≤
      3*(energy (ST (pU n) (pB2 n) (pB3 n) n) (Pq n q) q ξ+
        energy (V n ca) (P n ca q) q ξ+energy (V n cb) (P n cb q) q ξ) := by
  have hc0 := errSum_cont (ST (pU n) (pB2 n) (pB3 n) n) (Pq n q)
    (ST_cont (pU n) (pB2 n) (pB3 n) n) (Pq_cont n q) q
  have hc1 := errSum_cont (V n ca) (P n ca q) (X_cont n (pU n) (pA0 n) (pB3 n) (Kcap n ca))
    (M_cont n (pU n) (pA0 n) (pB3 n) (Kcap n ca) q) q
  have hc2 := errSum_cont (V n cb) (P n cb q) (X_cont n (pU n) (pA0 n) (pB3 n) (Kcap n cb))
    (M_cont n (pU n) (pA0 n) (pB3 n) (Kcap n cb) q) q
  have hcm := errSum_cont (mixWave n ca cb z) (mixModel n ca cb z q)
    (mixWave_cont n ca cb z) (mixModel_cont n ca cb z q) q
  have hb (b : ℝ) : errSum (mixWave n ca cb z) (mixModel n ca cb z q) q b ≤
      3*(errSum (ST (pU n) (pB2 n) (pB3 n) n) (Pq n q) q b+
        errSum (V n ca) (P n ca q) q b+errSum (V n cb) (P n cb q) q b) := by
    unfold errSum
    calc
      _ ≤ ∑ h∈(range q).filter (fun h => h.Coprime q),
          3*(‖ST (pU n) (pB2 n) (pB3 n) n ((h:ℝ)/q+b)-Pq n q b‖^2+
            ‖V n ca ((h:ℝ)/q+b)-P n ca q b‖^2+
            ‖V n cb ((h:ℝ)/q+b)-P n cb q b‖^2) :=
        sum_le_sum (fun h hh => mix_error_sq n ca cb z hz q h b)
      _ = _ := by simp only [mul_add,sum_add_distrib,← mul_sum]
  unfold energy
  calc
    _ ≤ ∫ b in Icc (-ξ) ξ,3*(errSum (ST (pU n) (pB2 n) (pB3 n) n) (Pq n q) q b+
        errSum (V n ca) (P n ca q) q b+errSum (V n cb) (P n cb q) q b) := by
      exact integral_mono_ae hcm.integrableOn_Icc
        (continuous_const.mul ((hc0.add hc1).add hc2)).integrableOn_Icc
        (Eventually.of_forall hb)
    _ = _ := by
      have h01 : IntegrableOn (fun b : ℝ =>
          errSum (ST (pU n) (pB2 n) (pB3 n) n) (Pq n q) q b+
          errSum (V n ca) (P n ca q) q b) (Icc (-ξ) ξ) :=
        (hc0.add hc1).integrableOn_Icc
      rw [integral_const_mul,integral_add h01 hc2.integrableOn_Icc,
        integral_add hc0.integrableOn_Icc hc1.integrableOn_Icc]

theorem mix_energy (hGRH : GRHyp) (z : Fin 3 → ℂ) (hz : ∀ i,‖z i‖ ≤ 1) :
    ∃ C : ℝ,0 < C ∧ ∃ N : ℕ,∀ n : ℕ,N ≤ n → ∀ ca cb q : ℕ,1 ≤ q → q ≤ pB2 n →
      energyInf (mixWave n ca cb z) (mixModel n ca cb z q) q (pr n/q) ≤
        ENNReal.ofReal (C*((n:ℝ)^(87/100:ℝ)/q+(n:ℝ)^(61/100:ℝ))) := by
  obtain ⟨C,hC,NF,hF⟩ := energy_arc hGRH
  obtain ⟨NC,hCap⟩ := eventually_atTop.mp capped_energy
  refine ⟨3*C+12,by positivity,max NF NC,?_⟩
  intro n hn ca cb q hq hqQ
  have hf := hF n ((le_max_left _ _).trans hn) q hq hqQ
  have hca := hCap n ((le_max_right _ _).trans hn) ca q hq hqQ
  have hcb := hCap n ((le_max_right _ _).trans hn) cb q hq hqQ
  have hA0 : 0 ≤ (n:ℝ)^(87/100:ℝ)/q := by positivity
  have hB0 : 0 ≤ (n:ℝ)^(61/100:ℝ) := by positivity
  have hfR : energy (ST (pU n) (pB2 n) (pB3 n) n) (Pq n q) q (pr n/q) ≤
      C*((n:ℝ)^(87/100:ℝ)/q+(n:ℝ)^(61/100:ℝ)) :=
    (energy_bound_iff _ _ (ST_cont _ _ _ n) (Pq_cont n q) q (pr n/q) _ (by positivity)).1 hf
  have hcaR : energy (V n ca) (P n ca q) q (pr n/q) ≤ 2*(n:ℝ)^(61/100:ℝ) :=
    (energy_bound_iff _ _ (X_cont n (pU n) (pA0 n) (pB3 n) (Kcap n ca))
      (M_cont n (pU n) (pA0 n) (pB3 n) (Kcap n ca) q) q (pr n/q) _ (by positivity)).1 hca
  have hcbR : energy (V n cb) (P n cb q) q (pr n/q) ≤ 2*(n:ℝ)^(61/100:ℝ) :=
    (energy_bound_iff _ _ (X_cont n (pU n) (pA0 n) (pB3 n) (Kcap n cb))
      (M_cont n (pU n) (pA0 n) (pB3 n) (Kcap n cb) q) q (pr n/q) _ (by positivity)).1 hcb
  apply (energy_bound_iff _ _ (mixWave_cont n ca cb z) (mixModel_cont n ca cb z q)
    q (pr n/q) _ (by positivity)).2
  calc
    _ ≤ 3*(energy (ST (pU n) (pB2 n) (pB3 n) n) (Pq n q) q (pr n/q)+
        energy (V n ca) (P n ca q) q (pr n/q)+energy (V n cb) (P n cb q) q (pr n/q)) :=
      energy_mix_le n ca cb z hz q (pr n/q)
    _ ≤ _ := by nlinarith

theorem mix_wide_small (hGRH : GRHyp) (hRH : RiemannHypothesis)
    (ca cb : ℕ → ℕ) (z : Fin 3 → ℂ) (hz : ∀ i,‖z i‖ ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ,∀ n : ℕ,N ≤ n →
      ‖∫ t in (0:ℝ)..1,(wideW (pB2 n) (pr n)).indicator
        (fun t => mixWave n (ca n) (cb n) z t^2*ee (-(n:ℝ)*t)) t‖ ≤ ε*n := by
  refine B33WideAbstract.wide_small_generic
    (fun n => mixWave n (ca n) (cb n) z)
    (fun n q => mixModel n (ca n) (cb n) z q)
    (fun n q => mixAmp n (ca n) (cb n) q)
    (fun n => mixWave_cont n (ca n) (cb n) z)
    (fun n t => mixWave_period n (ca n) (cb n) z t)
    (fun n q => mixModel_cont n (ca n) (cb n) z q)
    (fun n q => mixAmp_nonneg n (ca n) (cb n) q) ?_ ?_
    (fun n q hn ξ hξ => mixMain_L2 n (ca n) (cb n) z hz q hξ) ε hε
  · obtain ⟨C,hC,N,hE⟩ := mix_energy hGRH z hz
    exact ⟨C,hC,N,fun n hn q hq hqQ => hE n hn (ca n) (cb n) q hq hqQ⟩
  · obtain ⟨N,hK⟩ := eventually_atTop.mp (mix_bounds hGRH hRH)
    exact ⟨N,fun n hn q hq hqQ => hK n hn (ca n) (cb n) q hq hqQ⟩

end
end B33CappedMixEnergy

end
