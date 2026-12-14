import Mathlib

open Complex Real Finset
noncomputable section
namespace SpRamp

def E (h : ℤ) (t : ℝ) := Complex.exp (2*(π:ℂ)*I*h*t)
def W (d t : ℝ) (h : ℤ) :=
  E h (-t)*(1-E h (-d))/((2*(π:ℂ))^2*d)*(1/(h:ℂ)^2)
lemma addE (h : ℤ) (a b : ℝ) : E h (a+b)=E h a*E h b := by
  simp [E,mul_add,Complex.exp_add]
lemma period (h : ℤ) (a : ℝ) : E h (a+1)=E h a := by
  rw [addE,show E h 1=1 by unfold E;rw [ofReal_one,mul_one,mul_comm _ (h:ℂ),exp_int_mul_two_pi_mul_I],mul_one]

lemma basis {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    HasSum (fun h : ℤ => 1/(h:ℂ)^2 * E h x)
      ((2*(π:ℂ))^2/2 * ((x:ℂ)^2-x+6⁻¹)) := by
  have g := hasSum_one_div_pow_mul_fourier_mul_bernoulliFun (k:=2) le_rfl hx
  simp only [fourier_coe_apply,ofReal_one,div_one,bernoulliFun_two] at g
  convert g using 1
  · rfl
  norm_num [Nat.factorial,mul_pow,I_sq]

lemma ramp {x t y d : ℝ} (hd : 0<d) (hy : d≤y) (hy' : y≤1)
    (he : ∀ h : ℤ, E h y=E h (x-t)) :
    HasSum (fun h : ℤ => W d t h * E h x) ((y:ℂ)-(1+d)/2) := by
  have g := ((basis (x:=y) ⟨hd.le.trans hy,hy'⟩).sub
    (basis (x:=y-d) ⟨by linarith,by linarith⟩)).mul_left (((2*(π:ℂ))^2*d)⁻¹)
  convert g using 1
  · funext h
    have hh : E h (y-d) = E h x * E h (-t) * E h (-d) := by
      rw [sub_eq_add_neg,addE,he,sub_eq_add_neg,addE]
    rw [hh,he,sub_eq_add_neg x t,addE,W]
    ring
  push_cast
  have hp : (π:ℂ)≠0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hz : (d:ℂ)≠0 := ofReal_ne_zero.mpr hd.ne'
  field_simp
  ring

lemma e_norm (h : ℤ) (x : ℝ) : ‖E h x‖=1 := by
  convert Complex.norm_exp_ofReal_mul_I (2*π*h*x) using 2
  unfold E
  push_cast
  congr 1
  ring

lemma natabs (h : ℤ) : |(h:ℝ)| = h.natAbs := by
  cases h <;> simp
  rw [abs_of_nonpos (by exact add_nonpos (by norm_num) (neg_nonpos.mpr (Nat.cast_nonneg _)))]
  ring

lemma envelope {X : ℝ} (hx : 1≤X) (t : ℝ) (h : ℤ) (hh : h≠0) :
    ‖W (1/X) t h‖ ≤ min 1 (min (1/(h.natAbs:ℝ)) (X/(h.natAbs:ℝ)^2)) := by
  have hp := Real.pi_pos
  have hl : (1:ℝ)≤h.natAbs := by exact_mod_cast (Int.natAbs_pos.mpr hh)
  have hn : (0:ℝ)<h.natAbs := by linarith
  have h1 : ‖1-E h (-(1/X))‖ ≤ 2*π*h.natAbs*(1/X) := by
    rw [norm_sub_rev]
    have g := Real.norm_exp_I_mul_ofReal_sub_one_le (x:=2*π*h*(-(1/X)))
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_neg,natabs,abs_of_pos (by positivity : 0<2*π),
      abs_of_pos (by positivity : 0<1/X)] at g
    convert g using 2
    unfold E
    push_cast
    congr 2
    ring
  have h2 : ‖1-E h (-(1/X))‖ ≤ 2 := by
    apply (norm_sub_le _ _).trans
    rw [norm_one,e_norm]
    norm_num
  rw [W,norm_mul,norm_div,norm_mul,e_norm,one_mul,norm_mul,norm_pow,norm_mul,Complex.norm_ofNat,
    norm_real,Real.norm_eq_abs,abs_of_pos hp,norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity : 0<1/X),norm_div,norm_one,norm_pow,Complex.norm_intCast,natabs]
  have k : 1≤2*π := by linarith [Real.pi_gt_three]
  have k' : 2≤(2*π)^2 := by nlinarith [Real.pi_gt_three]
  have k1 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1
    (by positivity : 0≤(2*π)^2*(1/X))) (show 0≤1/(h.natAbs:ℝ)^2 by positivity)
  have k2 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h2
    (by positivity : 0≤(2*π)^2*(1/X))) (show 0≤1/(h.natAbs:ℝ)^2 by positivity)
  have ha : 2*π*h.natAbs*(1/X)/((2*π)^2*(1/X))*(1/(h.natAbs:ℝ)^2) ≤ 1/h.natAbs := by
    field_simp
    linarith
  refine le_min ((k1.trans ha).trans ((div_le_one hn).mpr hl)) (le_min (k1.trans ha) (k2.trans ?_))
  field_simp
  linarith

end SpRamp

end

open Complex Finset
noncomputable section
namespace SpRamp
variable {n i j : ℕ} {X A : ℝ} {t : ℕ → ℝ} {a : ℕ → ℂ}

def jump (n : ℕ) (a : ℕ → ℂ) (j : ℕ) := a ((j+1) % n)-a j
def wave (n : ℕ) (X : ℝ) (t : ℕ → ℝ) (a : ℕ → ℂ) (h : ℤ) :=
  ∑ j ∈ range n, jump n a j * W (1/X) (t j) h
def center (n : ℕ) (t : ℕ → ℝ) (a : ℕ → ℂ) :=
  a 0 - ∑ j ∈ range n, jump n a j * t j
def val (n : ℕ) (X : ℝ) (t : ℕ → ℝ) (a : ℕ → ℂ) (h : ℤ) :=
  (if h=0 then center n t a else 0)-wave n X t a h

lemma jumps (_hn : 0<n) (hi : i≤n) (a : ℕ → ℂ) :
    ∑ j ∈ range i, jump n a j = a (i % n)-a 0 := by
  have h := sum_range_sub (fun j => a (j % n)) i
  rw [Nat.zero_mod] at h
  rw [←h]
  refine sum_congr rfl fun j hj => ?_
  rw [jump,Nat.mod_eq_of_lt ((mem_range.mp hj).trans_le hi)]

lemma synth (hx : 1≤X)
    (hg : ∀ i j, i < j → j < n → 1 ≤ X*(t j-t i) ∧ 1 ≤ X*(1-(t j-t i)))
    (hi : i<n) (hj : j<n) :
    HasSum (fun h : ℤ => W (1/X) (t j) h * E h (t i))
      ((t i:ℂ)+1-(1+((1/X:ℝ):ℂ))/2-t j-(if j < i then 1 else 0)) := by
  have hd : 0<1/X := by positivity
  have hd' : 1/X≤1 := (div_le_one (by positivity)).mpr hx
  have h (k l : ℕ) (hk : k<l) (hl : l<n) :
      1/X ≤ t l-t k ∧ 1/X ≤ 1-(t l-t k) := by
    rw [div_le_iff₀' (by positivity : 0<X),div_le_iff₀' (by positivity : 0<X)]
    exact hg k l hk hl
  by_cases he : j < i
  · obtain ⟨h1,h2⟩ := h j i he hi
    convert ramp (x:=t i) (t:=t j) hd h1 (by linarith) (fun _ => rfl) using 1
    rw [ite_eq_left he]
    push_cast
    ring
  have hl : 1/X≤t i-t j+1 ∧ t i-t j+1≤1 := by
    rcases lt_or_eq_of_le (le_of_not_gt he) with hl|hl
    · obtain ⟨h1,h2⟩ := h i j hl hj
      constructor <;> linarith
    subst j
    rw [sub_self,zero_add]; exact ⟨hd',le_rfl⟩
  convert ramp (x:=t i) (t:=t j) hd hl.1 hl.2 (fun h => period h _) using 1
  rw [ite_eq_right he]
  push_cast
  ring

lemma restore (hn : 0<n) (hx : 1≤X)
    (hg : ∀ i j, i < j → j < n → 1 ≤ X*(t j-t i) ∧ 1 ≤ X*(1-(t j-t i)))
    (a : ℕ → ℂ) (hi : i<n) :
    HasSum (fun h : ℤ => val n X t a h * E h (t i)) (a i) := by
  let z := (t i:ℂ)+1-(1+((1/X:ℝ):ℂ))/2
  have hW : HasSum (fun h : ℤ => wave n X t a h * E h (t i))
      (∑ j ∈ range n, jump n a j * (z-t j-(if j < i then 1 else 0))) := by
    simp only [wave,sum_mul,mul_assoc]
    exact hasSum_sum fun j hj => (synth hx hg hi (mem_range.mp hj)).mul_left _
  have hc : HasSum (fun h : ℤ => (if h=0 then center n t a else 0)*E h (t i))
      (center n t a) := by
    convert hasSum_ite_eq (0:ℤ) (center n t a) using 1
    funext h
    by_cases hh : h=0 <;> simp [hh,E]
  convert hc.sub hW using 1
  · funext h
    simp [val,sub_mul]
  have hz := jumps hn le_rfl a
  rw [Nat.mod_self,sub_self] at hz
  have hs : (range n).filter (fun j => j < i) = range i := by
    ext j
    simp
    omega
  simp_rw [mul_sub,sum_sub_distrib,←sum_mul,hz,zero_mul,mul_ite,mul_one,mul_zero]
  rw [←sum_filter,hs,jumps hn hi.le,Nat.mod_eq_of_lt hi,center]
  ring

lemma envelope_all (hn : 0<n) (hx : 1≤X)
    (ht : ∀ i<n, 0≤t i ∧ t i<1 ∧ ‖a i‖≤A)
    (hb : (∑ i ∈ range n, ‖jump n a i‖)≤A) :
    ‖val n X t a 0‖ ≤ 2*A ∧
    ∀ h : ℤ, h ≠ 0 → ‖val n X t a h‖ ≤ A*min 1 (min (1/((h.natAbs : ℝ))) (X/((h.natAbs : ℝ)^2))) := by
  constructor
  · simp [val,wave,W,center]
    apply (norm_sub_le _ _).trans
    have h : ‖∑ j ∈ range n, jump n a j * t j‖≤ A := by
      apply (norm_sum_le _ _).trans
      apply le_trans _ hb
      refine sum_le_sum fun i hi => ?_
      have ht' := ht i (mem_range.mp hi)
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht'.1]
      exact mul_le_of_le_one_right (norm_nonneg _) ht'.2.1.le
    linarith only [h,(ht 0 hn).2.2]
  intro h hh
  rw [val,ite_eq_right hh,zero_sub,norm_neg,wave]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hb (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (envelope hx _ _ hh) (norm_nonneg _)

end SpRamp

end

open Real Finset
noncomputable section
namespace SpRamp
def rem (X : ℝ) (k : ℕ) := X / max X ((k:ℝ)+1)
def price (X : ℝ) (k : ℕ) := min 1 (min (1/((k:ℝ)+1)) (X/((k:ℝ)+1)^2))

lemma dec {X : ℝ} (hx : 1≤X) (k : ℕ) :
    price X k ≤ (if k<⌊X⌋₊ then 1/((k:ℝ)+1) else 0) + 2*(rem X k-rem X (k+1)) := by
  unfold price rem
  push_cast
  by_cases h : k<⌊X⌋₊
  · rw [ite_eq_left h]
    apply le_add_of_le_of_nonneg ((min_le_right _ _).trans (min_le_left _ _))
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (div_le_div_of_nonneg_left
      (by positivity) (by positivity) (max_le_max le_rfl (by linarith))))
  have h1 : X ≤ (k:ℝ)+1 := by
    have ht : (⌊X⌋₊:ℝ) ≤ k := Nat.cast_le.mpr (le_of_not_gt h)
    linarith only [ht,Nat.lt_floor_add_one X]
  rw [ite_eq_right h,zero_add,max_eq_right h1,max_eq_right (by linarith)]
  apply le_trans ((min_le_right _ _).trans (min_le_right _ _))
  field_simp
  nlinarith [Nat.cast_nonneg (α:=ℝ) k]

lemma prefix_price {X : ℝ} (hx : 1≤X) (n : ℕ) :
    (∑ k ∈ range n, price X k) ≤ 3+Real.log X := by
  apply (sum_le_sum (s:=range n) (fun k _ => dec hx k)).trans
  rw [sum_add_distrib,←mul_sum] 
  have h1 : (∑ k ∈ range n, if k<⌊X⌋₊ then 1/((k:ℝ)+1) else 0) ≤ 1+Real.log X := by
    rw [←sum_filter]
    apply le_trans (b:=∑ k ∈ range ⌊X⌋₊, 1/((k:ℝ)+1))
    · exact sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.mpr (mem_filter.mp hi).2)
        (fun _ _ _ => by positivity)
    have he : (∑ k ∈ range ⌊X⌋₊, 1/((k:ℝ)+1)) = (harmonic ⌊X⌋₊:ℝ) := by
      unfold harmonic
      push_cast
      simp [one_div]
    rw [he]
    exact (harmonic_le_one_add_log _).trans (add_le_add_right
      (log_le_log (Nat.cast_pos.mpr (Nat.floor_pos.mpr hx))
        (Nat.floor_le (by positivity))) _)
  have h2 : (∑ k ∈ range n, (rem X k-rem X (k+1))) ≤ 1 := by
    rw [sum_range_sub',show rem X 0 = 1 by simp [rem,max_eq_left hx,(one_pos.trans_le hx).ne']]
    exact sub_le_self _ (by unfold rem;positivity)
  linarith only [h1,h2]
end SpRamp

end

open Real Finset
noncomputable section
namespace SpRamp

lemma total_price {X A : ℝ} (hx : 1≤X) (ha : 0≤A) (c : ℤ → ℂ)
    (hs : Summable (fun h => ‖c h‖))
    (h0 : ‖c 0‖≤2*A)
    (ht : ∀ h : ℤ, h ≠ 0 → ‖c h‖ ≤ A*min 1 (min (1/((h.natAbs : ℝ))) (X/((h.natAbs : ℝ)^2)))) :
    (∑' h : ℤ, ‖c h‖) ≤ 8*A*(1+Real.log X) := by
  have hb (k : ℕ) : ‖c ((k+1:ℕ):ℤ)‖ + ‖c (-((k+1:ℕ):ℤ))‖ ≤ 2*A*price X k := by
    have ht' (h : ℤ) (hh : h.natAbs=k+1) : ‖c h‖ ≤ A*price X k := by
      have hv : h ≠ 0 := Int.natAbs_pos.mp (by omega)
      simpa only [hh,Nat.cast_add,Nat.cast_one,price] using ht h hv
    rw [two_mul,add_mul]
    exact add_le_add (ht' _ (Int.natAbs_natCast _)) (ht' _ (by simp only [Int.natAbs_neg,Int.natAbs_natCast]))
  have hs' := (hasSum_nat_add_iff' 1).mpr hs.hasSum.nat_add_neg
  have hr := hs'.summable.tsum_le_of_sum_range_le (c:=2*A*(3+Real.log X)) (fun n => by
    apply (sum_le_sum (s:=range n) (fun k _ => hb k)).trans
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left (prefix_price hx n) (by positivity))
  rw [hs'.tsum_eq,sum_range_one,Int.ofNat_zero,neg_zero] at hr
  linarith only [hr,h0,mul_nonneg ha (log_nonneg hx)]
end SpRamp
end
open SpRamp
theorem Conjectures.Goldbach.FixedEvenPeriodicSamplePreservingFourierEnvelope : (by
  classical
  exact ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (X A : ℝ) (t : ℕ → ℝ) (a : ℕ → ℂ),
    0 < n → 1 ≤ X → 0 ≤ A →
    (∀ i < n, 0 ≤ t i ∧ t i < 1 ∧ ‖a i‖ ≤ A) →
    (∀ i j, i < j → j < n →
      1 ≤ X*(t j-t i) ∧ 1 ≤ X*(1-(t j-t i))) →
    (∑ i ∈ Finset.range n, ‖a ((i+1) % n)-a i‖) ≤ A →
    ∃ c : ℤ → ℂ,
      Summable (fun h : ℤ => ‖c h‖) ∧
      (∀ i < n, a i = ∑' h : ℤ, c h *
        Complex.exp (2*(Real.pi : ℂ)*Complex.I*(h : ℂ)*(t i : ℂ))) ∧
      ‖c 0‖ ≤ C*A ∧
      (∀ h : ℤ, h ≠ 0 →
        ‖c h‖ ≤ C*A*min 1 (min (1/((h.natAbs : ℝ))) (X/((h.natAbs : ℝ)^2)))) ∧
      (∑' h : ℤ, ‖c h‖) ≤ C*A*(1+Real.log X)) := by
  refine ⟨8,by norm_num,?_⟩
  intro n X A t a hn hx ha ht hg hb
  have hs : Summable (fun h => ‖val n X t a h‖) := by
    simpa only [norm_mul,e_norm,mul_one] using (restore hn hx hg a (i:=0) hn).summable.norm
  obtain ⟨h0,h1⟩ := envelope_all hn hx ht hb
  refine ⟨val n X t a,hs,fun i hi => (restore hn hx hg a hi).tsum_eq.symm,
    h0.trans (by linarith),?_, total_price hx ha _ hs h0 h1⟩
  intro h hh
  exact (h1 h hh).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

