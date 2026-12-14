import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.ProjRays
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.ProjDelta

/- OriginFactor -/
section SourceOriginFactor

namespace WangSieve.Origin
open Finset RPoint
open scoped Classical ArithmeticFunction.Moebius ComplexConjugate
noncomputable section

def first (a b t : ℕ) := a ∣ t ∧ b.Coprime t
def second (b s : ℕ) := b ∣ s

lemma factor {t s K : ℕ} (ht : 0 < t) (hs : 0 < s) (htK : t ≤ K) (hsK : s ≤ K)
    (G : ℕ → ℝ) :
    (∑ e ∈ (t.lcm s).divisors, (μ e:ℝ)*G e) =
      ∑ a ∈ Icc 1 K, ∑ b ∈ Icc 1 K, if first a b t ∧ second b s then
        (μ (a*b):ℝ)*G (a*b) else 0 := by
  let E := ((Icc 1 K) ×ˢ (Icc 1 K)).filter
    (fun v : ℕ × ℕ => first v.1 v.2 t ∧ second v.2 s)
  let π := fun v : ℕ × ℕ => v.1*v.2
  have recov (v : ℕ × ℕ) (hv : v ∈ E) : (π v).gcd t = v.1 := by
    obtain ⟨_,⟨ha,hb⟩,_⟩ := mem_filter.mp hv
    rw [show π v = v.2*v.1 from mul_comm _ _,hb.gcd_mul_left_cancel,Nat.gcd_eq_left ha]
  have he : ∑ v ∈ E, (μ (π v):ℝ)*G (π v) = ∑ e ∈ (t.lcm s).divisors, (μ e:ℝ)*G e := by
    refine sum_of_injOn π ?_ ?_ ?_ (fun _ _ => rfl)
    · intro v hv w hw heq
      have hf := (recov v hv).symm.trans ((congrArg (fun n => Nat.gcd n t) heq).trans (recov w hw))
      have hpos : 0 < v.1 :=
        (mem_Icc.mp (mem_product.mp (mem_filter.mp hv).1).1).1
      refine Prod.ext hf (Nat.eq_of_mul_eq_mul_left hpos ?_)
      exact heq.trans (congrArg (· * w.2) hf.symm)
    · intro v hv
      obtain ⟨_,⟨ha,hb⟩,hs'⟩ := mem_filter.mp hv
      exact Nat.mem_divisors.mpr ⟨(Nat.Coprime.of_dvd_left ha hb.symm).mul_dvd_of_dvd_of_dvd
        (dvd_trans ha (Nat.dvd_lcm_left t s)) (dvd_trans hs' (Nat.dvd_lcm_right t s)),
        (Nat.lcm_pos ht hs).ne'⟩
    intro e he hn
    by_cases h : Squarefree e
    · let a := e.gcd t
      let b := e/a
      have ha : a ∣ t := Nat.gcd_dvd_right _ _
      have hd : a ∣ e := Nat.gcd_dvd_left _ _
      have hab : a*b = e := Nat.mul_div_cancel' hd
      have hc : b.Coprime t := Nat.coprime_div_gcd_of_squarefree h
      have hb : b ∣ s := hc.dvd_of_dvd_mul_left (dvd_trans
        (Nat.div_dvd_of_dvd hd) (dvd_trans (Nat.mem_divisors.mp he).1 (Nat.lcm_dvd_mul t s)))
      exact False.elim (hn ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos ha ht,(Nat.le_of_dvd ht ha).trans htK⟩,
         mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hb hs,(Nat.le_of_dvd hs hb).trans hsK⟩⟩,
         ⟨ha,hc⟩,hb⟩,hab⟩)
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h,Int.cast_zero,zero_mul]
  rw [← he]
  unfold E
  rw [sum_filter,sum_product]

end
end WangSieve.Origin

end SourceOriginFactor

/- OriginScale -/
section SourceOriginScale

namespace WangSieve.Origin
open Finset RPoint
noncomputable section

lemma size_pos {β T A : ℝ} (hA : 0 < A) : 0 < ampSize β T A := by
  unfold ampSize
  have : 0 < max 1 (T^4/A) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  positivity

set_option maxHeartbeats 600000 in
lemma mass_scale {β T A V a m : ℝ}
    (ht : 1 ≤ T) (ha : 4*T^2 ≤ A) (hv : 0 < V) (hv' : V ≤ 4*T^2)
    (hβ : 1 ≤ β) (hβ' : β ≤ 2) (h₁ : 1 ≤ a) (h₂ : a ≤ 2*T)
    (hm : 0 ≤ m) (hm' : m ≤ 1) (hmv : m*a*V ≤ A) :
    a*m*(a*((2*T/a)^2 + (max a (8*V^2/A)/a)^β)) ≤ 4110 * ampSize β T A := by
  have ha0 : 0 < A := by nlinarith
  have ha1 := zero_lt_one.trans_le h₁
  let Z := max 1 (T^4/A)
  have hz : 1 ≤ Z := le_max_left _ _
  have hz0 := zero_lt_one.trans_le hz
  have hβ0 := sub_nonneg.mpr hβ
  have hz1 := Real.one_le_rpow hz hβ0
  let U := max a (8*V^2/A)
  have hu : a ≤ U := le_max_left _ _
  have hu0 := ha1.trans_le hu
  have hus : U/a ≤ 128*Z := by
    rw [div_le_iff₀ ha1]
    apply max_le
    · exact le_mul_of_one_le_left ha1.le (by linarith)
    · have h₃ : 8*V^2/A ≤ 128*(T^4/A) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by nlinarith [pow_le_pow_left₀ hv.le hv' 2]) ha0.le
      exact h₃.trans ((mul_le_mul_of_nonneg_left (le_max_right 1 _) (by norm_num : (0:ℝ) ≤ 128)).trans
        (le_mul_of_one_le_right (by positivity) h₁))
  have hpow : (U/a)^β ≤ U/a * (128*Z^(β-1)) := by
    calc
      _ = (U/a) * (U/a)^(β-1) := by
        rw [Real.rpow_sub_one (by positivity : U/a ≠ 0)]
        field_simp
      _ ≤ (U/a) * (128*Z)^(β-1) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hus hβ0) (by positivity)
      _ ≤ _ := by
        rw [Real.mul_rpow (by norm_num) hz0.le]
        have h : (128:ℝ)^(β-1) ≤ 128 := by
          exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 128)
            (by linarith : β-1 ≤ 1)).trans_eq (Real.rpow_one _)
        gcongr
  have hbound : a*m*U ≤ 32*T^2 := by
    unfold U
    rcases max_choice a (8*V^2/A) with h|h
    · rw [h]
      have he := mul_le_mul_of_nonneg_left hm' (sq_nonneg a)
      nlinarith [pow_le_pow_left₀ ha1.le h₂ 2]
    · rw [h,← mul_div_assoc,div_le_iff₀ ha0]
      have he := mul_le_mul_of_nonneg_right hmv hv.le
      have he' := mul_le_mul_of_nonneg_right hv' ha0.le
      linarith only [he,he']
  calc
    _ ≤ a*m*(a*((2*T/a)^2 + U/a * (128*Z^(β-1)))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hpow) ha1.le
    _ = 4*T^2*m + a*m*U*(128*Z^(β-1)) := by field_simp; ring
    _ ≤ 4*T^2*1 + 32*T^2*(128*Z^(β-1)) := by gcongr
    _ ≤ _ := by
      change _ ≤ 4110*(A+T^2*Z^(β-1))
      nlinarith only [ha0,ha,mul_le_mul_of_nonneg_left hz1 (sq_nonneg T)]

end
end WangSieve.Origin

end SourceOriginScale

/- OriginFrame -/
section SourceOriginFrame

namespace WangSieve.Origin
open Finset RPoint
noncomputable section

structure Frame (β δ C D T A : ℝ) : Prop where
  beta : 1 ≤ β
  beta' : β ≤ 2
  delta : 0 < δ
  pc : 0 < C
  pd : 1 ≤ D
  time : 1 ≤ T
  area : 4*T^2 ≤ A
  tau : ∀ n : ℕ, 0 < n → (n.divisors.card:ℝ) ≤ D*(n:ℝ)^δ
  firstExp : ∀ Q N : ℝ, 1 ≤ Q → 1 ≤ N →
    Delta Q N (C * (Q*N)^δ * (Q^2 + N^β))

def budget (β δ C D T A : ℝ) := 4110*C*D*(T*A)^(5*δ)*ampSize β T A
def divMass (I : Finset ℕ) (F : Family) (e : ℕ) :=
  ∑ t ∈ I.filter (e ∣ ·), rowEnergy t (F t)
def sqMass (J : Finset ℕ) (F : Family) (S : Finset ZPoint) := ∑ u ∈ S, ‖acts J F u‖^2

variable {β δ C D T A : ℝ}

lemma Frame.pa (h : Frame β δ C D T A) : 4 ≤ A := by nlinarith [h.time,h.area]
lemma Frame.pt (h : Frame β δ C D T A) : 0 < T := zero_lt_one.trans_le h.time
lemma Frame.px (h : Frame β δ C D T A) : 4 ≤ T*A :=
  h.pa.trans (le_mul_of_one_le_left (by linarith [h.pa]) h.time)

lemma Frame.txa (h : Frame β δ C D T A) : 2*T ≤ T*A := by
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith [h.pa]) h.pt.le

lemma Frame.pbudget (h : Frame β δ C D T A) : 0 < budget β δ C D T A := by
  have hp : 0 < A := by linarith [h.pa]
  exact mul_pos (by have := h.pt; have := h.pc; have := h.pd; positivity) (size_pos hp)

lemma divMass_pos (I : Finset ℕ) (F : Family) (e : ℕ) : 0 ≤ divMass I F e :=
  sum_nonneg fun _ _ => rowEnergy_nonneg _ _

lemma Frame.product (h : Frame β δ C D T A) {a V : ℝ}
    (h₁ : 1 ≤ a) (h₂ : a ≤ 2*T) (hv : 0 < V) (hv' : V ≤ 4*T^2) :
    2*T/a * (max a (8*V^2/A)/a) ≤ (T*A)^4 := by
  have hp : 0 < A := by linarith [h.pa]
  have hx : 0 < T*A := by linarith [h.px]
  have hn : max a (8*V^2/A) ≤ 8*(T*A) := by
    apply max_le
    · linarith [h.txa]
    · have hh : V^2/A ≤ A := (div_le_iff₀ hp).mpr
        (by nlinarith [pow_le_pow_left₀ hv.le (hv'.trans h.area) 2])
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hh.trans (le_mul_of_one_le_left hp.le h.time)) (by norm_num)
  have hh : 8 ≤ (T*A)^2 := by nlinarith [h.px]
  calc
    _ ≤ T*A * (8*(T*A)) := mul_le_mul
      ((div_le_self (by have := h.pt; positivity) h₁).trans h.txa)
      ((div_le_self (by positivity) h₁).trans hn) (by positivity) hx.le
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (T*A))]

lemma Frame.psi_bound (h : Frame β δ C D T A) {e : ℕ}
    (he : 1 ≤ e) (he' : (e:ℝ) ≤ 2*T) :
    psi e ≤ (e:ℝ)*(D*(T*A)^δ) := by
  have : NeZero e := ⟨Nat.ne_of_gt he⟩
  refine (psi_le_tau e).trans (mul_le_mul_of_nonneg_left ((h.tau e he).trans ?_) (Nat.cast_nonneg _))
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (he'.trans h.txa) h.delta.le) (by linarith [h.pd])

end
end WangSieve.Origin

end SourceOriginFrame

/- OriginSide -/
section SourceOriginSide

namespace WangSieve.Origin
open Finset RPoint
noncomputable section

variable {β δ C D T A V m : ℝ} {I J : Finset ℕ} {F : Family} {S : Finset ZPoint} {e : ℕ}

set_option maxHeartbeats 600000 in
lemma Frame.scaled (h : Frame β δ C D T A)
    (hv : 0 < V) (hv' : V ≤ 4*T^2) (he : 1 ≤ e) (he' : (e:ℝ) ≤ 2*T)
    (hm : 0 ≤ m) (hm' : m ≤ 1) (hmv : m*e*V ≤ A) :
    e*m*(psi e * (C*(2*T/e * (max (e:ℝ) (8*V^2/A)/e))^δ *
      ((2*T/e)^2 + (max (e:ℝ) (8*V^2/A)/e)^β))) ≤ budget β δ C D T A := by
  have ht := h.pt
  have hc := h.pc
  have hD := h.pd
  have ha : 0 < A := by linarith [h.pa]
  have he1 : (1:ℝ) ≤ e := by exact_mod_cast he
  have hh := mass_scale h.time h.area hv hv' h.beta h.beta' he1 he' hm hm' hmv
  have hp := Real.rpow_le_rpow (by positivity) (h.product he1 he' hv hv') h.delta.le
  let Y := (2*T/e)^2 + (max (e:ℝ) (8*V^2/A)/e)^β
  calc
    _ ≤ e*m*((e*(D*(T*A)^δ)) * (C*((T*A)^4)^δ * Y)) := by
      have hψ := h.psi_bound he he'
      have hy : 0 ≤ Y := by unfold Y; positivity
      change _ * (psi e * (_ * Y)) ≤ _
      gcongr
    _ = C*D*((T*A)^δ*((T*A)^4)^δ) * (e*m*(e*Y)) := by ring
    _ ≤ C*D*((T*A)^δ*((T*A)^4)^δ) * (4110*ampSize β T A) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ T*A),← Real.rpow_add (by positivity)]
      rw [show δ+(↑(4:ℕ):ℝ)*δ = 5*δ by norm_num; ring]
      unfold budget
      ring

lemma Frame.side (h : Frame β δ C D T A)
    (hv : 0 < V) (hv' : V ≤ 4*T^2) (he : 1 ≤ e) (he' : (e:ℝ) ≤ 2*T)
    (hm : 0 ≤ m) (hm' : m ≤ 1) (hmv : m*e*V ≤ A)
    (hS : Shape (8*V^2/A) S)
    (hi : ∀ t ∈ I, T ≤ (t:ℝ) ∧ (t:ℝ) ≤ 2*T)
    (hj : J ⊆ I.filter (e ∣ ·)) (hf : NewOn I F) :
    e*m*sqMass J F S ≤ budget β δ C D T A * divMass I F e := by
  let U := max (e:ℝ) (8*V^2/A)
  have hU : (e:ℝ) ≤ U := le_max_left _ _
  have ha := h.pt
  have hc := h.pc
  have he0 : (0:ℝ) < e := by positivity
  have hu := he0.trans_le hU
  have hs := hS.mono (show 8*V^2/A ≤ U from le_max_right _ _)
  have hj' : ∀ t ∈ J, 0 < t ∧ (t:ℝ) ≤ 2*T ∧ e ∣ t := by
    intro t ht
    obtain ⟨hin,hd⟩ := mem_filter.mp (hj ht)
    exact ⟨Nat.cast_pos.mp (ha.trans_le (hi t hin).1),(hi t hin).2,hd⟩
  have dh := h.firstExp (2*T/e) (U/e) ((one_le_div he0).mpr he') ((one_le_div he0).mpr hU)
  have hdir := Delta.divisor he dh S hs J hj'
  have hpsi := psi_nonneg e
  have hdual := hdir.dual (by positivity) (fun t ht => (hj' t ht).1) hs.primitive
  have hd : NewOn J F := fun t ht => hf t (mem_filter.mp (hj ht)).1
  have hx := mul_le_mul_of_nonneg_left (hdual F hd) (by positivity : 0 ≤ (e:ℝ)*m)
  rw [← mul_assoc] at hx
  refine hx.trans (mul_le_mul (h.scaled hv hv' he he' hm hm' hmv)
    (sum_le_sum_of_subset_of_nonneg hj (fun t _ _ => rowEnergy_nonneg t (F t)))
    (sum_nonneg fun t _ => rowEnergy_nonneg t (F t)) h.pbudget.le)

end
end WangSieve.Origin

end SourceOriginSide

/- OriginExpand -/
section SourceOriginExpand

namespace WangSieve.Origin
open Finset
open scoped Classical ArithmeticFunction.Moebius ComplexConjugate
noncomputable section

def pair (I : Finset ℕ) (F : Family) (a b : ℕ) (u : ZPoint) :=
  (acts (I.filter (first a b)) F u * conj (acts (I.filter (second b)) F u)).re

lemma pair_total (I : Finset ℕ) (F : Family) (a b : ℕ) (u : ZPoint) (c : ℝ) :
    (∑ t ∈ I, ∑ s ∈ I, (if first a b t ∧ second b s then c else 0) *
      (F t (red t u)*conj (F s (red s u))).re) = c * pair I F a b u := by
  rw [pair,acts,acts,map_sum,sum_mul,Complex.re_sum,mul_sum,sum_filter]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_sum,Complex.re_sum,mul_sum,sum_filter]
  by_cases ht : first a b t <;> simp [ht]

lemma reorder {α β γ δ : Type*} (i : Finset α) (j : Finset β) (a : Finset γ) (b : Finset δ)
    (f : α → β → γ → δ → ℝ) :
    (∑ t ∈ i, ∑ s ∈ j, ∑ x ∈ a, ∑ y ∈ b, f t s x y) =
      ∑ x ∈ a, ∑ y ∈ b, ∑ t ∈ i, ∑ s ∈ j, f t s x y := by
  conv_lhs =>
    arg 2; ext t; rw [sum_comm]
    arg 2; ext x; rw [sum_comm]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma expand (T : ℝ) (M L : ℕ) {I : Finset ℕ} {K : ℕ}
    (hi : ∀ t ∈ I, 0 < t ∧ t ≤ K) (F : Family) (R : ℕ → ZPoint → ℝ) :
    origError T M L I F R =
    ∑ u ∈ rays (4*T^2) M L, ∑ a ∈ Icc 1 K, ∑ b ∈ Icc 1 K,
      (μ (a*b):ℝ)*R (a*b) u * pair I F a b u := by
  unfold origError
  conv_lhs =>
    arg 2; ext t; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  conv_rhs =>
    arg 2; ext a; arg 2; ext b; rw [← pair_total]
  rw [← reorder]
  refine sum_congr rfl fun t ht => sum_congr rfl fun s hs => ?_
  rw [factor (hi t ht).1 (hi s hs).1 (hi t ht).2 (hi s hs).2 (fun e => R e u)]
  simp only [sum_mul]

lemma abs_mob (n : ℕ) : |(μ n:ℝ)| ≤ 1 := by
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=n))

end
end WangSieve.Origin

end SourceOriginExpand

/- OriginPair -/
section SourceOriginPair

namespace WangSieve.Origin
open Finset RPoint
open scoped Classical ArithmeticFunction.Moebius ComplexConjugate
noncomputable section

def leftSet (I : Finset ℕ) (a b : ℕ) := I.filter (first a b)
def rightSet (I : Finset ℕ) (b : ℕ) := I.filter (second b)

lemma pair_point {a b m r : ℝ} (ha : 0 < a) (hb : 0 < b) (hm : 0 ≤ m) (hr : |r| ≤ 100000*m)
    (x y : ℂ) :
    |r*(x*conj y).re| ≤ 100000*(b⁻¹*(a*m*‖x‖^2)+a⁻¹*(b*m*‖y‖^2)) := by
  rw [abs_mul]
  have hxy := Complex.abs_re_le_norm (x*conj y)
  rw [norm_mul,Complex.norm_conj] at hxy
  have h : ‖x‖*‖y‖ ≤ b⁻¹*(a*‖x‖^2)+a⁻¹*(b*‖y‖^2) := by
    field_simp
    nlinarith [sq_nonneg (a*‖x‖-b*‖y‖),mul_nonneg
      (mul_nonneg ha.le hb.le) (mul_nonneg (norm_nonneg x) (norm_nonneg y))]
  exact (mul_le_mul hr (hxy.trans h) (abs_nonneg _) (by positivity)).trans_eq (by ring)

variable {β δ C D T A V m : ℝ} {I : Finset ℕ} {F : Family} {S : Finset ZPoint} {a b : ℕ}
    {R : ℕ → ZPoint → ℝ}

def pairCost (I : Finset ℕ) (F : Family) (a b : ℕ) :=
  (b:ℝ)⁻¹ * divMass I F a + (a:ℝ)⁻¹ * divMass I F b

lemma Frame.both (h : Frame β δ C D T A)
    (hv : 0 < V) (hv' : V ≤ 4*T^2)
    (ha : 1 ≤ a) (ha' : (a:ℝ) ≤ 2*T) (hb : 1 ≤ b) (hb' : (b:ℝ) ≤ 2*T)
    (hm : 0 ≤ m) (hm' : m ≤ 1) (hmv : m*a*V ≤ A) (hmw : m*b*V ≤ A)
    (hS : Shape (8*V^2/A) S)
    (hi : ∀ t ∈ I, T ≤ (t:ℝ) ∧ (t:ℝ) ≤ 2*T) (hf : NewOn I F)
    (hr : ∀ u ∈ S, |R (a*b) u| ≤ 100000*m) :
    (∑ u ∈ S, |(μ (a*b):ℝ)*R (a*b) u * pair I F a b u|) ≤
      100000 * budget β δ C D T A * pairCost I F a b := by
  have hsub : leftSet I a b ⊆ I.filter (a ∣ ·) := by
    intro t ht
    obtain ⟨ht,hd⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨ht,hd.1⟩
  have hsub' : rightSet I b ⊆ I.filter (b ∣ ·) := by
    intro t ht
    obtain ⟨hit,hb⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨hit,hb⟩
  have hl := h.side hv hv' ha ha' hm hm' hmv hS hi hsub hf
  have hh := h.side hv hv' hb hb' hm hm' hmw hS hi hsub' hf
  calc
    _ ≤ ∑ u ∈ S, 100000*((b:ℝ)⁻¹*(a*m*‖acts (leftSet I a b) F u‖^2)+
        (a:ℝ)⁻¹*(b*m*‖acts (rightSet I b) F u‖^2)) := by
      refine sum_le_sum fun u hu => pair_point (by positivity) (by positivity) hm ?_ _ _
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_mob _)).trans (hr u hu)
    _ = 100000*((b:ℝ)⁻¹*(a*m*sqMass (leftSet I a b) F S) +
        (a:ℝ)⁻¹*(b*m*sqMass (rightSet I b) F S)) := by
      rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,← mul_sum]
      rfl
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (b:ℝ)⁻¹))
        (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (a:ℝ)⁻¹)))
        (by norm_num : (0:ℝ) ≤ 100000)).trans_eq ?_
      unfold pairCost
      ring

end
end WangSieve.Origin

end SourceOriginPair
