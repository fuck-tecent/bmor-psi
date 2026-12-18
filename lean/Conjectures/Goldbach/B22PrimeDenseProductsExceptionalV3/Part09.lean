import Conjectures.Goldbach.B22PrimeDenseProductsExceptionalV3.Part08

namespace B22V3Proof

/- Source unit MeanRipple.lean -/
section UnitMeanRipple
/- The continuous periodic parabola has Lipschitz constant one.
   If a pair straddles an integer, use the distances to the adjacent
   endpoints separately. All calculations below use rational floors. -/
noncomputable section
namespace B22Mean
open Finset B22V2 B22Mob

variable {X d b : ℕ}

lemma gap_range (X : ℕ) (hd : 1 ≤ d) :
    0 ≤ gap X d ∧ gap X d ≤ 1 :=
  ⟨sub_nonneg.mpr Nat.cast_div_le,(le_abs_self _).trans (div_round X d hd)⟩

lemma ripple_range (X : ℕ) (hd : 1 ≤ d) :
    0 ≤ ripple X d ∧ ripple X d ≤ gap X d ∧ ripple X d ≤ 1 - gap X d := by
  obtain ⟨h,h'⟩ := gap_range X hd
  rw [ripple]
  exact ⟨mul_nonneg h (by linarith),mul_le_of_le_one_right h (by linarith),
    mul_le_of_le_one_left (by linarith) h'⟩

theorem ripple_lipschitz (X : ℕ) (hd : 1 ≤ d) (hb : d ≤ b) :
    |ripple X d - ripple X b| ≤ (X:ℝ)/d - (X:ℝ)/b := by
  have hp := hd.trans hb
  have hu := div_le_div_of_nonneg_left (Nat.cast_nonneg X)
    (by exact_mod_cast hd : (0:ℝ) < d) (Nat.cast_le.mpr hb)
  rcases (show X/b ≤ X/d from Nat.div_le_div_left hb hd).eq_or_lt with he|he
  · have hn : gap X d - gap X b = (X:ℝ)/d - (X:ℝ)/b := by simp only [gap,he]; ring
    have hf : ripple X d - ripple X b =
        (gap X d - gap X b)*(1-gap X d-gap X b) := by unfold ripple; ring
    have h1 := gap_range X hd
    have h2 := gap_range X hp
    rw [hf,abs_mul,hn,abs_of_nonneg (sub_nonneg.mpr hu)]
    exact mul_le_of_le_one_right (sub_nonneg.mpr hu) (abs_le.mpr ⟨by linarith,by linarith⟩)
  · have hs : ((X/b:ℕ):ℝ)+1 ≤ ((X/d:ℕ):ℝ) := by exact_mod_cast he
    have hh : gap X d + (1-gap X b) ≤ (X:ℝ)/d - (X:ℝ)/b := by unfold gap; linarith
    obtain ⟨h₀,h₁,_⟩ := ripple_range X hd
    obtain ⟨h₂,_,h₃⟩ := ripple_range X hp
    rw [abs_le]
    constructor <;> linarith

theorem weight_diff (hd : 1 ≤ d) (hu : d+1 ≤ X) :
    |weight X (d+1) - weight X d| ≤ 2 / (d:ℝ) := by
  have hx : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  have hh := ripple_lipschitz X hd (Nat.le_succ d)
  have hf : |ripple X (d+1)| ≤ 1 := by
    rw [abs_of_nonneg (ripple_range X (by omega : 1 ≤ d+1)).1]
    exact (ripple_range X (by omega : 1 ≤ d+1)).2.1.trans (gap_range X (by omega : 1 ≤ d+1)).2
  have he : weight X (d+1) - weight X d =
      (d:ℝ)/X * (ripple X d - ripple X (d+1)) - (1:ℝ)/X * ripple X (d+1) := by
    unfold weight
    push_cast
    ring
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (d:ℝ)/X),
    abs_of_nonneg (by positivity : 0 ≤ (1:ℝ)/X)]
  refine (add_le_add (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (d:ℝ)/X))
    (mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ (1:ℝ)/X))).trans ?_
  have he' : (d:ℝ)/X * ((X:ℝ)/d-(X:ℝ)/↑(d+1:ℕ)) = 1/↑(d+1:ℕ) := by
    push_cast
    field_simp
    ring
  rw [he',mul_one,show (2:ℝ)/(d:ℝ) = 1/d+1/d by ring]
  exact add_le_add (one_div_le_one_div_of_le hp (by exact_mod_cast Nat.le_succ d))
    (one_div_le_one_div_of_le hp (by exact_mod_cast (show d ≤ X by omega)))

end B22Mean
end
end UnitMeanRipple

/- Source unit MeanParts.lean -/
section UnitMeanParts
noncomputable section
namespace B22Mean
open Finset B22V2 B22Mob

variable {X : ℕ}

lemma part_abs (d : ℕ) : |part d| ≤ (d:ℝ) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact (sum_le_sum (s := Icc 1 d) (fun i _ => mu_le i)).trans (by simp [Nat.card_Icc])

lemma range_part (d : ℕ) : ∑ i ∈ range (d+1), mu i = part d := by
  induction d with
  | zero => simp [part,mu]
  | succ d ih =>
    rw [sum_range_succ,ih,part,part,sum_Icc_succ_top (by omega : 1 ≤ d+1)]

lemma abel {f : ℕ → ℝ} (hX : 1 ≤ X) :
    (∑ d ∈ Icc 1 X, mu d * f d) =
      f X * part X - ∑ d ∈ Icc 1 (X-1), (f (d+1)-f d)*part d := by
  have h := sum_Ioc_by_parts f mu (show 0 < X from hX)
  have he (x : ℕ) : Ioc 0 x = Icc 1 x := by ext; simp [Nat.succ_le_iff]
  simp only [smul_eq_mul,range_part,he,show part 0 = 0 by simp [part],mul_zero,sub_zero] at h
  refine Eq.trans (sum_congr (s₁ := Icc 1 X) rfl fun d _ => mul_comm (mu d) (f d)) h

theorem mean_difference (hX : 1 ≤ X) :
    (X:ℝ)*harm X = 2*(1-(1:ℝ)/X) + part X -
      ∑ d ∈ Icc 1 (X-1), (weight X (d+1)-weight X d)*part d := by
  have hx : (X:ℝ) ≠ 0 := by exact_mod_cast (show X ≠ 0 by omega)
  have he : weight X X = 1 := by
    simp [weight,ripple,gap,Nat.div_self hX,hx]
  rw [mean_identity hX,abel hX,he,one_mul,add_sub_assoc]

theorem finite_transfer (hX : 1 ≤ X) :
    (X:ℝ)*|harm X| ≤ 2 + |part X| + ∑ d ∈ Icc 1 (X-1), (2/(d:ℝ))*|part d| := by
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hp : (0:ℝ) < X := by linarith
  have ht : (1:ℝ)/X ≤ 1 := (div_le_one hp).mpr hx
  have hu : |2*(1-(1:ℝ)/X)| ≤ 2 := by
    rw [abs_of_nonneg (by linarith)]
    linarith [show (0:ℝ) ≤ 1/(X:ℝ) by positivity]
  rw [← Nat.abs_cast (R := ℝ) X,← abs_mul,mean_difference hX]
  refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add hu le_rfl)) ((abs_sum_le_sum_abs _ _).trans ?_))
  refine sum_le_sum fun d hd => ?_
  obtain ⟨h1,h2⟩ := mem_Icc.mp hd
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (weight_diff h1 (by omega)) (abs_nonneg _)

end B22Mean
end
end UnitMeanParts

/- Source unit MeanSaving.lean -/
section UnitMeanSaving
/- Preserve exactly the given logarithmic exponent. -/
noncomputable section
namespace B22Mean
open Finset B22V2 B22Mob Filter
open scoped Classical

def OrdinaryAt (k : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℕ in atTop, |part t| ≤ (t:ℝ) * (C / logs t^k)

def HarmonicAt (k : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℕ in atTop, |harm t| ≤ C / logs t^k

variable {X d k : ℕ} {C : ℝ}

lemma OrdinaryAt.global (h : OrdinaryAt k) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, |part t| ≤ (t:ℝ) * (C / logs t^k) := by
  obtain ⟨C,hC,hf⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.mp hf
  have hl := logs_pos N
  refine ⟨C+logs N^k,by positivity,?_⟩
  intro t
  have hp := logs_pos t
  rcases le_total N t with hh|hh
  · exact (hN t hh).trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (by positivity)) (Nat.cast_nonneg _))
  · refine (part_abs _).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) ?_)
    exact (one_le_div (by positivity)).mpr ((pow_le_pow_left₀ hp.le (logs_mono hh) k).trans
      (le_add_of_nonneg_left hC.le))

lemma log_large (hX : 1 ≤ X) (hl : logs X ^ (k*2) ≤ (X:ℝ))
    (hd : ⌊(X:ℝ) / logs X ^ k⌋₊ < d) : logs X ≤ 2*logs d := by
  have hp := logs_pos X
  have hx : (0:ℝ) < X := by exact_mod_cast hX
  have hu : (X:ℝ) / logs X ^ k < d := (Nat.lt_floor_add_one _).trans_le
    (by exact_mod_cast hd)
  rw [pow_mul] at hl
  have hv : (X:ℝ) ≤ (d:ℝ)^2 := by
    have he := pow_le_pow_left₀ (by positivity) hu.le 2
    rw [div_pow,div_le_iff₀ (by positivity)] at he
    exact le_of_mul_le_mul_right (by
      rw [← sq]
      exact he.trans (mul_le_mul_of_nonneg_left hl (sq_nonneg _))) hx
  have he := Real.log_le_log hx hv
  rw [Real.log_pow,Nat.cast_ofNat] at he
  unfold logs
  linarith

lemma cost (hX : 1 ≤ X) (hl : logs X ^ (k*2) ≤ (X:ℝ)) (hC : 0 < C)
    (h : ∀ t : ℕ, |part t| ≤ (t:ℝ) * (C/logs t^k)) :
    (∑ d ∈ Icc 1 (X-1), (2/(d:ℝ))*|part d|) ≤
      2*((X:ℝ)/logs X^k) + X*(2*C*2^k/logs X^k) := by
  let Y := ⌊(X:ℝ)/logs X^k⌋₊
  have hp := logs_pos X
  rw [←sum_filter_add_sum_filter_not _ (fun d => d ≤ Y)]
  apply add_le_add
  · have hc : ((Icc 1 (X-1)).filter (fun d => d ≤ Y)).card ≤ Y := by
      refine (card_le_card (t := Icc 1 Y) (fun d hd => ?_)).trans (by simp [Nat.card_Icc])
      exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hd).1).1,(mem_filter.mp hd).2⟩
    refine (sum_le_card_nsmul _ _ 2 ?_).trans ?_
    rotate_left
    · rw [nsmul_eq_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity)))
        (by norm_num)
    · intro d hd
      have hdp : (0:ℝ) < d := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hd).1).1
      exact (mul_le_mul_of_nonneg_left (part_abs _) (by positivity : 0 ≤ 2/(d:ℝ))).trans
        (div_mul_cancel₀ _ hdp.ne').le
  · refine (sum_le_card_nsmul _ _ (2*C*2^k/logs X^k) ?_).trans ?_
    rotate_left
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)
      exact (card_filter_le _ _).trans (by simp [Nat.card_Icc])
    · intro d hd
      have hdp : (0:ℝ) < d := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hd).1).1
      have hd' := logs_pos d
      have he := pow_le_pow_left₀ hp.le (log_large hX hl (lt_of_not_ge (mem_filter.mp hd).2)) k
      rw [mul_pow] at he
      refine (mul_le_mul_of_nonneg_left (h _) (by positivity : 0 ≤ 2/(d:ℝ))).trans ?_
      field_simp
      simpa only [mul_comm ((2:ℝ)^k)] using he

theorem OrdinaryAt.harmonic (h : OrdinaryAt k) : HarmonicAt k := by
  obtain ⟨C,hC,hg⟩ := h.global
  refine ⟨4+C+2*C*2^k,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,logs_lt_power zero_lt_one (k*2),
    logs_lt_power zero_lt_one k] with X hX hl hh
  rw [Real.rpow_one] at hh hl
  have hx : (0:ℝ)<X := by exact_mod_cast hX
  have hp := logs_pos X
  refine le_of_mul_le_mul_left ((finite_transfer hX).trans
    ((add_le_add (add_le_add le_rfl (hg X)) (cost hX hl hC hg)).trans ?_)) hx
  have he := (one_le_div (pow_pos hp k)).mpr hh
  exact (add_le_add (add_le_add (le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 2) he) le_rfl)
    le_rfl).trans (le_of_eq (by ring))

end B22Mean
end
end UnitMeanSaving

/- Source unit MeanUniform.lean -/
section UnitMeanUniform
/- The same reciprocal saving holds for every cutoff X between U(n)
   and n. In particular it applies simultaneously at U and all D(a). -/
noncomputable section
namespace B22Mean
open Finset Filter B22V2 B22Mob
open scoped Classical

variable {n k X r : ℕ}

lemma HarmonicAt.global (h : HarmonicAt k) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, |harm t| * logs t^(k) ≤ C := by
  obtain ⟨C,hC,hf⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.mp hf
  let D := ∑ t ∈ range N, |harm t| * logs t^(k)
  have hd : 0 ≤ D := sum_nonneg fun t _ => mul_nonneg (abs_nonneg _) (pow_nonneg (logs_pos _).le _)
  refine ⟨C+D,by positivity,?_⟩
  intro t
  rcases lt_or_ge t N with ht|ht
  · exact (single_le_sum (f := fun t => |harm t| * logs t^(k))
      (fun i _ => mul_nonneg (abs_nonneg _) (pow_nonneg (logs_pos _).le _))
      (mem_range.mpr ht)).trans (le_add_of_nonneg_left hC.le)
  · exact ((le_div_iff₀ (pow_pos (logs_pos _) _)).mp (hN t ht)).trans (le_add_of_nonneg_right hd)

lemma HarmonicAt.head (h : HarmonicAt k) :
    ∃ C : ℝ, 0 < C ∧ ∀ n X r t : ℕ, 1 ≤ n → U n ≤ X → 1 ≤ r → 1 ≤ t →
      (r:ℝ) ≤ (n:ℝ)^(1/192:ℝ) → (t:ℝ) ≤ (n:ℝ)^(5/192:ℝ) →
      |harm (X/r/t)| ≤ C/logs n^k := by
  obtain ⟨C,hC,hf⟩ := h.global
  refine ⟨33^k*C,by positivity,?_⟩
  intro n X r t hn hu hr ht hr' ht'
  have hm : logs (U n/r/t) ≤ logs (X/r/t) :=
    logs_mono (Nat.div_le_div_right (Nat.div_le_div_right hu))
  have hz := pow_le_pow_left₀ (logs_pos _).le ((smooth_log hn hr ht hr' ht').trans
    (mul_le_mul_of_nonneg_left hm (by norm_num))) k
  rw [mul_pow] at hz
  rw [le_div_iff₀ (pow_pos (logs_pos _) _)]
  refine (mul_le_mul_of_nonneg_left hz (abs_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hf _) (by positivity)

lemma collect_recip (hn : 1 ≤ n) (hX : X ≤ n) {A : ℝ} (ha : 0 ≤ A)
    (head : ∀ t : ℕ, 1 ≤ t → (t:ℝ) ≤ (n:ℝ)^(5/192:ℝ) → |harm (X/r/t)| ≤ A) :
    |smoothHarm r (X/r)| ≤ A * smoothRecip r (X/r) +
      logs n/(n:ℝ)^(5/384:ℝ)*smoothWeight r (X/r) := by
  have hl := logs_pos n
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hu := (Nat.div_le_self X r).trans hX
  rw [smoothHarm,smoothRecip,smoothWeight,smoothSum,smoothSum,smoothSum,
    mul_sum,mul_sum,← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t ht => ?_)
  have ht' := (mem_Icc.mp ht).1
  by_cases hd : supportedOn r t
  · rw [ite_eq_left hd,ite_eq_left hd,ite_eq_left hd,abs_div,Nat.abs_cast]
    rcases le_total (t:ℝ) ((n:ℝ)^(5/192:ℝ)) with he|he
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      rw [← mul_div_assoc,mul_one]
      exact div_le_div_of_nonneg_right (head t ht' he) (Nat.cast_nonneg _)
    · refine le_add_of_nonneg_of_le (by positivity) ?_
      have hh := (harm_absolute (X/r/t)).trans (logs_mono ((Nat.div_le_self _ _).trans hu))
      refine (div_le_div_of_nonneg_right hh (Nat.cast_nonneg _)).trans ?_
      rw [div_eq_mul_one_div (logs n) t]
      exact (mul_le_mul_of_nonneg_left (smooth_tail hn ht' he) hl.le).trans (le_of_eq (by ring))
  · simp only [ite_eq_right hd,abs_zero,mul_zero,add_zero,le_refl]

lemma remainder {n r K : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hr' : (r:ℝ) ≤ (n:ℝ)^(1/192:ℝ)) (hl : logs n^(K+1) ≤ (n:ℝ)^(1/384:ℝ)) :
    logs n / (n:ℝ)^(5/384:ℝ) * smoothWeight r (X/r) ≤ 1/logs n^K := by
  have hL := logs_pos n
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hh := (smoothWeight_le r (X/r) hr).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hr' 2)
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    mul_right_comm,mul_comm (logs n),← pow_succ]
  refine (mul_le_mul_of_nonneg_right hl (by positivity)).trans ?_
  rw [← Real.rpow_mul_natCast hn'.le,← Real.rpow_add hn']
  norm_num

theorem HarmonicAt.uniform (h : HarmonicAt k) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ X r : ℕ, U n ≤ X → X ≤ n → 1 ≤ r → (r:ℝ) ≤ (n:ℝ)^(1/192:ℝ) →
      |B22Mob.restricted X r| ≤ (C/logs n^(k)) * (divCount r/r) := by
  obtain ⟨C,hC,hf⟩ := h.head
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,logs_lt_power (by norm_num : (0:ℝ)<1/384) (k+1)]
    with n hn hl
  intro X r hu hx hr hr'
  have hp := logs_pos n
  have ht := tot_pos hr
  have hd := (smoothRecip_le r (X/r) hr).trans ((div_le_iff₀ ht).mpr (totient_divCount hr))
  have hc := collect_recip (r := r) hn hx (by positivity : 0 ≤ C/logs n^(k))
    (fun t h₁ => hf n X r t hn hu hr h₁ hr')
  have hh : |smoothHarm r (X/r)| ≤ ((C+1)/logs n^(k))*divCount r := by
    refine (hc.trans (add_le_add (mul_le_mul_of_nonneg_left hd (by positivity))
      (remainder hn hr hr' hl))).trans ?_
    rw [add_div,add_mul]
    exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) (divCount_ge hr))
  rw [harmonic_identity X r hr,abs_mul,abs_div,Nat.abs_cast]
  refine (mul_le_mul (div_le_div_of_nonneg_right (mu_le r) (Nat.cast_nonneg _))
    hh (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
  ring

end B22Mean
end
end UnitMeanUniform

/- Source unit DualData.lean -/
section UnitDualData
/- Uniform input for the short and long rational means. Here k is the
   sole logarithmic exponent attached to the ordinary finite sum. -/
noncomputable section
namespace B22Dual
open Finset Filter B22V2 B22Mob B22Mean B22Fifth
open scoped Classical

def amp (k n q : ℕ) (C : ℝ) := C / logs n^k * divCount q
structure Data (k n q : ℕ) (C : ℝ) : Prop where
  hn : 1 ≤ n
  hq : 1 ≤ q
  hC : 0 < C
  hm : ∀ X r : ℕ, U n ≤ X → X ≤ n → r ∣ q →
    |restricted X r| ≤ amp k n q C / r
  ordinary : ∀ x : ℕ, U n ≤ x → |part x| ≤ (x:ℝ) * (C / logs n^k)

variable {k n q d r : ℕ} {C : ℝ}

lemma log_u (hn : 1 ≤ n) : logs n ≤ 33*logs (U n) := by
  have h (x : ℝ) (h : 0 ≤ x) : (↑(1:ℕ):ℝ) ≤ (n:ℝ)^x :=
    (Nat.cast_one (R := ℝ)).le.trans (Real.one_le_rpow (by exact_mod_cast hn) h)
  simpa only [Nat.div_one] using smooth_log hn le_rfl le_rfl (h _ (by norm_num)) (h _ (by norm_num))

lemma prepare (h : OrdinaryAt k) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, 1 ≤ q →
    (q:ℝ) ≤ (n:ℝ)^(1/192:ℝ) → Data k n q C := by
  obtain ⟨A,hA,hf⟩ := h.harmonic.uniform
  obtain ⟨B,hB,hg⟩ := h.global
  refine ⟨A+33^k*B,by positivity,?_⟩
  filter_upwards [hf,eventually_ge_atTop 1] with n hh hn
  intro q hq hq'
  have hp := logs_pos n
  refine ⟨hn,hq,by positivity,?_,?_⟩
  · intro X r hu hx hr
    have hr' := Nat.pos_of_dvd_of_pos hr hq
    refine (hh X r hu hx hr' ((Nat.cast_le.mpr (Nat.le_of_dvd hq hr)).trans hq')).trans ?_
    rw [amp,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))
        (divCount_dvd (by omega : q ≠ 0) hr) (divCount_nonneg _) (by positivity)) (by positivity)
  · intro x hx
    have he := pow_le_pow_left₀ hp.le ((log_u hn).trans
      (mul_le_mul_of_nonneg_left (logs_mono hx) (by norm_num))) k
    rw [mul_pow] at he
    refine (hg x).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    rw [div_le_div_iff₀ (pow_pos (logs_pos x) _) (pow_pos hp _)]
    refine (mul_le_mul_of_nonneg_left he hB.le).trans ?_
    rw [←mul_assoc,mul_comm B]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA.le)
      (pow_nonneg (logs_pos _).le _)

namespace Data

lemma positive (h : Data k n q C) : 0 < amp k n q C :=
  mul_pos (div_pos h.hC (pow_pos (logs_pos _) _)) (divCount_pos h.hq)

lemma mean (h : Data k n q C) (m : ℕ) :
    |average n q m| ≤ amp k n q C * q.gcd m / q := by
  have hp : (0:ℝ) < q := by exact_mod_cast h.hq
  have hg := Nat.gcd_dvd_left q m
  have hr : (0:ℝ) < ((q / q.gcd m:ℕ):ℝ) := by
    exact_mod_cast Nat.div_pos (Nat.le_of_dvd h.hq hg) (Nat.gcd_pos_of_pos_left m h.hq)
  have he : ((q/q.gcd m:ℕ):ℝ)*q.gcd m = q := by exact_mod_cast Nat.div_mul_cancel hg
  rw [average,abs_neg]
  refine (h.hm _ _ le_rfl (U_small h.hn) (Nat.div_dvd_of_dvd hg)).trans (le_of_eq ?_)
  rw [div_eq_div_iff hr.ne' hp.ne',mul_assoc,mul_comm (↑(q.gcd m):ℝ),he]

end Data
end B22Dual
end
end UnitDualData

/- Source unit DualDivisors.lean -/
section UnitDualDivisors
/- Decompose the exact short mean into divisibility indicators, with
   small coefficients before multiplying by the long variable. -/
noncomputable section
namespace B22Dual
open Finset B22V2 B22Mob B22Fifth
open scoped Classical

variable {n q d k : ℕ} {C : ℝ}

def coef (n q d : ℕ) : ℝ := ∑ s ∈ d.divisors, mu (d/s) * average n q s

lemma inversion (n q : ℕ) (hd : 1 ≤ d) :
    ∑ s ∈ d.divisors, coef n q s = average n q d := by
  apply (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := coef n q) (g := average n q)).mpr _ d hd
  intro t _
  change (∑ x ∈ t.divisorsAntidiagonal, mu x.1 * average n q x.2) = _
  rw [Nat.sum_divisorsAntidiagonal' (fun i j => mu i * average n q j)]
  rfl

lemma gcd_filter (hq : 1 ≤ q) (m : ℕ) :
    q.divisors.filter (· ∣ m) = (q.gcd m).divisors := by
  ext t
  simp only [mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff,(show q ≠ 0 by omega),
    (Nat.gcd_pos_of_pos_left m hq).ne',ne_eq,not_false_eq_true,and_true]

lemma expand (n : ℕ) (hq : 1 ≤ q) (m : ℕ) :
    average n q m = ∑ d ∈ q.divisors, if d ∣ m then coef n q d else 0 := by
  rw [← sum_filter,gcd_filter hq,inversion _ _ (Nat.gcd_pos_of_pos_left _ hq)]
  simp [average]

lemma expand_gcd (hq : 1 ≤ q) (m : ℕ) :
    (q.gcd m:ℝ) = ∑ d ∈ q.divisors, if d ∣ m then (d.totient:ℝ) else 0 := by
  rw [← sum_filter,gcd_filter hq,←Nat.cast_sum,Nat.sum_totient]

lemma count_sum {f : ℕ → ℝ} {B : ℝ} (hd : d ∣ q) (hq : 1 ≤ q) (hB : 0 ≤ B)
    (h : ∀ t ∈ d.divisors, f t ≤ B) : (∑ t ∈ d.divisors, f t) ≤ divCount q * B := by
  refine (sum_le_card_nsmul _ _ B h).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (divCount_dvd (show q ≠ 0 by omega) hd) hB

lemma Data.coef_bound (h : Data k n q C) (hd : d ∣ q) :
    |coef n q d| ≤ divCount q * (amp k n q C * d / q) := by
  have ha := h.positive
  have hq := h.hq
  refine (abs_sum_le_sum_abs _ _).trans (count_sum hd hq (by positivity) ?_)
  intro s hs
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (mu_le _)).trans ((h.mean s).trans ?_)
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) ha.le)
    (Nat.cast_nonneg _)
  exact (Nat.gcd_le_right q (Nat.pos_of_mem_divisors hs)).trans
    (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hd hq) (Nat.dvd_of_mem_divisors hs))

lemma coef_abs (hn : 1 ≤ n) (hq : 1 ≤ q) (hd : d ∣ q) :
    |coef n q d| ≤ divCount q * logs n := by
  refine (abs_sum_le_sum_abs _ _).trans (count_sum hd hq (logs_pos _).le ?_)
  intro s _
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (mu_le _)).trans (mean_abs hn _ _)

end B22Dual
end
end UnitDualDivisors

/- Source unit DualAverage.lean -/
section UnitDualAverage
/- Averaging the free factor k of m=jvk produces gcd(d,vj)/d.
   Möbius inversion on the divisor lattice leaves two harmonic
   savings, one at U and one at the original varying cutoff X. -/
noncomputable section
namespace B22Dual
open Finset B22V2 B22Mob
open scoped Classical

variable {k n q d e X : ℕ} {C : ℝ}

def second (X d v : ℕ) : ℝ :=
  ∑ j ∈ Icc 1 X, mu j / j * (d.gcd (v*j):ℝ)

def product (n q X v : ℕ) : ℝ :=
  ∑ d ∈ q.divisors, (coef n q d / d) * second X d v

lemma second_eq (hd : 1 ≤ d) (X v : ℕ) :
    second X d v = ∑ e ∈ d.divisors, (e.totient:ℝ) * restricted X (e/e.gcd v) := by
  simp only [second,expand_gcd hd,restricted,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e he => sum_congr rfl fun j _ => ?_
  simp only [reduced_dvd (Nat.pos_of_mem_divisors he)]
  split <;> ring

lemma Data.second_term (h : Data k n q C) (hu : U n ≤ X) (hx : X ≤ n)
    (he : e ∣ q) (v : ℕ) :
    |(e.totient:ℝ) * restricted X (e/e.gcd v)| ≤ amp k n q C * (q.gcd v:ℝ) := by
  have hp := Nat.pos_of_dvd_of_pos he h.hq
  have hd := Nat.gcd_dvd_left e v
  have hb : (0:ℝ) < ((e/e.gcd v:ℕ):ℝ) := by
    exact_mod_cast Nat.div_pos (Nat.le_of_dvd hp hd) (Nat.gcd_pos_of_pos_left v hp)
  have hh := h.hm X _ hu hx ((Nat.div_dvd_of_dvd hd).trans he)
  have heq : ((e/e.gcd v:ℕ):ℝ)*e.gcd v=e := by exact_mod_cast Nat.div_mul_cancel hd
  have hg := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left v h.hq)
    (Nat.dvd_gcd (hd.trans he) (Nat.gcd_dvd_right e v))
  have ha := h.positive
  rw [abs_mul,Nat.abs_cast]
  refine (mul_le_mul (Nat.cast_le.mpr (Nat.totient_le e)) hh (abs_nonneg _)
    (Nat.cast_nonneg _)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hg) ha.le)
  rw [←heq]
  field_simp

lemma Data.second_bound (h : Data k n q C) (hu : U n ≤ X) (hx : X ≤ n)
    (hd : d ∣ q) (v : ℕ) :
    |second X d v| ≤ divCount q * (amp k n q C * q.gcd v) := by
  rw [second_eq (Nat.pos_of_dvd_of_pos hd h.hq)]
  have ha := h.positive
  refine (abs_sum_le_sum_abs _ _).trans (count_sum hd h.hq (by positivity) ?_)
  exact fun _ he => h.second_term hu hx ((Nat.dvd_of_mem_divisors he).trans hd) v

theorem Data.product_bound (h : Data k n q C) (hu : U n ≤ X) (hx : X ≤ n) (v : ℕ) :
    |product n q X v| ≤
      divCount q ^ 3 * (amp k n q C)^2 * (q.gcd v:ℝ) / q := by
  have ha := h.positive
  have hh := divCount_pos h.hq
  have hq : (0:ℝ) < q := by exact_mod_cast h.hq
  rw [product]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  let b := divCount q * (amp k n q C / q) * (divCount q * (amp k n q C * q.gcd v))
  refine le_trans (count_sum (dvd_refl q) h.hq (by unfold b; positivity : 0 ≤ b) ?_) (le_of_eq ?_)
  · intro d hd
    have hp : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_mem_divisors hd
    have hd' := Nat.dvd_of_mem_divisors hd
    rw [abs_mul,abs_div,Nat.abs_cast]
    refine mul_le_mul ?_ (h.second_bound hu hx hd' v) (abs_nonneg _) (by positivity)
    exact (div_le_div_of_nonneg_right (h.coef_bound hd') hp.le).trans (le_of_eq (by field_simp))
  · unfold b
    ring

end B22Dual
end
end UnitDualAverage

/- Source unit DualMangoldt.lean -/
section UnitDualMangoldt
/- Two elementary estimates for the prime-power label. The harmonic
   sum uses only ∑_{v|m} Λ(v)=log m. In a progression of multiples
   d*w the extra charge is at most log d, not log n. -/
noncomputable section
namespace B22Dual
open Finset B22V2 B22Mob
open scoped Classical

variable {n d q w : ℕ}

lemma mang_nonneg (v : ℕ) : 0 ≤ mangoldt v := ArithmeticFunction.vonMangoldt_nonneg

lemma mang_sum (n : ℕ) :
    (∑ v ∈ Icc 1 n, mangoldt v * ((n/v:ℕ):ℝ)) = ∑ t ∈ Icc 1 n, Real.log t := by
  have hh (v : ℕ) (hv : v ∈ Icc 1 n) : mangoldt v * ((n/v:ℕ):ℝ) =
      ∑ t ∈ Icc 1 n, if v ∣ t then mangoldt v else 0 := by
    rw [multiples n v (mem_Icc.mp hv).1 (fun _ => mangoldt v)]
    simp [Nat.card_Icc,mul_comm]
  rw [sum_congr rfl hh,sum_comm]
  refine sum_congr rfl fun t ht => ?_
  rw [←sum_filter,div_filter ht,mangoldt,ArithmeticFunction.vonMangoldt_sum]

lemma mang_harm (n : ℕ) : (∑ v ∈ Icc 1 n, mangoldt v / v) ≤ 2 * logs n := by
  by_cases hx : n = 0
  · subst n
    simp [logs]
  have hn : 1 ≤ n := Nat.pos_of_ne_zero hx
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  apply le_of_mul_le_mul_left _ hp
  rw [mul_sum]
  calc
    _ ≤ 2 * (∑ v ∈ Icc 1 n, mangoldt v * ((n/v:ℕ):ℝ)) := by
      rw [mul_sum]
      refine sum_le_sum fun v hv => ?_
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp hv
      have hd : (1:ℝ) ≤ ((n/v:ℕ):ℝ) := by exact_mod_cast Nat.div_pos h₂ h₁
      have hs : (n:ℝ)/v ≤ 2 * ((n/v:ℕ):ℝ) := by
        linarith [(abs_le.mp (div_round n v h₁)).2]
      exact le_trans (le_of_eq (by ring :
        (n:ℝ) * (mangoldt v / v) = mangoldt v * ((n:ℝ)/v)))
        ((mul_le_mul_of_nonneg_left hs (mang_nonneg _)).trans (le_of_eq (by ring)))
    _ ≤ 2 * ((n:ℝ)*logs n) := by
      rw [mang_sum n]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      refine (sum_le_card_nsmul _ _ (logs n) (fun v hv => ?_)).trans ?_
      · exact (le_add_of_nonneg_left zero_le_one).trans (logs_mono (mem_Icc.mp hv).2)
      · simp [Nat.card_Icc]
    _ = _ := by ring

lemma mang_mul (hd : 1 ≤ d) (hw : 1 ≤ w) :
    mangoldt (d*w) ≤ Real.log d + mangoldt w := by
  rcases hd.eq_or_lt with h|h
  · subst d; simp
  have hp : d*w ≠ 0 := (Nat.mul_pos hd hw).ne'
  have he : d*w ∉ w.divisors := by
    intro ht
    have hl := Nat.le_of_dvd hw (Nat.dvd_of_mem_divisors ht)
    nlinarith
  have hs : insert (d*w) w.divisors ⊆ (d*w).divisors :=
    insert_subset (Nat.mem_divisors.mpr ⟨dvd_refl _,hp⟩)
      (Nat.divisors_subset_of_dvd hp (dvd_mul_left _ _))
  have hh := sum_le_sum_of_subset_of_nonneg (f := fun j => mangoldt j) hs
    (fun j _ _ => mang_nonneg j)
  rw [sum_insert he] at hh
  simp only [mangoldt,ArithmeticFunction.vonMangoldt_sum,Nat.cast_mul] at hh
  rw [Real.log_mul (by exact_mod_cast (show d ≠ 0 by omega))
    (by exact_mod_cast (show w ≠ 0 by omega))] at hh
  exact (le_of_add_le_add_right hh).trans (le_add_of_nonneg_right (mang_nonneg _))

end B22Dual
end
end UnitDualMangoldt

/- Source unit DualHarmonic.lean -/
section UnitDualHarmonic
/- Positive gcd weights against the two harmonic measures that occur
   after decomposing m. The progression estimate retains the 1/q. -/
noncomputable section
namespace B22Dual
open Finset B22V2 B22Mob
open scoped Classical

variable {q d n : ℕ} {B : ℝ}

lemma gcd_weight (hq : 1 ≤ q) (s : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ v ∈ s, 0 ≤ f v)
    (h : ∀ d ∈ q.divisors, (∑ v ∈ s, if d ∣ v then (d:ℝ)*f v else 0) ≤ B) :
    (∑ v ∈ s, (q.gcd v:ℝ)*f v) ≤ divCount q*B := by
  simp only [expand_gcd hq,sum_mul]
  rw [sum_comm,divCount,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun d hd => le_trans ?_ (h d hd)
  refine sum_le_sum fun v hv => ?_
  split
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.totient_le _)) (hf v hv)
  · rw [zero_mul]

lemma layer_harm (hd : 1 ≤ d) (n : ℕ) :
    (∑ v ∈ Icc 1 n, if d ∣ v then (d:ℝ)*(1/v) else 0) ≤ logs n := by
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  rw [multiples n d hd (fun v => (d:ℝ)*(1/v))]
  refine le_trans ?_ ((sum_one_div_le _).trans (logs_mono (Nat.div_le_self n d)))
  refine sum_le_sum fun v _ => le_of_eq ?_
  rw [Nat.cast_mul,← mul_div_assoc,mul_div_mul_left _ _ hp.ne']

lemma gcd_harm (hq : 1 ≤ q) (n : ℕ) :
    (∑ j ∈ Icc 1 n, (q.gcd j:ℝ)/j) ≤ divCount q*logs n := by
  simp_rw [div_eq_mul_one_div (↑(q.gcd _):ℝ)]
  exact gcd_weight hq _ _ (fun _ _ => by positivity) fun _ hd => layer_harm (Nat.pos_of_mem_divisors hd) n

lemma layer_mang (hd : 1 ≤ d) (hdq : d ≤ q) (n : ℕ) :
    (∑ v ∈ Icc 1 n, if d ∣ v then (d:ℝ)*(mangoldt v/v) else 0) ≤
      (logs q + 2)*logs n := by
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  have hl := logs_pos q
  have ht := logs_mono (Nat.div_le_self n d)
  rw [multiples n d hd (fun v => (d:ℝ)*(mangoldt v/v)),add_mul]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left ((sum_one_div_le _).trans ht) hl.le)
    ((mang_harm _).trans (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2))))
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun w hw => ?_
  have he : Real.log d ≤ logs q :=
    (le_add_of_nonneg_left zero_le_one).trans (logs_mono hdq)
  rw [Nat.cast_mul,←mul_div_assoc,mul_div_mul_left _ _ hp.ne',←mul_div_assoc,mul_one,←add_div]
  exact div_le_div_of_nonneg_right ((mang_mul hd (mem_Icc.mp hw).1).trans
    (add_le_add he le_rfl)) (Nat.cast_nonneg _)

theorem gcd_mang (hq : 1 ≤ q) (n : ℕ) :
    (∑ v ∈ Icc 1 n, (q.gcd v:ℝ)*(mangoldt v/v)) ≤ divCount q*((logs q+2)*logs n) := by
  refine gcd_weight hq _ _ (fun v _ => div_nonneg (mang_nonneg _) (by positivity)) ?_
  exact fun _ hd => layer_mang (Nat.pos_of_mem_divisors hd)
    (Nat.le_of_dvd hq (Nat.dvd_of_mem_divisors hd)) _

end B22Dual
end
end UnitDualHarmonic

/- Source unit DualWindow.lean -/
section UnitDualWindow
/- Harmonic mass in any multiplicative interval of ratio Z².
   Division by a common factor does not change the ratio. -/
noncomputable section
namespace B22Dual
open Finset B22V2 B22Mob
open scoped Classical

variable {x z q d : ℕ} {s : Finset ℕ}

lemma local_harm (hx : 1 ≤ x) {b : ℕ} (h : x ≤ b) :
    (∑ i ∈ Icc x b, (1:ℝ)/i) ≤ 1+Real.log b - Real.log x := by
  induction b, h using Nat.le_induction with
  | base =>
    have hp : (1:ℝ) ≤ x := by exact_mod_cast hx
    rw [Icc_self,sum_singleton,add_sub_cancel_right]
    exact (div_le_one (by linarith)).mpr hp
  | succ b hb ih =>
    have hp : (0:ℝ) < b := by exact_mod_cast hx.trans hb
    have he := Real.log_le_sub_one_of_pos (show 0 < (b:ℝ)/(b+1) by positivity)
    rw [Real.log_div hp.ne' (by positivity)] at he
    rw [sum_Icc_succ_top (hb.trans (Nat.le_succ b)),Nat.cast_add,Nat.cast_one]
    linarith [show (b:ℝ)/(b+1)+1/(b+1)=1 by field_simp]

def ShortWindow (s : Finset ℕ) (z : ℕ) : Prop :=
  (∀ v ∈ s, 1 ≤ v) ∧ ∀ i ∈ s, ∀ j ∈ s, i ≤ z^2 * j

lemma ShortWindow.amount (hs : ShortWindow s z) (hz : 1 ≤ z) :
    (∑ v ∈ s, (1:ℝ)/v) ≤ 2*logs z := by
  by_cases h : s.Nonempty
  · let a := s.min' h
    let b := s.max' h
    have ha := hs.1 a (min'_mem _ h)
    have hh := hs.2 b (max'_mem _ h) a (min'_mem _ h)
    have hab : a ≤ b := min'_le _ _ (max'_mem _ h)
    have hp : 0 < (b:ℝ) := by exact_mod_cast ha.trans hab
    have hl := Real.log_le_log hp (by exact_mod_cast hh : (b:ℝ) ≤ (z:ℝ)^2 * a)
    have ha' : (0:ℝ)<a := by exact_mod_cast ha
    have hz' : (0:ℝ)<z := by exact_mod_cast hz
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Nat.cast_ofNat] at hl
    refine le_trans ?_ ((local_harm ha hab).trans (by unfold logs; linarith))
    exact sum_le_sum_of_subset_of_nonneg (fun i hi => mem_Icc.mpr
      ⟨min'_le _ _ hi,le_max' _ _ hi⟩) (fun _ _ _ => by positivity)
  · rw [not_nonempty_iff_eq_empty.mp h,sum_empty]
    exact mul_nonneg (by norm_num) (logs_pos _).le

lemma ShortWindow.layer (hs : ShortWindow s z) (hz : 1 ≤ z) (hd : 1 ≤ d) :
    (∑ v ∈ s, if d ∣ v then (d:ℝ)*(1/v) else 0) ≤ 2*logs z := by
  let t := s.filter (d ∣ ·)
  let f := fun v : ℕ => v/d
  have he (v : ℕ) (hv : v ∈ t) : d*f v = v := Nat.mul_div_cancel' (mem_filter.mp hv).2
  have hi : Set.InjOn f t := by
    intro v hv w hw hh
    exact (he _ hv).symm.trans ((congrArg (d*·) hh).trans (he _ hw))
  have ht : ShortWindow (t.image f) z := by
    constructor
    · intro u hu
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
      obtain ⟨hv,hdv⟩ := mem_filter.mp hv
      exact Nat.div_pos (Nat.le_of_dvd (hs.1 v hv) hdv) hd
    · intro u hu w hw
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
      apply le_of_mul_le_mul_left _ hd
      rw [he _ hi,mul_left_comm,he _ hj]
      exact hs.2 i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
  rw [←sum_filter]
  refine le_trans (le_of_eq ?_) (ht.amount hz)
  rw [sum_image hi]
  refine sum_congr rfl fun v hv => ?_
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  have hv' : (v:ℝ) = d * (f v:ℝ) := by exact_mod_cast (he v hv).symm
  rw [hv',←mul_div_assoc,mul_div_mul_left _ _ hp.ne']

theorem ShortWindow.gcd (hs : ShortWindow s z) (hz : 1 ≤ z) (hq : 1 ≤ q) :
    (∑ v ∈ s, (q.gcd v:ℝ)/v) ≤ divCount q*(2*logs z) := by
  simp_rw [div_eq_mul_one_div (↑(q.gcd _):ℝ)]
  exact gcd_weight hq _ _ (fun _ _ => by positivity) fun _ hd =>
    hs.layer hz (Nat.pos_of_mem_divisors hd)

end B22Dual
end
end UnitDualWindow

/- Source unit DualCut.lean -/
section UnitDualCut
/- Exact floor geometry, with no lower asymptotic restriction on n.
   v is the Λ-index, j the longer Möbius index and t the free factor.
   z will be a fixed power of L, rounded down. -/
noncomputable section
namespace B22Dual
open Finset B22V2 B22Mob
open scoped Classical

variable {n a v j t z : ℕ}

def band (n : ℕ) := Ioc (B₁ n) (B₂ n)
def low (n z a v : ℕ) : Prop := cap n * a * (z*v)^2 ≤ n^2
def smallV (n z a : ℕ) :=
  (Icc 1 n).filter (fun v => D n a < v ∧ low n z a v)
def eligible (n z v : ℕ) := (Icc 1 n).filter (fun j =>
  cap n * v < n*j ∧ n*j < z^2*(cap n*v))

lemma band_mem (ha : a ∈ band n) : 1 ≤ a ∧ a ≤ B₂ n :=
  ⟨(Nat.zero_le _).trans_lt (mem_Ioc.mp ha).1,(mem_Ioc.mp ha).2⟩

lemma B₂_le (hn : 1 ≤ n) : B₂ n ≤ n :=
  Nat.floor_le_of_le (Real.rpow_le_self_of_one_le (by exact_mod_cast hn) (by norm_num))

lemma cap_le (hn : 1 ≤ n) : cap n ≤ n := by
  have hr : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hx : (0:ℝ) < n := by exact_mod_cast hn
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [cap,Nat.cast_mul]
  refine (mul_le_mul (Nat.floor_le (by positivity : 0 ≤ (n:ℝ)^(1/16:ℝ)))
    (Nat.floor_le (by positivity : 0 ≤ (n:ℝ)^(111/256:ℝ))) (by positivity) (by positivity)).trans ?_
  rw [←Real.rpow_add hx]
  exact Real.rpow_le_self_of_one_le hr (by norm_num)

lemma D_range (hn : 1 ≤ n) (ha : a ∈ band n) : U n ≤ D n a ∧ D n a ≤ n := by
  have hr : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hx : (0:ℝ) < n := by exact_mod_cast hn
  refine ⟨?_,(Nat.sqrt_le_self _).trans ((Nat.div_le_self ..).trans (cap_le hn))⟩
  rw [D,Nat.le_sqrt,Nat.le_div_iff_mul_le (band_mem ha).1,cap,mul_assoc]
  refine Nat.mul_le_mul_left _ (Nat.le_floor ?_)
  rw [Nat.cast_mul]
  refine (mul_le_mul (Nat.floor_le (by positivity : 0 ≤ (n:ℝ)^(1/16:ℝ)))
    ((Nat.cast_le.mpr (band_mem ha).2).trans
      (Nat.floor_le (by positivity : 0 ≤ (n:ℝ)^(1/3:ℝ)))) (by positivity) (by positivity)).trans ?_
  rw [←Real.rpow_add hx]
  exact Real.rpow_le_rpow_of_exponent_le hr (by norm_num)

lemma eligible_window (hn : 1 ≤ n) (z v : ℕ) : ShortWindow (eligible n z v) z := by
  refine ⟨fun i hi => (mem_Icc.mp (mem_filter.mp hi).1).1,?_⟩
  intro i hi j hj
  apply le_of_mul_le_mul_left _ hn
  rw [mul_left_comm]
  exact (mem_filter.mp hi).2.2.le.trans (Nat.mul_le_mul_left _ (mem_filter.mp hj).2.1.le)

lemma small_cap (ha : 1 ≤ a) (hv : low n z a v) :
    a * D n a * z * v ≤ n := by
  have hd : D n a * D n a * a ≤ cap n :=
    (Nat.le_div_iff_mul_le ha).mp (Nat.le_sqrt.mp le_rfl)
  have hh : (a * D n a * z * v)^2 ≤ n^2 := by
    refine le_trans (le_of_eq (by ring :
      (a * D n a * z * v)^2 = D n a * D n a * a * a * (z*v)^2)) ?_
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right a hd)).trans hv
  exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by omega) hh

lemma small_count (hn : 1 ≤ n) (ha : a ∈ band n) (hz : 1 ≤ z) :
    a * D n a * z * (smallV n z a).card ≤ n := by
  have hp := Nat.mul_pos (Nat.mul_pos (band_mem ha).1 ((U_pos hn).trans (D_range hn ha).1)) hz
  rw [mul_comm,←Nat.le_div_iff_mul_le hp]
  refine (card_le_card (t := Icc 1 (n/(a*D n a*z))) ?_).trans (by simp [Nat.card_Icc])
  intro v hv
  obtain ⟨hv,_,he⟩ := mem_filter.mp hv
  exact mem_Icc.mpr ⟨(mem_Icc.mp hv).1,(Nat.le_div_iff_mul_le hp).mpr
    (by rw [mul_comm]; exact small_cap (band_mem ha).1 he)⟩

end B22Dual
end
end UnitDualCut

/- Source unit DualLive.lean -/
section UnitDualLive
/- The high-v part has a short free factor t and a short multiplicative
   interval in j for each v. No approximation is used. -/
noncomputable section
namespace B22Dual
open Finset B22V2
open scoped Classical

variable {n a v j t z : ℕ}

def live (n z v j t a : ℕ) : Prop :=
  a ∈ band n ∧ D n a < v ∧ D n a < j ∧
    a*(v*(j*t)) ≤ n ∧ ¬low n z a v

theorem live.support (h : live n z v j t a) (hv : v ∈ Icc 1 n) (hj : j ∈ Icc 1 n)
    (ht : t ∈ Icc 1 n) : j ∈ eligible n z v ∧ t ≤ z := by
  obtain ⟨ha,_,hd,hx,hl⟩ := h
  have hv' := (mem_Icc.mp hv).1
  have hj' := (mem_Icc.mp hj).1
  have ht' := (mem_Icc.mp ht).1
  have ha' := (band_mem ha).1
  have hc : cap n < a*j^2 := by
    have hh := (B22Finite.varying_truncation (C := cap n) (b := j) (d := j) ha').mp ⟨hd,hd⟩
    simpa only [min_self] using hh
  have hh : n^2 < cap n*a*(z*v)^2 := not_le.mp hl
  have hm : a*j*v*t ≤ n := le_trans (le_of_eq (by ring : a*j*v*t = a*(v*(j*t)))) hx
  have he : a*j*v ≤ n := (Nat.le_mul_of_pos_right _ ht').trans hm
  refine ⟨mem_filter.mpr ⟨hj,?_,?_⟩,?_⟩
  · refine (Nat.mul_lt_mul_of_pos_right hc hv').trans_le ?_
    exact le_trans (le_of_eq (by ring : a*j^2*v = a*j*v*j)) (Nat.mul_le_mul_right j he)
  · apply lt_of_mul_lt_mul_left _ (Nat.zero_le n)
    calc
      n * (n * j) = n^2*j := by ring
      _ < cap n*a*(z*v)^2*j := Nat.mul_lt_mul_of_pos_right hh hj'
      _ = a*j*v*(z^2*(cap n*v)) := by ring
      _ ≤ n*(z^2*(cap n*v)) := Nat.mul_le_mul_right _ he
  · have hs : n^2 < (a*j*v*z)^2 := by
      refine hh.trans_le ?_
      exact (Nat.mul_le_mul_right ((z*v)^2) (Nat.mul_le_mul_right a hc.le)).trans
        (le_of_eq (by ring))
    have hh' : n < a*j*v*z :=
      lt_of_not_ge (fun h => (not_le.mpr hs) (Nat.pow_le_pow_left h _))
    exact le_of_mul_le_mul_left (hm.trans hh'.le) (Nat.mul_pos (Nat.mul_pos ha' hj') hv')

lemma high_mono (h : ¬low n z a v) {b : ℕ} (hab : a ≤ b) : ¬low n z b v := by
  intro hh
  exact h ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hab)).trans hh)

lemma upperD_mono {b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : D n b ≤ D n a :=
  Nat.sqrt_le_sqrt (Nat.div_le_div_left hab ha)

lemma live_interval (n z v j t : ℕ) (P : ℕ → Prop) (hP : IntervalOn P) :
    IntervalOn (fun a => live n z v j t a ∧ P (a*(v*(j*t)))) := by
  intro a b c hab hbc ha hc
  obtain ⟨⟨ha₀,ha₁,ha₂,_,ha₃⟩,ha₄⟩ := ha
  obtain ⟨⟨hc₀,_,_,hc₁,_⟩,hc₂⟩ := hc
  have hd := upperD_mono (n := n) (band_mem ha₀).1 hab
  exact ⟨⟨mem_Ioc.mpr ⟨(mem_Ioc.mp ha₀).1.trans_le hab,hbc.trans (mem_Ioc.mp hc₀).2⟩,
    hd.trans_lt ha₁,hd.trans_lt ha₂,(Nat.mul_le_mul_right _ hbc).trans hc₁,high_mono ha₃ hab⟩,
    hP (Nat.mul_le_mul_right _ hab) (Nat.mul_le_mul_right _ hbc) ha₄ hc₂⟩

end B22Dual
end
end UnitDualLive

/- Source unit DualFactors.lean -/
section UnitDualFactors
/- Exact finite reindexing of divisors. The outer summation boxes
   are deliberately rectangular so that all exchanges are finite. -/
noncomputable section
namespace B22Dual
open Finset B22V2 B22Mob
open scoped Classical

lemma swap_factors (n : ℕ) (F : ℕ → ℕ → ℂ) :
    (∑ m ∈ Icc 1 n, ∑ j ∈ m.divisors, F j (m/j)) =
      ∑ j ∈ Icc 1 n, ∑ t ∈ Icc 1 n, if j*t ≤ n then F j t else 0 := by
  have he (m : ℕ) (hm : m ∈ Icc 1 n) :
      (∑ j ∈ m.divisors, F j (m/j)) =
        ∑ j ∈ Icc 1 n, if j ∣ m then F j (m/j) else 0 := by
    rw [←sum_filter,div_filter hm]
  rw [sum_congr rfl he,sum_comm]
  refine sum_congr rfl fun j hj => ?_
  have hp := (mem_Icc.mp hj).1
  have hh : (Icc 1 n).filter (fun t => j*t ≤ n) = Icc 1 (n/j) := by
    ext t
    rw [mem_filter,mem_Icc,mem_Icc,Nat.le_div_iff_mul_le hp,mul_comm t]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(Nat.le_mul_of_pos_left _ hp).trans h.2⟩,h.2⟩⟩
  rw [multiples n j hp (fun m => F j (m/j)),←sum_filter,hh]
  simp only [Nat.mul_div_cancel_left _ hp]

lemma triple (n : ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℂ) :
    (∑ m ∈ Icc 1 n, ∑ j ∈ m.divisors, ∑ v ∈ (m/j).divisors, F m j v (m/j/v)) =
      ∑ v ∈ Icc 1 n, ∑ j ∈ Icc 1 n, ∑ t ∈ Icc 1 n,
        if v*(j*t) ≤ n then F (v*(j*t)) j v t else 0 := by
  have he (m : ℕ) (_ : m ∈ Icc 1 n) :
      (∑ j ∈ m.divisors, ∑ v ∈ (m/j).divisors, F m j v (m/j/v)) =
        ∑ j ∈ m.divisors, ∑ v ∈ (m/j).divisors, F (j*(m/j)) j v (m/j/v) := by
    exact sum_congr rfl fun j hj => by rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hj)]
  rw [sum_congr rfl he,swap_factors n (fun j r => ∑ v ∈ r.divisors, F (j*r) j v (r/v))]
  rw [sum_comm (f := fun v j => ∑ t ∈ Icc 1 n,
    if v*(j*t) ≤ n then F (v*(j*t)) j v t else 0)]
  refine sum_congr rfl fun j hj => ?_
  have hf (r : ℕ) (_ : r ∈ Icc 1 n) :
      (if j*r ≤ n then ∑ v ∈ r.divisors, F (j*r) j v (r/v) else 0) =
        ∑ v ∈ r.divisors, if j*(v*(r/v)) ≤ n then F (j*(v*(r/v))) j v (r/v) else 0 := by
    rw [ite_sum_zero]
    exact sum_congr rfl fun v hv => by rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hv)]
  rw [sum_congr rfl hf,swap_factors n (fun v t => if j*(v*t) ≤ n then F (j*(v*t)) j v t else 0)]
  refine sum_congr rfl fun v _ => sum_congr rfl fun t _ => ?_
  rw [mul_left_comm v j]
  by_cases h : v*t ≤ n
  · rw [ite_eq_left h]
  · rw [ite_eq_right h,ite_eq_right (fun hh => h ((Nat.le_mul_of_pos_left _
      (mem_Icc.mp hj).1).trans hh))]

end B22Dual
end
end UnitDualFactors

/- Source unit DualSeries.lean -/
section UnitDualSeries
/- Work with linear forms against a test of the physical coordinate
   x and the short label a. No ratio factor is removed in this change
   of variables. -/
noncomputable section
namespace B22Dual
open Finset B22V2 B22Mob B22Fifth
open scoped Classical

abbrev Test := ℕ → ℕ → ℂ

def probe (n q : ℕ) (τ : ℝ) (u : Test) (a m : ℕ) : ℂ :=
  leading n q τ m a * u (a*m) a
def series (n q : ℕ) (τ : ℝ) (u : Test) :=
  ∑ i ∈ sites n, val n (leading n q τ) i * u (coord i) i.2

def innerTerm (n q : ℕ) (τ : ℝ) (u : Test) (v j t : ℕ) :=
  ((mu j*mangoldt v:ℝ):ℂ) * ∑ a ∈ band n, if
    D n a < v ∧ D n a < j ∧ a*(v*(j*t)) ≤ n then probe n q τ u a (v*(j*t)) else 0

variable {n m a : ℕ}

lemma extended_box (n : ℕ) (f : ℕ → ℕ → ℂ) :
    (∑ i ∈ sites n, f i.1 i.2) =
    ∑ m ∈ Icc 1 n, ∑ a ∈ band n,
      if U n < m ∧ a*m ≤ n then f m a else 0 := by
  let s := (Icc 1 n).filter (fun m => U n < m)
  have hm : mRange n ⊆ s := by
    intro m hm
    exact mem_filter.mpr ⟨mem_Icc.mpr (mRange_mem hm),(mem_Ioc.mp hm).1⟩
  rw [sites,sum_sigma]
  have h' : (∑ m ∈ mRange n, ∑ a ∈ aRange n m, f m a) =
      ∑ m ∈ s, ∑ a ∈ aRange n m, f m a := by
    refine sum_subset hm ?_
    intro m he h
    refine sum_eq_zero fun a ha => False.elim (h (mem_Ioc.mpr ⟨(mem_filter.mp he).2,?_⟩))
    have hp := (mem_Icc.mp (mem_filter.mp he).1).1
    have hm' := (mem_Icc.mp (mem_filter.mp he).1).2
    have he := (aRange_mem ha).2
    by_cases hn : n = 0
    · exact False.elim (by omega)
    exact (Nat.le_div_iff_mul_le (B₁_pos (Nat.pos_of_ne_zero hn))).mpr
      (by rw [mul_comm]; exact (Nat.mul_le_mul_right _ (mem_Ioc.mp ha).1.le).trans he)
  rw [h']
  unfold s
  rw [sum_filter]
  refine sum_congr rfl fun m hm => ?_
  have hp := (mem_Icc.mp hm).1
  have he : aRange n m = (band n).filter (fun a => a*m ≤ n) := by
    ext a
    simp only [band,aRange,mem_filter,mem_Ioc,le_min_iff,Nat.le_div_iff_mul_le hp,and_assoc]
  rw [he,sum_filter,ite_sum_zero]
  simp only [ite_and]

lemma divisors_first (hn : 1 ≤ n) (q : ℕ) (τ : ℝ) (u : Test) :
    series n q τ u = ∑ m ∈ Icc 1 n, ∑ j ∈ m.divisors, ∑ v ∈ (m/j).divisors,
      ((mu j*mangoldt v:ℝ):ℂ) * ∑ a ∈ band n, if
        D n a < v ∧ D n a < j ∧ a*m ≤ n then probe n q τ u a m else 0 := by
  unfold series B22Fifth.val coord
  rw [extended_box n (fun m a => (R n a m:ℂ) * leading n q τ m a * u (a*m) a)]
  refine sum_congr rfl fun m hm => ?_
  simp only [rest_expand,Complex.ofReal_sum,sum_mul,ite_sum_zero]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun a ha => ?_
  by_cases hd : D n a < j
  · have he := ((D_range hn ha).1.trans_lt hd).trans_le
      (Nat.le_of_dvd (mem_Icc.mp hm).1 (Nat.dvd_of_mem_divisors hj))
    by_cases hv : D n a < v <;> by_cases hx : a*m ≤ n <;>
      simp [he,hd,hv,hx,probe,mul_assoc]
  · simp [hd]

theorem series_eq (hn : 1 ≤ n) (q : ℕ) (τ : ℝ) (u : Test) :
    series n q τ u =
    ∑ v ∈ Icc 1 n, ∑ j ∈ Icc 1 n, ∑ t ∈ Icc 1 n, innerTerm n q τ u v j t := by
  rw [divisors_first hn]
  rw [triple n (fun m j v _ => ((mu j*mangoldt v:ℝ):ℂ) * ∑ a ∈ band n,
    if D n a < v ∧ D n a < j ∧ a*m ≤ n then probe n q τ u a m else 0)]
  refine sum_congr rfl fun v _ => sum_congr rfl fun j _ => sum_congr rfl fun t _ => ?_
  by_cases h : v*(j*t) ≤ n
  · exact ite_eq_left h
  · rw [ite_eq_right h,innerTerm]
    refine Eq.symm (mul_eq_zero_of_right _ (sum_eq_zero ?_))
    intro a ha
    exact ite_eq_right (fun hh => h ((Nat.le_mul_of_pos_left _ (band_mem ha).1).trans hh.2.2))

end B22Dual
end
end UnitDualSeries

/- Source unit DualSplit.lean -/
section UnitDualSplit
/- Split at cap·a·(zv)² = n². The high side keeps the short
   variable innermost, the low side exposes m = v(jt). -/
noncomputable section
namespace B22Dual
open Finset B22V2 B22Mob
open scoped Classical

def upperTerm (n z q : ℕ) (τ : ℝ) (u : Test) (v j t : ℕ) :=
  ((mu j*mangoldt v:ℝ):ℂ) * ∑ a ∈ band n, if live n z v j t a
    then probe n q τ u a (v*(j*t)) else 0
def highPart (n z q : ℕ) (τ : ℝ) (u : Test) :=
  ∑ v ∈ Icc 1 n, ∑ j ∈ Icc 1 n, ∑ t ∈ Icc 1 n, upperTerm n z q τ u v j t

def onGrid (n q : ℕ) (τ : ℝ) (u : Test) (a v r : ℕ) :=
  if a*(v*r) ≤ n then probe n q τ u a (v*r) else 0
def fixedJ (n q : ℕ) (τ : ℝ) (u : Test) (a v j : ℕ) :=
  (mu j:ℂ) * ∑ t ∈ Icc 1 n, onGrid n q τ u a v (j*t)
def fixedV (n q : ℕ) (τ : ℝ) (u : Test) (a v : ℕ) :=
  (mangoldt v:ℂ) * ∑ j ∈ Icc 1 n, if D n a < j then fixedJ n q τ u a v j else 0
def lowPart (n z q : ℕ) (τ : ℝ) (u : Test) :=
  ∑ a ∈ band n, ∑ v ∈ smallV n z a, fixedV n q τ u a v

lemma rearrange (s b : Finset ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℂ) :
    (∑ v ∈ s, ∑ j ∈ s, ∑ t ∈ s, ∑ a ∈ b, f v j t a) =
    ∑ a ∈ b, ∑ v ∈ s, ∑ j ∈ s, ∑ t ∈ s, f v j t a := by
  rw [sum_comm (s := b)]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm (s := b)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem split_series (n z q : ℕ) (τ : ℝ) (u : Test) (hn : 1 ≤ n) :
    series n q τ u = highPart n z q τ u + lowPart n z q τ u := by
  rw [series_eq hn,highPart,lowPart]
  simp only [smallV,sum_filter,fixedV,fixedJ,ite_sum_zero,mul_sum]
  rw [←rearrange]
  simp only [←sum_add_distrib,innerTerm,upperTerm,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun v _ => sum_congr rfl fun j _ => sum_congr rfl fun t _ =>
    sum_congr rfl fun a ha => ?_
  simp only [live,ha,true_and,onGrid,Complex.ofReal_mul]
  by_cases h : low n z a v
  · simp only [h,not_true_eq_false,and_false,ite_false,zero_add,mul_zero,and_true]
    by_cases hv : D n a < v <;> by_cases hj : D n a < j <;>
      by_cases he : a*(v*(j*t)) ≤ n <;> simp [hv,hj,he]
    ring
  · simp [h]

end B22Dual
end
end UnitDualSplit

/- Source unit DualSlice.lean -/
section UnitDualSlice
/- Two tests of the large-v form. Its mass is estimated on every
   bounded test, its oscillatory sum only on a physical interval
   cut by the actual strict ratio condition. -/
noncomputable section
namespace B22Dual
open Finset B22V2 B22Mob B22Fifth
open scoped Classical

def mask (n b : ℕ) (P : ℕ → Prop) : Test := fun x a =>
  if P x ∧ apart n a b then 1 else 0

def bounded (u : Test) (B : ℝ) := ∀ x a, ‖u x a‖ ≤ B

def slice (n z q : ℕ) (τ : ℝ) (u : Test) (v j t : ℕ) :=
  ∑ a ∈ B22Dual.band n, if live n z v j t a then probe n q τ u a (v*(j*t)) else 0

variable {n q b z v j t a : ℕ} {τ B : ℝ} {u : Test}

lemma live.mrange (h : live n z v j t a) (hn : 1 ≤ n) (hj : 1 ≤ j) (ht : 1 ≤ t) :
    v*(j*t) ∈ mRange n := by
  obtain ⟨ha,hv,_,hx,_⟩ := h
  refine mem_Ioc.mpr ⟨((D_range hn ha).1.trans_lt hv).trans_le
    (Nat.le_mul_of_pos_right _ (Nat.mul_pos hj ht)),?_⟩
  rw [Nat.le_div_iff_mul_le (B₁_pos hn),mul_comm]
  exact (Nat.mul_le_mul_right _ (mem_Ioc.mp ha).1.le).trans hx

lemma slice_abs (hu : bounded u B) (n z q : ℕ) (τ : ℝ) (hm : 1 ≤ v*(j*t)) :
    ‖slice n z q τ u v j t‖ ≤ B22Fifth.amp n q (v*(j*t)) * B := by
  let s := (B22Dual.band n).filter (live n z v j t)
  have hs : s.card ≤ n/(v*(j*t)) := by
    refine (card_le_card (t := Icc 1 (n/(v*(j*t)))) ?_).trans (by simp [Nat.card_Icc])
    intro a ha
    obtain ⟨ha,h⟩ := mem_filter.mp ha
    exact mem_Icc.mpr ⟨(band_mem ha).1,(Nat.le_div_iff_mul_le hm).mpr h.2.2.2.1⟩
  have hB := (norm_nonneg _).trans (hu 1 1)
  rw [slice,←sum_filter,B22Fifth.amp]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (|average n q (v*(j*t))| * B)
    (fun a _ => ?_)).trans ?_)
  · simp only [probe,leading,norm_mul,Complex.norm_real,Real.norm_eq_abs,E_norm,mul_one]
    exact mul_le_mul_of_nonneg_left (hu _ _) (abs_nonneg _)
  · rw [nsmul_eq_mul,←mul_assoc,mul_comm _ |average n q (v*(j*t))|]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((Nat.cast_le.mpr hs).trans Nat.cast_div_le) (abs_nonneg _)) hB

lemma band_live (hn : 1 ≤ n) (hj : 1 ≤ j) (ht : 1 ≤ t) (hτ : 2*|τ| ≤ B₁ n)
    (nq : ℕ) (P : ℕ → Prop) (hp : IntervalOn P)
    (hs : ∀ a, P a → live n z v j t a) :
    ‖∑ a ∈ B22Dual.band n, if P a then leading n nq τ (v*(j*t)) a else 0‖ ≤
      2*B22Fifth.amp n nq (v*(j*t))/(1+|τ|) := by
  rw [←sum_filter]
  let s := (B22Dual.band n).filter P
  change ‖∑ a ∈ s, leading n nq τ (v*(j*t)) a‖ ≤ _
  by_cases h : s.Nonempty
  · let r := s.max' h
    have he := hs r (mem_filter.mp (max'_mem _ h)).2
    have hi (a : ℕ) : a ∈ s ↔ P a :=
      ⟨fun hh => (mem_filter.mp hh).2,fun hh => mem_filter.mpr ⟨(hs _ hh).1,hh⟩⟩
    have hc : IntervalOn (· ∈ s) := by
      intro a b c h₁ h₂ ha hc
      exact (hi _).mpr (hp h₁ h₂ ((hi _).mp ha) ((hi _).mp hc))
    rw [interval_eq h (fun _ ha => (band_mem (mem_filter.mp ha).1).1) hc]
    exact (seg_main hn (he.mrange hn hj ht) hτ nq).2 _ _ he.2.2.2.1
  · rw [not_nonempty_iff_eq_empty.mp h,sum_empty,norm_zero]
    unfold B22Fifth.amp
    positivity

lemma slice_mask (hn : 1 ≤ n) (hj : 1 ≤ j) (ht : 1 ≤ t)
    (hτ : 2*|τ| ≤ B₁ n) (q b : ℕ) {P : ℕ → Prop} (hP : IntervalOn P) :
    ‖slice n z q τ (mask n b P) v j t‖ ≤
      B22Fifth.amp n q (v*(j*t)) * (4/(1+|τ|)) := by
  let base := fun a => live n z v j t a ∧ P (a*(v*(j*t)))
  have hbase : IntervalOn base := live_interval _ _ _ _ _ _ hP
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
  have hu := band_live hn hj ht hτ q lo hlo (fun _ h => h.1.1)
  have hv := band_live hn hj ht hτ q hi hhi (fun _ h => h.1.1)
  refine le_trans ?_ ((add_le_add hu hv).trans (le_of_eq (by ring)))
  refine le_trans (le_of_eq ?_) (norm_add_le _ _)
  rw [←sum_add_distrib]
  refine congrArg _ (sum_congr rfl fun a _ => ?_)
  simp only [probe,mask,lo,hi,base,apart]
  by_cases hl : live n z v j t a
  · by_cases hh : cutRatio n * (a:ℝ) < b
    · simp [hl,hh,apart_exclusive _ _ _ hh]
    · simp [hl,hh]
  · simp [hl]

end B22Dual
end
end UnitDualSlice

/- Source unit DualMass.lean -/
section UnitDualMass
/- Splitting the gcd across the three factors, then using the two
   restricted harmonic ranges on the large-v side. -/
noncomputable section
namespace B22Dual
open Finset B22V2 B22Mob
open scoped Classical

variable {k n q z v j t : ℕ} {C B : ℝ} {τ : ℝ} {u : Test}

lemma gcd_factor (q x y : ℕ) (hq : 1 ≤ q) :
    (q.gcd (x*y):ℝ) ≤ (q.gcd x:ℝ)*q.gcd y := by
  obtain ⟨i,j,hi,hj,he⟩ := Nat.dvd_mul.mp (Nat.gcd_dvd_right q (x*y))
  have h : i*j ∣ q := he ▸ Nat.gcd_dvd_left q (x*y)
  have hi' := Nat.dvd_gcd (dvd_trans (dvd_mul_right i j) h) hi
  have hj' := Nat.dvd_gcd (dvd_trans (dvd_mul_left j i) h) hj
  have hp := Nat.gcd_pos_of_pos_left x hq
  have hp' := Nat.gcd_pos_of_pos_left y hq
  rw [←he,Nat.cast_mul]
  exact_mod_cast Nat.mul_le_mul (Nat.le_of_dvd hp hi') (Nat.le_of_dvd hp' hj')

def vWeight (q v : ℕ) := (q.gcd v:ℝ) * (mangoldt v/v)
def jWeight (q j : ℕ) := (q.gcd j:ℝ)/j

lemma vWeight_nn (q v : ℕ) : 0 ≤ vWeight q v :=
  mul_nonneg (Nat.cast_nonneg _) (div_nonneg (mang_nonneg _) (Nat.cast_nonneg _))

lemma jWeight_nn (q j : ℕ) : 0 ≤ jWeight q j := by unfold jWeight; positivity

def highBase (k n q z : ℕ) (C : ℝ) : ℝ :=
  (n:ℝ) * amp k n q C / q *
    (divCount q*((logs q+2)*logs n) * (divCount q*(2*logs z) * (divCount q*logs z)))

lemma Data.high_nn (h : Data k n q C) (z : ℕ) : 0 ≤ highBase k n q z C := by
  have := h.positive
  have := divCount_pos h.hq
  have := logs_pos q
  have := logs_pos n
  have := logs_pos z
  unfold highBase
  positivity

lemma Data.weight (h : Data k n q C) (v j t : ℕ) :
    mangoldt v * B22Fifth.amp n q (v*(j*t)) ≤
      (n:ℝ) * amp k n q C / q * (vWeight q v * (jWeight q j * jWeight q t)) := by
  have he := (gcd_factor q v (j*t) h.hq).trans
    (mul_le_mul_of_nonneg_left (gcd_factor q j t h.hq) (Nat.cast_nonneg _))
  have hp := (h.mean (v*(j*t))).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he h.positive.le) (Nat.cast_nonneg _))
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hp (by positivity : (0:ℝ) ≤ (n:ℝ)/(v*(j*t):ℕ)))
    (mang_nonneg v)).trans (le_of_eq ?_)
  simp only [vWeight,jWeight,Nat.cast_mul,div_eq_mul_inv,mul_inv_rev]
  ring

lemma shrink {s r : Finset ℕ} {f g : ℕ → ℝ}
    (hn : ∀ i, 0 ≤ g i)
    (hl : ∀ i ∈ s, f i ≤ g i) (hz : ∀ i ∈ s, i ∉ r → f i = 0) :
    (∑ i ∈ s, f i) ≤ ∑ i ∈ r, g i := by
  calc
    _ = ∑ i ∈ s ∩ r, f i :=
      (sum_subset inter_subset_left (fun i hi h => hz i hi fun hh => h (mem_inter.mpr ⟨hi,hh⟩))).symm
    _ ≤ ∑ i ∈ s ∩ r, g i := sum_le_sum fun i hi => hl i (mem_inter.mp hi).1
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right (fun i _ _ => hn i)

lemma upper_zero (hv : v ∈ Icc 1 n) (hj : j ∈ Icc 1 n) (ht : t ∈ Icc 1 n)
    (h : ¬ (j ∈ eligible n z v ∧ t ≤ z)) :
    upperTerm n z q τ u v j t = 0 := by
  rw [upperTerm,sum_eq_zero,mul_zero]
  exact fun a _ => ite_eq_right fun he => h (he.support hv hj ht)

lemma upper_shrink (hv : v ∈ Icc 1 n) (hB : 0 ≤ B)
    (h : ∀ j ∈ Icc 1 n, ∀ t ∈ Icc 1 n, ‖upperTerm n z q τ u v j t‖ ≤
      B * (jWeight q j * jWeight q t)) (hz : 1 ≤ z) (hq : 1 ≤ q) :
    ‖∑ j ∈ Icc 1 n, ∑ t ∈ Icc 1 n, upperTerm n z q τ u v j t‖ ≤
      B * (divCount q*(2*logs z) * (divCount q*logs z)) := by
  have hn := (mem_Icc.mp hv).1.trans (mem_Icc.mp hv).2
  have he := (eligible_window hn z v).gcd hz hq
  have hu := gcd_harm hq z
  have hp := mul_le_mul he hu (sum_nonneg (fun i _ => jWeight_nn _ i))
    (mul_nonneg (divCount_nonneg _) (mul_nonneg (by norm_num) (logs_pos _).le))
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hp hB))
  rw [sum_mul,mul_sum]
  refine shrink (fun i => mul_nonneg hB (mul_nonneg (jWeight_nn q i)
    (sum_nonneg (fun i _ => jWeight_nn q i)))) ?_ ?_
  · intro j hj
    rw [mul_sum,mul_sum]
    refine (norm_sum_le _ _).trans (shrink
      (fun i => mul_nonneg hB (mul_nonneg (jWeight_nn q j) (jWeight_nn q i))) (h j hj) ?_)
    intro t ht ht'
    rw [upper_zero hv hj ht (fun hh => ht' (mem_Icc.mpr ⟨(mem_Icc.mp ht).1,hh.2⟩)),norm_zero]
  · intro j hj hj'
    rw [sum_eq_zero fun t ht => upper_zero hv hj ht (fun hh => hj' hh.1),norm_zero]

end B22Dual
end
end UnitDualMass

/- Source unit DualHigh.lean -/
section UnitDualHigh
/- Large-v bounds on arbitrary bounded tests and on the oscillating
   interval test. The leading factor 1/q survives the convolution. -/
noncomputable section
namespace B22Dual
open Finset B22V2 B22Mob
open scoped Classical

variable {k n q z v j t : ℕ} {C B : ℝ} {τ : ℝ} {u : Test}

lemma Data.large (h : Data k n q C) (hz : 1 ≤ z) (hB : 0 ≤ B)
    (hs : ∀ v ∈ Icc 1 n, ∀ j ∈ Icc 1 n, ∀ t ∈ Icc 1 n,
    ‖slice n z q τ u v j t‖ ≤ B22Fifth.amp n q (v*(j*t)) * B) :
    ‖highPart n z q τ u‖ ≤ highBase k n q z C * B := by
  let T := n * amp k n q C / (q:ℝ)
  have hp : 0 ≤ T := div_nonneg (mul_nonneg (Nat.cast_nonneg _) h.positive.le) (Nat.cast_nonneg _)
  let F := divCount q*(2*logs z) * (divCount q*logs z)
  have hf : 0 ≤ F := by
    have := divCount_nonneg q
    have := logs_pos z
    unfold F
    positivity
  rw [highPart]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ v ∈ Icc 1 n, (T*B*vWeight q v) * F := by
      refine sum_le_sum fun v hv => upper_shrink hv
        (mul_nonneg (mul_nonneg hp hB) (vWeight_nn q v)) ?_ hz h.hq
      intro j hj t ht
      have ha : |mu j * mangoldt v| ≤ mangoldt v := by
        rw [abs_mul,abs_of_nonneg (mang_nonneg _)]
        exact mul_le_of_le_one_left (mang_nonneg _) (mu_le j)
      rw [upperTerm,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      refine (mul_le_mul ha (hs v hv j hj t ht) (norm_nonneg _) (mang_nonneg _)).trans ?_
      rw [←mul_assoc]
      refine (mul_le_mul_of_nonneg_right (h.weight v j t) hB).trans (le_of_eq ?_)
      unfold T
      ring
    _ ≤ _ := by
      rw [←sum_mul,←mul_sum]
      refine (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (gcd_mang h.hq n) (mul_nonneg hp hB)) hf).trans
        (le_of_eq ?_)
      unfold F T highBase
      ring

lemma Data.high_abs (h : Data k n q C) (hz : 1 ≤ z) (hu : bounded u B) (τ : ℝ) :
    ‖highPart n z q τ u‖ ≤ highBase k n q z C * B := by
  refine h.large hz ((norm_nonneg _).trans (hu 1 1)) fun v hv j hj t ht =>
    slice_abs hu n z q τ ?_
  exact Nat.mul_pos (mem_Icc.mp hv).1 (Nat.mul_pos (mem_Icc.mp hj).1 (mem_Icc.mp ht).1)

lemma Data.high_mask (h : Data k n q C) (hz : 1 ≤ z)
    (hτ : 2*|τ| ≤ B₁ n) (b : ℕ) {P : ℕ → Prop} (hP : IntervalOn P) :
    ‖highPart n z q τ (mask n b P)‖ ≤ highBase k n q z C * (4/(1+|τ|)) :=
  h.large hz (by positivity) fun _ _ _ hj _ ht =>
    slice_mask h.hn (mem_Icc.mp hj).1 (mem_Icc.mp ht).1 hτ _ _ hP

end B22Dual
end
end UnitDualHigh

/- Source unit DualCancel.lean -/
section UnitDualCancel
/- The small-v range can be completed at the Möbius index exactly.
   The residual unit term is kept until the error estimate. -/
noncomputable section
namespace B22Dual
open Finset B22V2 B22Mob B22Fifth
open scoped Classical

variable {n q z a v : ℕ} {τ : ℝ} {u : Test}

lemma grid_cancel (hn : 1 ≤ n) (g : ℕ → ℂ) (hg : ∀ r, n < r → g r = 0) :
    ∑ j ∈ Icc 1 n, (mu j:ℂ)*∑ t ∈ Icc 1 n, g (j*t) = g 1 := by
  have he (m : ℕ) (_ : m ∈ Icc 1 n) :
      (∑ j ∈ m.divisors, (mu j:ℂ)*g (j*(m/j))) = if m = 1 then g m else 0 := by
    have hh := DFunLike.congr_fun (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ)) m
    rw [ArithmeticFunction.coe_mul_zeta_apply,ArithmeticFunction.one_apply] at hh
    change (∑ j ∈ m.divisors, mu j) = if m = 1 then 1 else 0 at hh
    rw [sum_congr rfl (fun j hj => congrArg ((mu j:ℂ)*·)
      (congrArg g (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hj)))),
      ←sum_mul,←Complex.ofReal_sum,hh]
    split <;> simp
  have hh (j t : ℕ) :
      (if j*t ≤ n then (mu j:ℂ)*g (j*t) else 0) = (mu j:ℂ)*g (j*t) := by
    split
    · rfl
    · rename_i h
      rw [hg _ (lt_of_not_ge h),mul_zero]
  have e := swap_factors n (fun j t => (mu j:ℂ)*g (j*t))
  simp only [hh] at e
  simp only [mul_sum]
  rw [←e,sum_congr rfl he]
  simp [hn]

lemma complete_grid (hn : 1 ≤ n) (ha : a ∈ B22Dual.band n) (hv : 1 ≤ v)
    (q : ℕ) (τ : ℝ) (u : Test) :
    fixedV n q τ u a v =
      (mangoldt v:ℂ)*(onGrid n q τ u a v 1 - ∑ j ∈ Icc 1 (D n a), fixedJ n q τ u a v j) := by
  have he : (∑ j ∈ Icc 1 n, fixedJ n q τ u a v j) = onGrid n q τ u a v 1 := by
    apply grid_cancel hn
    intro r hr
    exact ite_eq_right (not_le.mpr (hr.trans_le ((Nat.le_mul_of_pos_left _ hv).trans
      (Nat.le_mul_of_pos_left _ (band_mem ha).1))))
  have hm : (Icc 1 n).filter (fun j => j ≤ D n a) = Icc 1 (D n a) := by
    ext i
    simp only [mem_filter,mem_Icc]
    have := (D_range hn ha).2
    omega
  rw [fixedV,←he,←hm,sum_filter,←sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  by_cases h : D n a < j
  · simp [h,not_le.mpr h]
  · simp [h,not_lt.mp h]

end B22Dual
end
end UnitDualCancel

/- Source unit DualGrid.lean -/
section UnitDualGrid
/- Rounding a physical arithmetic progression to its density.
   The error is independent of its modulus, of the endpoints and of
   the number of multiples in the interval. -/
noncomputable section
namespace B22Dual
open Finset B22V2 B22Mob
open scoped Classical

variable {n l r N : ℕ} {τ : ℝ}

def delta (N i : ℕ) : ℂ :=
  if i = 0 then 0 else (if N ∣ i then 1 else 0) - 1 / (N:ℂ)

lemma delta_prefix (hN : 1 ≤ N) (r : ℕ) :
    ‖∑ i ∈ range (r+1), delta N i‖ ≤ 1 := by
  have hs : range (r+1) = insert 0 (Icc 1 r) := by ext x; simp; omega
  rw [hs,sum_insert (by simp),show delta N 0 = 0 by simp [delta],zero_add]
  have hh (i : ℕ) (hi : i ∈ Icc 1 r) : delta N i =
      (if N ∣ i then 1 else 0) - 1 / (N:ℂ) := ite_eq_right (Nat.ne_of_gt (mem_Icc.mp hi).1)
  rw [sum_congr rfl hh,sum_sub_distrib,multiples r N hN (fun _ => (1:ℂ))]
  simp only [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,mul_one,mul_one_div]
  have h := div_round r N hN
  rw [abs_sub_comm] at h
  rw [←Real.norm_eq_abs,←Complex.norm_real] at h
  simpa using h

theorem progress_error (hN : 1 ≤ N) (hn : 1 ≤ n) (hr : r ≤ n) (l : ℕ) (τ : ℝ) :
    ‖(∑ i ∈ Ioc l r, if N ∣ i then E ((i:ℝ)*τ/n) else 0) -
      (1/(N:ℂ))*∑ i ∈ Ioc l r, E ((i:ℝ)*τ/n)‖ ≤ 2+4*Real.pi*|τ| := by
  let v := E (τ/n)
  have hv : ‖v‖ = 1 := E_norm _
  have hv' (i : ℕ) : ‖v^i‖ ≤ 1 := by simp [norm_pow,hv]
  have hd (i : ℕ) : ‖v^(i+1) - v^i‖ ≤ ‖v-1‖ := by
    rw [pow_succ,← mul_sub_one,norm_mul,norm_pow,hv,one_pow,one_mul]
  have h := abel_bound (l := l) (r := r) (f := fun i => v^i) zero_le_one
    (norm_nonneg (v-1)) hv' hd (fun i _ => delta_prefix hN i)
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hτ : r * ‖v-1‖ ≤ 4*Real.pi*|τ| := by
    apply (mul_le_mul_of_nonneg_left (E_small _) (Nat.cast_nonneg r)).trans
    rw [abs_div,abs_of_pos hp]
    calc
      _ = (4*Real.pi*|τ|) * ((r:ℝ)/n) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one hp).mpr (Nat.cast_le.mpr hr))
  rw [mul_one] at h
  refine (le_of_eq (congrArg norm ?_)).trans (h.trans (add_le_add_right hτ _))
  rw [mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hi0 : i ≠ 0 := Nat.ne_of_gt ((Nat.zero_le l).trans_lt (mem_Ioc.mp hi).1)
  simp only [delta,hi0,ite_false,v,E_pow,mul_div_assoc]
  split <;> ring

end B22Dual
end
end UnitDualGrid

/- Source unit DualDom.lean -/
section UnitDualDom
/- The averaged physical sum and the discrete sampled sum. Holding
   the label a fixed leaves a single interval for the coordinate x. -/
noncomputable section
namespace B22Dual
open Finset B22V2 B22Mob
open scoped Classical

variable {n a N b : ℕ} {τ B : ℝ} {P : ℕ → Prop} {u : Test}

def pace (n : ℕ) (τ : ℝ) (u : Test) (a x : ℕ) := E ((x:ℝ)*τ/n) * u x a
def dom (n : ℕ) (τ : ℝ) (u : Test) (a : ℕ) := ∑ x ∈ Icc 1 n, pace n τ u a x
def sampled (n : ℕ) (τ : ℝ) (u : Test) (a N : ℕ) :=
  ∑ x ∈ Icc 1 n, if N ∣ x then pace n τ u a x else 0

lemma dom_abs (hu : bounded u B) (n a : ℕ) (τ : ℝ) :
    ‖dom n τ u a‖ ≤ n * B := by
  refine (norm_sum_le _ _).trans ?_
  have hf (x : ℕ) (_ : x ∈ Icc 1 n) : ‖pace n τ u a x‖ ≤ B := by
    rw [pace,norm_mul,E_norm,one_mul]
    exact hu x a
  simpa [Nat.card_Icc] using sum_le_sum hf

lemma show_window (hP : IntervalOn P) (n a b : ℕ) :
    ∃ l r : ℕ, r ≤ n ∧ (Icc 1 n).filter (fun x => P x ∧ apart n a b) = Ioc l r := by
  let s := (Icc 1 n).filter (fun x => P x ∧ apart n a b)
  by_cases h : s.Nonempty
  · refine ⟨s.min' h-1,s.max' h,(mem_Icc.mp (mem_filter.mp (s.max'_mem h)).1).2,
      interval_eq h (fun x hx => (mem_Icc.mp (mem_filter.mp hx).1).1) ?_⟩
    intro x y z hxy hyz hx hz
    obtain ⟨hx,hpx,hg⟩ := mem_filter.mp hx
    obtain ⟨hz,hpz,_⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hx).1.trans hxy,
      hyz.trans (mem_Icc.mp hz).2⟩,hP hxy hyz hpx hpz,hg⟩
  · exact ⟨0,0,Nat.zero_le n,(not_nonempty_iff_eq_empty.mp h).trans (by simp)⟩

lemma dom_mask (hn : 1 ≤ n) (hτ : 2*|τ| ≤ B₁ n) (hP : IntervalOn P) (a b : ℕ) :
    ‖dom n τ (mask n b P) a‖ ≤ (n:ℝ) * (4/(1+|τ|)) := by
  obtain ⟨l,r,hr,he⟩ := show_window hP n a b
  simp only [dom,pace,mask,mul_ite,mul_one,mul_zero,←sum_filter,he]
  have ht : |(↑(1:ℕ):ℝ)*τ/n| ≤ 1/2 := by
    have hp : (0:ℝ) < n := by exact_mod_cast hn
    have hb : B₁ n ≤ n :=
      Nat.floor_le_of_le (Real.rpow_le_self_of_one_le (by exact_mod_cast hn) (by norm_num))
    rw [Nat.cast_one,one_mul,abs_div,abs_of_pos hp,div_le_iff₀ hp]
    linarith [hτ.trans (Nat.cast_le.mpr hb)]
  have h := B22Fifth.small_geom (l := l) (r := r) hn (le_refl 1) (by simpa using hr) ht
  simp only [Nat.cast_one,mul_one,div_one] at h
  refine h.trans ?_
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)

lemma sampled_error (hn : 1 ≤ n) (hN : 1 ≤ N) (hP : IntervalOn P) (a b : ℕ) (τ : ℝ) :
    ‖sampled n τ (mask n b P) a N - (1/(N:ℂ))*dom n τ (mask n b P) a‖ ≤
      2+4*Real.pi*|τ| := by
  obtain ⟨l,r,hr,he⟩ := show_window hP n a b
  refine (le_of_eq (congrArg norm ?_)).trans (progress_error hN hn hr l τ)
  rw [←he,sum_filter,sum_filter,sampled,dom]
  simp only [pace,mask,mul_ite,mul_one,mul_zero]
  congr 1
  exact sum_congr rfl fun i _ => by split_ifs <;> rfl

end B22Dual
end
end UnitDualDom

/- Source unit DualSample.lean -/
section UnitDualSample
/- A divisor in the short-mean expansion imposes a progression of
   common difference avj·d/(d,vj) in the physical coordinate. -/
noncomputable section
namespace B22Dual
open Finset B22V2 B22Mob B22Fifth
open scoped Classical

variable {n q a v j d M h : ℕ} {τ : ℝ} {u : Test}

lemma sample_change (hM : 1 ≤ M) (hh : 1 ≤ h) (n : ℕ) (f : ℕ → ℂ) :
    (∑ t ∈ Icc 1 n, if h ∣ t then (if M*t ≤ n then f (M*t) else 0) else 0) =
    ∑ x ∈ Icc 1 n, if M*h ∣ x then f x else 0 := by
  rw [multiples n h hh (fun t => if M*t ≤ n then f (M*t) else 0),
    multiples n _ (Nat.mul_pos hM hh) f]
  simp only [←mul_assoc]
  have hs : (Icc 1 (n/h)).filter (fun t => M*h*t ≤ n) = Icc 1 (n/(M*h)) := by
    ext t
    rw [mem_filter,mem_Icc,mem_Icc,Nat.le_div_iff_mul_le hh,
      Nat.le_div_iff_mul_le (Nat.mul_pos hM hh),mul_comm t h,mul_comm t]
    refine ⟨fun h => ⟨h.1.1,h.2⟩,fun e => ⟨⟨e.1,?_⟩,e.2⟩⟩
    exact (Nat.le_mul_of_pos_left _ hM).trans ((mul_assoc M h t).symm.le.trans e.2)
  rw [←sum_filter,hs]

def stepSize (a v j d : ℕ) := a*(v*j)*(d/d.gcd (v*j))

lemma step_pos (ha : 1 ≤ a) (hv : 1 ≤ v) (hj : 1 ≤ j) (hd : 1 ≤ d) :
    1 ≤ stepSize a v j d :=
  Nat.mul_pos (Nat.mul_pos ha (Nat.mul_pos hv hj)) (Nat.div_pos
    (Nat.le_of_dvd hd (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hd))

lemma sampled_grid (hq : 1 ≤ q) (ha : 1 ≤ a) (hv : 1 ≤ v) (hj : 1 ≤ j)
    (n : ℕ) (τ : ℝ) (u : Test) :
    (∑ t ∈ Icc 1 n, onGrid n q τ u a v (j*t)) =
      ∑ d ∈ q.divisors, (coef n q d:ℂ) * sampled n τ u a (stepSize a v j d) := by
  have he (d : ℕ) (hd : d ∈ q.divisors) :
      (coef n q d:ℂ) * sampled n τ u a (stepSize a v j d) =
        ∑ t ∈ Icc 1 n, (coef n q d:ℂ) * (if d ∣ v*(j*t) then
          (if a*(v*(j*t)) ≤ n then pace n τ u a (a*(v*(j*t))) else 0) else 0) := by
    have hd' := Nat.pos_of_mem_divisors hd
    have hh := Nat.div_pos (Nat.le_of_dvd hd' (Nat.gcd_dvd_left d (v*j)))
      (Nat.gcd_pos_of_pos_left _ hd')
    rw [sampled,stepSize,←sample_change (Nat.mul_pos ha (Nat.mul_pos hv hj)) hh,mul_sum]
    simp only [reduced_dvd hd',mul_assoc]
  rw [sum_congr rfl he,sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [onGrid,probe,leading,expand n hq,Complex.ofReal_sum]
  simp only [sum_mul,pace,Nat.cast_mul]
  by_cases h : a*(v*(j*t)) ≤ n
  · simp only [h,ite_true]
    refine sum_congr rfl fun d _ => ?_
    split <;> simp [mul_assoc]
  · simp [h]

end B22Dual
end
end UnitDualSample

/- Source unit DualDensity.lean -/
section UnitDualDensity
/- Regroup the exact densities. The remaining coefficient is the
   real product estimated by two restricted harmonic sums. -/
noncomputable section
namespace B22Dual
open Finset B22V2 B22Mob
open scoped Classical

variable {n q a v j d : ℕ}

def density (n q a v j : ℕ) : ℝ :=
  mu j * ∑ d ∈ q.divisors, coef n q d * (1/(stepSize a v j d:ℝ))

lemma step_inv (ha : 1 ≤ a) (hv : 1 ≤ v) (hj : 1 ≤ j) (hd : 1 ≤ d) :
    1 / (stepSize a v j d:ℝ) =
      (d.gcd (v*j):ℝ) / ((a:ℝ)*v*j*d) := by
  have he : (d.gcd (v*j):ℝ) * (stepSize a v j d:ℝ) = (a:ℝ)*v*j*d := by
    norm_cast
    rw [stepSize,mul_left_comm, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),←mul_assoc a v j]
  have hh : (0:ℝ) < stepSize a v j d := by exact_mod_cast step_pos ha hv hj hd
  rw [div_eq_div_iff hh.ne' (by positivity : (a:ℝ)*v*j*d ≠ 0),one_mul,he]

theorem density_sum (ha : 1 ≤ a) (hv : 1 ≤ v) (n q X : ℕ) :
    (∑ j ∈ Icc 1 X, density n q a v j) = product n q X v / ((a:ℝ)*v) := by
  simp only [density,product,second,mul_sum,sum_div]
  rw [sum_comm]
  refine sum_congr rfl fun d hd => sum_congr rfl fun j hj => ?_
  rw [step_inv ha hv (mem_Icc.mp hj).1 (Nat.pos_of_mem_divisors hd)]
  ring

lemma density_error (hn : 1 ≤ n) (hq : 1 ≤ q) (ha : 1 ≤ a)
    (hv : 1 ≤ v) (hj : 1 ≤ j) {P : ℕ → Prop} (hP : IntervalOn P) (b : ℕ) (τ : ℝ) :
    ‖fixedJ n q τ (mask n b P) a v j -
        (density n q a v j:ℂ)*dom n τ (mask n b P) a‖ ≤
      divCount q ^ 2 * logs n * (2+4*Real.pi*|τ|) := by
  rw [fixedJ,sampled_grid hq ha hv hj,density,Complex.ofReal_mul,
    Complex.ofReal_sum,mul_assoc,←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_of_le_one_left (norm_nonneg _) (mu_le j)).trans ?_
  have hp := logs_pos n
  have hdq := divCount_pos hq
  rw [sum_mul,←sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans ?_ (le_of_eq
    (show divCount q * (divCount q * logs n * (2+4*Real.pi*|τ|)) = _ by ring)))
  refine count_sum (dvd_refl q) hq (by positivity) fun d hd => ?_
  rw [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast,
    mul_assoc,←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul (coef_abs hn hq (Nat.dvd_of_mem_divisors hd))
    (sampled_error hn (step_pos ha hv hj (Nat.pos_of_mem_divisors hd)) hP _ _ _)
    (norm_nonneg _) (by positivity)

end B22Dual
end
end UnitDualDensity

/- Source unit DualResidual.lean -/
section UnitDualResidual
/- A unit residual plus at most D individual rounding errors.
   We use only |A_r|≤L here, leaving both harmonic savings for
   the main coefficient. -/
noncomputable section
namespace B22Dual
open Finset B22V2 B22Mob B22Fifth
open scoped Classical

variable {n q a v j z : ℕ}

def avgV (n q : ℕ) (τ : ℝ) (u : Test) (a v : ℕ) : ℂ :=
  -(mangoldt v:ℂ)*(((product n q (D n a) v / ((a:ℝ)*v)):ℝ):ℂ) * dom n τ u a
def lowMean (n z q : ℕ) (τ : ℝ) (u : Test) : ℂ :=
  ∑ a ∈ B22Dual.band n, ∑ v ∈ smallV n z a, avgV n q τ u a v
def costV (n q : ℕ) (τ : ℝ) := divCount q^2 * logs n^2 * (3+4*Real.pi*|τ|)

lemma mang_le (hv : v ∈ Icc 1 n) : mangoldt v ≤ logs n := by
  have he := mang_mul (mem_Icc.mp hv).1 (le_refl 1)
  simp only [mul_one,show mangoldt 1 = 0 by simp [mangoldt],add_zero] at he
  exact he.trans ((le_add_of_nonneg_left zero_le_one).trans (logs_mono (mem_Icc.mp hv).2))

lemma mask_unit (n b : ℕ) (P : ℕ → Prop) : bounded (mask n b P) 1 := by
  intro x a
  simp only [mask]
  split <;> simp

lemma unit_bound (hn : 1 ≤ n) (q a v b : ℕ) (τ : ℝ) (P : ℕ → Prop) :
    ‖onGrid n q τ (mask n b P) a v 1‖ ≤ logs n := by
  unfold onGrid
  split
  · rw [probe,leading,norm_mul,norm_mul,E_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (mask_unit _ _ _ _ _)).trans (mean_abs hn _ _)
  · simpa using (logs_pos n).le

lemma fixedV_error (hn : 1 ≤ n) (hq : 1 ≤ q) (ha : a ∈ B22Dual.band n)
    (hv : v ∈ Icc 1 n) {P : ℕ → Prop} (hP : IntervalOn P) (b : ℕ) (τ : ℝ) :
    ‖fixedV n q τ (mask n b P) a v - avgV n q τ (mask n b P) a v‖ ≤
      D n a * costV n q τ := by
  have ha' := (band_mem ha).1
  have hv' := (mem_Icc.mp hv).1
  have hD := (U_pos hn).trans (D_range hn ha).1
  have hd : (1:ℝ) ≤ D n a := by exact_mod_cast hD
  have hp := logs_pos n
  have hh := divCount_pos hq
  let u := mask n b P
  let F := ∑ j ∈ Icc 1 (D n a), (fixedJ n q τ u a v j -
    (density n q a v j:ℂ) * dom n τ u a)
  have he : fixedV n q τ u a v - avgV n q τ u a v =
      (mangoldt v:ℂ) * (onGrid n q τ u a v 1 - F) := by
    rw [complete_grid hn ha hv',avgV]
    unfold F
    rw [sum_sub_distrib,←sum_mul,←Complex.ofReal_sum,density_sum ha' hv']
    ring
  have hf : ‖F‖ ≤ D n a * (divCount q ^ 2 * logs n * (2+4*Real.pi*|τ|)) := by
    refine (norm_sum_le _ _).trans ?_
    have ht := sum_le_card_nsmul (Icc 1 (D n a)) _ _
      (fun j hj => density_error hn hq ha' hv' (mem_Icc.mp hj).1 hP b τ)
    simpa [Nat.card_Icc,u] using ht
  have hx : logs n ≤ D n a * (divCount q ^ 2 * logs n) := by
    rw [←mul_assoc]
    exact le_mul_of_one_le_left hp.le (one_le_mul_of_one_le_of_one_le hd
      (one_le_pow₀ (divCount_ge hq)))
  change ‖fixedV n q τ u a v - avgV n q τ u a v‖ ≤ _
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mang_nonneg _)]
  refine (mul_le_mul (mang_le hv)
    ((norm_sub_le _ _).trans (add_le_add ((unit_bound hn q a v b τ P).trans hx) hf))
      (norm_nonneg _) hp.le).trans (le_of_eq ?_)
  unfold costV
  ring

end B22Dual
end
end UnitDualResidual

/- Source unit DualLow.lean -/
section UnitDualLow
/- Total error in the small-v replacement, followed by a mass
   estimate for the retained main term. No shift or smooth cutoff
   is inserted into the original band or ratio inequality. -/
noncomputable section
namespace B22Dual
open Finset B22V2 B22Mob
open scoped Classical

variable {k n q a v z : ℕ} {C B τ : ℝ} {u : Test}

def cost (n q z : ℕ) (τ : ℝ) := ((n:ℝ) / z * costV n q τ) * logs n
def lowBase (k n q : ℕ) (C : ℝ) := ((n:ℝ) * divCount q^3 * amp k n q C^2 / q) *
   (divCount q * ((logs q+2)*logs n)) * logs n

lemma costV_nn (n q : ℕ) (τ : ℝ) : 0 ≤ costV n q τ := by unfold costV; positivity

lemma cost_nn (n q z : ℕ) (τ : ℝ) : 0 ≤ cost n q z τ :=
  mul_nonneg (mul_nonneg (by positivity) (costV_nn _ _ _)) (logs_pos _).le

lemma low_nn (k n q : ℕ) (C : ℝ) : 0 ≤ lowBase k n q C := by
  have := logs_pos n
  have := logs_pos q
  have := divCount_nonneg q
  unfold lowBase
  positivity

lemma band_sum (hn : 1 ≤ n) : (∑ a ∈ band n, (1:ℝ)/a) ≤ logs n := by
  refine le_trans ?_ (sum_one_div_le n)
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  exact fun a ha => mem_Icc.mpr ⟨(band_mem ha).1,(band_mem ha).2.trans (B₂_le hn)⟩

lemma small_quantity (hn : 1 ≤ n) (ha : a ∈ band n) (hz : 1 ≤ z) :
    ((smallV n z a).card:ℝ) * D n a ≤ ((n:ℝ)/z) * (1/a) := by
  have hp : 0 < (a:ℝ) := by exact_mod_cast (band_mem ha).1
  have hq : 0 < (z:ℝ) := by exact_mod_cast hz
  rw [mul_one_div,le_div_iff₀ hp,le_div_iff₀ hq]
  norm_cast
  refine le_trans (le_of_eq ?_) (small_count hn ha hz)
  ring

theorem low_error (hn : 1 ≤ n) (hq : 1 ≤ q) (hz : 1 ≤ z)
    {P : ℕ → Prop} (hP : IntervalOn P) (b : ℕ) (τ : ℝ) :
    ‖lowPart n z q τ (mask n b P) - lowMean n z q τ (mask n b P)‖ ≤ cost n q z τ := by
  rw [lowPart,lowMean,←sum_sub_distrib,cost]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (band_sum hn) (mul_nonneg (by positivity) (costV_nn _ _ _))))
  rw [mul_sum]
  refine sum_le_sum fun a ha => ?_
  rw [←sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have he := sum_le_card_nsmul (smallV n z a) _ _
    (fun v hv => fixedV_error hn hq ha (mem_filter.mp hv).1 hP b τ)
  rw [nsmul_eq_mul,←mul_assoc] at he
  refine he.trans ((mul_le_mul_of_nonneg_right (small_quantity hn ha hz)
    (costV_nn _ _ _)).trans (le_of_eq ?_))
  ring

lemma Data.avgV_bound (h : Data k n q C) (ha : a ∈ band n)
    (hu : ‖dom n τ u a‖ ≤ (n:ℝ)*B) (v : ℕ) :
    ‖avgV n q τ u a v‖ ≤ ((n:ℝ) * divCount q^3 * amp k n q C^2 / q) *
      (1/a) * B * vWeight q v := by
  rw [avgV,norm_mul,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (mang_nonneg _),Complex.norm_real,Real.norm_eq_abs,
    abs_div,abs_of_nonneg (by positivity : 0 ≤ (a:ℝ)*v)]
  have hd := D_range h.hn ha
  have hl := div_le_div_of_nonneg_right (h.product_bound hd.1 hd.2 v)
    (by positivity : (0:ℝ) ≤ (a:ℝ)*v)
  have hh := mul_le_mul_of_nonneg_left hl (mang_nonneg v)
  refine (mul_le_mul hh hu (norm_nonneg _) ((mul_nonneg (mang_nonneg _)
    (div_nonneg (abs_nonneg _) (by positivity))).trans hh)).trans (le_of_eq ?_)
  simp only [vWeight,div_eq_mul_inv,mul_inv_rev]
  ring

end B22Dual
end
end UnitDualLow

/- Source unit DualRegular.lean -/
section UnitDualRegular
/- The regular form is small on arbitrary bounded tests. Its
   approximation to the original form is required only on masks. -/
noncomputable section
namespace B22Dual
open Finset B22V2 B22Mob
open scoped Classical

variable {k n q a v z : ℕ} {C B τ : ℝ} {u : Test} {P : ℕ → Prop}

def regular (n z q : ℕ) (τ : ℝ) (u : Test) := highPart n z q τ u + lowMean n z q τ u
def scale (k n q z : ℕ) (C : ℝ) := highBase k n q z C + lowBase k n q C

lemma Data.small (h : Data k n q C) (hB : 0 ≤ B)
    (hu : ∀ a, ‖dom n τ u a‖ ≤ (n:ℝ)*B) (z : ℕ) :
    ‖lowMean n z q τ u‖ ≤ lowBase k n q C * B := by
  let T := (n:ℝ) * divCount q^3 * amp k n q C^2 / q
  let V := divCount q*((logs q+2)*logs n)
  have hp := divCount_pos h.hq
  have hn := logs_pos n
  have hq := logs_pos q
  have ht : 0 ≤ T := by unfold T; positivity
  have hv : 0 ≤ V := by unfold V; positivity
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ a ∈ band n, T * (1/a) * B * V := by
      refine sum_le_sum fun a ha => (norm_sum_le _ _).trans ?_
      refine (sum_le_sum (fun v _ => h.avgV_bound ha (hu a) v)).trans ?_
      rw [←mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg ht (by positivity)) hB)
      exact le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun v _ _ => vWeight_nn q v)) (gcd_mang h.hq n)
    _ ≤ _ := by
      rw [←sum_mul,←sum_mul,←mul_sum]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (band_sum h.hn) ht) hB) hv).trans (le_of_eq ?_)
      unfold T V lowBase
      ring

lemma Data.scale_nn (h : Data k n q C) (z : ℕ) : 0 ≤ scale k n q z C := add_nonneg (h.high_nn z) (low_nn _ _ _ _)


lemma Data.regular_abs (h : Data k n q C) (hz : 1 ≤ z) (hu : bounded u B) (τ : ℝ) :
    ‖regular n z q τ u‖ ≤ scale k n q z C * B := by
  rw [regular,scale,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h.high_abs hz hu _)
    (h.small ((norm_nonneg _).trans (hu 1 1)) (fun _ => dom_abs hu _ _ _) _))

lemma Data.regular_mask (h : Data k n q C) (hz : 1 ≤ z) (hτ : 2*|τ| ≤ B₁ n)
    (hP : IntervalOn P) (b : ℕ) :
    ‖regular n z q τ (mask n b P)‖ ≤ scale k n q z C * (4/(1+|τ|)) := by
  rw [regular,scale,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h.high_mask hz hτ b hP)
    (h.small (by positivity) (fun _ => dom_mask h.hn hτ hP _ _) _))

lemma regular_error (hn : 1 ≤ n) (hq : 1 ≤ q) (hz : 1 ≤ z)
    (hP : IntervalOn P) (b : ℕ) (τ : ℝ) :
    ‖series n q τ (mask n b P) - regular n z q τ (mask n b P)‖ ≤ cost n q z τ := by
  rw [split_series n z q τ _ hn,regular,add_sub_add_left_eq_sub]
  exact low_error hn hq hz hP b τ

end B22Dual
end
end UnitDualRegular

/- Source unit DualLinear.lean -/
section UnitDualLinear
/- A finite linearity statement lets us exchange the regularised
   first side with the original second side. Only the former is
   applied to an arbitrary bounded test. -/
noncomputable section
namespace B22Dual
open Finset B22V2 B22Mob B22Fifth
open scoped Classical

def lin (F : Test → ℂ) : Prop :=
  ∀ (s : Finset Index) (w : Index → ℂ) (u : Index → Test),
    F (fun x a => ∑ i ∈ s, w i * u i x a) = ∑ i ∈ s, w i * F (u i)

namespace lin

variable {F G : Test → ℂ}
lemma eval (x a : ℕ) : lin (fun u => u x a) := by intros _ _ _; rfl

lemma mul (c : ℂ) (hf : lin F) : lin (fun u => c * F u) := by
  intro s w u
  dsimp only
  rw [hf s w u,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma add (hf : lin F) (hg : lin G) : lin (fun u => F u + G u) := by
  intro s w u
  simp only [hf s w u,hg s w u,mul_add,sum_add_distrib]

lemma guard (P : Prop) [Decidable P] (hf : lin F) :
    lin (fun u => if P then F u else 0) := by
  by_cases h : P
  · simpa [h] using hf
  · intro s w u
    simp [h]

lemma sum (s : Finset ℕ) {H : ℕ → Test → ℂ} (h : ∀ i, lin (H i)) :
    lin (fun u => ∑ i ∈ s, H i u) := by
  intro t w u
  dsimp only
  rw [sum_congr rfl (fun i _ => h i t w u),sum_comm]
  exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm

end lin

lemma high_lin (n z q : ℕ) (τ : ℝ) : lin (highPart n z q τ) := by
  unfold highPart upperTerm probe
  exact lin.sum _ fun v => lin.sum _ fun j => lin.sum _ fun t => lin.mul _ <|
    lin.sum _ fun a => lin.guard _ (lin.mul _ (lin.eval _ _))

lemma low_lin (n z q : ℕ) (τ : ℝ) : lin (lowMean n z q τ) := by
  unfold lowMean avgV dom pace
  exact lin.sum _ fun a => lin.sum _ fun v => lin.mul _ <|
    lin.sum _ fun x => lin.mul _ (lin.eval _ _)

lemma regular_lin (n z q : ℕ) (τ : ℝ) : lin (regular n z q τ) :=
  lin.add (high_lin _ _ _ _) (low_lin _ _ _ _)

end B22Dual
end
end UnitDualLinear

/- Source unit DualMix.lean -/
section UnitDualMix
/- Put back the coupling of the two sides. The same physical gate
   appears on the transposed side by symmetry. No bound on the
   error against arbitrary short-factor signs is invoked. -/
noncomputable section
namespace B22Dual
open Finset B22V2 B22Mob B22Fifth
open scoped Classical

variable {k n q z : ℕ} {C B τ : ℝ} {P : ℕ → ℕ → Prop}

def testAt (n : ℕ) (P : ℕ → ℕ → Prop) (y b : ℕ) := mask n b (fun x => P x y)
def turn (n q : ℕ) (τ : ℝ) (P : ℕ → ℕ → Prop) : Test :=
  fun y b => series n q τ (testAt n P y b)
def MaskBound (n z q : ℕ) (τ B : ℝ) := ∀ (b : ℕ) (Q : ℕ → Prop), IntervalOn Q →
  ‖regular n z q τ (mask n b Q)‖ ≤ B

lemma mix_series (n q : ℕ) (τ : ℝ) (P : ℕ → ℕ → Prop) :
    mix n P (leading n q τ) (leading n q τ) =
    ∑ i ∈ sites n, val n (leading n q τ) i * series n q τ (testAt n P (coord i) i.2) := by
  rw [mix_eq]
  refine sum_congr rfl fun i _ => ?_
  rw [series,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [testAt,mask]
  split <;> simp [mul_comm]

lemma transpose (n z q : ℕ) (τ : ℝ) (hP : ConvexGate P) :
    regular n z q τ (turn n q τ P) =
    ∑ i ∈ sites n, val n (leading n q τ) i * regular n z q τ (testAt n P (coord i) i.2) := by
  rw [←regular_lin n z q τ (sites n) (val n (leading n q τ))
    (fun i => testAt n P (coord i) i.2)]
  refine congrArg (regular n z q τ) ?_
  funext y b
  refine sum_congr rfl fun i _ => congrArg (val n (leading n q τ) i * ·) ?_
  exact if_congr (and_congr (hP.1 _ _) or_comm) rfl rfl

lemma swap_error (hn : 1 ≤ n) (hq : 1 ≤ q) (hz : 1 ≤ z) (hP : ConvexGate P) (τ : ℝ) :
    ‖mix n P (leading n q τ) (leading n q τ) - regular n z q τ (turn n q τ P)‖ ≤
      (n:ℝ)*logs n^4 * cost n q z τ := by
  rw [mix_series,transpose _ _ _ _ hP,←sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (lead_mass hn q τ) (cost_nn _ _ _ _)))
  rw [B22Fifth.mass,sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [←mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_left (regular_error hn hq hz (hP.2 _) _ _) (norm_nonneg _)

lemma turn_bound (hn : 1 ≤ n) (hq : 1 ≤ q) (hz : 1 ≤ z) (hP : ConvexGate P)
    (h : MaskBound n z q τ B) :
    bounded (turn n q τ P) (cost n q z τ + B) := by
  intro x a
  have he := regular_error hn hq hz (hP.2 x) a τ
  have ht := norm_add_le _ _ |>.trans (add_le_add he (h a _ (hP.2 x)))
  rw [sub_add_cancel] at ht
  exact ht

theorem Data.mix (h : Data k n q C) (hz : 1 ≤ z) (hP : ConvexGate P)
    (hb : MaskBound n z q τ B) :
    ‖B22Fifth.mix n P (leading n q τ) (leading n q τ)‖ ≤
      ((n:ℝ)*logs n^4 + scale k n q z C) * cost n q z τ + scale k n q z C * B := by
  have he := swap_error h.hn h.hq hz hP τ
  have ht := h.regular_abs hz (turn_bound h.hn h.hq hz hP hb) τ
  have hh := norm_add_le _ _ |>.trans (add_le_add he ht)
  rw [sub_add_cancel] at hh
  exact hh.trans (le_of_eq (by ring))

end B22Dual
end
end UnitDualMix

/- Source unit DualPair.lean -/
section UnitDualPair
noncomputable section
namespace B22Dual
open Finset B22V2 B22Mob B22Fifth

variable {k n q z c : ℕ} {C B τ : ℝ} {P : ℕ → ℕ → Prop}

def waste (k n q z : ℕ) (C τ : ℝ) := lost n q τ +
    ((n:ℝ)*logs n^4 + scale k n q z C) * cost n q z τ

theorem Data.pair_cost (h : Data k n q C) (hz : 1 ≤ z)
    (hc : c.Coprime q) (hP : ConvexGate P) (hb : MaskBound n z q τ B) :
    ‖pairTone n ((c:ℝ)/q+τ/n) P‖ ≤
      waste k n q z C τ + scale k n q z C * B := by
  have he := rows_err h.hn h.hq hc τ
  have hr := errorRow_nn n q τ
  rw [tone_eq h.hn,norm_mul,E_norm,mul_one,split_mix n hP,waste,add_assoc (lost n q τ)]
  refine (norm_add_le _ _).trans (add_le_add ?_ (h.mix hz hP hb))
  refine (norm_add_le _ _).trans ?_
  have h1 := (mix_bound hP he _).trans (mul_le_mul_of_nonneg_left (orig_mass n q c τ) hr)
  have h2 := (mix_bound hP he _).trans (mul_le_mul_of_nonneg_left (lead_mass h.hn q τ) hr)
  exact (add_le_add h1 h2).trans (le_of_eq (by unfold lost errorRow; ring))


theorem Data.sheet (h : Data k n 1 C) (hz : 1 ≤ z)
    (hb : MaskBound n z 1 0 B) (p t : ℕ) :
    ‖pairTone n 0 (strip p t)‖ ≤
      waste k n 1 z C 0 + scale k n 1 z C * B := by
  simpa only [Nat.cast_zero,zero_div,add_zero] using h.pair_cost hz
    (by decide : Nat.Coprime 0 1) (gate_strip p t) hb

end B22Dual
end
end UnitDualPair

/- Source unit DualInterval.lean -/
section UnitDualInterval
noncomputable section
namespace B22Dual
open Finset B22V2 B22Mob
open scoped Classical

variable {k n q l r a v z t b : ℕ} {C : ℝ}

def active (n z b a v t : ℕ) (P : ℕ → Prop) : Finset ℕ :=
  (Icc 1 n).filter fun j => live n z v j t a ∧ P (a*(v*(j*t))) ∧ apart n a b

lemma active_interval {P : ℕ → Prop} (hP : IntervalOn P) (n z b a v t : ℕ) :
    IntervalOn (· ∈ active n z b a v t P) := by
  intro x y w hxy hyw hx hw
  obtain ⟨hx,⟨ha,hv,hd,_,hl⟩,hp,hg⟩ := mem_filter.mp hx
  obtain ⟨hw,⟨_,_,_,he,_⟩,hp',_⟩ := mem_filter.mp hw
  have h (i j : ℕ) (hij : i ≤ j) : a*(v*(i*t)) ≤ a*(v*(j*t)) := by gcongr
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hx).1.trans hxy,
    hyw.trans (mem_Icc.mp hw).2⟩,⟨ha,hv,hd.trans_le hxy,(h _ _ hyw).trans he,hl⟩,
    hP (h _ _ hxy) (h _ _ hyw) hp hp',hg⟩


end B22Dual
end
end UnitDualInterval

/- Source unit DualPlan.lean -/
section UnitDualPlan
noncomputable section
namespace B22Dual
open Finset Filter B22V2 B22Mob Topology Asymptotics

def shiftCost (a J T : ℕ) := 2*J + T + (2*a+3)
def width (a J T : ℕ) := shiftCost a J T + (8*J+T+10)
def cutoff (a J T n : ℕ) := ⌊logs n ^ width a J T⌋₊
def slow (n : ℕ) := Real.log (logs n)
def budget (n : ℕ) := slow n ^ 4
def capError (a J T n : ℕ) := (n:ℝ)^2 / logs n ^ shiftCost a J T

variable {a J T n q z : ℕ} {C : ℝ}

lemma cutoff_pos (a J T n : ℕ) : 1 ≤ cutoff a J T n :=
  Nat.le_floor (by rw [Nat.cast_one]; exact one_le_pow₀ (logs_ge n))

lemma cutoff_lower (a J T n : ℕ) :
    logs n ^ width a J T ≤ 2 * (cutoff a J T n:ℝ) := by
  have hx : (1:ℝ) ≤ cutoff a J T n := by exact_mod_cast cutoff_pos a J T n
  have hh : logs n ^ width a J T < (cutoff a J T n:ℝ) + 1 := Nat.lt_floor_add_one _
  linarith

lemma slow_top : Tendsto slow atTop atTop := Real.tendsto_log_atTop.comp logs_tendsto

lemma slow_nn (n : ℕ) : 0 ≤ slow n := Real.log_nonneg (logs_ge n)
lemma budget_nn (n : ℕ) : 0 ≤ budget n := by unfold budget; positivity

theorem slow_limit (r : ℕ) :
    Tendsto (fun n => slow n ^ r / logs n) atTop (𝓝 0) := by
  have ht := (isLittleO_log_rpow_rpow_atTop (r:ℝ) (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero
  simpa only [slow,Function.comp_def,Real.rpow_one,Real.rpow_natCast] using ht.comp logs_tendsto

lemma budget_le : ∀ᶠ n : ℕ in atTop, budget n ≤ logs n := by
  filter_upwards [(slow_limit 4).eventually (ge_mem_nhds zero_lt_one)] with n h
  exact (div_le_one (logs_pos _)).mp h

lemma capError_nn (a J T n : ℕ) : 0 ≤ capError a J T n := by
  have := logs_pos n
  unfold capError
  positivity

lemma divCount_le (hq : 1 ≤ q) : divCount q ≤ (q:ℝ) := by
  have hh : q.divisors ⊆ Icc 1 q := fun i hi =>
    mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hi,Nat.le_of_dvd hq (Nat.dvd_of_mem_divisors hi)⟩
  have he := card_le_card hh
  simp only [Nat.card_Icc,Nat.add_sub_cancel] at he
  exact Nat.cast_le.mpr he

end B22Dual
end
end UnitDualPlan

/- Source unit DualScale.lean -/
section UnitDualScale
noncomputable section
namespace B22Dual
open Finset Filter B22V2 B22Mob

def highCoef (q z : ℕ) (C : ℝ) := 2*C*(logs q+2)*logs z^2
def lowCoef (q : ℕ) (C : ℝ) := C^2*(logs q+2)

end B22Dual
end
end UnitDualScale

/- Source unit DualBudget.lean -/
section UnitDualBudget
noncomputable section
namespace B22Dual
open Finset Filter B22V2 B22Mob

variable {n q z : ℕ} {C : ℝ}

lemma wide_coef_le (hC : 0 < C) (J R : ℕ) (hs : 1 ≤ slow n)
    (hb : 2*C*((J:ℝ)+3)*((R:ℝ)+1)^2 + C^2*((J:ℝ)+3) ≤ slow n)
    (hq : (q:ℝ) ≤ logs n^J) :
    highCoef q ⌊logs n^R⌋₊ C + lowCoef q C ≤ budget n := by
  have hp := slow_nn n
  have hu : logs ⌊logs n^R⌋₊ ≤ ((R:ℝ)+1)*slow n := B22Fifth.log_floor R hs
  have hv : logs q + 2 ≤ ((J:ℝ)+3)*slow n := by
    have he : logs q ≤ ((J:ℝ)+1)*slow n :=
      (logs_mono (Nat.le_floor hq)).trans (B22Fifth.log_floor J hs)
    linarith
  have hsq := pow_le_pow_left₀ (logs_pos _).le hu 2
  have hl : slow n ≤ slow n^3 := by
    simpa using pow_le_pow_right₀ hs (show 1 ≤ 3 by decide)
  rw [highCoef,lowCoef,budget]
  calc
    _ ≤ 2*C*(((J:ℝ)+3)*slow n) * (((R:ℝ)+1)*slow n)^2 +
        C^2*(((J:ℝ)+3)*slow n^3) := by
      refine add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hv (by positivity))
        hsq (by positivity) (by positivity)) (mul_le_mul_of_nonneg_left
          (hv.trans (mul_le_mul_of_nonneg_left hl (by positivity))) (by positivity))
    _ = (2*C*((J:ℝ)+3)*((R:ℝ)+1)^2+C^2*((J:ℝ)+3))*slow n^3 := by ring
    _ ≤ slow n * slow n^3 := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = _ := by ring


end B22Dual
end
end UnitDualBudget

/- Source unit DualWaste.lean -/
section UnitDualWaste
noncomputable section
namespace B22Dual
open Finset Filter B22V2 B22Mob

variable {a J T n q z : ℕ} {C τ : ℝ}

lemma crude_cost (hL : 3+4*Real.pi ≤ logs n)
    (hq : 1 ≤ q) (hq' : (q:ℝ) ≤ logs n^J) (ht : |τ| ≤ logs n^T) (z : ℕ) :
    cost n q z τ ≤ (n:ℝ)/z * logs n^(2*J+T+5) := by
  have hp := logs_pos n
  have hd := divCount_nonneg q
  have he : 3+4*Real.pi*|τ| ≤ logs n * logs n^T := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hL (pow_nonneg hp.le _))
    linarith [one_le_pow₀ (logs_ge n) (n := T),mul_le_mul_of_nonneg_left ht Real.pi_pos.le]
  have hh := pow_le_pow_left₀ hd ((divCount_le hq).trans hq') 2
  refine le_trans (b := (n:ℝ)/z * logs n^(2*J+T+4)) ?_
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (logs_ge _) (by omega)) (by positivity))
  rw [cost,costV]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul_of_nonneg_right hh (by positivity)) he
      (by positivity) (by positivity)) (by positivity)) hp.le).trans (le_of_eq ?_)
  rw [mul_comm 2 J,pow_add,pow_add,pow_mul]
  ring

lemma pay_grid (a J T : ℕ) (n : ℕ) :
    (2*n*logs n^(6*J+4)) * (((n:ℝ)/(cutoff a J T n)) * logs n^(2*J+T+5)) ≤
      4 * (n:ℝ)^2 / logs n ^ (shiftCost a J T+1) := by
  have hp := logs_pos n
  have hz : 0 < (cutoff a J T n:ℝ) := by exact_mod_cast cutoff_pos a J T n
  have he := mul_le_mul_of_nonneg_left (cutoff_lower a J T n)
    (by positivity : (0:ℝ) ≤ 2*n^2)
  rw [show width a J T = 6*J+4+(2*J+T+5)+(shiftCost a J T+1) by unfold width; omega,
    pow_add,pow_add] at he
  rw [le_div_iff₀ (by positivity)]
  field_simp
  linarith

end B22Dual
end
end UnitDualWaste

/- Source unit DualUniform.lean -/
section UnitDualUniform
noncomputable section
namespace B22Dual
open Finset Filter B22V2 B22Mob B22Fifth Topology

variable {a J T n q : ℕ} {C τ : ℝ}

lemma pay_short (J T S : ℕ) :
    ∀ᶠ n : ℕ in atTop, ceilingLoss J T n ≤ (n:ℝ)^2 / logs n^(S+1) := by
  have he := ((logDecay_pow (J+T+6) (by norm_num : (0:ℝ) < 3/16)).const_mul
    (8*(2+4*Real.pi))) (S+1)
  filter_upwards [he.eventually (ge_mem_nhds zero_lt_one),eventually_ge_atTop 1] with n h hn
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hl := logs_pos n
  have hh := (le_div_iff₀ (pow_pos hl (S+1))).mpr h
  have hg := mul_le_mul_of_nonneg_left hh (sq_nonneg (n:ℝ))
  rw [←mul_div_assoc,mul_one] at hg
  refine le_trans (le_of_eq ?_) hg
  unfold ceilingLoss powError
  rw [show (13/16:ℝ) = 1-3/16 by norm_num,Real.rpow_sub hp,Real.rpow_one]
  ring


end B22Dual
end
end UnitDualUniform

/- Source unit DualSmall.lean -/
section UnitDualSmall
/- Little-o at one fixed logarithmic exponent, with a common
   normalisation for the prime-indexed quantities. -/
noncomputable section
namespace B22Dual
open Filter B22V2 B22Mob Topology

def Saving (m : ℕ) (f : PrimeExpr) : Prop :=
  ∃ E : ℕ → ℝ, primeBound f E ∧
    Tendsto (fun n => E n * logs n^m) atTop (𝓝 0)

namespace Saving
variable {m : ℕ} {f g : PrimeExpr}

lemma of_bound (h : B22Fifth.Bound (m+1) f) : Saving m f := by
  obtain ⟨C,_,ha⟩ := h
  exact ⟨_,ha,log_extra _ _⟩

lemma of_log (h : LogSaving f) (m : ℕ) : Saving m f := of_bound (B22Fifth.Bound.of_log h _)

lemma add (h : Saving m f) (k : Saving m g) : Saving m (fun p _ => f p + g p) := by
  obtain ⟨A,hA,ha⟩ := h
  obtain ⟨B,hB,hb⟩ := k
  refine ⟨fun n => A n + B n,?_,?_⟩
  · filter_upwards [hA,hB] with p hf hg
    intro hp
    let _ : Fact p.Prime := ⟨hp⟩
    rw [mul_add]
    exact (norm_add_le _ _).trans (add_le_add (hf hp) (hg hp))
  · simpa only [add_mul,add_zero] using ha.add hb

lemma neg (h : Saving m f) : Saving m (fun p _ => - f p) := by
  simpa only [Saving,primeBound,norm_neg] using h

lemma sub (h : Saving m f) (k : Saving m g) : Saving m (fun p _ => f p - g p) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

lemma transfer (h : Saving m f)
    (he : ∀ p : ℕ, ∀ [Fact p.Prime], 8 ≤ p → f p = g p) : Saving m g := by
  obtain ⟨A,hA,ha⟩ := h
  refine ⟨A,?_,ha⟩
  filter_upwards [hA,eventually_ge_atTop 8] with p hf hp
  intro hp'
  let _ : Fact p.Prime := ⟨hp'⟩
  rw [←he p hp]
  exact hf hp'

lemma arbitrary (h : Saving m f) {ε : ℝ} (he : 0 < ε) :
    primeBound f (fun n => ε/logs n^m) := by
  obtain ⟨E,hE,he'⟩ := h
  filter_upwards [hE,target_tendsto.eventually (he'.eventually
    (ge_mem_nhds he))] with p hf hv
  intro hp
  exact (hf hp).trans (mul_le_mul_of_nonneg_left
    ((le_div_iff₀ (pow_pos (logs_pos _) _)).mpr hv) (Nat.cast_nonneg _))

lemma small (h : Saving m f) (hm : 1 ≤ m) : Sublinear f :=
  (B22Fifth.Bound.of_one (h.arbitrary zero_lt_one)).small hm

end Saving
end B22Dual
end
end UnitDualSmall

/- Source unit OnceLog.lean -/
section UnitOnceLog
/- The continuous piecewise function H_[x] - [x]/x - log x.
   It is decreasing, with total change on [x,y] bounded by
   1/x - 1/y. The upper endpoint of each piece is included. -/
noncomputable section
namespace B22Once
open Finset B22V2 B22Mob B22Mean

def Hsum (b : ℕ) := ∑ j ∈ Icc 1 b, (1:ℝ)/j
def piece (b : ℕ) (x : ℝ) := Hsum b - b/x - Real.log x
def residue (x : ℝ) := piece ⌊x⌋₊ x

variable {x y : ℝ} {b c : ℕ}

lemma log_steps (hx : 0 < x) (hy : 0 < y) :
    (y-x)/y ≤ Real.log y - Real.log x ∧ Real.log y - Real.log x ≤ (y-x)/x := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  have h' := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hx.ne' hy.ne'] at h
  rw [Real.log_div hy.ne' hx.ne'] at h'
  constructor
  · rw [sub_div,div_self hy.ne']
    linarith
  · rw [sub_div,div_self hx.ne']
    exact h'

lemma join (b : ℕ) : piece b (b+1:ℝ) = piece (b+1) (b+1:ℝ) := by
  rw [piece,piece,Hsum,Hsum,sum_Icc_succ_top (by omega : 1 ≤ b+1),Nat.cast_add,Nat.cast_one]
  ring

lemma local_osc (hx : 0 < x) (hb : (b:ℝ) ≤ x) (hxy : x ≤ y) (hy : y ≤ (b:ℝ)+1) :
    0 ≤ piece b x - piece b y ∧ piece b x - piece b y ≤ 1/x-1/y := by
  have hp := hx.trans_le hxy
  have hh := log_steps hx hp
  have hlo : (b:ℝ)/x - b/y ≤ (y-x)/y := by
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hxy)]
  have hhi : (y-x)/x ≤ ((b:ℝ)+1)/x - ((b:ℝ)+1)/y := by
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hxy)]
  simp only [add_div] at hhi
  unfold piece
  constructor <;> linarith

lemma sweep (hx : 0 < x) (hb : (b:ℝ) ≤ x) (hb' : x ≤ (b:ℝ)+1)
    (hbc : b ≤ c) (hc : (c:ℝ) ≤ y) (hc' : y ≤ (c:ℝ)+1) (hxy : x ≤ y) :
    0 ≤ piece b x - piece c y ∧ piece b x - piece c y ≤ 1/x-1/y := by
  induction c, hbc using Nat.le_induction generalizing y with
  | base => exact local_osc hx hb hxy hc'
  | succ c h ih =>
    have hh : (b:ℝ) ≤ c := by exact_mod_cast h
    have hp : x ≤ (c:ℝ)+1 := by linarith
    obtain ⟨h₁,h₂⟩ := ih (y := (c:ℝ)+1) (by linarith) le_rfl hp
    rw [join] at h₁ h₂
    rw [Nat.cast_add,Nat.cast_one] at hc
    have he := local_osc (b := c+1) (hx.trans_le hp) (by simp) hc hc'
    constructor <;> linarith

theorem residue_osc (hx : 1 ≤ x) (hxy : x ≤ y) :
    0 ≤ residue x - residue y ∧ residue x - residue y ≤ 1/x-1/y := by
  have hp := zero_lt_one.trans_le hx
  exact sweep hp (Nat.floor_le hp.le) (Nat.lt_floor_add_one _).le (Nat.floor_mono hxy)
    (Nat.floor_le (hp.trans_le hxy).le) (Nat.lt_floor_add_one _).le hxy

lemma residue_abs (hx : 1 ≤ x) : |residue x| ≤ 1 := by
  have h1 : residue 1 = 0 := by norm_num [residue,piece,Hsum]
  have he := residue_osc le_rfl hx
  rw [abs_le]
  constructor <;> linarith [one_div_nonneg.mpr (zero_le_one.trans hx)]

end B22Once
end
end UnitOnceLog

/- Source unit OncePrimitive.lean -/
section UnitOncePrimitive
/- Exact finite convolution at a real cutoff. The primitive is
   piecewise affine in log y with slope m(floor y). -/
noncomputable section
namespace B22Once
open Finset B22V2 B22Mob B22Mean

variable {x y : ℝ} {X d : ℕ}

def primitive (y : ℝ) :=
  ∑ d ∈ Icc 1 ⌊y⌋₊, mu d / d * Real.log (y/d)
def residual (y : ℝ) :=
  ∑ d ∈ Icc 1 ⌊y⌋₊, mu d / d * residue (y/d)

lemma primitive_term (y : ℝ) (hd : 1 ≤ d) :
    mu d / d * Real.log (y/d) + mu d / d * residue (y/d) =
    mu d * ∑ j ∈ Icc 1 (⌊y⌋₊/d), (1/((d*j:ℕ):ℝ) - 1/y) := by
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  rw [residue,piece,Nat.floor_div_natCast,Hsum,sum_sub_distrib,sum_const,
    Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
  have he (j : ℕ) : 1/((d*j:ℕ):ℝ) = (1/(d:ℝ))*(1/(j:ℝ)) := by
    rw [Nat.cast_mul,div_mul_div_comm,one_mul]
  simp_rw [he]
  rw [←mul_sum]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  field_simp
  ring

theorem primitive_identity (hy : 1 ≤ y) :
    primitive y + residual y = 1 - 1/y := by
  have hh : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by simpa using hy)
  rw [primitive,residual,←sum_add_distrib,
    sum_congr rfl (fun d hd => primitive_term y (mem_Icc.mp hd).1)]
  simpa using inversion (fun j => 1/(j:ℝ) - 1/y) hh

lemma range_harm (d : ℕ) : ∑ i ∈ range (d+1), mu i/i = harm d := by
  induction d with
  | zero => simp [harm]
  | succ d ih =>
    rw [sum_range_succ,ih,harm,harm,sum_Icc_succ_top (by omega : 1 ≤ d+1)]

lemma abel_harm {f : ℕ → ℝ} (hX : 1 ≤ X) :
    (∑ d ∈ Icc 1 X, mu d/d * f d) =
      f X * harm X - ∑ d ∈ Icc 1 (X-1), (f (d+1)-f d)*harm d := by
  have h := sum_Ioc_by_parts f (fun j => mu j/j) (show 0 < X from hX)
  have he (x : ℕ) : Ioc 0 x = Icc 1 x := by ext; simp [Nat.succ_le_iff]
  simp only [smul_eq_mul,range_harm,he,show harm 0 = 0 by simp [harm],mul_zero,sub_zero] at h
  refine Eq.trans (sum_congr (s₁ := Icc 1 X) rfl fun d _ => mul_comm (mu d/d) (f d)) h

lemma slope_step (hd : 1 ≤ d) (hy : (↑(d+1:ℕ):ℝ) ≤ y) :
    |residue (y/↑(d+1:ℕ)) - residue (y/d)| ≤ 1/y := by
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  have ht : (0:ℝ) < (↑(d+1:ℕ):ℝ) := by positivity
  have h := residue_osc ((one_le_div ht).mpr hy)
    (div_le_div_of_nonneg_left (ht.le.trans hy) hp (by push_cast; linarith))
  rw [abs_of_nonneg h.1]
  refine h.2.trans (le_of_eq ?_)
  rw [one_div_div,one_div_div,←sub_div,Nat.cast_add,Nat.cast_one]
  ring

end B22Once
end
end UnitOncePrimitive

/- Source unit OnceEstimate.lean -/
section UnitOnceEstimate
/- A finite average of reciprocal logarithms. The loss is an
   absolute factor two, so the log exponent one is preserved. -/
noncomputable section
namespace B22Once
open Finset B22V2 B22Mob B22Mean

variable {X : ℕ} {y C : ℝ}

lemma step_log (X : ℕ) : (X:ℝ)*(logs (X+1)-logs X) ≤ 1 := by
  rcases X.eq_zero_or_pos with h|h
  · simp [h]
  have hp : (0:ℝ) < X := by exact_mod_cast h
  have ht := (log_steps hp (show (0:ℝ) < (↑(X+1:ℕ):ℝ) by positivity)).2
  rw [le_div_iff₀' hp] at ht
  unfold logs
  push_cast at *
  linarith

lemma deficit (X : ℕ) : (∑ j ∈ Icc 1 X, (logs X-logs j)) ≤ X := by
  induction X with
  | zero => simp
  | succ X ih =>
    rw [sum_Icc_succ_top (show 1 ≤ X+1 by omega),sub_self,add_zero,Nat.cast_add,Nat.cast_one]
    refine le_trans (le_of_eq ?_) (add_le_add ih (step_log X))
    simp only [sum_sub_distrib,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
    ring

lemma avg_log (X : ℕ) : (∑ j ∈ Icc 1 X, 1/logs j) ≤ 2*X/logs X := by
  rw [le_div_iff₀ (logs_pos _),sum_mul]
  have he (j : ℕ) (hj : j ∈ Icc 1 X) : (1/logs j)*logs X ≤ 1+(logs X-logs j) := by
    have ht := logs_mono (mem_Icc.mp hj).2
    rw [mul_comm,mul_one_div,div_le_iff₀ (logs_pos _)]
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr (logs_ge j))]
  refine (sum_le_sum he).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,mul_one]
  linarith [deficit X]

def Good (C : ℝ) : Prop := 1 ≤ C ∧ ∀ x : ℕ, |harm x| ≤ C/logs x

lemma data (h : HarmonicAt 1) : ∃ C, Good C := by
  obtain ⟨C,hC,hg⟩ := h.global
  refine ⟨C+1,by linarith,fun x => ?_⟩
  rw [le_div_iff₀ (logs_pos _)]
  simpa only [pow_one] using (hg x).trans (le_add_of_nonneg_right zero_le_one)

lemma Good.pos (h : Good C) : 0 < C := zero_lt_one.trans_le h.1

lemma Good.avg (h : Good C) (X : ℕ) :
    (∑ j ∈ Icc 1 X, |harm j|) ≤ C * (2*X/logs X) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (avg_log X) h.pos.le)
  rw [mul_sum]
  exact sum_le_sum fun j _ => by rw [mul_one_div]; exact h.2 j

end B22Once
end
end UnitOnceEstimate

/- Source unit OnceLimit.lean -/
section UnitOnceLimit
/- m(t) = O(1/L(t)) gives primitive(y)=1+O(1/L(floor y))
   by one finite summation by parts. -/
noncomputable section
namespace B22Once
open Finset B22V2 B22Mob B22Mean

variable {x y C : ℝ} {X : ℕ}

lemma Good.residual_bound (h : Good C) (hy : 1 ≤ y) :
    |residual y| ≤ 3*C/logs ⌊y⌋₊ := by
  let X := ⌊y⌋₊
  have hX : 1 ≤ X := Nat.le_floor (by simpa using hy)
  have hxy : (X:ℝ) ≤ y := Nat.floor_le (zero_le_one.trans hy)
  have hp : (0:ℝ) < X := by exact_mod_cast hX
  have hl := logs_pos X
  have hc := h.pos
  have ht := residue_abs ((one_le_div hp).mpr hxy)
  rw [residual,abel_harm hX]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have hs := mul_le_mul ht (h.2 X) (abs_nonneg _) zero_le_one
  rw [one_mul] at hs
  refine (add_le_add hs (abs_sum_le_sum_abs _ _)).trans ?_
  have hb (d : ℕ) (hd : d ∈ Icc 1 (X-1)) :
      |(residue (y/↑(d+1:ℕ))-residue (y/d))*harm d| ≤ (1/y)*|harm d| := by
    have hd' : d+1 ≤ X := by have := (mem_Icc.mp hd).2; omega
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right
      (slope_step (mem_Icc.mp hd).1 ((Nat.cast_le.mpr hd').trans hxy)) (abs_nonneg _)
  refine (add_le_add le_rfl (sum_le_sum hb)).trans ?_
  rw [←mul_sum]
  have hg := (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (Nat.sub_le X 1))
    (fun j _ _ => abs_nonneg (harm j))).trans (h.avg X)
  have hh := mul_le_mul (one_div_le_one_div_of_le hp hxy) hg
    (sum_nonneg (fun _ _ => abs_nonneg _)) (by positivity)
  refine (add_le_add le_rfl hh).trans (le_of_eq ?_)
  change C / logs X + 1/(X:ℝ) * (C*(2*X/logs X)) = 3*C/logs X
  field_simp
  ring

theorem Good.primitive_bound (h : Good C) (hy : 1 ≤ y) :
    |primitive y - 1| ≤ 4*C/logs ⌊y⌋₊ := by
  have ht := primitive_identity hy
  have hp := zero_lt_one.trans_le hy
  have hX : (1:ℝ) ≤ (⌊y⌋₊:ℝ) := by exact_mod_cast Nat.le_floor (show (↑(1:ℕ):ℝ) ≤ y by simpa)
  have hl : logs ⌊y⌋₊ ≤ y := by
    unfold logs
    linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hX),
      Nat.floor_le hp.le]
  have he := (one_div_le_one_div_of_le (logs_pos _) hl).trans
    (div_le_div_of_nonneg_right h.1 (logs_pos _).le)
  rw [show primitive y - 1 = -(1/y)-residual y by linarith]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg,abs_of_pos (by positivity : 0 < 1/y)]
  exact (add_le_add he (h.residual_bound hy)).trans (le_of_eq (by ring))

end B22Once
end
end UnitOnceLimit

/- Source unit OnceChange.lean -/
section UnitOnceChange
/- A finite difference formula for the primitive. The error
   involves only the indices between the two cutoffs. -/
noncomputable section
namespace B22Once
open Finset B22V2 B22Mob B22Mean

variable {x y : ℝ} {a b : ℕ}

lemma split_at {R : Type*} [AddCommMonoid R] (f : ℕ → R) (h : a ≤ b) :
    (∑ j ∈ Icc 1 b, f j) = (∑ j ∈ Icc 1 a, f j) + ∑ j ∈ Ioc a b, f j := by
  have hd : Disjoint (Icc 1 a) (Ioc a b) := by
    rw [disjoint_left]
    exact fun i hi hj => not_lt.mpr (mem_Icc.mp hi).2 (mem_Ioc.mp hj).1
  rw [←sum_union hd]
  congr 1
  ext i
  simp only [mem_union,mem_Icc,mem_Ioc]
  omega

lemma primitive_diff (hx : 1 ≤ x) (hy : x ≤ y) :
    primitive y - primitive x - (Real.log y-Real.log x)*harm ⌊y⌋₊ =
      ∑ j ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, mu j/j * (Real.log x - Real.log j) := by
  have he := Nat.floor_mono hy
  have hp := zero_lt_one.trans_le hx
  have ht := hp.trans_le hy
  have hu (a b : ℕ) (hs : ∀ j ∈ Ioc a b, 1 ≤ j) :
      (∑ j ∈ Ioc a b, mu j/j * Real.log (y/j)) -
      (Real.log y - Real.log x)*(∑ j ∈ Ioc a b, mu j/j) =
      ∑ j ∈ Ioc a b, mu j/j * (Real.log x - Real.log j) := by
    rw [mul_sum,←sum_sub_distrib]
    refine sum_congr rfl fun j hj => ?_
    have hj' : (0:ℝ) < j := by exact_mod_cast hs j hj
    rw [Real.log_div ht.ne' hj'.ne']
    ring
  rw [primitive,primitive,harm,split_at _ he,split_at (fun i => mu i/i) he,mul_add]
  have hg : (∑ j ∈ Icc 1 ⌊x⌋₊, mu j/j * Real.log (y/j)) =
      (∑ j ∈ Icc 1 ⌊x⌋₊, mu j/j * Real.log (x/j)) +
      (Real.log y - Real.log x) * ∑ j ∈ Icc 1 ⌊x⌋₊, mu j/j := by
    rw [mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    have hj' : (0:ℝ) < j := by exact_mod_cast (mem_Icc.mp hj).1
    rw [Real.log_div ht.ne' hj'.ne',Real.log_div hp.ne' hj'.ne']
    ring
  rw [hg,←hu _ _ (fun j hj => (Nat.zero_le _).trans_lt (mem_Ioc.mp hj).1)]
  ring

lemma primitive_move (hx : 1 ≤ x) (hy : x ≤ y) :
    |primitive y - primitive x - (Real.log y-Real.log x)*harm ⌊y⌋₊| ≤
      (Real.log y - Real.log x)*((y-x+1)/x) := by
  have hp := zero_lt_one.trans_le hx
  have hl := sub_nonneg.mpr (Real.log_le_log hp hy)
  rw [primitive_diff hx hy]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have he (j : ℕ) (hj : j ∈ Ioc ⌊x⌋₊ ⌊y⌋₊) :
      |mu j/j * (Real.log x - Real.log j)| ≤ 1/x * (Real.log y - Real.log x) := by
    have h₁ : x < j := (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast (mem_Ioc.mp hj).1)
    have h₂ : (j:ℝ) ≤ y := (Nat.cast_le.mpr (mem_Ioc.mp hj).2).trans (Nat.floor_le (hp.le.trans hy))
    rw [abs_mul,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j),abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hp h₁.le))]
    have hu := (div_le_div_of_nonneg_right (mu_le j) (Nat.cast_nonneg j)).trans
      (one_div_le_one_div_of_le hp h₁.le)
    exact mul_le_mul hu
      (by linarith [Real.log_le_log (hp.trans h₁) h₂])
      (sub_nonneg.mpr (Real.log_le_log hp h₁.le)) (by positivity)
  refine (sum_le_card_nsmul _ _ _ he).trans ?_
  rw [nsmul_eq_mul,Nat.card_Ioc,Nat.cast_sub (Nat.floor_mono hy)]
  have hc : (⌊y⌋₊:ℝ) - ⌊x⌋₊ ≤ y-x+1 := by
    linarith [Nat.floor_le (hp.le.trans hy),Nat.lt_floor_add_one x]
  exact (mul_le_mul_of_nonneg_right hc (by positivity :
    0 ≤ 1/x * (Real.log y-Real.log x))).trans (le_of_eq (by ring))

end B22Once
end
end UnitOnceChange

/- Source unit OnceCurve.lean -/
section UnitOnceCurve
/- The real curve whose integer part is the original moving cutoff
   after imposing a fixed divisibility restriction. -/
noncomputable section
namespace B22Once
open Finset B22V2 B22Mob

def curve (n u a : ℕ) := Real.sqrt ((cap n:ℝ)/a) / u

variable {n u a : ℕ} {x y : ℝ}

theorem floor_curve (n u : ℕ) (ha : 1 ≤ a) : ⌊curve n u a⌋₊ = D n a/u := by
  have h : ⌊Real.sqrt ((cap n:ℝ)/a)⌋₊ = D n a := by
    have hp : (0:ℝ) < a := by exact_mod_cast ha
    have he (i : ℕ) : i ≤ ⌊Real.sqrt ((cap n:ℝ)/a)⌋₊ ↔ i ≤ D n a := by
      rw [Nat.le_floor_iff (Real.sqrt_nonneg _),Real.le_sqrt (Nat.cast_nonneg _)
        (by positivity),le_div_iff₀ hp,D,Nat.le_sqrt,Nat.le_div_iff_mul_le ha,sq]
      norm_cast
    exact le_antisymm ((he _).mp le_rfl) ((he _).mpr le_rfl)
  rw [curve,Nat.floor_div_natCast,h]

lemma curve_mono {b : ℕ} (n u : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    curve n u b ≤ curve n u a :=
  div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left
    (Nat.cast_nonneg _) (by exact_mod_cast ha) (Nat.cast_le.mpr hab))) (Nat.cast_nonneg _)

lemma curve_sq (n u : ℕ) (ha : 1 ≤ a) :
    curve n u a ^ 2 * a = (cap n:ℝ)/(u:ℝ)^2 := by
  have hp : (0:ℝ) < a := by exact_mod_cast ha
  rw [curve,div_pow,Real.sq_sqrt (by positivity)]
  field_simp

lemma curve_step (n u : ℕ) (ha : 1 ≤ a) :
    curve n u a ≤ (1+1/(a:ℝ))*curve n u (a+1) := by
  have hp : (0:ℝ) < a := by exact_mod_cast ha
  have hx : 0 ≤ curve n u (a+1) := by unfold curve; positivity
  have ht := (curve_sq n u ha).trans (curve_sq n u (a := a+1) (by omega)).symm
  push_cast at ht
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_self_pow₀
    (le_add_of_nonneg_right (by positivity) : (1:ℝ) ≤ 1+1/a) (by norm_num : (2:ℕ) ≠ 0)) (sq_nonneg _))
  field_simp
  linarith

lemma curve_log (n u : ℕ) (ha : 1 ≤ a) (hx : 1 ≤ curve n u (a+1)) :
    2 * (Real.log (curve n u a) - Real.log (curve n u (a+1))) =
      Real.log ((a:ℝ)+1) - Real.log (a:ℝ) := by
  have hp : (0:ℝ) < a := by exact_mod_cast ha
  have ht := (curve_sq n u ha).trans (curve_sq n u (a := a+1) (by omega)).symm
  push_cast at ht
  have hy := zero_lt_one.trans_le (hx.trans (curve_mono n u ha (Nat.le_succ a)))
  have hx' := zero_lt_one.trans_le hx
  have he := congrArg Real.log ht
  rw [Real.log_mul (by positivity) hp.ne',Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Nat.cast_ofNat] at he
  linarith

end B22Once
end
end UnitOnceCurve

/- Source unit OnceStep.lean -/
section UnitOnceStep
/- A single step along the moving square-root cutoff. The linear
   term is the signed harmonic mean, before summing over a. -/
noncomputable section
namespace B22Once
open Finset B22V2 B22Mob

variable {x y A L C : ℝ} {n a u : ℕ}

lemma log_unit (hA : 0 < A) :
    Real.log (A+1)-Real.log A ≤ 1/A ∧
    |(Real.log (A+1)-Real.log A)-1/A| ≤ (1/A)*(1/A) := by
  have hh := log_steps hA (show 0 < A+1 by positivity)
  rw [add_sub_cancel_left] at hh
  refine ⟨hh.2,?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr hh.2)]
  refine le_trans (show _ ≤ 1/A-1/(A+1) from by linarith [hh.1]) ?_
  field_simp
  linarith

lemma movement (hx : 1 ≤ x) (hxy : x ≤ y) (hA : 0 < A) (hL : 0 < L)
    (hy : y ≤ (1+1/A)*x) (hl : L^2 ≤ A) (hl' : L^2 ≤ x)
    (ht : 2*(Real.log y-Real.log x) = Real.log (A+1)-Real.log A) :
    2*|primitive y - primitive x - (Real.log y-Real.log x) * harm ⌊y⌋₊| ≤
      (1/A)*(2/L^2) := by
  have hp := zero_lt_one.trans_le hx
  have he : (y-x+1)/x ≤ 2/L^2 := by
    have hh : (y-x+1)/x ≤ 1/A + 1/x := by
      rw [div_le_iff₀ hp,add_mul,one_div_mul_cancel hp.ne']
      linarith
    exact hh.trans ((add_le_add (one_div_le_one_div_of_le (by positivity) hl)
      (one_div_le_one_div_of_le (by positivity) hl')).trans (le_of_eq (by ring)))
  refine (mul_le_mul_of_nonneg_left (primitive_move hx hxy) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [←mul_assoc,ht]
  exact mul_le_mul (log_unit hA).1 he (div_nonneg (by linarith) hp.le) (by positivity)

theorem Good.step (h : Good C) (hL : 0 < L) (ha : 1 ≤ a)
    (hx : 1 ≤ curve n u (a+1)) (hl : L^2 ≤ (a:ℝ)) (hl' : L^2 ≤ curve n u (a+1)) :
    |harm (D n a/u)/a - 2*(primitive (curve n u a) - primitive (curve n u (a+1)))| ≤
      (1/(a:ℝ))*((2+C)/L^2) := by
  let y := curve n u a
  let x := curve n u (a+1)
  have hp : 0 < (a:ℝ) := by exact_mod_cast ha
  have he := curve_log n u ha hx
  have hv := movement hx (curve_mono n u ha (Nat.le_succ a)) hp hL
    (curve_step n u ha) hl hl' he
  have hg : |harm ⌊y⌋₊| ≤ C := (h.2 _).trans (div_le_self h.pos.le (logs_ge _))
  have hh : |(Real.log ((a:ℝ)+1)-Real.log a)-1/a| ≤ (1/a)*(1/L^2) :=
    (log_unit hp).2.trans (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le
      (by positivity) hl) (by positivity))
  have hb := mul_le_mul hh hg (abs_nonneg _) (by positivity)
  rw [←abs_mul] at hb
  rw [←floor_curve n u ha,abs_sub_comm]
  rw [←abs_of_pos (by norm_num : (0:ℝ) < 2),←abs_mul] at hv
  refine (le_of_eq ?_).trans ((abs_add_le _ _).trans ((add_le_add hv hb).trans (le_of_eq (by ring))))
  rw [←he]
  unfold y
  ring_nf

end B22Once
end
end UnitOnceStep

/- Source unit OnceWindow.lean -/
section UnitOnceWindow
/- Uniform room for the cutoffs in the small smooth-factor range. -/
noncomputable section
namespace B22Once
open Finset Filter B22Mob B22Dual
open B22V2 hiding band

variable {n a r t u : ℕ}

structure Window (n u : ℕ) : Prop where
  hn : 1 ≤ n
  ha : ∀ a ∈ band n, logs n ^ 2 ≤ (a:ℝ)
  hc : ∀ a ∈ band n, logs n ^ 2 ≤ ((D n a/u:ℕ):ℝ)
  hd : ∀ a ∈ band n, logs n ≤ 33 * logs (D n a/u)

lemma room : ∀ᶠ n : ℕ in atTop, 2 * logs n ^ 2 ≤ (n:ℝ)^(1/32:ℝ) := by
  filter_upwards [logs_tendsto.eventually (eventually_ge_atTop 2),
    logs_lt_power (by norm_num : (0:ℝ) < 1/32) 3] with n hl he
  exact (mul_le_mul_of_nonneg_right hl (sq_nonneg _)).trans ((le_of_eq (by ring)).trans he)

lemma window (hn : 1 ≤ n) (hL : 2 * logs n ^ 2 ≤ (n:ℝ)^(1/32:ℝ))
    (hr : 1 ≤ r) (ht : 1 ≤ t)
    (hr' : (r:ℝ) ≤ (n:ℝ)^(1/192:ℝ)) (ht' : (t:ℝ) ≤ (n:ℝ)^(5/192:ℝ)) :
    Window n (r*t) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hl : 1 ≤ logs n^2 := one_le_pow₀ (logs_ge _)
  have hu : (↑(r*t:ℕ):ℝ) ≤ (n:ℝ)^(1/32:ℝ) := by
    rw [Nat.cast_mul]
    refine (mul_le_mul hr' ht' (by positivity) (by positivity)).trans (le_of_eq ?_)
    rw [←Real.rpow_add hp]; norm_num
  have hv : ⌊logs n^2⌋₊ + 1 ≤ U n / (r*t) := by
    rw [Nat.le_div_iff_mul_le (Nat.mul_pos hr ht)]
    apply Nat.le_floor
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    have hh : (⌊logs n^2⌋₊:ℝ) + 1 ≤ (n:ℝ)^(1/32:ℝ) :=
      le_trans (by linarith [Nat.floor_le (sq_nonneg (logs n))]) hL
    refine (mul_le_mul hh hu (by positivity) (by positivity)).trans (le_of_eq ?_)
    rw [← Real.rpow_add hp]; norm_num
  have he : logs n^2 ≤ (↑(U n / (r*t):ℕ):ℝ) :=
    (Nat.lt_floor_add_one _).le.trans (by exact_mod_cast hv)
  have hw (a : ℕ) (ha : a ∈ band n) : U n/(r*t) ≤ D n a/(r*t) :=
    Nat.div_le_div_right (D_range hn ha).1
  refine ⟨hn,?_,fun a ha => he.trans (Nat.cast_le.mpr (hw a ha)),?_⟩
  · intro a ha
    have hx : U n ≤ B₁ n := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast hn) (by norm_num))
    exact he.trans (Nat.cast_le.mpr ((Nat.div_le_self ..).trans
      (hx.trans (mem_Ioc.mp ha).1.le)))
  · intro a ha
    have hh := smooth_log hn hr ht hr' ht'
    rw [Nat.div_div_eq_div_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (logs_mono (hw a ha)) (by norm_num))

lemma Window.lower (w : Window n u) (ha : a ∈ band n) :
    logs n^2 ≤ curve n u a := by
  have he := w.hc a ha
  rw [←floor_curve _ _ (band_mem ha).1] at he
  exact he.trans (Nat.floor_le (by unfold curve; positivity))

lemma Window.room (w : Window n u) (ha : a ∈ band n) : 1 ≤ curve n u a :=
  (one_le_pow₀ (logs_ge _)).trans (w.lower ha)

end B22Once
end
end UnitOnceWindow

end B22V3Proof
