import Conjectures.Goldbach.FfsumGap.GapLight
import Conjectures.Goldbach.FfsumGap.GapPower

/- Fixed depth sums in characteristic two. Adapted from Changlong Du,
OurGoldbachProofs/char2-twin-primes-goldbach 2e6d1e78, Part64.
Source mapping and MIT and Apache notices accompany the main file. -/


/- Source Part64CollarMassCore -/
namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset Filter MeasureTheory
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A GoldbachF2tExp2CorrAux.Part27b2CS
open SuperPolyChar2.Part36b1b SuperPolyChar2.Part46f SuperPolyChar2.Part46h1
open SuperPolyChar2.Part63 SuperPolyChar2.Part63.S86CaseTwo SuperPolyChar2.Part63.S94Splice
open SuperPolyChar2.Part63.S86.CaseOne
open scoped Classical Topology
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance CollarMassCorefintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i

set_option maxHeartbeats 4000000 in
def absoluteEntry (x : ℝ) (m k : ℕ) (h F : K[X]) : ℝ :=
  |movingSmoothCollar m (s86SmoothDegreeWeight x m) F| * guardedGamma k (F+h)

set_option maxHeartbeats 4000000 in
def heavyConst (K : Type*) [Field K] [Fintype K] : ℝ :=
  freqDecayConst K * FourierMoment collarSchwartz (FExp+1) * FourierMoment spliceSchwartz (YExp+1)

set_option maxHeartbeats 4000000 in
omit [CharP K 2] in
theorem heavyConst_nonneg : 0≤heavyConst K := by
  have gp := gap_pos
  unfold heavyConst
  apply mul_nonneg (mul_nonneg _ (integral_nonneg fun _ => by positivity)) (integral_nonneg fun _ => by positivity)
  unfold freqDecayConst freqConst Part52JointBinBound.rate
  positivity

set_option maxHeartbeats 4000000 in
theorem guarded_heavy {n m k : ℕ} (hn : 3*gapN≤ n) (hm : n-gapN≤ m ∧ m≤ n) (hk : n-gapN≤ k ∧ k≤ n)
    {h : K[X]} (h0 : h≠0) (ha : qK K=2 → X*(X+1)∣h) {δ : ℝ} (d0 : 0<δ) (d1 : δ≤1) :
    (∑ F : MonicDegK K m, if GoodPair n h F.val ∧ heavySmoothRegion δ m F.val then
        absoluteEntry (1/δ) m k h F.val else 0) / (qK K:ℝ)^m ≤
      heavyConst K * movingSingular h * Real.exp (-(3:ℝ)/(100*δ)) := by
  have gp := gap_pos
  have mp : 0 < m := by omega
  have mr : 0<(m:ℝ) := by exact_mod_cast mp
  have c : 0 ≤ δ*(m:ℝ)*(k:ℝ) := by positivity
  let f := collarSchwartz
  let g := spliceSchwartz
  have point (F : MonicDegK K m) :
      (if GoodPair n h F.val ∧ heavySmoothRegion δ m F.val then absoluteEntry (1/δ) m k h F.val else 0) ≤
      (δ*(m:ℝ)*(k:ℝ))*(if GoodPair n h F.val ∧ heavySmoothRegion δ m F.val then
        ‖schwartzMu f (δ*m) ((m:ℝ)/2) F.val‖*‖schwartzMu g k 0 (F.val+h)‖ else 0) := by
    by_cases hh : GoodPair n h F.val ∧ heavySmoothRegion δ m F.val
    · rw [ite_eq_left hh,ite_eq_left hh]
      unfold absoluteEntry guardedGamma
      split
      · have N := normalized_collar_abs mp F.prop.1 F.prop.2 d0
        rw [abs_div,abs_of_pos mr,div_eq_iff mr.ne'] at N
        rw [N,fixedGammaUnnormalized,abs_mul,abs_of_nonneg (Nat.cast_nonneg k),fixedGamma_abs]
        unfold f g
        apply le_of_eq
        ring
      · simp only [mul_zero]
        positivity
    · rw [ite_eq_right hh,ite_eq_right hh,mul_zero]
  apply (div_le_div_of_nonneg_right (sum_le_sum fun F _ => point F) (by positivity)).trans
  rw [←mul_sum,mul_div_assoc]
  exact (unequal_heavy_schwartz hn hm hk d0 d1 h0 ha f g ((m:ℝ)/2) 0).trans_eq (by unfold heavyConst f g; ring)

set_option maxHeartbeats 4000000 in
theorem exceptional_adjacent_mass (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {δ : ℝ} (d0 : 0<δ) (d1 : δ≤1) :
    ∃ C : ℝ, 0<C ∧ ∀ {n m : ℕ} {h : K[X]}, n-gapN≤ m → m≤ n →
      (∑ F ∈ sqfullExceptional (K:=K) δ m, if GoodPair n h F.val then
        ((monicDivisorsK F.val).card:ℝ)*(monicDivisorsK (F.val+h)).card else 0)/(qK K:ℝ)^m ≤
        C*(qK K:ℝ)^(-δ*m/4:ℝ) := by
  have gp := gap_pos
  obtain ⟨B,b₀,T⟩ := tauK_le_const_mul_rpow (K:=K) (ε:=δ/8) (by positivity)
  let q : ℝ := qK K
  have q₀ : 0<q := qK_cast_pos (K:=K)
  have q₁ : 1<q := by linarith [qK_cast_ge_two (K:=K)]
  let V := (1-q^(-(1/2:ℝ)))⁻¹ ^2
  have v₀ : 0<V := by
    unfold V
    have hlt : q^(-(1/2:ℝ))<1 := by
      rw [Real.rpow_neg q₀.le]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow q₁ (by norm_num))
    exact sq_pos_of_pos (inv_pos.mpr (sub_pos.mpr hlt))
  refine ⟨B^2*V*q^(1/2+(gapN:ℝ)/4),by positivity,?_⟩
  intro n m h hl hu
  let E := sqfullExceptional (K:=K) δ m
  let W := B*q^((δ/8)*n)
  have part (F : MonicDegK K m) : (if GoodPair n h F.val then
      ((monicDivisorsK F.val).card:ℝ)*(monicDivisorsK (F.val+h)).card else 0)≤W^2 := by
    split
    · rename_i hf
      rw [pow_two]
      have g (G : K[X]) (gM : G.Monic) (gD : G.natDegree≤ n) :
          ((monicDivisorsK G).card:ℝ) ≤ W :=
        (T G gM).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le q₁.le
            (mul_le_mul_of_nonneg_left (by exact_mod_cast gD) (by positivity))) b₀.le)
      exact mul_le_mul (g _ F.prop.1 (by rw [F.prop.2]; exact hu)) (g _ hf.2.1 hf.2.2)
        (Nat.cast_nonneg _) (by positivity)
    · positivity
  have nn : (n:ℝ)≤(m:ℝ)+gapN := by exact_mod_cast (show n≤ m+gapN by omega)
  have ep : (1:ℝ)/2-δ*m/2+(δ/8*n)*2≤1/2+(gapN:ℝ)/4+(-δ*m/4) := by
    nlinarith only [mul_le_mul_of_nonneg_left nn d0.le,mul_le_mul_of_nonneg_right d1 (Nat.cast_nonneg (α:=ℝ) gapN)]
  change _/q^m ≤ _
  calc
    _ ≤ (∑ _F∈E,W^2)/q^m :=
      div_le_div_of_nonneg_right (sum_le_sum fun F _=>part F) (by positivity)
    _ = ((E.card:ℝ)/q^m)*W^2 := by rw [sum_const,nsmul_eq_mul]; ring
    _ ≤ V*q^(1/2-δ*m/2:ℝ)*W^2 :=
      mul_le_mul_of_nonneg_right (exceptional_card d0.le m) (by positivity)
    _ = B^2*V*q^(1/2-δ*m/2+(δ/8*n)*2:ℝ) := by
      unfold W
      rw [mul_pow,←Real.rpow_mul_natCast q₀.le,Real.rpow_add q₀]
      norm_num
      ring
    _ ≤ B^2*V*q^(1/2+(gapN:ℝ)/4+(-δ*m/4):ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le q₁.le ep) (by positivity)
    _ = _ := by rw [Real.rpow_add q₀,mul_assoc,mul_assoc]; ring

set_option maxHeartbeats 4000000 in
omit [CharP K 2] in
theorem entry_divisor_bound {m k : ℕ} (hm : 0 < m) {h : K[X]} {δ : ℝ}
    (d0 : 0<δ) (d1 : δ≤1) (F : MonicDegK K m) :
    absoluteEntry (1/δ) m k h F.val ≤
      ((m:ℝ)*(k:ℝ)*supBound collarSchwartz*supBound spliceSchwartz) *
        ((monicDivisorsK F.val).card:ℝ)*(monicDivisorsK (F.val+h)).card := by
  have gp := gap_pos
  unfold absoluteEntry guardedGamma
  have mr : 0<(m:ℝ) := by exact_mod_cast hm
  split
  · have Z := normalized_collar_abs hm F.prop.1 F.prop.2 d0
    rw [abs_div,abs_of_pos mr,div_eq_iff mr.ne'] at Z
    rw [Z,fixedGammaUnnormalized,abs_mul,abs_of_nonneg (Nat.cast_nonneg k),fixedGamma_abs]
    have A := schwartzMu_divisor_bound collarSchwartz (δ*m) ((m:ℝ)/2) F.val
    have B := schwartzMu_divisor_bound spliceSchwartz k 0 (F.val+h)
    have P := mul_le_of_le_one_left (norm_nonneg (schwartzMu collarSchwartz (δ*m) ((m:ℝ)/2) F.val)) d1
    have M := (mul_le_mul_of_nonneg_right (P.trans A) mr.le)
    exact (mul_le_mul M (mul_le_mul_of_nonneg_left B (Nat.cast_nonneg k))
      (by positivity) (mul_nonneg (mul_nonneg (supBound_nonneg _) (Nat.cast_nonneg _)) mr.le)).trans_eq
      (by ring)
  · rw [mul_zero]
    unfold supBound
    positivity

end
end SuperPolyChar2.Gap


/- Source Part64CollarTrichotomy -/
namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset Filter MeasureTheory
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A GoldbachF2tExp2CorrAux.Part27b2CS
open SuperPolyChar2.Part36b1b SuperPolyChar2.Part46f SuperPolyChar2.Part46h1
open SuperPolyChar2.Part63 SuperPolyChar2.Part63.S86CaseTwo SuperPolyChar2.Part63.S94Splice
open SuperPolyChar2.Part63.S86.CaseOne
open scoped Classical Topology
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance CollarTrichotomyfintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i

set_option maxHeartbeats 4000000 in
def unsignedCollar (x : ℝ) (m k : ℕ) (h : K[X]) : ℝ :=
  ∑ F∈monics K m, if IsCoprime h F then absoluteEntry x m k h F else 0

set_option maxHeartbeats 4000000 in
omit [CharP K 2] in
theorem absoluteEntry_nonneg (x : ℝ) (m k : ℕ) (h F : K[X]) :
    0≤absoluteEntry x m k h F := by
  have gp := gap_pos
  unfold absoluteEntry
  exact mul_nonneg (abs_nonneg _) (guardedGamma_nonneg k (F+h))

set_option maxHeartbeats 4000000 in
omit [CharP K 2] in
theorem unsignedCollar_nonneg (x : ℝ) (m k : ℕ) (h : K[X]) :
    0≤unsignedCollar x m k h :=
  sum_nonneg fun F _ => by
    split
    · exact absoluteEntry_nonneg x m k h F
    · exact le_rfl

set_option maxHeartbeats 4000000 in
theorem collar_trichotomy {x : ℝ} (hx : 20000<x) :
    ∃ D : ℝ, 0≤D ∧ ∀ {n m k : ℕ} {h : K[X]}, 3*gapN≤ n →
      n-gapN≤ m → m≤ n → n-gapN≤ k → k≤ n → h≠0 → (qK K=2 → X*(X+1)∣h) →
      unsignedCollar x m k h / (qK K:ℝ)^m ≤
        (∑ F∈family x m h, entry x m h (guardedGamma k) F)/(qK K:ℝ)^m +
        heavyConst K*movingSingular h*Real.exp (-(3:ℝ)/(100*(1/x))) +
        D*(m:ℝ)^2*(qK K:ℝ)^(-(1/x)*m/4:ℝ) := by
  have gp := gap_pos
  let δ : ℝ := 1/x
  have x₀ : 0<x := by linarith
  have d₀ : 0<δ := one_div_pos.mpr x₀
  have d₁ : δ≤1 := (div_le_iff₀ x₀).mpr (by linarith)
  have xx : 1/δ=x := one_div_one_div x
  obtain ⟨C,c₀,EX⟩ := exceptional_adjacent_mass K d₀ d₁
  let A := supBound collarSchwartz * supBound spliceSchwartz
  have a₀ : 0≤A := mul_nonneg (supBound_nonneg _) (supBound_nonneg _)
  refine ⟨2*A*C,by positivity,?_⟩
  intro n m k h hn ml mu kl ku h0 hA
  have mp : 0 < m := by omega
  let q : ℝ := qK K
  let S := sqfullExceptional (K:=K) δ m
  let P (F : MonicDegK K m) := if IsCoprime h F.val then absoluteEntry x m k h F.val else 0
  let L (F : MonicDegK K m) := if F.val∈family x m h then absoluteEntry x m k h F.val else 0
  let H (F : MonicDegK K m) := if GoodPair n h F.val ∧ heavySmoothRegion δ m F.val then
    absoluteEntry x m k h F.val else 0
  let τ (F : MonicDegK K m) :=
    if GoodPair n h F.val then ((monicDivisorsK F.val).card:ℝ)*(monicDivisorsK (F.val+h)).card else 0
  let E (F : MonicDegK K m) := if F∈S then ((m:ℝ)*(k:ℝ)*A)*τ F else 0
  have τ0 (F : MonicDegK K m) : 0≤τ F := by
    unfold τ
    split
    · exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact le_rfl
  have en (F) : 0≤E F := by
    unfold E τ
    split
    · split <;> positivity
    · exact le_rfl
  have ln (F) : 0≤L F := by
    unfold L
    split
    · exact absoluteEntry_nonneg ..
    · exact le_rfl
  have hn' (F) : 0≤H F := by
    unfold H
    split
    · exact absoluteEntry_nonneg ..
    · exact le_rfl
  have split (F : MonicDegK K m) : P F ≤ L F+H F+E F := by
    by_cases g0 : GoodPair n h F.val
    · rw [show P F=absoluteEntry x m k h F.val from ite_eq_left g0.1]
      by_cases exc : F∈S
      · have b := entry_divisor_bound mp d₀ d₁ (h:=h) (k:=k) F
        rw [xx] at b
        have be : absoluteEntry x m k h F.val ≤ E F := b.trans_eq (by
          unfold E τ A; rw [ite_eq_left exc,ite_eq_left g0]; ring)
        exact be.trans (le_add_of_nonneg_left (add_nonneg (ln F) (hn' F)))
      have sq : ((sqfullPartK F.val).natDegree:ℝ)≤δ*m := by
        by_contra! d
        exact exc (mem_filter.mpr ⟨mem_univ _,d⟩)
      by_cases heavy : (2:ℝ)/5*m < ((smoothPart (δ*m) F.val).natDegree:ℝ)
      · rw [show H F=absoluteEntry x m k h F.val from ite_eq_left ⟨g0,⟨sq,heavy⟩⟩]
        linarith only [ln F,en F]
      · have sim : Simple ⌈(m:ℝ)/x⌉₊ F.val := by
          intro R r hr
          obtain ⟨rm,ri,_,rd⟩ := rough_properties F.prop.1 r
          have ry : δ*m≤R.natDegree := by
            have E : (m:ℝ)/x ≤ R.natDegree := Nat.ceil_le.mp rd
            rw [show δ*(m:ℝ)=(m:ℝ)/x by unfold δ; ring]
            exact E
          exact (not_lt_of_ge sq) (rough_repeat_exceptional F.prop.1.ne_zero rm ri.prime hr
            (mul_pos d₀ (by exact_mod_cast mp)) ry)
        have e : δ*m=(m:ℝ)/x := by unfold δ; ring
        have co := smoothPart_eq_cofactor (y:=δ*m) F.prop.1 (by rwa [e])
        have b : (5:ℝ)*((cofactor ⌈(m:ℝ)/x⌉₊ F.val).natDegree:ℝ) ≤ 2*m := by
          rw [e] at co
          rw [←co,←e]
          linarith only [le_of_not_gt heavy]
        have mem : F.val ∈ family x m h :=
          mem_filter.mpr ⟨mem_monic_layer.mpr F.prop,g0.1,sim,by exact_mod_cast b⟩
        rw [show L F=absoluteEntry x m k h F.val from ite_eq_left mem]
        linarith only [hn' F,en F]
    · have zero : P F=0 := by
        by_cases hF : IsCoprime h F.val
        · have noG : ¬ ((F.val+h).Monic ∧ (F.val+h).natDegree=k) :=
            fun good => g0 ⟨hF,good.1,good.2.trans_le ku⟩
          rw [show P F=_ from ite_eq_left hF,absoluteEntry,guardedGamma,ite_eq_right noG,mul_zero]
        · exact ite_eq_right hF
      rw [zero]
      exact add_nonneg (add_nonneg (ln F) (hn' F)) (en F)
  have p : (∑ F,P F) = unsignedCollar x m k h := by
    unfold unsignedCollar monics
    rw [sum_image Subtype.val_injective.injOn]
  have l : (∑ F,L F) = ∑ F∈family x m h, entry x m h (guardedGamma k) F := by
    let test (F : K[X]) : ℝ := if F∈family x m h then absoluteEntry x m k h F else 0
    change (∑ F : MonicDegK K m, test F.val)=_
    rw [←show (∑ F∈monics K m,test F)=(∑ F : MonicDegK K m,test F.val) from by
      unfold monics; rw [sum_image Subtype.val_injective.injOn]]
    unfold test
    rw [←sum_filter]
    have ww : (monics K m).filter (fun F => F∈family x m h)=family x m h := by
      ext F
      exact ⟨fun e=>(mem_filter.mp e).2,
        fun e=>mem_filter.mpr ⟨(mem_filter.mp e).1,e⟩⟩
    rw [ww]
    rfl
  have KHeavy := guarded_heavy hn ⟨ml,mu⟩ ⟨kl,ku⟩ h0 hA d₀ d₁
  rw [xx] at KHeavy
  have e : (∑ F,E F)/q^m ≤ (2*A*C)*(m:ℝ)^2*q^(-δ*m/4:ℝ) := by
    have es : (∑ F,E F) = ((m:ℝ)*(k:ℝ)*A) * ∑ F∈S,τ F := by
      unfold E
      rw [←sum_filter,←mul_sum]
      have sq : ((univ : Finset (MonicDegK K m)).filter (fun a=>a∈S))=S :=
        by ext; simp
      rw [sq]
    rw [es,mul_div_assoc]
    have mm : (k:ℝ)≤2*m := by exact_mod_cast (show k≤2*m by omega)
    have ascal : (m:ℝ)*(k:ℝ)*A ≤ 2*A*(m:ℝ)^2 := by
      nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left mm (Nat.cast_nonneg (α:=ℝ) m)) a₀]
    have expB : (∑ F∈S,τ F)/q^m ≤ C*q^(-δ*m/4:ℝ) := EX (h:=h) ml mu
    exact (mul_le_mul ascal expB
       (div_nonneg (sum_nonneg fun F _=>τ0 F) (pow_nonneg (qK_cast_pos (K:=K)).le _))
       (by positivity)).trans_eq (by ring)
  have S := sum_le_sum (s:=univ) (fun F _=>split F)
  rw [sum_add_distrib,sum_add_distrib,p,l] at S
  have LL := div_le_div_of_nonneg_right S (show 0≤q^m by positivity)
  rw [add_div,add_div] at LL
  apply LL.trans
  exact add_le_add (add_le_add le_rfl KHeavy) e

end
end SuperPolyChar2.Gap


/- Source Part64CollarActual -/
namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset Filter MeasureTheory
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A GoldbachF2tExp2CorrAux.Part27b2CS
open SuperPolyChar2.Part36b1b SuperPolyChar2.Part46f SuperPolyChar2.Part46h1
open SuperPolyChar2.Part63 SuperPolyChar2.Part63.S86CaseTwo SuperPolyChar2.Part63.S94Splice
open SuperPolyChar2.Part63.S86.CaseOne
open scoped Classical Topology
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance CollarActualfintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i

set_option maxHeartbeats 4000000 in
theorem unsigned_collar_uniform (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    ∃ C : ℝ, 0<C ∧ ∀ x : ℝ, 20000<x → ∀ᶠ n : ℕ in atTop,
      ∀ H : K[X], Admissible n H → ∀ m k : ℕ, n-gapN≤ m → m≤ n → n-gapN≤ k → k≤ n →
      unsignedCollar x m k H ≤ s86MovingScale m H * (C*smoothCollarRate x) := by
  have gp := gap_pos
  obtain ⟨B,b₀,L⟩ := unequal_light_uniform K
  let D := heavyConst K * expAbsorptionConst
  have d₀ : 0≤D := mul_nonneg heavyConst_nonneg expAbsorptionConst_pos.le
  refine ⟨B+D+1,by positivity,?_⟩
  intro x hx
  have xp : 0<x := by linarith
  have rp : 0<smoothCollarRate x := rate_pos (by linarith)
  obtain ⟨E,e₀,T⟩ := collar_trichotomy (K:=K) hx
  obtain ⟨N,EN⟩ := eventually_atTop.1 ((exceptional_decay (K:=K) E (one_div_pos.mpr xp)).eventually
    (gt_mem_nhds (show 0<smoothCollarRate x/9 by positivity)))
  filter_upwards [L x hx,eventually_ge_atTop (N+gapN),eventually_ge_atTop (3*gapN)] with n HN J Q
  intro H ha m k ml mu kl ku
  let σ := movingSingular H
  let R := smoothCollarRate x
  let q := (qK K:ℝ)^m
  have q₀ : 0<q := pow_pos (qK_cast_pos (K:=K)) _
  have σ₁ : (1:ℝ)/9≤σ := movingSingular_ge_ninth ha.2.2
  have σ₀ : 0<σ := by linarith
  have Lm := HN H ha.1.ne_zero ha.2.1.le ha.2.2 k m kl ku ml mu
  have P := T Q ml mu kl ku ha.1.ne_zero ha.2.2
  have e : E*(m:ℝ)^2*(qK K:ℝ)^(-(1/x)*m/4:ℝ) ≤ σ*R := by
    apply ((EN m (show N≤ m by omega)).le).trans
    have z := mul_le_mul_of_nonneg_right σ₁ rp.le
    linarith only [z]
  change unsignedCollar x m k H ≤ (q*σ)*((B+D+1)*R)
  have LB : (∑ F∈family x m H,entry x m H (guardedGamma k) F)/q ≤ σ*(B*R) := by
    apply (div_le_iff₀ q₀).mpr
    exact Lm.trans_eq (by unfold s86MovingScale q σ R; ring)
  have HB : heavyConst K*σ*Real.exp (-(3:ℝ)/(100*(1/x)))≤σ*(D*R) := by
    exact (mul_le_mul_of_nonneg_left (exp_absorb (show (2:ℝ)≤ x by linarith)) (mul_nonneg heavyConst_nonneg σ₀.le)).trans_eq
      (by unfold D R; ring)
  exact ((div_le_iff₀ q₀).mp (P.trans (add_le_add (add_le_add LB HB) e))).trans_eq (by ring)

set_option maxHeartbeats 4000000 in
def CollarTerms (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop :=
  ∃ C : ℝ, 0<C ∧ ∀ x : ℝ, 20000<x → ∀ᶠ n : ℕ in atTop,
    ∀ H : K[X], Admissible n H →
      |movingGatedBracket (n-gapN) H (movingSmoothCollar (n-gapN) (s86SmoothDegreeWeight x (n-gapN)))
          (fixedGammaUnnormalized n)| / scale n H +
      |movingGatedBracket (n-gapN) H (fixedGammaUnnormalized (n-gapN))
          (movingSmoothCollar n (s86SmoothDegreeWeight x n))| / scale n H
      ≤ C*smoothCollarRate x

set_option maxHeartbeats 4000000 in
omit [CharP K 2] in
theorem left_collar_to_unsigned {n : ℕ} (hn : 0 < n) {H : K[X]}
    (hm : H.Monic) (hd : H.natDegree=n) (x : ℝ) :
    |movingGatedBracket (n-gapN) H (movingSmoothCollar (n-gapN) (s86SmoothDegreeWeight x (n-gapN)))
      (fixedGammaUnnormalized n)| ≤ unsignedCollar x (n-gapN) n H := by
  have gp := gap_pos
  unfold movingGatedBracket unsignedCollar
  apply (abs_sum_le_sum_abs _ _).trans_eq
  rw [monics,sum_image Subtype.val_injective.injOn]
  apply sum_congr rfl
  intro F _
  by_cases e : IsCoprime H F.val
  · have h := monic_add_full hm hd (by rw [F.prop.2]; omega)
    simp only [e,ite_true,abs_mul,absoluteEntry,guardedGamma,ite_eq_left h]
  · simp only [e,ite_false,abs_zero]

set_option maxHeartbeats 4000000 in
theorem right_collar_to_unsigned {n : ℕ} (hn : gapN ≤ n) {H : K[X]}
    (hm : H.Monic) (hd : H.natDegree=n) (x : ℝ) :
    |movingGatedBracket (n-gapN) H (fixedGammaUnnormalized (n-gapN))
      (movingSmoothCollar n (s86SmoothDegreeWeight x n))| ≤ unsignedCollar x n (n-gapN) H := by
  have gp := gap_pos
  unfold movingGatedBracket unsignedCollar
  let f (G : K[X]) := if IsCoprime H G then absoluteEntry x n (n-gapN) H G else 0
  apply (abs_sum_le_sum_abs _ _).trans
  have eq :
      (∑ F : MonicDegK K (n-gapN), |if IsCoprime H F.val then
        fixedGammaUnnormalized (n-gapN) F.val * movingSmoothCollar n (s86SmoothDegreeWeight x n) (F.val+H)
        else 0|) =
      ∑ F∈monics K (n-gapN), f (F+H) := by
    rw [monics,sum_image Subtype.val_injective.injOn]
    apply sum_congr rfl
    intro F _
    have hit : F.val+H+H=F.val := by rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
    by_cases e : IsCoprime H F.val
    · have ee := (equal_coprime_reflection H F.val).mpr e
      simp only [f,e,ee,ite_true,absoluteEntry,guardedGamma,hit,ite_eq_left F.prop,abs_mul]
      ring
    · have ee : ¬ IsCoprime H (F.val+H) := fun h=>e ((equal_coprime_reflection H F.val).mp h)
      simp only [f,e,ee,ite_false,abs_zero]
  rw [eq,reflect_sum gap_pos hn hm hd f]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun j _ _ => by
    unfold f
    split
    · exact absoluteEntry_nonneg ..
    · exact le_rfl)

set_option maxHeartbeats 4000000 in
theorem unequal_collar_terms : CollarTerms K := by
  have gp := gap_pos
  obtain ⟨C,c₀,U⟩ := unsigned_collar_uniform K
  let q := (qK K:ℝ)
  have q₀ : 0<q := qK_cast_pos (K:=K)
  refine ⟨(1+q^gapN)*C,by positivity,?_⟩
  intro x hx
  filter_upwards [U x hx,eventually_ge_atTop (3*gapN)] with n W N
  intro H ha
  let σ := movingSingular H
  let R := smoothCollarRate x
  have σ₀ : 0<σ := (by norm_num : (0:ℝ)<1/9).trans_le (movingSingular_ge_ninth ha.2.2)
  have p : 0<scale n H := mul_pos (pow_pos q₀ _) σ₀
  have L := (left_collar_to_unsigned (show 0 < n by omega) ha.1 ha.2.1 x).trans
    (W H ha (n-gapN) n (by omega) (by omega) (by omega) (by omega))
  have RR := (right_collar_to_unsigned (show gapN ≤ n by omega) ha.1 ha.2.1 x).trans
    (W H ha n (n-gapN) (by omega) (by omega) (by omega) (by omega))
  have eq₁ : s86MovingScale (n-gapN) H = scale n H := rfl
  have eq₂ : s86MovingScale n H = scale n H * q^gapN := by
    unfold s86MovingScale scale q
    conv_lhs => rw [show n=(n-gapN)+gapN by omega,pow_add]
    ring
  rw [eq₁] at L
  rw [eq₂] at RR
  have LC : |movingGatedBracket (n-gapN) H (movingSmoothCollar (n-gapN) (s86SmoothDegreeWeight x (n-gapN)))
      (fixedGammaUnnormalized n)| / scale n H ≤ C*R := (div_le_iff₀ p).mpr (L.trans_eq (by unfold R; ring))
  have RC : |movingGatedBracket (n-gapN) H (fixedGammaUnnormalized (n-gapN))
      (movingSmoothCollar n (s86SmoothDegreeWeight x n))| / scale n H ≤ q^gapN*C*R :=
    (div_le_iff₀ p).mpr (RR.trans_eq (by unfold R; ring))
  exact (add_le_add LC RC).trans_eq (by ring)

end
end SuperPolyChar2.Gap
