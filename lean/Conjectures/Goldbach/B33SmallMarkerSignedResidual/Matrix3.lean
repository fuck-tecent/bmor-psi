import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Matrix1
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Matrix2
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared18

section

namespace B33HighPrimeNonzeroAggregate

open Finset B33HighPrimeCollisions B33HighPrimeModulusAverage B33HighPrimeSquaredWeight
open B33HighPrimeGcdMass
open scoped Classical SchwartzMap
noncomputable section

def frequency (s : ℤ) (u : ℕ) : ℤ := s*u

def phaseD (a : ℕ) (k : ℕ×ℕ → ℤ) (s₁ s₂ : ℤ) (x : Quad) (u v : ℕ) : ℤ :=
  (a:ℤ)*phase (k x.1) (k x.2) x.1.1 x.1.2 x.2.1 x.2.2
    (frequency s₁ u,frequency s₂ v)

def cparam (M : ℝ) (δ r : ℕ) (h : ℤ) : ℝ := (h:ℝ)*M/((δ:ℝ)*r)
def dparam (a δ n r : ℕ) (h : ℤ) : ℝ := (a:ℝ)*h/((n:ℝ)*δ*r)

theorem signed_frequency_le {s : ℤ} (hs : s.natAbs=1) {u H : ℕ} (hu : u ≤ H) :
    |(frequency s u:ℝ)| ≤ H := by
  have hsZ : |s|=(1:ℤ) := by rw [←Int.natCast_natAbs,hs]; rfl
  have hsR : |(s:ℝ)|=1 := by exact_mod_cast hsZ
  simp only [frequency,Int.cast_mul,Int.cast_natCast,abs_mul,hsR,
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) u),one_mul]
  exact_mod_cast hu

theorem cparam_le {δ r R H : ℕ} {M : ℝ} {h : ℤ}
    (hδ : 0 < δ) (hR : 0 < R) (hr : R ≤ r) (hM : 0 ≤ M) (hh : |(h:ℝ)| ≤ H) :
    |cparam M δ r h| ≤ (H:ℝ)*M/((δ:ℝ)*R) := by
  have hr₀ : 0 < r := hR.trans_le hr
  have hden : (0:ℝ) < (δ:ℝ)*r := by positivity
  have hdenR : (0:ℝ) < (δ:ℝ)*R := by positivity
  unfold cparam
  rw [abs_div,abs_mul,abs_of_nonneg hM,abs_of_pos hden]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hh hM) hden.le).trans
    (div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hM) hdenR
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hr) (Nat.cast_nonneg _)))

theorem dparam_le {a δ n r R Y H : ℕ} {h : ℤ}
    (hδ : 0 < δ) (hR : 0 < R) (hY : 0 < Y) (hr : R ≤ r) (hn : Y ≤ n)
    (hh : |(h:ℝ)| ≤ H) :
    |dparam a δ n r h| ≤ (a:ℝ)*H/((Y:ℝ)*δ*R) := by
  have hn₀ : 0 < n := hY.trans_le hn
  have hr₀ : 0 < r := hR.trans_le hr
  have hden : (0:ℝ) < (n:ℝ)*δ*r := by positivity
  have hdenR : (0:ℝ) < (Y:ℝ)*δ*R := by positivity
  have hnr : (Y:ℝ)*δ*R ≤ (n:ℝ)*δ*r := mul_le_mul
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (Nat.cast_nonneg _))
    (by exact_mod_cast hr) (Nat.cast_nonneg _) (by positivity)
  unfold dparam
  rw [abs_div,abs_mul,abs_of_nonneg (Nat.cast_nonneg a),abs_of_pos hden]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg a)) hden.le).trans
    (div_le_div_of_nonneg_left (by positivity) hdenR hnr)

def explicitCost (Φ : 𝓢(ℝ,ℂ)) (M : ℝ) (a δ Y R H P : ℕ) : ℝ :=
  3*(B33HighPrimeSmooth.bound0 Φ)^2+
    2*B33HighPrimeSmooth.bound0 Φ*(P:ℝ)/((R:ℝ)^2)*
      (B33HighPrimeSmooth.bound1 Φ*((H:ℝ)*M/((δ:ℝ)*R))+
        2*Real.pi*B33HighPrimeSmooth.bound0 Φ*((a:ℝ)*H/((Y:ℝ)*δ*R)))

theorem actual_cost_bound (Φ : 𝓢(ℝ,ℂ)) {M : ℝ} {a δ Y R H P n₁ n₂ r : ℕ}
    (hM : 0 ≤ M) (hδ : 0 < δ) (hY : 0 < Y) (hR : 0 < R)
    (hr : R ≤ r) (hn₁ : Y ≤ n₁) (hn₂ : Y ≤ n₂) {h₁ h₂ : ℤ}
    (hh₁ : |(h₁:ℝ)| ≤ H) (hh₂ : |(h₂:ℝ)| ≤ H) :
    squaredCost Φ (cparam M δ r h₁) (dparam a δ n₁ r h₁)
      (cparam M δ r h₂) (dparam a δ n₂ r h₂) R P ≤
        explicitCost Φ M a δ Y R H P := by
  exact (squaredCost_le Φ (cparam M δ r h₁) (dparam a δ n₁ r h₁)
    (cparam M δ r h₂) (dparam a δ n₂ r h₂) R
    ((H:ℝ)*M/((δ:ℝ)*R)) ((a:ℝ)*H/((Y:ℝ)*δ*R)) P
    (cparam_le hδ hR hr hM hh₁) (cparam_le hδ hR hr hM hh₂)
    (dparam_le hδ hR hY hr hn₁ hh₁) (dparam_le hδ hR hY hr hn₂ hh₂)).trans_eq (by
      unfold explicitCost
      ring)

def block (a δ R A P : ℕ) (M : ℝ) (Φ : 𝓢(ℝ,ℂ))
    (k : ℕ×ℕ → ℤ) (s₁ s₂ : ℤ) (V : Quad → ℕ → ℕ → Finset ℕ)
    (gamma : Quad → ℕ → ℕ → ℕ → ℂ) (x : Quad) (u v : ℕ) : ℂ :=
  if phaseD a k s₁ s₂ x u v=0 then 0 else
    ∑ r ∈ V x u v,inverseRow (x.1.1*x.2.1) (x.1.2*x.2.2) r
      (phaseD a k s₁ s₂ x u v) A P
      (fun j => gamma x u v r*squaredWeight Φ
        (cparam M δ r (frequency s₁ u)) (dparam a δ x.1.1 r (frequency s₁ u))
        (cparam M δ r (frequency s₂ v)) (dparam a δ x.2.1 r (frequency s₂ v)) R A j)

theorem aggregate {Y R : ℕ} (hR : 0 < R) (a δ H A P T : ℕ) (hA : R ≤ A)
    (M : ℝ) (Φ : 𝓢(ℝ,ℂ)) (k : ℕ×ℕ → ℤ) (s₁ s₂ : ℤ)
    (hs₁ : s₁.natAbs=1) (hs₂ : s₂.natAbs=1) (Q : Finset Quad)
    (hbox : ∀ x ∈ Q,x.1.1 ∈ primeInterval Y ∧ x.1.2 ∈ primeInterval Y ∧
      x.2.1 ∈ primeInterval Y ∧ x.2.2 ∈ primeInterval Y)
    (hprime : ∀ x ∈ Q,x.1.1.Prime ∧ x.1.2.Prime ∧ x.2.1.Prime ∧ x.2.2.Prime)
    (hc : ∀ x ∈ Q,x.1.1 ≠ x.2.2 ∧ x.2.1 ≠ x.1.2)
    (hk : ∀ x ∈ Q,k x.1 ≠ 0 ∧ k x.2 ≠ 0 ∧
      (k x.1).natAbs < x.1.1 ∧ (k x.2).natAbs < x.2.1)
    (ha : ∀ x ∈ Q,a.Coprime (x.1.1*x.2.1))
    (V : Quad → ℕ → ℕ → Finset ℕ) (gamma : Quad → ℕ → ℕ → ℕ → ℂ)
    {F W B : ℝ} (hF : 0 ≤ F) (hW : 0 ≤ W) (hB : 0 ≤ B)
    (hV : ∀ x ∈ Q,∀ u ∈ Icc 1 H,∀ v ∈ Icc 1 H,V x u v ⊆ Icc 1 T)
    (hunit : ∀ x ∈ Q,∀ u ∈ Icc 1 H,∀ v ∈ Icc 1 H,∀ r ∈ V x u v,
      (x.1.2*x.2.2).Coprime (x.1.1*x.2.1*r))
    (hP : ∀ x ∈ Q,∀ u ∈ Icc 1 H,∀ v ∈ Icc 1 H,∀ r ∈ V x u v,P ≤ x.1.1*x.2.1*r)
    (hcap : ∀ x ∈ Q,∀ u ∈ Icc 1 H,∀ v ∈ Icc 1 H,∀ r ∈ V x u v,
      (3+2*Real.log (x.1.1*x.2.1*r:ℕ))*((x.1.1*x.2.1*r).divisors.card:ℝ) ≤ F)
    (hgamma : ∀ x ∈ Q,∀ u ∈ Icc 1 H,∀ v ∈ Icc 1 H,∀ r ∈ V x u v,‖gamma x u v r‖ ≤ 1)
    (hcost : ∀ x ∈ Q,∀ u ∈ Icc 1 H,∀ v ∈ Icc 1 H,∀ r ∈ V x u v,
      squaredCost Φ (cparam M δ r (frequency s₁ u)) (dparam a δ x.1.1 r (frequency s₁ u))
        (cparam M δ r (frequency s₂ v)) (dparam a δ x.2.1 r (frequency s₂ v)) R P ≤ W)
    (hdiv : ∀ x ∈ Q,∀ u ∈ Icc 1 H,∀ v ∈ Icc 1 H,
      phaseD a k s₁ s₂ x u v ≠ 0 → ((phaseD a k s₁ s₂ x u v).natAbs.divisors.card:ℝ) ≤ B) :
    ‖∑ x ∈ Q,∑ u ∈ Icc 1 H,∑ v ∈ Icc 1 H,
      block a δ R A P M Φ k s₁ s₂ V gamma x u v‖ ≤
        24*F*W*B*Real.sqrt T*(T:ℝ)*(H:ℝ)^2*(Y:ℝ)^5 := by
  let C : ℝ := 4*F*W*B*(Y:ℝ)*Real.sqrt T*T
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hpoint (x : Quad) (hx : x ∈ Q) (u : ℕ) (hu : u ∈ Icc 1 H)
      (v : ℕ) (hv : v ∈ Icc 1 H) :
      ‖block a δ R A P M Φ k s₁ s₂ V gamma x u v‖ ≤
        C*Real.sqrt (((phaseD a k s₁ s₂ x u v).natAbs.gcd (x.1.1*x.2.1):ℕ):ℝ) := by
    by_cases hD : phaseD a k s₁ s₂ x u v=0
    · simp only [block,if_pos hD,norm_zero]
      positivity
    · rw [block,if_neg hD]
      have ht : 0 < x.1.1*x.2.1 := Nat.mul_pos (hprime x hx).1.pos (hprime x hx).2.2.1.pos
      have hvar (r : ℕ) (hr : r ∈ V x u v) :
          variation (fun j => gamma x u v r*squaredWeight Φ
            (cparam M δ r (frequency s₁ u)) (dparam a δ x.1.1 r (frequency s₁ u))
            (cparam M δ r (frequency s₂ v)) (dparam a δ x.2.1 r (frequency s₂ v)) R A j) P ≤ W := by
        rw [B33HighPrimeProductWeights.variation_const_mul]
        have hh := squared_variation Φ
          (cparam M δ r (frequency s₁ u)) (dparam a δ x.1.1 r (frequency s₁ u))
          (cparam M δ r (frequency s₂ v)) (dparam a δ x.2.1 r (frequency s₂ v)) R
          (by exact_mod_cast hR) A P (by exact_mod_cast hA)
        exact ((mul_le_mul (hgamma x hx u hu v hv r hr) hh
          (by unfold variation; positivity) zero_le_one).trans_eq (one_mul _)).trans
            (hcost x hx u hu v hv r hr)
      have hb := inverse_modulus_average (A:=A) ht hD (V x u v) (hV x hx u hu v hv)
        (fun r j => gamma x u v r*squaredWeight Φ
          (cparam M δ r (frequency s₁ u)) (dparam a δ x.1.1 r (frequency s₁ u))
          (cparam M δ r (frequency s₂ v)) (dparam a δ x.2.1 r (frequency s₂ v)) R A j)
        hF hW (hunit x hx u hu v hv) (hP x hx u hu v hv) (hcap x hx u hu v hv) hvar
      have htY : Real.sqrt (x.1.1*x.2.1:ℕ) ≤ 2*(Y:ℝ) := by
        have hmax : x.1.1*x.2.1 ≤ (2*Y)^2 := by
          simpa only [pow_two] using Nat.mul_le_mul (mem_Ioc.mp (hbox x hx).1).2
            (mem_Ioc.mp (hbox x hx).2.2.1).2
        have hmaxR : (x.1.1*x.2.1:ℕ) ≤ (2*(Y:ℝ))^2 := by exact_mod_cast hmax
        exact (Real.sqrt_le_sqrt hmaxR).trans_eq (Real.sqrt_sq (by positivity))
      apply hb.trans
      rw [Nat.gcd_comm (x.1.1*x.2.1)]
      have hbase := mul_le_mul_of_nonneg_left htY (by positivity : 0 ≤ 2*F*W)
      have hh := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hbase (Real.sqrt_nonneg T))
        (Real.sqrt_nonneg ((phaseD a k s₁ s₂ x u v).natAbs.gcd (x.1.1*x.2.1)))
      have hhT := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) T)
      exact (mul_le_mul hhT (hdiv x hx u hu v hv hD) (Nat.cast_nonneg _) (by positivity)).trans_eq
        (by dsimp only [C]; ring)
  calc
    _ ≤ ∑ x ∈ Q,∑ u ∈ Icc 1 H,∑ v ∈ Icc 1 H,
        ‖block a δ R A P M Φ k s₁ s₂ V gamma x u v‖ := by
      apply (norm_sum_le _ _).trans
      exact sum_le_sum (fun x hx => (norm_sum_le _ _).trans
        (sum_le_sum (fun u hu => norm_sum_le _ _)))
    _ ≤ C*∑ x ∈ Q,mass a H k s₁ s₂ x := by
      simp only [mass,phaseD,frequency,mul_sum]
      exact sum_le_sum (fun x hx => sum_le_sum (fun u hu => sum_le_sum (fun v hv => hpoint x hx u hu v hv)))
    _ ≤ C*(6*(H:ℝ)^2*(Y:ℝ)^4) := mul_le_mul_of_nonneg_left
      (total_mass a H k s₁ s₂ hs₁ hs₂ Q hbox hprime hc hk ha) hC
    _ = _ := by dsimp only [C]; ring

end
end B33HighPrimeNonzeroAggregate

end

section

namespace B33HighPrimeMoment

open Finset B33HighPrimeReciprocalPair B33HighPrimeCollisions B33HighPrimeModulusAverage
open B33HighPrimeNonzeroAggregate
open B13InnerLowNearAndEndpointSavingProof.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical
noncomputable section

abbrev Row := ℕ×ℕ

def atom (a : ℕ) (k : Row → ℤ) (s : ℤ) (z : Row) (u r₁ r₂ : ℕ) : ℂ :=
  if hq : z.1*r₂=0 then 0 else
    let _ : NeZero (z.1*r₂) := ⟨hq⟩
    reciprocalPhase (z.1*r₂) ((a:ℤ)*frequency s u*k z) ((z.2*r₁:ℕ):ZMod (z.1*r₂))

def pairAtom (a : ℕ) (k : Row → ℤ) (s₁ s₂ : ℤ) (x : Quad) (u v r₁ r₂ : ℕ) : ℂ :=
  if hq : x.1.1*x.2.1*r₂=0 then 0 else
    let _ : NeZero (x.1.1*x.2.1*r₂) := ⟨hq⟩
    reciprocalPhase (x.1.1*x.2.1*r₂) (phaseD a k s₁ s₂ x u v)
      ((x.1.2*x.2.2*r₁:ℕ):ZMod (x.1.1*x.2.1*r₂))

theorem atom_pair (a : ℕ) (k : Row → ℤ) (s₁ s₂ : ℤ) (x : Quad) (u v r₁ r₂ : ℕ)
    (hn₁ : 0 < x.1.1) (hn₂ : 0 < x.2.1) (hr₂ : 0 < r₂)
    (hc : (x.1.2*x.2.2).Coprime (x.1.1*x.2.1)) :
    atom a k s₁ x.1 u r₁ r₂*star (atom a k s₂ x.2 v r₁ r₂)=
      pairAtom a k s₁ s₂ x u v r₁ r₂ := by
  have hq₁ : x.1.1*r₂ ≠ 0 := (Nat.mul_pos hn₁ hr₂).ne'
  have hq₂ : x.2.1*r₂ ≠ 0 := (Nat.mul_pos hn₂ hr₂).ne'
  have hq : x.1.1*x.2.1*r₂ ≠ 0 := (Nat.mul_pos (Nat.mul_pos hn₁ hn₂) hr₂).ne'
  simp only [atom,pairAtom,dif_neg hq₁,dif_neg hq₂,dif_neg hq]
  exact reciprocal_pair hn₁ hn₂ hr₂ x.1.2 x.2.2 r₁ a (frequency s₁ u) (frequency s₂ v)
    (k x.1) (k x.2) hc

def inner (I : Finset Row) (H a : ℕ) (k : Row → ℤ) (s : ℤ)
    (w : Row → ℕ → ℕ → ℕ → ℂ) (r₁ r₂ j : ℕ) : ℂ :=
  ∑ z ∈ I,∑ u ∈ Icc 1 H,w z u r₂ j*atom a k s z u r₁ r₂

theorem inner_product (I : Finset Row) (H a : ℕ) (k : Row → ℤ) (s₁ s₂ : ℤ)
    (w₁ w₂ : Row → ℕ → ℕ → ℕ → ℂ) (r₁ r₂ j : ℕ) (hr₂ : 0 < r₂)
    (hn : ∀ z ∈ I,0 < z.1)
    (hc : ∀ z ∈ I,∀ z' ∈ I,(z.2*z'.2).Coprime (z.1*z'.1)) :
    inner I H a k s₁ w₁ r₁ r₂ j*star (inner I H a k s₂ w₂ r₁ r₂ j)=
      ∑ x ∈ I.product I,∑ u ∈ Icc 1 H,∑ v ∈ Icc 1 H,
        (w₁ x.1 u r₂ j*star (w₂ x.2 v r₂ j))*pairAtom a k s₁ s₂ x u v r₁ r₂ := by
  unfold inner
  simp only [star_sum,sum_mul]
  simp only [mul_sum,product_eq_sprod,sum_product]
  apply sum_congr rfl
  intro z hz
  rw [sum_comm]
  apply sum_congr rfl
  intro z' hz'
  apply sum_congr rfl
  intro u hu
  apply sum_congr rfl
  intro v hv
  rw [star_mul]
  calc
    _ = (w₁ z u r₂ j*star (w₂ z' v r₂ j))*
        (atom a k s₁ z u r₁ r₂*star (atom a k s₂ z' v r₁ r₂)) := by ring
    _ = _ := by rw [atom_pair a k s₁ s₂ (z,z') u v r₁ r₂ (hn z hz) (hn z' hz') hr₂ (hc z hz z' hz')]

theorem rotate_three {α β γ η : Type*} (S : Finset α) (X : Finset β)
    (U : Finset γ) (V : Finset η) (F : α → β → γ → η → ℂ) :
    (∑ s ∈ S,∑ x ∈ X,∑ u ∈ U,∑ v ∈ V,F s x u v)=
      ∑ x ∈ X,∑ u ∈ U,∑ v ∈ V,∑ s ∈ S,F s x u v := by
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  rw [sum_comm]
  apply sum_congr rfl
  intro u hu
  rw [sum_comm]

def moment (I : Finset Row) (H a A P : ℕ) (V : Finset ℕ)
    (k : Row → ℤ) (s₁ s₂ : ℤ) (w₁ w₂ : Row → ℕ → ℕ → ℕ → ℂ) : ℂ :=
  ∑ z ∈ V.product (range P),
    inner I H a k s₁ w₁ (A+z.2) z.1 z.2*star (inner I H a k s₂ w₂ (A+z.2) z.1 z.2)

theorem moment_diagonal (I : Finset Row) (H a A P : ℕ) (V : Finset ℕ)
    (k : Row → ℤ) (s : ℤ) (w : Row → ℕ → ℕ → ℕ → ℂ) :
    moment I H a A P V k s s w w=
      ((∑ z ∈ V.product (range P),‖inner I H a k s w (A+z.2) z.1 z.2‖^2:ℝ):ℂ) := by
  have hz (z : ℂ) : z*star z=((‖z‖^2:ℝ):ℂ) := by
    change z*(starRingEnd ℂ) z=((‖z‖^2:ℝ):ℂ)
    apply Complex.ext <;>
      simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
        Complex.ofReal_re,Complex.ofReal_im,Complex.sq_norm,Complex.normSq_apply] <;> ring
  unfold moment
  simp_rw [hz]
  push_cast
  rfl

theorem moment_norm (I : Finset Row) (H a A P : ℕ) (V : Finset ℕ)
    (k : Row → ℤ) (s : ℤ) (w : Row → ℕ → ℕ → ℕ → ℂ) :
    ‖moment I H a A P V k s s w w‖=
      ∑ z ∈ V.product (range P),‖inner I H a k s w (A+z.2) z.1 z.2‖^2 := by
  rw [moment_diagonal,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sum_nonneg (fun _ _ => sq_nonneg _))]

theorem moment_expansion (I : Finset Row) (H a A P : ℕ) (V : Finset ℕ)
    (k : Row → ℤ) (s₁ s₂ : ℤ) (w₁ w₂ : Row → ℕ → ℕ → ℕ → ℂ)
    (hV : ∀ r ∈ V,0 < r) (hn : ∀ z ∈ I,0 < z.1)
    (hc : ∀ z ∈ I,∀ z' ∈ I,(z.2*z'.2).Coprime (z.1*z'.1)) :
    moment I H a A P V k s₁ s₂ w₁ w₂=
      ∑ x ∈ I.product I,∑ u ∈ Icc 1 H,∑ v ∈ Icc 1 H,
        ∑ r ∈ V,inverseRow (x.1.1*x.2.1) (x.1.2*x.2.2) r (phaseD a k s₁ s₂ x u v) A P
          (fun j => w₁ x.1 u r j*star (w₂ x.2 v r j)) := by
  calc
    _ = ∑ z ∈ V.product (range P),∑ x ∈ I.product I,∑ u ∈ Icc 1 H,∑ v ∈ Icc 1 H,
        (w₁ x.1 u z.1 z.2*star (w₂ x.2 v z.1 z.2))*
          pairAtom a k s₁ s₂ x u v (A+z.2) z.1 := by
      unfold moment
      apply sum_congr rfl
      intro z hz
      exact inner_product I H a k s₁ s₂ w₁ w₂ _ _ _ (hV z.1 (mem_product.mp hz).1) hn hc
    _ = ∑ x ∈ I.product I,∑ u ∈ Icc 1 H,∑ v ∈ Icc 1 H,∑ z ∈ V.product (range P),
        (w₁ x.1 u z.1 z.2*star (w₂ x.2 v z.1 z.2))*
          pairAtom a k s₁ s₂ x u v (A+z.2) z.1 :=
      rotate_three _ _ _ _ _
    _ = _ := by
      apply sum_congr rfl
      intro x hx
      apply sum_congr rfl
      intro u hu
      apply sum_congr rfl
      intro v hv
      rw [product_eq_sprod,sum_product]
      apply sum_congr rfl
      intro r hr
      have hq : x.1.1*x.2.1*r ≠ 0 := (Nat.mul_pos
        (Nat.mul_pos (hn x.1 (mem_product.mp hx).1) (hn x.2 (mem_product.mp hx).2)) (hV r hr)).ne'
      simp only [inverseRow,pairAtom,dif_neg hq]

end
end B33HighPrimeMoment

end

section

namespace B33HighPrimeParameterCaps

open Finset B33HighPrimeNonzeroAggregate B33HighPrimeCollisions B33HighPrimeGcdMass
open B33UniformDivisorCap
noncomputable section

theorem phaseD_abs_le {Y H a : ℕ} (k : ℕ×ℕ → ℤ) (s₁ s₂ : ℤ)
    (hs₁ : s₁.natAbs=1) (hs₂ : s₂.natAbs=1) (x : Quad)
    (hbox : x.1.1 ∈ primeInterval Y ∧ x.1.2 ∈ primeInterval Y ∧
      x.2.1 ∈ primeInterval Y ∧ x.2.2 ∈ primeInterval Y)
    (hk₁ : (k x.1).natAbs ≤ 2*Y) (hk₂ : (k x.2).natAbs ≤ 2*Y)
    {u v : ℕ} (hu : u ≤ H) (hv : v ≤ H) :
    (phaseD a k s₁ s₂ x u v).natAbs ≤ 16*a*H*Y^3 := by
  have hh₁ : (frequency s₁ u).natAbs ≤ H := by
    simpa only [frequency,Int.natAbs_mul,Int.natAbs_natCast,hs₁,one_mul] using hu
  have hh₂ : (frequency s₂ v).natAbs ≤ H := by
    simpa only [frequency,Int.natAbs_mul,Int.natAbs_natCast,hs₂,one_mul] using hv
  have h₁ : (frequency s₁ u*k x.1*(x.2.1:ℤ)*(x.2.2:ℤ)).natAbs ≤
      H*(2*Y)*(2*Y)*(2*Y) := by
    simp only [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hh₁ hk₁)
      (mem_Ioc.mp hbox.2.2.1).2) (mem_Ioc.mp hbox.2.2.2).2
  have h₂ : (frequency s₂ v*k x.2*(x.1.1:ℤ)*(x.1.2:ℤ)).natAbs ≤
      H*(2*Y)*(2*Y)*(2*Y) := by
    simp only [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hh₂ hk₂)
      (mem_Ioc.mp hbox.1).2) (mem_Ioc.mp hbox.2.1).2
  calc
    _ = a*(frequency s₁ u*k x.1*(x.2.1:ℤ)*(x.2.2:ℤ)-
        frequency s₂ v*k x.2*(x.1.1:ℤ)*(x.1.2:ℤ)).natAbs := by
      simp only [phaseD,phase,Int.natAbs_mul,Int.natAbs_natCast]
    _ ≤ a*((frequency s₁ u*k x.1*(x.2.1:ℤ)*(x.2.2:ℤ)).natAbs+
        (frequency s₂ v*k x.2*(x.1.1:ℤ)*(x.1.2:ℤ)).natAbs) :=
      Nat.mul_le_mul_left a (Int.natAbs_sub_le _ _)
    _ ≤ a*(H*(2*Y)*(2*Y)*(2*Y)+H*(2*Y)*(2*Y)*(2*Y)) :=
      Nat.mul_le_mul_left a (Nat.add_le_add h₁ h₂)
    _ = _ := by ring

theorem phaseD_divisor_cap {Y H a : ℕ} (k : ℕ×ℕ → ℤ) (s₁ s₂ : ℤ)
    (hs₁ : s₁.natAbs=1) (hs₂ : s₂.natAbs=1) (x : Quad)
    (hbox : x.1.1 ∈ primeInterval Y ∧ x.1.2 ∈ primeInterval Y ∧
      x.2.1 ∈ primeInterval Y ∧ x.2.2 ∈ primeInterval Y)
    (hk₁ : (k x.1).natAbs ≤ 2*Y) (hk₂ : (k x.2).natAbs ≤ 2*Y)
    {u v : ℕ} (hu : u ≤ H) (hv : v ≤ H) (hD : phaseD a k s₁ s₂ x u v ≠ 0) :
    ((phaseD a k s₁ s₂ x u v).natAbs.divisors.card:ℝ) ≤ (divisorCap (16*a*H*Y^3):ℝ) := by
  exact_mod_cast divisor_le_cap (Int.natAbs_pos.mpr hD)
    (phaseD_abs_le k s₁ s₂ hs₁ hs₂ x hbox hk₁ hk₂ hu hv)

def modulusCost (Y T : ℕ) : ℝ :=
  (3+2*Real.log (4*Y^2*T:ℕ))*(divisorCap (4*Y^2*T):ℝ)

theorem modulusCost_nonneg (Y T : ℕ) : 0 ≤ modulusCost Y T := by
  have hh := Real.log_natCast_nonneg (4*Y^2*T)
  unfold modulusCost
  positivity

theorem completion_cap {Y T n₁ n₂ r : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hr : 0 < r)
    (hn₁Y : n₁ ≤ 2*Y) (hn₂Y : n₂ ≤ 2*Y) (hrT : r ≤ T) :
    (3+2*Real.log (n₁*n₂*r:ℕ))*((n₁*n₂*r).divisors.card:ℝ) ≤ modulusCost Y T := by
  have hq : 0 < n₁*n₂*r := Nat.mul_pos (Nat.mul_pos hn₁ hn₂) hr
  have hmax : n₁*n₂*r ≤ 4*Y^2*T := by
    apply (Nat.mul_le_mul (Nat.mul_le_mul hn₁Y hn₂Y) hrT).trans_eq
    ring
  have hlog : Real.log (n₁*n₂*r:ℕ) ≤ Real.log (4*Y^2*T:ℕ) :=
    Real.log_le_log (by exact_mod_cast hq) (by exact_mod_cast hmax)
  have hdiv : ((n₁*n₂*r).divisors.card:ℝ) ≤ (divisorCap (4*Y^2*T):ℝ) := by
    exact_mod_cast divisor_le_cap hq hmax
  unfold modulusCost
  exact mul_le_mul (by linarith only [hlog]) hdiv (Nat.cast_nonneg _)
    (by linarith [Real.log_natCast_nonneg (4*Y^2*T)])

end
end B33HighPrimeParameterCaps

end

section

namespace B33HighPrimeNormalizedRows

open Finset B33HighPrimeMoment B33HighPrimeNonzeroAggregate B33HighPrimeSquaredWeight
open B33HighPrimeModulusAverage B33HighPrimeCrossColors B33InverseFourierWeight
open scoped Classical SchwartzMap
noncomputable section

def overlap (I : Finset ℕ) (r n : ℕ) : ℝ :=
  overlapFactor (r.primeFactors.filter (fun p => p ∈ I)) n

def weight (I : Finset ℕ) (Φ : 𝓢(ℝ,ℂ)) (M : ℝ) (a δ R A : ℕ)
    (s : ℤ) (z : Row) (u r j : ℕ) : ℂ :=
  ((overlap I r z.1*((R:ℝ)/((A:ℝ)+j))*((R:ℝ)/r):ℝ):ℂ)*
    rweight Φ (cparam M δ r (frequency s u)) (dparam a δ z.1 r (frequency s u)) ((A:ℝ)+j)

def gammaPair (I : Finset ℕ) (R : ℕ) (x : B33HighPrimeCollisions.Quad) (r : ℕ) : ℂ :=
  ((overlap I r x.1.1*overlap I r x.2.1*((R:ℝ)/r)^2:ℝ):ℂ)

theorem gammaPair_norm (I : Finset ℕ) {R r : ℕ} (hR : 0 < R) (hr : R ≤ r)
    (x : B33HighPrimeCollisions.Quad) : ‖gammaPair I R x r‖ ≤ 1 := by
  have h₁ : 0 ≤ overlap I r x.1.1 := (overlapFactor_pos _ _).le
  have h₂ : 0 ≤ overlap I r x.2.1 := (overlapFactor_pos _ _).le
  have hRR : (0:ℝ) < R := by exact_mod_cast hR
  have hRr : (R:ℝ) ≤ r := by exact_mod_cast hr
  have hgeom : ((R:ℝ)/r)^2 ≤ 1 := by
    simpa only [geometry,Nat.cast_zero,add_zero] using
      (geometry_bound hRR hRr 0).2
  unfold gammaPair
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  calc
    _ ≤ 1*1*1 := mul_le_mul (mul_le_mul (overlapFactor_le_one _ _) (overlapFactor_le_one _ _) h₂ zero_le_one)
      hgeom (sq_nonneg _) (by norm_num)
    _ = _ := by norm_num

theorem weight_pair (I : Finset ℕ) (Φ : 𝓢(ℝ,ℂ)) (M : ℝ) (a δ R A : ℕ)
    (s₁ s₂ : ℤ) (x : B33HighPrimeCollisions.Quad) (u v r j : ℕ) :
    weight I Φ M a δ R A s₁ x.1 u r j*star (weight I Φ M a δ R A s₂ x.2 v r j)=
      gammaPair I R x r*squaredWeight Φ
        (cparam M δ r (frequency s₁ u)) (dparam a δ x.1.1 r (frequency s₁ u))
        (cparam M δ r (frequency s₂ v)) (dparam a δ x.2.1 r (frequency s₂ v)) R A j := by
  have hstar (y : ℝ) : star (y:ℂ)=(y:ℂ) := by rfl
  unfold weight gammaPair squaredWeight geometry
  simp only [star_mul,hstar]
  push_cast
  ring

theorem inverseRow_zero {t s r : ℕ} (D : ℤ) (A P : ℕ) (w : ℕ → ℂ)
    (hs : ¬ s.Coprime (t*r)) : inverseRow t s r D A P w=0 := by
  unfold inverseRow
  split_ifs with hq
  · rfl
  · letI : NeZero (t*r) := ⟨hq⟩
    apply sum_eq_zero
    intro j hj
    rw [B33RowCoprimeCompletion.rescale_nonunit D s (A+j) hs,mul_zero]

def support (V : Finset ℕ) (x : B33HighPrimeCollisions.Quad) : Finset ℕ :=
  V.filter (fun r => (x.1.2*x.2.2).Coprime (x.1.1*x.2.1*r))

theorem restrict_support (V : Finset ℕ) (x : B33HighPrimeCollisions.Quad)
    (D : ℤ) (A P : ℕ) (w : ℕ → ℕ → ℂ) :
    (∑ r ∈ V,inverseRow (x.1.1*x.2.1) (x.1.2*x.2.2) r D A P (w r))=
      ∑ r ∈ support V x,inverseRow (x.1.1*x.2.1) (x.1.2*x.2.2) r D A P (w r) := by
  symm
  apply sum_subset (filter_subset _ _)
  intro r hr hnot
  exact inverseRow_zero D A P (w r)
    (by simpa only [support,mem_filter,hr,true_and] using hnot)

theorem normalized_moment (I : Finset ℕ) (J : Finset Row) (H a δ R A P : ℕ)
    (V : Finset ℕ) (k : Row → ℤ) (s₁ s₂ : ℤ) (Φ : 𝓢(ℝ,ℂ)) (M : ℝ)
    (hV : ∀ r ∈ V,0 < r) (hn : ∀ z ∈ J,0 < z.1)
    (hc : ∀ z ∈ J,∀ z' ∈ J,(z.2*z'.2).Coprime (z.1*z'.1)) :
    moment J H a A P V k s₁ s₂ (weight I Φ M a δ R A s₁) (weight I Φ M a δ R A s₂)=
      ∑ x ∈ J.product J,∑ u ∈ Icc 1 H,∑ v ∈ Icc 1 H,
        ∑ r ∈ support V x,inverseRow (x.1.1*x.2.1) (x.1.2*x.2.2) r (phaseD a k s₁ s₂ x u v) A P
          (fun j => gammaPair I R x r*squaredWeight Φ
            (cparam M δ r (frequency s₁ u)) (dparam a δ x.1.1 r (frequency s₁ u))
            (cparam M δ r (frequency s₂ v)) (dparam a δ x.2.1 r (frequency s₂ v)) R A j) := by
  rw [moment_expansion J H a A P V k s₁ s₂ _ _ hV hn hc]
  apply sum_congr rfl
  intro x hx
  apply sum_congr rfl
  intro u hu
  apply sum_congr rfl
  intro v hv
  rw [restrict_support V x]
  apply sum_congr rfl
  intro r hr
  congr 1
  funext j
  exact weight_pair I Φ M a δ R A s₁ s₂ x u v r j

end
end B33HighPrimeNormalizedRows

end

section

namespace B33HighPrimeSecondCauchy

open Finset B33HighPrimeMoment B33HighPrimeNormalizedRows B33HighPrimeNonzeroAggregate
open B33HighPrimeColorMass B33InverseFourierWeight
open scoped Classical SchwartzMap
noncomputable section

def rawWeight (Φ : 𝓢(ℝ,ℂ)) (M : ℝ) (a δ R : ℕ) (s : ℤ)
    (z : Row) (u r₁ r₂ : ℕ) : ℂ :=
  ((((R:ℝ)/r₁)*((R:ℝ)/r₂):ℝ):ℂ)*
    rweight Φ (cparam M δ r₂ (frequency s u)) (dparam a δ z.1 r₂ (frequency s u)) (r₁:ℝ)

def baseRow (Φ : 𝓢(ℝ,ℂ)) (M : ℝ) (a δ R A : ℕ) (k : Row → ℤ) (s : ℤ)
    (z : Row×ℕ) (j r : ℕ) : ℂ :=
  rawWeight Φ M a δ R s z.1 z.2 (A+j) r*atom a k s z.1 z.2 (A+j) r

theorem colored_inner_eq (I : Finset ℕ) (J : Finset Row) (H a δ R A : ℕ)
    (M : ℝ) (Φ : 𝓢(ℝ,ℂ)) (k : Row → ℤ) (s : ℤ) (j r : ℕ) :
    B33HighPrimeColoredCauchy.inner I (J.product (Icc 1 H)) (fun z => z.1.1)
      (baseRow Φ M a δ R A k s) j r=
        B33HighPrimeMoment.inner J H a k s (weight I Φ M a δ R A s) (A+j) r j := by
  unfold B33HighPrimeColoredCauchy.inner B33HighPrimeMoment.inner
  rw [product_eq_sprod,sum_product]
  apply sum_congr rfl
  intro z hz
  apply sum_congr rfl
  intro u hu
  unfold baseRow rawWeight weight overlap
  push_cast
  ring

def source (I : Finset ℕ) (J : Finset Row) (H a δ R A P : ℕ) (V : Finset ℕ)
    (M : ℝ) (Φ : 𝓢(ℝ,ℂ)) (k : Row → ℤ) (s : ℤ) (lam₁ lam₂ : ℕ → ℂ) : ℂ :=
  ∑ j ∈ range P,∑ r ∈ V,lam₁ (A+j)*lam₂ r*(colorWeight I r:ℂ)*
    B33HighPrimeMoment.inner J H a k s (weight I Φ M a δ R A s) (A+j) r j

theorem second_cauchy (I : Finset ℕ) (J : Finset Row) (H a δ R A P T : ℕ)
    (V : Finset ℕ) (hV : V ⊆ Ioc 0 T) (M : ℝ) (Φ : 𝓢(ℝ,ℂ)) (k : Row → ℤ)
    (s : ℤ) (lam₁ lam₂ : ℕ → ℂ)
    (hlam₁ : ∀ j ∈ range P,‖lam₁ (A+j)‖ ≤ 1) (hlam₂ : ∀ r ∈ V,‖lam₂ r‖ ≤ 1) :
    ‖source I J H a δ R A P V M Φ k s lam₁ lam₂‖^2 ≤
      (16*(P:ℝ)*(T:ℝ)*(harmonic T:ℝ)^3)*
        ‖moment J H a A P V k s s (weight I Φ M a δ R A s) (weight I Φ M a δ R A s)‖ := by
  have hb := B33HighPrimeColoredCauchy.colored_cauchy I (J.product (Icc 1 H))
    (fun z => z.1.1) (baseRow Φ M a δ R A k s) (range P) V T hV
    (fun j => lam₁ (A+j)) lam₂ hlam₁ hlam₂
  simp_rw [colored_inner_eq I J H a δ R A M Φ k s] at hb
  have hm : (∑ j ∈ range P,∑ r ∈ V,
      ‖B33HighPrimeMoment.inner J H a k s (weight I Φ M a δ R A s) (A+j) r j‖^2)=
      ‖moment J H a A P V k s s (weight I Φ M a δ R A s) (weight I Φ M a δ R A s)‖ := by
    rw [moment_norm,product_eq_sprod,sum_product,sum_comm]
  rw [hm] at hb
  simpa only [source,card_range] using hb

end
end B33HighPrimeSecondCauchy

end

section

namespace B33HighPrimeColoredRows

open Finset B33HighPrimeMoment B33HighPrimeGcdMass B33HighPrimeCollisions
open scoped Classical
noncomputable section

def primes (a Y : ℕ) : Finset ℕ :=
  (primeInterval Y).filter (fun p => p.Prime ∧ p.Coprime a)

def rows (a Y δ : ℕ) (C : Finset ℕ) : Finset Row :=
  (((primes a Y).filter (fun p => p ∈ C)).product
    ((primes a Y).filter (fun p => p ∉ C))).filter (fun z => z.1 ≡ z.2 [MOD δ])

def quotient (δ : ℕ) (z : Row) : ℤ := ((z.1:ℤ)-z.2)/(δ:ℤ)

theorem mem_primes {a Y p : ℕ} :
    p ∈ primes a Y ↔ p ∈ primeInterval Y ∧ p.Prime ∧ p.Coprime a := by
  simp only [primes,mem_filter]

theorem mem_rows {a Y δ : ℕ} {C : Finset ℕ} {z : Row} :
    z ∈ rows a Y δ C ↔ z.1 ∈ primes a Y ∧ z.1 ∈ C ∧ z.2 ∈ primes a Y ∧
      z.2 ∉ C ∧ z.1 ≡ z.2 [MOD δ] := by
  simp only [rows,mem_filter,product_eq_sprod,mem_product,and_assoc]

theorem blue_ne_red {a Y δ : ℕ} {C : Finset ℕ} {z w : Row}
    (hz : z ∈ rows a Y δ C) (hw : w ∈ rows a Y δ C) : z.1 ≠ w.2 := by
  have hzC := (mem_rows.mp hz).2.1
  have hwC := (mem_rows.mp hw).2.2.2.1
  intro he
  exact hwC (he ▸ hzC)

theorem red_blue_coprime {a Y δ : ℕ} {C : Finset ℕ} {z w : Row}
    (hz : z ∈ rows a Y δ C) (hw : w ∈ rows a Y δ C) : z.2.Coprime w.1 := by
  have hp := (mem_primes.mp (mem_rows.mp hz).2.2.1).2.1
  have hq := (mem_primes.mp (mem_rows.mp hw).1).2.1
  exact (Nat.coprime_primes hp hq).mpr (Ne.symm (blue_ne_red hw hz))

theorem pair_color {a Y δ : ℕ} {C : Finset ℕ} {z w : Row}
    (hz : z ∈ rows a Y δ C) (hw : w ∈ rows a Y δ C) :
    (z.2*w.2).Coprime (z.1*w.1) := by
  have h₁ := (red_blue_coprime hz hz).mul_right (red_blue_coprime hz hw)
  have h₂ := (red_blue_coprime hw hz).mul_right (red_blue_coprime hw hw)
  exact Nat.coprime_mul_iff_left.mpr ⟨h₁,h₂⟩

theorem quotient_equation {a Y δ : ℕ} {C : Finset ℕ} {z : Row}
    (hz : z ∈ rows a Y δ C) : (δ:ℤ)*quotient δ z=(z.1:ℤ)-z.2 := by
  have hm := (mem_rows.mp hz).2.2.2.2
  have hd : (δ:ℤ) ∣ (z.1:ℤ)-z.2 := dvd_sub_comm.mp (Nat.modEq_iff_dvd.mp hm)
  unfold quotient
  simpa only [mul_comm] using Int.ediv_mul_cancel hd

theorem quotient_nonzero {a Y δ : ℕ} {C : Finset ℕ} {z : Row}
    (hz : z ∈ rows a Y δ C) : quotient δ z ≠ 0 := by
  have he := quotient_equation hz
  intro hzero
  rw [hzero,mul_zero] at he
  have hcast : (z.1:ℤ)=(z.2:ℤ) := by linarith
  exact blue_ne_red hz hz (Int.natCast_inj.mp hcast)

theorem quotient_small {a Y δ : ℕ} {C : Finset ℕ} {z : Row}
    (hδ : 0 < δ) (hz : z ∈ rows a Y δ C) :
    (quotient δ z).natAbs < Y ∧ (quotient δ z).natAbs < z.1 ∧ (quotient δ z).natAbs < z.2 := by
  have hn := mem_Ioc.mp (mem_primes.mp (mem_rows.mp hz).1).1
  have hs := mem_Ioc.mp (mem_primes.mp (mem_rows.mp hz).2.2.1).1
  have hn₁ : (Y:ℤ) < z.1 := by exact_mod_cast hn.1
  have hn₂ : (z.1:ℤ) ≤ 2*(Y:ℤ) := by exact_mod_cast hn.2
  have hs₁ : (Y:ℤ) < z.2 := by exact_mod_cast hs.1
  have hs₂ : (z.2:ℤ) ≤ 2*(Y:ℤ) := by exact_mod_cast hs.2
  have hdiffZ : |(z.1:ℤ)-z.2| < (Y:ℤ) := abs_lt.mpr ⟨by omega,by omega⟩
  rw [←Int.natCast_natAbs] at hdiffZ
  have hdiff : ((z.1:ℤ)-z.2).natAbs < Y := by exact_mod_cast hdiffZ
  have he := congrArg Int.natAbs (quotient_equation hz)
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at he
  have hle : (quotient δ z).natAbs ≤ δ*(quotient δ z).natAbs := by
    simpa only [one_mul] using Nat.mul_le_mul_right (quotient δ z).natAbs (show 1 ≤ δ from hδ)
  rw [he] at hle
  exact ⟨hle.trans_lt hdiff,(hle.trans_lt hdiff).trans hn.1,(hle.trans_lt hdiff).trans hs.1⟩

theorem row_positive {a Y δ : ℕ} {C : Finset ℕ} {z : Row}
    (hz : z ∈ rows a Y δ C) : 0 < z.1 :=
  (mem_primes.mp (mem_rows.mp hz).1).2.1.pos

theorem red_coprime_modulus {a Y δ r : ℕ} {C : Finset ℕ} {z : Row}
    (hr : r ≠ 0) (hF : r.primeFactors.filter (fun p => p ∈ primes a Y) ⊆ C)
    (hz : z ∈ rows a Y δ C) : z.2.Coprime r := by
  have hp := (mem_primes.mp (mem_rows.mp hz).2.2.1).2.1
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  exact (mem_rows.mp hz).2.2.2.1 (hF
    (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,hr⟩,(mem_rows.mp hz).2.2.1⟩))

theorem pair_unit {a Y δ r : ℕ} {C : Finset ℕ} {z w : Row}
    (hr : r ≠ 0) (hF : r.primeFactors.filter (fun p => p ∈ primes a Y) ⊆ C)
    (hz : z ∈ rows a Y δ C) (hw : w ∈ rows a Y δ C) :
    (z.2*w.2).Coprime (z.1*w.1*r) := by
  exact (pair_color hz hw).mul_right
    (Nat.coprime_mul_iff_left.mpr ⟨red_coprime_modulus hr hF hz,red_coprime_modulus hr hF hw⟩)

theorem quad_box {a Y δ : ℕ} {C : Finset ℕ} {x : Quad}
    (hx : x ∈ (rows a Y δ C).product (rows a Y δ C)) :
    x.1.1 ∈ primeInterval Y ∧ x.1.2 ∈ primeInterval Y ∧
      x.2.1 ∈ primeInterval Y ∧ x.2.2 ∈ primeInterval Y := by
  obtain ⟨hz,hw⟩ := mem_product.mp hx
  exact ⟨(mem_primes.mp (mem_rows.mp hz).1).1,(mem_primes.mp (mem_rows.mp hz).2.2.1).1,
    (mem_primes.mp (mem_rows.mp hw).1).1,(mem_primes.mp (mem_rows.mp hw).2.2.1).1⟩

theorem quad_primes {a Y δ : ℕ} {C : Finset ℕ} {x : Quad}
    (hx : x ∈ (rows a Y δ C).product (rows a Y δ C)) :
    x.1.1.Prime ∧ x.1.2.Prime ∧ x.2.1.Prime ∧ x.2.2.Prime := by
  obtain ⟨hz,hw⟩ := mem_product.mp hx
  exact ⟨(mem_primes.mp (mem_rows.mp hz).1).2.1,(mem_primes.mp (mem_rows.mp hz).2.2.1).2.1,
    (mem_primes.mp (mem_rows.mp hw).1).2.1,(mem_primes.mp (mem_rows.mp hw).2.2.1).2.1⟩

theorem quad_residue_coprime {a Y δ : ℕ} {C : Finset ℕ} {x : Quad}
    (hx : x ∈ (rows a Y δ C).product (rows a Y δ C)) : a.Coprime (x.1.1*x.2.1) := by
  obtain ⟨hz,hw⟩ := mem_product.mp hx
  exact (mem_primes.mp (mem_rows.mp hz).1).2.2.symm.mul_right
    (mem_primes.mp (mem_rows.mp hw).1).2.2.symm

end
end B33HighPrimeColoredRows

end

section

namespace B33HighPrimeZero

open Finset B33HighPrimeCollisions B33HighPrimeGcd
open scoped Classical
noncomputable section

theorem zero_same_coordinate {Y n₁ r₁ n₂ r₂ : ℕ} {k₁ k₂ h₁ h₂ : ℤ}
    (hn₁ : n₁.Prime) (hr₁ : r₁.Prime) (hn₂ : n₂.Prime) (hr₂ : r₂.Prime)
    (hc : n₁ ≠ r₁) (hc₁ : n₁ ≠ r₂) (hc₂ : r₁ ≠ n₂)
    (hY₁ : Y ≤ n₁) (hY₂ : Y ≤ r₁)
    (hk : k₁ ≠ 0) (hkn : k₁.natAbs < n₁) (hkr : k₁.natAbs < r₁)
    (hh : h₁ ≠ 0) (hhY : h₁.natAbs < Y^2)
    (he : phase k₁ k₂ n₁ r₁ n₂ r₂ (h₁,h₂)=0) :
    n₁=n₂ ∨ r₁=r₂ := by
  by_contra h
  obtain ⟨hn,hr⟩ := not_or.mp h
  have hdn : (n₁:ℤ) ∣ h₁ := (phase_left_prime hn₁ hn₂ hr₂ hn hc₁ hk hkn _).mp
    (by rw [he]; exact dvd_zero _)
  have hes : phase k₁ k₂ r₁ n₁ r₂ n₂ (h₁,h₂)=0 := by
    convert he using 1 <;> simp only [phase] <;> ring
  have hdr : (r₁:ℤ) ∣ h₁ := (phase_left_prime hr₁ hr₂ hn₂ hr hc₂ hk hkr _).mp
    (by rw [hes]; exact dvd_zero _)
  have hcop : n₁.Coprime r₁ := hn₁.coprime_iff_not_dvd.mpr
    (fun hd => hc ((Nat.dvd_prime hr₁).mp hd |>.resolve_left hn₁.ne_one))
  have hd : n₁*r₁ ∣ h₁.natAbs := hcop.mul_dvd_of_dvd_of_dvd
    (by simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hdn)
    (by simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hdr)
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hh) hd
  have hp : Y^2 ≤ n₁*r₁ := by simpa only [pow_two] using Nat.mul_le_mul hY₁ hY₂
  omega

theorem zero_blue_divisor {n r₁ r₂ : ℕ} {k₁ k₂ h₁ h₂ : ℤ}
    (hn : 0 < n) (hr₂ : r₂.Prime) (hk₂ : k₂ ≠ 0) (hkr : k₂.natAbs < r₂)
    (he : phase k₁ k₂ n r₁ n r₂ (h₁,h₂)=0) : k₂ ∣ h₁*k₁ := by
  have hcop : IsCoprime k₂ (r₂:ℤ) := by
    apply Int.isCoprime_iff_gcd_eq_one.mpr
    change k₂.natAbs.gcd (r₂:ℤ).natAbs=1
    rw [Int.natAbs_natCast]
    apply (hr₂.coprime_iff_not_dvd.mpr ?_).symm.gcd_eq_one
    intro hd
    exact (not_le_of_gt hkr) (Nat.le_of_dvd (Int.natAbs_pos.mpr hk₂) hd)
  have hnz : (n:ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have he' : h₁*k₁*r₂=h₂*k₂*r₁ := by
    apply mul_left_cancel₀ hnz
    dsimp only [phase] at he
    linear_combination he
  apply hcop.dvd_of_dvd_mul_right
  rw [he']
  exact ⟨h₂*r₁,by ring⟩

def signedDivisors (K : ℤ) : Finset ℤ :=
  K.natAbs.divisors.image (fun d : ℕ => (d:ℤ)) ∪
    K.natAbs.divisors.image (fun d : ℕ => -(d:ℤ))

theorem signedDivisors_card (K : ℤ) : (signedDivisors K).card ≤ 2*K.natAbs.divisors.card := by
  exact (card_union_le _ _).trans ((Nat.add_le_add (card_image_le) (card_image_le)).trans_eq (by omega))

theorem mem_signedDivisors {K k : ℤ} (hK : K ≠ 0) (hk : k ∣ K) : k ∈ signedDivisors K := by
  have hm : k.natAbs ∈ K.natAbs.divisors := Nat.mem_divisors.mpr
    ⟨Int.natAbs_dvd_natAbs.mpr hk,Int.natAbs_ne_zero.mpr hK⟩
  apply mem_union.mpr
  by_cases hn : 0 ≤ k
  · left
    exact mem_image.mpr ⟨k.natAbs,hm,by rw [Int.natCast_natAbs,abs_of_nonneg hn]⟩
  · right
    exact mem_image.mpr ⟨k.natAbs,hm,by
      rw [Int.ofNat_natAbs_of_nonpos (le_of_not_ge hn)]
      omega⟩

theorem zero_blue_fiber_card {n r₁ : ℕ} {δ k₁ h₁ : ℤ}
    (hn : 0 < n) (hr₁ : 0 < r₁) (hk₁ : k₁ ≠ 0) (hh₁ : h₁ ≠ 0)
    (T : Finset (ℤ × (ℕ × ℤ)))
    (hT : ∀ x ∈ T,x.2.1.Prime ∧ x.1 ≠ 0 ∧ x.1.natAbs < x.2.1 ∧
      δ*x.1=(n:ℤ)-x.2.1 ∧ phase k₁ x.1 n r₁ n x.2.1 (h₁,x.2.2)=0) :
    T.card ≤ 2*(h₁*k₁).natAbs.divisors.card := by
  have hmap : ∀ x ∈ T,x.1 ∈ signedDivisors (h₁*k₁) := by
    intro x hx
    obtain ⟨hp,hk,hsize,he,hl⟩ := hT x hx
    exact mem_signedDivisors (mul_ne_zero hh₁ hk₁) (zero_blue_divisor hn hp hk hsize hl)
  have hinj : Set.InjOn Prod.fst (T : Set (ℤ × (ℕ × ℤ))) := by
    intro x hx y hy he
    obtain ⟨hpx,hkx,hsx,hex,hlx⟩ := hT x hx
    obtain ⟨hpy,hky,hsy,hey,hly⟩ := hT y hy
    have hr : x.2.1=y.2.1 := by exact_mod_cast (show (x.2.1:ℤ)=(y.2.1:ℤ) by rw [he] at hex; omega)
    have hcoeff : x.1*(n:ℤ)*r₁ ≠ 0 := mul_ne_zero
      (mul_ne_zero hkx (by exact_mod_cast hn.ne')) (by exact_mod_cast hr₁.ne')
    have hh : x.2.2=y.2.2 := by
      apply mul_right_cancel₀ hcoeff
      dsimp only [phase] at hlx hly
      rw [←he,←hr] at hly
      linear_combination hly-hlx
    exact Prod.ext he (Prod.ext hr hh)
  exact (card_le_card_of_injOn _ hmap hinj).trans (signedDivisors_card _)

end
end B33HighPrimeZero

end

section

namespace B33HighPrimeZeroMass

open Finset B33HighPrimeCollisions B33HighPrimeZero B33UniformDivisorCap
open scoped Classical
noncomputable section

def zeroSecond (R : Finset ℕ) (H n r₁ : ℕ) (k : ℕ × ℕ → ℤ) (h₁ s₂ : ℤ) :
    Finset (ℕ × ℕ) :=
  (R.product (Icc 1 H)).filter (fun a =>
    phase (k (n,r₁)) (k (n,a.1)) n r₁ n a.1 (h₁,s₂*a.2)=0)

theorem zeroSecond_card {H n r₁ : ℕ} {δ h₁ s₂ : ℤ}
    (hn : 0 < n) (hr₁ : 0 < r₁) (hh₁ : h₁ ≠ 0) (hs₂ : s₂ ≠ 0)
    (R : Finset ℕ) (k : ℕ × ℕ → ℤ) (hk₁ : k (n,r₁) ≠ 0)
    (hR : ∀ r ∈ R,r.Prime ∧ k (n,r) ≠ 0 ∧ (k (n,r)).natAbs < r ∧
      δ*k (n,r)=(n:ℤ)-r) :
    (zeroSecond R H n r₁ k h₁ s₂).card ≤ 2*(h₁*k (n,r₁)).natAbs.divisors.card := by
  let F := zeroSecond R H n r₁ k h₁ s₂
  let g := fun a : ℕ × ℕ => (k (n,a.1),(a.1,s₂*a.2))
  have hg : Set.InjOn g (F : Set (ℕ × ℕ)) := by
    intro a ha b hb he
    change (k (n,a.1),(a.1,s₂*a.2))=(k (n,b.1),(b.1,s₂*b.2)) at he
    have hr : a.1=b.1 := congrArg (fun q : ℤ × (ℕ × ℤ) => q.2.1) he
    have hv : a.2=b.2 := by
      apply Int.natCast_inj.mp
      exact mul_left_cancel₀ hs₂ (congrArg (fun q : ℤ × (ℕ × ℤ) => q.2.2) he)
    exact Prod.ext hr hv
  have hT : ∀ x ∈ F.image g,x.2.1.Prime ∧ x.1 ≠ 0 ∧ x.1.natAbs < x.2.1 ∧
      δ*x.1=(n:ℤ)-x.2.1 ∧ phase (k (n,r₁)) x.1 n r₁ n x.2.1 (h₁,x.2.2)=0 := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨ha,he⟩ := mem_filter.mp ha
    obtain ⟨har,hav⟩ := mem_product.mp ha
    obtain ⟨hp,hk,hs,hr⟩ := hR a.1 har
    exact ⟨hp,hk,hs,hr,he⟩
  rw [←card_image_of_injOn hg]
  exact zero_blue_fiber_card hn hr₁ hk₁ hh₁ (F.image g) hT

theorem zero_blue_total {H Y : ℕ} (Q : Finset (ℕ × ℕ)) (R : ℕ → Finset ℕ)
    (k : ℕ × ℕ → ℤ) (δ s₁ s₂ : ℤ) (hs₁ : s₁.natAbs=1) (hs₂ : s₂.natAbs=1)
    (hQ : ∀ a ∈ Q,a.1.Prime ∧ a.2.Prime ∧ k a ≠ 0 ∧ (k a).natAbs ≤ Y)
    (hbox : Q ⊆ (Ioc Y (2*Y)).product (Ioc Y (2*Y)))
    (hR : ∀ a ∈ Q,∀ r ∈ R a.1,r.Prime ∧ k (a.1,r) ≠ 0 ∧ (k (a.1,r)).natAbs < r ∧
      δ*k (a.1,r)=(a.1:ℤ)-r) :
    (∑ a ∈ Q,∑ u ∈ Icc 1 H,(zeroSecond (R a.1) H a.1 a.2 k (s₁*u) s₂).card) ≤
      2*H*Y^2*divisorCap (H*Y) := by
  have hs₁₀ : s₁ ≠ 0 := fun h => by simp only [h,Int.natAbs_zero] at hs₁; omega
  have hs₂₀ : s₂ ≠ 0 := fun h => by simp only [h,Int.natAbs_zero] at hs₂; omega
  have hcQ : Q.card ≤ Y^2 := by
    apply (card_le_card hbox).trans_eq
    simp only [product_eq_sprod,card_product,Nat.card_Ioc]
    have hY : 2*Y-Y=Y := by omega
    rw [hY]
    ring
  have hpoint (a : ℕ × ℕ) (ha : a ∈ Q) (u : ℕ) (hu : u ∈ Icc 1 H) :
      (zeroSecond (R a.1) H a.1 a.2 k (s₁*u) s₂).card ≤ 2*divisorCap (H*Y) := by
    obtain ⟨hp,hq,hk,hsize⟩ := hQ a ha
    have hu₀ : (u:ℤ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le (mem_Icc.mp hu).1).ne'
    have hprod : (s₁*(u:ℤ))*k a ≠ 0 := mul_ne_zero (mul_ne_zero hs₁₀ hu₀) hk
    have hbound : ((s₁*(u:ℤ))*k a).natAbs ≤ H*Y := by
      rw [Int.natAbs_mul,Int.natAbs_mul,hs₁,Int.natAbs_natCast,one_mul]
      exact Nat.mul_le_mul (mem_Icc.mp hu).2 hsize
    apply (zeroSecond_card hp.pos hq.pos (mul_ne_zero hs₁₀ hu₀) hs₂₀ (R a.1) k hk (hR a ha)).trans
    exact Nat.mul_le_mul_left 2 (divisor_le_cap (Int.natAbs_pos.mpr hprod) hbound)
  calc
    _ ≤ ∑ _a ∈ Q,∑ _u ∈ Icc 1 H,2*divisorCap (H*Y) :=
      sum_le_sum (fun a ha => sum_le_sum (fun u hu => hpoint a ha u hu))
    _ = Q.card*H*(2*divisorCap (H*Y)) := by
      simp only [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_id]
      ring
    _ ≤ Y^2*H*(2*divisorCap (H*Y)) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right H hcQ)
    _ = _ := by ring

end
end B33HighPrimeZeroMass

end

section

namespace B33HighPrimeZeroCount

open Finset B33HighPrimeMoment B33HighPrimeCollisions B33HighPrimeZeroMass
open B33HighPrimeZero B33HighPrimeColoredRows B33UniformDivisorCap
open scoped Classical
noncomputable section

def redFiber (J : Finset Row) (n : ℕ) : Finset ℕ :=
  (J.filter (fun z => z.1=n)).image Prod.snd

theorem mem_redFiber {J : Finset Row} {n r : ℕ} : r ∈ redFiber J n ↔ (n,r) ∈ J := by
  constructor
  · intro hr
    obtain ⟨z,hz,he⟩ := mem_image.mp hr
    obtain ⟨hz,hblue⟩ := mem_filter.mp hz
    have hz' : z=(n,r) := Prod.ext hblue he
    exact hz' ▸ hz
  · intro hr
    exact mem_image.mpr ⟨(n,r),mem_filter.mpr ⟨hr,rfl⟩,rfl⟩

def blueCandidates (J : Finset Row) (H : ℕ) (k : Row → ℤ) (a : Row) (h₁ s₂ : ℤ) :
    Finset (Row×ℕ) :=
  (J.product (Icc 1 H)).filter (fun b => b.1.1=a.1 ∧
    phase (k a) (k b.1) a.1 a.2 b.1.1 b.1.2 (h₁,s₂*b.2)=0)

def redCandidates (J : Finset Row) (H : ℕ) (k : Row → ℤ) (a : Row) (h₁ s₂ : ℤ) :
    Finset (Row×ℕ) :=
  (J.product (Icc 1 H)).filter (fun b => b.1.2=a.2 ∧
    phase (k a) (k b.1) a.1 a.2 b.1.1 b.1.2 (h₁,s₂*b.2)=0)

def blueCount (J : Finset Row) (H : ℕ) (k : Row → ℤ) (s₁ s₂ : ℤ) : ℕ :=
  ∑ a ∈ J,∑ u ∈ Icc 1 H,(blueCandidates J H k a (s₁*u) s₂).card

def redCount (J : Finset Row) (H : ℕ) (k : Row → ℤ) (s₁ s₂ : ℤ) : ℕ :=
  ∑ a ∈ J,∑ u ∈ Icc 1 H,(redCandidates J H k a (s₁*u) s₂).card

def candidates (J : Finset Row) (H : ℕ) (k : Row → ℤ) (a : Row) (h₁ s₂ : ℤ) :
    Finset (Row×ℕ) :=
  (J.product (Icc 1 H)).filter (fun b =>
    phase (k a) (k b.1) a.1 a.2 b.1.1 b.1.2 (h₁,s₂*b.2)=0)

def totalCount (J : Finset Row) (H : ℕ) (k : Row → ℤ) (s₁ s₂ : ℤ) : ℕ :=
  ∑ a ∈ J,∑ u ∈ Icc 1 H,(candidates J H k a (s₁*u) s₂).card

theorem blue_fiber_card (J : Finset Row) (H : ℕ) (k : Row → ℤ) (a : Row) (h₁ s₂ : ℤ) :
    (blueCandidates J H k a h₁ s₂).card ≤
      (zeroSecond (redFiber J a.1) H a.1 a.2 k h₁ s₂).card := by
  let f := fun b : Row×ℕ => (b.1.2,b.2)
  apply card_le_card_of_injOn f
  · intro b hb
    obtain ⟨hb,hblue,he⟩ := mem_filter.mp hb
    obtain ⟨hbJ,hv⟩ := mem_product.mp hb
    have hrow : b.1=(a.1,b.1.2) := Prod.ext hblue rfl
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨mem_redFiber.mpr (hrow ▸ hbJ),hv⟩,?_⟩
    have hkrow : k b.1=k (a.1,b.1.2) := congrArg k hrow
    rw [hkrow,hblue] at he
    simpa only [f] using he
  · intro b hb c hc he
    obtain ⟨hb,hbblue,hbe⟩ := mem_filter.mp hb
    obtain ⟨hc,hcblue,hce⟩ := mem_filter.mp hc
    have hr : b.1.2=c.1.2 := congrArg (fun z : ℕ×ℕ => z.1) he
    have hv : b.2=c.2 := congrArg (fun z : ℕ×ℕ => z.2) he
    exact Prod.ext (Prod.ext (hbblue.trans hcblue.symm) hr) hv

theorem blue_count_bound {Y H : ℕ} (J : Finset Row) (k : Row → ℤ) (δ s₁ s₂ : ℤ)
    (hs₁ : s₁.natAbs=1) (hs₂ : s₂.natAbs=1)
    (hbox : J ⊆ (Ioc Y (2*Y)).product (Ioc Y (2*Y)))
    (hd : ∀ z ∈ J,z.1.Prime ∧ z.2.Prime ∧ k z ≠ 0 ∧ (k z).natAbs ≤ Y ∧
      (k z).natAbs < z.1 ∧ (k z).natAbs < z.2 ∧ δ*k z=(z.1:ℤ)-z.2) :
    blueCount J H k s₁ s₂ ≤ 2*H*Y^2*divisorCap (H*Y) := by
  unfold blueCount
  apply (sum_le_sum (fun z hz => sum_le_sum (fun u hu => blue_fiber_card J H k z _ _))).trans
  apply zero_blue_total J (redFiber J) k δ s₁ s₂ hs₁ hs₂
    (fun z hz => ⟨(hd z hz).1,(hd z hz).2.1,(hd z hz).2.2.1,(hd z hz).2.2.2.1⟩) hbox
  intro z hz r hr
  have hrow := hd (z.1,r) (mem_redFiber.mp hr)
  exact ⟨hrow.2.1,hrow.2.2.1,hrow.2.2.2.2.2.1,hrow.2.2.2.2.2.2⟩

def swapCandidate (b : Row×ℕ) : Row×ℕ := (b.1.swap,b.2)

theorem swapCandidate_involutive : Function.Involutive swapCandidate := by
  intro b
  exact Prod.ext (Prod.swap_swap _) rfl

theorem mem_swap_rows {J : Finset Row} {z : Row} : z ∈ J.image Prod.swap ↔ z.swap ∈ J := by
  constructor
  · intro hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    simpa only [Prod.swap_swap] using hw
  · intro hz
    exact mem_image.mpr ⟨z.swap,hz,Prod.swap_swap _⟩

theorem phase_swap (k : Row → ℤ) (z w : Row) (h : ℤ×ℤ) :
    phase (k z) (k w) z.2 z.1 w.2 w.1 h=phase (k z) (k w) z.1 z.2 w.1 w.2 h := by
  unfold phase
  ring

theorem swap_candidates (J : Finset Row) (H : ℕ) (k : Row → ℤ) (a : Row) (h₁ s₂ : ℤ) :
    (redCandidates J H k a h₁ s₂).image swapCandidate=
      blueCandidates (J.image Prod.swap) H (fun z => k z.swap) a.swap h₁ s₂ := by
  have hm (b : Row×ℕ) : swapCandidate b ∈
      blueCandidates (J.image Prod.swap) H (fun z => k z.swap) a.swap h₁ s₂ ↔
      b ∈ redCandidates J H k a h₁ s₂ := by
    simp only [blueCandidates,redCandidates,mem_filter,product_eq_sprod,mem_product,swapCandidate,
      mem_swap_rows,Prod.swap_swap,Prod.fst_swap,Prod.snd_swap,phase_swap]
  ext b
  constructor
  · intro hb
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hb
    exact (hm w).mpr hw
  · intro hb
    refine mem_image.mpr ⟨swapCandidate b,?_,swapCandidate_involutive b⟩
    exact (hm (swapCandidate b)).mp (by rw [swapCandidate_involutive b]; exact hb)

theorem red_count_swap (J : Finset Row) (H : ℕ) (k : Row → ℤ) (s₁ s₂ : ℤ) :
    redCount J H k s₁ s₂=blueCount (J.image Prod.swap) H (fun z => k z.swap) s₁ s₂ := by
  unfold redCount blueCount
  apply sum_bij (fun (z : Row) _ => z.swap)
  · intro z hz
    exact mem_image_of_mem _ hz
  · intro z hz w hw he
    have hh := congrArg Prod.swap he
    simpa only [Prod.swap_swap] using hh
  · intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    exact ⟨w,hw,rfl⟩
  · intro z hz
    apply sum_congr rfl
    intro u hu
    rw [←swap_candidates J H k z (s₁*u) s₂,
      card_image_of_injective _ swapCandidate_involutive.injective]

theorem red_count_bound {Y H : ℕ} (J : Finset Row) (k : Row → ℤ) (δ s₁ s₂ : ℤ)
    (hs₁ : s₁.natAbs=1) (hs₂ : s₂.natAbs=1)
    (hbox : J ⊆ (Ioc Y (2*Y)).product (Ioc Y (2*Y)))
    (hd : ∀ z ∈ J,z.1.Prime ∧ z.2.Prime ∧ k z ≠ 0 ∧ (k z).natAbs ≤ Y ∧
      (k z).natAbs < z.1 ∧ (k z).natAbs < z.2 ∧ δ*k z=(z.1:ℤ)-z.2) :
    redCount J H k s₁ s₂ ≤ 2*H*Y^2*divisorCap (H*Y) := by
  rw [red_count_swap]
  apply blue_count_bound (J.image Prod.swap) (fun z => k z.swap) (-δ) s₁ s₂ hs₁ hs₂
  · intro z hz
    have hzs := hbox (mem_swap_rows.mp hz)
    exact mem_product.mpr ⟨(mem_product.mp hzs).2,(mem_product.mp hzs).1⟩
  · intro z hz
    have hh := hd z.swap (mem_swap_rows.mp hz)
    refine ⟨hh.2.1,hh.1,hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2.2.1,hh.2.2.2.2.1,?_⟩
    have he := hh.2.2.2.2.2.2
    change δ*k z.swap=(z.2:ℤ)-z.1 at he
    change -δ*k z.swap=(z.1:ℤ)-z.2
    linear_combination -he

theorem colored_zero_count {a Y δ H : ℕ} (hδ : 0 < δ) (hH : H < Y^2)
    (C : Finset ℕ) (J : Finset Row) (hJ : J ⊆ rows a Y δ C)
    (s₁ s₂ : ℤ) (hs₁ : s₁.natAbs=1) (hs₂ : s₂.natAbs=1) :
    totalCount J H (quotient δ) s₁ s₂ ≤ 4*H*Y^2*divisorCap (H*Y) := by
  have hbox : J ⊆ (Ioc Y (2*Y)).product (Ioc Y (2*Y)) := by
    intro z hz
    have hm := mem_rows.mp (hJ hz)
    exact mem_product.mpr ⟨(mem_primes.mp hm.1).1,(mem_primes.mp hm.2.2.1).1⟩
  have hd (z : Row) (hz : z ∈ J) : z.1.Prime ∧ z.2.Prime ∧ quotient δ z ≠ 0 ∧
      (quotient δ z).natAbs ≤ Y ∧ (quotient δ z).natAbs < z.1 ∧ (quotient δ z).natAbs < z.2 ∧
      (δ:ℤ)*quotient δ z=(z.1:ℤ)-z.2 := by
    have hm := mem_rows.mp (hJ hz)
    have hk := quotient_small hδ (hJ hz)
    exact ⟨(mem_primes.mp hm.1).2.1,(mem_primes.mp hm.2.2.1).2.1,quotient_nonzero (hJ hz),
      hk.1.le,hk.2.1,hk.2.2,quotient_equation (hJ hz)⟩
  have hcard (z : Row) (hz : z ∈ J) (u : ℕ) (hu : u ∈ Icc 1 H) :
      (candidates J H (quotient δ) z (s₁*u) s₂).card ≤
        (blueCandidates J H (quotient δ) z (s₁*u) s₂).card+
          (redCandidates J H (quotient δ) z (s₁*u) s₂).card := by
    have hsub : candidates J H (quotient δ) z (s₁*u) s₂ ⊆
        blueCandidates J H (quotient δ) z (s₁*u) s₂ ∪
          redCandidates J H (quotient δ) z (s₁*u) s₂ := by
      intro b hb
      obtain ⟨hb,he⟩ := mem_filter.mp hb
      obtain ⟨hbJ,hv⟩ := mem_product.mp hb
      have hzbox := mem_product.mp (hbox hz)
      have hfreq : (s₁*(u:ℤ)).natAbs < Y^2 := by
        rw [Int.natAbs_mul,hs₁,Int.natAbs_natCast,one_mul]
        exact (mem_Icc.mp hu).2.trans_lt hH
      have hs₁₀ : s₁ ≠ 0 := by intro hh; simp only [hh,Int.natAbs_zero] at hs₁; omega
      have hu₀ : (u:ℤ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le (mem_Icc.mp hu).1).ne'
      have hsplit := zero_same_coordinate (hd z hz).1 (hd z hz).2.1 (hd b.1 hbJ).1 (hd b.1 hbJ).2.1
        (blue_ne_red (hJ hz) (hJ hz)) (blue_ne_red (hJ hz) (hJ hbJ))
        (Ne.symm (blue_ne_red (hJ hbJ) (hJ hz)))
        (mem_Ioc.mp hzbox.1).1.le (mem_Ioc.mp hzbox.2).1.le
        (hd z hz).2.2.1 (hd z hz).2.2.2.2.1 (hd z hz).2.2.2.2.2.1
        (mul_ne_zero hs₁₀ hu₀) hfreq he
      rcases hsplit with hblue | hred
      · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_product.mpr ⟨hbJ,hv⟩,hblue.symm,he⟩))
      · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_product.mpr ⟨hbJ,hv⟩,hred.symm,he⟩))
    exact (card_le_card hsub).trans (card_union_le _ _)
  calc
    _ ≤ blueCount J H (quotient δ) s₁ s₂+redCount J H (quotient δ) s₁ s₂ := by
      simp only [totalCount,blueCount,redCount,←sum_add_distrib]
      exact sum_le_sum (fun z hz => sum_le_sum (fun u hu => hcard z hz u hu))
    _ ≤ (2*H*Y^2*divisorCap (H*Y))+(2*H*Y^2*divisorCap (H*Y)) :=
      Nat.add_le_add (blue_count_bound J (quotient δ) δ s₁ s₂ hs₁ hs₂ hbox hd)
        (red_count_bound J (quotient δ) δ s₁ s₂ hs₁ hs₂ hbox hd)
    _ = _ := by ring

end
end B33HighPrimeZeroCount

end

section

namespace B33HighPrimeColoredNonzero

open Finset B33HighPrimeColoredRows B33HighPrimeNonzeroAggregate B33HighPrimeParameterCaps
open B33HighPrimeNormalizedRows B33HighPrimeSquaredWeight B33HighPrimeCollisions
open B33HighPrimeGcdMass B33UniformDivisorCap
open scoped Classical SchwartzMap
noncomputable section

theorem colored_nonzero {Y R δ : ℕ} (hY : 0 < Y) (hR : 0 < R) (hδ : 0 < δ)
    (a H A P T : ℕ) (hA : R ≤ A) (hP : P ≤ R) (C : Finset ℕ)
    (J : Finset B33HighPrimeMoment.Row) (hJ : J ⊆ rows a Y δ C)
    (V : Finset ℕ) (hV : V ⊆ Icc R T) (Φ : 𝓢(ℝ,ℂ)) (M : ℝ) (hM : 0 ≤ M)
    (s₁ s₂ : ℤ) (hs₁ : s₁.natAbs=1) (hs₂ : s₂.natAbs=1) :
    ‖∑ x ∈ J.product J,∑ u ∈ Icc 1 H,∑ v ∈ Icc 1 H,
      block a δ R A P M Φ (quotient δ) s₁ s₂
        (fun x _ _ => support V x) (fun x _ _ r => gammaPair (primes a Y) R x r) x u v‖ ≤
      24*modulusCost Y T*explicitCost Φ M a δ Y R H P*(divisorCap (16*a*H*Y^3):ℝ)*
        Real.sqrt T*(T:ℝ)*(H:ℝ)^2*(Y:ℝ)^5 := by
  let Q := J.product J
  have hQ {x : Quad} (hx : x ∈ Q) : x ∈ (rows a Y δ C).product (rows a Y δ C) :=
    mem_product.mpr ⟨hJ (mem_product.mp hx).1,hJ (mem_product.mp hx).2⟩
  have hbox : ∀ x ∈ Q,x.1.1 ∈ primeInterval Y ∧ x.1.2 ∈ primeInterval Y ∧
      x.2.1 ∈ primeInterval Y ∧ x.2.2 ∈ primeInterval Y := fun _ hx => quad_box (hQ hx)
  have hprime : ∀ x ∈ Q,x.1.1.Prime ∧ x.1.2.Prime ∧ x.2.1.Prime ∧ x.2.2.Prime :=
    fun _ hx => quad_primes (hQ hx)
  have hcross : ∀ x ∈ Q,x.1.1 ≠ x.2.2 ∧ x.2.1 ≠ x.1.2 := by
    intro x hx
    obtain ⟨hz,hw⟩ := mem_product.mp hx
    exact ⟨blue_ne_red (hJ hz) (hJ hw),blue_ne_red (hJ hw) (hJ hz)⟩
  have hk : ∀ x ∈ Q,quotient δ x.1 ≠ 0 ∧ quotient δ x.2 ≠ 0 ∧
      (quotient δ x.1).natAbs < x.1.1 ∧ (quotient δ x.2).natAbs < x.2.1 := by
    intro x hx
    obtain ⟨hz,hw⟩ := mem_product.mp hx
    exact ⟨quotient_nonzero (hJ hz),quotient_nonzero (hJ hw),
      (quotient_small hδ (hJ hz)).2.1,(quotient_small hδ (hJ hw)).2.1⟩
  have ha : ∀ x ∈ Q,a.Coprime (x.1.1*x.2.1) := fun _ hx => quad_residue_coprime (hQ hx)
  have hVS (x : Quad) {r : ℕ} (hr : r ∈ support V x) : R ≤ r ∧ r ≤ T :=
    mem_Icc.mp (hV (mem_filter.mp hr).1)
  have hWr : 0 ≤ explicitCost Φ M a δ Y R H P := by
    have hB₀ : 0 ≤ B33HighPrimeSmooth.bound0 Φ := apply_nonneg _ _
    have hB₁ : 0 ≤ B33HighPrimeSmooth.bound1 Φ := apply_nonneg _ _
    unfold explicitCost
    positivity
  apply aggregate hR a δ H A P T hA M Φ (quotient δ) s₁ s₂ hs₁ hs₂ Q
    hbox hprime hcross hk ha (fun x _ _ => support V x)
      (fun x _ _ r => gammaPair (primes a Y) R x r)
        (modulusCost_nonneg Y T) hWr (Nat.cast_nonneg _)
  · intro x hx u hu v hv r hr
    exact mem_Icc.mpr ⟨hR.trans_le (hVS x hr).1,(hVS x hr).2⟩
  · intro x hx u hu v hv r hr
    exact (mem_filter.mp hr).2
  · intro x hx u hu v hv r hr
    have ht : 0 < x.1.1*x.2.1 := Nat.mul_pos (hprime x hx).1.pos (hprime x hx).2.2.1.pos
    apply (hP.trans (hVS x hr).1).trans
    simpa only [one_mul] using Nat.mul_le_mul_right r (show 1 ≤ x.1.1*x.2.1 from ht)
  · intro x hx u hu v hv r hr
    exact completion_cap (hprime x hx).1.pos (hprime x hx).2.2.1.pos
      (hR.trans_le (hVS x hr).1) (mem_Ioc.mp (hbox x hx).1).2
      (mem_Ioc.mp (hbox x hx).2.2.1).2 (hVS x hr).2
  · intro x hx u hu v hv r hr
    exact gammaPair_norm (primes a Y) hR (hVS x hr).1 x
  · intro x hx u hu v hv r hr
    exact actual_cost_bound Φ hM hδ hY hR (hVS x hr).1
      (mem_Ioc.mp (hbox x hx).1).1.le (mem_Ioc.mp (hbox x hx).2.2.1).1.le
      (signed_frequency_le hs₁ (mem_Icc.mp hu).2) (signed_frequency_le hs₂ (mem_Icc.mp hv).2)
  · intro x hx u hu v hv hD
    obtain ⟨hz,hw⟩ := mem_product.mp hx
    exact phaseD_divisor_cap (quotient δ) s₁ s₂ hs₁ hs₂ x (hbox x hx)
      ((quotient_small hδ (hJ hz)).1.le.trans (by omega))
      ((quotient_small hδ (hJ hw)).1.le.trans (by omega)) (mem_Icc.mp hu).2 (mem_Icc.mp hv).2 hD

end
end B33HighPrimeColoredNonzero

end

section

namespace B33HighPrimeZeroMoment

open Finset B33HighPrimeMoment B33HighPrimeNonzeroAggregate B33HighPrimeNormalizedRows
open B33HighPrimeSquaredWeight B33HighPrimeModulusAverage B33HighPrimeColoredRows
open B33HighPrimeCollisions B33HighPrimeZeroCount B33UniformDivisorCap
open B13InnerLowNearAndEndpointSavingProof.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical SchwartzMap
noncomputable section

def ell (k : Row → ℤ) (s₁ s₂ : ℤ) (x : Quad) (u v : ℕ) : ℤ :=
  phase (k x.1) (k x.2) x.1.1 x.1.2 x.2.1 x.2.2 (frequency s₁ u,frequency s₂ v)

def zeroBlock (I : Finset ℕ) (V : Finset ℕ) (Φ : 𝓢(ℝ,ℂ)) (M : ℝ)
    (a δ R A P : ℕ) (k : Row → ℤ) (s₁ s₂ : ℤ) (x : Quad) (u v : ℕ) : ℂ :=
  if phaseD a k s₁ s₂ x u v=0 then
    ∑ r ∈ support V x,inverseRow (x.1.1*x.2.1) (x.1.2*x.2.2) r (phaseD a k s₁ s₂ x u v) A P
      (fun j => gammaPair I R x r*squaredWeight Φ
        (cparam M δ r (frequency s₁ u)) (dparam a δ x.1.1 r (frequency s₁ u))
        (cparam M δ r (frequency s₂ v)) (dparam a δ x.2.1 r (frequency s₂ v)) R A j) else 0

theorem inverseRow_trivial (t s r : ℕ) (D : ℤ) (A P : ℕ) (w : ℕ → ℂ)
    {B : ℝ} (hB : 0 ≤ B) (hw : ∀ j ∈ range P,‖w j‖ ≤ B) :
    ‖inverseRow t s r D A P w‖ ≤ (P:ℝ)*B := by
  unfold inverseRow
  split_ifs with hq
  · rw [norm_zero]
    positivity
  · letI : NeZero (t*r) := ⟨hq⟩
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _j ∈ range P,B := by
        apply sum_le_sum
        intro j hj
        have hphase : ‖reciprocalPhase (t*r) D ((s*(A+j):ℕ):ZMod (t*r))‖ ≤ 1 := by
          unfold reciprocalPhase
          split_ifs <;> simp only [stdAddChar_norm,norm_zero,zero_le_one,le_refl]
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_left hphase (norm_nonneg _)).trans
          (by simpa only [mul_one] using hw j hj)
      _ = _ := by simp

theorem zeroBlock_norm {R : ℕ} (hR : 0 < R) (I V : Finset ℕ)
    (Φ : 𝓢(ℝ,ℂ)) (M : ℝ) (a δ A P T : ℕ) (ha : 0 < a) (hA : R ≤ A)
    (hV : V ⊆ Icc R T) (k : Row → ℤ) (s₁ s₂ : ℤ) (x : Quad) (u v : ℕ) :
    ‖zeroBlock I V Φ M a δ R A P k s₁ s₂ x u v‖ ≤
      if ell k s₁ s₂ x u v=0 then (T:ℝ)*P*(B33HighPrimeSmooth.bound0 Φ)^2 else 0 := by
  by_cases he : ell k s₁ s₂ x u v=0
  · have hD : phaseD a k s₁ s₂ x u v=0 := by change (a:ℤ)*ell k s₁ s₂ x u v=0; rw [he,mul_zero]
    rw [zeroBlock,if_pos hD,if_pos he]
    have hpoint (r : ℕ) (hr : r ∈ support V x) :
        ‖inverseRow (x.1.1*x.2.1) (x.1.2*x.2.2) r (phaseD a k s₁ s₂ x u v) A P
          (fun j => gammaPair I R x r*squaredWeight Φ
            (cparam M δ r (frequency s₁ u)) (dparam a δ x.1.1 r (frequency s₁ u))
            (cparam M δ r (frequency s₂ v)) (dparam a δ x.2.1 r (frequency s₂ v)) R A j)‖ ≤
        (P:ℝ)*(B33HighPrimeSmooth.bound0 Φ)^2 := by
      have hrR := (mem_Icc.mp (hV (mem_filter.mp hr).1)).1
      apply inverseRow_trivial _ _ _ _ _ _ _ (sq_nonneg _)
      intro j hj
      rw [norm_mul]
      exact (mul_le_mul (gammaPair_norm I hR hrR x)
        (squared_norm Φ _ _ _ _ R (by exact_mod_cast hR) A (by exact_mod_cast hA) j)
          (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hsub : support V x ⊆ Icc 1 T := by
      intro r hr
      obtain ⟨hrR,hrT⟩ := mem_Icc.mp (hV (mem_filter.mp hr).1)
      exact mem_Icc.mpr ⟨hR.trans_le hrR,hrT⟩
    have hcard : (support V x).card ≤ T := by
      simpa only [Nat.card_Icc,Nat.add_sub_cancel] using card_le_card hsub
    calc
      _ ≤ ∑ r ∈ support V x,‖inverseRow (x.1.1*x.2.1) (x.1.2*x.2.2) r (phaseD a k s₁ s₂ x u v) A P
          (fun j => gammaPair I R x r*squaredWeight Φ
            (cparam M δ r (frequency s₁ u)) (dparam a δ x.1.1 r (frequency s₁ u))
            (cparam M δ r (frequency s₂ v)) (dparam a δ x.2.1 r (frequency s₂ v)) R A j)‖ := norm_sum_le _ _
      _ ≤ ∑ _r ∈ support V x,(P:ℝ)*(B33HighPrimeSmooth.bound0 Φ)^2 := sum_le_sum hpoint
      _ = ((support V x).card:ℝ)*((P:ℝ)*(B33HighPrimeSmooth.bound0 Φ)^2) := by simp
      _ ≤ (T:ℝ)*((P:ℝ)*(B33HighPrimeSmooth.bound0 Φ)^2) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = _ := by ring
  · have hD : phaseD a k s₁ s₂ x u v ≠ 0 := by
      change (a:ℤ)*ell k s₁ s₂ x u v ≠ 0
      exact mul_ne_zero (by exact_mod_cast ha.ne') he
    simp only [zeroBlock,if_neg hD,if_neg he,norm_zero,le_refl]

theorem totalCount_expansion (J : Finset Row) (H : ℕ) (k : Row → ℤ) (s₁ s₂ : ℤ) :
    totalCount J H k s₁ s₂=
      ∑ x ∈ J.product J,∑ u ∈ Icc 1 H,∑ v ∈ Icc 1 H,
        if ell k s₁ s₂ x u v=0 then 1 else 0 := by
  simp only [totalCount,candidates,card_eq_sum_ones,sum_filter,product_eq_sprod,sum_product,ell,frequency]
  apply sum_congr rfl
  intro z hz
  rw [sum_comm] <;> rfl

theorem colored_zero_moment {a Y δ R H : ℕ} (ha : 0 < a) (hδ : 0 < δ)
    (hR : 0 < R) (hH : H < Y^2) (C : Finset ℕ) (J : Finset Row) (hJ : J ⊆ rows a Y δ C)
    (A P T : ℕ) (hA : R ≤ A) (V : Finset ℕ) (hV : V ⊆ Icc R T)
    (Φ : 𝓢(ℝ,ℂ)) (M : ℝ) (s₁ s₂ : ℤ) (hs₁ : s₁.natAbs=1) (hs₂ : s₂.natAbs=1) :
    ‖∑ x ∈ J.product J,∑ u ∈ Icc 1 H,∑ v ∈ Icc 1 H,
      zeroBlock (primes a Y) V Φ M a δ R A P (quotient δ) s₁ s₂ x u v‖ ≤
      4*(B33HighPrimeSmooth.bound0 Φ)^2*(P:ℝ)*T*H*(Y:ℝ)^2*(divisorCap (H*Y):ℝ) := by
  let B : ℝ := (T:ℝ)*P*(B33HighPrimeSmooth.bound0 Φ)^2
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hsum : (∑ x ∈ J.product J,∑ u ∈ Icc 1 H,∑ v ∈ Icc 1 H,
      if ell (quotient δ) s₁ s₂ x u v=0 then B else 0)=B*(totalCount J H (quotient δ) s₁ s₂:ℝ) := by
    rw [totalCount_expansion]
    simp only [Nat.cast_sum,apply_ite,Nat.cast_one,Nat.cast_zero,mul_sum,mul_ite,mul_one,mul_zero]
  calc
    _ ≤ ∑ x ∈ J.product J,∑ u ∈ Icc 1 H,∑ v ∈ Icc 1 H,
        ‖zeroBlock (primes a Y) V Φ M a δ R A P (quotient δ) s₁ s₂ x u v‖ := by
      apply (norm_sum_le _ _).trans
      exact sum_le_sum (fun x hx => (norm_sum_le _ _).trans (sum_le_sum (fun u hu => norm_sum_le _ _)))
    _ ≤ ∑ x ∈ J.product J,∑ u ∈ Icc 1 H,∑ v ∈ Icc 1 H,
        if ell (quotient δ) s₁ s₂ x u v=0 then B else 0 :=
      sum_le_sum (fun x hx => sum_le_sum (fun u hu => sum_le_sum (fun v hv =>
        zeroBlock_norm hR (primes a Y) V Φ M a δ A P T ha hA hV (quotient δ) s₁ s₂ x u v)))
    _ = B*(totalCount J H (quotient δ) s₁ s₂:ℝ) := hsum
    _ ≤ B*(4*H*Y^2*divisorCap (H*Y):ℕ) := mul_le_mul_of_nonneg_left
      (by exact_mod_cast colored_zero_count hδ hH C J hJ s₁ s₂ hs₁ hs₂) hB
    _ = _ := by dsimp only [B]; push_cast; ring

end
end B33HighPrimeZeroMoment

end

section

namespace B33HighPrimeColoredSourceBound

open Finset B33HighPrimeMoment B33HighPrimeNormalizedRows B33HighPrimeColoredRows
open B33HighPrimeNonzeroAggregate B33HighPrimeColoredNonzero B33HighPrimeZeroMoment
open B33HighPrimeParameterCaps B33UniformDivisorCap
open scoped Classical SchwartzMap
noncomputable section

def zeroBound (Φ : 𝓢(ℝ,ℂ)) (Y H P T : ℕ) : ℝ :=
  4*(B33HighPrimeSmooth.bound0 Φ)^2*(P:ℝ)*T*H*(Y:ℝ)^2*(divisorCap (H*Y):ℝ)

def nonzeroBound (Φ : 𝓢(ℝ,ℂ)) (M : ℝ) (a δ Y R H P T : ℕ) : ℝ :=
  24*modulusCost Y T*explicitCost Φ M a δ Y R H P*(divisorCap (16*a*H*Y^3):ℝ)*
    Real.sqrt T*(T:ℝ)*(H:ℝ)^2*(Y:ℝ)^5

theorem moment_split {a Y δ R : ℕ} (hR : 0 < R) (C : Finset ℕ)
    (J : Finset Row) (hJ : J ⊆ rows a Y δ C) (H A P T : ℕ) (V : Finset ℕ) (hV : V ⊆ Icc R T)
    (Φ : 𝓢(ℝ,ℂ)) (M : ℝ) (s₁ s₂ : ℤ) :
    moment J H a A P V (quotient δ) s₁ s₂
      (weight (primes a Y) Φ M a δ R A s₁) (weight (primes a Y) Φ M a δ R A s₂)=
      (∑ x ∈ J.product J,∑ u ∈ Icc 1 H,∑ v ∈ Icc 1 H,
        zeroBlock (primes a Y) V Φ M a δ R A P (quotient δ) s₁ s₂ x u v)+
      (∑ x ∈ J.product J,∑ u ∈ Icc 1 H,∑ v ∈ Icc 1 H,
        block a δ R A P M Φ (quotient δ) s₁ s₂
          (fun x _ _ => support V x) (fun x _ _ r => gammaPair (primes a Y) R x r) x u v) := by
  have hV₀ (r : ℕ) (hr : r ∈ V) : 0 < r := hR.trans_le (mem_Icc.mp (hV hr)).1
  have hn (z : Row) (hz : z ∈ J) : 0 < z.1 := row_positive (hJ hz)
  have hc (z : Row) (hz : z ∈ J) (w : Row) (hw : w ∈ J) :
      (z.2*w.2).Coprime (z.1*w.1) := pair_color (hJ hz) (hJ hw)
  rw [normalized_moment (primes a Y) J H a δ R A P V (quotient δ) s₁ s₂ Φ M hV₀ hn hc]
  simp only [←sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  apply sum_congr rfl
  intro u hu
  apply sum_congr rfl
  intro v hv
  by_cases hD : phaseD a (quotient δ) s₁ s₂ x u v=0
  · simp only [zeroBlock,block,if_pos hD,add_zero]
  · simp only [zeroBlock,block,if_neg hD,zero_add]

theorem full_moment_bound {a Y δ R : ℕ} (ha : 0 < a) (hY : 0 < Y) (hδ : 0 < δ) (hR : 0 < R)
    (H : ℕ) (hH : H < Y^2) (C : Finset ℕ) (J : Finset Row) (hJ : J ⊆ rows a Y δ C)
    (A P T : ℕ) (hA : R ≤ A) (hP : P ≤ R) (V : Finset ℕ) (hV : V ⊆ Icc R T)
    (Φ : 𝓢(ℝ,ℂ)) (M : ℝ) (hM : 0 ≤ M) (s₁ s₂ : ℤ)
    (hs₁ : s₁.natAbs=1) (hs₂ : s₂.natAbs=1) :
    ‖moment J H a A P V (quotient δ) s₁ s₂
      (weight (primes a Y) Φ M a δ R A s₁) (weight (primes a Y) Φ M a δ R A s₂)‖ ≤
        zeroBound Φ Y H P T+nonzeroBound Φ M a δ Y R H P T := by
  rw [moment_split hR C J hJ H A P T V hV Φ M s₁ s₂]
  apply (norm_add_le _ _).trans
  exact add_le_add
    (colored_zero_moment ha hδ hR hH C J hJ A P T hA V hV Φ M s₁ s₂ hs₁ hs₂)
    (colored_nonzero hY hR hδ a H A P T hA hP C J hJ V hV Φ M hM s₁ s₂ hs₁ hs₂)

theorem source_squared_bound {a Y δ R : ℕ} (ha : 0 < a) (hY : 0 < Y) (hδ : 0 < δ) (hR : 0 < R)
    (H : ℕ) (hH : H < Y^2) (C : Finset ℕ) (J : Finset Row) (hJ : J ⊆ rows a Y δ C)
    (A P T : ℕ) (hA : R ≤ A) (hP : P ≤ R) (V : Finset ℕ) (hV : V ⊆ Icc R T)
    (Φ : 𝓢(ℝ,ℂ)) (M : ℝ) (hM : 0 ≤ M) (s : ℤ) (hs : s.natAbs=1)
    (lam₁ lam₂ : ℕ → ℂ)
    (hlam₁ : ∀ j ∈ range P,‖lam₁ (A+j)‖ ≤ 1) (hlam₂ : ∀ r ∈ V,‖lam₂ r‖ ≤ 1) :
    ‖B33HighPrimeSecondCauchy.source (primes a Y) J H a δ R A P V M Φ (quotient δ) s lam₁ lam₂‖^2 ≤
      (16*(P:ℝ)*(T:ℝ)*(harmonic T:ℝ)^3)*
        (zeroBound Φ Y H P T+nonzeroBound Φ M a δ Y R H P T) := by
  have hV₀ : V ⊆ Ioc 0 T := by
    intro r hr
    obtain ⟨hrR,hrT⟩ := mem_Icc.mp (hV hr)
    exact mem_Ioc.mpr ⟨hR.trans_le hrR,hrT⟩
  apply (B33HighPrimeSecondCauchy.second_cauchy (primes a Y) J H a δ R A P T V hV₀ M Φ
    (quotient δ) s lam₁ lam₂ hlam₁ hlam₂).trans
  have hh := B33DivisorMoment.real_harmonic_nonneg T
  exact mul_le_mul_of_nonneg_left
    (full_moment_bound ha hY hδ hR H hH C J hJ A P T hA hP V hV Φ M hM s s hs hs) (by positivity)

end
end B33HighPrimeColoredSourceBound

end

section

namespace B33HighPrimeColorSource

open Finset B33HighPrimeMoment B33HighPrimeSecondCauchy B33HighPrimeNormalizedRows
open B33HighPrimeColorAverage B33HighPrimeColorMass B33HighPrimeColoredRows
open B13InnerLowNearAndEndpointSavingProof.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical SchwartzMap
noncomputable section

def factors (U : Finset ℕ) (r : ℕ) : Finset ℕ :=
  r.primeFactors.filter (fun p => p ∈ U)

def selectedRows (J : Finset Row) (C : Finset ℕ) : Finset Row :=
  J.filter (fun z => z.1 ∈ C ∧ z.2 ∉ C)

def selectedLambda (U C : Finset ℕ) (lam : ℕ → ℂ) (r : ℕ) : ℂ :=
  if factors U r ⊆ C then lam r else 0

def rawSource (J : Finset Row) (H a δ R A P : ℕ) (V : Finset ℕ)
    (M : ℝ) (Φ : 𝓢(ℝ,ℂ)) (k : Row → ℤ) (s : ℤ) (lam₁ lam₂ : ℕ → ℂ) : ℂ :=
  ∑ j ∈ range P,∑ r ∈ V,∑ z ∈ J,∑ u ∈ Icc 1 H,
    lam₁ (A+j)*lam₂ r*baseRow Φ M a δ R A k s (z,u) j r

theorem atom_red_zero {z : Row} {r₂ : ℕ} (hp : z.2.Prime) (hd : z.2 ∣ r₂)
    (a : ℕ) (k : Row → ℤ) (s : ℤ) (u r₁ : ℕ) :
    atom a k s z u r₁ r₂=0 := by
  unfold atom
  split_ifs with hq
  · rfl
  · letI : NeZero (z.1*r₂) := ⟨hq⟩
    apply B33RowCoprimeCompletion.rescale_nonunit
    intro hcop
    have hpp := hcop.coprime_dvd_right (hd.trans (dvd_mul_left r₂ z.1))
    exact hp.ne_one (by simpa only [Nat.Coprime,Nat.gcd_self] using hpp)

theorem reconstruct_source (U : Finset ℕ) (J : Finset Row)
    (hJ : ∀ z ∈ J,z.1 ∈ U ∧ z.2 ∈ U ∧ z.2.Prime ∧ z.2 ≠ z.1)
    (H a δ R A P : ℕ) (V : Finset ℕ) (M : ℝ) (Φ : 𝓢(ℝ,ℂ))
    (k : Row → ℤ) (s : ℤ) (lam₁ lam₂ : ℕ → ℂ) :
    rawSource J H a δ R A P V M Φ k s lam₁ lam₂=
      (∑ C ∈ U.powerset,B33HighPrimeSecondCauchy.source U (selectedRows J C)
        H a δ R A P V M Φ k s lam₁ (selectedLambda U C lam₂))/((2^U.card:ℕ):ℂ) := by
  let labels := (range P).product (V.product (J.product (Icc 1 H)))
  let term := fun x : ℕ×(ℕ×(Row×ℕ)) =>
    lam₁ (A+x.1)*lam₂ x.2.1*baseRow Φ M a δ R A k s x.2.2 x.1 x.2.1
  have hx (x : ℕ×(ℕ×(Row×ℕ))) (hh : x ∈ labels) : x.2.2.1 ∈ J :=
    (mem_product.mp (mem_product.mp (mem_product.mp hh).2).2).1
  have hh := reconstruct labels U (fun x => factors U x.2.1)
    (fun x => x.2.2.1.1) (fun x => x.2.2.1.2) term
    (fun x hx p hp => (mem_filter.mp hp).2) (fun x hx' => (hJ _ (hx x hx')).1)
    (fun x hx' => (hJ _ (hx x hx')).2.1) (fun x hx' => (hJ _ (hx x hx')).2.2.2)
    (by
      intro x hx' hred
      have hd := Nat.dvd_of_mem_primeFactors (mem_filter.mp hred).1
      dsimp only [term,baseRow]
      rw [atom_red_zero (hJ _ (hx x hx')).2.2.1 hd,mul_zero,mul_zero])
  have hleft : (∑ x ∈ labels,term x)=rawSource J H a δ R A P V M Φ k s lam₁ lam₂ := by
    simp only [labels,rawSource,product_eq_sprod,sum_product,term]
  have hright (C : Finset ℕ) :
      (∑ x ∈ labels,coloredTerm (factors U x.2.1) x.2.2.1.1 x.2.2.1.2 (term x) C)=
      B33HighPrimeSecondCauchy.source U (selectedRows J C) H a δ R A P V M Φ k s
        lam₁ (selectedLambda U C lam₂) := by
    simp only [labels,product_eq_sprod,sum_product,B33HighPrimeSecondCauchy.source,
      B33HighPrimeMoment.inner,selectedRows,sum_filter]
    apply sum_congr rfl
    intro j hj
    apply sum_congr rfl
    intro r hr
    simp only [mul_sum]
    apply sum_congr rfl
    intro z hz
    by_cases hF : factors U r ⊆ C <;> by_cases hn : z.1 ∈ C <;> by_cases hs' : z.2 ∉ C
    all_goals
      simp only [coloredTerm,term,selectedLambda,hF,hn,hs',and_self,ite_true,ite_false,
        not_false_eq_true,true_and,and_true,false_and,and_false,mul_zero,zero_mul,sum_const_zero]
    · simp only [mul_sum]
      apply sum_congr rfl
      intro u hu
      unfold weight baseRow rawWeight overlap colorWeight factors
      push_cast
      ring
  rw [hleft] at hh
  simpa only [hright] using hh

theorem selectedRows_subset {a Y δ : ℕ} (J : Finset Row)
    (hJ : ∀ z ∈ J,z.1 ∈ primes a Y ∧ z.2 ∈ primes a Y ∧ z.1 ≡ z.2 [MOD δ])
    (C : Finset ℕ) : selectedRows J C ⊆ rows a Y δ C := by
  intro z hz
  obtain ⟨hzJ,hzC⟩ := mem_filter.mp hz
  exact mem_rows.mpr ⟨(hJ z hzJ).1,hzC.1,(hJ z hzJ).2.1,hzC.2,(hJ z hzJ).2.2⟩

theorem raw_source_squared_bound {a Y δ R : ℕ}
    (ha : 0 < a) (hY : 0 < Y) (hδ : 0 < δ) (hR : 0 < R)
    (H : ℕ) (hH : H < Y^2) (J : Finset Row)
    (hJ : ∀ z ∈ J,z.1 ∈ primes a Y ∧ z.2 ∈ primes a Y ∧
      z.1 ≠ z.2 ∧ z.1 ≡ z.2 [MOD δ])
    (A P T : ℕ) (hA : R ≤ A) (hP : P ≤ R) (V : Finset ℕ) (hV : V ⊆ Icc R T)
    (Φ : 𝓢(ℝ,ℂ)) (M : ℝ) (hM : 0 ≤ M) (s : ℤ) (hs : s.natAbs=1)
    (lam₁ lam₂ : ℕ → ℂ)
    (hlam₁ : ∀ j ∈ range P,‖lam₁ (A+j)‖ ≤ 1) (hlam₂ : ∀ r ∈ V,‖lam₂ r‖ ≤ 1) :
    ‖rawSource J H a δ R A P V M Φ (quotient δ) s lam₁ lam₂‖^2 ≤
      (16*(P:ℝ)*(T:ℝ)*(harmonic T:ℝ)^3)*
        (B33HighPrimeColoredSourceBound.zeroBound Φ Y H P T+
          B33HighPrimeColoredSourceBound.nonzeroBound Φ M a δ Y R H P T) := by
  rw [reconstruct_source (primes a Y) J (by
    intro z hz
    exact ⟨(hJ z hz).1,(hJ z hz).2.1,
      (mem_primes.mp (hJ z hz).2.1).2.1,(hJ z hz).2.2.1.symm⟩)]
  have hsubset (C : Finset ℕ) : selectedRows J C ⊆ rows a Y δ C :=
    selectedRows_subset J (fun z hz => ⟨(hJ z hz).1,(hJ z hz).2.1,(hJ z hz).2.2.2⟩) C
  have hlam₂C (C : Finset ℕ) (r : ℕ) (hr : r ∈ V) :
      ‖selectedLambda (primes a Y) C lam₂ r‖ ≤ 1 := by
    unfold selectedLambda
    split_ifs
    · exact hlam₂ r hr
    · simp
  have h := average_norm_sq (primes a Y).powerset
    ⟨∅,mem_powerset.mpr (empty_subset _)⟩
    (fun C => B33HighPrimeSecondCauchy.source (primes a Y) (selectedRows J C)
      H a δ R A P V M Φ (quotient δ) s lam₁ (selectedLambda (primes a Y) C lam₂)) _
    (fun C hC => B33HighPrimeColoredSourceBound.source_squared_bound ha hY hδ hR H hH
      C (selectedRows J C) (hsubset C) A P T hA hP V hV Φ M hM s hs lam₁
      (selectedLambda (primes a Y) C lam₂) hlam₁ (hlam₂C C))
  simpa only [card_powerset] using h

end
end B33HighPrimeColorSource

end

section

namespace B33HighPrimeReciprocity

noncomputable section

def e (t : ℝ) : ℂ := Complex.exp (((2*Real.pi*t:ℝ):ℂ)*Complex.I)

theorem e_add (x y : ℝ) : e (x+y)=e x*e y := by
  unfold e
  rw [show (((2*Real.pi*(x+y):ℝ):ℂ)*Complex.I)=
      (((2*Real.pi*x:ℝ):ℂ)*Complex.I)+(((2*Real.pi*y:ℝ):ℂ)*Complex.I) by push_cast; ring]
  exact Complex.exp_add _ _

theorem e_int (j : ℤ) : e (j:ℝ)=1 := by
  have hh := Complex.exp_int_mul_two_pi_mul_I j
  convert hh using 1 <;> unfold e <;> push_cast <;> ring

theorem stdAddChar_eq_e {q : ℕ} [NeZero q] (z : ℤ) :
    ZMod.stdAddChar (z:ZMod q)=e ((z:ℝ)/(q:ℝ)) := by
  rw [ZMod.stdAddChar_coe]
  unfold e
  congr 1
  push_cast
  ring

theorem reciprocity_exp {q r c x y u v z k : ℤ}
    (hq : q ≠ 0) (hr : r ≠ 0) (hc : c ≠ 0) (hx : x ≠ 0)
    (hBc : IsCoprime (q*r) (x*c)) (hyc : IsCoprime y (x*c))
    (hu : q*r ∣ u*(x*c)-1) (hv : c ∣ v*(y*(q*r))-1)
    (hz : x*c ∣ z*(y*r)-1) (hk : x-y=q*k) (a h : ℤ) :
    e ((a:ℝ)*h*((u:ℝ)/(q*r)+(v:ℝ)/c))=
      e ((a:ℝ)*h/((q:ℝ)*r*x*c))*e ((a:ℝ)*h*z*k/((x:ℝ)*c)) := by
  obtain ⟨j,hj⟩ := B33DispersionReciprocity.reciprocity hq hr hc hx hBc hyc hu hv hz hk a h
  have he : (a:ℝ)*h*((u:ℝ)/(q*r)+(v:ℝ)/c)=
      (a:ℝ)*h/((q:ℝ)*r*x*c)+(a:ℝ)*h*z*k/((x:ℝ)*c)+(j:ℝ) := by
    exact_mod_cast hj
  rw [he]
  simp only [e_add,e_int,mul_one]

end
end B33HighPrimeReciprocity

end
