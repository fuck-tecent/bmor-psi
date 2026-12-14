import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenHighTwist
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuSwitchGeometry
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenLowCharacters
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenHighPhysical
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenBoxDefs
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenHigh
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuSwitchLoss
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenBoxExpansion
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenBoxRate
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenPack

/-!
SPDX-License-Identifier: Apache-2.0

Modified from Goldbach-Proofs, WeakChenUnrestrictedComplementMass/ChenHighTwist.lean.
The innermost prime may be as small as the ambient scale to the power 0.15.
The square root estimate still absorbs every fixed power of the logarithm.
The character estimates are due to logtrusoul, Dyadic2kLitHighModulusGhClosure.
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/ff8607e35d06ec684a7780f05b7d294d93a72f90
-/
noncomputable section
namespace WuChen.Switch
open Finset Filter Goldbach.Dyadic2k.HighModulus Dyadic2k.P3star
open ChenBox (packet packet_csum)
open private ChenBox.packet_interval from Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenHighTwist
open private ChenBox.packet_inner from Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenHighTwist
open scoped Classical

private theorem packet_total {H N U X J : ℕ} {C : ℝ}
    (hH : 2 ≤ H) (hX : (H:ℝ)^(15/100:ℝ) ≤ X)
    (hUX : U*X ≤ 2*N) (hL : 2*C*(Real.log H)^(J+2) ≤ (H:ℝ)^(1/20:ℝ)) :
    (U:ℝ) * (C * Real.sqrt (X:ℝ) * (Real.log H)^2) ≤ (N:ℝ)/(Real.log H)^J := by
  have hh : 1 < (H:ℝ) := by exact_mod_cast (show 1 < H by omega)
  have hX' : 0 < (X:ℝ) := lt_of_lt_of_le (by positivity) hX
  have hs : 2*C*(Real.log H)^(J+2) ≤ Real.sqrt (X:ℝ) := by
    refine hL.trans (le_trans ?_ (Real.sqrt_le_sqrt hX))
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le hh.le (by norm_num)
  have hl : 0 < Real.log (H:ℝ) := Real.log_pos hh
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2 by norm_num)
  calc
    _ = (U:ℝ) * Real.sqrt (X:ℝ) * (2*C*(Real.log H)^(J+2)) := by rw [pow_add]; ring
    _ ≤ (U:ℝ) * Real.sqrt (X:ℝ) * Real.sqrt (X:ℝ) := by gcongr
    _ = (U:ℝ) * X := by rw [mul_assoc, Real.mul_self_sqrt hX'.le]
    _ ≤ (N:ℝ) * 2 := by rw [mul_comm (N:ℝ)]; exact_mod_cast hUX

/-- A packet with one large prime variable is a short sequence admissible for
the R4 small-character estimate. All ranges may move with the ambient scale. -/
theorem packet_short (hgrh : DirichletGRH) (u J : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (E : Finset ℕ) (D X N : ℕ),
      (∀ p ∈ E, 0 < p) → 2 ≤ D → X ≤ H →
      (H:ℝ)^(15/100:ℝ) ≤ X → E.card*X ≤ 2*N →
      R4ShortAt H N u 3 J (fun n => (packet E (primeInterval D X) n : ℂ)) := by
  obtain ⟨C,hC,h⟩ := ChenBox.packet_interval hgrh
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_ge_atTop 2, ht.eventually
      (abl_eventually_logPower_mul_le_rpow u (show (0:ℝ)<1 by norm_num)
        (show (0:ℝ)<1 by norm_num)),
    ht.eventually (abl_eventually_logPower_mul_le_rpow (J+2)
      (show 0 < 2*C by positivity) (show (0:ℝ)<1/20 by norm_num))]
    with H hH hqH hL
  rw [one_mul,Real.rpow_one] at hqH
  intro E D X N hE hD hX hx hUX q _ χ hχ hq b a x hb hb'
  have : NeZero b := ⟨hb.ne'⟩
  let χ' := χ.changeLevel (dvd_mul_right q b)
  have hχ' : χ' ≠ 1 := fun e =>
    hχ (DirichletCharacter.changeLevel_injective (dvd_mul_right q b)
      (e.trans (DirichletCharacter.changeLevel_one _).symm))
  have hd : ((q*b:ℕ):ℝ) ≤ (H:ℝ)^4 := by
    rw [Nat.cast_mul]
    calc
      _ ≤ (H:ℝ) * (H:ℝ)^3 := mul_le_mul (hq.trans hqH) hb' (by positivity) (by positivity)
      _ = _ := by ring
  rw [← sum_changeLevel_natCast]
  rw [packet_csum E _ _ (fun n => χ' (n : ZMod (q*b)))]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (packet_total hH hx hUX hL)
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun p hp => ?_
  rw [ChenBox.packet_inner χ' D X a x (hE p hp), norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (χ'.norm_le_one _)).trans ?_
  refine (h H hH _ χ' hχ' hd _ _ (hD.trans (le_max_left _ _))
    ((min_le_left _ _).trans hX)).trans ?_
  have hmin := min_le_left X (x/p)
  gcongr

end WuChen.Switch
end

/-!
SPDX-License-Identifier: Apache-2.0

Modified from the two-prime DuetLowPoint and the three-prime
WeakChenUnrestrictedComplementMass/ChenLowCharacters.lean in Goldbach-Proofs.
The separated intervals permit exact factorization of the character
sums for both sides. At most eight intervals cost sixteen log factors.
Character orthogonality is from
PortWangSieveS1BaseCountLowerPremise/SieveCharacters.lean.
-/
noncomputable section
namespace WuChen.Switch
open Finset Filter Goldbach.Dyadic2k.HighModulus Dyadic2k.P3star
open ChenBox (radius radius_pos cutoff level budget mods mem_mods divisor_envelope
  cutoff_le_level level_le polylog log_radius_top)
open private ChenBox.packet_interval from Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenHighTwist

namespace Box
variable {k L r : ℕ} (B : Box k L)

theorem residue_complex :
    (B.residue r : ℂ) = boxClassMass (L:ZMod r) {1} B.Q₂ B.Q₃ := by
  simp only [residue, boxClassMass, Finset.sum_singleton, one_mul,
    Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_one,
    Complex.ofReal_zero, ZMod.natCast_eq_natCast_iff']
  refine sum_congr rfl fun q _ => sum_congr rfl fun s _ => ?_
  simp only [eq_comm (a := (q*s) % r)]

theorem principal_complex (hc : L.Coprime r) :
    threeFactorTerm (L:ZMod r) {1} B.Q₂ B.Q₃ 1 =
      ∑ q ∈ B.Q₂, ∑ s ∈ B.Q₃, if (q*s).Coprime r then (1:ℂ) else 0 := by
  have ha := (ZMod.isUnit_iff_coprime L r).mpr hc
  have ha' : IsUnit (L:ZMod r)⁻¹ := by
    rw [← ha.unit_spec, ZMod.inv_coe_unit]
    exact Units.isUnit _
  rw [threeFactorTerm, MulChar.one_apply ha', one_mul]
  simp only [boxTwist, sum_singleton, Nat.cast_one, map_one, one_mul]
  rw [sum_mul]
  refine sum_congr rfl fun q _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun s _ => ?_
  have he : (1 : DirichletCharacter ℂ r) ((q*s:ℕ):ZMod r) =
      if (q*s).Coprime r then (1:ℂ) else 0 := by
    split_ifs with h
    · exact MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr h)
    · exact MulChar.map_nonunit _ ((ZMod.isUnit_iff_coprime _ _).not.mpr h)
  simpa only [Nat.cast_mul, map_mul] using he

theorem err_complex (hc : L.Coprime r) :
    (B.err r : ℂ) = boxClassMass (L:ZMod r) {1} B.Q₂ B.Q₃ -
      threeFactorTerm (L:ZMod r) {1} B.Q₂ B.Q₃ 1 / (r.totient:ℂ) := by
  rw [← B.residue_complex, B.principal_complex hc]
  simp only [err, hbKernel, sum_sub_distrib, residue, Complex.ofReal_sub]
  congr 1
  simp only [Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_inv,
    Complex.ofReal_natCast, Complex.ofReal_zero, Finset.sum_div]
  refine sum_congr rfl fun q _ => sum_congr rfl fun s _ => ?_
  split <;> simp

end Box

def SmallPoint : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ Real.log (radius k) → ∀ L : ℕ, ∀ B : Box k L,
    ∀ r : ℕ, 0 < r → r ≤ 2^k → L.Coprime r →
      |B.err r| ≤ C * radius k ^ (1/2:ℝ) * (Real.log (radius k))^16

theorem low_saving (h : SmallPoint) (J A : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, ∀ B : Box k L, ∀ w : ℕ → ℝ,
      (∀ r, |w r| ≤ (r.divisors.card:ℝ)^J) →
      |weightedError (mods (cutoff k) L) w B.err| ≤ budget k A := by
  obtain ⟨C,hC,hp⟩ := h
  obtain ⟨D,hD,hw⟩ := divisor_envelope J (show (0:ℝ) < 1/1000000 by norm_num)
  filter_upwards [polylog (show (49999/100000:ℝ) + 1/1000000 + 1/2 < 1 by norm_num)
    (mul_pos hD hC) 16 A, log_radius_top.eventually_ge_atTop 1] with k hs hk L B w hb
  let S := mods (cutoff k) L
  let H := radius k
  have hH : 0 < H := radius_pos k
  have ht := (cutoff_le_level k).trans (level_le k)
  have hcard : (S.card:ℝ) ≤ H ^ (49999/100000:ℝ) := by
    have h₀ : S ⊆ Ioc 0 (cutoff k) := fun _ hm => mem_Ioc.mpr (mem_mods.mp hm).1.1
    have hc := card_le_card h₀
    rw [Nat.card_Ioc, Nat.sub_zero] at hc
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))
  let T := D * H ^ (1/1000000:ℝ) * (C * H ^ (1/2:ℝ) * (Real.log H)^16)
  have hT : 0 ≤ T := by unfold T; positivity
  have hh (r : ℕ) (hr : r ∈ S) : |w r * B.err r| ≤ T := by
    obtain ⟨⟨⟨hr₀,hr₁⟩,_⟩,hcop⟩ := mem_mods.mp hr
    rw [abs_mul]
    exact mul_le_mul ((hb r).trans (hw k r hr₀ (hr₁.trans ht)))
      (hp k hk L B r hr₀ (hr₁.trans ht) hcop) (abs_nonneg _) (by positivity)
  unfold weightedError
  calc
    _ ≤ ∑ r ∈ S, |w r * B.err r| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ S, T := sum_le_sum hh
    _ = (S.card:ℝ) * T := by rw [sum_const, nsmul_eq_mul]
    _ ≤ H ^ (49999/100000:ℝ) * T := mul_le_mul_of_nonneg_right hcard hT
    _ = D * C * H ^ ((49999/100000:ℝ) + 1/1000000 + 1/2) * Real.log H ^ 16 := by
      rw [Real.rpow_add hH, Real.rpow_add hH]
      unfold T
      ring
    _ ≤ _ := hs


theorem Grid.twist {k n D X r : ℕ} {Q : Finset ℕ} (hg : Grid k n Q D X)
    (χ : DirichletCharacter ℂ r) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ d x : ℕ, 2 ≤ d → x ≤ 2^k → ‖boxTwist χ (primeInterval d x)‖ ≤
      M * Real.sqrt x) :
    ‖boxTwist χ Q‖ ≤ M^n * Real.sqrt X := by
  induction hg with
  | nil => simp [boxTwist]
  | @cons n E D X d x _ lo _ hi _ sep ih =>
    have he : boxTwist χ (mulSet E (primeInterval d x)) =
        boxTwist χ E * boxTwist χ (primeInterval d x) := by
      unfold boxTwist
      rw [sum_mulSet sep, sum_mul]
      exact sum_congr rfl fun e _ => by
        rw [mul_sum]
        exact sum_congr rfl fun p _ => by rw [Nat.cast_mul, map_mul]
    rw [he,norm_mul]
    refine (mul_le_mul ih (h d x lo hi) (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [Nat.cast_mul,Real.sqrt_mul (by positivity),pow_succ]
    ring

theorem small_point (hgrh : DirichletGRH) : SmallPoint := by
  obtain ⟨C,hC,h⟩ := ChenBox.packet_interval hgrh
  refine ⟨(max 1 C)^8, by positivity, ?_⟩
  intro k hk L B r hr ht hc
  let _ : NeZero r := ⟨hr.ne'⟩
  let H := radius k
  let M := max 1 C * (Real.log H)^2
  have hH : 0 < H := radius_pos k
  have h₁ : 1 ≤ H := ChenBox.radius_one k
  have h₂ : 2 ≤ (2:ℕ)^k := by
    have hz : k ≠ 0 := by rintro rfl; norm_num [radius] at hk
    exact Nat.one_lt_two_pow hz
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ hk)
  have hM' := zero_le_one.trans hM
  have htop : (r:ℝ) ≤ H^4 :=
    (Nat.cast_le.mpr ht).trans (le_self_pow₀ h₁ (by decide))
  have he {Q : Finset ℕ} {D X : ℕ} (hs : Shape k Q D X)
      (χ : DirichletCharacter ℂ r) (hn : χ ≠ 1) :
      ‖boxTwist χ Q‖ ≤ M^4 * Real.sqrt X := by
    obtain ⟨n,_,hn',hg⟩ := hs
    refine (hg.twist χ hM' ?_).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM hn') (by positivity))
    intro d x hd hx
    refine (h _ h₂ r χ hn htop d x hd hx).trans ?_
    calc
      _ ≤ max 1 C * Real.sqrt x * (Real.log H)^2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity)
      _ = _ := by unfold M; ring
  have hunit (χ : DirichletCharacter ℂ r) (_ : χ ≠ 1) : ‖boxTwist χ {1}‖ ≤ 1 := by
    simp [boxTwist]
  have hu := norm_boxClassMass_sub_principal_le ((ZMod.isUnit_iff_coprime _ _).mpr hc)
    {1} B.Q₂ B.Q₃ zero_le_one (by positivity : 0 ≤ M^4 * Real.sqrt B.X₂)
    (by positivity : 0 ≤ M^4 * Real.sqrt B.X₃) hunit (he B.shape₂) (he B.shape₃)
  rw [← Real.norm_eq_abs, ← Complex.norm_real, B.err_complex hc]
  refine hu.trans ?_
  calc
    _ = M^8 * (Real.sqrt B.X₂ * Real.sqrt B.X₃) := by ring
    _ ≤ M^8 * H^(1/2:ℝ) := mul_le_mul_of_nonneg_left B.sqrt_volume (by positivity)
    _ = _ := by unfold M H; ring

end WuChen.Switch
end

/-!
SPDX-License-Identifier: Apache-2.0

Modified from Goldbach-Proofs, DuetHighPhysical and
WeakChenUnrestrictedComplementMass/ChenHighPhysical.lean.
For disjoint prime intervals the coefficient is a zero-one function.
Peeling the last prime gives the short-sequence estimate on either side.
The final rectangle change uses logtrusoul, Dyadic2kLitHighModulusGhClosure,
Part011, and nnzphy, PortWangSieveS1BaseCountLowerPremise/ArithmeticSums.lean.
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/c6a5a42cd0b842eec733443a0beacaa839792dba/lean/Conjectures/Goldbach/
-/
noncomputable section
namespace WuChen.Switch
open Finset Filter Goldbach.Dyadic2k.HighModulus Dyadic2k.P3star
open ChenBox (packet packet_witness radius_one)
open scoped Classical

structure Side (k : ℕ) where
  D : ℕ
  X : ℕ
  lo : 2 ≤ D
  ord : D ≤ X
  hi : X ≤ 2^k
  span : X ≤ 2*D
  size : ((2^k:ℕ):ℝ)^(333/1000:ℝ) ≤ D
  values : Finset ℕ
  shape : Shape k values D X

private theorem packet_join {d x : ℕ} {E : Finset ℕ}
    (sep : ∀ e ∈ E, ∀ p ∈ primeInterval d x, ¬ p ∣ e) :
    packet {1} (mulSet E (primeInterval d x)) = packet E (primeInterval d x) := by
  funext n
  simp only [packet,sum_singleton,one_mul,sum_mulSet sep]

theorem shape_short (hgrh : DirichletGRH) (u J : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ (Q : Finset ℕ) (D X : ℕ), Shape k Q D X → X ≤ 2*D →
      R4ShortAt (2^k) D u 3 J (fun n => (packet {1} Q n : ℂ)) := by
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [ht.eventually (packet_short hgrh u J)] with k hk
  intro Q D X hs span
  obtain ⟨n,hn,_,hg⟩ := hs
  cases hg with
  | nil => omega
  | @cons n E D X d x prev lo ord hi size sep =>
    rw [packet_join sep]
    exact hk E d x _ (fun _ h => (prev.mem h).1) lo hi (size.trans (Nat.cast_le.mpr ord))
      ((Nat.mul_le_mul_right x prev.card_le).trans span)

namespace Side
variable {k : ℕ} (S : Side k)

def coeff : ArithmeticFunction ℝ := ⟨packet {1} S.values, by
  by_contra hz
  obtain ⟨p,hp,q,hq,h⟩ := packet_witness hz
  rw [mem_singleton.mp hp,one_mul] at h
  exact (Nat.zero_lt_of_lt (S.shape.mem hq).1).ne' h⟩

theorem mem_of_ne {n : ℕ} (hn : S.coeff n ≠ 0) : n ∈ S.values := by
  obtain ⟨p,hp,q,hq,h⟩ := packet_witness (show packet {1} S.values n ≠ 0 from hn)
  rw [mem_singleton.mp hp,one_mul] at h
  exact h ▸ hq

theorem interval {q : ℕ} (hq : q ∈ S.values) : q ∈ Ioc S.D (2*S.D) ∧ Odd q := by
  obtain ⟨hd,hx,hoq⟩ := S.shape.mem hq
  have hs := S.span
  exact ⟨mem_Ioc.mpr ⟨hd,by omega⟩,hoq⟩

theorem support (n : ℕ) (hn : S.coeff n ≠ 0) : n ∈ Ioc S.D (2*S.D) :=
  (S.interval (S.mem_of_ne hn)).1

theorem bound (n : ℕ) : |S.coeff n| ≤ 2 := by
  have he : S.coeff n = if n ∈ S.values then (1:ℝ) else 0 := by
    change packet {1} S.values n = _
    simp only [packet,sum_singleton,one_mul]
    exact Finset.sum_ite_eq' S.values n (fun _ => (1:ℝ))
  rw [he]
  split <;> norm_num

theorem rough (hz : (ablRoughPrimeBound ((2^k:ℕ):ℝ):ℝ) ≤ ((2^k:ℕ):ℝ)^(9/100:ℝ))
    (n : ℕ) (hn : S.coeff n ≠ 0) (p : ℕ) (hp : p ∈ r3Primes (2^k)) : ¬p ∣ n := by
  obtain ⟨hp₀,hpp⟩ := Nat.mem_primesLE.mp hp
  have h : ((2^k:ℕ):ℝ)^(9/100:ℝ) ≤ ((2^k:ℕ):ℝ)^(15/100:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (radius_one k) (by norm_num)
  exact fun hd => (S.shape.rough (S.mem_of_ne hn) hpp hd).not_ge
    ((Nat.cast_le.mpr hp₀).trans (hz.trans h))

theorem rect (T : Side k) (L r : ℕ) :
    r4Rect L S.D T.D S.coeff T.coeff r =
      ∑ q ∈ S.values, ∑ s ∈ T.values, hbKernel L r (q*s) := by
  refine (ChenBox.Box.packet_rect (L := L) (M := S.D) (N := T.D)
    {1} S.values {1} T.values r ?_ ?_).trans ?_
  · intro p hp q hq
    rw [mem_singleton.mp hp,one_mul]
    exact S.interval hq
  · intro p hp q hq
    rw [mem_singleton.mp hp,one_mul]
    exact T.interval hq
  · simp only [sum_singleton,one_mul]

end Side

namespace Box
variable {k L : ℕ} (B : Box k L)

def second : Side k := ⟨B.D₂,B.X₂,B.lo₂,B.ord₂,B.hi₂,B.span₂,B.size₂,B.Q₂,B.shape₂⟩
def third : Side k := ⟨B.D₃,B.X₃,B.lo₃,B.ord₃,B.hi₃,B.span₃,B.size₃,B.Q₃,B.shape₃⟩
def minor := if B.D₂ ≤ B.D₃ then B.second else B.third
def major := if B.D₂ ≤ B.D₃ then B.third else B.second

theorem minor_eq : B.minor.D = min B.D₂ B.D₃ := by
  unfold minor
  split
  · next h => exact (min_eq_left h).symm
  · next h => exact (min_eq_right (le_of_not_ge h)).symm

theorem major_eq : B.major.D = max B.D₂ B.D₃ := by
  unfold major
  split
  · next h => exact (max_eq_right h).symm
  · next h => exact (max_eq_left (le_of_not_ge h)).symm

theorem cap : B.major.X*B.minor.X < L := by
  unfold minor major
  split
  · exact (mul_comm _ _).trans_lt B.inside
  · exact B.inside

theorem sides_inside (n m : ℕ) (hn : B.minor.coeff n ≠ 0) (hm : B.major.coeff m ≠ 0) :
    m*n < L := by
  have h₁ := (B.major.shape.mem (B.major.mem_of_ne hm)).2.1
  have h₂ := (B.minor.shape.mem (B.minor.mem_of_ne hn)).2.1
  exact (Nat.mul_le_mul h₁ h₂).trans_lt B.cap

theorem rect_eq (r : ℕ) :
    r4Rect L B.major.D B.minor.D B.major.coeff B.minor.coeff r = B.err r := by
  rw [B.major.rect]
  unfold major minor
  split
  · rw [sum_comm]
    exact sum_congr rfl fun q _ => sum_congr rfl fun s _ => by rw [mul_comm s]
  · rfl

theorem sizes_product : B.major.D * B.minor.D = B.D₂*B.D₃ := by
  rw [B.major_eq,B.minor_eq,max_mul_min]

theorem sizes_cap : B.major.D * B.minor.D ≤ 2^k :=
  (Nat.mul_le_mul B.major.ord B.minor.ord).trans (B.cap.le.trans B.upper)

theorem physical : ∀ᶠ k : ℕ in atTop, ∀ L, ∀ B : Box k L,
    R4Physical (2^k) 6 B.major.D B.minor.D B.major.coeff B.minor.coeff := by
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hp := (tendsto_natCast_atTop_atTop (R := ℝ)).comp ht
  have hl := Real.tendsto_log_atTop.comp hp
  filter_upwards [eventually_gt_atTop 0, ht.eventually ChenBox.Box.rough_cut,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 333/1000) |>.comp hp).eventually_ge_atTop 4,
    hl.eventually_ge_atTop 2] with k hk hz hs hlo
  intro L B
  have hlog : 2 ≤ Real.log ((2^k:ℕ):ℝ) := hlo
  have hn : 4 ≤ B.minor.D := by exact_mod_cast hs.trans B.minor.size
  have ho : B.minor.D ≤ B.major.D := by
    rw [B.minor_eq,B.major_eq]
    exact (min_le_left _ _).trans (le_max_left _ _)
  have hlower := B.thick
  have hm : ((B.major.D:ℝ)*B.minor.D) = (B.D₂:ℝ)*B.D₃ := by
    exact_mod_cast B.sizes_product
  have he := B.nu_bounds hk
  rw [B.nu_eq,← B.minor_eq] at he
  have hh := B.short_le
  rw [← B.minor_eq] at hh
  refine ⟨hn,ho,?_,B.sizes_cap,he,hh,B.major.support,B.minor.support,
    fun n m h h' => (B.sides_inside n m h h').trans_le B.upper,B.minor.rough hz,
    ChenBox.packet_weight hlog (by decide) B.major.support B.major.bound,
    ChenBox.packet_weight hlog (by decide) B.minor.support B.minor.bound⟩
  rw [mul_assoc 4,hm,← mul_assoc]
  exact hlower

theorem short_at (hgrh : DirichletGRH) (u J : ℕ) : ∀ᶠ k : ℕ in atTop,
    ∀ L, ∀ B : Box k L, R4ShortAt (2^k) B.minor.D u 3 J (fun n => (B.minor.coeff n : ℂ)) := by
  filter_upwards [shape_short hgrh u J] with k hk L B
  exact hk _ _ _ B.minor.shape B.minor.span

theorem centered_eq (h₂ : 2 ∈ r3Primes (2^k))
    (hp : R4Physical (2^k) 6 B.major.D B.minor.D B.major.coeff B.minor.coeff) (r : ℕ) :
    hbCentered L r (B.major.coeff * B.minor.coeff) = B.err r := by
  have hM : 4*B.major.D ≤ 2^k :=
    (Nat.mul_le_mul_right _ hp.short).trans ((Nat.mul_comm _ _).trans_le hp.upper)
  have hN : 4*B.minor.D ≤ 2^k := (Nat.mul_le_mul_left _ hp.order).trans hM
  have hlo := B.lower
  have ho : ∀ n, B.minor.coeff n ≠ 0 → Odd n := fun n hn =>
    Nat.not_even_iff_odd.mp fun he => hp.rough n hn 2 h₂ (even_iff_two_dvd.mp he)
  exact (r4_rect_eq (by omega : 2*B.major.D ≤ L) (by omega : 2*B.minor.D ≤ L)
    hp.right hp.left ho B.sides_inside r).trans (B.rect_eq r)

end Box
end WuChen.Switch
end

/-!
SPDX-License-Identifier: Apache-2.0

Modified from Goldbach-Proofs, RefinedChenCount17693/DuetBoxDefs,
DuetHighEnergy, DuetHighMove and DuetHigh. We now use the product rectangle
and the short character sums for up to four factors per side.

The dyadic factorization follows qswsw, WeakChenLi2026S1SieveLower,
Distribution/Shape.lean, and the spectral input is from that project.
The trimming and rectangle identities are due to nnzphy and the
trilinear collection argument is due to qswsw.
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/c46408e8cfc7ba278353f68faebb1587bc62b920
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/0d0371e439050f24097516f98ce9fdf93aacec4d
-/
noncomputable section
namespace WuChen.Switch
open Finset Filter Goldbach.Dyadic2k.HighModulus WangS1
open ChenBox (FixedSplit565)

def High (J A : ℕ) : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, ∀ B : Box k L, ∀ w : ℕ → ℝ,
    FixedSplit565 J k B.ν w →
    |weightedError ((highModuliAbove565 (49999/100000) k).filter
      (fun r => Nat.Coprime L r)) w B.err| ≤
      ((2^k:ℕ):ℝ) / (Real.log ((2^k:ℕ):ℝ))^A

end WuChen.Switch
end

noncomputable section
namespace WuChen.Switch.Box
open Finset Filter Goldbach.Dyadic2k.HighModulus
open scoped Classical
variable {k L : ℕ} (B : Box k L)

theorem short_energy (hl : 2 ≤ Real.log ((2^k:ℕ):ℝ)) (d r : ℕ) :
    ∑ n ∈ Ioc B.minor.D (2*B.minor.D),
      ‖hbMasked r (hbMasked d (fun n => (B.minor.coeff n : ℂ))) n‖^2 ≤
      (B.minor.D:ℝ) * Real.log ((2^k:ℕ):ℝ)^527 := by
  calc
    _ ≤ ∑ _n ∈ Ioc B.minor.D (2*B.minor.D), (2:ℝ)^2 := by
      refine sum_le_sum fun n _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
      have h := B.minor.bound n
      unfold hbMasked
      split_ifs <;> simp [h]
    _ = (B.minor.D:ℝ)*2^2 := by
      rw [sum_const,Nat.card_Ioc,show 2*B.minor.D-B.minor.D=B.minor.D by omega,nsmul_eq_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (pow_le_pow_left₀ (by norm_num) hl 2).trans
        (pow_le_pow_right₀ (by linarith) (by decide))

theorem bdh (h : DirichletGRH) (K J A : ℕ) (hK : 0 < K) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k : ℕ in atTop, ∀ L, ∀ B : Box k L, ∀ d : ℕ, 0 < d → d ≤ 2^k →
      R4BDHAt (2^k) B.minor.D K J A η (hbMasked d (fun n => (B.minor.coeff n : ℂ))) := by
  let T := r4BdhCut J A
  have hp : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hp
  have hlog := Real.tendsto_log_atTop.comp ht
  filter_upwards [physical, short_at h T T, hlog.eventually_ge_atTop 2,
    hlog.eventually_ge_atTop (3 * (K : ℝ)),
    hlog.eventually_ge_atTop (2 * ((K : ℝ)^2 + 4 * (1 + (2 * Real.pi)^2))),
    ht.eventually ((tendsto_rpow_atTop hη).eventually_ge_atTop (K:ℝ)),
    ht.eventually (abl_eventually_logPower_mul_le_rpow T (C := 1) (by norm_num) hη)]
    with k hphys hsw hl hk hc hk' ht'
  intro L B d hd hd'
  have hp := hphys L B
  have hn : 0 < B.minor.D := lt_of_lt_of_le (by decide) hp.short
  have hn' : B.minor.D ≤ 2^k :=
    (Nat.le_mul_of_pos_left _ (hn.trans_le hp.order)).trans hp.upper
  exact (ChenBox.Box.bdh_mask (hsw L B) hd hd').bdh hn hn' hK (B.short_energy hl d)
    hl hk hc hk' (by rw [one_mul] at ht'; exact ht')


end WuChen.Switch.Box
end

noncomputable section
namespace WuChen.Switch
open FIGold WangS1 Finset Filter Goldbach.Dyadic2k.HighModulus
open ChenBox (budget moving radius)
open scoped Classical
open private FIGold.trim_mask from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.MotionEstimates
open private FIGold.Rect.form_eq from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.ArithmeticSums
open private FIGold.Rect.mask_weight from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.ArithmeticSums
open private FIGold.Rect.mask_units from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.ArithmeticSums
open private WangS1.collect from Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Distribution.Progressions

private theorem short_ready (h : DirichletGRH) (J a : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ L, ∀ B : Box k L, shortBudget J a (2^k) B.minor.D B.minor.coeff := by
  filter_upwards [Box.bdh h 8 (2*J+2) (r4ZeroBudget J a) (by decide)
    (by norm_num : (0:ℝ)<1/1000000)] with k hk
  intro L B d hd hd'
  rw [FIGold.trim_mask]
  exact hk L B d hd hd'

theorem blocks (hgrh : DirichletGRH) (h : AdaptedBound565 goodCost) (J a : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ L, ∀ B : Box k L,
      BlockTest565 J k L B.ν (B.major.coeff * B.minor.coeff) (budget k a/2) := by
  have h' := adjusted_sum565 h adjusted_bad565 adjusted_mix565 adjusted_pp565
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [moving h' J 6 (a+4), WangS1.collect J a, Box.physical,
    short_ready hgrh J (r4CostPow J+2*(a+4+1)+2+1),
    ht.eventually r4_two_mem] with k hw hc hp hs h₂
  intro L B
  rw [B.nu_eq,← B.minor_eq]
  apply hc
  intro Q D R hscale hR γ ell hγ he hbox
  have hphys := hp L B
  have hi : Inside L B.major.coeff B.minor.coeff := B.sides_inside
  rw [FIGold.Rect.form_eq B.lower h₂ hphys hi Q D R γ ell]
  exact hw L B.even B.lower B.upper _ _ _ _ hphys hi (hs L B) Q D R hscale hR γ _
    hγ (FIGold.Rect.mask_weight L he) (FIGold.Rect.mask_units L ell) (hbox L)

theorem Box.weighted_centered {k L : ℕ} (B : Box k L)
    (h₂ : 2 ∈ r3Primes (2^k))
    (hp : R4Physical (2^k) 6 B.major.D B.minor.D B.major.coeff B.minor.coeff)
    (T : Finset ℕ) (w : ℕ → ℝ) :
    weightedError (T.filter (fun r => Nat.Coprime L r)) w B.err =
      weightedError T w (fun r => apCentered L r (B.major.coeff * B.minor.coeff)) := by
  unfold weightedError
  rw [sum_filter]
  refine sum_congr rfl fun r _ => ?_
  by_cases hc : Nat.Coprime L r
  · rw [ite_eq_left hc, ← B.centered_eq h₂ hp]
    simp only [hbCentered,apCentered,apKernel,ite_eq_left hc]
  · simp [apCentered,apKernel,hc]

theorem high_of_good (hgrh : DirichletGRH) (h : AdaptedBound565 goodCost) (J A : ℕ) :
    High J A := by
  let K := J+J+4
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [blocks hgrh h K (A+K+1), ChenBox.Box.split_budget K A, ht.eventually r4_two_mem,
    Box.physical, eventually_ge_atTop 200] with k hblock hb h₂ hp hk
  intro L B w hw
  rw [B.weighted_centered h₂ (hp L B)]
  have hl := Real.log_natCast_nonneg (2^k)
  have hc : 0 ≤ budget k (A+K+1)/2 := by unfold budget radius; positivity
  exact (hw.window hk hc (hblock L B)).trans hb

end WuChen.Switch
end

namespace WuChen.Switch
open Goldbach.Dyadic2k.HighModulus

theorem high (hgrh : DirichletGRH) (J A : ℕ) : High J A :=
  high_of_good hgrh
    (WangS1.Pay565.good (WeakChenS1.Geo.complete_of_single WeakChenS1.Geo.single_input)) J A

end WuChen.Switch

/-!
SPDX-License-Identifier: Apache-2.0

Modified from Goldbach-Proofs, RefinedChenCount17693/DuetLowExpansion,
DuetBoxSplit and WeakChenUnrestrictedComplementMass/ChenBoxExpansion,
ChenBoxClosure, ChenLowBase. The two Rosser levels now apply to products
of separated prime intervals, with forty powers of the logarithm saved.
Original divisor expansion from PortWangSieveS1BaseCountLowerPremise/UpperWeights.
The factorization is adapted from
WeakChenLi2026S1SieveLower/Distribution/Split and
PortWangSieveS7ThirdBandSingleMarkUpper/Marked.
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/c6a5a42cd0b842eec733443a0beacaa839792dba/lean/Conjectures/Goldbach
-/
noncomputable section
namespace WuChen.Switch
open Finset Filter WangSieve Goldbach.Dyadic2k.HighModulus
open Dyadic2k.RI hiding DirichletGRH middle
open ChenBox (mods level cutoff tailMods budget radius radius_pos log_radius_top odd_mass_mods
  divisor_sum_mods split_error)
open scoped Classical

theorem triple_budget :
    ∀ᶠ k : ℕ in atTop, budget k 41 + budget k 41 + budget k 41 ≤ budget k 40 := by
  filter_upwards [log_radius_top.eventually_ge_atTop 3] with k h
  have hl : 0 < Real.log (radius k) := by linarith
  have hx := radius_pos k
  unfold budget
  rw [show 41 = 40 + 1 by rfl, pow_succ]
  field_simp
  linarith

variable {k L : ℕ} {w : ArithmeticFunction ℝ}

namespace Box
variable (B : Box k L)

theorem product_le {t : ℕ × ℕ} (ht : t ∈ B.pool) : t.1*t.2 ≤ B.X₂*B.X₃ := by
  obtain ⟨h₂,h₃⟩ := mem_product.mp ht
  exact Nat.mul_le_mul (B.shape₂.mem h₂).2.1 (B.shape₃.mem h₃).2.1

def action (w : ArithmeticFunction ℝ) : ℝ :=
  ∑ t ∈ B.pool, divisorSum w (L - t.1*t.2)

theorem hits_le (hp : ∀ m : ℕ, (L:ℝ)^(19/100:ℝ) < (m:ℝ) →
    (if m.Prime then (1:ℝ) else 0) ≤ divisorSum w m) :
    (B.hits.card:ℝ) ≤ B.action w := by
  calc
    _ = ∑ t ∈ B.pool, if (L-t.1*t.2).Prime then (1:ℝ) else 0 := by
      rw [← sum_filter]
      simp [hits]
    _ ≤ _ := sum_le_sum fun t ht =>
      hp _ (B.gap.trans_le (Nat.cast_le.mpr (Nat.sub_le_sub_left (B.product_le ht) L)))

theorem action_residue (hs : Supported (level k) w)
    (hc : ∀ d, w d ≠ 0 → Nat.Coprime L d) :
    B.action w = ∑ r ∈ mods (level k) L, w r * B.residue r := by
  calc
    _ = ∑ t ∈ B.pool, ∑ r ∈ mods (level k) L,
        w r * (if t.1*t.2 % r = L % r then 1 else 0) :=
      sum_congr rfl fun _ ht => divisor_sum_mods hs hc ((B.product_le ht).trans_lt B.inside)
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro r _
      rw [← mul_sum, pool, sum_product]
      rfl

theorem expansion (hs : Supported (level k) w)
    (hc : ∀ d, w d ≠ 0 → Nat.Coprime L d) :
    B.action w = (B.pool.card:ℝ) * oddTotientMass (level k) w +
      (weightedError (mods (level k) L) w B.loss +
        (weightedError (mods (cutoff k) L) w B.err + weightedError (tailMods k L) w B.err)) := by
  rw [← split_error, B.action_residue hs hc, odd_mass_mods k hc]
  unfold weightedError
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro r _
  unfold loss
  ring

theorem upper_of_weight {σ : ℕ → ℝ} (hcut : budget k 41 + budget k 41 + budget k 41 ≤ budget k 40)
    (hs : Supported (level k) w) (hc : ∀ d, w d ≠ 0 → Nat.Coprime L d)
    (hp : ∀ m : ℕ, (L:ℝ)^(19/100:ℝ) < (m:ℝ) →
      (if m.Prime then (1:ℝ) else 0) ≤ divisorSum w m)
    (hm : oddTotientMass (level k) w ≤ B.rate * σ L / Real.log L)
    (he : |weightedError (mods (level k) L) w B.loss| ≤ budget k 41)
    (hl : |weightedError (mods (cutoff k) L) w B.err| ≤ budget k 41)
    (hh : |weightedError (tailMods k L) w B.err| ≤ budget k 41) :
    (B.hits.card:ℝ) ≤ B.rate * σ L * (B.pool.card:ℝ) / Real.log L + budget k 40 := by
  refine (B.hits_le hp).trans ?_
  rw [B.expansion hs hc]
  apply add_le_add
  · exact (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg B.pool.card)).trans_eq (by ring)
  · rw [← add_assoc]
    exact (add_le_add (add_le_add (abs_le.mp he).2 (abs_le.mp hl).2) (abs_le.mp hh).2).trans hcut

end Box

namespace Levels
open ChenBox.Switch (Tier z normal middle W Prepared obtain_prepared bound support coprime)

def Fits {k L : ℕ} (B : Box k L) (T : Tier) : Prop :=
  B.rate = T.c ∧ (B.belt → T.d ≤ 53495/100000)

def HighFor (T : Tier) (η : ℝ) : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, ∀ B : Box k L, Fits B T →
    ∀ s : ArithmeticFunction ℝ, Prepared T η k L s →
      |weightedError (tailMods k L) (W T η L s) B.err| ≤ budget k 41

theorem by_tier (hgrh : DirichletGRH) (T : Tier)
    (high : ∀ η : ℝ, 0 < η → HighFor T η) :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, ∀ B : Box k L, Fits B T →
      (B.hits.card:ℝ) ≤ B.rate * sing L * (B.pool.card:ℝ) / Real.log L + budget k 40 := by
  obtain ⟨η,hη,hη',hp⟩ := obtain_prepared T
  have hz : η ≤ z := hη'.le.trans (by norm_num [z])
  filter_upwards [eventually_on_block hp, high η hη, triple_budget,
    low_saving (small_point hgrh) 1 41, loss_saving 1 41,
    eventually_on_block (eventually_ge_atTop (1:ℕ))] with k hready hh ht hl he h1 L B hfit
  obtain ⟨s,hs⟩ := hready L B.lower k B.upper
  have hb := bound T hs.seed
  have hm := hs.mass
  rw [← hfit.1] at hm
  exact B.upper_of_weight (σ := sing) ht (support T B.upper hs.seed)
    (coprime T (h1 L B.lower) hz hs.seed) hs.upper hm (he L B _ hb)
    (hl L B _ hb) (hh L B hfit s hs)

theorem both_tiers (hgrh : DirichletGRH)
    (high : ∀ T : Tier, ∀ η : ℝ, 0 < η → HighFor T η) :
    Upper WangSieve.sing := by
  filter_upwards [by_tier hgrh normal (high normal), by_tier hgrh middle (high middle)]
    with k hn hm L B
  by_cases h : B.belt
  · exact hm L B ⟨by simp [Box.rate,h,middle],fun _ => by norm_num [middle]⟩
  · exact hn L B ⟨by simp [Box.rate,h,normal],fun hb => False.elim (h hb)⟩

open ChenMass.Pack (SwitchFrame raw_switch)
open WangS1.Split (block_half rough_cut block_cost liftSeed)

open ChenBox.Switch (d_pos)
variable {T : Tier} {η : ℝ} {s : ArithmeticFunction ℝ}

theorem frame (B : Box k L) (hf : Fits B T) (hL : 2 ≤ L) (h : Prepared T η k L s) :
    SwitchFrame z T.d B.ν k (ChenBox.Switch.D T L) (band η z L) := by
  have h1 : (1:ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hm : (L:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast B.upper
  have hle {x : ℝ} (hx : x ≤ 1) : (L:ℝ)^x ≤ L :=
    (Real.rpow_le_rpow_of_exponent_le h1 hx).trans_eq (Real.rpow_one _)
  refine ⟨by norm_num [z],(d_pos T).le,T.cap,fun ha hb => hf.2 ⟨ha,hb⟩,h.level₂,
    ?_,?_,fun _ hp => (band_mem.mp hp).1,?_,?_⟩
  · exact (Nat.floor_le (by positivity : 0 ≤ (L:ℝ)^T.d)).trans
      (Real.rpow_le_rpow (by positivity) hm (d_pos T).le)
  · exact (Nat.floor_le_of_le (hle (show T.d ≤ 1 by linarith [T.cap]))).trans B.upper
  · intro p hp
    exact (band_mem.mp hp).2.2.2.2.trans (Real.rpow_le_rpow (by positivity) hm
      (by norm_num [z]))
  intro p hp
  exact (Nat.cast_le (α := ℝ) |>.mp ((band_mem.mp hp).2.2.2.2.trans (hle
    (by norm_num [z])))).trans B.upper

theorem high_for (high : ∀ J : ℕ, High J 41) (T : Tier) (η : ℝ) (hη : 0 < η) :
    HighFor T η := by
  let R := ⌈1/(η/2)⌉₊
  obtain ⟨J,hJ,hcost⟩ := block_cost R
  have hη' := half_pos hη
  filter_upwards [hcost,rough_cut hη',eventually_ge_atTop ((R+2)*100000),
    eventually_on_block (eventually_ge_atTop (2:ℕ)),high J, eventually_gt_atTop 0]
    with k hc hr hk hd hh hk' L B hf s hs
  have hL := hd L B.lower
  have hp (p : ℕ) (hm : p ∈ band η z L) : ((2^k:ℕ) : ℝ)^(η/2) < p :=
    (block_half hL B.lower hη.le).trans_lt (band_mem.mp hm).2.2.2.1
  have hn := B.nu_bounds hk'
  refine hh L B _ (raw_switch (frame B hf hL hs) hn.1 hn.2 hk hη' (le_refl R)
    (fun p hm => (hp p hm).le) ?_ hJ hc s ?_ ?_)
  · intro p hm he
    exact (hr.trans_lt (hp p hm)).not_ge (Nat.cast_le.mpr (Nat.mem_primesLE.mp he).1)
  · intro n
    change ‖(s n:ℂ)‖ ≤ _
    simpa only [Complex.norm_real, Real.norm_eq_abs, pow_zero] using hs.seed.bounded n
  · intro n hn
    have he : n ≤ smallLevel L := by
      by_contra h
      have hz := hs.seed.support n (fun h' => h h'.2)
      exact hn (by simp [liftSeed,hz])
    exact (Nat.cast_le.mpr he).trans
      ((Nat.floor_le (by positivity : 0 ≤ (L:ℝ)^(1/100000:ℝ))).trans
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast B.upper) (by norm_num)))

end Levels

theorem upper (hgrh : DirichletGRH) : Upper WangSieve.sing :=
  Levels.both_tiers hgrh (Levels.high_for (fun J => high hgrh J 41))

end WuChen.Switch
end
