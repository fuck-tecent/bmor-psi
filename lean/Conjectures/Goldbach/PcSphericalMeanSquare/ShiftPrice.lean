import Conjectures.Goldbach.PcSphericalMeanSquare.Product4
import Conjectures.Goldbach.PcSphericalMeanSquare.Posterior
import Conjectures.Goldbach.PcSphericalMeanSquare.BasePointwiseSieveP41
import Conjectures.Goldbach.PcSphericalMeanSquare.Basic

namespace SphMS.SpherePC
noncomputable section
open Finset Function UniformPC PCSphere Real

theorem ss_one {z : ℤ} (hz : z ≠ 0) : 1 ≤ sing z := by
  rw [sing,ite_eq_right hz]
  exact Pc4.sing_one _

theorem ss_nn (z) : 0 ≤ sing z := by
  by_cases h : z = 0
  · simp [sing,h]
  · exact zero_le_one.trans (ss_one h)

theorem ss_pow (z) : sing z ^ 2 ≤ sing z ^ 4 := by
  by_cases h : z = 0
  · simp [sing,h]
  · exact pow_le_pow_right₀ (ss_one h) (by decide)

def Suitable (b d K B : ℕ) :=
  max b (2*K)+1 ≤ B ∨ (b.Prime ∧ d=2 ∧ b/100 ≤ K ∧ K ≤ b/50 ∧ 301 ≤ B)

def Prices (B : ℕ) (M : ℝ) :=
  ∀ {b K d h : ℕ}, 100 ≤ b → 1 ≤ K → (d=1 ∨ d=2) → 1 ≤ h →
    Suitable b d K B → ∀ (S : Finset (Fin h)) (D : ℤ) (U : Fin h → Finset ℤ),
    h ≤ 1000000*S.card →
    (∀ j ∈ S, (U j).card = K ∧ ∀ u ∈ U j, u ≠ 0 ∧ u.natAbs ≤ K) →
    (∀ j ∈ S, ∀ u ∈ U j, (D+(d:ℤ)*u*(b:ℤ)^j.val).natAbs ≤ 2*b^h) →
    (∑ j ∈ S, ∑ u ∈ U j, sing (D+(d:ℤ)*u*(b:ℤ)^j.val)^4) ≤ (K:ℝ)*h*M

theorem prices {B : ℕ} (hb : 2 ≤ B) : ∃ M : ℝ, 0 < M ∧ Prices B M := by
  obtain ⟨C,hc,bc⟩ := BW.avg 2 le_rfl (4*4) (by norm_num)
  obtain ⟨D,hd,bd⟩ := BW.avg B hb (4*4) (by norm_num)
  let v : ℝ := 1/1000000
  have hv : 0 < v := by norm_num [v]
  let M := 6*1*(D+C)/v
  have hm : 0 < M := by unfold M; positivity
  refine ⟨M,hm,?_⟩
  intro b K d h h1 hk he hn hass S a U hs hu hz
  have hs' : v*h ≤ (S.card:ℝ) := by
    have ht : (h:ℝ) ≤ 1000000*S.card := by exact_mod_cast hs
    unfold v
    linarith
  have hp := total (by norm_num : (0:ℝ)<4) hc hd (by norm_num : (0:ℝ)<1) hv bc bd
    (by omega : 2 ≤ b) hk he hn hass S a U hs'
    (fun j hj => ⟨by rw [(hu j hj).1,one_mul],(hu j hj).2⟩) hz
  have hp' : 0 < (S.card:ℝ) := lt_of_lt_of_le (by positivity) hs'
  rw [inv_mul_le_iff₀ hp'] at hp
  have hk' : 0 < (K:ℝ) := by exact_mod_cast hk
  have h2 : (K:ℝ)⁻¹ * (∑ j ∈ S, ∑ u ∈ U j, sing (a+(d:ℤ)*u*(b:ℤ)^j.val)^4) ≤
      S.card * M := by
    rw [mul_sum]
    refine le_trans (le_of_eq (sum_congr rfl ?_)) hp
    intro j hj
    rw [(hu j hj).1]
    norm_cast
  rw [inv_mul_le_iff₀ hk'] at h2
  rw [mul_assoc]
  exact h2.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by simpa using card_le_univ S)) hm.le) hk'.le)

namespace Cfg
variable {h : ℕ} (a : Cfg h) {S : Finset (Fin h)}
variable {σ : Fin h → ℤ}

def Shift (S : Finset (Fin h)) (F : Plan (Fin h) → ℤ) :=
  (∀ r ∈ grid a.mdl.plans, (F r).natAbs ≤ 2*a.b^h) ∧
  ∀ i ∈ S, ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ ∀ r u,
    F (update r i u) = F r + (a.d:ℤ) * (e * ((u:ℤ) - (r i:ℤ))) * (a.b:ℤ)^i.val

theorem T_step (σ : Fin h → ℤ) (r i u) :
    a.T σ (update r i u) = a.T σ r +
      (a.d:ℤ) * (σ i * ((u:ℤ) - (r i:ℤ))) * (a.b:ℤ)^i.val := by
  unfold T
  rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add univ
    (fun j => a.piece σ r j * (a.b:ℤ)^j.val) (mem_univ i)]
  have h1 : (∑ j ∈ univ.erase i, a.piece σ (update r i u) j * (a.b:ℤ)^j.val) =
      ∑ j ∈ univ.erase i, a.piece σ r j * (a.b:ℤ)^j.val :=
    sum_congr rfl fun j hj => by simp only [piece,update_of_ne (mem_erase.mp hj).1]
  rw [h1]
  simp only [piece,update_self,Nat.cast_mul,Nat.cast_add]
  ring

theorem target_shift (hs : ∀ i, σ i = 1 ∨ σ i = -1) (e : ℤ) :
    a.Shift a.J (a.N σ e) := by
  refine ⟨fun r hr => N_of_natAbs_le a.base hs (a.valid hr) a.caps,?_⟩
  intro i hi
  by_cases he : e = -1
  · refine ⟨σ i,hs i,fun r u => ?_⟩
    simp only [N,he,ite_true,a.T_step]
    ring
  · refine ⟨-σ i,by rcases hs i with h|h <;> simp [h],fun r u => ?_⟩
    simp only [N,ite_eq_right he,a.T_step]
    ring

def gap (A : Finset (Fin h)) (σ : Fin h → ℤ) (r s : Plan (Fin h)) :=
  a.T σ (patch A s r) - a.T σ r

theorem gap_zero {A : Finset (Fin h)} (hs : ∀ i, σ i = 1 ∨ σ i = -1)
    {r s} (hr : r ∈ grid a.mdl.plans) (hs' : s ∈ grid a.mdl.plans)
    (he : a.gap A σ r s = 0) (i) (hi : i ∈ A) : s i = r i := by
  have h1 : patch A s r = r := T_of_injective a.base hs
    (a.valid (patch_mem A hs' hr)) (a.valid hr) a.caps (sub_eq_zero.mp he)
  simpa only [patch,hi,ite_true] using congrFun h1 i

theorem gap_shift (A : Finset (Fin h)) (hs : ∀ i, σ i = 1 ∨ σ i = -1)
    {r} (hr : r ∈ grid a.mdl.plans) : a.Shift (A ∩ a.J) (a.gap A σ r) := by
  constructor
  · intro s hs'
    have hx : |a.T σ r| < (↑(a.b^h:ℕ):ℤ) := T_of_abs_lt a.base hs (a.valid hr) a.caps
    have hy : |a.T σ (patch A s r)| < (↑(a.b^h:ℕ):ℤ) :=
      T_of_abs_lt a.base hs (a.valid (patch_mem A hs' hr)) a.caps
    rw [abs_lt] at hx hy
    unfold gap
    omega
  · intro i hi
    have hi' := (mem_inter.mp hi).1
    refine ⟨σ i,hs i,fun s u => ?_⟩
    have e : patch A (update s i u) r = update (patch A s r) i u := by
      funext j
      by_cases hj : j = i
      · subst j; simp [patch,hi']
      · simp [patch,update_of_ne hj]
    rw [gap,gap,e,a.T_step,show patch A s r i = s i from ite_eq_left hi']
    ring

theorem shift_sum {F} (hf : a.Shift S F) {B : ℕ} {M : ℝ}
    (hc : Suitable a.b a.d a.K B) (hm : Prices B M) (hh : 1 ≤ h) (hs : h ≤ 1000000*S.card)
    {r} (hr : r ∈ grid a.mdl.plans) :
    (∑ i ∈ S, ∑ u ∈ (a.mdl.plans i).erase (r i), sing (F (update r i u))^4) ≤ (a.K:ℝ)*h*M := by
  classical
  let e := fun i => if hi : i ∈ S then (hf.2 i hi).choose else 1
  have he (i) (hi : i ∈ S) : (e i = 1 ∨ e i = -1) ∧ ∀ s u,
      F (update s i u) = F s + (a.d:ℤ) * (e i * ((u:ℤ) - (s i:ℤ))) * (a.b:ℤ)^i.val := by
    simp only [e,dite_eq_left hi]
    exact (hf.2 i hi).choose_spec
  let v := fun (i : Fin h) (u : ℕ) => e i * ((u:ℤ) - r i)
  let t := fun i => (a.mdl.plans i).erase (r i)
  let U := fun i => (t i).image (v i)
  have hinj (i) (hi : i ∈ S) : Set.InjOn (v i) ↑(t i) := by
    intro u _ w _ heq
    rcases (he i hi).1 with h|h <;> simp [v,h] at heq <;> omega
  have hu (i) (hi : i ∈ S) : (U i).card = a.K ∧ ∀ u ∈ U i, u ≠ 0 ∧ u.natAbs ≤ a.K := by
    constructor
    · unfold U
      rw [card_image_of_injOn (hinj i hi)]
      unfold t
      rw [card_erase_of_mem (mem.mp hr i)]
      simp [Model.plans,mdl]
    intro u hmem
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hmem
    obtain ⟨hne,hx⟩ := mem_erase.mp hx
    have h1 : x ≤ a.K := Nat.le_of_lt_succ (mem_range.mp hx)
    have h2 := a.valid hr i
    rcases (he i hi).1 with h|h <;> simp [v,h] <;> omega
  have hz (i) (hi : i ∈ S) (u) (hmem : u ∈ U i) :
      (F r + (a.d:ℤ)*u*(a.b:ℤ)^i.val).natAbs ≤ 2*a.b^h := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hmem
    unfold v
    rw [← (he i hi).2]
    exact hf.1 _ (upd hr (mem_erase.mp hx).2)
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (hm a.hb a.hk a.hd hh hc S (F r) U hs hu hz)
  intro i hi
  unfold U
  rw [sum_image (hinj i hi)]
  exact sum_congr rfl fun x _ => by rw [(he i hi).2]

end Cfg
end
end SphMS.SpherePC
