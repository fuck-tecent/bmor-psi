import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Bilinear.MarkSetup
import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.UpperHeight
import Conjectures.Goldbach.KcShiftThm111LargeShiftV2.Family
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.Trivial
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeII
namespace KcShift95
open scoped BigOperators
open Finset Filter Classical KcShiftP71
noncomputable section

def stdProd (k : ℕ) (B x : ℝ) (a : ℕ) : Prop :=
  ∃ f : Fin k → ℕ, (∀ i, (f i).Prime) ∧
    (∀ i : Fin k, (Real.log x)^((7:ℝ)^(i:ℕ)*B) < (f i:ℝ) ∧
      (f i:ℝ) ≤ (Real.log x)^(2*(7:ℝ)^(i:ℕ)*B)) ∧ a=∏ i,f i

def stdSet (k : ℕ) (B x : ℝ) : Finset ℕ :=
  @Finset.filter ℕ (stdProd k B x) (Classical.decPred _) (range (⌈(Real.log x)^(((7:ℝ)^k-1)*B/3)⌉₊+1))

lemma stdSet_eq {B x : ℝ} {k : ℕ} (hk : 1 ≤ k) (hB : 2 ≤ B) (hx : Real.exp 2 ≤ x) :
    stdSet k B x = Aset71 k (stdLam x B) := by
  have hP : ∀ i, KcShiftReg.markSet71R 1 k (stdLam x B) i = markSet71 k (stdLam x B) i := by
    intro i
    ext p
    simp only [KcShiftReg.markSet71R,markSet71,mem_filter,Int.natAbs_one]
    constructor
    · exact fun ⟨h1,h2,h3,h4,_⟩ => ⟨h1,h2,h3,h4⟩
    · exact fun ⟨h1,h2,h3,h4⟩ =>
        ⟨h1,h2,h3,h4,fun h => h2.ne_one (Nat.dvd_one.mp h)⟩
  have hA : KcShiftReg.Aset71R 1 k (KcT111.lam B x) = Aset71 k (stdLam x B) := by
    change KcShiftReg.Aset71R 1 k (stdLam x B) = _
    ext a
    simp only [KcShiftReg.Aset71R,Aset71,mem_filter,KcShiftReg.InA71R,InA71,hP]
  ext a
  rw [← hA,KcT111.mem_Aset_iff hk hB hx 1 (by norm_num) a]
  simp [stdSet,stdProd,KcT111.mult]

lemma stdLam_cost {B x : ℝ} {H k : ℕ} (hB : 0 ≤ B) (hx : 1 < x)
    (hxH : x ≤ (H:ℝ)) :
    (∑ i : Fin k, stdLam x B ((i:ℕ)+1)) ≤
      (B*∑ i : Fin k, (7:ℝ)^(i:ℕ))*Real.log (Real.log (H:ℝ)) := by
  have hh := Real.log_le_log (Real.log_pos hx) (Real.log_le_log (by linarith) hxH)
  rw [mul_sum,sum_mul]
  refine sum_le_sum fun i _ => ?_
  have h := mul_le_mul_of_nonneg_left hh (show 0 ≤ (7:ℝ)^(i:ℕ)*B by positivity)
  simpa [stdLam,mul_comm B] using h

lemma small_family_eventually (θ : ℝ) (hθ : θ < 1) (k : ℕ) :
    ∀ᶠ H : ℕ in atTop, 2*(k:ℝ)*Real.log (H:ℝ)^θ ≤ Real.log (H:ℝ)/4 := by
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop 1,
    (tendsto_rpow_atTop (sub_pos.mpr hθ)).comp hlog |>.eventually_ge_atTop (8*(k:ℝ))] with H hL hPow
  change 1 ≤ Real.log (H:ℝ) at hL
  change 8*(k:ℝ) ≤ Real.log (H:ℝ)^(1-θ) at hPow
  have hL0 : 0 < Real.log (H:ℝ) := by linarith
  have h := mul_le_mul_of_nonneg_right hPow (Real.rpow_nonneg hL0.le θ)
  rw [← Real.rpow_add hL0,sub_add_cancel,Real.rpow_one] at h
  linarith

theorem align_marks (H : ℕ) (N : ℤ) (hN : N ≠ 0) (k : ℕ) (lam : ℕ → ℝ) (B θ : ℝ)
    (hk : 1 ≤ k) (hH : 4 ≤ H) (hB : 2 ≤ B) (hθ : θ < 1/2) (h20 : Real.exp 20 ≤ Real.log (H:ℝ))
    (hFam : KcThm26.Family H k lam B θ) (hNlog : (N.natAbs:ℝ) < Real.log (H:ℝ))
    (hPow : ∀ p : ℕ, p.Prime → 2 < p → ¬ p ∣ H)
    (hsmall : 2*(k:ℝ)*Real.log (H:ℝ)^θ ≤ (Real.log (H:ℝ))/4) :
    let A := Aset71 k lam
    KcShiftTII.Aset (H:ℝ) N k lam = A ∧
    KcShiftTII.Aset (H:ℝ) N k lam = KcThm114.Aset H k lam ∧
    KcShiftTII.Vmass (H:ℝ) N k lam = Vmass71 k lam ∧
    KcShiftTII.Vmass (H:ℝ) N k lam = KcThm26.Vmass H k lam ∧
    (∀ a ∈ A, 1 ≤ a ∧ (a:ℝ) ≤ (H:ℝ)^((1:ℝ)/4) ∧ a.primeFactors.card=k) ∧
    KcSec10.Bil.Adm k lam := by
  obtain ⟨hadm,_,hV,hSm,_,_,hA',hV'⟩ := Bilinear.mark_setup H N hN k lam B θ hH hB hθ h20 hFam hNlog hPow hsmall
  let L := Real.log (H:ℝ)
  have hL : 1 < L := by unfold L; linarith [Real.add_one_le_exp (20:ℝ)]
  have hLpos : 0 < L := by linarith
  have hHH : 0 < (H:ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hB0 : 0 < B := by linarith
  have hf : KcShiftTII.Family (H:ℝ) k lam B θ := hFam
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hsum : ∑ i ∈ Icc 1 k, lam i ≤ (k:ℝ)*L^θ := by
    calc
      _ ≤ ∑ _i ∈ Icc 1 k,L^θ := sum_le_sum fun i hi =>
        (KcShiftTII.HA.lam_mono hf hB0 hL _ _ (mem_Icc.mp hi).1 (mem_Icc.mp hi).2 le_rfl).trans hFam.2.1
      _ = _ := by rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
  have hexp : ∀ t : ℝ, t ≤ (k:ℝ)*L^θ → Real.exp (2*t) ≤ 5*(H:ℝ) := by
    intro t ht
    have hexp' := Real.exp_le_exp.mpr (show 2*t ≤ L by linarith)
    change Real.exp (2*t) ≤ 5*(H:ℝ)
    unfold L at hexp'
    rw [Real.exp_log hHH] at hexp'
    linarith
  have h5 : Real.exp (2*lam k) ≤ 5*(H:ℝ) := hexp _ (hFam.2.1.trans (le_mul_of_one_le_left (by positivity) hk'))
  have hA := KcShiftP71.T2.Aset_eq (N:=N) hf hB0 hL hk h5 (hexp _ hsum)
  have hV := KcShiftP71.T2.Vmass_eq (N:=N) hf hB0 hL h5
  refine ⟨hA,hA',hV,hV',?_,hadm⟩
  intro a ha
  have ha' : a ∈ KcThm114.Aset H k lam := hA' ▸ (hA.symm ▸ ha)
  obtain ⟨hI,hIn⟩ := mem_filter.mp ha'
  exact ⟨(mem_Icc.mp hI).1,hSm a hIn,(mem_filter.mp ha).2.2.1⟩

end
end KcShift95
