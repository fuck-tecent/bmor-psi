import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.LowerDefs
import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.Base

/-! Disjoint sampling intervals around reduced fractions. -/

noncomputable section
namespace TFI
open Finset Filter
open scoped BigOperators

variable {K q J t u n : ℕ}

theorem arcJ_width (K q : ℕ) : 16*K^80 ∣ arcJ K q :=
  dvd_mul_of_dvd_left (dvd_mul_right _ _) _

theorem arcJ_q (K q : ℕ) : q ∣ arcJ K q :=
  dvd_mul_of_dvd_left (dvd_mul_left _ _) _

theorem arcJ_t (q : ℕ) (ht : t ∈ Ts K) : t ∣ arcJ K q :=
  dvd_mul_of_dvd_right (dvd_prod_of_mem (fun p => p) ht) _

theorem arcJ_large (hK : 0 < K) (hq : 0 < q) : 2*K^80 < arcJ K q := by
  have ht : 0 < ∏ t ∈ Ts K, t := prod_pos fun _ h => (mem_filter.mp h).2.pos
  have hj : 0 < arcJ K q := by unfold arcJ; positivity
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (show 2 < 16 by decide) (by positivity))
    (Nat.le_of_dvd hj (arcJ_width K q))

private theorem arc_lt (hK : 0 < K) (ht : t ∈ Ts K) (hd : t ∣ J)
    (hu : u ∈ Ico 1 t) (hn : n ∈ range (width K J)) :
    u * (J/t) + n < J := by
  have hpt := (mem_filter.mp ht).2.pos
  have h1 : t ≤ 16*K^80 := by
    have h2 := (mem_Icc.mp (mem_filter.mp ht).1).2
    have h3 : K^35 ≤ K^80 := Nat.pow_le_pow_right hK (by decide)
    omega
  have h2 := (mem_range.mp hn).trans_le (Nat.div_le_div_left h1 hpt)
  calc
    _ < u * (J/t) + J/t := Nat.add_lt_add_left h2 _
    _ = (u+1)*(J/t) := (Nat.succ_mul _ _).symm
    _ ≤ t*(J/t) := Nat.mul_le_mul_right _ (mem_Ico.mp hu).2
    _ = J := Nat.mul_div_cancel' hd

private theorem arc_quot (hK : 0 < K) (hJ : 0 < J) (ht : t ∈ Ts K) (hd : t ∣ J)
    {s : ℕ} (hs : s ∈ Ts K) (hn : n ∈ range (width K J)) :
    (u*(J/t)+n) * (t*s) / J = u*s := by
  have hst : t*s ≤ 16*K^80 := by
    have ht' := (mem_Icc.mp (mem_filter.mp ht).1).2
    have hs' := (mem_Icc.mp (mem_filter.mp hs).1).2
    calc
      _ ≤ (2*K^35)*(2*K^35) := Nat.mul_le_mul ht' hs'
      _ = 4*K^70 := by ring
      _ ≤ _ := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hK (by decide))
  have hn' : n * (t*s) < J := by
    calc
      _ ≤ n * (16*K^80) := Nat.mul_le_mul_left _ hst
      _ < (J/(16*K^80)) * (16*K^80) :=
        Nat.mul_lt_mul_of_pos_right (mem_range.mp hn) (by positivity)
      _ ≤ J := Nat.div_mul_le_self _ _
  have he : u*(J/t)*(t*s) = J*(u*s) := by
    calc
      _ = (J/t*t)*(u*s) := by ac_rfl
      _ = _ := by rw [Nat.div_mul_cancel hd]
  rw [add_mul,he,Nat.mul_add_div hJ,Nat.div_eq_of_lt hn',Nat.add_zero]

theorem arcPoint_inj (hK : 0 < K) (hJ : 0 < J) (htJ : ∀ t ∈ Ts K, t ∣ J) :
    Set.InjOn (arcPoint J) ↑(arcDom K J) := by
  rintro ⟨t,u,n⟩ hu ⟨s,v,m⟩ hv he
  obtain ⟨ht,hu,hn⟩ := (show t ∈ Ts K ∧ u ∈ Ico 1 t ∧ n ∈ range (width K J) by
    simpa only [mem_coe,arcDom,mem_sigma,mem_product] using hu)
  obtain ⟨hs,hv,hm⟩ := (show s ∈ Ts K ∧ v ∈ Ico 1 s ∧ m ∈ range (width K J) by
    simpa only [mem_coe,arcDom,mem_sigma,mem_product] using hv)
  have he' := congrArg ZMod.val he
  simp only [arcPoint,ZMod.val_natCast_of_lt (arc_lt hK ht (htJ t ht) hu hn),
    ZMod.val_natCast_of_lt (arc_lt hK hs (htJ s hs) hv hm)] at he'
  have hcross : u*s = v*t := by
    rw [← arc_quot hK hJ ht (htJ t ht) hs hn,← arc_quot hK hJ hs (htJ s hs) ht hm,
      he',mul_comm t s]
  have hpt := (mem_filter.mp ht).2
  have hps := (mem_filter.mp hs).2
  have hdiv : t ∣ u*s := hcross.symm ▸ dvd_mul_left t v
  have hnu : ¬t ∣ u := fun h => (Nat.not_le.mpr (mem_Ico.mp hu).2)
    (Nat.le_of_dvd (mem_Ico.mp hu).1 h)
  have hst := (hps.dvd_iff_eq hpt.ne_one).mp ((hpt.dvd_mul.mp hdiv).resolve_left hnu)
  subst s
  have huv := Nat.eq_of_mul_eq_mul_right hpt.pos hcross
  subst v
  have hnm := Nat.add_left_cancel he'
  subst m
  rfl

def arcD (K q J : ℕ) [NeZero J] : ℝ :=
  𝔼 α : ZMod J, if α ∈ arcSet K J then ‖F K q α‖ else 0

end TFI
