import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APGeomBase
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomFricke

/-! The first column in the integral Fricke parametrisation determines a
right translate. The two coordinates have different normalising factors. -/
noncomputable section
namespace TDAP.Geo
open Dwork.Tau.Mean.Geom
open scoped Classical

private theorem diag_aux {H : ℕ} {g : SLZ} (hc : (H:ℤ) ∣ g 1 0)
    (hd : (H:ℤ) ∣ g 1 1 - 1) : (H:ℤ) ∣ g 0 0 - 1 := by
  have he := g.det_coe
  rw [Matrix.det_fin_two] at he
  rw [show g 0 0 - 1 = g 0 1 * g 1 0 - g 0 0 * (g 1 1 - 1) by linear_combination he]
  exact dvd_sub (dvd_mul_of_dvd_right hc _) (dvd_mul_of_dvd_right hd _)

def level (P H : ℕ) : Subgroup SLZ where
  carrier := {g | g ∈ Γ (P*H) ∧ (H:ℤ) ∣ g 1 1 - 1}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    refine ⟨Subgroup.mul_mem _ hg.1 hh.1, ?_⟩
    have hc := mem_Γ.mp hg.1
    rw [Nat.cast_mul] at hc
    have hh' : (H:ℤ) ∣ g 1 0 := dvd_trans (dvd_mul_left _ _) hc
    change (H:ℤ) ∣ ((g : Matrix (Fin 2) (Fin 2) ℤ) *
      (h : Matrix (Fin 2) (Fin 2) ℤ)) 1 1 - 1
    rw [(Matrix.two_mul_expl _ _).2.2.2,
      show g 1 0 * h 0 1 + g 1 1 * h 1 1 - 1 =
        g 1 0 * h 0 1 + (g 1 1 * (h 1 1 - 1) + (g 1 1 - 1)) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hh' _)
      (dvd_add (dvd_mul_of_dvd_right hh.2 _) hg.2)
  inv_mem' {g} hg := by
    refine ⟨Subgroup.inv_mem _ hg.1, ?_⟩
    have hc := mem_Γ.mp hg.1
    rw [Nat.cast_mul] at hc
    change (H:ℤ) ∣ g⁻¹ 1 1 - 1
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
    exact diag_aux (dvd_trans (dvd_mul_left _ _) hc) hg.2

theorem mem_level {P H : ℕ} {g : SLZ} : g ∈ level P H ↔
    g ∈ Γ (P*H) ∧ (H:ℤ) ∣ g 1 1 - 1 := Iff.rfl

private def levelEquiv (P H : ℕ) :
    ↥(level P H) ≃ {g : Γ (P*H) // (H:ℤ) ∣ g.val 1 1 - 1} where
  toFun g := ⟨⟨g.val,g.property.1⟩,g.property.2⟩
  invFun g := ⟨g.val.val,g.val.property,g.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem level_tsum (P H : ℕ) (F : Point → ℂ) :
    (∑' γ : level P H, corr F F (realSL γ.val)) = left P H F := by
  let S : Set (Γ (P*H)) := {g | (H:ℤ) ∣ g.val 1 1 - 1}
  refine ((levelEquiv P H).tsum_eq (fun g => corr F F (realSL g.val.val))).trans ?_
  refine (tsum_subtype S (fun g => corr F F (realSL g.val))).trans ?_
  exact tsum_congr fun _ => by simp only [Set.indicator, Set.mem_ofPred_eq, S]

private theorem key_component {x y d : ℤ} (H : ℕ) (hd : d ≠ 0)
    (hx : d ∣ x) (hy : d ∣ y) :
    ((x/d:ℤ):ZMod H) = ((y/d:ℤ):ZMod H) ↔ d*H ∣ y-x := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub, ← mul_dvd_mul_iff_left hd,
    mul_sub, Int.mul_ediv_cancel' hx, Int.mul_ediv_cancel' hy]

variable {R s H : ℕ}

def key (s H : ℕ) (g : Γ R) : ZMod H × ZMod H :=
  (((g.val 0 0 / s:ℤ):ZMod H), ((g.val 1 0 / R:ℤ):ZMod H))

def cluster (s H : ℕ) (A : ZMod H → Prop) (z : ZMod H × ZMod H) :
    Set (Γ R) :=
  {g | (s:ℤ) ∣ g.val 0 0 ∧ A (g.val 0 0 : ZMod H) ∧ key s H g = z}

private theorem key_iff (hR : 0 < R) (hs : 0 < s) {g h : Γ R}
    (hg : (s:ℤ) ∣ g.val 0 0) (hh : (s:ℤ) ∣ h.val 0 0) :
    key s H g = key s H h ↔
      (s:ℤ)*H ∣ h.val 0 0 - g.val 0 0 ∧ (R:ℤ)*H ∣ h.val 1 0 - g.val 1 0 := by
  rw [key, key, Prod.mk.injEq, key_component H (by positivity) hg hh,
    key_component H (by positivity) (mem_Γ.mp g.property) (mem_Γ.mp h.property)]

variable {A : ZMod H → Prop} {z : ZMod H × ZMod H}

def liftLevel (δ : level (R*s) H) : Γ R :=
  ⟨δ.val,mem_Γ.mpr (by
    have h := mem_Γ.mp δ.property.1
    rw [Nat.cast_mul,Nat.cast_mul,mul_assoc] at h
    exact dvd_trans (dvd_mul_right _ _) h)⟩

theorem mem_cluster_mul (hR : 0 < R) (hs : 0 < s)
    {g : Γ R} (hg : g ∈ cluster s H A z) (δ : level (R*s) H) :
    g * liftLevel δ ∈ cluster s H A z := by
  have hδ := mem_Γ.mp δ.property.1
  rw [Nat.cast_mul,Nat.cast_mul] at hδ
  have hl : (H:ℤ) ∣ δ.val 0 0 - 1 :=
    diag_aux (dvd_trans (dvd_mul_left _ _) hδ) δ.property.2
  have hc : (s:ℤ)*H ∣ (g * liftLevel δ).val 0 0 - g.val 0 0 := by
    change (s:ℤ)*H ∣ ((g.val:Matrix (Fin 2) (Fin 2) ℤ) * (δ.val:Matrix (Fin 2) (Fin 2) ℤ)) 0 0 - _
    rw [(Matrix.two_mul_expl _ _).1,
      show g.val 0 0 * δ.val 0 0 + g.val 0 1 * δ.val 1 0 - g.val 0 0 =
        g.val 0 0 * (δ.val 0 0 - 1) + g.val 0 1 * δ.val 1 0 by ring]
    rw [mul_assoc] at hδ
    exact dvd_add (mul_dvd_mul hg.1 hl)
      (dvd_mul_of_dvd_right (dvd_trans (dvd_mul_left _ _) hδ) _)
  have ha : (R:ℤ)*H ∣ (g * liftLevel δ).val 1 0 - g.val 1 0 := by
    change (R:ℤ)*H ∣ ((g.val:Matrix (Fin 2) (Fin 2) ℤ) * (δ.val:Matrix (Fin 2) (Fin 2) ℤ)) 1 0 - _
    rw [(Matrix.two_mul_expl _ _).2.2.1,
      show g.val 1 0 * δ.val 0 0 + g.val 1 1 * δ.val 1 0 - g.val 1 0 =
        g.val 1 0 * (δ.val 0 0 - 1) + g.val 1 1 * δ.val 1 0 by ring]
    rw [mul_right_comm] at hδ
    exact dvd_add (mul_dvd_mul (mem_Γ.mp g.property) hl)
      (dvd_mul_of_dvd_right (dvd_trans (dvd_mul_right _ _) hδ) _)
  have hsc : (s:ℤ) ∣ (g * liftLevel δ).val 0 0 :=
    (dvd_sub_left hg.1).mp (dvd_trans (dvd_mul_right _ _) hc)
  have he := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ H).mpr
    (dvd_trans (dvd_mul_left _ _) hc)
  exact ⟨hsc, he ▸ hg.2.1, ((key_iff hR hs hg.1 hsc).mpr ⟨hc,ha⟩).symm.trans hg.2.2⟩

theorem inv_mul_mem_level (hR : 0 < R) (hs : 0 < s)
    {g h : Γ R} (hg : g ∈ cluster s H A z) (hh : h ∈ cluster s H A z) :
    g.val⁻¹ * h.val ∈ level (R*s) H := by
  obtain ⟨hc,ha⟩ := (key_iff hR hs hg.1 hh.1).mp (hg.2.2.trans hh.2.2.symm)
  have ht : (R:ℤ)*s*H ∣ (g.val⁻¹ * h.val) 1 0 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, (Matrix.two_mul_expl _ _).2.2.1,
      Matrix.SpecialLinearGroup.SL2_inv_expl]
    change (R:ℤ)*s*H ∣ -g.val 1 0 * h.val 0 0 + g.val 0 0 * h.val 1 0
    rw [show -g.val 1 0 * h.val 0 0 + g.val 0 0 * h.val 1 0 =
      g.val 0 0 * (h.val 1 0 - g.val 1 0) - g.val 1 0 * (h.val 0 0 - g.val 0 0) by ring]
    refine dvd_sub ?_ ?_
    · rw [mul_comm (R:ℤ),mul_assoc]
      exact mul_dvd_mul hg.1 ha
    · rw [mul_assoc]
      exact mul_dvd_mul (mem_Γ.mp g.property) hc
  refine mem_level.mpr ⟨mem_Γ.mpr (by simpa only [Nat.cast_mul] using ht), ?_⟩
  have htop : (H:ℤ) ∣ (g.val⁻¹ * h.val) 0 0 - 1 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, (Matrix.two_mul_expl _ _).1,
      Matrix.SpecialLinearGroup.SL2_inv_expl]
    change (H:ℤ) ∣ g.val 1 1 * h.val 0 0 + -g.val 0 1 * h.val 1 0 - 1
    have hd := g.val.det_coe
    rw [Matrix.det_fin_two] at hd
    rw [show g.val 1 1 * h.val 0 0 + -g.val 0 1 * h.val 1 0 - 1 =
      g.val 1 1 * (h.val 0 0 - g.val 0 0) - g.val 0 1 * (h.val 1 0 - g.val 1 0)
      by linear_combination hd]
    exact dvd_sub (dvd_mul_of_dvd_right (dvd_trans (dvd_mul_left _ _) hc) _)
      (dvd_mul_of_dvd_right (dvd_trans (dvd_mul_left _ _) ha) _)
  have hbot : (H:ℤ) ∣ (g.val⁻¹ * h.val)⁻¹ 1 0 := by
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
    exact dvd_neg.mpr (dvd_trans (dvd_mul_left _ _) ht)
  have hr := diag_aux hbot (by rw [Matrix.SpecialLinearGroup.SL2_inv_expl]; exact htop)
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl] at hr
  exact hr

def clusterEquiv (hR : 0 < R) (hs : 0 < s)
    {g : Γ R} (hg : g ∈ cluster s H A z) :
    ↥(level (R*s) H) ≃ ↥(cluster (R:=R) s H A z) where
  toFun δ := ⟨g * liftLevel δ,mem_cluster_mul hR hs hg δ⟩
  invFun h := ⟨g.val⁻¹ * h.val.val,inv_mul_mem_level hR hs hg h.property⟩
  left_inv δ := Subtype.ext (inv_mul_cancel_left g.val δ.val)
  right_inv h := Subtype.ext (Subtype.ext (mul_inv_cancel_left g.val h.val.val))

theorem cluster_conj (hR : 0 < R) (hs : 0 < s)
    {g : Γ R} (hg : g ∈ cluster s H A z) (δ : level (R*s) H) :
    ∃ h : Γ (R*s), (τ R * realSL g.val) * realSL δ.val =
      realSL h.val * (τ R * realSL g.val) := by
  let u := g * liftLevel δ
  let v := frickePerm R (u * g⁻¹)
  have hc : (s:ℤ) ∣ u.val 0 0 := (mem_cluster_mul hR hs hg δ).1
  have htop : (s:ℤ) ∣ (u * g⁻¹).val 0 1 := by
    change (s:ℤ) ∣ (u.val * g.val⁻¹) 0 1
    rw [Matrix.SpecialLinearGroup.coe_mul, (Matrix.two_mul_expl _ _).2.1,
      Matrix.SpecialLinearGroup.SL2_inv_expl]
    exact dvd_add (dvd_mul_of_dvd_left hc _) (dvd_mul_of_dvd_right hg.1 _)
  have hv : v.val 1 0 = -(R:ℤ) * (u * g⁻¹).val 0 1 := by
    unfold v frickePerm
    rw [dite_eq_left hR]
    rfl
  have hmem : v.val ∈ Γ (R*s) := by
    rw [mem_Γ,Nat.cast_mul,hv]
    exact mul_dvd_mul (dvd_neg.mpr (dvd_refl _)) htop
  refine ⟨⟨v.val,hmem⟩,?_⟩
  change _ = realSL (frickePerm R (u * g⁻¹)).val * (τ R * realSL g.val)
  rw [← mul_assoc (realSL _), ← τ_mul, mul_assoc (τ R) (realSL (u * g⁻¹).val), ← map_mul]
  rw [show (u * g⁻¹).val * g.val = g.val * δ.val from inv_mul_cancel_right u.val g.val,
    map_mul, mul_assoc]

end TDAP.Geo
