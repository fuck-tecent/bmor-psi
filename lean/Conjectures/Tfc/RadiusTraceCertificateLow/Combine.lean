import Conjectures.Tfc.RadiusTraceCertificateLow.Point
import Conjectures.Tfc.RadiusTraceCertificateLow.Domain
import Conjectures.Tfc.RadiusTraceCertificateLow.Integrable
import Conjectures.Tfc.RadiusTraceCertificateLow.Aggregation

noncomputable section
namespace LowMain
open LowFixed LowTree LowCaps LowDomain LowSum MeasureTheory

def entry (r : Row) : Entry :=
  ((rlo r,rhi r),(Q r.B,Q r.C),(r.u,r.v,r.w),(r.e,r.f,r.g))

def coeff (v : ℤ × ℤ × ℤ) : CertBox.V := (Q v.1,Q v.2.1,Q v.2.2)

def Holds (row : Entry) : Prop :=
  ∀ (R β μ b : ℝ) (x y κ : ℝ → ℝ),
    eligible R β μ → inside row R β → physical R β μ b x y κ →
    let z : CertBox.M := (coeff row.2.2.1,coeff row.2.2.2)
    let f := density z R β x y κ
    1/100 ≤ CertBox.Δ z (303/1000) 0 ∧
    IntegrableOn f (Set.Ioo (0:ℝ) 1) ∧
    (∫ t in Set.Ioo (0:ℝ) 1, f t) ≤ (887299559/1000000000)

set_option maxHeartbeats 1800000 in
theorem byrow (r : Row) (p : Caps) (xs : List Slice)
    (hr : ok r p = true) (hz : TfcLowTail.good (vec r))
    (ho : ordered 0 xs = true)
    (ht : total xs + (3045/1073741824:ℚ) ≤ 887299559/1000000000)
    (hvalid : xs.all (valid r) = true) (hg : xs.all (gate p) = true) : Holds (entry r) := by
  intro R β μ b x y κ he hin hp
  have hR : (rlo r:ℝ) < R := hin.1.1
  have hR' : R ≤ (rhi r:ℝ) := hin.1.2
  have hR0 : 0 < R := (Rat.cast_nonneg.mpr (range_R r).1).trans_lt hR
  have hRtop : R ≤ 43/50 := by
    have ht := (Rat.cast_le (K:=ℝ)).mpr (range_R r).2
    push_cast at ht
    exact hR'.trans ht
  obtain ⟨hM,hβu⟩ := mass R β μ he
  obtain ⟨hmu,hm4,_,hβ,hβ4⟩ := he
  have hi : IntegrableOn (density (vec r) R β x y κ) (Set.Ioo (0:ℝ) 1) := by
    obtain ⟨hb,_,_,mx,my,mk,h⟩ := hp
    exact TfcLowInt.integrable (vec r) R β μ b ell x y κ hz rfl hR0 hRtop hm4 hβ hβu hb mx my mk h
  have hd : 1/100 ≤ CertBox.Δ (vec r) (303/1000) 0 :=
    (by norm_num : (1:ℝ)/100 ≤ 20).trans hz.2.2.2.2.2.2
  refine ⟨hd,hi,aggregate xs (density (vec r) R β x y κ) ho ht hi ?_ ?_⟩
  · intro s hs
    exact point r p s hr (List.all_eq_true.mp hvalid s hs) (List.all_eq_true.mp hg s hs)
      R β μ b x y κ hR hR' hβ hin.2.1 hin.2.2 hmu hM hβ4 hp
  · intro t htt
    have h9 : 9/10 ≤ t := (by norm_num [eta] : (9:ℝ)/10 ≤ 1-(eta:ℝ)).trans htt.1.le
    obtain ⟨hx,hy,_,_,hx5,hy5,hk,hk'⟩ := hp.2.2.2.2.2.2 t
      ⟨(by norm_num : (0:ℝ) < 9/10).trans_le h9,htt.2⟩
    exact (le_abs_self _).trans (TfcLowTail.tail (vec r) R β μ b t (x t) (y t) (κ t) ell hz rfl
      hR0 hRtop hm4 hβ hβu hp.1 h9 htt.2 hx hy hx5 hy5 hk hk')
end LowMain
end
