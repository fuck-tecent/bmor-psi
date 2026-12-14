import Conjectures.Tfc.Tf052.Prior45Ball
noncomputable section
namespace TF45
open MeasureTheory Real TfcTf000 TfcTf000.AlphaZero Filter Set Topology
open TfcTf000.HalfspacePolarization
variable {N : ℕ} {m t : ℝ} {e : Space N} {f w : Profile N}

theorem oneMoment (hn:1≤N) (hu:m<2) {h:Profile N}
    (hf:∃ S:Set (Space N), (∀ᵐ x ∂volume,x∈S) ∧ (∀ x∈S,0<f x) ∧
      ∀x∈S,∀ y∈S,‖x‖<‖y‖→f y<f x)
    (hrad:∃ F:ℝ→ℝ,∀ᵐ x ∂volume,f x=F ‖x‖)
    (h1:Integrable (fun x=>f x*h x)) (h2:Integrable (fun x=>f x^(m-1)*h x))
    (h3:(∫x,f x*h x)=0) (h4:(∫x,f x^(m-1)*h x)=0)
    (ho:∃ S:Set (Space N),(∀ᵐ x ∂volume,x∈S) ∧
      ∀ x∈S,∀ y∈S,‖x‖<‖y‖→h x<0→0<h y→False) : h =ᵐ[volume] 0 := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨S,hS,hp,hs⟩ := hf
  obtain ⟨T₀,hT₀,ht₀⟩ := ho
  obtain ⟨F,hF⟩:=hrad
  let T:=T₀ ∩ {x| f x=F ‖x‖}
  have hT: ∀ᵐ x, x∈T := hT₀.and hF
  have ht (x) (hx:x∈T) (y) (hy:y∈T) := ht₀ x hx.1 y hy.1
  by_contra he
  have P : ∃x∈S∩T,0<h x := by
    by_contra! ha
    have hh : (fun x=>f x*h x) ≤ᵐ[volume] 0 := by
      filter_upwards [hS,hT] with x hx hy
      exact mul_nonpos_of_nonneg_of_nonpos (hp x hx).le (ha x ⟨hx,hy⟩)
    have hz := (integral_eq_iff_of_ae_le h1 (integrable_zero _ _ _) hh).mp (by simpa using h3)
    apply he
    filter_upwards [hS,hz] with x hx hxx
    exact (mul_eq_zero.mp hxx).resolve_left (hp x hx).ne'
  have Q : ∃x∈S∩T,h x<0 := by
    by_contra! ha
    have hh : 0 ≤ᵐ[volume] (fun x=>f x*h x) := by
      filter_upwards [hS,hT] with x hx hy
      exact mul_nonneg (hp x hx).le (ha x ⟨hx,hy⟩)
    have hz := (integral_eq_zero_iff_of_nonneg_ae hh h1).mp h3
    apply he
    filter_upwards [hS,hz] with x hx hxx
    exact (mul_eq_zero.mp hxx).resolve_left (hp x hx).ne'
  let G (x:Space N):= f x^(m-2)
  let A := {a:ℝ | ∃x∈S∩T,0<h x ∧ a=G x}
  let c := sSup A
  obtain ⟨x₀,hx₀,h₀⟩:=P
  have hA : A.Nonempty := ⟨_,x₀,hx₀,h₀,rfl⟩
  have hd (x) (hx:x∈S) (y) (hy:y∈S) (hl:‖x‖<‖y‖) : G x<G y :=
    Real.rpow_lt_rpow_of_neg (hp y hy) (hs x hx y hy hl) (sub_neg.mpr hu)
  have H (y) (hy:y∈S∩T) (hny:h y<0) : G y ∈ upperBounds A := by
    rintro _ ⟨x,hx,hpx,rfl⟩
    have hneq : ‖x‖≠‖y‖ → G x ≤ G y := by
      intro hn
      exact (hd x hx.1 y hy.1 (lt_of_le_of_ne (le_of_not_gt
        (fun hxy => ht y hy.2 x hx.2 hxy hny hpx)) hn)).le
    by_cases hxy : ‖x‖ = ‖y‖
    · have H : f x=f y := (show f x=F ‖x‖ from hx.2.2).trans ((congrArg F hxy).trans (show f y=F ‖y‖ from hy.2.2).symm)
      exact le_of_eq (by unfold G;rw [H])
    exact hneq hxy
  obtain ⟨y₀,hy₀,hn₀⟩:=Q
  have hB : BddAbove A := ⟨_,H y₀ hy₀ hn₀⟩
  let D := fun x=>c*(f x*h x)-f x^(m-1)*h x
  have eq (x) (hx:x∈S) : D x=(c-G x)*(f x*h x) := by
    unfold D G
    rw [sub_mul,←mul_assoc (f x ^ (m-2)),←Real.rpow_add_one (hp x hx).ne',show m-2+1=m-1 by ring]
  have hD : 0 ≤ᵐ[volume] D := by
    filter_upwards [hS,hT] with x hx hy
    change 0 ≤ D x
    rw [eq x hx]
    rcases lt_trichotomy (h x) 0 with hl|hl|hl
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (csSup_le hA (H x ⟨hx,hy⟩ hl)))
        (mul_nonpos_of_nonneg_of_nonpos (hp x hx).le hl.le)
    · simp [hl]
    exact mul_nonneg (sub_nonneg.mpr (le_csSup hB ⟨x,⟨hx,hy⟩,hl,rfl⟩)) (mul_nonneg (hp x hx).le hl.le)
  have hz := (integral_eq_zero_iff_of_nonneg_ae hD ((h1.const_mul c).sub h2)).mp (by
    unfold D; rw [integral_sub (h1.const_mul c) h2,integral_const_mul,h3,h4,mul_zero,sub_zero])
  have hG : ∀ᵐ x ∂volume,h x≠0 → G x=c := by
    filter_upwards [hS,hz] with x hx hy hh
    exact (sub_eq_zero.mp ((mul_eq_zero.mp ((eq x hx).symm.trans hy)).resolve_right
      (mul_ne_zero (hp x hx).ne' hh))).symm
  obtain ⟨z,hz,hzz⟩ : ∃z∈S,G z=c := by
    by_contra! hh
    apply he
    filter_upwards [hS,hG] with x hx hy
    exact by_contra fun h => hh x hx (hy h)
  have hz' : ∀ᵐ x:Space N,‖x‖≠‖z‖ := by
    apply ae_iff.mpr
    simpa [Metric.sphere] using Measure.addHaar_sphere (volume:Measure (Space N)) (0:Space N) ‖z‖
  apply he
  filter_upwards [hS,hG,hz'] with x hx hy hh
  by_contra hh'
  have hc := (hy hh').trans hzz.symm
  rcases lt_or_gt_of_ne hh with hl|hl
  · exact (hd x hx z hz hl).ne hc
  exact (hd z hz x hx hl).ne hc.symm
end TF45
