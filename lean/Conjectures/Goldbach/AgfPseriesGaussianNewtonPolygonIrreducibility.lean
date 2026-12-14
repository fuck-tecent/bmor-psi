import Mathlib

open PowerSeries

private theorem divides_factor {R : Type} [CommRing R] [IsDomain R] {p a b : R}
    (hp : Prime p) (ha : ¬IsUnit a) (e : p^2 = a*b) : p ∣ a := by
  by_contra hn
  obtain ⟨u,hu⟩ := (hp.dvd_or_dvd (show p ∣ a*b by rw [← e,pow_two]; exact dvd_mul_right _ _)).resolve_left hn
  have he : p = a*u := by
    apply mul_left_cancel₀ hp.ne_zero
    rw [pow_two,hu] at e
    linear_combination e
  have h := (hp.irreducible.isUnit_or_isUnit he).resolve_left ha
  apply hn
  rw [he]
  simpa using (mul_dvd_mul (dvd_refl a) (h.dvd : u ∣ (1 : R)))

private theorem local_obstruction {R : Type} [CommRing R] [IsDomain R] {p : R}
    (hp : Prime p) {a b c d e f u v : R} (ha : ¬IsUnit a) (hb : ¬IsUnit b)
    (h0 : p^2 = a*b) (h1 : 0 = a*d+c*b) (h2 : 0 = a*f+c*d+e*b)
    (h3 : 1 = a*v+c*f+e*d+u*b) : False := by
  have pa := divides_factor hp ha h0
  have pb := divides_factor hp hb (h0.trans (mul_comm a b))
  have hab : a*b ≠ 0 := h0 ▸ pow_ne_zero 2 hp.ne_zero
  have ha0 : a ≠ 0 := left_ne_zero_of_mul hab
  have hb0 : b ≠ 0 := right_ne_zero_of_mul hab
  have pcd : p ∣ c*d := by
    apply (dvd_add_right (dvd_mul_of_dvd_left pa f)).mp
    apply (dvd_add_left (dvd_mul_of_dvd_right pb e)).mp
    rw [← h2]
    exact dvd_zero _
  have both : a*b ∣ a*d ∧ a*b ∣ c*b := by
    have hsum : a*b ∣ a*d+c*b := h1 ▸ dvd_zero _
    rcases hp.dvd_or_dvd pcd with h|h
    · have hcb : a*b ∣ c*b := by rw [← h0, pow_two]; exact mul_dvd_mul h pb
      exact ⟨(dvd_add_left hcb).mp hsum,hcb⟩
    · have had : a*b ∣ a*d := by rw [← h0, pow_two]; exact mul_dvd_mul pa h
      exact ⟨had,(dvd_add_right had).mp hsum⟩
  have pd : p ∣ d := pb.trans ((mul_dvd_mul_iff_left ha0).mp both.1)
  have pc : p ∣ c := pa.trans ((mul_dvd_mul_iff_right hb0).mp both.2)
  apply hp.not_dvd_one
  rw [h3]
  exact dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_left pa _) (dvd_mul_of_dvd_left pc _))
    (dvd_mul_of_dvd_right pd _)) (dvd_mul_of_dvd_right pb _)

theorem Conjectures.Goldbach.AgfPseriesGaussianNewtonPolygonIrreducibility : (by
  classical
  exact ∀ π : GaussianInt, Prime π →
    let g : PowerSeries GaussianInt :=
      (PowerSeries.C (π ^ 2) : PowerSeries GaussianInt) + PowerSeries.X ^ 3
    π ∣ PowerSeries.coeff 1 g ∧ Irreducible g) := by
  intro π hp g
  have h0 : constantCoeff g = π^2 := by simp [g]
  have h1 : coeff 1 g = 0 := by simp only [g,map_add,coeff_C,coeff_X_pow]; norm_num
  have h2 : coeff 2 g = 0 := by simp only [g,map_add,coeff_C,coeff_X_pow]; norm_num
  have h3 : coeff 3 g = 1 := by simp only [g,map_add,coeff_C,coeff_X_pow]; norm_num
  refine ⟨by rw [h1]; exact dvd_zero _, ?_, ?_⟩
  · rw [isUnit_iff_constantCoeff,h0]
    exact fun h => hp.not_isUnit (isUnit_of_dvd_one ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans (h.dvd : π^2 ∣ (1 : GaussianInt))))
  · intro a b e
    by_contra! hn
    rw [isUnit_iff_constantCoeff,isUnit_iff_constantCoeff] at hn
    rw [e, map_mul] at h0
    rw [e,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i a * coeff j b)] at h1 h2 h3
    norm_num [Finset.sum_range_succ,coeff_zero_eq_constantCoeff] at h1 h2 h3
    exact local_obstruction hp hn.1 hn.2 h0.symm h1.symm h2.symm h3.symm
