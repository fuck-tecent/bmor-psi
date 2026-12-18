import Mathlib

theorem Conjectures.TwinPrimes.F3T4Char3CubicFrobeniusOrbitAndFoldedParseval : ((∀ (R : Type) [CommRing R] [CharP R 3] (f u : Polynomial R),
  Polynomial.derivative (1 + u ^ 3) = 0 ∧
  Polynomial.derivative (f * (1 + u ^ 3)) * f =
    Polynomial.derivative f * (f * (1 + u ^ 3))) ∧
(∀ (R : Type) [CommRing R],
  let G_inv : R → ℕ → R := fun w n => (Finset.range n).sum (fun k => w ^ k)
  let phi : R → ℕ → R → R := fun u n y => y * G_inv (y * u) n
  let psi : R → ℕ → R → R := fun u n z => z * G_inv (-(z * u)) n
  (∀ (u : R) (n : ℕ), u ^ n = 0 →
    (∀ y : R, psi u n (phi u n y) = y) ∧
    (∀ z : R, phi u n (psi u n z) = z) ∧
    (∀ (I : Ideal R) (y : R), u ∈ I → y - 1 ∈ I → phi u n y - 1 ∈ I)) ∧
  (∀ (y u1 u2 : R) (n : ℕ), (y * u2) ^ n = 0 →
    (1 - y * u1) * G_inv (y * u2) n = 1 - phi u2 n y * (u1 - u2))) ∧
(∀ (G F B : Type) [Fintype G] [Fintype F] [DecidableEq F] [Fintype B]
   (S : G → F) (chi : G → ℂ) (Psi : B → F → ℂ),
  (∀ s1 s2 : F,
    (Finset.univ : Finset B).sum (fun b => Psi b s1 * star (Psi b s2)) =
      if s1 = s2 then (Fintype.card F : ℂ) else 0) →
  (Finset.univ : Finset B).sum
    (fun b => ‖(Finset.univ : Finset G).sum (fun g => chi g * Psi b (S g))‖ ^ 2) =
    (Fintype.card F : ℝ) *
      (Finset.univ : Finset F).sum (fun s =>
        ‖((Finset.univ : Finset G).filter (fun g => S g = s)).sum (fun g => chi g)‖ ^ 2))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ _ f u
    have h3 : (3 : Polynomial R) = 0 := by
      have h3R : ((3 : ℕ) : R) = 0 := CharP.cast_eq_zero R 3
      have hC : Polynomial.C ((3 : ℕ) : R) = 0 := by rw [h3R, map_zero]
      rw [map_natCast] at hC
      exact hC
    have hderiv : Polynomial.derivative (1 + u ^ 3) = 0 := by
      have hu : u ^ 3 = u * (u * u) := by ring
      rw [map_add, Polynomial.derivative_one, zero_add, hu,
          Polynomial.derivative_mul, Polynomial.derivative_mul]
      have hring : Polynomial.derivative u * (u * u) +
          u * (Polynomial.derivative u * u + u * Polynomial.derivative u) =
          (3 : Polynomial R) * u ^ 2 * Polynomial.derivative u := by ring
      rw [hring, h3, zero_mul, zero_mul]
    refine ⟨hderiv, ?_⟩
    rw [Polynomial.derivative_mul, hderiv]
    ring
  · intro R _ G_inv phi psi
    have hgeom : ∀ (w : R) (n : ℕ), (1 - w) * G_inv w n = 1 - w ^ n := by
      intro w n
      induction n with
      | zero =>
        simp [G_inv]
      | succ k ih =>
        have hstep : G_inv w (k + 1) = G_inv w k + w ^ k := by
          simp [G_inv, Finset.sum_range_succ]
        rw [hstep, mul_add, ih]
        ring
    have hleft : ∀ (u : R) (n : ℕ), u ^ n = 0 → ∀ y : R, psi u n (phi u n y) = y := by
      intro u n hun y
      have h1 : (1 - y * u) * G_inv (y * u) n = 1 := by
        rw [hgeom, mul_pow, hun, mul_zero, sub_zero]
      have h2 : 1 + phi u n y * u = G_inv (y * u) n := by
        calc
          1 + phi u n y * u
              = (1 - y * u) * G_inv (y * u) n + y * G_inv (y * u) n * u := by
                  rw [h1]
          _ = G_inv (y * u) n := by ring
      have h3 : (1 + phi u n y * u) * G_inv (-(phi u n y * u)) n = 1 := by
        have h := hgeom (-(phi u n y * u)) n
        have hpow : (-(phi u n y * u)) ^ n = 0 := by
          have hsplit : -(phi u n y * u) = (-phi u n y) * u := by ring
          rw [hsplit, mul_pow, hun, mul_zero]
        have hsub : 1 - -(phi u n y * u) = 1 + phi u n y * u := by ring
        rw [hsub, hpow, sub_zero] at h
        exact h
      calc
        psi u n (phi u n y)
            = y * (G_inv (y * u) n * G_inv (-(phi u n y * u)) n) := by
                change (y * G_inv (y * u) n) * G_inv (-(phi u n y * u)) n = _
                ring
        _ = y * ((1 + phi u n y * u) * G_inv (-(phi u n y * u)) n) := by rw [h2]
        _ = y * 1 := by rw [h3]
        _ = y := mul_one y
    refine ⟨?_, ?_⟩
    · intro u n hun
      refine ⟨hleft u n hun, ?_, ?_⟩
      · intro z
        have hneg : (-u) ^ n = 0 := by
          have hsplit : -u = (-1 : R) * u := by ring
          rw [hsplit, mul_pow, hun, mul_zero]
        have h := hleft (-u) n hneg z
        have hpsi : psi u n z = phi (-u) n z := by
          change z * G_inv (-(z * u)) n = z * G_inv (z * (-u)) n
          have heq : -(z * u) = z * (-u) := by ring
          rw [heq]
        have hphi : ∀ w : R, phi u n w = psi (-u) n w := by
          intro w
          change w * G_inv (w * u) n = w * G_inv (-(w * (-u))) n
          have heq : w * u = -(w * (-u)) := by ring
          rw [heq]
        rw [hpsi, hphi]
        exact h
      · intro I y hu hy
        have h1 : (1 - y * u) * G_inv (y * u) n = 1 := by
          rw [hgeom, mul_pow, hun, mul_zero, sub_zero]
        have heq : phi u n y - 1 =
            (y - 1) * G_inv (y * u) n + (y * G_inv (y * u) n) * u := by
          calc
            phi u n y - 1
                = y * G_inv (y * u) n - (1 - y * u) * G_inv (y * u) n := by
                    rw [h1]
            _ = (y - 1) * G_inv (y * u) n + (y * G_inv (y * u) n) * u := by ring
        rw [heq]
        exact I.add_mem (I.mul_mem_right (G_inv (y * u) n) hy)
          (I.mul_mem_left (y * G_inv (y * u) n) hu)
    · intro y u1 u2 n hpow
      have h1 : (1 - y * u2) * G_inv (y * u2) n = 1 := by
        rw [hgeom, hpow, sub_zero]
      calc
        (1 - y * u1) * G_inv (y * u2) n
            = (1 - y * u2) * G_inv (y * u2) n - y * G_inv (y * u2) n * (u1 - u2) := by ring
        _ = 1 - phi u2 n y * (u1 - u2) := by rw [h1]
  · intro G F B _ _ _ _ S chi Psi horth
    let a : F → ℂ := fun s =>
      ((Finset.univ : Finset G).filter (fun g => S g = s)).sum (fun g => chi g)
    have hfiber : ∀ b : B,
        (Finset.univ : Finset G).sum (fun g => chi g * Psi b (S g)) =
          (Finset.univ : Finset F).sum (fun s => a s * Psi b s) := by
      intro b
      have h1 := (Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset G)) (t := (Finset.univ : Finset F))
        (g := S) (fun _ _ => Finset.mem_univ _)
        (f := fun g => chi g * Psi b (S g))).symm
      rw [h1]
      refine Finset.sum_congr rfl ?_
      intro s _
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro g hg
      have hSg : S g = s := (Finset.mem_filter.mp hg).2
      rw [hSg]
    have hnormSq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
      intro z
      symm
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast]
    simp_rw [hfiber, hnormSq]
    calc
      (Finset.univ : Finset B).sum (fun b =>
          ((Finset.univ : Finset F).sum (fun s => a s * Psi b s)) *
            star ((Finset.univ : Finset F).sum (fun s => a s * Psi b s)))
          = (Finset.univ : Finset B).sum (fun b =>
              (Finset.univ : Finset F).sum (fun s1 =>
                (Finset.univ : Finset F).sum (fun s2 =>
                  a s1 * star (a s2) * (Psi b s1 * star (Psi b s2))))) := by
            refine Finset.sum_congr rfl ?_
            intro b _
            rw [star_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl ?_
            intro s1 _
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro s2 _
            rw [star_mul]
            ring
      _ = (Finset.univ : Finset F).sum (fun s1 =>
            (Finset.univ : Finset B).sum (fun b =>
              (Finset.univ : Finset F).sum (fun s2 =>
                a s1 * star (a s2) * (Psi b s1 * star (Psi b s2))))) := by
            exact Finset.sum_comm
      _ = (Finset.univ : Finset F).sum (fun s1 =>
            (Finset.univ : Finset F).sum (fun s2 =>
              (Finset.univ : Finset B).sum (fun b =>
                a s1 * star (a s2) * (Psi b s1 * star (Psi b s2))))) := by
            refine Finset.sum_congr rfl ?_
            intro s1 _
            exact Finset.sum_comm
      _ = (Finset.univ : Finset F).sum (fun s1 =>
            (Finset.univ : Finset F).sum (fun s2 =>
              a s1 * star (a s2) *
                (Finset.univ : Finset B).sum (fun b => Psi b s1 * star (Psi b s2)))) := by
            refine Finset.sum_congr rfl ?_
            intro s1 _
            refine Finset.sum_congr rfl ?_
            intro s2 _
            rw [← Finset.mul_sum]
      _ = (Finset.univ : Finset F).sum (fun s1 =>
            (Finset.univ : Finset F).sum (fun s2 =>
              a s1 * star (a s2) * (if s1 = s2 then (Fintype.card F : ℂ) else 0))) := by
            refine Finset.sum_congr rfl ?_
            intro s1 _
            refine Finset.sum_congr rfl ?_
            intro s2 _
            rw [horth s1 s2]
      _ = (Finset.univ : Finset F).sum (fun s1 =>
            a s1 * star (a s1) * (Fintype.card F : ℂ)) := by
            refine Finset.sum_congr rfl ?_
            intro s1 _
            simp
      _ = (Fintype.card F : ℂ) *
            (Finset.univ : Finset F).sum (fun s => a s * star (a s)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro s _
            ring
