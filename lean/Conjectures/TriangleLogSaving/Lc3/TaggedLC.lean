import Conjectures.TriangleLogSaving.Lc3.CombinedLC
import Conjectures.TriangleLogSaving.Lc3.PrimeLC
import Conjectures.TriangleLogSaving.Lc3.ToTagged
import Conjectures.TriangleLogSaving.Lc3.ParamLC

noncomputable section
namespace LC3
open Finset Filter
open scoped Classical

lemma budget {v A B C D E F U W ε z L : ℝ}
    (hv : v ≤ A+B+3*(U+W)+E+F)
    (hs : A+B+300*C*D+E+F ≤ (ε/4)*z/L)
    (hu : U ≤ 100*C*D) (hw : W ≤ (ε/4)*z/L) :
    v ≤ ε*z/L := by
  have hh : (ε/4)*z/L = (ε*z/L)/4 := by ring
  rw [hh] at hs hw
  linarith only [hv,hs,hu,hw]

lemma finite_lab (M r D T : ℕ) (d A ε : ℝ)
    (hA : 1≤A)
    (hp : ∀ (x : ℕ) (Y : ℝ), 100 ≤ x → 2 ≤ Y → Y ≤ x →
      ∀ χ : DirichletCharacter ℂ 73, χ ≠ 1 → ∀ t : ℝ, |t| ≤ x →
      ‖∑ p ∈ primes x Y, amp χ t p‖ ≤ A * Real.log x ^ 4)
    (hN : 100 ≤ N M) (hBM : B M ≤ M) (hb : 1 ≤ B M)
    (hr : 2*r ≤ B M) (hD : 1≤D) (ht : 1≤T) (hq : 200*T ≤ N M)
    (hd : 0<d) (hle : d≤1/(1000*Real.log (N M)))
    (hδ : 400*(N M:ℝ)*d*Real.log (N M) ≤ D)
    (hy : 2 ≤ (N M:ℝ)^((23:ℝ)/1000))
    (hsum : let x := N M; let z := (x:ℝ); let Q := 200*T; let e := 1/(1000*Real.log z)
      129*Real.sqrt Q*Real.sqrt z*(A*Real.log z^4)^43 +
      2*z/(z^((23:ℝ)/1000)) + 300*((x/2^r+1:ℕ):ℝ)*D +
      (2*z)*(4*D/z + 600*(1/(T*d))^398) + z^43*Real.sqrt z*200*(1/(T*e))^398
      ≤ ε/4*z/Real.log z)
    (hAP : ∀ S : Finset ℕ, S ⊆ Finset.range (2^(B M)) →
        (S.card:ℝ) ≤ 100 * (r+1) * (2:ℝ)^(B M) / Real.sqrt (B M) →
        (((Finset.Icc 2 (2*N M)).filter (fun n =>
          (N M:ℝ)^((23:ℝ)/1000) < (n.minFac:ℝ) ∧ (n/2) % (2^(B M)) ∈ S)).card:ℝ)
          ≤ ε/4 * N M / Real.log (N M)) :
      ∀ Y : ℝ, (N M:ℝ)^((23:ℝ)/1000) ≤ Y → Y ≤ N M →
      ∀ χ : DirichletCharacter ℂ 73, χ ≠ 1 →
      ∀ a : (Fin (M / B M) → Bool) → Bool,
        ‖∑ n ∈ rough (N M) Y, χ (n : ZMod 73) * lab M (B M) a n‖ ≤
          ε*N M/Real.log (N M) := by
  intro Y hY hY' χ hχ a
  obtain ⟨S,U,hS,hs,hu,good⟩ := micro M (B M) r D hBM hb hr hD
  let W := (Icc 2 (2*N M)).filter (fun n =>
      (N M:ℝ)^((23:ℝ)/1000) < (n.minFac:ℝ) ∧ (n/2) % (2^(B M)) ∈ S)
  have hw : (W.card:ℝ) ≤ ε/4 * N M / Real.log (N M) := hAP S hS hs
  have hu' : (U.card:ℝ) ≤ 100 * ((N M/2^r + 1:ℕ):ℝ) * D := by
    exact_mod_cast hu
  have ha : 1 ≤ A*Real.log (N M)^4 :=
    one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ (TwP.logB (by exact_mod_cast (show 4 ≤ N M by omega) : (4:ℝ) ≤ N M)))
  have hbound := combined (N M) D T hN ht hq d hd hle hδ Y hY hy χ
    (A*Real.log (N M)^4) ha (hp _ _ hN (hy.trans hY) hY' χ hχ)
    (lab M (B M) a) (by intro n; unfold lab; split_ifs <;> simp)
    (by intro n hn; unfold lab; exact ite_eq_right hn) U W (by
      intro n hi hmin hu₁ hw₁ m hdist
      exact good n hu₁ (fun hnS => hw₁ (mem_filter.mpr
        ⟨hi,hY.trans_lt hmin,hnS⟩)) m hdist a)
  exact budget hbound hsum hu' hw

lemma complete_lab (M r D T : ℕ) (d A ε : ℝ)
    (hA : 1≤A)
    (hp : ∀ (x : ℕ) (Y : ℝ), 100 ≤ x → 2 ≤ Y → Y ≤ x →
      ∀ χ : DirichletCharacter ℂ 73, χ ≠ 1 → ∀ t : ℝ, |t| ≤ x →
      ‖∑ p ∈ primes x Y, amp χ t p‖ ≤ A * Real.log x ^ 4)
    (hpar :
      let x := N M
      let z := (x:ℝ)
      let Q := 200*T
      let e := 1/(1000*Real.log z)
      100 ≤ M ∧ 100 ≤ x ∧ B M ≤ M ∧ 1 ≤ B M ∧ 2*r ≤ B M ∧
      1 ≤ D ∧ 1 ≤ T ∧ Q ≤ x ∧ 0 < d ∧ d ≤ e ∧
      400*z*d*Real.log z ≤ D ∧ 2 ≤ z^((23:ℝ)/1000) ∧
      (129*Real.sqrt Q*Real.sqrt z*(A*Real.log z^4)^43 +
        2*z/(z^((23:ℝ)/1000)) + 300*((x/2^r+1:ℕ):ℝ)*D +
        (2*z)*(4*D/z + 600*(1/(T*d))^398) + z^43*Real.sqrt z*200*(1/(T*e))^398)
        ≤ (ε/4)*z/Real.log z)
    (hAP : ∀ S : Finset ℕ, S ⊆ Finset.range (2^(B M)) →
        (S.card:ℝ) ≤ 100 * (r+1) * (2:ℝ)^(B M) / Real.sqrt (B M) →
        (((Finset.Icc 2 (2*N M)).filter (fun n =>
          (N M:ℝ)^((23:ℝ)/1000) < (n.minFac:ℝ) ∧ (n/2) % (2^(B M)) ∈ S)).card:ℝ)
          ≤ ε/4 * N M / Real.log (N M)) :
      ∀ Y : ℝ, (N M:ℝ)^((23:ℝ)/1000) ≤ Y → Y ≤ N M →
      ∀ χ : DirichletCharacter ℂ 73, χ ≠ 1 →
      ∀ a : (Fin (M / B M) → Bool) → Bool,
        ‖∑ n ∈ rough (N M) Y, χ (n : ZMod 73) * lab M (B M) a n‖ ≤
          ε*N M/Real.log (N M) := by
  obtain ⟨_,hn,hBM,hb,hr,hD,ht,hq,hd,hle,hδN,hy,hsum⟩ := hpar
  exact finite_lab M r D T d A ε hA hp hn hBM hb hr hD ht hq hd hle hδN hy hsum hAP

theorem rough_ctrl (hg : Goldbach.GRH) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℕ in Filter.atTop,
      ∀ Y : ℝ, (N M:ℝ)^((23:ℝ)/1000) ≤ Y → Y ≤ N M →
      ∀ χ : DirichletCharacter ℂ 73, χ ≠ 1 →
      ∀ a : (Fin (M / B M) → Bool) → Bool,
        ‖∑ n ∈ rough (N M) Y, χ (n : ZMod 73) * lab M (B M) a n‖ ≤
          ε*N M/Real.log (N M) := by
  obtain ⟨A,hA,hp⟩ := prime_bound hg
  intro ε he
  have hδ : 0 < ε/4 := by positivity
  filter_upwards [param A (ε/4) hA hδ,badAP hg (ε/4) hδ] with M hpar hap
  exact complete_lab M (Nat.log 2 (M^6000)) (M^3000) (N M / M^1000)
    ((M:ℝ)^2000/(N M)) A ε hA hp hpar hap

theorem tagged (hg : Goldbach.GRH) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℕ in Filter.atTop,
      ∀ χ : DirichletCharacter ℂ 73, χ ≠ 1 →
      ∀ a : (Fin (M / B M) → Bool) → Bool,
        ‖∑ x ∈ C M, if a (tag M (B M) x) then χ ((n M x : ℕ) : ZMod 73) else 0‖ ≤
          ε*N M/Real.log (N M) :=
  to_tagged (rough_ctrl hg)

end LC3
end
