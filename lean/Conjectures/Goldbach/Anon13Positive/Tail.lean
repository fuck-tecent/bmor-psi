import Conjectures.Goldbach.Anon13Positive.Merged
import Conjectures.Goldbach.Anon13Positive.Compare
import Conjectures.Goldbach.Anon13Positive.Gap
import Conjectures.Goldbach.Anon13Positive.Power
import Conjectures.Goldbach.Anon13Zeros.OrbitIndex

namespace APos
open Height NumberField AP Anon13Zeros

private theorem const_height {K : Type} [Field K] [NumberField K] (q : Polynomial K)
    {k : ℕ} (hk : 0 < k) :
    logHeight₁ (q.coeff 0) ≤ logHeight (fun j : Option (Fin k) =>
      j.elim (1 : K) (fun l => q.coeff l.val)) := by
  let v := fun j : Option (Fin k) => j.elim (1 : K) (fun l => q.coeff l.val)
  let f : Fin 2 → Option (Fin k) := ![some ⟨0,hk⟩,none]
  have he : ![q.coeff 0,1] = v ∘ f := by funext i; fin_cases i <;> rfl
  rw [logHeight₁_eq_logHeight,he]
  exact logHeight_comp_le _ _

private theorem power_gap {g L : ℕ} (_hg : 0 < g) (hL : 0 < L) {x y : ℂ}
    (hxy : ‖x ^ L‖ < ‖y ^ L‖)
    (hb : ‖x‖ < ‖y‖ → ‖x‖ ≤ ‖y‖ * Real.exp (-1 / (g : ℝ))) :
    ‖x ^ L‖ ≤ ‖y ^ L‖ * Real.exp (-1 / (g : ℝ)) := by
  rw [norm_pow,norm_pow] at hxy ⊢
  have hlt : ‖x‖ < ‖y‖ :=
    lt_of_not_ge fun h => hxy.not_ge (pow_le_pow_left₀ (norm_nonneg _) h L)
  refine (pow_le_pow_left₀ (norm_nonneg _) (hb hlt) L).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_of_le_one (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg g)))
      hL.ne') (by positivity)

private def allowance (gap : ℕ × ℕ → ℕ) (input : ℕ → ℕ) (p : ℕ × ℕ) :=
  p.1.factorial + p.1.factorial * (input p.1 * (1+p.2)) + 2 * gap p + 1

private def horizon (gap : ℕ × ℕ → ℕ) (input : ℕ → ℕ) (cap : ℕ × ℕ → ℕ) (p : ℕ × ℕ) :=
  cap (p.1,allowance gap input p) + allowance gap input p * (p.1 + 2 * allowance gap input p)

private def lastIndex (limit : ℕ × ℕ → ℕ) (p : ℕ × ℕ) :=
  p.1 + Anon13Zeros.period p.1 + Anon13Zeros.period p.1 * limit p

set_option maxHeartbeats 900000 in
private theorem last_comp {gap : ℕ × ℕ → ℕ} {input : ℕ → ℕ} {cap : ℕ × ℕ → ℕ}
    (hg : Computable gap) (hi : Computable input) (hc : Computable cap) :
    Computable (lastIndex (horizon gap input cap)) := by
  have hall : Computable (allowance gap input) := by
    unfold allowance
    repeat' first | exact Computable.fst | exact Computable.snd | exact Computable.const _
                  | exact hg | apply Primrec.nat_add.to_comp.comp | apply Primrec.nat_mul.to_comp.comp
                  | apply SIC.fac.to_comp.comp | apply hi.comp
  have hlim : Computable (horizon gap input cap) := by
    exact Primrec.nat_add.to_comp.comp (hc.comp (Computable.fst.pair hall))
      (Primrec.nat_mul.to_comp.comp hall (Primrec.nat_add.to_comp.comp Computable.fst
        (Primrec.nat_mul.to_comp.comp (.const 2) hall)))
  have hp : Computable (fun p : ℕ × ℕ => Anon13Zeros.period p.1) :=
    pr_period.to_comp.comp Computable.fst
  exact Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp Computable.fst hp)
    (Primrec.nat_mul.to_comp.comp hp hlim)

set_option maxHeartbeats 2400000 in
theorem tail (h : PowerEstimate) : ∃ bound : ℕ × ℕ → ℕ, Computable bound ∧
    ∀ (c v : List ℤ) (u : ℕ → ℤ), 0 < c.length → v.length = c.length →
    AP.Rec c v u → Squarefree (AP.charP c) →
    ∀ M : ℕ, 2 ≤ M → (∀ i, (c.getD i 0).natAbs ≤ M) → (∀ i < c.length, (u i).natAbs ≤ M) →
    (∃ N : ℕ, ∀ n ≥ N, 0 ≤ u n) → ∀ n > bound (c.length, M), 0 ≤ u n := by
  obtain ⟨bound,hbound,hpower⟩ := h
  obtain ⟨cap,hcap,hmajor⟩ := majorize hbound
  obtain ⟨gap,hgap,hsep⟩ := normGap
  obtain ⟨input,hinput,hcert⟩ := Conjectures.Erdos.SkolemInputCertificate
  refine ⟨_,last_comp hgap hinput hcap,?_⟩
  intro c v u hk _ hu hs M hM hc hi he j hj
  let k := c.length
  let L := CobaltSkolem.period k
  let r := (j-k) % L
  let n := (j-k) / L
  let g := gap (k,M)
  let D := allowance gap input (k,M)
  have hL : 0 < L := Anon13Zeros.period_pos k
  have hr : r < L := Nat.mod_lt _ hL
  change k + L + L * horizon gap input cap (k,M) < j at hj
  have hj' : k + r + L*n = j := by
    rw [Nat.add_assoc,Nat.mod_add_div, Nat.add_sub_of_le (by omega)]
  have hn : horizon gap input cap (k,M) < n := by
    by_contra! hn
    have := Nat.mul_le_mul_left L hn
    omega
  change cap (k,D) + D*(k + 2*D) < n at hn
  have hkD : k.factorial ≤ D := by unfold D allowance; dsimp; omega
  have hD : 1 ≤ D := (Nat.factorial_pos _).trans_le hkD
  have hgD : 2*g ≤ D := by unfold D allowance g; dsimp; omega
  obtain ⟨hg,hsplit⟩ := hsep c M hk hM hc
  rw [← hj']
  rcases merged hk hu hs r with hzero | ⟨m,hmk,hm,a,z,ha,hz,hroots,hmax,hexp⟩
  · rw [hzero]
  let coeff := fun i : Fin k => c.getD i.val 0
  have hrec (idx : ℕ) : u (idx+k) = ∑ i : Fin k, coeff i * u (idx+i.val) := by
    rw [hu.2,← Fin.sum_univ_eq_sum_range]
  let pol := fun i => Polynomial.C (a i)
  have hpol (i) : pol i ≠ 0 ∧ (pol i).natDegree < k := by
    simp [pol,ha i,hk,k]
  obtain ⟨K,f,nf,σ,hdegree,Z,Q,hmap,hdisc,hht⟩ :=
    hcert k hk coeff u hrec M hM (fun i => hc _) hi r hr m hm hmk z pol
      ⟨hz.1,hz.2,hpol,fun l => by simpa [pol,powerSum,k,CobaltSkolem.period] using hexp l⟩
  let A := fun i => (Q i).coeff 0
  have hZ (i) : σ (Z i) = z i := (hmap i).1
  have hA (i) : σ (A i) = a i := by
    unfold A
    have he := congrArg (fun p : Polynomial ℂ => p.coeff 0) (hmap i).2
    simp only [Polynomial.coeff_map,pol,Polynomial.coeff_C_zero] at he
    exact he
  have hcoef (i) : A i ≠ 0 := fun e => ha i (by rw [← hA,e,map_zero])
  have hz0 (i) : Z i ≠ 0 := fun e => hz.1 i (by rw [← hZ,e,map_zero])
  have hzsep (i j) (hne : i ≠ j) (q : ℕ) (hq : 1 ≤ q) : Z i ^ q ≠ Z j ^ q := by
    intro eq
    apply hz.2 i j hne q hq
    rw [← hZ,← hZ,← map_pow,← map_pow,eq]
  have hlimit : (Module.finrank ℚ K : ℝ) * (input k * (1 + Real.log (M : ℝ))) ≤ D := by
    have hnat : k.factorial * (input k * (1 + M)) ≤ D := by unfold D allowance; dsimp; omega
    refine le_trans ?_ (Nat.cast_le.mpr hnat)
    push_cast
    have hlog : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ M by omega))
    gcongr
    exact Real.log_le_self (Nat.cast_nonneg M)
  have hb (i) : A i ≠ 0 ∧ Z i ≠ 0 ∧ logHeight₁ (A i) ≤ D ∧ logHeight₁ (Z i) ≤ D :=
    ⟨hcoef i,hz0 i, (const_height (Q i) hk).trans ((hht i).2.trans hlimit),
      (hht i).1.trans hlimit⟩
  have hbn : bound (m,D) < n :=
    (hmajor k D m hmk).trans_lt (by omega)
  have hlow := hpower m D hm hD K σ (hdegree.trans hkD) (hdisc.trans hlimit) A Z hb hzsep n hbn
  simp only [hA,hZ] at hlow
  have hsiz (i) : Real.exp (-(D : ℝ)) ≤ ‖a i‖ ∧ ‖a i‖ ≤ Real.exp D := by
    rw [← hA]
    have hw := coeffNorm σ (A i) (hcoef i)
    exact ⟨(Real.exp_le_exp.mpr (neg_le_neg (hb i).2.2.1)).trans hw.1,
      hw.2.trans (Real.exp_le_exp.mpr (hb i).2.2.1)⟩
  have hratio (i) : ‖z i‖ = ‖z ⟨0,hm⟩‖ ∨ ‖z i‖ ≤ ‖z ⟨0,hm⟩‖ * Real.exp (-1 / (g : ℝ)) := by
    rcases (hmax i).eq_or_lt with eq | hlt
    · exact Or.inl eq
    right
    obtain ⟨x,hx,ex⟩ := hroots i
    obtain ⟨y,hy,ey⟩ := hroots ⟨0,hm⟩
    rw [ex,ey] at hlt ⊢
    exact power_gap hg hL hlt (hsplit x y hx hy)
  have he' : ∃ N : ℕ, ∀ l ≥ N, 0 ≤ u (k + r + L*l) := by
    obtain ⟨N,hN⟩ := he
    refine ⟨N,fun l hl => hN _ ?_⟩
    exact (hl.trans (Nat.le_mul_of_pos_left l hL)).trans (Nat.le_add_left _ _)
  have hmn : D*(m+2*D) ≤ n :=
    (Nat.mul_le_mul_left D (Nat.add_le_add_right (show m ≤ k from hmk) _)).trans (by omega)
  exact APos.compare hm hg hgD hmn (fun l => u (k+r+L*l)) a z he' hexp hsiz
    (hz.1 _) hratio hlow

end APos
