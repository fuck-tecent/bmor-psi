import Conjectures.Goldbach.AlpogeAquilaSourceVaughanRamanujanQuotientDenseDivisors.DenseRegime1Aux
import Conjectures.Goldbach.MultiplicativeLargeSieve
import Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars.PolyaVinogradov

open Finset

namespace GoldbachDenseDivisors

noncomputable section

def regime1CharacterSum (N a h U V W M R r k : ℕ) (χ : DirichletCharacter ℂ k) : ℂ :=
  ∑ q ∈ (regime1Q N a R).filter (fun q => a*r*q < N ∧ (a*r*q).Coprime k),
    (regime1Weight N h U V W M q r : ℂ) * χ ((a*r*q : ℕ) : ZMod k)

theorem regime1FullProgression_characters (N a h U V W M R r k : ℕ) [NeZero k]
    (hN : N.Coprime k) :
    (k.totient : ℂ) * (regime1FullProgression N a h U V W M R r k : ℂ) =
      ∑ χ : DirichletCharacter ℂ k, star (χ (N : ZMod k)) *
        regime1CharacterSum N a h U V W M R r k χ := by
  classical
  let Q := regime1Q N a R
  let S := Q.filter (fun q => a*r*q < N ∧ (a*r*q).Coprime k)
  let f (q : ℕ) : ℂ := regime1Weight N h U V W M q r
  have hset : Q.filter (fun q => regime1Line N a r q k) =
      S.filter (fun q => a*r*q ≡ N [MOD k]) := by
    apply Finset.ext
    intro q
    constructor
    · intro hq
      obtain ⟨hq,hlt,hd⟩ := mem_filter.mp hq
      have he := (Nat.modEq_iff_dvd' hlt.le).mpr hd
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hq,hlt,he.gcd_eq.trans hN⟩,he⟩
    · intro hq
      obtain ⟨hs,he⟩ := mem_filter.mp hq
      obtain ⟨hq,hlt,_⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨hq,hlt,(Nat.modEq_iff_dvd' hlt.le).mp he⟩
  have horth (q : ℕ) (hq : q ∈ S) :
      (∑ χ : DirichletCharacter ℂ k, star (χ (N : ZMod k)) * χ ((a*r*q : ℕ) : ZMod k)) =
        if a*r*q ≡ N [MOD k] then (k.totient : ℂ) else 0 := by
    have hc := (mem_filter.mp hq).2.2
    have h := Conjectures.Goldbach.MultiplicativeLargeSieve_aux.charOrthUnits
      (ZMod.unitOfCoprime N hN) (ZMod.unitOfCoprime (a*r*q) hc)
    simpa only [Units.ext_iff,ZMod.coe_unitOfCoprime,ZMod.natCast_eq_natCast_iff,
      Nat.ModEq.comm (a := N)] using h
  unfold regime1FullProgression
  change (k.totient : ℂ) * ((∑ q ∈ Q.filter _, regime1Weight N h U V W M q r : ℝ) : ℂ) = _
  rw [hset, Complex.ofReal_sum, sum_filter, mul_sum]
  unfold regime1CharacterSum
  simp_rw [mul_sum]
  rw [sum_comm (s := (univ : Finset (DirichletCharacter ℂ k))) (t := S)]
  refine sum_congr rfl fun q hq => ?_
  calc
    _ = f q * (if a*r*q ≡ N [MOD k] then (k.totient : ℂ) else 0) := by
      by_cases hp : a*r*q ≡ N [MOD k]
      · rw [ite_eq_left hp, ite_eq_left hp]; exact mul_comm ..
      · rw [ite_eq_right hp, ite_eq_right hp, mul_zero, mul_zero]
    _ = _ := by
      rw [← horth q hq,mul_sum]
      exact sum_congr rfl fun χ _ => by dsimp only [f]; ring

theorem regime1_full_le_character_average (N a h U V W M R r k : ℕ) [NeZero k]
    (hN : N.Coprime k) :
    |regime1FullProgression N a h U V W M R r k| ≤
      (∑ χ : DirichletCharacter ℂ k, ‖regime1CharacterSum N a h U V W M R r k χ‖) / k.totient := by
  classical
  have hp := Nat.totient_pos.mpr (NeZero.pos k)
  apply (le_div_iff₀ (by exact_mod_cast hp : (0 : ℝ) < k.totient)).mpr
  have he := congrArg norm (regime1FullProgression_characters N a h U V W M R r k hN)
  rw [norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs] at he
  rw [mul_comm,he]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro χ _
  rw [norm_mul,norm_star]
  exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)

private theorem regime1_multiples_Ioc {L T d : ℕ} (hd : 0 < d) (f : ℕ → ℂ) :
    ∑ n ∈ (Ioc L T).filter (fun n => d ∣ n), f n =
      ∑ m ∈ Ioc (L/d) (T/d), f (d*m) := by
  refine sum_nbij' (·/d) (d*·) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hb,hdn⟩ := mem_filter.mp hn
    have he := Nat.mul_div_cancel' hdn
    exact mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mpr (by rw [mul_comm,he]; exact (mem_Ioc.mp hb).1),
      Nat.div_le_div_right (mem_Ioc.mp hb).2⟩
  · intro m hm
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hm
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul hd).mp hl,
      by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp hu⟩,dvd_mul_right _ _⟩
  · intro n hn; exact Nat.mul_div_cancel' (mem_filter.mp hn).2
  · intro m _; exact Nat.mul_div_cancel_left m hd
  · intro n hn; rw [Nat.mul_div_cancel' (mem_filter.mp hn).2]

theorem regime1_coprime_polya_vinogradov :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) [NeZero k] (χ : DirichletCharacter ℂ k), χ ≠ 1 →
      ∀ N L T : ℕ, 0 < N →
        ‖∑ v ∈ (Ioc L T).filter (fun v => v.Coprime N), χ (v : ZMod k)‖ ≤
          (N.divisors.card : ℝ) * (C * Real.sqrt k * Real.log (2*(k : ℝ))) := by
  classical
  obtain ⟨C,hC,hPV⟩ := Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars.polya_vinogradov
  refine ⟨C,hC,?_⟩
  intro k hk χ hχ N L T hN
  let F := fun v : ℕ => χ (v : ZMod k)
  let B := C * Real.sqrt k * Real.log (2*(k : ℝ))
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast NeZero.pos k
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg hC.le (Real.sqrt_nonneg _))
    (Real.log_nonneg (by linarith))
  have hI (l t : ℕ) : ‖∑ m ∈ Ioc l t, F m‖ ≤ B := by
    by_cases hlt : l ≤ t
    · have he : Ioc l t = Icc (l+1) (l+(t-l)) := by ext m; simp only [mem_Ioc,mem_Icc]; omega
      rw [he]; exact hPV k χ hχ l (t-l)
    · rw [Ioc_eq_empty_of_le (by omega : t ≤ l),sum_empty,norm_zero]; exact hB
  have step (d : ℕ) (hd : d ∈ N.divisors) : ‖∑ v ∈ (Ioc L T).filter (fun v => d ∣ v), F v‖ ≤ B := by
    rw [regime1_multiples_Ioc (Nat.pos_of_mem_divisors hd)]
    simp only [F,Nat.cast_mul,map_mul,← mul_sum,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (hI ..)
  let μ (d : ℕ) : ℂ := (ArithmeticFunction.moebius d : ℝ)
  have hμ (d : ℕ) : ‖μ d‖ ≤ 1 := by
    dsimp only [μ]; rw [Complex.norm_real,Real.norm_eq_abs]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
  have expand : (∑ v ∈ (Ioc L T).filter (fun v => v.Coprime N), F v) =
      ∑ d ∈ N.divisors, μ d * ∑ v ∈ (Ioc L T).filter (fun v => d ∣ v), F v := by
    simp only [sum_filter,mul_sum]
    rw [sum_comm (s := N.divisors)]
    refine sum_congr rfl fun v _ => ?_
    have h := congrArg Complex.ofReal (coprime_indicator_sum_moebius v N hN)
    simp only [apply_ite,Complex.ofReal_one,Complex.ofReal_zero,Complex.ofReal_sum] at h
    calc
      _ = (if v.Coprime N then (1 : ℂ) else 0)*F v := by split_ifs <;> simp only [one_mul,zero_mul]
      _ = _ := by
        rw [h,sum_mul]
        refine sum_congr rfl fun d _ => ?_
        by_cases hd : d ∣ v <;> simp only [hd,ite_true,ite_false,zero_mul,mul_zero,μ]
  change ‖∑ v ∈ (Ioc L T).filter _, F v‖ ≤ _
  rw [expand]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => B) fun d hd => ?_).trans_eq ?_)
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hμ d)).trans (step d hd)
  · rw [sum_const,nsmul_eq_mul]

def regime1VSection (N a V W r X Z d e : ℕ) : Finset ℕ :=
  (Icc (max V (Z+1)) W).filter (fun v =>
    (N : ℝ)^(47/100 : ℝ) < ((v*d : ℕ) : ℝ) ∧ (N : ℝ)^(49/100 : ℝ) < ((v*(d*e) : ℕ) : ℝ) ∧
    v*(d*e) ≤ X ∧ a*r*(v*(d*e)) < N)

theorem regime1VSection_interval (N a V W r X Z d e : ℕ) :
    ∃ L T : ℕ, regime1VSection N a V W r X Z d e = Ioc L T := by
  let S := regime1VSection N a V W r X Z d e
  by_cases hs : S.Nonempty
  · obtain ⟨L,T,_,he⟩ := regime1_convex_interval S W hs (fun i hi =>
      let hh := mem_Icc.mp (mem_filter.mp hi).1
      ⟨(Nat.succ_pos Z).trans_le ((le_max_right ..).trans hh.1),hh.2⟩) (by
      intro i hi j hj v hiv hvj
      obtain ⟨hiI,hi₁,hi₂,_,_⟩ := mem_filter.mp hi
      obtain ⟨hjI,_,_,hj₁,hj₂⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hiI).1.trans hiv,hvj.trans (mem_Icc.mp hjI).2⟩,
        hi₁.trans_le (by exact_mod_cast Nat.mul_le_mul_right d hiv),
        hi₂.trans_le (by exact_mod_cast Nat.mul_le_mul_right (d*e) hiv),
        (Nat.mul_le_mul_right (d*e) hvj).trans hj₁,
        (Nat.mul_le_mul_left (a*r) (Nat.mul_le_mul_right (d*e) hvj)).trans_lt hj₂⟩)
    exact ⟨L,T,he⟩
  · refine ⟨0,0,?_⟩
    rw [Ioc_eq_empty_of_le le_rfl]
    exact not_nonempty_iff_eq_empty.mp hs

theorem regime1VSection_character :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) [NeZero k] (χ : DirichletCharacter ℂ k), χ ≠ 1 →
      ∀ N a V W r X Z d e : ℕ, 0 < N →
        ‖∑ v ∈ (regime1VSection N a V W r X Z d e).filter (fun v => v.Coprime N),
          χ ((a*r*(v*(d*e)) : ℕ) : ZMod k)‖ ≤
          (N.divisors.card : ℝ) * (C * Real.sqrt k * Real.log (2*(k : ℝ))) := by
  obtain ⟨C,hC,hPV⟩ := regime1_coprime_polya_vinogradov
  refine ⟨C,hC,?_⟩
  intro k hk χ hχ N a V W r X Z d e hN
  obtain ⟨L,T,he⟩ := regime1VSection_interval N a V W r X Z d e
  rw [he]
  have hrw (v : ℕ) : a*r*(v*(d*e)) = (a*r*(d*e))*v := by ring
  simp only [hrw,Nat.cast_mul,map_mul,← mul_sum,norm_mul]
  calc
    _ ≤ 1 * 1 * (1*1) * ‖∑ v ∈ (Ioc L T).filter (fun v => v.Coprime N), χ (v : ZMod k)‖ := by
      gcongr <;> exact χ.norm_le_one _
    _ ≤ _ := by simpa only [one_mul] using hPV k χ hχ N L T hN

private def cmask (p : Prop) [Decidable p] : ℂ := if p then 1 else 0

private theorem complex_mask_sum {α : Type*} (S : Finset α) (P : α → Prop) [DecidablePred P]
    (f : α → ℂ) : ∑ i ∈ S.filter P, f i = ∑ i ∈ S, cmask (P i)*f i := by
  rw [sum_filter]
  exact sum_congr rfl fun i _ => by by_cases h : P i <;>
    simp only [cmask,h,ite_false,ite_true,zero_mul,one_mul]

private theorem cmask_and (p q : Prop) [Decidable p] [Decidable q] :
    cmask (p ∧ q) = cmask p * cmask q := by
  by_cases hp : p <;> simp only [cmask,hp,true_and,false_and,ite_true,ite_false,one_mul,zero_mul]

private theorem char_unit_mask {k : ℕ} [NeZero k] (χ : DirichletCharacter ℂ k) (s : ℕ) :
    cmask (s.Coprime k)*χ (s : ZMod k) = χ (s : ZMod k) := by
  by_cases hu : s.Coprime k
  · rw [show cmask (s.Coprime k) = 1 from ite_eq_left hu,one_mul]
  · rw [show cmask (s.Coprime k) = 0 from ite_eq_right hu,zero_mul]
    exact (χ.map_nonunit (fun h => hu ((ZMod.isUnit_iff_coprime _ _).mp h))).symm

private theorem divisor_cyclic {α : Type*} [AddCommMonoid α] (X : ℕ) (f : ℕ → ℕ → ℕ → α) :
    (∑ q ∈ Icc 1 X, ∑ v ∈ q.divisors, ∑ d ∈ (q/v).divisors, f v d ((q/v)/d)) =
      ∑ d ∈ Icc 1 X, ∑ e ∈ Icc 1 (X/d), ∑ v ∈ Icc 1 (X/(d*e)), f v d e := by
  calc
    _ = ∑ q ∈ Icc 1 X, ∑ m ∈ q.divisors, ∑ d ∈ m.divisors, f (q/m) d (m/d) := by
      refine sum_congr rfl fun q _ => ?_
      let g := fun v m : ℕ => ∑ d ∈ m.divisors, f v d (m/d)
      exact (Nat.sum_divisorsAntidiagonal g).symm.trans (Nat.sum_divisorsAntidiagonal' g)
    _ = ∑ m ∈ Icc 1 X, ∑ v ∈ Icc 1 (X/m), ∑ d ∈ m.divisors, f v d (m/d) :=
      regime1_triangle X (fun _ m v => ∑ d ∈ m.divisors, f v d (m/d))
    _ = ∑ m ∈ Icc 1 X, ∑ d ∈ m.divisors, ∑ v ∈ Icc 1 (X/m), f v d (m/d) :=
      sum_congr rfl fun _ _ => sum_comm
    _ = _ := regime1_triangle X (fun m d e => ∑ v ∈ Icc 1 (X/m), f v d e)

private def tripleChar (N a h U V W M r k : ℕ) (χ : DirichletCharacter ℂ k) (v d e : ℕ) : ℂ :=
  let q := v*(d*e)
  cmask ((N : ℝ)^(49/100 : ℝ) < (q : ℝ)) * cmask (a*r*q < N) *
  cmask (V ≤ v ∧ v ≤ W ∧ v.Coprime N) * cmask (M < (d*e)*r) *
  cmask (U < d ∧ U < e ∧ d.Coprime (h*N) ∧ e.Coprime (h*N) ∧
    (N : ℝ)^(47/100 : ℝ) < ((v*d : ℕ) : ℝ)) *
    (ArithmeticFunction.moebius d : ℂ) * (ArithmeticFunction.moebius e : ℂ) *
    χ ((a*r*q : ℕ) : ZMod k)

private theorem char_divisors (N a h U V W M R r k : ℕ) [NeZero k]
    (χ : DirichletCharacter ℂ k) :
    regime1CharacterSum N a h U V W M R r k χ =
      ∑ q ∈ Icc 1 ((N-1)/(a*R)), ∑ v ∈ q.divisors, ∑ d ∈ (q/v).divisors,
        tripleChar N a h U V W M r k χ v d ((q/v)/d) := by
  unfold regime1CharacterSum regime1Q regime1Weight regime1V A_fn
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_intCast,complex_mask_sum,sum_mul,mul_sum]
  refine sum_congr rfl fun q _ => sum_congr rfl fun v hv => sum_congr rfl fun d hd => ?_
  let e := (q/v)/d
  have hm : d*e = q/v := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  have hq : v*(d*e) = q := hm ▸ Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hv)
  have hcop : q.Coprime N ↔ v.Coprime N ∧ d.Coprime N ∧ e.Coprime N := by
    rw [← hq, Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_left]
  have hid (p : Prop) [Decidable p] : cmask p * cmask p = cmask p := by
    by_cases h : p <;> simp only [cmask,h,ite_true,ite_false,one_mul,zero_mul]
  have hve : cmask (q.Coprime N) = cmask (v.Coprime N) * (cmask (d.Coprime N) * cmask (e.Coprime N)) := by
    calc
      _ = cmask (v.Coprime N ∧ d.Coprime N ∧ e.Coprime N) := by simp only [cmask,hcop]
      _ = _ := by simp only [cmask_and]
  have ha := char_unit_mask χ (a*r*q)
  dsimp only [tripleChar]
  change _ = _ * χ ((a*r*(v*(d*e)) : ℕ) : ZMod k)
  rw [hq]
  simp only [cmask_and,hve,Nat.coprime_mul_iff_right]
  rw [show (d*(q/v/d)) = q/v from hm]
  linear_combination
    (cmask ((N : ℝ)^(49/100 : ℝ) < (q : ℝ))*cmask (a*r*q < N)*
      cmask (V ≤ v)*cmask (v ≤ W)*cmask (M < (q/v)*r)*cmask (U < d)*cmask (U < e)*
      cmask (d.Coprime h)*cmask (e.Coprime h)*cmask (d.Coprime N)*cmask (e.Coprime N)*
      cmask ((N : ℝ)^(47/100 : ℝ) < ((v*d : ℕ) : ℝ))*
      (ArithmeticFunction.moebius d : ℂ)*(ArithmeticFunction.moebius e : ℂ)) *
      (cmask (v.Coprime N)^2*ha + χ ((a*r*q : ℕ) : ZMod k)*hid (v.Coprime N))

private theorem v_fiber (N a h U V W M r X Z d e k : ℕ) (χ : DirichletCharacter ℂ k)
    (hd : 0 < d) (he : 0 < e) :
    (∑ v ∈ Icc 1 (X/(d*e)), tripleChar N a h U (max V (Z+1)) W M r k χ v d e) =
      cmask (M < (d*e)*r ∧ U < d ∧ U < e ∧ d.Coprime (h*N) ∧ e.Coprime (h*N)) *
        (ArithmeticFunction.moebius d : ℂ) * (ArithmeticFunction.moebius e : ℂ) *
        ∑ v ∈ (regime1VSection N a V W r X Z d e).filter (fun v => v.Coprime N),
          χ ((a*r*(v*(d*e)) : ℕ) : ZMod k) := by
  let P (v : ℕ) := (N : ℝ)^(49/100 : ℝ) < ((v*(d*e) : ℕ) : ℝ) ∧ a*r*(v*(d*e)) < N ∧
    (max V (Z+1) ≤ v ∧ v ≤ W ∧ v.Coprime N) ∧ (N : ℝ)^(47/100 : ℝ) < ((v*d : ℕ) : ℝ)
  have hs : (regime1VSection N a V W r X Z d e).filter (fun v => v.Coprime N) =
      (Icc 1 (X/(d*e))).filter P := by
    apply Finset.ext
    intro v
    simp only [regime1VSection, P, mem_filter,mem_Icc]
    constructor
    · rintro ⟨⟨⟨hlo,hhi⟩,hp,hq,hX,hN⟩,hc⟩
      exact ⟨⟨(Nat.succ_pos Z).trans_le ((le_max_right ..).trans hlo),
        (Nat.le_div_iff_mul_le (Nat.mul_pos hd he)).mpr hX⟩,hq,hN,⟨hlo,hhi,hc⟩,hp⟩
    · rintro ⟨⟨_,hX⟩,hq,hN,⟨hlo,hhi,hc⟩,hp⟩
      exact ⟨⟨⟨hlo,hhi⟩,hp,hq,(Nat.le_div_iff_mul_le (Nat.mul_pos hd he)).mp hX,hN⟩,hc⟩
  rw [hs,complex_mask_sum,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  dsimp only [tripleChar,P]
  simp only [cmask_and]; ring

theorem regime1_long_v_nonprincipal :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) [NeZero k] (χ : DirichletCharacter ℂ k), χ ≠ 1 →
      ∀ N a h U V W M R r Z : ℕ, 0 < N →
        let X := (N-1)/(a*R)
        ‖regime1CharacterSum N a h U (max V (Z+1)) W M R r k χ‖ ≤
          ((X/(Z+1) : ℕ) : ℝ) * (1+Real.log X) *
            ((N.divisors.card : ℝ) * (C * Real.sqrt k * Real.log (2*(k : ℝ)))) := by
  obtain ⟨C,hC,hPV⟩ := regime1VSection_character
  refine ⟨C,hC,?_⟩
  intro k hk χ hχ N a h U V W M R r Z hN X
  let T := X/(Z+1)
  let B := (N.divisors.card : ℝ)*(C*Real.sqrt k*Real.log (2*(k : ℝ)))
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast NeZero.pos k
  have hB : 0 ≤ B := by
    have hlog := Real.log_nonneg (show (1 : ℝ) ≤ 2*k by linarith)
    dsimp [B]; positivity
  let g (d e : ℕ) := ∑ v ∈ Icc 1 (X/(d*e)), tripleChar N a h U (max V (Z+1)) W M r k χ v d e
  have hμ (d : ℕ) : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
  have bound (d e : ℕ) (hd : 0 < d) (he : 0 < e) :
      ‖g d e‖ ≤ if d*e ≤ T then B else 0 := by
    dsimp only [g]; rw [v_fiber _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd he]
    by_cases hde : d*e ≤ T
    · rw [ite_eq_left hde]
      simp only [norm_mul]
      apply (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hPV k χ hχ N a V W r X Z d e hN)
      have hmask (p : Prop) [Decidable p] : ‖cmask p‖ ≤ 1 := by
        by_cases hp : p <;> simp only [cmask,hp,ite_true,ite_false,norm_one,norm_zero,zero_le_one,le_refl]
      exact (mul_le_of_le_one_left (norm_nonneg _) ((mul_le_of_le_one_left (norm_nonneg _)
        (hmask _)).trans (hμ d))).trans (hμ e)
    · have hset : regime1VSection N a V W r X Z d e = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro v hv
        obtain ⟨hI,_,_,hX,_⟩ := mem_filter.mp hv
        have hz := (le_max_right V (Z+1)).trans (mem_Icc.mp hI).1
        apply hde
        apply (Nat.le_div_iff_mul_le (Nat.succ_pos Z)).mpr
        rw [mul_comm]; exact (Nat.mul_le_mul_right (d*e) hz).trans hX
      simp only [hset,filter_empty,sum_empty,mul_zero,norm_zero,hde,ite_false,le_refl]
  rw [char_divisors, divisor_cyclic]
  change ‖∑ d ∈ Icc 1 X, ∑ e ∈ Icc 1 (X/d), g d e‖ ≤ _
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ d ∈ Icc 1 X, ((T : ℝ)/(d : ℝ))*B := by
      apply sum_le_sum
      intro d hd
      have hd' := (mem_Icc.mp hd).1
      apply (norm_sum_le _ _).trans
      apply (sum_le_sum (fun e he => bound d e hd' (mem_Icc.mp he).1)).trans
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hB
      have hsub : (Icc 1 (X/d)).filter (fun e => d*e ≤ T) ⊆ Icc 1 (T/d) := by
        intro e he
        exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp he).1).1,(Nat.le_div_iff_mul_le hd').mpr
          (by rw [mul_comm]; exact (mem_filter.mp he).2)⟩
      have hn : ((Icc 1 (X/d)).filter (fun e => d*e ≤ T)).card ≤ T/d := by
        simpa only [Nat.card_Icc,Nat.add_sub_cancel] using card_le_card hsub
      exact (by exact_mod_cast hn : (_ : ℝ) ≤ ((T/d : ℕ) : ℝ)).trans (Nat.cast_div_le ..)
    _ = (T : ℝ)*(∑ d ∈ Icc 1 X, (1 : ℝ)/d)*B := by
      simp only [mul_sum,sum_mul]; exact sum_congr rfl fun _ _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (harmonic_sum_le X)
      (Nat.cast_nonneg _)) hB

private theorem regime1_mertens_interval {C : ℝ} (hC : 0 < C)
    (hm : ∀ X : ℕ, |∑ n ∈ Icc 1 X, (ArithmeticFunction.moebius n : ℝ)| ≤ C*(X : ℝ)^(4/5 : ℝ))
    (D U E : ℕ) (hD : 0 < D) (hU : 0 < U) (s : Finset ℕ)
    (hs : ∀ n ∈ s, U < n ∧ n ≤ E)
    (hc : ∀ i ∈ s, ∀ j ∈ s, ∀ n, i ≤ n → n ≤ j → n ∈ s) :
    |∑ n ∈ s.filter (fun n => n.Coprime D), (ArithmeticFunction.moebius n : ℝ)| ≤
      2*C*(D.divisors.card : ℝ)^2*(E : ℝ)*(U : ℝ)^(-(1/5 : ℝ)) := by
  by_cases hn : s.Nonempty
  · let i := s.min' hn
    let j := s.max' hn
    have hi := min'_mem s hn
    have hj := max'_mem s hn
    have hiU : U < i := (hs i hi).1
    have hij : i ≤ j := min'_le s j hj
    have hjE := (hs j hj).2
    let f (n : ℕ) := if n.Coprime D then (ArithmeticFunction.moebius n : ℝ) else 0
    have hs' (n : ℕ) : n ∈ s ↔ i ≤ n ∧ n ≤ j :=
      ⟨fun h => ⟨min'_le s n h,le_max' s n h⟩,fun h => hc i hi j hj n h.1 h.2⟩
    have hset : Icc 1 j = Icc 1 (i-1) ∪ s := by
      ext n; simp only [mem_Icc,mem_union,hs']; omega
    have hd : Disjoint (Icc 1 (i-1)) s := disjoint_left.mpr fun n hn' hs' => by
      have hni := (mem_Icc.mp hn').2
      have hin : i ≤ n := min'_le s n hs'
      omega
    have hp (t : ℕ) (ht : t ≤ E) : |∑ n ∈ Icc 1 t,f n| ≤
        C*(D.divisors.card : ℝ)^2*(E : ℝ)^(4/5 : ℝ) := by
      dsimp only [f]; rw [← sum_filter]
      exact (mobiusCoprimePrefix_45 hC hm D t hD.ne').trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast ht) (by norm_num)) (by positivity))
    have re : (∑ n ∈ s, f n) = (∑ n ∈ Icc 1 j, f n)-(∑ n ∈ Icc 1 (i-1), f n) := by
      rw [hset,sum_union hd,add_sub_cancel_left]
    rw [sum_filter]
    change |∑ n ∈ s, f n| ≤ _
    rw [re,sub_eq_add_neg]
    apply (abs_add_le ..).trans
    rw [abs_neg]
    apply (add_le_add (hp _ hjE) (hp _ (by omega))).trans
    have hepos : (0 : ℝ) < E := by exact_mod_cast (show 0 < E by omega)
    have hscale : (E : ℝ)^(4/5 : ℝ) ≤ E*(U : ℝ)^(-(1/5 : ℝ)) := by
      calc
        _ = (E : ℝ)^1*(E : ℝ)^(-(1/5 : ℝ)) := by
          rw [← Real.rpow_natCast (E : ℝ) 1,← Real.rpow_add hepos]; norm_num
        _ ≤ _ := by
          rw [pow_one]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hU)
            (by exact_mod_cast (show U ≤ E by omega)) (by norm_num)) (Nat.cast_nonneg _)
    calc
      _ = (2*C*(D.divisors.card : ℝ)^2)*(E : ℝ)^(4/5 : ℝ) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hscale (by positivity)).trans_eq (by ring)
  · rw [not_nonempty_iff_eq_empty.mp hn,filter_empty,sum_empty,abs_zero]; positivity

private theorem regime1_hyperbola {α : Type*} [SeminormedAddCommGroup α] {X : ℕ}
    (f : ℕ → ℕ → α) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ v ∈ Icc 1 X, ∀ d ∈ Icc 1 (X/v), ‖f v d‖ ≤ ((X/v/d : ℕ) : ℝ)*B) :
    ‖∑ v ∈ Icc 1 X, ∑ d ∈ Icc 1 (X/v), f v d‖ ≤ (X : ℝ)*(1+Real.log X)^2*B := by
  have hL : 0 ≤ 1+Real.log X := by linarith [Real.log_natCast_nonneg X]
  have harm (u t : ℕ) (htX : t ≤ X) :
      ∑ n ∈ Icc 1 t, ((u/n : ℕ) : ℝ) ≤ (u : ℝ)*(1+Real.log X) := by
    calc
      _ ≤ ∑ n ∈ Icc 1 t, (u : ℝ)*((1 : ℝ)/n) := sum_le_sum fun n _ => by
        rw [mul_one_div]; exact Nat.cast_div_le ..
      _ ≤ ∑ n ∈ Icc 1 X, (u : ℝ)*((1 : ℝ)/n) :=
        sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right htX) (fun _ _ _ => by positivity)
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (harmonic_sum_le X) (Nat.cast_nonneg _)
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ v ∈ Icc 1 X, ((X/v : ℕ) : ℝ)*(1+Real.log X)*B := by
      refine sum_le_sum fun v hv => (norm_sum_le _ _).trans ((sum_le_sum (hf v hv)).trans ?_)
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (harm _ _ (Nat.div_le_self _ _)) hB
    _ ≤ _ := by
      rw [← sum_mul,← sum_mul]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (harm X X le_rfl) hL) hB).trans_eq (by ring)

private theorem regime1_char_one {k : ℕ} [NeZero k] (n : ℕ) :
    (1 : DirichletCharacter ℂ k) (n : ZMod k) = cmask (n.Coprime k) := by
  by_cases hn : n.Coprime k
  · rw [show cmask (n.Coprime k) = 1 from ite_eq_left hn]
    exact MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr hn)
  · rw [show cmask (n.Coprime k) = 0 from ite_eq_right hn]
    exact MulChar.map_nonunit _ (fun h => hn ((ZMod.isUnit_iff_coprime _ _).mp h))

theorem regime1_principal_mode {C : ℝ} (hC : 0 < C)
    (hm : ∀ X : ℕ, |∑ n ∈ Icc 1 X, (ArithmeticFunction.moebius n : ℝ)| ≤ C*(X : ℝ)^(4/5 : ℝ))
    (N a h U V W M R r k : ℕ) [NeZero k] (hN : 0 < N) (hh : 0 < h) (hU : 0 < U) :
    let X := (N-1)/(a*R)
    ‖regime1CharacterSum N a h U V W M R r k 1‖ ≤
      (X : ℝ)*(1+Real.log X)^2*(2*C*((h*N*k).divisors.card : ℝ)^2*(U : ℝ)^(-(1/5 : ℝ))) := by
  intro X
  let D := h*N*k
  let f := tripleChar N a h U V W M r k 1
  have hD : 0 < D := Nat.mul_pos (Nat.mul_pos hh hN) (NeZero.pos _)
  rw [char_divisors,regime1_triangle X
    (fun _ v m => ∑ d ∈ m.divisors, f v d (m/d))]
  have htri (v : ℕ) := regime1_triangle (X/v) (fun _ d e => f v d e)
  simp_rw [htri]
  apply regime1_hyperbola _ (by positivity)
  intro v hv d hd
  let T := X/v/d
  let S := (Icc 1 T).filter (fun e => U < e ∧ (N : ℝ)^(49/100 : ℝ) < ((v*(d*e) : ℕ) : ℝ) ∧
      M < (d*e)*r ∧ a*r*(v*(d*e)) < N)
  let p := (V ≤ v ∧ v ≤ W ∧ v.Coprime N) ∧ U < d ∧ d.Coprime (h*N) ∧
    (N : ℝ)^(47/100 : ℝ) < ((v*d : ℕ) : ℝ) ∧ (a*r*(v*d)).Coprime k
  have re : (∑ e ∈ Icc 1 T, f v d e) = cmask p * (ArithmeticFunction.moebius d : ℂ) *
      Complex.ofReal (∑ e ∈ S.filter (fun e => e.Coprime D), (ArithmeticFunction.moebius e : ℝ)) := by
    rw [Complex.ofReal_sum]
    simp only [S,complex_mask_sum,mul_sum,Complex.ofReal_intCast]
    refine sum_congr rfl fun e _ => ?_
    simp only [f,tripleChar,regime1_char_one,show a*r*(v*(d*e)) = a*r*(v*d)*e by ring]
    dsimp only [p,D]
    simp only [Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_left,cmask_and]; ring
  have hb := regime1_mertens_interval hC hm D U T hD hU S
    (fun e he => ⟨(mem_filter.mp he).2.1,(mem_Icc.mp (mem_filter.mp he).1).2⟩) (by
      intro i hi j hj n hin hnj
      obtain ⟨hiI,hiU,hiQ,hiM,_⟩ := mem_filter.mp hi
      obtain ⟨hjI,_,_,_,hjN⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hiI).1.trans hin,hnj.trans (mem_Icc.mp hjI).2⟩,
        hiU.trans_le hin,hiQ.trans_le (by exact_mod_cast Nat.mul_le_mul_left v (Nat.mul_le_mul_left d hin)),
        hiM.trans_le (Nat.mul_le_mul_right r (Nat.mul_le_mul_left d hin)),
        (Nat.mul_le_mul_left (a*r) (Nat.mul_le_mul_left v (Nat.mul_le_mul_left d hnj))).trans_lt hjN⟩)
  rw [re,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (hb.trans_eq (by dsimp only [D,T]; ring))
  rw [norm_mul,← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]
  have hμ : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
  by_cases hp : p
  · simpa only [cmask,hp,ite_true,norm_one,one_mul] using hμ
  · simp only [cmask,hp,ite_false,norm_zero,zero_mul,zero_le_one]

theorem regime1_short_v_full (hμ : regime1MaskedMuBudget) :
    ∃ C : ℝ, 0 < C ∧ ∀ N a h U V W M R r k Z : ℕ, 4 ≤ N → 0 < h → 0 < k →
      (Z : ℝ) ≤ (N : ℝ)^(1/5 : ℝ) →
      let X := (N-1)/(a*R)
      |regime1FullProgression N a h U V (min W Z) M R r k| ≤
        X*(1+Real.log X)^2*(C*((h*N).divisors.card : ℝ)*(1+Real.log N)*(N : ℝ)^(-(27/400 : ℝ))) := by
  obtain ⟨C,hC,hμ⟩ := hμ
  refine ⟨C,hC,?_⟩
  intro N a h U V W M R r k Z hN hh hk hZ X
  let D := h*N
  let f := regime1Triple N a h U V (min W Z) M r k
  have hN1 : 1 ≤ N := by omega
  have hD : 0 < D := Nat.mul_pos hh hN1
  have hNX : X ≤ N := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  have hL : 0 ≤ 1+Real.log N := by linarith [Real.log_natCast_nonneg N]
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN1
  rw [regime1FullProgression_eq_triples]
  change |∑ v ∈ Icc 1 X, ∑ d ∈ Icc 1 (X/v), ∑ e ∈ Icc 1 (X/v/d), f v d e| ≤ _
  simp_rw [regime1_exchange (X/_) (f _)]
  rw [← Real.norm_eq_abs]
  apply regime1_hyperbola _ (by positivity)
  intro v hv e he
  let E := X/v/e
  let m := a*r*v*e
  let S := (Icc 1 E).filter (fun d => U < d ∧ (N : ℝ)^(47/100 : ℝ) < ((v*d : ℕ) : ℝ) ∧
      (N : ℝ)^(49/100 : ℝ) < ((v*(d*e) : ℕ) : ℝ) ∧ M < (d*e)*r ∧ a*r*(v*(d*e)) < N)
  let good := V ≤ v ∧ v ≤ min W Z ∧ v.Coprime N ∧ U < e ∧ e.Coprime D
  have hx (d : ℕ) (hd : d ∈ Icc 1 E) :
      f v d e = if good then
        (if d ∈ S ∧ d.Coprime D ∧ (m*d) % k = N % k then (ArithmeticFunction.moebius d : ℝ) else 0) *
          (ArithmeticFunction.moebius e : ℝ) else 0 := by
    have hmul : a*r*(v*(d*e)) = m*d := by dsimp [m]; ring
    have iffmod (hlt : a*r*(v*(d*e)) < N) : (m*d) % k = N % k ↔ k ∣ N-a*r*(v*(d*e)) := by
      rw [← hmul]; exact Nat.modEq_iff_dvd' hlt.le
    have hi : d ∈ S ↔ U < d ∧ (N : ℝ)^(47/100 : ℝ) < ((v*d : ℕ) : ℝ) ∧
      (N : ℝ)^(49/100 : ℝ) < ((v*(d*e) : ℕ) : ℝ) ∧ M < (d*e)*r ∧ a*r*(v*(d*e)) < N := by
      simp only [S,mem_filter,hd,true_and]
    by_cases hlt : a*r*(v*(d*e)) < N
    · have hiff := iffmod hlt
      have comb (p q : Prop) [Decidable p] [Decidable q] (u v : ℝ) :
          (if p then (if q then u else 0)*v else 0) = (if p ∧ q then u*v else 0) := by
        by_cases hp : p <;> by_cases hq : q <;> simp [hp,hq]
      rw [comb]
      unfold f regime1Triple regime1Line
      refine ite_congr ?_ (fun _ => rfl) (fun _ => rfl)
      apply propext
      simp only [good,D,Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right,hi,hlt,hiff,true_and,and_true]
      constructor
      · rintro ⟨⟨⟨hvN,hdN,heN⟩,hq⟩,hk',⟨hvV,hvW,_⟩,hM,hdU,heU,hdh,heh,hp⟩
        exact ⟨⟨hvV,hvW,hvN,heU,heh,heN⟩,⟨hdU,hp,hq,hM⟩,⟨hdh,hdN⟩,hk'⟩
      · rintro ⟨⟨hvV,hvW,hvN,heU,heh,heN⟩,⟨hdU,hp,hq,hM⟩,⟨hdh,hdN⟩,hk'⟩
        exact ⟨⟨⟨hvN,hdN,heN⟩,hq⟩,hk',⟨hvV,hvW,hvN⟩,hM,hdU,heU,hdh,heh,hp⟩
    · have hn : d ∉ S := fun hs => hlt (hi.mp hs).2.2.2.2
      unfold f regime1Triple regime1Line
      simp only [hlt,hn,false_and,and_false,ite_false,zero_mul,ite_self]
  by_cases hg : good
  · let Qd := S.filter (fun d => d.Coprime D ∧ (m*d) % k = N % k)
    have hsub : Qd ⊆ Icc 1 E := (filter_subset _ _).trans (filter_subset _ _)
    have re : (∑ d ∈ Icc 1 E,f v d e) = (∑ d ∈ Qd,(ArithmeticFunction.moebius d : ℝ)) *
        (ArithmeticFunction.moebius e : ℝ) := by
      calc
        _ = ∑ d ∈ Qd, f v d e := (sum_subset hsub (fun d hd hn => by
          rw [hx d hd,ite_eq_left hg,ite_eq_right (fun hs => hn (mem_filter.mpr hs)),zero_mul])).symm
        _ = _ := by
          rw [sum_mul]; exact sum_congr rfl fun d hd => by
            rw [hx d (hsub hd),ite_eq_left hg,ite_eq_left (mem_filter.mp hd)]
    rw [re,Real.norm_eq_abs,abs_mul]
    have hme : |(ArithmeticFunction.moebius e : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := e)
    apply (mul_le_of_le_one_right (abs_nonneg _) hme).trans
    by_cases hs : S.Nonempty
    · obtain ⟨b,hb⟩ := hs
      obtain ⟨hI,_,hvbd,_,_,_⟩ := mem_filter.mp hb
      have hZ' : (v : ℝ) ≤ (N : ℝ)^(1/5 : ℝ) :=
        (by exact_mod_cast hg.2.1.trans (min_le_right W Z) : (v : ℝ) ≤ Z).trans hZ
      have hl := regime1_short_v_forces_long_d hN1 hZ' hvbd
      have hE : (N : ℝ)^(27/100 : ℝ) ≤ (E : ℝ) :=
        hl.le.trans (by exact_mod_cast (mem_Icc.mp hI).2)
      have hE1 := (mem_Icc.mp hI).1.trans (mem_Icc.mp hI).2
      have hnE : E ≤ N := (Nat.div_le_self _ _).trans ((Nat.div_le_self _ _).trans hNX)
      obtain ⟨l,t,ht,hset⟩ := regime1_convex_interval S E ⟨b,hb⟩
        (fun i hi => mem_Icc.mp (mem_filter.mp hi).1) (by
          intro i hi j hj n hin hnj
          obtain ⟨hiI,hiU,hiP,hiQ,hiM,_⟩ := mem_filter.mp hi
          obtain ⟨hjI,_,_,_,_,hjN⟩ := mem_filter.mp hj
          have hm' := Nat.mul_le_mul_right e hin
          exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hiI).1.trans hin,hnj.trans (mem_Icc.mp hjI).2⟩,
            hiU.trans_le hin,hiP.trans_le (by exact_mod_cast Nat.mul_le_mul_left v hin),
            hiQ.trans_le (by exact_mod_cast Nat.mul_le_mul_left v hm'),hiM.trans_le (Nat.mul_le_mul_right r hm'),
            (Nat.mul_le_mul_left (a*r) (Nat.mul_le_mul_left v (Nat.mul_le_mul_right e hnj))).trans_lt hjN⟩)
      unfold Qd; rw [hset]
      apply (hμ N E l t D k m N hN hE1 hnE ht hD hk).trans
      have hscale : (E : ℝ)^(3/4 : ℝ) ≤ E*(N : ℝ)^(-(27/400 : ℝ)) := by
        have hEp : (0 : ℝ) < E := by exact_mod_cast hE1
        calc
          _ = (E : ℝ)*(E : ℝ)^(-(1/4 : ℝ)) := by
            conv_rhs => lhs; rw [← Real.rpow_one (E : ℝ)]
            rw [← Real.rpow_add hEp]; norm_num
          _ ≤ (E : ℝ)*((N : ℝ)^(27/100 : ℝ))^(-(1/4 : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) hE (by norm_num)) (Nat.cast_nonneg _)
          _ = _ := by rw [← Real.rpow_mul hNR.le]; norm_num
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale (by positivity)) hL).trans_eq (by ring)
    · dsimp only [Qd]; rw [not_nonempty_iff_eq_empty.mp hs,filter_empty,sum_empty,abs_zero]; positivity
  · have hz := sum_eq_zero (s := Icc 1 E) (f := fun d => f v d e)
      (fun d hd => by rw [hx d hd,ite_eq_right hg])
    rw [hz,norm_zero]; positivity

theorem regime1FullProgression_cut (N a h U V W M R r k Z : ℕ) :
    regime1FullProgression N a h U V W M R r k =
      regime1FullProgression N a h U V (min W Z) M R r k +
      regime1FullProgression N a h U (max V (Z+1)) W M R r k := by
  unfold regime1FullProgression
  rw [← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  unfold regime1Weight regime1V
  simp only [filter_filter,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  simp only [le_min_iff,max_le_iff]
  by_cases hv : v ≤ Z
  · have hh : ¬ Z+1 ≤ v := by omega
    simp only [hv,hh,and_true,and_false,false_and,ite_false,add_zero]
  · have hh : Z+1 ≤ v := by omega
    simp only [hv,hh,and_true,and_false,false_and,ite_false,zero_add]

private theorem regime1_average_modes {N a h U V W M R r k : ℕ} [NeZero k] (hk : N.Coprime k)
    {E : ℝ} (hE : 0 ≤ E)
    (hχ : ∀ χ : DirichletCharacter ℂ k, χ ≠ 1 → ‖regime1CharacterSum N a h U V W M R r k χ‖ ≤ E) :
    |regime1FullProgression N a h U V W M R r k| ≤
      ‖regime1CharacterSum N a h U V W M R r k 1‖ / k.totient + E := by
  classical
  apply (regime1_full_le_character_average _ _ _ _ _ _ _ _ _ _ hk).trans
  let g (χ : DirichletCharacter ℂ k) := ‖regime1CharacterSum N a h U V W M R r k χ‖
  have hp : (0 : ℝ) < k.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos k)
  have hcard : Fintype.card (DirichletCharacter ℂ k) = k.totient := by
    rw [← Nat.card_eq_fintype_card]; exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ k
  have hrest := sum_le_sum (s := (univ : Finset (DirichletCharacter ℂ k)).erase 1)
    (f := g) (g := fun _ => E) fun χ h => hχ χ (mem_erase.mp h).1
  have hsize : ((univ : Finset (DirichletCharacter ℂ k)).erase 1).card ≤ k.totient :=
    (card_le_card (erase_subset _ _)).trans (by rw [card_univ,hcard])
  have hsum : ∑ χ, g χ ≤ g 1 + k.totient*E := by
    rw [← add_sum_erase (univ : Finset (DirichletCharacter ℂ k)) g (mem_univ 1)]
    rw [sum_const,nsmul_eq_mul] at hrest
    have hc' : (((univ : Finset (DirichletCharacter ℂ k)).erase 1).card : ℝ) ≤ k.totient := by exact_mod_cast hsize
    exact add_le_add_right (hrest.trans (mul_le_mul_of_nonneg_right hc' hE)) _
  apply (div_le_div_of_nonneg_right hsum hp.le).trans_eq
  dsimp only [g]; field_simp

theorem regime1_full_analytic_bound {C : ℝ} (hC : 0 < C)
    (hm : ∀ X : ℕ, |∑ n ∈ Icc 1 X, (ArithmeticFunction.moebius n : ℝ)| ≤ C*(X : ℝ)^(4/5 : ℝ))
    (hμ : regime1MaskedMuBudget) :
    ∃ B P : ℝ, 0 < B ∧ 0 < P ∧ ∀ N a h U V W M R r k : ℕ, 4 ≤ N → 0 < h → 0 < U →
      0 < k → N.Coprime k →
      let Z := ⌊(N : ℝ)^(1/5 : ℝ)⌋₊
      let X := (N-1)/(a*R)
      |regime1FullProgression N a h U V W M R r k| ≤
        X*(1+Real.log X)^2*(B*((h*N).divisors.card : ℝ)*(1+Real.log N)*(N : ℝ)^(-(27/400 : ℝ))) +
        X*(1+Real.log X)^2*(2*C*((h*N*k).divisors.card : ℝ)^2*(U : ℝ)^(-(1/5 : ℝ))) / k.totient +
        ((X/(Z+1) : ℕ) : ℝ) * (1+Real.log X) *
          ((N.divisors.card : ℝ) * (P * Real.sqrt k * Real.log (2*(k : ℝ)))) := by
  obtain ⟨B,hB,hs⟩ := regime1_short_v_full hμ
  obtain ⟨P,hP,hp⟩ := regime1_long_v_nonprincipal
  refine ⟨B,P,hB,hP,?_⟩
  intro N a h U V W M R r k hN hh hU hk hcop Z X
  have : NeZero k := ⟨hk.ne'⟩
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hL : 0 ≤ 1 + Real.log X := by linarith [Real.log_natCast_nonneg X]
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ 2*k by linarith)
  have hN' : 0 < N := by omega
  rw [regime1FullProgression_cut N a h U V W M R r k Z]
  apply (abs_add_le ..).trans
  have hshort := hs N a h U V W M R r k Z hN hh hk (Nat.floor_le (by positivity))
  have hlong := regime1_average_modes hcop (by positivity) (fun χ hχ =>
    hp k χ hχ N a h U V W M R r Z hN')
  have hmain := regime1_principal_mode hC hm N a h U (max V (Z+1)) W M R r k hN' hh hU
  exact (add_le_add hshort (hlong.trans (add_le_add_left
    (div_le_div_of_nonneg_right hmain (Nat.cast_nonneg k.totient)) _))).trans_eq (add_assoc ..).symm

theorem regime1_frozen_of_masked_mobius {C : ℝ} (hC : 0 < C)
    (hm : ∀ X : ℕ, |∑ n ∈ Icc 1 X, (ArithmeticFunction.moebius n : ℝ)| ≤ C*(X : ℝ)^(4/5 : ℝ))
    (hμ : regime1MaskedMuBudget) : frozenBound regime1CountAt := by
  obtain ⟨B,P,hB,hP,hf⟩ := regime1_full_analytic_bound hC hm hμ
  obtain ⟨A,hA,hbudget⟩ := regime1_log_divisor_envelope
  apply regime1_frozen_of_full (by norm_num : (0 : ℝ) < 1/1000)
  refine ⟨(B+4*C+P)*A^5,by positivity,4,le_rfl,?_⟩
  intro N hN _ a h V W R hr r _ _ k hk hks hcop
  let x : ℝ := N
  let X := (N-1)/(a*R)
  let U := ⌊x^(1/100 : ℝ)⌋₊
  let Z := ⌊x^(1/5 : ℝ)⌋₊
  let b := A*x^(1/100000 : ℝ)
  have hN1 : 1 ≤ N := by omega
  have hx : 1 ≤ x := by dsimp [x]; exact_mod_cast hN1
  have hp := zero_lt_one.trans_le hx
  have hkr : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hR : (0 : ℝ) < R := by exact_mod_cast hr.2.2.2.2.2.2.2.2.2.1
  have hu : 1 ≤ U := Nat.le_floor (Real.one_le_rpow hx (by norm_num))
  have hu' : (0 : ℝ) < U := by exact_mod_cast hu
  have hφ : (0 : ℝ) < k.totient := by exact_mod_cast Nat.totient_pos.mpr (show 0 < k by omega)
  obtain ⟨hb,hlog,ht⟩ := hbudget N hN1
  change 1 ≤ b at hb
  change 1+Real.log N ≤ b at hlog
  have hXn : X ≤ N := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  have hc : (X : ℝ) ≤ x/R := by
    rw [le_div_iff₀ hR]; dsimp only [x]
    exact_mod_cast ((Nat.mul_le_mul_left X (Nat.le_mul_of_pos_left R hr.1)).trans
      ((Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)) : X*R ≤ N)
  have hL : 0 ≤ 1+Real.log X := by linarith [Real.log_natCast_nonneg X]
  have hLX : 1+Real.log X ≤ b := by
    rcases Nat.eq_zero_or_pos X with hz | hz
    · simpa only [hz,Nat.cast_zero,Real.log_zero,add_zero] using hb
    · have h' : Real.log X ≤ Real.log N := Real.log_le_log (by exact_mod_cast hz) (by exact_mod_cast hXn)
      linarith
  have hkZ : (k : ℝ) ≤ x^(3/100 : ℝ) :=
    (by exact_mod_cast hks : (k : ℝ) ≤ (⌊x^(3/100 : ℝ)⌋₊ : ℕ)).trans (Nat.floor_le (by positivity))
  have hkn' : (k : ℝ) ≤ N := hkZ.trans (Real.rpow_le_self_of_one_le hx (by norm_num))
  have hkn : k ≤ N := by exact_mod_cast hkn'
  have hlk : Real.log (2*(k : ℝ)) ≤ b := by
    rw [Real.log_mul (by norm_num) hkr.ne']
    exact (add_le_add (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)] : Real.log 2 ≤ 1)
      (Real.log_le_log hkr (by exact_mod_cast hkn))).trans hlog
  have hhN : h ≤ N^15 := by
    have hln : Real.log N ≤ N := by linarith [Real.log_le_sub_one_of_pos hp]
    exact_mod_cast hr.2.2.2.2.2.1.trans (pow_le_pow_left₀ (Real.log_natCast_nonneg N) hln 15)
  have hpow : h*N*k ≤ N^20 := (Nat.mul_le_mul (Nat.mul_le_mul_right _ hhN) hkn).trans
    (by rw [show N^15*N*N=N^17 by ring]; exact Nat.pow_le_pow_right hN1 (by decide))
  have hτk : (k.divisors.card : ℝ) ≤ b := ht k (hkn.trans (Nat.le_self_pow (by decide) N))
  have hτN : (N.divisors.card : ℝ) ≤ b := ht N (Nat.le_self_pow (by decide) N)
  have hτD : ((h*N).divisors.card : ℝ) ≤ b := ht _ ((Nat.le_mul_of_pos_right _ (by omega : 0 < k)).trans hpow)
  have hτ := ht _ hpow
  change ((h*N*k).divisors.card : ℝ) ≤ b at hτ
  have hrat : (k : ℝ)/k.totient ≤ b := by
    apply (div_le_iff₀ hφ).mpr
    apply le_trans _ (mul_le_mul_of_nonneg_right hτk hφ.le)
    exact_mod_cast (calc
      k = ∑ n ∈ k.divisors, n.totient := (Nat.sum_totient _).symm
      _ ≤ ∑ _n ∈ k.divisors, k.totient := sum_le_sum fun n hn =>
        Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hn))
      _ = k.divisors.card*k.totient := by simp)
  have hus : x^(1/100 : ℝ) ≤ 2*(U : ℝ) := by
    have ht' := Nat.lt_floor_add_one (x^(1/100 : ℝ))
    change x^(1/100 : ℝ) < (U : ℝ)+1 at ht'
    have hu1 : (1 : ℝ) ≤ U := by exact_mod_cast hu
    linarith
  have huc : (U : ℝ)^(-(1/5 : ℝ)) ≤ 2*x^(-(1/500 : ℝ)) := by
    have hh := Real.rpow_le_rpow (by positivity) hus (by norm_num : (0 : ℝ) ≤ 1/5)
    rw [← Real.rpow_mul hp.le,Real.mul_rpow (by norm_num) hu'.le,
      show (1/100 : ℝ)*(1/5)=1/500 by norm_num] at hh
    have hh' := hh.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_self_of_one_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1/5 : ℝ) ≤ 1)) (by positivity))
    rw [Real.rpow_neg hu'.le,Real.rpow_neg hp.le,← one_div,← div_eq_mul_inv]
    rwa [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have hs : x^(-(27/400 : ℝ))*(k : ℝ) ≤ x^(-(1/500 : ℝ)) :=
    (mul_le_mul_of_nonneg_left hkZ (by positivity)).trans (by
      rw [← Real.rpow_add hp]
      exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num))
  have hcut : ((X/(Z+1) : ℕ) : ℝ) ≤ (x/R)*x^(-(1/5 : ℝ)) := by
    rw [Real.rpow_neg hp.le,← div_eq_mul_inv]
    apply (Nat.cast_div_le ..).trans
    gcongr
    push_cast; exact (Nat.lt_floor_add_one _).le
  have hpvs : x^(-(1/5 : ℝ))*Real.sqrt k*k ≤ x^(-(1/500 : ℝ)) := by
    calc
      _ ≤ x^(-(1/5 : ℝ))*x^(3/100 : ℝ)*x^(3/100 : ℝ) := by gcongr; exact (Real.sqrt_le_self_iff.mpr (Or.inr hk1)).trans hkZ
      _ ≤ _ := by rw [← Real.rpow_add hp,← Real.rpow_add hp]; exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hh := hf N a h U V W ⌊x^(11/20 : ℝ)⌋₊ R r k hN hr.2.1 hu (by omega)
    (Nat.coprime_mul_iff_right.mp hcop).2.symm
  apply (le_div_iff₀ hkr).mpr
  apply (mul_le_mul_of_nonneg_right hh hkr.le).trans
  dsimp only at hh ⊢
  rw [add_mul,add_mul]
  let F := (x/R)*b^5*x^(-(1/500 : ℝ))
  have hb4 : b^4 ≤ b^5 := pow_le_pow_right₀ hb (by decide : 4 ≤ 5)
  have hb3 : b^3 ≤ b^5 := pow_le_pow_right₀ hb (by decide : 3 ≤ 5)
  have hlog2 := Real.log_nonneg (show (1 : ℝ) ≤ 2*k by linarith)
  have hh₁ : (X : ℝ)*(1+Real.log X)^2*(B*((h*N).divisors.card : ℝ)*(1+Real.log N)*x^(-(27/400 : ℝ)))*k ≤ B*F := by
    calc
      _ = B*X*(1+Real.log X)^2*((h*N).divisors.card : ℝ)*(1+Real.log N)*(x^(-(27/400 : ℝ))*k) := by ring
      _ ≤ B*(x/R)*b^2*b*b*x^(-(1/500 : ℝ)) := by gcongr
      _ ≤ _ := by dsimp only [F]; calc
        _ = B*(x/R)*b^4*x^(-(1/500 : ℝ)) := by ring
        _ ≤ _ := by rw [← mul_assoc,← mul_assoc]; gcongr
  have hh₂ : (X : ℝ)*(1+Real.log X)^2*(2*C*((h*N*k).divisors.card : ℝ)^2*(U : ℝ)^(-(1/5 : ℝ))) / k.totient*k ≤ 4*C*F := by
    calc
      _ = 2*C*X*(1+Real.log X)^2*((h*N*k).divisors.card : ℝ)^2*(U : ℝ)^(-(1/5 : ℝ))*((k : ℝ)/k.totient) := by ring
      _ ≤ 2*C*(x/R)*b^2*b^2*(2*x^(-(1/500 : ℝ)))*b := by gcongr
      _ = _ := by dsimp only [F]; ring
  have hh₃ : ((X/(Z+1) : ℕ) : ℝ)*(1+Real.log X)*((N.divisors.card : ℝ)*(P*Real.sqrt k*Real.log (2*(k : ℝ))))*k ≤ P*F := by
    calc
      _ ≤ ((x/R)*x^(-(1/5 : ℝ)))*b*(b*(P*Real.sqrt k*b))*k := by gcongr
      _ = P*(x/R)*b^3*(x^(-(1/5 : ℝ))*Real.sqrt k*k) := by ring
      _ ≤ P*(x/R)*b^5*x^(-(1/500 : ℝ)) := by gcongr
      _ = _ := by dsimp only [F]; ring
  apply (add_le_add (add_le_add hh₁ hh₂) hh₃).trans
  calc
    _ = ((B+4*C+P)*A^5*(x/R))*(((x^(1/100000 : ℝ))^5)*x^(-(1/500 : ℝ))) := by dsimp only [F,b]; ring
    _ ≤ _ := by
      rw [← Real.rpow_natCast (x^(1/100000 : ℝ)) 5,← Real.rpow_mul hp.le,← Real.rpow_add hp]
      apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by norm_num)) (by positivity)

theorem regime1_frozen_of_expsum (H : regime1ExpsumEnvelope) : frozenBound regime1CountAt := by
  have h := regime1_mask_of_expsum H
  obtain ⟨C,hC,hh⟩ := regime1_mask_of_expsum H
  apply regime1_frozen_of_masked_mobius (C := 24*C) (by positivity) _ h
  intro X
  rcases Nat.eq_zero_or_pos X with rfl | hx
  · norm_num
  have hX : (1 : ℝ) ≤ X := by exact_mod_cast hx
  have hp : (0 : ℝ) < X := by exact_mod_cast hx
  have hu := hh (4*X) X 0 X 1 1 0 0 (by omega) hx (by omega) le_rfl (by decide) (by decide)
  have hs : (Ioc 0 X).filter (fun n => n.Coprime 1 ∧ 0*n % 1 = 0 % 1) = Icc 1 X := by
    rw [filter_true_of_mem (fun n _ => ⟨Nat.coprime_one_right n,by simp⟩)]
    ext n; simp only [mem_Ioc,mem_Icc]; omega
  simp only [hs,Nat.divisors_one,
    card_singleton,Nat.cast_one,mul_one,Nat.cast_mul,Nat.cast_ofNat] at hu
  have ht := log_le_inv_mul_rpow (1/20) (by norm_num) hX
  have h4 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<4)
  rw [Real.log_mul (by norm_num) hp.ne'] at hu
  have hl := Real.one_le_rpow hX (by norm_num : (0 : ℝ) ≤ 1/20)
  apply hu.trans
  calc
    _ ≤ C*(X : ℝ)^(3/4 : ℝ)*(24*(X : ℝ)^(1/20 : ℝ)) := by gcongr; linarith
    _ = _ := by rw [mul_mul_mul_comm,← Real.rpow_add hp,
      show (3/4 : ℝ)+1/20=4/5 by norm_num,mul_comm C 24]

end

end GoldbachDenseDivisors
