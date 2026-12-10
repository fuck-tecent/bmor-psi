import Mathlib.NumberTheory.Divisors
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/- Original component Conjectures.Goldbach.KcShiftLem31DivisorProgression.
Source SHA256 59e8abe096936972813ddefc1eb363e258558072a39a180cb73db0856cac1056; Git blob f8834d02ebfea0b7fe4c4a7d4f61aeca030da448.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

namespace Conjectures.Goldbach
namespace KcDivisorProgressionAux

-- The four-factor encoding here is the elementary gcd/lcm argument used
-- also for the companion coprime progression estimate. It is included
-- privately to keep this theorem independent of any platform-side proof.

private abbrev Triple := ℕ × ℕ × ℕ
private abbrev Quad := ℕ × ℕ × ℕ × ℕ

private def tprod (t : Triple) : ℕ := t.1 * t.2.1 * t.2.2

private def triples (N : ℕ) : Finset Triple :=
  (Finset.Icc 1 N) ×ˢ ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N))

private def smallTriples (N n : ℕ) : Finset Triple :=
  (triples N).filter fun t => tprod t ∣ n ∧ tprod t ^ 4 ≤ n ^ 3

private def encode (n : ℕ) (uv : ℕ × ℕ) : Quad :=
  (uv.1.gcd uv.2, uv.1 / (uv.1.gcd uv.2), uv.2 / (uv.1.gcd uv.2),
    n / (uv.1.lcm uv.2))

private def pack (a b c d : ℕ) : ℕ × Triple :=
  if b ≤ a ∧ c ≤ a ∧ d ≤ a then (0, d, b, c)
  else if a ≤ b ∧ c ≤ b ∧ d ≤ b then (1, a, d, c)
  else if a ≤ c ∧ b ≤ c ∧ d ≤ c then (2, a, b, d)
  else (3, a, b, c)

private def unpack (n : ℕ) (p : ℕ × Triple) : Quad :=
  let (a,b,c) := p.2
  let d := n / tprod p.2
  if p.1 = 0 then (d,b,c,a)
  else if p.1 = 1 then (a,d,c,b)
  else if p.1 = 2 then (a,b,d,c)
  else (a,b,c,d)

private theorem goodTriple {N n a b c d : ℕ}
    (hN : n ≤ N) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : a*b*c*d = n) (had : a ≤ d) (hbd : b ≤ d) (hcd : c ≤ d) :
    (a,b,c) ∈ smallTriples N n ∧ n / tprod (a,b,c) = d := by
  have hn : 0 < n := he ▸ Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha hb) hc) hd
  have hdiv : a*b*c ∣ n := ⟨d, he.symm⟩
  have hda : a ∣ n := ((Nat.dvd_mul_right a b).trans (Nat.dvd_mul_right (a*b) c)).trans hdiv
  have hdb : b ∣ n := ((Nat.dvd_mul_left b a).trans (Nat.dvd_mul_right (a*b) c)).trans hdiv
  have hdc : c ∣ n := (Nat.dvd_mul_left c (a*b)).trans hdiv
  have hprod : a*b*c ≤ d^3 := by
    calc
      a*b*c ≤ d*d*d := Nat.mul_le_mul (Nat.mul_le_mul had hbd) hcd
      _ = d^3 := by ring
  have hpow : (a*b*c)^4 ≤ n^3 := by
    calc
      (a*b*c)^4 = (a*b*c)^3*(a*b*c) := by ring
      _ ≤ (a*b*c)^3*d^3 := Nat.mul_le_mul_left _ hprod
      _ = n^3 := by rw [← he]; ring
  refine ⟨?_, ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨ha, (Nat.le_of_dvd hn hda).trans hN⟩,
       Finset.mem_product.mpr
         ⟨Finset.mem_Icc.mpr ⟨hb, (Nat.le_of_dvd hn hdb).trans hN⟩,
          Finset.mem_Icc.mpr ⟨hc, (Nat.le_of_dvd hn hdc).trans hN⟩⟩⟩,
      hdiv, hpow⟩
  · rw [← he]
    exact Nat.mul_div_cancel_left d (Nat.mul_pos (Nat.mul_pos ha hb) hc)

private theorem pack_spec {N n a b c d : ℕ}
    (hN : n ≤ N) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : a*b*c*d = n) :
    pack a b c d ∈ (Finset.range 4) ×ˢ smallTriples N n ∧
      unpack n (pack a b c d) = (a,b,c,d) := by
  rw [pack]
  split <;> rename_i h₁
  · obtain ⟨h, hm⟩ := goodTriple hN hd hb hc ha
      (show d*b*c*a = n by rw [← he]; ring) h₁.2.2 h₁.1 h₁.2.1
    simp [h, unpack, hm]
  split <;> rename_i h₂
  · obtain ⟨h, hm⟩ := goodTriple hN ha hd hc hb
      (show a*d*c*b = n by rw [← he]; ring) h₂.1 h₂.2.2 h₂.2.1
    simp [h, unpack, hm]
  split <;> rename_i h₃
  · obtain ⟨h, hm⟩ := goodTriple hN ha hb hd hc
      (show a*b*d*c = n by rw [← he]; ring) h₃.1 h₃.2.1 h₃.2.2
    simp [h, unpack, hm]
  · obtain ⟨h, hm⟩ := goodTriple hN ha hb hc hd he
      (by omega) (by omega) (by omega)
    simp [h, unpack, hm]

private theorem card_divisors_sq_le {N n : ℕ} (hn : 0 < n) (hN : n ≤ N) :
    n.divisors.card ^ 2 ≤ 4*(smallTriples N n).card := by
  let D := n.divisors ×ˢ n.divisors
  let f : ℕ × ℕ → ℕ × Triple := fun uv =>
    let q := encode n uv
    pack q.1 q.2.1 q.2.2.1 q.2.2.2
  have key (uv : ℕ × ℕ) (huv : uv ∈ D) :
      f uv ∈ (Finset.range 4) ×ˢ smallTriples N n ∧
      unpack n (f uv) = encode n uv := by
    have hu := (Nat.mem_divisors.mp (Finset.mem_product.mp huv).1).1
    have hv := (Nat.mem_divisors.mp (Finset.mem_product.mp huv).2).1
    have hup := Nat.pos_of_dvd_of_pos hu hn
    have hvp := Nat.pos_of_dvd_of_pos hv hn
    let g := uv.1.gcd uv.2
    let l := uv.1.lcm uv.2
    have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hup
    have hl : 0 < l := Nat.lcm_pos hup hvp
    have hgu : g ∣ uv.1 := Nat.gcd_dvd_left _ _
    have hgv : g ∣ uv.2 := Nat.gcd_dvd_right _ _
    have hld : l ∣ n := Nat.lcm_dvd hu hv
    have hu' : g*(uv.1/g) = uv.1 := Nat.mul_div_cancel' hgu
    have hv' : g*(uv.2/g) = uv.2 := Nat.mul_div_cancel' hgv
    have hl' : g*(uv.1/g)*(uv.2/g) = l := by
      apply Nat.eq_of_mul_eq_mul_left hg
      calc
        g*(g*(uv.1/g)*(uv.2/g)) = (g*(uv.1/g))*(g*(uv.2/g)) := by ring
        _ = uv.1*uv.2 := by rw [hu', hv']
        _ = g*l := (Nat.gcd_mul_lcm _ _).symm
    exact pack_spec hN hg (Nat.div_pos (Nat.le_of_dvd hup hgu) hg)
      (Nat.div_pos (Nat.le_of_dvd hvp hgv) hg)
      (Nat.div_pos (Nat.le_of_dvd hn hld) hl)
      (show g*(uv.1/g)*(uv.2/g)*(n/l) = n by rw [hl']; exact Nat.mul_div_cancel' hld)
  have hcard := Finset.card_le_card_of_injOn f
      (s := D) (t := (Finset.range 4) ×ˢ smallTriples N n)
      (fun uv huv => (key uv huv).1) ?_
  · simpa [D,pow_two] using hcard
  · intro uv huv uv' huv' he
    have eqn : encode n uv = encode n uv' := (key uv huv).2.symm.trans <|
      (congrArg (unpack n) he).trans (key uv' huv').2
    let recover : Quad → ℕ × ℕ := fun t => (t.1*t.2.1,t.1*t.2.2.1)
    have recovers (z : ℕ × ℕ) : recover (encode n z) = z := by
      apply Prod.ext
      · exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
      · exact Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    simpa only [recovers] using congrArg recover eqn

private theorem smallMul_le {N l a : ℕ} (hN : 1 ≤ N)
    (hl : l^8 ≤ N) (ha : a^4 ≤ N^3) : a*l ≤ N := by
  apply (Nat.pow_le_pow_iff_left (n := 8) (by decide)).mp
  have h₁ : a^8 ≤ N^6 := by
    calc
      a^8 = a^4*a^4 := by ring
      _ ≤ N^3*N^3 := Nat.mul_le_mul ha ha
      _ = N^6 := by ring
  calc
    (a*l)^8 = a^8*l^8 := mul_pow _ _ _
    _ ≤ N^6*N := Nat.mul_le_mul h₁ hl
    _ = N^7*1 := by ring
    _ ≤ N^7*N := Nat.mul_le_mul_left _ hN
    _ = N^8 := by ring

private theorem harmonic_le (n : ℕ) (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Icc 1 n, (j : ℝ)⁻¹ ≤ 1+Real.log (n : ℝ) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hz : n = 0
    · subst n
      simp
    have hnp : 0 < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hz)
    have hn1p : 0 < (n : ℝ)+1 := by linarith
    have he := Real.log_le_sub_one_of_pos (div_pos hnp hn1p)
    rw [Real.log_div hnp.ne' hn1p.ne', div_sub_one hn1p.ne'] at he
    have hr : ((n : ℝ)-((n : ℝ)+1))/((n : ℝ)+1) = -((n : ℝ)+1)⁻¹ := by
      rw [show (n : ℝ)-((n : ℝ)+1) = -1 by ring, neg_div, one_div]
    rw [hr] at he
    rw [Finset.sum_Icc_succ_top (by omega),Nat.cast_succ]
    linarith [ih (by omega)]


private def congruent (N l : ℕ) (z : ℤ) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun x => (x : ℤ) % (l : ℤ) = z % (l : ℤ)

-- After the retained triple product a is fixed, divide n by a. Cancelling
-- a in the congruence leaves one residue class modulo l / gcd(l,a).
private theorem general_fibre_bound {N l : ℕ} (hN : 1 ≤ N) (hl : 0 < l)
    (hpow : l^8 ≤ N) (z : ℤ) {t : Triple} (ht : t ∈ triples N) :
    (({u ∈ congruent N l z | t ∈ smallTriples N u} : Finset ℕ).card : ℝ) ≤
      2*((N : ℝ)/(l : ℝ))*((l.gcd (tprod t) : ℝ)/(tprod t : ℝ)) := by
  let a := tprod t
  let g := l.gcd a
  let m := l/g
  let S : Finset ℕ := {u ∈ congruent N l z | t ∈ smallTriples N u}
  have hpa : 0 < a := by
    obtain ⟨h1,h23⟩ := Finset.mem_product.mp ht
    obtain ⟨h2,h3⟩ := Finset.mem_product.mp h23
    exact Nat.mul_pos (Nat.mul_pos (Finset.mem_Icc.mp h1).1 (Finset.mem_Icc.mp h2).1)
      (Finset.mem_Icc.mp h3).1
  have hpg : 0 < g := Nat.gcd_pos_of_pos_left _ hl
  have hgd : g ∣ l := Nat.gcd_dvd_left _ _
  have hpm : 0 < m := Nat.div_pos (Nat.le_of_dvd hl hgd) hpg
  have hgm : g*m = l := Nat.mul_div_cancel' hgd
  have hrpa : (0 : ℝ) < (a : ℝ) := by exact_mod_cast hpa
  have hrpg : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hpg
  have hrpm : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hpm
  have hrpl : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  change (S.card : ℝ) ≤ 2*((N : ℝ)/(l : ℝ))*((g : ℝ)/(a : ℝ))
  by_cases he : S.Nonempty
  · have member (u : ℕ) (hu : u ∈ S) :
        u ≤ N ∧ (u : ℤ) % (l : ℤ) = z % (l : ℤ) ∧ a ∣ u ∧ a^4 ≤ u^3 := by
      obtain ⟨hc,ht⟩ := Finset.mem_filter.mp hu
      exact ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1).2,
        (Finset.mem_filter.mp hc).2, (Finset.mem_filter.mp ht).2⟩
    obtain ⟨u,hu⟩ := he
    have haq : a*l ≤ N := smallMul_le hN hpow
      ((member u hu).2.2.2.trans (Nat.pow_le_pow_left (member u hu).1 _))
    have hma : a*m ≤ N := (Nat.mul_le_mul_left _ (Nat.div_le_self _ _)).trans haq
    have hcard : S.card ≤ N/(a*m)+1 := by
      rw [← Finset.card_range (N/(a*m)+1)]
      apply Finset.card_le_card_of_injOn (fun u : ℕ => (u/a)/m)
      · intro u hu
        apply Finset.mem_range.mpr
        change u/a/m < N/(a*m)+1
        rw [Nat.div_div_eq_div_mul]
        exact Nat.lt_succ_of_le (Nat.div_le_div_right (member u hu).1)
      · intro i hi j hj hdiv
        have e₁ : a*(i/a) = i := Nat.mul_div_cancel' (member i hi).2.2.1
        have e₂ : a*(j/a) = j := Nat.mul_div_cancel' (member j hj).2.2.1
        have hmod0 : i ≡ j [MOD l] := by
          change i % l = j % l
          apply Int.natCast_inj.mp
          rw [Int.natCast_emod,Int.natCast_emod,(member i hi).2.1,(member j hj).2.1]
        have hmod1 : (i/a) ≡ (j/a) [MOD m] := Nat.ModEq.cancel_left_div_gcd hl
          (show a*(i/a) ≡ a*(j/a) [MOD l] by rw [e₁,e₂]; exact hmod0)
        have e₃ := Nat.div_add_mod (i/a) m
        have e₄ := Nat.div_add_mod (j/a) m
        change (i/a) % m = (j/a) % m at hmod1
        change (i/a)/m = (j/a)/m at hdiv
        rw [hmod1,hdiv] at e₃
        exact e₁.symm.trans ((congrArg (a*·) (e₃.symm.trans e₄)).trans e₂)
    have hdiv1 : (1 : ℝ) ≤ (N : ℝ)/((a : ℝ)*(m : ℝ)) := by
      apply (le_div_iff₀ (mul_pos hrpa hrpm)).mpr
      rw [one_mul, ← Nat.cast_mul]
      exact_mod_cast hma
    have hglm : (g : ℝ)*(m : ℝ) = (l : ℝ) := by exact_mod_cast hgm
    calc
      (S.card : ℝ) ≤ (↑(N/(a*m)) : ℝ)+1 := by exact_mod_cast hcard
      _ ≤ (N : ℝ)/((a : ℝ)*(m : ℝ))+1 := by
        gcongr
        rw [← Nat.cast_mul]
        exact Nat.cast_div_le
      _ ≤ (N : ℝ)/((a : ℝ)*(m : ℝ))+(N : ℝ)/((a : ℝ)*(m : ℝ)) :=
        by linarith
      _ = 2*((N : ℝ)/(l : ℝ))*((g : ℝ)/(a : ℝ)) := by
        rw [← hglm]
        field_simp
        ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp he]
    simp
    positivity

private noncomputable def coordWeight (d x : ℕ) : ℝ := if d ∣ x then (d : ℝ)/(x : ℝ) else 0

private theorem coordWeight_nonneg (d x : ℕ) : 0 ≤ coordWeight d x := by
  unfold coordWeight
  split <;> positivity

private theorem sum_coordWeight_le {d N : ℕ} (hd : 0 < d) :
    ∑ x ∈ Finset.Icc 1 N, coordWeight d x ≤ ∑ x ∈ Finset.Icc 1 N, (x : ℝ)⁻¹ := by
  let V := (Finset.Icc 1 N).filter fun x => d ∣ x
  have hw : ∀ x ∈ V, (d : ℝ)/(x : ℝ) = ((x/d : ℕ) : ℝ)⁻¹ := by
    intro x hx
    rw [Nat.cast_div (Finset.mem_filter.mp hx).2 (by exact_mod_cast hd.ne'), inv_div]
  have hi : Set.InjOn (fun x : ℕ => x/d) ↑V := by
    intro x hx y hy he
    change x/d = y/d at he
    have hx' := Nat.mul_div_cancel' (Finset.mem_filter.mp hx).2
    have hy' := Nat.mul_div_cancel' (Finset.mem_filter.mp hy).2
    exact hx'.symm.trans ((congrArg (d*·) he).trans hy')
  have hsu : V.image (fun x : ℕ => x/d) ⊆ Finset.Icc 1 N := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    have hxm := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
    exact Finset.mem_Icc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd hxm.1 (Finset.mem_filter.mp hx).2) hd,
        (Nat.div_le_self _ _).trans hxm.2⟩
  calc
    _ = ∑ x ∈ V, (d : ℝ)/(x : ℝ) := (Finset.sum_filter _ _).symm
    _ = ∑ x ∈ V, ((x/d : ℕ) : ℝ)⁻¹ := Finset.sum_congr rfl hw
    _ = ∑ x ∈ V.image (fun x : ℕ => x/d), (x : ℝ)⁻¹ := (Finset.sum_image (f := fun x : ℕ => (x : ℝ)⁻¹) hi).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsu (fun x _ _ => by positivity)

private abbrev Split := (_d₁ : ℕ) × (_d₂ : ℕ) × ℕ

private def splits (l : ℕ) : Finset Split :=
  l.divisors.sigma fun a => (l/a).divisors.sigma fun b => (l/(a*b)).divisors

private noncomputable def splitWeight (d : Split) (t : Triple) : ℝ :=
  coordWeight d.1 t.1 * (coordWeight d.2.1 t.2.1 * coordWeight d.2.2 t.2.2)

private theorem splitWeight_nonneg (d : Split) (t : Triple) : 0 ≤ splitWeight d t :=
  mul_nonneg (coordWeight_nonneg _ _) (mul_nonneg (coordWeight_nonneg _ _) (coordWeight_nonneg _ _))

private theorem split_card (l : ℕ) :
    ((splits l).card : ℝ) =
      ∑ d₁ ∈ l.divisors, ∑ d₂ ∈ (l/d₁).divisors, (((l/(d₁*d₂)).divisors).card : ℝ) := by
  simp [splits,Finset.card_sigma, Nat.cast_sum]

private theorem sum_triple_weights (N : ℕ) (f g h : ℕ → ℝ) :
    ∑ t ∈ triples N, f t.1*(g t.2.1*h t.2.2) =
      (∑ a ∈ Finset.Icc 1 N, f a)*((∑ b ∈ Finset.Icc 1 N, g b)*(∑ c ∈ Finset.Icc 1 N, h c)) := by
  simp_rw [triples, Finset.sum_product, ← Finset.mul_sum, ← Finset.sum_mul]

private theorem split_harmonic_le {N l : ℕ} {d : Split} (hd : d ∈ splits l) :
    ∑ t ∈ triples N, splitWeight d t ≤ (∑ x ∈ Finset.Icc 1 N, (x : ℝ)⁻¹)^3 := by
  have hm := Finset.mem_sigma.mp hd
  have hn := Finset.mem_sigma.mp hm.2
  have ha : 0 < d.1 := Nat.pos_of_mem_divisors hm.1
  have hb : 0 < d.2.1 := Nat.pos_of_mem_divisors hn.1
  have hc : 0 < d.2.2 := Nat.pos_of_mem_divisors hn.2
  unfold splitWeight
  rw [sum_triple_weights]
  calc
    _ ≤ (∑ x ∈ Finset.Icc 1 N, (x : ℝ)⁻¹) *
        ((∑ x ∈ Finset.Icc 1 N, (x : ℝ)⁻¹) * (∑ x ∈ Finset.Icc 1 N, (x : ℝ)⁻¹)) := by
      apply mul_le_mul
      · exact sum_coordWeight_le ha
      · apply mul_le_mul
        · exact sum_coordWeight_le hb
        · exact sum_coordWeight_le hc
        · exact Finset.sum_nonneg fun x _ => coordWeight_nonneg _ _
        · exact Finset.sum_nonneg fun x _ => inv_nonneg.mpr (Nat.cast_nonneg x)
      · exact mul_nonneg
          (Finset.sum_nonneg fun x _ => coordWeight_nonneg _ _)
          (Finset.sum_nonneg fun x _ => coordWeight_nonneg _ _)
      · exact Finset.sum_nonneg fun x _ => inv_nonneg.mpr (Nat.cast_nonneg x)
    _ = _ := by ring

-- Charge the gcd to one split in the exact three nested divisor ranges.
private theorem gcd_weight_le {l : ℕ} (hl : 0 < l) (t : Triple) :
    (l.gcd (tprod t) : ℝ)/(tprod t : ℝ) ≤ ∑ d ∈ splits l, splitWeight d t := by
  let g := l.gcd (tprod t)
  have hgl : g ∣ l := Nat.gcd_dvd_left _ _
  obtain ⟨ab,c,hab,hc,hg⟩ := exists_dvd_and_dvd_of_dvd_mul
    (Nat.gcd_dvd_right l (tprod t) : g ∣ (t.1*t.2.1)*t.2.2)
  obtain ⟨a,b,ha,hb,hab'⟩ := exists_dvd_and_dvd_of_dvd_mul hab
  have hg' : g = a*b*c := hg.trans (congrArg (·*c) hab')
  have hprod : a*b*c ∣ l := hg' ▸ hgl
  have habL : a*b ∣ l := (Nat.dvd_mul_right _ _).trans hprod
  have haL : a ∣ l := (Nat.dvd_mul_right _ _).trans habL
  have hbL : b ∣ l/a := (Nat.dvd_div_iff_mul_dvd haL).mpr habL
  have hcL : c ∣ l/(a*b) := (Nat.dvd_div_iff_mul_dvd habL).mpr hprod
  have hq₁ : 0 < l/a := Nat.div_pos (Nat.le_of_dvd hl haL) (Nat.pos_of_dvd_of_pos haL hl)
  have hq₂ : 0 < l/(a*b) :=
    Nat.div_pos (Nat.le_of_dvd hl habL) (Nat.pos_of_dvd_of_pos habL hl)
  let d : Split := ⟨a,b,c⟩
  have hd : d ∈ splits l := Finset.mem_sigma.mpr
    ⟨Nat.mem_divisors.mpr ⟨haL,hl.ne'⟩, Finset.mem_sigma.mpr
      ⟨Nat.mem_divisors.mpr ⟨hbL,hq₁.ne'⟩, Nat.mem_divisors.mpr ⟨hcL,hq₂.ne'⟩⟩⟩
  have hv : splitWeight d t = (g : ℝ)/(tprod t : ℝ) := by
    simp only [d,splitWeight,coordWeight,ha,hb,hc,ite_true,hg',tprod,
      Nat.cast_mul,div_eq_mul_inv,mul_inv_rev]
    ring
  rw [← hv]
  exact Finset.single_le_sum (fun d _ => splitWeight_nonneg d t) hd

private theorem gcd_total_le (N l : ℕ) (hl : 0 < l) :
    ∑ t ∈ triples N, (l.gcd (tprod t) : ℝ)/(tprod t : ℝ) ≤
      ((splits l).card : ℝ)*(∑ x ∈ Finset.Icc 1 N, (x : ℝ)⁻¹)^3 := by
  calc
    _ ≤ ∑ t ∈ triples N, ∑ d ∈ splits l, splitWeight d t :=
      Finset.sum_le_sum fun t _ => gcd_weight_le hl t
    _ = ∑ d ∈ splits l, ∑ t ∈ triples N, splitWeight d t := Finset.sum_comm
    _ ≤ ∑ _d ∈ splits l, (∑ x ∈ Finset.Icc 1 N, (x : ℝ)⁻¹)^3 :=
      Finset.sum_le_sum fun d hd => split_harmonic_le hd
    _ = _ := by simp [nsmul_eq_mul]

private theorem swap_counts (N : ℕ) (S : Finset ℕ) :
    ∑ q ∈ S, ((smallTriples N q).card : ℝ) =
      ∑ t ∈ triples N, (({q ∈ S | t ∈ smallTriples N q} : Finset ℕ).card : ℝ) := by
  calc
    _ = ∑ q ∈ S, ∑ t ∈ triples N, (if t ∈ smallTriples N q then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro q _
      rw [Finset.sum_boole]
      have he : (triples N).filter (fun t => t ∈ smallTriples N q) = smallTriples N q := by
        ext t
        exact ⟨fun h => (Finset.mem_filter.mp h).2,
          fun h => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,h⟩⟩
      rw [he]
    _ = _ := by rw [Finset.sum_comm]; simp only [Finset.sum_boole]

private theorem progression_counts (N l : ℕ) (z : ℤ) (hN : 1 ≤ N) (hl : 0 < l)
    (hpow : l^8 ≤ N) :
    ∑ u ∈ congruent N l z, ((Nat.divisors u).card : ℝ)^2 ≤
      8*((N : ℝ)/(l : ℝ))*((splits l).card : ℝ)*(∑ x ∈ Finset.Icc 1 N, (x : ℝ)⁻¹)^3 := by
  have hQ : 0 ≤ (N : ℝ)/(l : ℝ) := by positivity
  calc
    _ ≤ ∑ u ∈ congruent N l z, 4*((smallTriples N u).card : ℝ) := by
      apply Finset.sum_le_sum
      intro u hu
      have h₁ := Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1
      exact_mod_cast card_divisors_sq_le h₁.1 h₁.2
    _ = 4*∑ t ∈ triples N,
        (({u ∈ congruent N l z | t ∈ smallTriples N u} : Finset ℕ).card : ℝ) := by
      rw [← swap_counts, Finset.mul_sum]
    _ ≤ 4*∑ t ∈ triples N, 2*((N : ℝ)/(l : ℝ))*((l.gcd (tprod t) : ℝ)/(tprod t : ℝ)) := by
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun t ht => general_fibre_bound hN hl hpow z ht) (by norm_num)
    _ = 8*((N : ℝ)/(l : ℝ))*(∑ t ∈ triples N, (l.gcd (tprod t) : ℝ)/(tprod t : ℝ)) := by
      rw [← Finset.mul_sum]
      ring
    _ ≤ 8*((N : ℝ)/(l : ℝ))*
          (((splits l).card : ℝ)*(∑ x ∈ Finset.Icc 1 N, (x : ℝ)⁻¹)^3) :=
      mul_le_mul_of_nonneg_left (gcd_total_le N l hl) (mul_nonneg (by norm_num) hQ)
    _ = _ := by ring

private theorem progression_final (y : ℝ) (hy : 3 ≤ y) (l : ℕ)
    (hl : 1 ≤ l) (hls : (l : ℝ) ≤ y^((1 : ℝ)/8)) (z : ℤ) :
    ∑ u ∈ congruent ⌊y⌋₊ l z, ((Nat.divisors u).card : ℝ)^2 ≤
      216*((splits l).card : ℝ)*(y/(l : ℝ))*(Real.log y)^3 := by
  let N := ⌊y⌋₊
  have hy0 : 0 ≤ y := by linarith
  have hN : 1 ≤ N := (Nat.le_floor_iff hy0).mpr (by norm_num; linarith)
  have hNy : (N : ℝ) ≤ y := Nat.floor_le hy0
  have hra : (0 : ℝ) < N := by exact_mod_cast hN
  have hlpos : 0 < l := hl
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have hpow : l^8 ≤ N := by
    have he : (y^((1 : ℝ)/8)) ^ (8 : ℕ) = y := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy0]
      norm_num [Real.rpow_one]
    apply (Nat.le_floor_iff hy0).mpr
    have h := (pow_le_pow_left₀ hl0 hls 8).trans_eq he
    exact_mod_cast h
  have hH0 : 0 ≤ ∑ x ∈ Finset.Icc 1 N, (x : ℝ)⁻¹ :=
    Finset.sum_nonneg fun x _ => inv_nonneg.mpr (Nat.cast_nonneg x)
  have hH : ∑ x ∈ Finset.Icc 1 N, (x : ℝ)⁻¹ ≤ 3*Real.log y := by
    have hl₂ := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1/2 by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one] at hl₂
    have hu := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show 2 ≤ y by linarith)
    have hNy' := Real.log_le_log hra hNy
    linarith [harmonic_le N hN]
  have hcnt : 0 ≤ ((splits l).card : ℝ) := Nat.cast_nonneg _
  calc
    _ ≤ 8*((N : ℝ)/(l : ℝ))*((splits l).card : ℝ)*
        (∑ x ∈ Finset.Icc 1 N, (x : ℝ)⁻¹)^3 := progression_counts N l z hN hlpos hpow
    _ ≤ 8*(y/(l : ℝ))*((splits l).card : ℝ)*(3*Real.log y)^3 := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hNy hl0) (by norm_num)) hcnt
      · exact pow_le_pow_left₀ hH0 hH 3
      · exact pow_nonneg hH0 _
      · exact mul_nonneg (mul_nonneg (by norm_num) (div_nonneg hy0 hl0)) hcnt
    _ = _ := by ring

end KcDivisorProgressionAux

/-- A second divisor moment in an arbitrary integer residue class, Lemma 3.1. -/
theorem KcShiftLem31DivisorProgression :
(∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 3 ≤ y → ∀ ℓ : ℕ, 1 ≤ ℓ → (ℓ : ℝ) ≤ y ^ (1 / 8 : ℝ) → ∀ u₀ : ℤ,
  (∑ u ∈ (Finset.Icc 1 (Nat.floor y)).filter (fun u : ℕ => (u : ℤ) % (ℓ : ℤ) = u₀ % (ℓ : ℤ)), ((u.divisors.card : ℝ) ^ 2)) ≤
    C * (∑ d₁ ∈ ℓ.divisors, ∑ d₂ ∈ (ℓ / d₁).divisors, (((ℓ / (d₁ * d₂)).divisors).card : ℝ)) * (y / (ℓ : ℝ)) * (Real.log y) ^ 3) := by
  refine ⟨216, by norm_num, ?_⟩
  intro y hy l hl hlo z
  simpa only [KcDivisorProgressionAux.congruent, ← KcDivisorProgressionAux.split_card] using
    KcDivisorProgressionAux.progression_final y hy l hl hlo z

end Conjectures.Goldbach

end SourcePart001

