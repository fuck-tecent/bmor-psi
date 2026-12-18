import Conjectures.BenGreen.OrchardDensity.Proof02A

noncomputable section
section
namespace OMA.P_Erdos101_erdos_101_R1_H2
namespace Erdos101Incidence
open Filter Set
open scoped Topology Classical

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p294 {ι : Type*} [Fintype ι]
    (F : MvPolynomial (Fin 2) ℝ) (hf : Irreducible F) (hD : MvPolynomial.pderiv 1 F ≠ 0)
    (cutsX cutsY : Finset ℝ) (lower upper : ι → ℝ × ℝ)
    (hX : ∀ x ∈ cutsX, (bivariate F).map (Polynomial.evalRingHom x) ≠ 0)
    (hY : ∀ y ∈ cutsY, (Polynomial.Bivariate.swap (bivariate F)).map (Polynomial.evalRingHom y) ≠ 0)
    (hcuts : ∀ i, (lower i).1 ∈ cutsX ∧ (upper i).1 ∈ cutsX ∧
      (lower i).2 ∈ cutsY ∧ (upper i).2 ∈ cutsY)
    (hclosed : ∀ p, ((Finset.univ : Finset ι).filter
      (fun i => p ∈ p35 (lower i) (upper i))).card ≤ 4)
    (hopen : ∀ {p i j}, p ∈ p28 (lower i) (upper i) →
      p ∈ p28 (lower j) (upper j) → i = j)
    (hhit : ∀ i, ∃ p ∈ p35 (lower i) (upper i), (bivariate F).evalEval p.1 p.2 = 0) :
    Fintype.card ι ≤ 4 * F.totalDegree * (cutsX.card + cutsY.card) + 2 * F.totalDegree ^ 2 := by
  have hy : (Polynomial.Bivariate.swap (bivariate F)).natDegree ≤ F.totalDegree := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    ext i
    rw [p303, Polynomial.coeff_zero]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt ((p51 F i).trans_lt hj)
  exact p293 _ _ _ (p153 F) hy
    cutsX cutsY lower upper hX hY hcuts hclosed hopen
    (p292 F hf hD) hhit
end Erdos101Incidence
namespace Erdos101Incidence
open scoped BigOperators Classical
open Finset
variable {α β κ : Type*}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p163 (s : Finset α) (f : α → ℝ) :
    (∑ a ∈ s, f a) ^ 2 ≤ (s.card : ℝ) * ∑ a ∈ s, (f a) ^ 2 := by
  simpa using (Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p330 (s : Finset α) (row : α → Finset β) (d : ℕ)
    (hfiber : ∀ b, (s.filter (fun a => b ∈ row a)).card ≤ d) :
    let E := s.sigma (fun a => row a ×ˢ row a)
    let Q := E.image Sigma.snd
    (∑ a ∈ s, (row a).card) ^ 2 ≤ s.card * d * Q.card := by
  classical
  let E : Finset (Σ _ : α, β × β) := s.sigma (fun a => row a ×ˢ row a)
  let Q := E.image Sigma.snd
  change (∑ a ∈ s, (row a).card) ^ 2 ≤ s.card * d * Q.card
  have hE : E.card = ∑ a ∈ s, (row a).card ^ 2 := by
    simp [E, Finset.card_sigma, Finset.card_product, pow_two]
  have hf (b : β × β) : (E.filter (fun t => t.2 = b)).card ≤ d := by
    refine (Finset.card_le_card_of_injOn (fun t : Σ _ : α, β × β => t.1) ?_ ?_).trans
      (hfiber b.1)
    · intro t ht
      obtain ⟨ht, he⟩ := Finset.mem_filter.mp ht
      obtain ⟨ha, hrow⟩ := Finset.mem_sigma.mp ht
      exact Finset.mem_filter.mpr ⟨ha, he ▸ (Finset.mem_product.mp hrow).1⟩
    · intro t ht r hr he
      exact Sigma.ext he (heq_of_eq ((Finset.mem_filter.mp ht).2.trans
        (Finset.mem_filter.mp hr).2.symm))
  have hQ : E.card ≤ d * Q.card := by
    rw [Finset.card_eq_sum_card_fiberwise
      (fun t ht => Finset.mem_image_of_mem (f := Sigma.snd) ht)]
    simpa [Nat.mul_comm] using (Finset.sum_le_sum (s := Q) (fun b _ => hf b))
  have hcs := p163 s (fun a => ((row a).card : ℝ))
  have hnat : (∑ a ∈ s, (row a).card) ^ 2 ≤
      s.card * ∑ a ∈ s, (row a).card ^ 2 := by
    exact_mod_cast hcs
  rw [← hE] at hnat
  exact hnat.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left s.card hQ)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p434 (P : Finset α) (Q : Finset β) (row : β → Finset α)
    (bad : α → Finset α) (μ a : ℕ)
    (hrow : ∀ b ∈ Q, row b ⊆ P) (hbad : ∀ x ∈ P, (bad x).card ≤ a)
    (hgood : ∀ x ∈ P, ∀ y ∈ P, y ∉ bad x →
      (Q.filter (fun b => x ∈ row b ∧ y ∈ row b)).card ≤ μ) :
    (∑ b ∈ Q, (row b).card ^ 2) ≤ a * (∑ b ∈ Q, (row b).card) + μ * P.card ^ 2 := by
  classical
  let E : Finset (Σ _ : β, α × α) := Q.sigma (fun b => row b ×ˢ row b)
  let Ebad := E.filter (fun t => t.2.2 ∈ bad t.2.1)
  let Egood := E.filter (fun t => t.2.2 ∉ bad t.2.1)
  have he : E.card = ∑ b ∈ Q, (row b).card ^ 2 := by
    simp [E, Finset.card_sigma, Finset.card_product, pow_two]
  have hbad_fiber (b : β) (hb : b ∈ Q) :
      (Ebad.filter (fun t => t.1 = b)).card ≤ (row b).card * a := by
    let B := (row b).sigma bad
    have hmap : (Ebad.filter (fun t => t.1 = b)).card ≤ B.card := by
      apply Finset.card_le_card_of_injOn (fun t : Σ _ : β, α × α => ⟨t.2.1, t.2.2⟩)
      · intro t ht
        obtain ⟨ht, heq⟩ := Finset.mem_filter.mp ht
        obtain ⟨ht, hbad⟩ := Finset.mem_filter.mp ht
        have hfirst := (Finset.mem_product.mp (Finset.mem_sigma.mp ht).2).1
        exact Finset.mem_sigma.mpr ⟨heq ▸ hfirst, hbad⟩
      · intro t ht r hr heq
        have htr := (Finset.mem_filter.mp ht).2.trans (Finset.mem_filter.mp hr).2.symm
        have hfst : t.2.1 = r.2.1 := congrArg Sigma.fst heq
        have hsnd : t.2.2 = r.2.2 := congrArg Sigma.snd heq
        exact Sigma.ext htr (heq_of_eq (Prod.ext hfst hsnd))
    refine hmap.trans ?_
    rw [Finset.card_sigma]
    simpa only [Finset.sum_const, Nat.nsmul_eq_mul] using
      (Finset.sum_le_sum (s := row b) (fun x hx => hbad x (hrow b hb hx)))
  have hb : Ebad.card ≤ a * ∑ b ∈ Q, (row b).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Sigma.fst)
      (fun _ ht => (Finset.mem_sigma.mp (Finset.mem_filter.mp ht).1).1)]
    simpa only [Finset.sum_mul, Nat.mul_comm a] using
      (Finset.sum_le_sum (s := Q) hbad_fiber)
  have hgood_fiber (p : α × α) (hp : p ∈ P ×ˢ P) :
      (Egood.filter (fun t => t.2 = p)).card ≤ μ := by
    by_cases hgood' : p.2 ∈ bad p.1
    · have hzero : Egood.filter (fun t => t.2 = p) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro t ht
        obtain ⟨ht, heq⟩ := Finset.mem_filter.mp ht
        exact (Finset.mem_filter.mp ht).2 (heq.symm ▸ hgood')
      simp [hzero]
    · obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
      refine (Finset.card_le_card_of_injOn (fun t : Σ _ : β, α × α => t.1) ?_ ?_).trans
        (hgood p.1 hx p.2 hy hgood')
      · intro t ht
        obtain ⟨ht, heq⟩ := Finset.mem_filter.mp ht
        obtain ⟨hb, hp⟩ := Finset.mem_sigma.mp (Finset.mem_filter.mp ht).1
        exact Finset.mem_filter.mpr ⟨hb, heq ▸ Finset.mem_product.mp hp⟩
      · intro t ht r hr htr
        exact Sigma.ext htr (heq_of_eq
          ((Finset.mem_filter.mp ht).2.trans (Finset.mem_filter.mp hr).2.symm))
  have hg : Egood.card ≤ μ * P.card ^ 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Sigma.snd) (t := P ×ˢ P) (s := Egood) (by
      intro t ht
      obtain ⟨hb, hp⟩ := Finset.mem_sigma.mp (Finset.mem_filter.mp ht).1
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
      exact Finset.mem_product.mpr ⟨hrow _ hb hx, hrow _ hb hy⟩)]
    simpa [Finset.card_product, pow_two, Nat.mul_comm μ] using
      (Finset.sum_le_sum (s := P ×ˢ P) hgood_fiber)
  rw [← he, ← Finset.card_filter_add_card_filter_not (p := fun t => t.2.2 ∈ bad t.2.1)]
  exact Nat.add_le_add hb hg
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p419 {m a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : m ^ 2 ≤ a * m + b) :
    m ≤ a + Real.sqrt b := by
  by_contra! hbad
  have hd : Real.sqrt b < m - a := by linarith
  have hm : 0 ≤ m - a := (Real.sqrt_nonneg b).trans hd.le
  have hsq : b < (m - a) ^ 2 := by
    rw [← Real.sq_sqrt hb]
    exact pow_lt_pow_left₀ hd (Real.sqrt_nonneg _) (by decide)
  nlinarith [mul_nonneg ha hm]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p296 (q : Finset β) (f : β → ℝ) (a B : ℝ)
    (ha : 0 ≤ a) (hB : 0 ≤ B)
    (hpair : ∑ b ∈ q, (f b) ^ 2 ≤ a * (∑ b ∈ q, f b) + B) :
    (∑ b ∈ q, f b) ≤ a * q.card + Real.sqrt (B * q.card) := by
  apply p419 (by positivity) (by positivity)
  calc
    _ ≤ (q.card : ℝ) * ∑ b ∈ q, (f b) ^ 2 := p163 q f
    _ ≤ (q.card : ℝ) * (a * (∑ b ∈ q, f b) + B) :=
      mul_le_mul_of_nonneg_left hpair (by positivity)
    _ = _ := by ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p410 (cells : Finset κ) (m q : κ → ℝ) (a b : ℝ)
    (hq : ∀ c ∈ cells, 0 ≤ q c) (hb : 0 ≤ b)
    (hcell : ∀ c ∈ cells, m c ≤ a * q c + b * Real.sqrt (q c)) :
    (∑ c ∈ cells, m c) ≤
      a * (∑ c ∈ cells, q c) + b * Real.sqrt ((cells.card : ℝ) * ∑ c ∈ cells, q c) := by
  have hsqrt : (∑ c ∈ cells, Real.sqrt (q c)) ≤
      Real.sqrt ((cells.card : ℝ) * ∑ c ∈ cells, q c) := by
    apply Real.le_sqrt_of_sq_le
    have heq : (∑ c ∈ cells, Real.sqrt (q c) ^ 2) = ∑ c ∈ cells, q c :=
      Finset.sum_congr rfl (fun c hc => Real.sq_sqrt (hq c hc))
    rw [← heq]
    exact p163 cells (fun c => Real.sqrt (q c))
  calc
    _ ≤ ∑ c ∈ cells, (a * q c + b * Real.sqrt (q c)) := Finset.sum_le_sum hcell
    _ = a * (∑ c ∈ cells, q c) + b * (∑ c ∈ cells, Real.sqrt (q c)) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left hsqrt hb) _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p350 (A B ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ Q : ℝ,
      (∀ s : ℕ, 1 ≤ s → s ≤ n →
        Q ≤ A * s * (n : ℝ) ^ 2 + B * (n : ℝ) ^ 3 / Real.sqrt s) →
      Q ≤ ε * (n : ℝ) ^ 3 := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max 1 (2 * B / ε))
  have hk₁ : (1 : ℝ) < k := (le_max_left ..).trans_lt hk
  have hk₀ : (0 : ℝ) < k := zero_lt_one.trans hk₁
  let s := k ^ 2
  have hs₁ : 1 ≤ s := by
    have hk' : 1 ≤ k := by exact_mod_cast hk₁.le
    simpa only [s, one_pow] using Nat.pow_le_pow_left hk' 2
  have hsqrt : Real.sqrt (s : ℝ) = k := by
    simp only [s, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg k)]
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * A * s / ε)
  refine ⟨max s m, ?_⟩
  intro n hn Q hQ
  have hsn : s ≤ n := (le_max_left ..).trans hn
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast (le_max_right s m).trans hn
  have hB : B / (k : ℝ) ≤ ε / 2 := by
    apply (div_le_iff₀ hk₀).mpr
    have h := (div_lt_iff₀ hε).mp ((le_max_right (1 : ℝ) _).trans_lt hk)
    linarith
  have hA : A * (s : ℝ) ≤ ε / 2 * n := by
    have h := (div_lt_iff₀ hε).mp hm
    linarith [mul_le_mul_of_nonneg_right hmn hε.le]
  calc
    Q ≤ A * s * (n : ℝ)^2 + B * (n : ℝ)^3 / Real.sqrt s := hQ s hs₁ hsn
    _ = (A * s) * (n : ℝ)^2 + (B / (k : ℝ)) * (n : ℝ)^3 := by rw [hsqrt]; ring
    _ ≤ (ε / 2 * n) * (n : ℝ)^2 + (ε / 2) * (n : ℝ)^3 := add_le_add (mul_le_mul_of_nonneg_right hA (by positivity))
        (mul_le_mul_of_nonneg_right hB (by positivity))
    _ = _ := by ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p351 (d A B ε : ℝ) (hd : 0 < d) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ M Q : ℝ, M ^ 2 ≤ d * n * Q →
      (∀ s : ℕ, 1 ≤ s → s ≤ n →
        Q ≤ A * s * (n : ℝ) ^ 2 + B * (n : ℝ) ^ 3 / Real.sqrt s) →
      M ≤ ε * (n : ℝ) ^ 2 := by
  obtain ⟨N, hN⟩ := p350 A B (ε ^ 2 / d) (by positivity)
  refine ⟨N, ?_⟩
  intro n hn M Q hMQ hQ
  have hsq : M ^ 2 ≤ (ε * (n : ℝ) ^ 2) ^ 2 := by
    calc
      _ ≤ d * n * Q := hMQ
      _ ≤ d * n * (ε ^ 2 / d * (n : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left (hN n hn Q hQ) (by positivity)
      _ = _ := by field_simp
  simpa only [Real.sqrt_sq (by positivity : 0 ≤ ε * (n : ℝ) ^ 2)] using
    Real.le_sqrt_of_sq_le hsq
end Erdos101Incidence
namespace Erdos101.Hypergraph
open Finset SimpleGraph
variable {α : Type*} [Fintype α] [DecidableEq α]
end Erdos101.Hypergraph
namespace Erdos101.Hypergraph
open Finset SimpleGraph
open scoped Classical
variable {A B C P : Type*}
variable [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq P]
variable [Fintype A] [Fintype B] [Fintype C]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p22 (T : Finset (A × B × C)) (D : ℕ) : Prop :=
  (∀ a b, (T.filter fun t => t.1 = a ∧ t.2.1 = b).card ≤ D) ∧
  (∀ a c, (T.filter fun t => t.1 = a ∧ t.2.2 = c).card ≤ D) ∧
  (∀ b c, (T.filter fun t => t.2.1 = b ∧ t.2.2 = c).card ≤ D)
end Erdos101.Hypergraph
namespace Erdos101.Hypergraph
open Finset
open scoped Classical
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Point := Fin 2 → ℂ
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Proper (p q r : Point) : Prop :=
  p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ r ∈ line[ℂ, p, q]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Proper.rotate {p q r : Point} (h : Proper p q r) : Proper q r p := by
  obtain ⟨hpq, hpr, hqr, hr⟩ := h
  have hline := affineSpan_pair_eq_of_mem_of_mem_of_ne
    (right_mem_affineSpan_pair (k := ℂ) p q) hr hqr
  exact ⟨hqr, hpq.symm, hpr.symm, hline ▸ left_mem_affineSpan_pair (k := ℂ) p q⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Proper.swapLast {p q r : Point} (h : Proper p q r) : Proper p r q := by
  obtain ⟨hpq, hpr, hqr, hr⟩ := h
  have hline := affineSpan_pair_eq_of_mem_of_mem_of_ne
    (left_mem_affineSpan_pair (k := ℂ) p q) hr hpr
  exact ⟨hpr, hpq, hqr.symm, hline ▸ right_mem_affineSpan_pair (k := ℂ) p q⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
noncomputable def p36 (U V W : Finset Point) : Finset (U × V × W) :=
  univ.filter fun t => Proper t.1 t.2.1 t.2.2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p46 {U V W : Finset Point} {t : U × V × W} :
    t ∈ p36 U V W ↔ Proper t.1 t.2.1 t.2.2 := by
  simp [p36]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p289 (U V W : Finset Point) :
    (p36 U V W).card =
      ((U ×ˢ (V ×ˢ W)).filter fun t => Proper t.1 t.2.1 t.2.2).card := by
  let f (t : U × V × W) : Point × Point × Point := (t.1, t.2.1, t.2.2)
  have hf : Function.Injective f := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Prod.ext
      (Subtype.ext (congrArg (fun t => t.2.1) h)) (Subtype.ext (congrArg (fun t => t.2.2) h)))
  have himage : (p36 U V W).image f =
      (U ×ˢ (V ×ˢ W)).filter (fun t => Proper t.1 t.2.1 t.2.2) := by
    ext t
    constructor
    · rintro ht
      obtain ⟨⟨a, b, c⟩, htr, rfl⟩ := mem_image.mp ht
      exact mem_filter.mpr ⟨mem_product.mpr ⟨a.2, mem_product.mpr ⟨b.2, c.2⟩⟩,
        p46.mp htr⟩
    · rintro ht
      obtain ⟨⟨ha, hbc⟩, hz⟩ := (mem_filter.mp ht).imp_left mem_product.mp
      obtain ⟨hb, hc⟩ := mem_product.mp hbc
      exact mem_image.mpr ⟨(⟨t.1, ha⟩, ⟨t.2.1, hb⟩, ⟨t.2.2, hc⟩),
        p46.mpr hz, rfl⟩
  rw [← himage, card_image_of_injective _ hf]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def LineBound (U : Finset Point) (d : ℕ) : Prop :=
  ∀ p q : Point, p ≠ q → (U.filter fun r => r ∈ line[ℂ, p, q]).card ≤ d
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p451 {U V W : Finset Point} {d : ℕ}
    (hU : LineBound U d) (hV : LineBound V d) (hW : LineBound W d) :
    p22 (p36 U V W) d := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    by_cases hab : (a : Point) = b
    · have he : ((p36 U V W).filter fun t => t.1 = a ∧ t.2.1 = b) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro t ht
        obtain ⟨htr, h₁, h₂⟩ := mem_filter.mp ht
        have h := (p46.mp htr).1
        exact h (by simpa only [h₁, h₂] using hab)
      simp [he]
    · refine le_trans ?_ (hW a b hab)
      apply card_le_card_of_injOn (fun t : U × V × W => (t.2.2 : Point))
      · intro t ht
        obtain ⟨htr, h₁, h₂⟩ := mem_filter.mp ht
        exact mem_filter.mpr ⟨t.2.2.2, by
          simpa only [h₁, h₂] using (p46.mp htr).2.2.2⟩
      · intro t ht t' ht' he
        obtain ⟨_, rfl, rfl⟩ := mem_filter.mp ht
        obtain ⟨_, h₁, h₂⟩ := mem_filter.mp ht'
        exact Prod.ext h₁.symm (Prod.ext h₂.symm (Subtype.ext he))
  · intro a c
    by_cases hac : (a : Point) = c
    · have he : ((p36 U V W).filter fun t => t.1 = a ∧ t.2.2 = c) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro t ht
        obtain ⟨htr, h₁, h₂⟩ := mem_filter.mp ht
        have h := (p46.mp htr).2.1
        exact h (by simpa only [h₁, h₂] using hac)
      simp [he]
    · refine le_trans ?_ (hV a c hac)
      apply card_le_card_of_injOn (fun t : U × V × W => (t.2.1 : Point))
      · intro t ht
        obtain ⟨htr, h₁, h₂⟩ := mem_filter.mp ht
        exact mem_filter.mpr ⟨t.2.1.2, by
          simpa only [h₁, h₂] using (p46.mp htr).swapLast.2.2.2⟩
      · intro t ht t' ht' he
        obtain ⟨_, rfl, rfl⟩ := mem_filter.mp ht
        obtain ⟨_, h₁, h₂⟩ := mem_filter.mp ht'
        exact Prod.ext h₁.symm (Prod.ext (Subtype.ext he) h₂.symm)
  · intro b c
    by_cases hbc : (b : Point) = c
    · have he : ((p36 U V W).filter fun t => t.2.1 = b ∧ t.2.2 = c) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro t ht
        obtain ⟨htr, h₁, h₂⟩ := mem_filter.mp ht
        have h := (p46.mp htr).2.2.1
        exact h (by simpa only [h₁, h₂] using hbc)
      simp [he]
    · refine le_trans ?_ (hU b c hbc)
      apply card_le_card_of_injOn (fun t : U × V × W => (t.1 : Point))
      · intro t ht
        obtain ⟨htr, h₁, h₂⟩ := mem_filter.mp ht
        exact mem_filter.mpr ⟨t.1.2, by
          simpa only [h₁, h₂] using (p46.mp htr).rotate.2.2.2⟩
      · intro t ht t' ht' he
        obtain ⟨_, rfl, rfl⟩ := mem_filter.mp ht
        obtain ⟨_, h₁, h₂⟩ := mem_filter.mp ht'
        exact Prod.ext (Subtype.ext he) (Prod.ext h₁.symm h₂.symm)
end Erdos101.Hypergraph
namespace Erdos101.Hypergraph
open Polynomial Finset
open scoped Classical
variable {K : Type*} [Field K]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p342 {f g : Polynomial (K[X])}
    (hdeg : f.natDegree ≠ 0 ∨ g.natDegree ≠ 0) {x y : K}
    (hf : f.evalEval x y = 0) (hg : g.evalEval x y = 0) :
    (f.resultant g).eval x = 0 := by
  obtain ⟨u, v, _, _, h⟩ := exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl hdeg
  have h' := congrArg (evalEval x y) h
  simpa only [evalEval_add, evalEval_mul, hf, hg, zero_mul, add_zero, evalEval_C] using h'.symm
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p110 {f g : Polynomial (K[X])} {D m n : ℕ}
    (hf : ∀ i, (f.coeff i).natDegree ≤ D) (hg : ∀ i, (g.coeff i).natDegree ≤ D) :
    (f.resultant g m n).natDegree ≤ (m + n) * D := by
  have hb (i j : Fin (m + n)) : (f.sylvester g m n i j).natDegree ≤ D := by
    induction j using Fin.addCases <;>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right] <;>
      split_ifs <;> first | exact hf _ | exact hg _ | simp
  rw [resultant, Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  have hterm := natDegree_prod_le (univ : Finset (Fin (m + n)))
    (fun i => f.sylvester g m n (σ i) i)
  have hsum : (∑ i : Fin (m + n), (f.sylvester g m n (σ i) i).natDegree) ≤ (m + n) * D := by
    calc
      _ ≤ ∑ _i : Fin (m + n), D := sum_le_sum fun i _ => hb (σ i) i
      _ = _ := by simp
  obtain hs | hs := Int.units_eq_one_or (Equiv.Perm.sign σ)
  · simpa only [hs, one_smul] using hterm.trans hsum
  · simpa only [hs, Units.neg_smul, one_smul, natDegree_neg] using hterm.trans hsum
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p430 {f g : Polynomial (K[X])} {m n : ℕ}
    (hf : ∀ i, f.coeff i ≠ 0 → (f.coeff i).natDegree + i ≤ m)
    (hg : ∀ i, g.coeff i ≠ 0 → (g.coeff i).natDegree + i ≤ n) :
    (f.resultant g m n).natDegree ≤ m * n := by
  let w (j : Fin (m + n)) : ℕ := if (j : ℕ) < m then n else 0
  have hentry (i j : Fin (m + n)) (hne : f.sylvester g m n i j ≠ 0) :
      (f.sylvester g m n i j).natDegree + (i : ℕ) ≤ (j : ℕ) + w j := by
    induction j using Fin.addCases with
    | left j =>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_left] at hne ⊢
      have hj : (j : ℕ) < m := j.isLt
      simp only [w, Fin.val_castAdd, if_pos hj]
      split_ifs at hne ⊢ with h
      · have hi : (j : ℕ) ≤ i := h.1
        have hd := hg ((i : ℕ) - j) hne
        omega
      · exact (hne rfl).elim
    | right j =>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_right] at hne ⊢
      have hj : ¬ m + (j : ℕ) < m := by omega
      simp only [w, Fin.val_natAdd, if_neg hj, add_zero]
      split_ifs at hne ⊢ with h
      · have hi : (j : ℕ) ≤ i := h.1
        have hd := hf ((i : ℕ) - j) hne
        omega
      · exact (hne rfl).elim
  have hweight : (∑ j, w j) = m * n := by
    rw [Fin.sum_univ_add]
    have hw₁ (j : Fin m) : w (j.castAdd n) = n := by simp [w, j.isLt]
    have hw₂ (j : Fin n) : w (j.natAdd m) = 0 := by
      have h : ¬ m + (j : ℕ) < m := by omega
      simp [w, h]
    simp [hw₁, hw₂]
  rw [resultant, Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  let a (j : Fin (m + n)) : K[X] := f.sylvester g m n (σ j) j
  have hprod : (∏ j, a j).natDegree ≤ m * n := by
    by_cases hz : ∃ j, a j = 0
    · obtain ⟨j, h⟩ := hz
      rw [Finset.prod_eq_zero (mem_univ j) h, natDegree_zero]
      exact Nat.zero_le _
    · push Not at hz
      apply (natDegree_prod_le _ a).trans
      have hsum := sum_le_sum (s := (univ : Finset (Fin (m + n))))
        (fun j _ => hentry (σ j) j (hz j))
      simp only [sum_add_distrib, hweight, Equiv.sum_comp σ (fun j : Fin (m + n) => (j : ℕ))] at hsum
      exact Nat.le_of_add_le_add_right (hsum.trans_eq (Nat.add_comm _ _))
  obtain hs | hs := Int.units_eq_one_or (Equiv.Perm.sign σ)
  · simpa only [hs, one_smul, a] using hprod
  · simpa only [hs, Units.neg_smul, one_smul, natDegree_neg, a] using hprod
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p462 {f g : Polynomial (K[X])}
    (hf : f.Monic) (hg : g.Monic) (hfi : Irreducible f) (hgi : Irreducible g) (hne : f ≠ g) :
    f.resultant g ≠ 0 := by
  let a := algebraMap K[X] (FractionRing K[X])
  have hA : Function.Injective a := IsFractionRing.injective _ _
  have hfi' : Irreducible (f.map a) := (hf.irreducible_iff_irreducible_map_fraction_map).mp hfi
  have hgi' : Irreducible (g.map a) := (hg.irreducible_iff_irreducible_map_fraction_map).mp hgi
  have hc : IsCoprime (f.map a) (g.map a) := hfi'.coprime_iff_not_dvd.mpr fun hd => by
    have he := eq_of_monic_of_associated (hf.map a) (hg.map a) (hfi'.associated_of_dvd hgi' hd)
    exact hne (Polynomial.map_injective _ hA he)
  have hn := resultant_ne_zero _ _ hc
  rw [hf.natDegree_map, hg.natDegree_map] at hn
  intro hz
  apply hn
  simp [hz]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p280 {f g : Polynomial (K[X])} {S : Finset (K × K)}
    (hf : f.Monic) (hg : g.Monic) (hfi : Irreducible f) (hgi : Irreducible g) (hne : f ≠ g)
    (hfc : ∀ i, f.coeff i ≠ 0 → (f.coeff i).natDegree + i ≤ f.natDegree)
    (hgc : ∀ i, g.coeff i ≠ 0 → (g.coeff i).natDegree + i ≤ g.natDegree)
    (hS : ∀ p ∈ S, f.evalEval p.1 p.2 = 0 ∧ g.evalEval p.1 p.2 = 0)
    (hinj : Set.InjOn Prod.fst (S : Set (K × K))) :
    S.card ≤ f.natDegree * g.natDegree := by
  have hn : f.natDegree ≠ 0 := fun h => hfi.not_isUnit (by simp [eq_one_of_monic_natDegree_zero hf h])
  have hR := p462 hf hg hfi hgi hne
  have hi : S.image Prod.fst ⊆ (f.resultant g).roots.toFinset := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    obtain ⟨hfz, hgz⟩ := hS p hp
    exact Multiset.mem_toFinset.mpr ((mem_roots hR).mpr
      (p342 (Or.inl hn) hfz hgz))
  calc
    S.card = (S.image Prod.fst).card := (card_image_of_injOn hinj).symm
    _ ≤ (f.resultant g).roots.toFinset.card := card_le_card hi
    _ ≤ (f.resultant g).natDegree := (Multiset.toFinset_card_le _).trans (card_roots' _)
    _ ≤ _ := p430 hfc hgc
end Erdos101.Hypergraph
namespace Erdos101.Hypergraph
open MvPolynomial Finset
open scoped Classical
variable {K : Type*} [Field K]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Plane (K : Type*) [Field K] := MvPolynomial (Fin 2) K
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
noncomputable def shearHom (t : K) : Plane K →ₐ[K] Plane K :=
  aeval ![X 0, X 1 + C t * X 0]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
noncomputable def planeShear (t : K) : Plane K ≃ₐ[K] Plane K :=
  AlgEquiv.ofAlgHom (shearHom t) (shearHom (-t))
    (by ext i; fin_cases i <;> simp [shearHom, add_assoc])
    (by ext i; fin_cases i <;> simp [shearHom, add_assoc])
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p245 (t : K) (p : Plane K) : planeShear t p = shearHom t p := rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p341 (t u v : K) (p : Plane K) :
    eval ![v, u] (planeShear t p) = eval ![v, u + t * v] p := by
  have h : (aeval ![v, u]).comp (shearHom t) = (aeval ![v, u + t * v] :
      Plane K →ₐ[K] K) := by
    ext i
    fin_cases i <;> simp [shearHom]
  exact DFunLike.congr_fun h p
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem degree_two (m : Fin 2 →₀ ℕ) : m.degree = m 0 + m 1 := by
  simp [Finsupp.degree_eq_sum, Fin.sum_univ_two]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p165 (t : K) (p : Plane K) :
    (planeShear t p).totalDegree ≤ p.totalDegree := by
  let a : Plane K := X 1 + C t * X 0
  have ha : a.totalDegree ≤ 1 :=
    (totalDegree_add _ _).trans (max_le (by simp) ((totalDegree_mul _ _).trans (by simp)))
  rw [p245]
  conv_lhs => rw [← p.support_sum_monomial_coeff, map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  change (aeval ![X 0, a] (monomial m (p.coeff m))).totalDegree ≤ _
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  change (C (p.coeff m) * (X 0 ^ m 0 * a ^ m 1)).totalDegree ≤ _
  refine (totalDegree_mul _ _).trans ?_
  simp only [totalDegree_C, zero_add]
  refine (totalDegree_mul _ _).trans ?_
  have h₁ : ((X (R := K) (0 : Fin 2)) ^ m 0).totalDegree ≤ m 0 := by simp
  have h₂ : (a ^ m 1).totalDegree ≤ m 1 :=
    (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m 1) ha)
  exact (add_le_add h₁ h₂).trans (by
    rw [← degree_two, Finsupp.degree_apply]
    exact le_totalDegree hm)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
noncomputable def p10 (K : Type*) [Field K] :
    Plane K ≃ₐ[K] Polynomial (Polynomial K) :=
  (finSuccEquiv K 1).trans (Polynomial.mapAlgEquiv (uniqueAlgEquiv K (Fin 1)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
@[simp] theorem p497 :
    p10 K (X 0) = Polynomial.X := by
  simp [p10, finSuccEquiv_X_zero]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
@[simp] theorem p496 :
    p10 K (X 1) = Polynomial.C Polynomial.X := by
  change Polynomial.map (uniqueAlgEquiv K (Fin 1)).toRingEquiv.toRingHom
    (finSuccEquiv K 1 (X ((0 : Fin 1).succ))) = _
  rw [finSuccEquiv_X_succ, Polynomial.map_C]
  simp [uniqueAlgEquiv]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
@[simp] theorem p495 (c : K) :
    p10 K (C c) = Polynomial.C (Polynomial.C c) := by
  simpa only [MvPolynomial.algebraMap_eq, Polynomial.coe_algebraMap_eq_CC] using
    (p10 K).commutes c
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p347 (u v : K) (p : Plane K) :
    (p10 K p).evalEval u v = eval ![v, u] p := by
  have h : (Polynomial.aevalAeval u v).comp (p10 K).toAlgHom =
      (aeval ![v, u] : Plane K →ₐ[K] K) := by
    ext i
    fin_cases i
    · change Polynomial.aevalAeval u v (p10 K (X 0)) = aeval ![v, u] (X 0)
      simp
    · change Polynomial.aevalAeval u v (p10 K (X 1)) = aeval ![v, u] (X 1)
      simp
  simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Polynomial.coe_aevalAeval_eq_evalEval,
    aeval_eq_eval] using DFunLike.congr_fun h p
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p431 (p : MvPolynomial (Fin 1) K) :
    (uniqueAlgEquiv K (Fin 1) p).natDegree ≤ p.totalDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_uniqueAlgEquiv]
  by_contra hn
  have h := le_totalDegree (mem_support_iff.mpr hn)
  simpa using hi.not_ge (by simpa using h)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p154 (p : Plane K) (i : ℕ)
    (hi : (p10 K p).coeff i ≠ 0) :
    ((p10 K p).coeff i).natDegree + i ≤ p.totalDegree := by
  have hc : (p10 K p).coeff i =
      uniqueAlgEquiv K (Fin 1) ((finSuccEquiv K 1 p).coeff i) := by
    simp [p10, Polynomial.coeff_map]
  have hn : (finSuccEquiv K 1 p).coeff i ≠ 0 := by
    intro hz
    apply hi
    simp [hc, hz]
  rw [hc]
  exact (Nat.add_le_add_right (p431 _) _).trans
    (totalDegree_coeff_finSuccEquiv_add_le p i hn)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p348 (t u v : K) (p : Plane K) :
    (p10 K (planeShear t p)).evalEval (u - t * v) v = eval ![v, u] p := by
  rw [p347, p341]
  simp
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
noncomputable def topSlope (p : Plane K) : Polynomial K :=
  ∑ m ∈ p.support with m.degree = p.totalDegree, Polynomial.monomial (m 1) (p.coeff m)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p255 {p : Plane K} (hp : p ≠ 0) : topSlope p ≠ 0 := by
  obtain ⟨m, hm, hdeg⟩ := exists_mem_eq_sup p.support (support_nonempty.mpr hp) Finsupp.degree
  change p.totalDegree = m.degree at hdeg
  have hm' : m ∈ p.support.filter (fun m => m.degree = p.totalDegree) := mem_filter.mpr ⟨hm, hdeg.symm⟩
  have hc : (topSlope p).coeff (m 1) = p.coeff m := by
    rw [topSlope, Polynomial.finsetSum_coeff, sum_eq_single m]
    · simp
    · intro q hq hne
      have hdiff : q 1 ≠ m 1 := by
        intro he
        have h := (mem_filter.mp hq).2.trans hdeg
        rw [degree_two, degree_two] at h
        apply hne
        ext i
        fin_cases i
        · change q 0 = m 0
          omega
        · exact he
      simp [Polynomial.coeff_monomial, hdiff]
    · exact fun h => (h hm').elim
  intro hz
  rw [hz, Polynomial.coeff_zero] at hc
  exact (mem_support_iff.mp hm) hc.symm
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p487 (t : K) (p : Plane K) :
    (p10 K (planeShear t p)).map (Polynomial.evalRingHom 0) =
      aeval ![Polynomial.X, Polynomial.C t * Polynomial.X] p := by
  let φ := (Polynomial.mapAlgHom (Polynomial.aeval (0 : K))).comp (p10 K).toAlgHom
  have h : φ.comp (shearHom t) = (aeval ![Polynomial.X, Polynomial.C t * Polynomial.X] :
      Plane K →ₐ[K] Polynomial K) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · change φ (shearHom t (X 0)) =
        aeval ![Polynomial.X, Polynomial.C t * Polynomial.X] (X (R := K) (0 : Fin 2))
      simp [φ, shearHom]
    · change φ (shearHom t (X 1)) =
        aeval ![Polynomial.X, Polynomial.C t * Polynomial.X] (X (R := K) (1 : Fin 2))
      simp [φ, shearHom]
  simpa [φ, p245, Polynomial.aeval_def] using DFunLike.congr_fun h p
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p488 (t : K) (m : Fin 2 →₀ ℕ) (a : K) :
    aeval ![Polynomial.X, Polynomial.C t * Polynomial.X] (monomial m a) =
      Polynomial.monomial m.degree (a * t ^ m 1) := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  change Polynomial.C a * (Polynomial.X ^ m 0 * (Polynomial.C t * Polynomial.X) ^ m 1) = _
  rw [mul_pow, ← Polynomial.C_mul_X_pow_eq_monomial, degree_two, pow_add, Polynomial.C_mul,
    Polynomial.C_pow, mul_left_comm (Polynomial.X ^ m 0), mul_assoc]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p254 (t : K) (p : Plane K) :
    ((p10 K (planeShear t p)).coeff p.totalDegree).coeff 0 = (topSlope p).eval t := by
  have hc : ((p10 K (planeShear t p)).map (Polynomial.evalRingHom 0)).coeff p.totalDegree =
      ((p10 K (planeShear t p)).coeff p.totalDegree).coeff 0 := by
    rw [Polynomial.coeff_map]
    change Polynomial.eval (0 : K) _ = _
    exact (Polynomial.coeff_zero_eq_eval_zero _).symm
  rw [← hc, p487]
  conv_lhs => rw [← p.support_sum_monomial_coeff, map_sum]
  simp only [p488, Polynomial.finsetSum_coeff, topSlope, Polynomial.eval_finsetSum,
    Finset.sum_filter, Polynomial.coeff_monomial, Finsupp.single_apply]
  apply sum_congr rfl
  intro m _
  rw [p.support_sum_monomial_coeff]
  by_cases h : m.degree = p.totalDegree
  · simp only [h, if_true, Polynomial.eval_monomial]
  · simp only [h, if_false, Polynomial.eval_zero]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p468 {p : Plane K} (t : K) (h : (topSlope p).eval t ≠ 0) :
    (p10 K (planeShear t p)).natDegree = p.totalDegree ∧
    (p10 K (planeShear t p)).leadingCoeff = Polynomial.C ((topSlope p).eval t) := by
  let q := p10 K (planeShear t p)
  have hc : q.coeff p.totalDegree ≠ 0 := fun hz => h (by simpa [q, hz] using (p254 t p).symm)
  have hq : q ≠ 0 := fun hz => hc (by simp [hz])
  have hd₁ := (p154 (planeShear t p) q.natDegree
    (by simpa [q] using Polynomial.leadingCoeff_ne_zero.mpr hq)).trans (p165 t p)
  have hd₂ := Polynomial.le_natDegree_of_ne_zero hc
  have hd : q.natDegree = p.totalDegree := by omega
  refine ⟨hd, ?_⟩
  have hconst : (q.coeff p.totalDegree).natDegree + p.totalDegree ≤ p.totalDegree :=
    (p154 (planeShear t p) p.totalDegree hc).trans
      (p165 t p)
  have hz : (q.coeff p.totalDegree).natDegree = 0 := by omega
  change q.leadingCoeff = _
  rw [Polynomial.leadingCoeff, hd, Polynomial.eq_C_of_natDegree_eq_zero hz, p254]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p363 [Infinite K] {f g : Plane K} (hf : f ≠ 0) (hg : g ≠ 0)
    (S : Finset (Fin 2 → K)) :
    ∃ t : K, (topSlope f).eval t ≠ 0 ∧ (topSlope g).eval t ≠ 0 ∧
      Set.InjOn (fun p => p 1 - t * p 0) (S : Set (Fin 2 → K)) := by
  let ratio (pair : (Fin 2 → K) × (Fin 2 → K)) : K :=
    (pair.1 1 - pair.2 1) / (pair.1 0 - pair.2 0)
  let bad := S.offDiag.image ratio
  let rootsF := (topSlope f).roots.toFinset
  let rootsG := (topSlope g).roots.toFinset
  obtain ⟨t, ht⟩ := (bad ∪ rootsF ∪ rootsG).exists_notMem
  rw [mem_union, mem_union, not_or, not_or] at ht
  refine ⟨t, ?_, ?_, ?_⟩
  · exact fun h => ht.1.2 (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (p255 hf)).mpr h))
  · exact fun h => ht.2 (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (p255 hg)).mpr h))
  intro p hp q hq he
  have he' : p 1 - q 1 = t * (p 0 - q 0) := by linear_combination he
  by_cases hpq : p 0 = q 0
  · have h : p 1 = q 1 := sub_eq_zero.mp (by simpa only [hpq, sub_self, mul_zero] using he')
    funext i
    fin_cases i
    · exact hpq
    · exact h
  · exfalso
    have hneq : p ≠ q := fun h => hpq (congrFun h 0)
    have hv : ratio (p, q) = t := (div_eq_iff (sub_ne_zero.mpr hpq)).mpr he'
    exact ht.1.1 (mem_image.mpr ⟨(p, q), mem_offDiag.mpr ⟨hp, hq, hneq⟩, hv⟩)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p237 {p : Plane K} (t : K) (h : (topSlope p).eval t ≠ 0) :
    ∃ q : Polynomial (Polynomial K),
      Associated (p10 K (planeShear t p)) q ∧ q.Monic ∧ q.natDegree = p.totalDegree ∧
      (∀ i, q.coeff i ≠ 0 → (q.coeff i).natDegree + i ≤ q.natDegree) ∧
      ∀ u v, eval ![v, u] p = 0 → q.evalEval (u - t * v) v = 0 := by
  let r := p10 K (planeShear t p)
  let a := (topSlope p).eval t
  let q := Polynomial.C (Polynomial.C a⁻¹) * r
  obtain ⟨hdeg, hlead⟩ := p468 t h
  have ha : a⁻¹ ≠ 0 := inv_ne_zero h
  have hC : Polynomial.C a⁻¹ ≠ 0 := Polynomial.C_ne_zero.mpr ha
  have hdegq : q.natDegree = p.totalDegree := (Polynomial.natDegree_C_mul hC).trans hdeg
  have hm : q.Monic := Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (by
    change Polynomial.C a⁻¹ * r.leadingCoeff = 1
    rw [hlead, ← Polynomial.C_mul, inv_mul_cancel₀ h, Polynomial.C_1])
  have hassoc : Associated r q :=
    (associated_unit_mul_left _ _ (((isUnit_iff_ne_zero.mpr ha).map Polynomial.C).map Polynomial.C)).symm
  refine ⟨q, hassoc, hm, hdegq, ?_, ?_⟩
  · intro i hi
    have hr : r.coeff i ≠ 0 := fun hz => hi (by simp [q, Polynomial.coeff_C_mul, hz])
    have hc : (q.coeff i).natDegree ≤ (r.coeff i).natDegree := by
      dsimp [q]
      rw [Polynomial.coeff_C_mul]
      exact Polynomial.natDegree_C_mul_le _ _
    rw [hdegq]
    exact (Nat.add_le_add_right hc i).trans
      ((p154 (planeShear t p) i hr).trans
        (p165 t p))
  · intro u v hz
    have hr : r.evalEval (u - t * v) v = 0 := (p348 t u v p).trans hz
    rw [show q = Polynomial.C (Polynomial.C a⁻¹) * r from rfl, Polynomial.evalEval_mul, hr, mul_zero]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p284 [Infinite K] {f g : Plane K}
    (hf : Irreducible f) (hg : Irreducible g) (hne : ¬ Associated f g)
    (S : Finset (Fin 2 → K)) (hS : ∀ z ∈ S, eval z f = 0 ∧ eval z g = 0) :
    S.card ≤ f.totalDegree * g.totalDegree := by
  obtain ⟨t, ht, ht', hinj⟩ := p363 hf.ne_zero hg.ne_zero S
  obtain ⟨F, hF, hFm, hFd, hFc, hFe⟩ := p237 t ht
  obtain ⟨G, hG, hGm, hGd, hGc, hGe⟩ := p237 t ht'
  let e := (planeShear t).trans (p10 K)
  have hFi : Irreducible F := hF.irreducible_iff.mp (hf.map e.toMulEquiv)
  have hGi : Irreducible G := hG.irreducible_iff.mp (hg.map e.toMulEquiv)
  have hFG : F ≠ G := by
    intro he
    have h : Associated (e f) (e g) := hF.trans (he ▸ hG.symm)
    exact hne (by simpa using h.map e.symm.toRingEquiv.toMonoidHom)
  let point (z : Fin 2 → K) : K × K := (z 1 - t * z 0, z 0)
  have hp : Set.InjOn point (S : Set (Fin 2 → K)) :=
    fun _ ha _ hb h => hinj ha hb (congrArg Prod.fst h)
  have hpi : Set.InjOn Prod.fst (S.image point : Set (K × K)) := by
    intro a ha b hb h
    obtain ⟨x, hx, rfl⟩ := mem_image.mp (show a ∈ S.image point from ha)
    obtain ⟨y, hy, rfl⟩ := mem_image.mp (show b ∈ S.image point from hb)
    exact congrArg point (hinj hx hy h)
  have hz : ∀ z ∈ S.image point, F.evalEval z.1 z.2 = 0 ∧ G.evalEval z.1 z.2 = 0 := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
    have he : ![w 0, w 1] = w := by funext i; fin_cases i <;> rfl
    exact ⟨hFe _ _ (he ▸ (hS w hw).1), hGe _ _ (he ▸ (hS w hw).2)⟩
  simpa only [card_image_of_injOn hp, hFd, hGd] using
    p280 hFm hGm hFi hGi hFG hFc hGc hz hpi
end Erdos101.Hypergraph
namespace H3Polynomial
open scoped Classical
variable {K : Type*} [Field K]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p167 {P : MvPolynomial (Fin 2) K} (hP : P ≠ 0) (A B : Finset K) :
    ((A ×ˢ B).filter (fun z => MvPolynomial.eval ![z.1, z.2] P = 0)).card ≤
      P.totalDegree * (A.card + B.card) := by
  classical
  let S := A ∪ B
  let Z := (Fintype.piFinset (fun _ : Fin 2 => S)).filter (fun z => MvPolynomial.eval z P = 0)
  have hZ : Z.card ≤ P.totalDegree * S.card := by
    rcases S.eq_empty_or_nonempty with hs | hs
    · simp [Z, hs, Fintype.piFinset_empty]
    · have ht : (0 : ℚ≥0) < S.card := by
        exact_mod_cast hs.card_pos
      have hb := MvPolynomial.schwartz_zippel_totalDegree hP S
      change (Z.card : ℚ≥0) / (S.card : ℚ≥0)^2 ≤ P.totalDegree / (S.card : ℚ≥0) at hb
      have hcross := (div_le_div_iff₀ (pow_pos ht 2) ht).mp hb
      have hmul : (Z.card : ℚ≥0) * S.card ≤ (P.totalDegree * (S.card : ℚ≥0)) * S.card := by
        simpa [pow_two, mul_assoc] using hcross
      exact_mod_cast (le_of_mul_le_mul_right hmul ht)
  have hsrc : ((A ×ˢ B).filter (fun z => MvPolynomial.eval ![z.1, z.2] P = 0)).card ≤
      Z.card := by
    apply Finset.card_le_card_of_injOn (fun z : K × K => ![z.1, z.2])
    · intro z hz
      obtain ⟨hAB, hPz⟩ := Finset.mem_filter.mp hz
      obtain ⟨hA, hB⟩ := Finset.mem_product.mp hAB
      change (![z.1, z.2] : Fin 2 → K) ∈ Z
      dsimp only [Z]
      rw [Finset.mem_filter]
      refine ⟨?_, hPz⟩
      apply Fintype.mem_piFinset.mpr
      intro i
      fin_cases i
      · exact Finset.mem_union_left _ hA
      · exact Finset.mem_union_right _ hB
    · intro z _ w _ he
      exact Prod.ext (congrFun he 0) (congrFun he 1)
  exact hsrc.trans (hZ.trans (Nat.mul_le_mul_left _ (Finset.card_union_le A B)))
end H3Polynomial
namespace H3LineSection
open EuclideanGeometry Finset MvPolynomial
open scoped Classical
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma p216 (d : Fin 2 →₀ ℕ) : d.sum (fun _ e => e) = d 0 + d 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma p192 {f : Fin 2 → MvPolynomial (Fin 2) ℂ}
    (hf : ∀ i, (f i).totalDegree ≤ 1) (P : MvPolynomial (Fin 2) ℂ) :
    (MvPolynomial.aeval f P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  apply Finset.sup_le
  intro d hd
  rw [MvPolynomial.aeval_monomial]
  have h1 : ((algebraMap ℂ (MvPolynomial (Fin 2) ℂ)) (coeffLegacy d P) * d.prod fun i e => f i ^ e).totalDegree
      ≤ (d.prod fun i e => f i ^ e).totalDegree := by
    have hc : (algebraMap ℂ (MvPolynomial (Fin 2) ℂ) (coeffLegacy d P)).totalDegree = 0 := by
      simp [MvPolynomial.algebraMap_eq]
    exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  refine h1.trans ?_
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  have hp0 : (f 0 ^ d 0).totalDegree ≤ d 0 :=
    (MvPolynomial.totalDegree_pow _ _).trans ((Nat.mul_le_mul_left (d 0) (hf 0)).trans_eq (Nat.mul_one _))
  have hp1 : (f 1 ^ d 1).totalDegree ≤ d 1 :=
    (MvPolynomial.totalDegree_pow _ _).trans ((Nat.mul_le_mul_left (d 1) (hf 1)).trans_eq (Nat.mul_one _))
  have hmul := (MvPolynomial.totalDegree_mul (f 0 ^ d 0) (f 1 ^ d 1)).trans (add_le_add hp0 hp1)
  refine hmul.trans ?_
  simpa only [p216] using le_totalDegree hd
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma p404 {G : MvPolynomial (Fin 2) ℂ} (hG : Irreducible G)
    (hdeg2 : 2 ≤ G.totalDegree) {α β : ℂ} {T : Finset (Fin 2 → ℂ)}
    (hcard : G.totalDegree < T.card)
    (hT_line : ∀ p ∈ T, p 1 = α * p 0 + β)
    (hT_zero : ∀ p ∈ T, MvPolynomial.eval (fun i => p i) G = 0) : False := by
  let f : Fin 2 → MvPolynomial (Fin 2) ℂ := ![X 0, X 1 + C α * X 0 + C β]
  let g : Fin 2 → MvPolynomial (Fin 2) ℂ := ![X 0, X 1 - C α * X 0 - C β]
  let φ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ := MvPolynomial.aeval f
  let ψ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ := MvPolynomial.aeval g
  have hgf : ∀ P, ψ (φ P) = P := by
    intro P
    have hcomp : ψ.comp φ = AlgHom.id ℂ (MvPolynomial (Fin 2) ℂ) := by
      apply MvPolynomial.algHom_ext
      intro i; fin_cases i
      · simp [φ, ψ, f, g]
      · simp [φ, ψ, f, g]; ring
    exact AlgHom.congr_fun hcomp P
  have hfg : ∀ P, φ (ψ P) = P := by
    intro P
    have hcomp : φ.comp ψ = AlgHom.id ℂ (MvPolynomial (Fin 2) ℂ) := by
      apply MvPolynomial.algHom_ext
      intro i; fin_cases i
      · simp [φ, ψ, f, g]
      · simp [φ, ψ, f, g]; ring
    exact AlgHom.congr_fun hcomp P
  let e : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
    AlgEquiv.ofAlgHom φ ψ (AlgHom.ext hfg) (AlgHom.ext hgf)
  let H : MvPolynomial (Fin 2) ℂ := φ G
  have hH_irr : Irreducible H := (MulEquiv.irreducible_iff e.toMulEquiv).mpr hG
  have hf_deg : ∀ i, (f i).totalDegree ≤ 1 := by
    intro i; fin_cases i
    · simp [f]
    · change (X 1 + C α * X 0 + C β : MvPolynomial (Fin 2) ℂ).totalDegree ≤ 1
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
      exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  have hg_deg : ∀ i, (g i).totalDegree ≤ 1 := by
    intro i; fin_cases i
    · simp [g]
    · change (X 1 - C α * X 0 - C β : MvPolynomial (Fin 2) ℂ).totalDegree ≤ 1
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by simp))
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
      exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  have hH_deg : H.totalDegree = G.totalDegree := by
    apply le_antisymm (p192 hf_deg G)
    have h1 := p192 hg_deg H
    rwa [show ψ H = G from hgf G] at h1
  let h : Polynomial ℂ := MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℂ)] H
  have hh_deg : h.natDegree ≤ H.totalDegree := by
    change (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℂ)] H).natDegree ≤ H.totalDegree
    conv_lhs => rw [H.as_sum, map_sum]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    apply Finset.sup_le
    intro d hd
    dsimp only [Function.comp_apply]
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases hd1 : d 1 = 0
    · rw [hd1, pow_zero, mul_one, Polynomial.algebraMap_eq]
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [Polynomial.natDegree_X_pow]
      have hle : d 0 + d 1 ≤ H.totalDegree := by
        simpa only [p216] using le_totalDegree hd
      omega
    · rw [zero_pow hd1, mul_zero, mul_zero, Polynomial.natDegree_zero]
      exact Nat.zero_le _
  have hh_eval : ∀ x : ℂ, Polynomial.eval x h = MvPolynomial.eval ![x, α * x + β] G := by
    intro x
    have h1 : Polynomial.eval x h = MvPolynomial.eval ![x, 0] H := by
      have : (Polynomial.evalRingHom x).comp (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℂ)]).toRingHom =
          MvPolynomial.eval ![x, 0] := by
        apply MvPolynomial.ringHom_ext
        · intro r; simp
        · intro i; fin_cases i <;> simp
      exact RingHom.congr_fun this H
    rw [h1]
    have h2 : (MvPolynomial.eval ![x, 0]).comp φ.toRingHom = MvPolynomial.eval ![x, α * x + β] := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp
      · intro i; fin_cases i <;> simp [φ, f]
    exact RingHom.congr_fun h2 G
  have hT_inj : Function.Injective (fun p : T => (p : (Fin 2 → ℂ)) 0) := by
    intro p q hpq
    dsimp only at hpq
    apply Subtype.ext
    ext i; fin_cases i
    · exact hpq
    · change (p : (Fin 2 → ℂ)) 1 = (q : (Fin 2 → ℂ)) 1
      rw [hT_line p.1 p.2, hT_line q.1 q.2, hpq]
  have hh_roots : ∀ p : T, Polynomial.eval ((p : (Fin 2 → ℂ)) 0) h = 0 := by
    intro p
    rw [hh_eval]
    have heq : ![(p : (Fin 2 → ℂ)) 0, α * (p : (Fin 2 → ℂ)) 0 + β] = (fun i => (p : (Fin 2 → ℂ)) i) := by
      ext i; fin_cases i
      · simp
      · change α * (p : (Fin 2 → ℂ)) 0 + β = (p : (Fin 2 → ℂ)) 1
        exact (hT_line p.1 p.2).symm
    rw [heq]
    exact hT_zero p.1 p.2
  have hh_zero : h = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero h hT_inj hh_roots
    rw [Fintype.card_coe]
    omega
  have hcoeff_zero : ∀ d : Fin 2 →₀ ℕ, d 1 = 0 → H.coeff d = 0 := by
    intro d hd1
    have hcoeff_h : h.coeff (d 0) = H.coeff d := by
      change (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℂ)] H).coeff (d 0) = H.coeff d
      conv_lhs => rw [H.as_sum, map_sum, Polynomial.finsetSum_coeff]
      have hterm : ((MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℂ)]) (monomial d (coeffLegacy d H))).coeff (d 0) =
          coeffLegacy d H := by
        rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
        simp [hd1, Polynomial.algebraMap_eq]
      rw [Finset.sum_eq_single d]
      · exact hterm
      · intro e _ hed
        rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        by_cases he1 : e 1 = 0
        · rw [he1, pow_zero, mul_one, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul_X_pow]
          split_ifs with he0
          · exfalso; apply hed
            ext i; fin_cases i
            · exact (by omega : e 0 = d 0)
            · exact (by omega : e 1 = d 1)
          · rfl
        · simp [zero_pow he1]
      · intro hd_not
        rw [hterm]
        exact MvPolynomial.notMem_support_iff.mp hd_not
    rw [← hcoeff_h, hh_zero, Polynomial.coeff_zero]
  have hdvd : X (1 : Fin 2) ∣ H := by
    refine ⟨∑ d ∈ H.support, MvPolynomial.monomial (d - Finsupp.single 1 1) (H.coeff d), ?_⟩
    rw [Finset.mul_sum]
    conv_lhs => rw [H.as_sum]
    apply Finset.sum_congr rfl
    intro d hd
    have hd1_pos : 1 ≤ d 1 := by
      by_contra h0
      exact MvPolynomial.mem_support_iff.mp hd (hcoeff_zero d (by omega))
    rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
    have hadd : Finsupp.single (1 : Fin 2) 1 + (d - Finsupp.single 1 1) = d := by
      ext i; fin_cases i
      · simp
      · simp; omega
    rw [hadd]
  have hX1_not_unit : ¬ IsUnit (X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) := by
    intro hu
    have := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hu).2
    simp at this
  obtain ⟨Q, hQ⟩ := hdvd
  have hQ_unit : IsUnit Q := (hH_irr.isUnit_or_isUnit hQ).resolve_left hX1_not_unit
  have h1 : H.totalDegree = 1 := by
    rw [hQ, totalDegree_mul_of_isDomain (MvPolynomial.X_ne_zero 1) hQ_unit.ne_zero,
      (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hQ_unit).2, MvPolynomial.totalDegree_X, add_zero]
  omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem prove_H2 :
  ∀ (G : MvPolynomial (Fin 2) ℂ) (p q : Fin 2 → ℂ) (B : Finset (Fin 2 → ℂ)),
    Irreducible G → 2 ≤ G.totalDegree → p ≠ q →
    (∀ r ∈ B, r ∈ line[ℂ, p, q] ∧ eval r G = 0) → B.card ≤ G.totalDegree := by
  intro G p q B hG hdeg hpq hB
  by_contra! hcard
  obtain ⟨σ, hdir⟩ : ∃ σ : Fin 2 ≃ Fin 2, q (σ 0) - p (σ 0) ≠ 0 := by
    by_cases h : q 0 = p 0
    · refine ⟨Equiv.swap 0 1, ?_⟩
      rw [Equiv.swap_apply_left, sub_ne_zero]
      intro he
      apply hpq
      ext i
      fin_cases i
      · exact h.symm
      · exact he.symm
    · exact ⟨Equiv.refl _, sub_ne_zero.mpr h⟩
  let flip (r : Fin 2 → ℂ) : Fin 2 → ℂ := fun i => r (σ i)
  have hflip : Function.Injective flip := fun r s h => by
    funext i
    simpa [flip] using congrFun h (σ.symm i)
  let G' := MvPolynomial.renameEquiv ℂ σ.symm G
  have hG' : Irreducible G' := (MulEquiv.irreducible_iff
    (MvPolynomial.renameEquiv ℂ σ.symm).toMulEquiv).mpr hG
  have hdeg' : G'.totalDegree = G.totalDegree := MvPolynomial.totalDegree_renameEquiv _ _
  let α := (q (σ 1) - p (σ 1)) / (q (σ 0) - p (σ 0))
  let β := p (σ 1) - α * p (σ 0)
  apply p404 hG' (hdeg' ▸ hdeg) (α := α) (β := β)
    (T := B.image flip) (by simpa [hdeg', Finset.card_image_of_injective _ hflip])
  · intro r hr
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hB x hx).1
    have hx' (i) : x i = t * (q i - p i) + p i := by
      simpa [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] using congrFun ht.symm i
    change x (σ 1) = α * x (σ 0) + β
    rw [hx' (σ 1), hx' (σ 0)]
    dsimp only [α, β]
    field_simp
    ring
  · intro r hr
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
    change MvPolynomial.eval (flip x) (MvPolynomial.rename σ.symm G) = 0
    rw [MvPolynomial.eval_rename]
    simpa [flip, Function.comp_def] using (hB x hx).2
end H3LineSection
namespace H3Campaign
noncomputable section
open Finset MvPolynomial H3ElekesSzabo Erdos101.Hypergraph
open scoped Classical BigOperators
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev PlanePoly := MvPolynomial (Fin 2) ℂ
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Tripoly := MvPolynomial (Fin 3) ℂ
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev FourPoly := MvPolynomial (Fin 4) ℂ
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Triple := ℝ × ℝ × ℝ
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Pair := ℝ × ℝ
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p40 (d : ℕ) : ℕ :=
  p24 d (p24 d (p24 d 2))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def eval3 (F : Tripoly) (x y z : ℂ) : ℂ :=
  eval ![x, y, z] F
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def eval2 (F : PlanePoly) (p : ℂ × ℂ) : ℂ :=
  eval ![p.1, p.2] F
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def eval4 (F : FourPoly) (p q : ℂ × ℂ) : ℂ :=
  eval ![p.1, p.2, q.1, q.2] F
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p1 (p : Pair) : ℂ × ℂ :=
  (p.1, p.2)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p44 (F : Tripoly) (t : Triple) : Prop :=
  eval3 F t.1 t.2.1 t.2.2 = 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure p12 (d n : ℕ) where
  curves : Fin 3 → PlanePoly
  irreducible : ∀ i, Irreducible (curves i)
  minDegree : ∀ i, 2 ≤ (curves i).totalDegree
  maxDegree : ∀ i, (curves i).totalDegree ≤ d
  eligible : ¬ Associated (curves 0) (curves 1) ∨ 4 ≤ (curves 0).totalDegree
  A : Finset ℝ
  B : Finset ℝ
  C : Finset ℝ
  cardA : A.card ≤ n
  cardB : B.card ≤ n
  cardC : C.card ≤ n
  triples : Finset Triple
  inProduct : triples ⊆ A ×ˢ (B ×ˢ C)
  pairFibres : p22 triples d
  projection : Tripoly
  projection_ne : projection ≠ 0
  degree_projection : projection.totalDegree ≤ p40 d
  onProjection : ∀ t ∈ triples, p44 projection t
  exactProjection : ∀ x y z : ℂ, eval3 projection x y z = 0 ↔
    ∃ a b c : ℂ, eval ![x, a] (curves 0) = 0 ∧ eval ![y, b] (curves 1) = 0 ∧
      eval ![z, c] (curves 2) = 0 ∧ (y - x) * (c - a) - (b - a) * (z - x) = 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p3 (F : Tripoly) : Prop :=
  Irreducible F ∧ ∀ i : Fin 3, 0 < degreeOf i F
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Active {d n : ℕ} (p : p12 d n) (F : Tripoly) (T : Finset Triple) : Prop :=
  p3 F ∧ F ∣ p.projection ∧ F.totalDegree ≤ p40 d ∧
    T ⊆ p.triples ∧ ∀ t ∈ T, p44 F t
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p88 : Prop :=
  ∀ d : ℕ, ∃ K : ℕ, ∀ (n : ℕ) (p : p12 d n),
    ∃ (factors : Finset Tripoly) (rows : Tripoly → Finset Triple),
      factors.card ≤ K ∧ (∀ F ∈ factors, Active p F (rows F)) ∧
      p.triples.card ≤ K * n + ∑ F ∈ factors, (rows F).card
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p5 (F : Tripoly) (x y z : ℂ) : Prop :=
  eval3 F x y z = 0 ∧ ∀ i : Fin 3, eval3 (pderiv i F) x y z ≠ 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p45 (F : Tripoly) (a b : ℂ × ℂ) (w : Fin 4 → ℂ) : Prop :=
  let u i x y j := eval3 (pderiv i F) x y (w j)
  u 1 a.1 b.1 0 * u 0 a.1 b.2 1 * u 0 a.2 b.1 2 * u 1 a.2 b.2 3 =
    u 0 a.1 b.1 0 * u 1 a.1 b.2 1 * u 1 a.2 b.1 2 * u 0 a.2 b.2 3
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def FourRoots (F : Tripoly) (a b : ℂ × ℂ) (w : Fin 4 → ℂ) : Prop :=
  p5 F a.1 b.1 (w 0) ∧ p5 F a.1 b.2 (w 1) ∧
    p5 F a.2 b.1 (w 2) ∧ p5 F a.2 b.2 (w 3)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p71 (F : Tripoly) (J : FourPoly) : Prop :=
  ∀ a b w, FourRoots F a b w → p45 F a b w → eval4 J a b = 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Slice (J : FourPoly) (a : ℂ × ℂ) (E : PlanePoly) : Prop :=
  ∀ b, eval2 E b = eval4 J a b
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure p30 (F : Tripoly) (J : FourPoly) (K : ℕ) where
  guard : PlanePoly
  guard_ne : guard ≠ 0
  forward : p71 F J
  regular : ∀ x y z, eval2 guard (x, y) ≠ 0 → eval3 F x y z = 0 → p5 F x y z
  reverse : ∀ a b : ℂ × ℂ,
    eval2 guard (a.1, b.1) ≠ 0 → eval2 guard (a.1, b.2) ≠ 0 →
    eval2 guard (a.2, b.1) ≠ 0 → eval2 guard (a.2, b.2) ≠ 0 →
    eval4 J a b = 0 → ∃ w, FourRoots F a b w ∧ p45 F a b w
  slice : J ≠ 0 → ∃ a E, E ≠ 0 ∧ E.totalDegree ≤ K ∧ Slice J a E
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p91 : Prop :=
  ∀ D : ℕ, ∃ K : ℕ, ∀ F : Tripoly, p3 F → F.totalDegree ≤ D →
    ∃ J : FourPoly, J.totalDegree ≤ K ∧ Nonempty (p30 F J K)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure p14 (F : Tripoly) where
  radius : ℝ
  positive : 0 < radius
  coord : Fin 3 → ℂ → ℂ
  continuous : ∀ i, ContinuousOn (coord i) (Metric.ball 0 radius)
  injective : ∀ i, Set.InjOn (coord i) (Metric.ball 0 radius)
  equation : ∀ u ∈ Metric.ball (0 : ℂ) radius, ∀ v ∈ Metric.ball (0 : ℂ) radius,
    ∀ w ∈ Metric.ball (0 : ℂ) radius,
    eval3 F (coord 0 u) (coord 1 v) (coord 2 w) = 0 ↔ u + v + w = 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p68 : Prop :=
  ∀ (F : Tripoly) (J : FourPoly) (K : ℕ),
    p3 F → p30 F J K → J = 0 → Nonempty (p14 F)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p70 : Prop :=
  ∀ (d n : ℕ) (p : p12 d n) (F : Tripoly), p3 F → F ∣ p.projection →
    p14 F → ∀ m : ℕ, ∃ q : (Fin 3 × ℤ) → Point,
      p49 q (p11 m) ∧
      Set.InjOn (fun a => q a 0) (p11 m) ∧
      ∀ a ∈ p11 m, eval (q a) (p.curves a.1) = 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure p6 (F : Tripoly) (K : ℕ) where
  equation : FourPoly
  degree : equation.totalDegree ≤ K
  guard : PlanePoly
  guard_ne : guard ≠ 0
  badY : Finset ℂ
  badZ : Finset ℂ
  regular : ∀ x y z, eval2 guard (y, z) ≠ 0 → eval3 F x y z = 0 → p5 F x y z
  exact : ∀ b c : ℂ × ℂ, eval2 guard (b.1, c.1) ≠ 0 → eval2 guard (b.2, c.2) ≠ 0 →
    (eval4 equation b c = 0 ↔
      ∃ x, p5 F x b.1 c.1 ∧ p5 F x b.2 c.2)
  goodY : ∀ y ∉ badY, (∃ z, eval2 guard (y, z) ≠ 0) ∧ ∀ x, ∃ z, eval3 F x y z ≠ 0
  goodZ : ∀ z ∉ badZ, (∃ y, eval2 guard (y, z) ≠ 0) ∧ ∀ x, ∃ y, eval3 F x y z ≠ 0
  primal : ℂ × ℂ → PlanePoly
  primal_eval : ∀ b c, eval2 (primal b) c = eval4 equation b c
  primal_degree : ∀ b, (primal b).totalDegree ≤ K
  primal_ne : ∀ b : ℂ × ℂ, b.1 ∉ badY → b.2 ∉ badY → primal b ≠ 0
  dual : ℂ × ℂ → PlanePoly
  dual_eval : ∀ b c, eval2 (dual c) b = eval4 equation b c
  dual_degree : ∀ c, (dual c).totalDegree ≤ K
  dual_ne : ∀ c : ℂ × ℂ, c.1 ∉ badZ → c.2 ∉ badZ → dual c ≠ 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Admissible {F : Tripoly} {K : ℕ} (w : p6 F K) (T : Finset Triple) : Prop :=
  ∀ t ∈ T, p44 F t ∧ (t.2.1 : ℂ) ∉ w.badY ∧ (t.2.2 : ℂ) ∉ w.badZ ∧
    eval2 w.guard (t.2.1, t.2.2) ≠ 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p87 : Prop :=
  ∀ D : ℕ, ∃ K : ℕ, ∀ F : Tripoly, p3 F → F.totalDegree ≤ D →
    ∃ w : p6 F K,
      ∀ (d n : ℕ) (A B C : Finset ℝ) (T : Finset Triple),
        A.card ≤ n → B.card ≤ n → C.card ≤ n → T ⊆ A ×ˢ (B ×ˢ C) →
        p22 T d → (∀ t ∈ T, p44 F t) →
        ∃ S ⊆ T, T.card ≤ K * d * n + S.card ∧ Admissible w S
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def NonAxis (P : PlanePoly) : Prop :=
  Irreducible P ∧ 0 < degreeOf 0 P ∧ 0 < degreeOf 1 P
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p54 {F : Tripoly} {K : ℕ} (w : p6 F K)
    (E : PlanePoly) : Prop :=
  ∀ γ δ : PlanePoly, NonAxis γ → NonAxis δ →
    (∀ b c, eval2 γ b = 0 → eval2 δ c = 0 → eval4 w.equation b c = 0) → γ ∣ E
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p92 : Prop :=
  ∀ (F : Tripoly) (K : ℕ) (w : p6 F K) (J : FourPoly),
    p3 F → p71 F J → ∀ a E, Slice J a E → p54 w E
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
noncomputable def p13 (A C : Finset ℝ) (T : Finset Triple) (b : Pair) : Finset Pair :=
  (C ×ˢ C).filter fun c => ∃ x ∈ A, (x, b.1, c.1) ∈ T ∧ (x, b.2, c.2) ∈ T
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def incidences (B : Finset Pair) (row : Pair → Finset Pair) : ℕ :=
  ∑ b ∈ B, (row b).card
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p50 (B : Finset ℝ) (E : PlanePoly) : Finset Pair :=
  (B ×ˢ B).filter fun b => eval2 E (p1 b) ≠ 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p69 (B P : Finset Pair) (row : Pair → Finset Pair) (a μ : ℕ) : Prop :=
  ∃ bad : Pair → Finset Pair,
    (∀ c ∈ P, (bad c).card ≤ a) ∧
    ∀ c ∈ P, ∀ c' ∈ P, c' ∉ bad c →
      (B.filter fun b => c ∈ row b ∧ c' ∈ row b).card ≤ μ
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p90 : Prop :=
  ∀ d K L : ℕ, ∃ a μ loss : ℕ,
    ∀ (F : Tripoly) (w : p6 F K) (E : PlanePoly),
      E ≠ 0 → E.totalDegree ≤ L → p54 w E →
      ∀ (n : ℕ) (A B C : Finset ℝ) (T : Finset Triple),
        A.card ≤ n → B.card ≤ n → C.card ≤ n → T ⊆ A ×ˢ (B ×ˢ C) →
        p22 T d → Admissible w T →
        let row := p13 A C T
        p69 (p50 B E) (C ×ˢ C) row a μ ∧
          incidences (B ×ˢ B) row ≤ loss * n ^ 2 + incidences (p50 B E) row
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p89 : Prop :=
  ∀ K a μ : ℕ, ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧
    ∀ (n s : ℕ) (B C : Finset ℝ) (I : Finset Pair) (row : Pair → Finset Pair),
      1 ≤ s → s ≤ n → B.card ≤ n → C.card ≤ n → I ⊆ B ×ˢ B →
      (∀ b ∈ I, row b ⊆ C ×ˢ C) →
      (∀ b ∈ I, ∃ P : PlanePoly, P ≠ 0 ∧ P.totalDegree ≤ K ∧
        ∀ c ∈ row b, eval2 P (p1 c) = 0) →
      p69 I (C ×ˢ C) row a μ →
      (incidences I row : ℝ) ≤ u * s * (n : ℝ)^2 + v * (n : ℝ)^3 / Real.sqrt s
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p169 : Prop :=
  ∀ (d : ℕ) (ε : ℝ), 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    ∀ (p : p12 d n) (F : Tripoly) (T : Finset Triple),
      Active p F T → (T.card : ℝ) ≤ ε * (n : ℝ)^2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p170 : Prop :=
  ∀ (d : ℕ) (ε : ℝ), 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    ∀ p : p12 d n, (p.triples.card : ℝ) ≤ ε * (n : ℝ)^2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p268 : Prop :=
  ∀ {d n K : ℕ} (p : p12 d n) (F : Tripoly) (J : FourPoly),
    p3 F → F ∣ p.projection → p30 F J K → J ≠ 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
set_option maxHeartbeats 1200000 in
theorem p460 (hadd : p68) (hlift : p70) :
    p268 := by
  intro d n K p F J hF hdiv cert hJ
  obtain ⟨chart⟩ := hadd F J K hF cert hJ
  let m := (d + 3) * max d 3 * d + 1
  obtain ⟨q, hq, hsep, hzero⟩ := hlift d n p F hF hdiv chart m
  exact p432 (Nat.lt_succ_self _) q hq hsep
    p.curves p.irreducible p.maxDegree p.minDegree hzero p.eligible
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
set_option maxHeartbeats 1200000 in
theorem p242 {α β γ : Type*} {S T : Finset (α × β × γ)} {d : ℕ}
    (hS : S ⊆ T) (hT : p22 T d) : p22 S d := by
  exact ⟨fun a b => (card_le_card (filter_subset_filter _ hS)).trans (hT.1 a b),
    fun a c => (card_le_card (filter_subset_filter _ hS)).trans (hT.2.1 a c),
    fun b c => (card_le_card (filter_subset_filter _ hS)).trans (hT.2.2 b c)⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
set_option maxHeartbeats 1200000 in
theorem p56 {α : Type*} (s : Finset α) {p q : α → Prop}
    [DecidablePred p] [DecidablePred q] {d : ℕ} (h : ∀ t ∈ s, p t ↔ q t)
    (hq : (s.filter q).card ≤ d) : (s.filter p).card ≤ d := by
  rw [filter_congr h]
  exact hq
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p265 : Prop :=
  ∀ {A B C : Finset ℝ} {T : Finset Triple} {d : ℕ},
    T ⊆ A ×ˢ (B ×ˢ C) → p22 T d →
    T.card ^ 2 ≤ A.card * d * incidences (B ×ˢ B) (p13 A C T)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
set_option maxHeartbeats 1200000 in
theorem p307 : p265 := by
  classical
  intro A B C T d hT hf
  let row (x : ℝ) : Finset Pair := (B ×ˢ C).filter fun p => (x, p.1, p.2) ∈ T
  have hrow (p : Pair) : (A.filter (fun x => p ∈ row x)).card ≤ d := by
    apply le_trans _ (hf.2.2 p.1 p.2)
    apply card_le_card_of_injOn (fun x => (x, p.1, p.2))
    · intro x hx
      have hm := (mem_filter.mp (mem_filter.mp hx).2).2
      simp [hm]
    · intro x _ y _ h
      exact congrArg Prod.fst h
  have hsum : ∑ x ∈ A, (row x).card = T.card := by
    let f : (Σ _ : ℝ, Pair) → Triple := fun t => (t.1, t.2)
    have hi : Function.Injective f := by
      rintro ⟨a, p⟩ ⟨a', p'⟩ h
      cases h
      rfl
    have he : (A.sigma row).image f = T := by
      ext t
      constructor
      · intro ht
        obtain ⟨p, hp, rfl⟩ := mem_image.mp ht
        exact (mem_filter.mp (mem_sigma.mp hp).2).2
      · intro ht
        obtain ⟨ha, hp⟩ := mem_product.mp (hT ht)
        exact mem_image.mpr ⟨⟨t.1, t.2⟩, mem_sigma.mpr ⟨ha, mem_filter.mpr ⟨hp, ht⟩⟩, rfl⟩
    rw [← card_sigma, ← card_image_of_injective _ hi, he]
  let Q := @Finset.image _ (Pair × Pair)
    (@instDecidableEqProd Pair Pair (fun _ _ => Classical.propDecidable _)
      (fun _ _ => Classical.propDecidable _))
    Sigma.snd (A.sigma fun x => row x ×ˢ row x)
  have hQ : Q.card ≤ incidences (B ×ˢ B) (p13 A C T) := by
    rw [incidences, ← card_sigma]
    apply card_le_card_of_injOn
      (fun p : Pair × Pair => (⟨(p.1.1, p.2.1), (p.1.2, p.2.2)⟩ : Σ _ : Pair, Pair))
    · intro p hp
      obtain ⟨⟨x, q⟩, hq, rfl⟩ :=
        (@mem_image _ _ (@instDecidableEqProd Pair Pair (fun _ _ => Classical.propDecidable _)
          (fun _ _ => Classical.propDecidable _)) _ _ _).mp hp
      obtain ⟨hx, hq⟩ := mem_sigma.mp hq
      obtain ⟨h₁, h₂⟩ := mem_product.mp hq
      obtain ⟨h₁, ht₁⟩ := mem_filter.mp h₁
      obtain ⟨h₂, ht₂⟩ := mem_filter.mp h₂
      exact mem_sigma.mpr ⟨mem_product.mpr ⟨(mem_product.mp h₁).1, (mem_product.mp h₂).1⟩,
        mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp h₁).2, (mem_product.mp h₂).2⟩,
          x, hx, ht₁, ht₂⟩⟩
    · rintro ⟨⟨a, b⟩, ⟨c, e⟩⟩ _ ⟨⟨a', b'⟩, ⟨c', e'⟩⟩ _ h
      cases h
      rfl
  have henergy : (∑ x ∈ A, (row x).card) ^ 2 ≤ A.card * d * Q.card := by
    apply Erdos101Incidence.p330 A row d
    exact fun p => @p56 ℝ A _ _
      (fun x => @Finset.decidableMem Pair (fun _ _ => Classical.propDecidable _) p (row x))
      _ d (fun _ _ => Iff.rfl) (hrow p)
  rw [hsum] at henergy
  exact henergy.trans (Nat.mul_le_mul_left _ hQ)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
set_option maxHeartbeats 1200000 in
theorem p66 {A C : Finset ℝ} {T : Finset Triple} {b c : Pair} :
    c ∈ p13 A C T b ↔
      c ∈ C ×ˢ C ∧ ∃ x ∈ A, (x, b.1, c.1) ∈ T ∧ (x, b.2, c.2) ∈ T := by
  exact mem_filter
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
set_option maxHeartbeats 1200000 in
theorem p181 {F : Tripoly} {K : ℕ} (w : p6 F K)
    {A C : Finset ℝ} {T : Finset Triple} (hT : Admissible w T) {b : Pair}
    (hb : (p13 A C T b).Nonempty) :
    ∃ P : PlanePoly, P ≠ 0 ∧ P.totalDegree ≤ K ∧
      ∀ c ∈ p13 A C T b, eval2 P (p1 c) = 0 := by
  obtain ⟨c, hc⟩ := hb
  obtain ⟨_, x, _, h₁, h₂⟩ := p66.mp hc
  refine ⟨w.primal (p1 b),
    w.primal_ne _ (hT (x, b.1, c.1) h₁).2.1 (hT (x, b.2, c.2) h₂).2.1,
    w.primal_degree _, ?_⟩
  intro c hc
  obtain ⟨_, x, _, h₁, h₂⟩ := p66.mp hc
  have h₁' := hT (x, b.1, c.1) h₁
  have h₂' := hT (x, b.2, c.2) h₂
  rw [w.primal_eval]
  exact (w.exact (p1 b) (p1 c) h₁'.2.2.2 h₂'.2.2.2).mpr
    ⟨(x : ℂ), w.regular x b.1 c.1 h₁'.2.2.2 h₁'.1,
      w.regular x b.2 c.2 h₂'.2.2.2 h₂'.1⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
set_option maxHeartbeats 1200000 in
theorem p206 (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, (k : ℝ) * n ≤ ε * (n : ℝ)^2 := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((k : ℝ) / ε)
  refine ⟨N, fun n hn => ?_⟩
  have hkn : (k : ℝ) ≤ ε * n := by
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have h := (div_lt_iff₀ hε).mp (hN.trans_le hn')
    linarith
  simpa only [pow_two, mul_assoc] using mul_le_mul_of_nonneg_right hkn (Nat.cast_nonneg n)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
set_option maxHeartbeats 1200000 in
theorem p473 (hrect : p91)
    (hadd : p68) (hlift : p70)
    (hcollision : p87) (hshare : p92)
    (hpopular : p90) (hgrid : p89) : p169 := by
  intro d ε hε
  obtain ⟨L, hL⟩ := hrect (p40 d)
  obtain ⟨K, hK⟩ := hcollision (p40 d)
  obtain ⟨a, μ, loss, hcode⟩ := hpopular d K L
  obtain ⟨u, v, _, _, hgrid⟩ := hgrid K a μ
  obtain ⟨N₁, hN₁⟩ := Erdos101Incidence.p351
    ((d : ℝ) + 1) (u + loss) v (ε / 2) (by positivity) (by positivity)
  obtain ⟨N₂, hN₂⟩ := p206 (K * d) (show 0 < ε / 2 by positivity)
  refine ⟨max N₁ N₂, fun n hn p F T hT => ?_⟩
  obtain ⟨hF, hdiv, hdeg, hsub, hz⟩ := hT
  obtain ⟨J, _, ⟨rect⟩⟩ := hL F hF hdeg
  obtain ⟨fixed, E, hE, hEL, hs⟩ := rect.slice (p460 hadd hlift p F J hF hdiv rect)
  obtain ⟨w, hw⟩ := hK F hF hdeg
  have hpr := p.inProduct.trans' hsub
  have hpairs := p242 hsub p.pairFibres
  obtain ⟨S, hST, hdel, hS⟩ := hw d n p.A p.B p.C T p.cardA p.cardB p.cardC hpr hpairs hz
  have hSpr := hST.trans hpr
  have hSf := p242 hST hpairs
  let row := p13 p.A p.C S
  let I := p50 p.B E
  obtain ⟨hc, hloss⟩ := hcode F w E hE hEL (hshare F K w J hF rect.forward fixed E hs)
    n p.A p.B p.C S p.cardA p.cardB p.cardC hSpr hSf hS
  have hQ : (S.card : ℝ)^2 ≤ ((d : ℝ) + 1) * n * (incidences (p.B ×ˢ p.B) row : ℝ) := by
    have h := p307 hSpr hSf
    have hb : (S.card : ℝ)^2 ≤ (p.A.card : ℝ) * d * (incidences (p.B ×ˢ p.B) row : ℝ) := by
      exact_mod_cast h
    have ha : (p.A.card : ℝ) ≤ n := by exact_mod_cast p.cardA
    have hd : (d : ℝ) ≤ (d : ℝ) + 1 := by linarith
    calc
      _ ≤ _ := hb
      _ = (d : ℝ) * p.A.card * (incidences (p.B ×ˢ p.B) row : ℝ) := by ring
      _ ≤ _ := by gcongr
  have hSb := hN₁ n ((le_max_left N₁ N₂).trans hn)
    (S.card : ℝ) (incidences (p.B ×ˢ p.B) row : ℝ) hQ (by
      intro s hs₁ hsn
      have hi := hgrid n s p.B p.C I row hs₁ hsn p.cardB p.cardC (filter_subset ..)
        (fun b _ => filter_subset ..) (by
          intro b _
          by_cases hb : (row b).Nonempty
          · exact p181 w hS hb
          · exact ⟨1, one_ne_zero, by simp, fun c hc => (hb ⟨c, hc⟩).elim⟩) hc
      have hreal : (incidences (p.B ×ˢ p.B) row : ℝ) ≤
          (loss : ℝ) * (n : ℝ)^2 + (incidences I row : ℝ) := by
        exact_mod_cast hloss
      have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs₁
      have hln : (loss : ℝ) * (n : ℝ)^2 ≤ (loss : ℝ) * s * (n : ℝ)^2 := by
        calc
          _ = (loss : ℝ) * 1 * (n : ℝ)^2 := by ring
          _ ≤ _ := by gcongr
      linarith [show (u + (loss : ℝ)) * s * (n : ℝ)^2 =
        u * s * (n : ℝ)^2 + (loss : ℝ) * s * (n : ℝ)^2 by ring])
  have hdel' : (T.card : ℝ) ≤ ((K * d : ℕ) : ℝ) * n + S.card := by exact_mod_cast hdel
  linarith [hN₂ n ((le_max_right N₁ N₂).trans hn)]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
set_option maxHeartbeats 1200000 in
theorem p474 (hcover : p88) (hsmall : p169) :
    p170 := by
  intro d ε hε
  obtain ⟨K, hK⟩ := hcover d
  let η := ε / (2 * ((K : ℝ) + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨N₁, hN₁⟩ := hsmall d η hη
  obtain ⟨N₂, hN₂⟩ := p206 K (show 0 < ε / 2 by positivity)
  refine ⟨max N₁ N₂, fun n hn p => ?_⟩
  obtain ⟨fs, rows, hcard, hrow, hsum⟩ := hK n p
  have hsum' : (p.triples.card : ℝ) ≤ (K : ℝ) * n + ∑ F ∈ fs, ((rows F).card : ℝ) := by
    exact_mod_cast hsum
  have hcard' : (fs.card : ℝ) ≤ K := by exact_mod_cast hcard
  have hηK : (K : ℝ) * η ≤ ε / 2 := by
    have heq : ((K : ℝ) + 1) * η = ε / 2 := by dsimp [η]; field_simp
    linarith
  have hrows : ∑ F ∈ fs, ((rows F).card : ℝ) ≤ (ε / 2) * (n : ℝ)^2 := by
    calc
      _ ≤ ∑ _F ∈ fs, η * (n : ℝ)^2 :=
        sum_le_sum (fun F hF => hN₁ n ((le_max_left N₁ N₂).trans hn) p F (rows F) (hrow F hF))
      _ = (fs.card : ℝ) * η * (n : ℝ)^2 := by simp [mul_assoc]
      _ ≤ (K : ℝ) * η * (n : ℝ)^2 := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right hηK (by positivity)
  linarith [hN₂ n ((le_max_right N₁ N₂).trans hn)]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
set_option maxHeartbeats 1200000 in
theorem p148 {α β ι κ : Type*}
    [DecidableEq β] [DecidableEq ι] [DecidableEq κ] (S : Finset α) (f : α → β)
    (q : β → κ) (key : α → ι) (g : ι → κ) (hg : Function.Injective g)
    (hcomp : ∀ x, q (f x) = g (key x)) (d : ℕ)
    (hS : ∀ i, (S.filter (fun x => key x = i)).card ≤ d) (k : κ) :
    ((S.image f).filter (fun y => q y = k)).card ≤ d := by
  classical
  have hf : (S.image f).filter (fun y => q y = k) =
      (S.filter (fun x => q (f x) = k)).image f := by
    ext y
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hk⟩
      exact ⟨x, ⟨hx, hk⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hk⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, hk⟩
  rw [hf]
  apply card_image_le.trans
  by_cases h : ∃ x ∈ S, q (f x) = k
  · obtain ⟨x, _, hx⟩ := h
    apply le_trans (card_le_card ?_) (hS (key x))
    intro y hy
    obtain ⟨hy, hky⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hy, hg ((hcomp y).symm.trans (hky.trans (hx.symm.trans (hcomp x))))⟩
  · have he : S.filter (fun x => q (f x) = k) = ∅ :=
      eq_empty_iff_forall_notMem.mpr (fun x hx => h ⟨x, (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩)
    simp [he]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
set_option maxHeartbeats 1200000 in
theorem p416 {α β γ α' β' γ' : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    [DecidableEq α'] [DecidableEq β'] [DecidableEq γ'] (S : Finset (α × β × γ))
    (f : α → α') (g : β → β') (h : γ → γ')
    (hf : Function.Injective f) (hg : Function.Injective g) (hh : Function.Injective h)
    {d : ℕ} (hS : p22 S d) :
    p22 (S.image (fun t => (f t.1, g t.2.1, h t.2.2))) d := by
  classical
  let mapTriple (t : α × β × γ) : α' × β' × γ' := (f t.1, g t.2.1, h t.2.2)
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    refine p56 _ (q := fun t => (t.1, t.2.1) = (a, b))
      (fun _ _ => by rw [Prod.mk.injEq]) ?_
    exact p148 S mapTriple
      (fun t => (t.1, t.2.1)) (fun t => (t.1, t.2.1)) (Prod.map f g)
      (fun _ _ e => Prod.ext (hf (congrArg Prod.fst e)) (hg (congrArg Prod.snd e)))
      (fun _ => rfl) d
      (fun ⟨a, b⟩ => p56 S (fun _ _ => by rw [Prod.mk.injEq]) (hS.1 a b)) (a, b)
  · intro a c
    refine p56 _ (q := fun t => (t.1, t.2.2) = (a, c))
      (fun _ _ => by rw [Prod.mk.injEq]) ?_
    exact p148 S mapTriple
      (fun t => (t.1, t.2.2)) (fun t => (t.1, t.2.2)) (Prod.map f h)
      (fun _ _ e => Prod.ext (hf (congrArg Prod.fst e)) (hh (congrArg Prod.snd e)))
      (fun _ => rfl) d
      (fun ⟨a, c⟩ => p56 S (fun _ _ => by rw [Prod.mk.injEq]) (hS.2.1 a c)) (a, c)
  · intro b c
    refine p56 _ (q := fun t => t.2 = (b, c))
      (fun _ _ => ⟨fun e => Prod.ext e.1 e.2, fun e => ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩⟩) ?_
    exact p148 S mapTriple
      Prod.snd Prod.snd (Prod.map g h)
      (fun _ _ e => Prod.ext (hg (congrArg Prod.fst e)) (hh (congrArg Prod.snd e)))
      (fun _ => rfl) d
      (fun ⟨b, c⟩ => p56 S
        (fun _ _ => ⟨fun e => ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩, fun e => Prod.ext e.1 e.2⟩)
        (hS.2.2 b c))
      (b, c)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
set_option maxHeartbeats 1200000 in
open scoped Affine in
theorem p415 (hsmall : p170) : H3Real := by
  classical
  intro d ε hε
  obtain ⟨N, hN⟩ := hsmall d ε hε
  refine ⟨N, fun n hn G H I hiG hiH hiI hlG hlH hlI huG huH huI he
    U V W hU hV hW hzU hzV hzW hrU hrV hrW => ?_⟩
  let curves : Fin 3 → PlanePoly := ![G, H, I]
  have hi (i : Fin 3) : Irreducible (curves i) := by
    fin_cases i <;> assumption
  have hl (i : Fin 3) : 2 ≤ (curves i).totalDegree := by
    fin_cases i <;> assumption
  have hu (i : Fin 3) : (curves i).totalDegree ≤ d := by
    fin_cases i <;> assumption
  let realPart (p : Point) : Fin 2 → ℝ := fun i => (p i).re
  let S := (U ∪ V ∪ W).image realPart
  obtain ⟨s, hsep, P, hP, hdP, hexact⟩ :=
    p375 S d curves (fun i => by have := hl i; omega) hu
      (fun p q hpq B hB => H3LineSection.prove_H2 I p q B hiI hlI hpq hB)
  let φ (p : Point) : ℝ := (p 0).re + s * (p 1).re
  have hreal : RealSample (U ∪ V ∪ W) := by
    intro p hp i
    rcases mem_union.mp hp with huv | hw
    · rcases mem_union.mp huv with hu | hv
      · exact hrU p hu i
      · exact hrV p hv i
    · exact hrW p hw i
  have hproj : Set.InjOn φ (↑(U ∪ V ∪ W) : Set Point) := by
    intro p hp q hq hpq
    have h := hsep (mem_image_of_mem realPart hp) (mem_image_of_mem realPart hq) hpq
    funext i
    exact Complex.ext (congrFun h i) ((hreal p hp i).trans (hreal q hq i).symm)
  have hcast (p : Point) (hp : p ∈ U ∪ V ∪ W) :
      (φ p : ℂ) = p 0 + (s : ℂ) * p 1 := by
    apply Complex.ext <;> simp [φ, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, hreal p hp]
  have hUS : U ⊆ U ∪ V ∪ W := subset_union_left.trans subset_union_left
  have hVS : V ⊆ U ∪ V ∪ W := subset_union_right.trans subset_union_left
  have hWS : W ⊆ U ∪ V ∪ W := subset_union_right
  have hφ (X : Finset Point) (hX : X ⊆ U ∪ V ∪ W) :
      Function.Injective (fun x : X => φ x) :=
    fun p q e => Subtype.ext (hproj (hX p.2) (hX q.2) e)
  let f (t : U × V × W) : Triple := (φ t.1, φ t.2.1, φ t.2.2)
  have hf : Function.Injective f := by
    intro a b e
    exact Prod.ext (hφ U hUS (congrArg Prod.fst e))
      (Prod.ext (hφ V hVS (congrArg (fun t : Triple => t.2.1) e))
        (hφ W hWS (congrArg (fun t : Triple => t.2.2) e)))
  let T := (p36 U V W).image f
  have lineBound (X : Finset Point) (F : PlanePoly) (hF : Irreducible F)
      (h₁ : 2 ≤ F.totalDegree) (h₂ : F.totalDegree ≤ d)
      (hX : ∀ p ∈ X, eval p F = 0) : LineBound X d := by
    intro p q hpq
    exact (H3LineSection.prove_H2 F p q _ hF h₁ hpq
      (fun r hr => ⟨(mem_filter.mp hr).2, hX r (mem_filter.mp hr).1⟩)).trans h₂
  let σ := p160 (s : ℂ)
  let p : p12 d n := {
    curves := fun i => σ (curves i)
    irreducible := fun i => (hi i).map σ.toMulEquiv
    minDegree := fun i => (p166 (s : ℂ) (curves i)).symm ▸ hl i
    maxDegree := fun i => (p166 (s : ℂ) (curves i)).symm ▸ hu i
    eligible := by
      rcases he with hne | h₄
      · left
        intro e
        apply hne
        simpa [σ, curves] using e.map σ.symm.toRingEquiv.toMonoidHom
      · right
        rw [p166]
        exact h₄
    A := U.image φ
    B := V.image φ
    C := W.image φ
    cardA := card_image_le.trans hU
    cardB := card_image_le.trans hV
    cardC := card_image_le.trans hW
    triples := T
    inProduct := by
      intro z hz
      obtain ⟨t, _, rfl⟩ := mem_image.mp hz
      exact mem_product.mpr ⟨mem_image_of_mem φ t.1.2,
        mem_product.mpr ⟨mem_image_of_mem φ t.2.1.2, mem_image_of_mem φ t.2.2.2⟩⟩
    pairFibres := p416 (p36 U V W) _ _ _ (hφ U hUS) (hφ V hVS) (hφ W hWS)
      (p451 (lineBound U G hiG hlG huG hzU)
        (lineBound V H hiH hlH huH hzV) (lineBound W I hiI hlI huI hzW))
    projection := P
    projection_ne := hP
    degree_projection := hdP
    onProjection := by
      intro z hz
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hz
      have hproper := p46.mp ht
      have hdet := (p233 hproper.1).mp hproper.2.2.2
      have ha := hcast t.1 (hUS t.1.2)
      have hb := hcast t.2.1 (hVS t.2.1.2)
      have hc := hcast t.2.2 (hWS t.2.2.2)
      change eval3 P (φ t.1) (φ t.2.1) (φ t.2.2) = 0
      refine (hexact _ _ _).mpr ⟨t.1.val 1, t.2.1.val 1, t.2.2.val 1, ?_, ?_, ?_, ?_⟩
      · rw [ha, add_sub_cancel_right]
        rw [show ![t.1.val 0, t.1.val 1] = t.1.val by funext i; fin_cases i <;> rfl]
        exact hzU t.1 t.1.2
      · rw [hb, add_sub_cancel_right]
        rw [show ![t.2.1.val 0, t.2.1.val 1] = t.2.1.val by funext i; fin_cases i <;> rfl]
        exact hzV t.2.1 t.2.1.2
      · rw [hc, add_sub_cancel_right]
        rw [show ![t.2.2.val 0, t.2.2.val 1] = t.2.2.val by funext i; fin_cases i <;> rfl]
        exact hzW t.2.2 t.2.2.2
      · rw [ha, hb, hc]
        dsimp [area] at hdet
        linear_combination hdet
    exactProjection := by
      intro x y z
      simpa only [eval3, σ, p345] using hexact x y z }
  have hbound := hN n hn p
  change (T.card : ℝ) ≤ ε * (n : ℝ)^2 at hbound
  rw [show T.card = (p36 U V W).card from card_image_of_injective _ hf,
    p289] at hbound
  have hfilter : ((U ×ˢ (V ×ˢ W)).filter fun t => Proper t.1 t.2.1 t.2.2) =
      ((U ×ˢ (V ×ˢ W)).filter fun t =>
        t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ∈ line[ℂ, t.1, t.2.1]) :=
    filter_congr (fun _ _ => Iff.rfl)
  rwa [hfilter] at hbound
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
set_option maxHeartbeats 1200000 in
theorem assembly :
    (p88 ∧ p91 ∧ p68 ∧ p70 ∧
      p87 ∧ p92 ∧ p90 ∧
      p89) → H3ElekesSzabo.H3Real := by
  rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩
  exact p415
    (p474 h₁ (p473 h₂ h₃ h₄ h₅ h₆ h₇ h₈))
end
end H3Campaign
namespace H3Campaign.T01
open Finset MvPolynomial UniqueFactorizationMonoid Erdos101.Hypergraph
open scoped Classical BigOperators
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
noncomputable local instance : StrongNormalizationMonoid Tripoly :=
  UniqueFactorizationMonoid.strongNormalizationMonoid
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p286 (s : Multiset Tripoly)
    (hs : ∀ F ∈ s, Irreducible F) : s.card ≤ s.prod.totalDegree := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons F s ih =>
    have hF := hs F (Multiset.mem_cons_self _ _)
    have hs' : ∀ G ∈ s, Irreducible G :=
      fun G hG => hs G (Multiset.mem_cons_of_mem hG)
    have hprod : s.prod ≠ 0 := Multiset.prod_ne_zero fun h => (hs' 0 h).ne_zero rfl
    have hdeg : 1 ≤ F.totalDegree := by
      by_contra! h
      have heq := totalDegree_eq_zero_iff_eq_C.mp (Nat.lt_one_iff.mp h)
      have hc : F.coeff 0 ≠ 0 := by
        intro hc
        exact hF.ne_zero (by simpa [hc] using heq)
      exact hF.not_isUnit (isUnit_iff_totalDegree_of_isReduced.mpr
        ⟨isUnit_iff_ne_zero.mpr hc, Nat.lt_one_iff.mp h⟩)
    rw [Multiset.card_cons, Multiset.prod_cons, totalDegree_mul_of_isDomain hF.ne_zero hprod]
    simpa [Nat.add_comm] using Nat.add_le_add hdeg (ih hs')
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p388 {P : Tripoly} (hP : P ≠ 0) :
    (normalizedFactors P).toFinset.card ≤ P.totalDegree := by
  refine (Multiset.toFinset_card_le _).trans ((p286 _
    irreducible_of_normalized_factor).trans ?_)
  obtain ⟨u, hu⟩ := prod_normalizedFactors hP
  have hprod : (normalizedFactors P).prod ≠ 0 := fun h => hP (by rw [← hu, h, zero_mul])
  have hdeg := congrArg totalDegree hu
  rw [totalDegree_mul_of_isDomain hprod u.isUnit.ne_zero,
    (isUnit_iff_totalDegree_of_isReduced.mp u.isUnit).2, Nat.add_zero] at hdeg
  exact hdeg.le
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p486 {P : Tripoly} (hP : P ≠ 0) {t : Triple}
    (ht : p44 P t) :
    ∃ F ∈ (normalizedFactors P).toFinset, p44 F t := by
  let e : Tripoly →+* ℂ := eval ![(t.1 : ℂ), (t.2.1 : ℂ), (t.2.2 : ℂ)]
  obtain ⟨u, hu⟩ := prod_normalizedFactors hP
  change e P = 0 at ht
  rw [← hu, map_mul] at ht
  have hz : e (normalizedFactors P).prod = 0 :=
    (mul_eq_zero.mp ht).resolve_right (u.isUnit.map e).ne_zero
  rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hz
  obtain ⟨F, hF, hz⟩ := hz
  exact ⟨F, Multiset.mem_toFinset.mpr hF, hz⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p425 {F : Tripoly} {i : Fin 3}
    (hi : degreeOf i F = 0) :
    ∃ Q : PlanePoly, rename i.succAbove Q = F ∧ Q.totalDegree ≤ F.totalDegree := by
  have hvars : ↑F.vars ⊆ Set.range i.succAbove := by
    rw [Fin.range_succAbove]
    intro j hj
    change j ∈ F.vars at hj
    change j ≠ i
    intro hji
    subst j
    obtain ⟨m, hm, hmi⟩ := (mem_vars_iff_mem_support i).mp hj
    exact (Finsupp.mem_support_iff.mp hmi)
      (Nat.eq_zero_of_le_zero (hi ▸ monomial_le_degreeOf i hm))
  obtain ⟨Q, hQ⟩ := exists_rename_eq_of_vars_subset_range F i.succAbove
    Fin.succAbove_right_injective hvars
  let inverse := Function.invFun i.succAbove
  have hleft : inverse ∘ i.succAbove = id :=
    (Function.leftInverse_invFun Fin.succAbove_right_injective).comp_eq_id
  refine ⟨Q, hQ, ?_⟩
  have hback : rename inverse F = Q := by
    rw [← hQ, rename_rename, hleft, rename_id_apply]
  simpa only [hback] using totalDegree_rename_le inverse F
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def pairOf (i : Fin 3) (t : Triple) : Pair :=
  let x : Fin 3 → ℝ := ![t.1, t.2.1, t.2.2]
  (x (i.succAbove 0), x (i.succAbove 1))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p340 {i : Fin 3} {Q : PlanePoly} {F : Tripoly}
    (hQ : rename i.succAbove Q = F) (t : Triple) :
    eval2 Q (p1 (pairOf i t)) = eval3 F t.1 t.2.1 t.2.2 := by
  rw [← hQ, eval3, eval_rename, eval2]
  have hcoords : ![(p1 (pairOf i t)).1, (p1 (pairOf i t)).2] =
      ![(t.1 : ℂ), (t.2.1 : ℂ), (t.2.2 : ℂ)] ∘ i.succAbove := by
    funext j
    fin_cases j <;> fin_cases i <;> rfl
  rw [hcoords]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p93 {Q : PlanePoly} (hQ : Q ≠ 0) (A B : Finset ℝ) :
    ((A ×ˢ B).filter (fun b => eval2 Q (p1 b) = 0)).card ≤
      Q.totalDegree * (A.card + B.card) := by
  let cast : ℝ ↪ ℂ := ⟨Complex.ofReal, Complex.ofReal_injective⟩
  have hcast : ((A ×ˢ B).filter (fun b => eval2 Q (p1 b) = 0)).card ≤
      (((A.map cast) ×ˢ (B.map cast)).filter (fun b => eval ![b.1, b.2] Q = 0)).card := by
    apply card_le_card_of_injOn p1
    · intro b hb
      obtain ⟨hAB, hzero⟩ := mem_filter.mp hb
      obtain ⟨hA, hB⟩ := mem_product.mp hAB
      exact mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_map.mpr ⟨b.1, hA, rfl⟩, mem_map.mpr ⟨b.2, hB, rfl⟩⟩, hzero⟩
    · intro a _ b _ hab
      exact Prod.ext (cast.injective (congrArg Prod.fst hab))
        (cast.injective (congrArg Prod.snd hab))
  exact hcast.trans (by simpa using H3Polynomial.p167 hQ (A.map cast) (B.map cast))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p436 {d n : ℕ} (p : p12 d n)
    (i : Fin 3) (b : Pair) :
    (p.triples.filter (fun t => pairOf i t = b)).card ≤ d := by
  fin_cases i
  · change (p.triples.filter fun t => (t.2.1, t.2.2) = (b.1, b.2)).card ≤ d
    simpa only [Prod.mk.injEq] using p.pairFibres.2.2 b.1 b.2
  · change (p.triples.filter fun t => (t.1, t.2.2) = (b.1, b.2)).card ≤ d
    simpa only [Prod.mk.injEq] using p.pairFibres.2.1 b.1 b.2
  · change (p.triples.filter fun t => (t.1, t.2.1) = (b.1, b.2)).card ≤ d
    simpa only [Prod.mk.injEq] using p.pairFibres.1 b.1 b.2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p424 {d n : ℕ} (p : p12 d n) {F : Tripoly}
    (hF : F ≠ 0) (hdeg : F.totalDegree ≤ p40 d) {i : Fin 3}
    (hi : degreeOf i F = 0) :
    (p.triples.filter (p44 F)).card ≤ 2 * d * p40 d * n := by
  obtain ⟨Q, hQ, hdQ⟩ := p425 hi
  have hQne : Q ≠ 0 := by
    rintro rfl
    exact hF (by simpa using hQ.symm)
  let axes : Fin 3 → Finset ℝ := ![p.A, p.B, p.C]
  let A := axes (i.succAbove 0)
  let B := axes (i.succAbove 1)
  let Z := (A ×ˢ B).filter fun b => eval2 Q (p1 b) = 0
  let S := p.triples.filter (p44 F)
  have haxes (j : Fin 3) : (axes j).card ≤ n := by
    fin_cases j
    · exact p.cardA
    · exact p.cardB
    · exact p.cardC
  have hZ : Z.card ≤ p40 d * (n + n) :=
    (p93 hQne A B).trans
      (Nat.mul_le_mul (hdQ.trans hdeg) (Nat.add_le_add (haxes _) (haxes _)))
  have hmap : ∀ t ∈ S, pairOf i t ∈ Z := by
    intro t ht
    obtain ⟨hp, hz⟩ := mem_filter.mp ht
    obtain ⟨ha, hbc⟩ := mem_product.mp (p.inProduct hp)
    obtain ⟨hb, hc⟩ := mem_product.mp hbc
    refine mem_filter.mpr ⟨mem_product.mpr ?_, (p340 hQ t).trans hz⟩
    fin_cases i
    · exact ⟨hb, hc⟩
    · exact ⟨ha, hc⟩
    · exact ⟨ha, hb⟩
  change S.card ≤ _
  calc
    S.card = ∑ b ∈ Z, (S.filter (fun t => pairOf i t = b)).card :=
      card_eq_sum_card_fiberwise hmap
    _ ≤ ∑ _b ∈ Z, d := by
      refine sum_le_sum fun b _ => ?_
      exact (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans
        (p436 p i b)
    _ = Z.card * d := by simp
    _ ≤ p40 d * (n + n) * d := Nat.mul_le_mul_right _ hZ
    _ = 2 * d * p40 d * n := by ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem proof : p88 := by
  unfold p88
  intro d
  let D := p40 d
  let K := D + 2 * d * D ^ 2
  refine ⟨K, ?_⟩
  intro n p
  let all := (normalizedFactors p.projection).toFinset
  let good := all.filter fun F => ∀ i : Fin 3, 0 < degreeOf i F
  let bad := all.filter fun F => ¬ ∀ i : Fin 3, 0 < degreeOf i F
  let rows := fun F => p.triples.filter (p44 F)
  have hall : all.card ≤ D := (p388 p.projection_ne).trans p.degree_projection
  have hfactor (F : Tripoly) (hF : F ∈ all) :
      Irreducible F ∧ F ∣ p.projection ∧ F.totalDegree ≤ D := by
    have hm := Multiset.mem_toFinset.mp hF
    have hdvd := dvd_of_mem_normalizedFactors hm
    exact ⟨irreducible_of_normalized_factor _ hm, hdvd,
      (totalDegree_le_of_dvd_of_isDomain hdvd p.projection_ne).trans p.degree_projection⟩
  refine ⟨good, rows, ?_, ?_, ?_⟩
  · exact (card_le_card (filter_subset _ _)).trans (hall.trans (Nat.le_add_right _ _))
  · intro F hF
    obtain ⟨hm, hs⟩ := mem_filter.mp hF
    obtain ⟨hirr, hdvd, hdeg⟩ := hfactor F hm
    exact ⟨⟨hirr, hs⟩, hdvd, hdeg, filter_subset _ _, fun t ht => (mem_filter.mp ht).2⟩
  have hcover : p.triples.card ≤ ∑ F ∈ all, (rows F).card := by
    refine (card_le_card (t := all.biUnion rows) ?_).trans card_biUnion_le
    intro t ht
    obtain ⟨F, hF, hz⟩ := p486 p.projection_ne (p.onProjection t ht)
    exact mem_biUnion.mpr ⟨F, hF, mem_filter.mpr ⟨ht, hz⟩⟩
  have hbad : ∑ F ∈ bad, (rows F).card ≤ (2 * d * D ^ 2) * n := by
    calc
      ∑ F ∈ bad, (rows F).card ≤ ∑ _F ∈ bad, 2 * d * D * n := by
        refine sum_le_sum fun F hF => ?_
        obtain ⟨hm, hmissing⟩ := mem_filter.mp hF
        push Not at hmissing
        obtain ⟨i, hi⟩ := hmissing
        obtain ⟨hirr, _, hdeg⟩ := hfactor F hm
        exact p424 p hirr.ne_zero hdeg (Nat.eq_zero_of_le_zero hi)
      _ = bad.card * (2 * d * D * n) := by simp
      _ ≤ D * (2 * d * D * n) :=
        Nat.mul_le_mul_right _ ((card_le_card (filter_subset _ _)).trans hall)
      _ = (2 * d * D ^ 2) * n := by ring
  have hsplit : (∑ F ∈ good, (rows F).card) + ∑ F ∈ bad, (rows F).card =
      ∑ F ∈ all, (rows F).card := sum_filter_add_sum_filter_not all _ _
  rw [← hsplit] at hcover
  have hloss : (2 * d * D ^ 2) * n ≤ K * n :=
    Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  exact hcover.trans ((Nat.add_le_add_left (hbad.trans hloss) _).trans_eq (Nat.add_comm _ _))
end H3Campaign.T01
namespace H3Campaign.T02
open MvPolynomial H3ElekesSzabo
open scoped Classical BigOperators
noncomputable section
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p445 {F : Tripoly} {i : Fin 3}
    (hi : 0 < F.degreeOf i) : pderiv i F ≠ 0 := by
  rw [degreeOf_eq_sup, Finset.lt_sup_iff] at hi
  obtain ⟨s, hs, hsi⟩ := hi
  let t := s - Finsupp.single i 1
  have ht : t + Finsupp.single i 1 = s := Finsupp.sub_add_single_one_cancel hsi.ne'
  intro h
  have hz := coeff_pderiv (i := i) F t
  rw [h, MvPolynomial.coeff_zero, ht] at hz
  exact (mul_ne_zero (mem_support_iff.mp hs) (by exact_mod_cast Nat.succ_ne_zero (t i))) hz.symm
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p244 {F : Tripoly} {i : Fin 3} (hi : 0 < F.degreeOf i) :
    (pderiv i F).totalDegree < F.totalDegree := by
  have hF : 0 < F.totalDegree := hi.trans_le (degreeOf_le_totalDegree F i)
  rw [totalDegree, Finset.sup_lt_iff hF]
  intro s hs
  have hmem : s + Finsupp.single i 1 ∈ F.support := by
    apply mem_support_iff.mpr
    intro hz
    exact (mem_support_iff.mp hs) (by rw [coeff_pderiv, hz, zero_mul])
  have hsum := le_totalDegree hmem
  simp [Finsupp.sum_add_index'] at hsum
  omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p444 (F : Tripoly) (i : Fin 3) :
    (pderiv i F).totalDegree ≤ F.totalDegree := by
  by_cases h : 0 < F.degreeOf i
  · exact (p244 h).le
  · have hn : i ∉ F.vars := mt mem_vars_iff_degreeOf_ne_zero.mp (by omega)
    simp [pderiv_eq_zero_of_notMem_vars hn]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p17 (F : Tripoly) : Tripoly := rename (finRotate 3) F
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p16 (F : Tripoly) : ℕ := (p17 F).degreeOf 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def leading (F : Tripoly) : PlanePoly :=
  (finSuccEquiv ℂ 2 (p17 F)).coeff (p16 F)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p435 (F : Tripoly) : p16 F = F.degreeOf 2 := by
  exact degreeOf_rename_of_injective (finRotate 3).injective 2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p83 {F : Tripoly} (hF : p3 F) : p16 F ≠ 0 := by
  rw [p435]
  exact (hF.2 2).ne'
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p143 (F : Tripoly) (x y z : ℂ) :
    eval (Fin.cons z (![x, y] : Fin 2 → ℂ)) (p17 F) = eval3 F x y z := by
  rw [p17, eval_rename, eval3]
  apply congrArg (fun v => eval v F)
  funext i
  fin_cases i <;> rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p199 {k m n : ℕ}
    {f g : MvPolynomial (Fin (k + 1)) ℂ}
    (hf : f.degreeOf 0 ≤ m) (hg : g.degreeOf 0 ≤ n) (hm : m ≠ 0)
    {a : Fin k → ℂ} {t : ℂ}
    (hfz : eval (Fin.cons t a) f = 0) (hgz : eval (Fin.cons t a) g = 0) :
    eval a (p27 f g m n) = 0 := by
  let f₁ := (finSuccEquiv ℂ k f).map (eval a)
  let g₁ := (finSuccEquiv ℂ k g).map (eval a)
  have hf₁ : f₁.natDegree ≤ m :=
    Polynomial.natDegree_map_le.trans (by rwa [natDegree_finSuccEquiv])
  have hg₁ : g₁.natDegree ≤ n :=
    Polynomial.natDegree_map_le.trans (by rwa [natDegree_finSuccEquiv])
  obtain ⟨u, v, _, _, h⟩ :=
    Polynomial.exists_mul_add_mul_eq_C_resultant f₁ g₁ hf₁ hg₁ (Or.inl hm)
  rw [eval_eq_eval_mv_eval'] at hfz hgz
  change f₁.eval t = 0 at hfz
  change g₁.eval t = 0 at hgz
  have he := congrArg (Polynomial.evalRingHom t) h
  have hz : f₁.resultant g₁ m n = 0 := by simpa [hfz, hgz] using he.symm
  simpa only [f₁, g₁, p27, Polynomial.resultant_map_map] using hz
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p81 (F : Tripoly) (i : Fin 3) : PlanePoly :=
  p27 (p17 F) (p17 (pderiv i F))
    (p16 F) (p16 (pderiv i F))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def guard (F : Tripoly) : PlanePoly :=
  leading F * ∏ i : Fin 3, p81 F i
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p413 {F : Tripoly} (hF : p3 F) (i : Fin 3) :
    p81 F i ≠ 0 := by
  let e := renameEquiv ℂ (finRotate 3)
  have hf : Irreducible (p17 F) :=
    (MulEquiv.irreducible_iff e.toMulEquiv).mpr hF.1
  have hg : p17 (pderiv i F) ≠ 0 :=
    fun h => p445 (hF.2 i) (e.injective (h.trans e.map_zero.symm))
  have hd : (p17 (pderiv i F)).totalDegree < (p17 F).totalDegree := by
    change (e (pderiv i F)).totalDegree < (e F).totalDegree
    rw [totalDegree_renameEquiv, totalDegree_renameEquiv]
    exact p244 (hF.2 i)
  exact p138 hf (p83 hF) hg hd
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem guard_ne {F : Tripoly} (hF : p3 F) : guard F ≠ 0 := by
  have hF' : p17 F ≠ 0 := by
    intro hz
    exact p83 hF (by simp [p16, hz])
  have hl : leading F ≠ 0 := by
    rw [leading, p16, ← natDegree_finSuccEquiv, Polynomial.coeff_natDegree]
    apply Polynomial.leadingCoeff_ne_zero.mpr
    intro hz
    exact hF' ((finSuccEquiv ℂ 2).injective (hz.trans (map_zero (finSuccEquiv ℂ 2)).symm))
  exact mul_ne_zero hl (Finset.prod_ne_zero_iff.mpr fun i _ => p413 hF i)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p414 {F : Tripoly} {x y : ℂ} (h : eval2 (guard F) (x, y) ≠ 0) :
    eval2 (leading F) (x, y) ≠ 0 :=
  (mul_ne_zero_iff.mp (by simpa only [eval2, guard, map_mul] using h)).1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p82 {F : Tripoly} (hF : p3 F) {x y z : ℂ}
    (hg : eval2 (guard F) (x, y) ≠ 0) (hz : eval3 F x y z = 0) : p5 F x y z := by
  refine ⟨hz, fun i hi => ?_⟩
  have hr : eval2 (p81 F i) (x, y) = 0 :=
    p199 le_rfl le_rfl (p83 hF)
      ((p143 F x y z).trans hz) ((p143 (pderiv i F) x y z).trans hi)
  have hp : ∀ i : Fin 3, eval2 (p81 F i) (x, y) ≠ 0 := by
    have hprod : (∏ j : Fin 3, eval2 (p81 F j) (x, y)) ≠ 0 :=
      (mul_ne_zero_iff.mp (by simpa only [eval2, guard, map_mul, map_prod] using hg)).2
    exact fun j => Finset.prod_ne_zero_iff.mp hprod j (Finset.mem_univ j)
  exact hp i hr
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Corner := Fin 4 × Fin 4
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def point : (k : ℕ) → (Fin 4 → ℂ) → (Fin k → ℂ) → Fin (4 + k) → ℂ
  | 0, a, _ => a
  | k + 1, a, w => Fin.cons (w 0) (point k a (Fin.tail w))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem point_base (k : ℕ) (a : Fin 4 → ℂ) (w : Fin k → ℂ) (i : Fin 4) :
    point k a w (i.addNat k) = a i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (Fin.cons (w 0) (point k a (Fin.tail w)) : Fin ((4 + k) + 1) → ℂ)
      (i.addNat k).succ = a i
    exact ih (Fin.tail w)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def outputVar {k : ℕ} : Fin k → Fin (4 + k) :=
  Fin.castLE (Nat.le_add_left k 4)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p446 (k : ℕ) (a : Fin 4 → ℂ) (w : Fin k → ℂ) (i : Fin k) :
    point k a w (outputVar i) = w i := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · change (Fin.cons (w 0) (point k a (Fin.tail w)) : Fin ((4 + k) + 1) → ℂ)
        (outputVar j).succ = w j.succ
      exact ih (Fin.tail w) j
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def liftBase (k : ℕ) (c : Corner) (j : Fin 2) : Fin (4 + k) :=
  (![c.1, c.2] : Fin 2 → Fin 4) j |>.addNat k
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def liftCorner (F : Tripoly) (k : ℕ) (c : Corner) :
    MvPolynomial (Fin (4 + (k + 1))) ℂ :=
  rename (Fin.cons 0 (fun j => (liftBase k c j).succ)) (p17 F)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p247 (k : ℕ) (a : Fin 4 → ℂ) (w : Fin k → ℂ) (c : Corner) :
    point k a w ∘ liftBase k c = ![a c.1, a c.2] := by
  funext j
  fin_cases j <;> exact point_base k a w _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p201 (F : Tripoly) (k : ℕ) (a : Fin 4 → ℂ)
    (w : Fin k → ℂ) (c : Corner) (t : ℂ) :
    eval (Fin.cons t (point k a w)) (liftCorner F k c) = eval3 F (a c.1) (a c.2) t := by
  rw [liftCorner, eval_rename, ← p143]
  apply congrArg (fun v => eval v (p17 F))
  funext j
  refine Fin.cases rfl (fun i => ?_) j
  simpa only [Function.comp_apply, Fin.cons_succ] using congrFun (p247 k a w c) i
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p217 (F : Tripoly) (k : ℕ) (c : Corner) :
    finSuccEquiv ℂ (4 + k) (liftCorner F k c) =
      (finSuccEquiv ℂ 2 (p17 F)).map (rename (liftBase k c)).toRingHom := by
  let f : Fin 3 → Fin (4 + (k + 1)) := Fin.cons 0 (fun j => (liftBase k c j).succ)
  have h :
      (finSuccEquiv ℂ (4 + k)).toAlgHom.comp (rename f) =
        (Polynomial.mapAlgHom (rename (liftBase k c))).comp (finSuccEquiv ℂ 2).toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [f, finSuccEquiv_X_zero, Polynomial.coe_mapAlgHom]
    · simp [f, finSuccEquiv_X_succ, Polynomial.coe_mapAlgHom]
  exact DFunLike.congr_fun h (p17 F)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p231 (F : Tripoly) (k : ℕ) (c : Corner) :
    (liftCorner F k c).degreeOf 0 ≤ p16 F := by
  calc
    (liftCorner F k c).degreeOf 0 =
        (finSuccEquiv ℂ (4 + k) (liftCorner F k c)).natDegree :=
      (natDegree_finSuccEquiv _).symm
    _ = ((finSuccEquiv ℂ 2 (p17 F)).map (rename (liftBase k c)).toRingHom).natDegree :=
      congrArg Polynomial.natDegree (p217 F k c)
    _ ≤ (finSuccEquiv ℂ 2 (p17 F)).natDegree := Polynomial.natDegree_map_le
    _ = p16 F := natDegree_finSuccEquiv _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p420 (F : Tripoly) (k : ℕ) (c : Corner) :
    (liftCorner F k c).totalDegree ≤ F.totalDegree :=
  (totalDegree_rename_le _ _).trans (totalDegree_rename_le _ _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p338 (F : Tripoly) (k : ℕ) (a : Fin 4 → ℂ)
    (w : Fin k → ℂ) (c : Corner) :
    eval (point k a w) ((finSuccEquiv ℂ (4 + k) (liftCorner F k c)).coeff (p16 F)) =
      eval2 (leading F) (a c.1, a c.2) := by
  rw [p217, Polynomial.coeff_map]
  change eval (point k a w) (rename (liftBase k c) (leading F)) = _
  rw [eval_rename, p247]
  rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def nextBound (D B : ℕ) : ℕ := (D + B) * max D B
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def finalBound (D : ℕ) : ℕ → ℕ → ℕ
  | 0, B => B
  | k + 1, B => finalBound D k (nextBound D B)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p76 (F : Tripoly) (D : ℕ) :
    (cs : List Corner) → ℕ → MvPolynomial (Fin (4 + cs.length)) ℂ → FourPoly
  | [], _, P => P
  | c :: cs, B, P =>
    p76 F D cs (nextBound D B)
      (p27 (liftCorner F cs.length c) P (p16 F) B)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p139 {F : Tripoly} {D B k : ℕ} (c : Corner)
    {P : MvPolynomial (Fin (4 + (k + 1))) ℂ}
    (hF : F.totalDegree ≤ D) (hP : P.totalDegree ≤ B) :
    (p27 (liftCorner F k c) P (p16 F) B).totalDegree ≤ nextBound D B := by
  have hm : p16 F ≤ D :=
    (degreeOf_le_totalDegree _ _).trans ((totalDegree_rename_le _ _).trans hF)
  exact (p256 _ _ _ _).trans
    (Nat.mul_le_mul (Nat.add_le_add_right hm B)
      (max_le_max ((p420 F k c).trans hF) hP))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p327 {F : Tripoly} {D : ℕ} (hF : F.totalDegree ≤ D)
    (cs : List Corner) (B : ℕ) (P : MvPolynomial (Fin (4 + cs.length)) ℂ)
    (hP : P.totalDegree ≤ B) :
    (p76 F D cs B P).totalDegree ≤ finalBound D cs.length B := by
  induction cs generalizing B with
  | nil => exact hP
  | cons c cs ih => exact ih _ _ (p139 c hF hP)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p96 (F : Tripoly) (a : Fin 4 → ℂ) :
    (cs : List Corner) → (Fin cs.length → ℂ) → Prop
  | [], _ => True
  | c :: cs, w => eval3 F (a c.1) (a c.2) (w 0) = 0 ∧ p96 F a cs (Fin.tail w)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p147 (F : Tripoly) (a : Fin 4 → ℂ) : List Corner → Prop
  | [] => True
  | c :: cs => eval2 (guard F) (a c.1, a c.2) ≠ 0 ∧ p147 F a cs
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p328 {F : Tripoly} {D : ℕ}
    (hm : p16 F ≠ 0) (hF : F.totalDegree ≤ D) (a : Fin 4 → ℂ)
    (cs : List Corner) (B : ℕ) (P : MvPolynomial (Fin (4 + cs.length)) ℂ)
    (hP : P.totalDegree ≤ B) (w : Fin cs.length → ℂ)
    (hw : p96 F a cs w) (hz : eval (point cs.length a w) P = 0) :
    eval a (p76 F D cs B P) = 0 := by
  induction cs generalizing B with
  | nil => exact hz
  | cons c cs ih =>
    obtain ⟨hc, hcs⟩ := hw
    have hstep : eval (point cs.length a (Fin.tail w))
        (p27 (liftCorner F cs.length c) P (p16 F) B) = 0 :=
      p199 (k := 4 + cs.length)
        (p231 F cs.length c) ((degreeOf_le_totalDegree P 0).trans hP)
        hm ((p201 F cs.length a (Fin.tail w) c (w 0)).trans hc) hz
    exact ih _ _ (p139 c hF hP) (Fin.tail w) hcs hstep
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p329 {F : Tripoly} {D : ℕ}
    (hm : p16 F ≠ 0) (hF : F.totalDegree ≤ D) (a : Fin 4 → ℂ)
    (cs : List Corner) (B : ℕ) (P : MvPolynomial (Fin (4 + cs.length)) ℂ)
    (hP : P.totalDegree ≤ B) (hg : p147 F a cs)
    (hz : eval a (p76 F D cs B P) = 0) :
    ∃ w, p96 F a cs w ∧ eval (point cs.length a w) P = 0 := by
  induction cs generalizing B with
  | nil => exact ⟨Fin.elim0, trivial, hz⟩
  | cons c cs ih =>
    obtain ⟨hc, hcs⟩ := hg
    obtain ⟨w, hw, hres⟩ := ih _ _ (p139 c hF hP) hcs hz
    have hl : eval (point cs.length a w)
        ((finSuccEquiv ℂ (4 + cs.length) (liftCorner F cs.length c)).coeff (p16 F)) ≠ 0 :=
      (p338 F cs.length a w c).trans_ne (p414 hc)
    obtain ⟨t, ht, htP⟩ := (p140 (k := 4 + cs.length)
      (p231 F cs.length c) ((degreeOf_le_totalDegree P 0).trans hP)
      hm (point cs.length a w) hl).mp hres
    refine ⟨Fin.cons t w, ⟨?_, ?_⟩, ?_⟩
    · exact (p201 F cs.length a w c t).symm.trans ht
    · simpa only [Fin.tail_cons] using hw
    · simpa only [List.length_cons, point, Fin.cons_zero, Fin.tail_cons] using htP
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def corners : List Corner := [(0, 2), (0, 3), (1, 2), (1, 3)]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def corner (j : Fin 4) : Corner := corners.get j
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p95 (F : Tripoly) (i : Fin 3) (j : Fin 4) :
    MvPolynomial (Fin 8) ℂ :=
  rename ![(corner j).1.addNat 4, (corner j).2.addNat 4, outputVar j] (pderiv i F)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p337 (F : Tripoly) (i : Fin 3) (j : Fin 4) (a w : Fin 4 → ℂ) :
    eval (point 4 a w) (p95 F i j) =
      eval3 (pderiv i F) (a (corner j).1) (a (corner j).2) (w j) := by
  rw [p95, eval_rename, eval3]
  apply congrArg (fun v => eval v (pderiv i F))
  funext l
  fin_cases l
  · exact point_base 4 a w _
  · exact point_base 4 a w _
  · exact p446 4 a w j
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p73 (F : Tripoly) : MvPolynomial (Fin 8) ℂ :=
  let u := p95 F
  u 1 0 * u 0 1 * u 0 2 * u 1 3 - u 0 0 * u 1 1 * u 1 2 * u 0 3
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p257 {D : ℕ} {p q r s : MvPolynomial (Fin 8) ℂ}
    (hp : p.totalDegree ≤ D) (hq : q.totalDegree ≤ D)
    (hr : r.totalDegree ≤ D) (hs : s.totalDegree ≤ D) :
    (p * q * r * s).totalDegree ≤ 4 * D := by
  have h₁ := totalDegree_mul p q
  have h₂ := totalDegree_mul (p * q) r
  have h₃ := totalDegree_mul (p * q * r) s
  omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p123 {F : Tripoly} {D : ℕ} (hF : F.totalDegree ≤ D) :
    (p73 F).totalDegree ≤ 4 * D := by
  have h (i : Fin 3) (j : Fin 4) : (p95 F i j).totalDegree ≤ D :=
    (totalDegree_rename_le _ _).trans ((p444 F i).trans hF)
  rw [p73, sub_eq_add_neg]
  apply (totalDegree_add _ _).trans
  apply max_le
  · exact p257 (h _ _) (h _ _) (h _ _) (h _ _)
  · rw [totalDegree_neg]
    exact p257 (h _ _) (h _ _) (h _ _) (h _ _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def basePoint (a b : ℂ × ℂ) : Fin 4 → ℂ := ![a.1, a.2, b.1, b.2]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p198 (F : Tripoly) (a b : ℂ × ℂ) (w : Fin 4 → ℂ) :
    eval (point 4 (basePoint a b) w) (p73 F) = 0 ↔
      p45 F a b w := by
  simp only [p73, map_sub, map_mul, p337, sub_eq_zero]
  rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p188 (F : Tripoly) (a b : ℂ × ℂ) (w : Fin 4 → ℂ) :
    p96 F (basePoint a b) corners w ↔
      eval3 F a.1 b.1 (w 0) = 0 ∧ eval3 F a.1 b.2 (w 1) = 0 ∧
      eval3 F a.2 b.1 (w 2) = 0 ∧ eval3 F a.2 b.2 (w 3) = 0 := by
  change (_ ∧ _ ∧ _ ∧ _ ∧ True) ↔ _
  rw [and_true]
  rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p400 (F : Tripoly) (a b : ℂ × ℂ)
    (h₀ : eval2 (guard F) (a.1, b.1) ≠ 0) (h₁ : eval2 (guard F) (a.1, b.2) ≠ 0)
    (h₂ : eval2 (guard F) (a.2, b.1) ≠ 0) (h₃ : eval2 (guard F) (a.2, b.2) ≠ 0) :
    p147 F (basePoint a b) corners :=
  ⟨h₀, h₁, h₂, h₃, trivial⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def rectangle (F : Tripoly) (D : ℕ) : FourPoly :=
  p76 F D corners (4 * D) (p73 F)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p456 {F : Tripoly} {D : ℕ} (hF : p3 F)
    (hD : F.totalDegree ≤ D) : p71 F (rectangle F D) := by
  intro a b w hw hs
  obtain ⟨h₀, h₁, h₂, h₃⟩ := hw
  exact p328 (p83 hF) hD (basePoint a b) corners _ _
    (p123 hD) w ((p188 F a b w).mpr ⟨h₀.1, h₁.1, h₂.1, h₃.1⟩)
    ((p198 F a b w).mpr hs)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p461 {F : Tripoly} {D : ℕ} (hF : p3 F)
    (hD : F.totalDegree ≤ D) (a b : ℂ × ℂ)
    (h₀ : eval2 (guard F) (a.1, b.1) ≠ 0) (h₁ : eval2 (guard F) (a.1, b.2) ≠ 0)
    (h₂ : eval2 (guard F) (a.2, b.1) ≠ 0) (h₃ : eval2 (guard F) (a.2, b.2) ≠ 0)
    (hz : eval4 (rectangle F D) a b = 0) :
    ∃ w, FourRoots F a b w ∧ p45 F a b w := by
  obtain ⟨w, hw, hP⟩ := p329 (p83 hF) hD (basePoint a b)
    corners _ _ (p123 hD) (p400 F a b h₀ h₁ h₂ h₃) hz
  obtain ⟨hw₀, hw₁, hw₂, hw₃⟩ := (p188 F a b w).mp hw
  exact ⟨w, ⟨p82 hF h₀ hw₀, p82 hF h₁ hw₁,
    p82 hF h₂ hw₂, p82 hF h₃ hw₃⟩, (p198 F a b w).mp hP⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def fixFirst {k : ℕ} (F : MvPolynomial (Fin (k + 1)) ℂ) (x : ℂ) :
    MvPolynomial (Fin k) ℂ :=
  (finSuccEquiv ℂ k F).eval (C x)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p200 {k : ℕ} (F : MvPolynomial (Fin (k + 1)) ℂ)
    (x : ℂ) (a : Fin k → ℂ) : eval a (fixFirst F x) = eval (Fin.cons x a) F := by
  rw [fixFirst, eval_eq_eval_mv_eval']
  simpa only [eval_C] using
    (Polynomial.eval_map_apply (p := finSuccEquiv ℂ k F) (f := eval a) (C x)).symm
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p222 {k : ℕ} (F : MvPolynomial (Fin (k + 1)) ℂ) (x : ℂ) :
    (fixFirst F x).totalDegree ≤ F.totalDegree := by
  rw [fixFirst, Polynomial.eval_eq_sum, Polynomial.sum]
  apply totalDegree_finsetSum_le
  intro i _
  rw [← map_pow]
  exact (totalDegree_mul _ _).trans (by
    rw [totalDegree_C, add_zero]
    exact p43 F i)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p471 {J : FourPoly} {K : ℕ} (hK : J.totalDegree ≤ K) (hJ : J ≠ 0) :
    ∃ a E, E ≠ 0 ∧ E.totalDegree ≤ K ∧ Slice J a E := by
  have h : ∃ p : Fin 4 → ℂ, eval p J ≠ 0 := by
    by_contra! hz
    exact hJ (MvPolynomial.funext (fun p => (hz p).trans (map_zero _).symm))
  obtain ⟨p, hp⟩ := h
  let a := (p 0, p 1)
  let E := fixFirst (fixFirst J a.1) a.2
  have hE : Slice J a E := by
    intro b
    rw [eval2, eval4, show E = fixFirst (fixFirst J a.1) a.2 from rfl,
      p200, p200]
    rfl
  have hp' : eval4 J a (p 2, p 3) ≠ 0 := by
    have he : basePoint a (p 2, p 3) = p := by
      funext i
      fin_cases i <;> rfl
    exact (congrArg (fun v => eval v J) he).trans_ne hp
  refine ⟨a, E, ?_, (p222 _ _).trans ((p222 _ _).trans hK), hE⟩
  intro hz
  exact hp' ((hE (p 2, p 3)).symm.trans (by simp [eval2, hz]))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem proof : H3Campaign.p91 := by
  unfold H3Campaign.p91
  intro D
  refine ⟨finalBound D 4 (4 * D), fun F hF hD => ?_⟩
  have hJ : (rectangle F D).totalDegree ≤ finalBound D 4 (4 * D) :=
    p327 hD corners _ _ (p123 hD)
  exact ⟨rectangle F D, hJ, ⟨{
    guard := guard F
    guard_ne := guard_ne hF
    forward := p456 hF hD
    regular := fun _ _ _ => p82 hF
    reverse := p461 hF hD
    slice := p471 hJ
  }⟩⟩
end
end H3Campaign.T02
namespace H3Campaign.T03
noncomputable section
open MvPolynomial Set Filter Metric H3ElekesSzabo
open scoped Topology NNReal
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Base := ℂ × ℂ
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Space := Base × ℂ
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def value (F : Tripoly) (p : Space) : ℂ :=
  eval3 F p.1.1 p.1.2 p.2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p2 (F : Tripoly) (i : Fin 3) (p : Space) : ℂ :=
  value (pderiv i F) p
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def linear₂ (a b : ℂ) : Base →L[ℂ] ℂ :=
  a • ContinuousLinearMap.fst ℂ ℂ ℂ + b • ContinuousLinearMap.snd ℂ ℂ ℂ
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
@[simp] theorem p232 (a b : ℂ) (v : Base) :
    linear₂ a b v = a * v.1 + b * v.2 := by
  simp [linear₂, smul_eq_mul]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p26 (F : Tripoly) (p : Space) : Space →L[ℂ] ℂ :=
  (linear₂ (p2 F 0 p) (p2 F 1 p)).comp (ContinuousLinearMap.fst ℂ Base ℂ) +
    p2 F 2 p • ContinuousLinearMap.snd ℂ Base ℂ
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
@[simp] theorem p494 (F : Tripoly) (p v : Space) :
    p26 F p v =
      p2 F 0 p * v.1.1 + p2 F 1 p * v.1.2 + p2 F 2 p * v.2 := by
  simp [p26, smul_eq_mul]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def axis (i : Fin 3) : Space →L[ℂ] ℂ :=
  ![(ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ Base ℂ),
    (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ Base ℂ),
    ContinuousLinearMap.snd ℂ Base ℂ] i
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
@[simp] theorem value_X (i : Fin 3) (p : Space) :
    value (X i) p = axis i p := by
  fin_cases i <;> simp [value, eval3, axis]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p228 (F : Tripoly) (p : Space) :
    HasStrictFDerivAt (value F) (p26 F p) p := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    have hd : p26 (C a) p = 0 := by
      apply ContinuousLinearMap.ext
      intro v
      simp [p2, value, eval3]
    rw [hd, show value (C a) = fun _ => a by funext q; simp [value, eval3]]
    exact hasStrictFDerivAt_const a p
  | add F G hF hG =>
    have hd : p26 (F + G) p = p26 F p + p26 G p := by
      apply ContinuousLinearMap.ext
      intro v
      simp [p2, value, eval3, add_mul]
      ring
    rw [hd, show value (F + G) = value F + value G by
      funext q
      simp [value, eval3]]
    exact hF.add hG
  | mul_X F i hF =>
    have hd : p26 (F * X i) p =
        value F p • axis i + value (X i) p • p26 F p := by
      apply ContinuousLinearMap.ext
      intro v
      fin_cases i <;> simp [p2, value, eval3, pderiv_X, axis, smul_eq_mul] <;> ring
    have hi : HasStrictFDerivAt (value (X i)) (axis i) p := by
      rw [show value (X i) = axis i by funext q; exact value_X i q]
      exact (axis i).hasStrictFDerivAt
    rw [hd, show value (F * X i) = value F * value (X i) by
      funext q
      simp [value, eval3]]
    exact hF.mul hi
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p99 (F : Tripoly) : Differentiable ℂ (value F) :=
  fun p => (p228 F p).hasFDerivAt.differentiableAt
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p193 (F : PlanePoly) : Differentiable ℂ (eval2 F) := by
  let ι : Fin 2 → Fin 3 := fun i => i.castSucc
  have he (p : Base) : value (rename ι F) (p, 0) = eval2 F p := by
    unfold value eval3 eval2
    rw [eval_rename]
    rw [show (![p.1, p.2, (0 : ℂ)] ∘ ι) = ![p.1, p.2] by
      funext i
      fin_cases i <;> rfl]
  rw [show eval2 F = value (rename ι F) ∘ (fun p : Base => (p, 0)) by
    funext p
    exact (he p).symm]
  exact (p99 (rename ι F)).comp
    (differentiable_id.prodMk (differentiable_const (0 : ℂ)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def inZ (F : Tripoly) : Polynomial PlanePoly :=
  finSuccEquiv ℂ 2 (rename (finRotate 3) F)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p429 (F : Tripoly) : (inZ F).natDegree = degreeOf 2 F := by
  rw [inZ, natDegree_finSuccEquiv, ← show finRotate 3 2 = 0 by decide]
  exact degreeOf_rename_of_injective (finRotate 3).injective 2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def specialize (F : Tripoly) (p : Base) : Polynomial ℂ :=
  (inZ F).map (eval ![p.1, p.2])
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
@[simp] theorem p252 (F : Tripoly) (p : Base) (z : ℂ) :
    (specialize F p).eval z = value F (p, z) := by
  rw [specialize, inZ, ← eval_eq_eval_mv_eval', eval_rename]
  congr 1
  exact congrArg eval (by
    funext i
    fin_cases i <;> rfl :
    Fin.cons z ![p.1, p.2] ∘ finRotate 3 = ![p.1, p.2, z])
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
@[simp] theorem p162 (F : Tripoly) (p : Base) (i : ℕ) :
    (specialize F p).coeff i = eval2 ((inZ F).coeff i) p :=
  Polynomial.coeff_map _ _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p476 {F : Tripoly} {p : Base}
    (h : eval2 (inZ F).leadingCoeff p ≠ 0) :
    (specialize F p).natDegree = (inZ F).natDegree :=
  Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ h
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p370 {G : PlanePoly} (hG : G ≠ 0) :
    ∃ p : Base, eval2 G p ≠ 0 := by
  by_contra! h
  apply hG
  apply MvPolynomial.funext
  intro f
  rw [map_zero, ← h (f 0, f 1)]
  unfold eval2
  rw [show ![f 0, f 1] = f by funext i; fin_cases i <;> rfl]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p362 {F : Tripoly} {J : FourPoly} {K : ℕ}
    (hF : p3 F) (rect : p30 F J K) :
    ∃ p : Base, eval2 rect.guard p ≠ 0 ∧ eval2 (inZ F).leadingCoeff p ≠ 0 := by
  have hdeg : 0 < (inZ F).natDegree := p429 F ▸ hF.2 2
  have hlead : (inZ F).leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr (fun h => by simp [h] at hdeg)
  obtain ⟨p, hp⟩ := p370 (mul_ne_zero rect.guard_ne hlead)
  change eval ![p.1, p.2] (rect.guard * (inZ F).leadingCoeff) ≠ 0 at hp
  rw [map_mul] at hp
  exact ⟨p, (mul_ne_zero_iff.mp hp).1, (mul_ne_zero_iff.mp hp).2⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def graphX (F : Tripoly) (p : Space) : ℂ :=
  -p2 F 0 p / p2 F 2 p
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def graphY (F : Tripoly) (p : Space) : ℂ :=
  -p2 F 1 p / p2 F 2 p
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p194 (F : Tripoly) (u : Space) (v : ℂ) :
    ((p26 F u).comp (ContinuousLinearMap.inr ℂ Base ℂ)) v =
      p2 F 2 u * v := by
  simp
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p320 {F : Tripoly} {u : Space}
    (hz : p2 F 2 u ≠ 0) :
    ((p26 F u).comp (ContinuousLinearMap.inr ℂ Base ℂ)).IsInvertible := by
  refine ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hz), ?_⟩
  apply ContinuousLinearMap.ext
  intro v
  rw [p194, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.unitsEquivAut_apply]
  exact mul_comm _ _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p229 {F : Tripoly} {u : Space} (hzero : value F u = 0)
    (hz : p2 F 2 u ≠ 0) :
    ∃ g : Base → ℂ,
      HasStrictFDerivAt g (linear₂ (graphX F u) (graphY F u)) u.1 ∧
      Tendsto g (𝓝 u.1) (𝓝 u.2) ∧
      (∀ᶠ v in 𝓝 u, value F v = 0 ↔ g v.1 = v.2) ∧
      (∀ᶠ p in 𝓝 u.1, value F (p, g p) = 0) := by
  let h := p228 F u
  let hzInv := p320 hz
  let L := (p26 F u).comp (ContinuousLinearMap.inr ℂ Base ℂ)
  have hi (c : ℂ) : L.inverse c = c / p2 F 2 u := by
    apply hzInv.inverse_apply_eq.mpr
    rw [p194]
    field_simp
  have hder :
      (-L.inverse).comp ((p26 F u).comp (ContinuousLinearMap.inl ℂ Base ℂ)) =
        linear₂ (graphX F u) (graphY F u) := by
    apply ContinuousLinearMap.ext
    intro v
    simp [hi, L, graphX, graphY, div_eq_mul_inv]
    ring
  refine ⟨h.implicitFunctionOfProdDomain hzInv, ?_,
    h.tendsto_implicitFunctionOfProdDomain hzInv, ?_, ?_⟩
  · rw [← hder]
    exact h.hasStrictFDerivAt_implicitFunctionOfProdDomain hzInv
  · simpa only [hzero] using h.eventually_apply_eq_iff_implicitFunctionOfProdDomain hzInv
  · simpa only [hzero] using h.eventually_apply_implicitFunctionOfProdDomain hzInv
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure RootChart (F : Tripoly) (center : Base) (root : ℂ) where
  g : Base → ℂ
  U : Set Base
  W : Set ℂ
  openU : IsOpen U
  openW : IsOpen W
  center_mem : center ∈ U
  root_mem : root ∈ W
  memW : ∀ p ∈ U, g p ∈ W
  equation : ∀ p ∈ U, ∀ z ∈ W, value F (p, z) = 0 ↔ g p = z
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem RootChart.zero {F : Tripoly} {p : Base} {z : ℂ} (c : RootChart F p z)
    {q : Base} (hq : q ∈ c.U) : value F (q, c.g q) = 0 :=
  (c.equation q hq _ (c.memW q hq)).2 rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem RootChart.hasStrictFDerivAt {F : Tripoly} {p : Base} {z : ℂ}
    (c : RootChart F p z) {q : Base} (hq : q ∈ c.U)
    (hz : p2 F 2 (q, c.g q) ≠ 0) :
    HasStrictFDerivAt c.g (linear₂ (graphX F (q, c.g q)) (graphY F (q, c.g q))) q := by
  obtain ⟨g, hder, hlim, _, hzero⟩ := p229 (c.zero hq) hz
  apply hder.congr_of_eventuallyEq
  filter_upwards [c.openU.mem_nhds hq, hlim (c.openW.mem_nhds (c.memW q hq)), hzero]
    with q' hq' hw hqzero
  exact ((c.equation q' hq' _ hw).mp hqzero).symm
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p376 {F : Tripoly} {p : Base} {z : ℂ}
    (h : p5 F p.1 p.2 z) : Nonempty (RootChart F p z) := by
  obtain ⟨g, _, hlim, hgraph, _⟩ := p229 (F := F) (u := (p, z)) h.1 (h.2 2)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hgraph
  have hW : ∀ᶠ q in 𝓝 p, g q ∈ ball z r := hlim (ball_mem_nhds z hr)
  have hbase : ∀ᶠ q in 𝓝 p, q ∈ ball p r := ball_mem_nhds p hr
  obtain ⟨U, hU, hUopen, hp⟩ := (mem_nhds_iff (X := Base)).mp (hbase.and hW)
  refine ⟨⟨g, U, ball z r, hUopen, isOpen_ball, hp, mem_ball_self hr,
    fun q hq => (hU hq).2, ?_⟩⟩
  intro q hq w hw
  apply hball
  rw [← ball_prod_same]
  exact ⟨(hU hq).1, hw⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p144 {G : PlanePoly} {p : Base} (h : eval2 G p ≠ 0) :
    ∀ᶠ q in 𝓝 p, eval2 G q ≠ 0 :=
  (isClosed_eq (p193 G).continuous continuous_const).isOpen_compl.mem_nhds h
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p485 {F : Tripoly} {p : Base}
    (hlead : eval2 (inZ F).leadingCoeff p ≠ 0) :
    ∃ R : ℝ, ∀ᶠ q in 𝓝 p, ∀ z, value F (q, z) = 0 → z ∈ closedBall (0 : ℂ) R := by
  let n := (inZ F).natDegree
  let c (i : ℕ) (q : Base) := ‖eval2 ((inZ F).coeff i) q‖₊
  let bound (q : Base) : ℝ≥0 := (Finset.range n).sup (fun i => c i q) / c n q + 1
  have hc (i : ℕ) : Continuous (c i) := (p193 _).continuous.nnnorm
  have hn : c n p ≠ 0 := by simpa [c, n, Polynomial.coeff_natDegree] using hlead
  have hb : ContinuousAt bound p :=
    ((ContinuousAt.finset_sup_apply (fun i _ => (hc i).continuousAt)).div
      (hc n).continuousAt hn).add continuousAt_const
  let R : ℝ≥0 := bound p + 1
  have hR : bound p < R := lt_add_of_pos_right _ zero_lt_one
  have hev : ∀ᶠ q in 𝓝 p, bound q < R := hb (Iio_mem_nhds hR)
  refine ⟨R, ?_⟩
  filter_upwards [p144 hlead, hev] with q hq hqR z hz
  have hd := p476 hq
  have hne : specialize F q ≠ 0 := by
    intro he
    have hcoeff := p162 F q n
    rw [he, Polynomial.coeff_zero, Polynomial.coeff_natDegree] at hcoeff
    exact hq hcoeff.symm
  have hroot : (specialize F q).IsRoot z := (p252 F q z).trans hz
  have hidentity : (specialize F q).cauchyBound = bound q := by
    simp only [Polynomial.cauchyBound, Polynomial.leadingCoeff, hd, p162, bound, n, c]
  have hlt := hroot.norm_lt_cauchyBound hne
  rw [hidentity] at hlt
  exact mem_closedBall_zero_iff.mpr (hlt.trans hqR).le

end
end H3Campaign.T03
end OMA.P_Erdos101_erdos_101_R1_H2
end
end
