import Conjectures.Erdos.P100.Part022

namespace Diameter100.AlgebraicGeometry
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem choose_ordered_block_size (m : ℕ) {r : ℝ} (hr : 1 ≤ r) (hm : r ≤ m) :
    ∃ b : ℕ, 0 < b ∧ (b:ℝ) ≤ 2*((m:ℝ)/r) ∧ (((m/b+1 : ℕ):ℝ) ≤ 2*r) := by
  let b := ⌈(m:ℝ)/r⌉₊
  have hp : 0 < r := zero_lt_one.trans_le hr
  have hv : 1 ≤ (m:ℝ)/r := (le_div_iff₀ hp).mpr (by simpa using hm)
  have hb : 0 < b := Nat.ceil_pos.mpr (zero_lt_one.trans_le hv)
  have hbr : 0 < (b:ℝ) := by exact_mod_cast hb
  have h₁ : (m:ℝ)/r ≤ b := Nat.le_ceil _
  have h₂ : (b:ℝ) < (m:ℝ)/r+1 := Nat.ceil_lt_add_one (zero_le_one.trans hv)
  refine ⟨b,hb,by linarith only [h₂,hv],?_⟩
  have hd : (((m/b:ℕ):ℝ)) ≤ (m:ℝ)/b := by
    apply (le_div_iff₀ hbr).mpr
    exact_mod_cast Nat.div_mul_le_self m b
  have hn : (m:ℝ)/b ≤ r := by
    apply (div_le_iff₀ hbr).mpr
    simpa only [mul_comm] using (div_le_iff₀ hp).mp h₁
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [hd,hn,hr]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordered_product_curve_incidence {α β γ : Type*} [LinearOrder α] [LinearOrder β]
    (X : Finset α) (Y : Finset β) (C : Finset γ) (I : (X × Y) → γ → Prop)
    (b₁ b₂ k K B : ℕ) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hk : 2 ≤ k)
    {q : ℝ} (hpq : Real.HolderConjugate (k:ℝ) q)
    (hB : ∀ (a : X → Fin (X.card/b₁+1)) (b : Y → Fin (Y.card/b₂+1)),
      Monotone a → Monotone b → ∀ c ∈ C,
        (((Finset.univ : Finset (X × Y)).filter fun p => I p c).image fun p =>
          (a p.1,b p.2)).card ≤ B)
    (hI : ∀ T : Finset (X × Y), T.card = k → (C.filter fun c => ∀ p ∈ T, I p c).card ≤ K) :
    ((∑ c ∈ C, ((Finset.univ : Finset (X × Y)).filter fun p => I p c).card : ℕ) : ℝ) ≤
      2*(k:ℝ)*(C.card*B : ℕ) +
        (2^k * k.factorial *
          ((X.card/b₁+1)*(Y.card/b₂+1)*K*(b₁*b₂)^k : ℕ) : ℝ)^(1/(k:ℝ)) *
        ((C.card*B : ℕ) : ℝ)^(1/q) := by
  classical
  obtain ⟨a,ha,hca⟩ := ordered_finset_blocks X b₁ hb₁
  obtain ⟨b,hb,hcb⟩ := ordered_finset_blocks Y b₂ hb₂
  let block (p : X × Y) := (a p.1,b p.2)
  have hsize (i : Fin (X.card/b₁+1) × Fin (Y.card/b₂+1)) :
      ((Finset.univ : Finset (X × Y)).filter fun p => block p = i).card ≤ b₁*b₂ := by
    have he : ((Finset.univ : Finset (X × Y)).filter fun p => block p = i) =
        (Finset.univ.filter fun x => a x = i.1) ×ˢ (Finset.univ.filter fun y => b y = i.2) := by
      ext p
      simp [block,Prod.ext_iff]
    rw [he,Finset.card_product]
    exact Nat.mul_le_mul (hca i.1) (hcb i.2)
  have hvisit (c : γ) (hc : c ∈ C) :
      (Finset.univ.filter fun i => ∃ p ∈ (Finset.univ : Finset (X × Y)), block p = i ∧ I p c).card ≤ B := by
    have he : (Finset.univ.filter fun i =>
        ∃ p ∈ (Finset.univ : Finset (X × Y)), block p = i ∧ I p c) =
        ((Finset.univ : Finset (X × Y)).filter fun p => I p c).image block := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
      constructor
      · rintro ⟨p,hp,hi⟩
        exact ⟨p,hi,hp⟩
      · rintro ⟨p,hp,hi⟩
        exact ⟨p,hi,hp⟩
    rw [he]
    exact hB a b ha hb c hc
  simpa only [Fintype.card_prod,Fintype.card_fin] using
    curve_incidence_of_bounded_blocks (Finset.univ : Finset (X × Y)) C block I k K (b₁*b₂) B hk hpq
      (fun i => by
        calc
          _ = ((Finset.univ : Finset (X × Y)).filter fun p => block p = i).card :=
            congrArg Finset.card (@Finset.filter_congr_decidable _ _ _ _ _)
          _ ≤ _ := hsize i)
      (fun c hc => by
        calc
          _ = (Finset.univ.filter fun i =>
              ∃ p ∈ (Finset.univ : Finset (X × Y)), block p = i ∧ I p c).card :=
            congrArg Finset.card (@Finset.filter_congr_decidable _ _ _ _ _)
          _ ≤ _ := hvisit c hc)
      (fun T _ hT => by
        calc
          _ = (C.filter fun c => ∀ p ∈ T, I p c).card :=
            congrArg Finset.card (@Finset.filter_congr_decidable _ _ _ _ _)
          _ ≤ _ := hI T hT)
end Diameter100.AlgebraicGeometry
namespace Diameter100.Iteration
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def HeavyConicDistanceBound : Prop :=
  ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ (A X : Finset Plane) (f : ℂ → ℝ),
      N ≤ A.card → X ⊆ A → Contacts.Quadratic f → (∃ z, f z ≠ 0) →
      (∀ x ∈ X, f (planeIso.symm x) = 0) →
      ((A.card:ℝ)^(19/20:ℝ) ≤ X.card) → (A.card:ℝ) ≤ C * (lengths A).card
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sublinearConicCap_of_heavyConicDistanceBound (h : HeavyConicDistanceBound) :
    SublinearConicCap := by
  obtain ⟨N,C,hC,h⟩ := h
  refine ⟨max (N:ℝ) (2*C+1),?_⟩
  intro A hA _ hρ
  let K := ⌊((A.card:ℝ)^(19/20:ℝ))⌋₊
  refine ⟨K,?_,Nat.floor_le (by positivity)⟩
  intro f hf hne X hXA hzero
  by_contra! hK
  have hN : N ≤ A.card := by
    exact_mod_cast (le_max_left (N:ℝ) (2*C+1)).trans (hρ.trans (density_le_card A))
  have hX : ((A.card:ℝ)^(19/20:ℝ)) ≤ X.card := by
    have h1 : (K:ℝ)+1 ≤ X.card := by exact_mod_cast Nat.succ_le_of_lt hK
    exact (Nat.lt_floor_add_one ((A.card:ℝ)^(19/20:ℝ))).le.trans h1
  have hl : (A.card:ℝ) ≤ C * (lengths A).card := h A X f hN hXA hf hne hzero hX
  have hdiam : ((lengths A).card:ℝ) ≤ 2*max 1 (D A) := by
    apply (lengths_card hA).trans
    linarith only [le_max_left 1 (D A),le_max_right 1 (D A)]
  have hup : (A.card:ℝ) ≤ C * (2*max 1 (D A)) :=
    hl.trans (mul_le_mul_of_nonneg_left hdiam hC)
  have hlow : (2*C+1)*max 1 (D A) ≤ A.card :=
    (le_div_iff₀ (denom_pos A)).mp ((le_max_right (N:ℝ) (2*C+1)).trans hρ)
  nlinarith only [hup,hlow,denom_pos A]
end Diameter100.Iteration
namespace Diameter100.AlgebraicGeometry
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def planeQuadraticValue (a b c d e f : ℝ) (p : ℝ × ℝ) : ℝ :=
  a*p.1^2+b*p.1*p.2+c*p.2^2+d*p.1+e*p.2+f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rational_conic_chart_from_base_point (a b c d e f : ℝ) (o : ℝ × ℝ)
    (ho : planeQuadraticValue a b c d e f o = 0)
    (hline : ∀ t : ℝ, ∃ s : ℝ, planeQuadraticValue a b c d e f (o.1+s,o.2+s*t) ≠ 0) :
    ∃ U V W : Polynomial ℝ, U.natDegree ≤ 2 ∧ V.natDegree ≤ 2 ∧ W.natDegree ≤ 2 ∧
      ∀ p : ℝ × ℝ, planeQuadraticValue a b c d e f p = 0 → p.1 ≠ o.1 →
        let t := (p.2-o.2)/(p.1-o.1)
        W.eval t ≠ 0 ∧ p = (U.eval t/W.eval t,V.eval t/W.eval t) := by
  let W : Polynomial ℝ := Polynomial.C a+Polynomial.C b*Polynomial.X+Polynomial.C c*Polynomial.X^2
  let L : Polynomial ℝ := Polynomial.C (2*a*o.1+b*o.2+d)+Polynomial.C (b*o.1+2*c*o.2+e)*Polynomial.X
  let U := Polynomial.C o.1*W-L
  let V := Polynomial.C o.2*W-Polynomial.X*L
  have hW : W.natDegree ≤ 2 := by
    have h₁ : (Polynomial.C a+Polynomial.C b*(Polynomial.X : Polynomial ℝ)).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le ..).trans (max_le (by simp) ((Polynomial.natDegree_mul_le ..).trans (by simp)))
    have h₂ : (Polynomial.C c*(Polynomial.X : Polynomial ℝ)^2).natDegree ≤ 2 :=
      (Polynomial.natDegree_mul_le ..).trans (by simp)
    exact (Polynomial.natDegree_add_le ..).trans (max_le (h₁.trans (by decide)) h₂)
  have hL : L.natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le ..).trans (max_le (by simp only [Polynomial.natDegree_C,Nat.zero_le])
      ((Polynomial.natDegree_mul_le ..).trans (by simp only [Polynomial.natDegree_C,Polynomial.natDegree_X,zero_add,le_refl])))
  have hU : U.natDegree ≤ 2 :=
    (Polynomial.natDegree_sub_le ..).trans (max_le ((Polynomial.natDegree_mul_le ..).trans (by simpa using hW))
      (hL.trans (by decide)))
  have hV : V.natDegree ≤ 2 :=
    (Polynomial.natDegree_sub_le ..).trans (max_le ((Polynomial.natDegree_mul_le ..).trans (by simpa using hW))
      ((Polynomial.natDegree_mul_le ..).trans (by simpa using (Nat.add_le_add_left hL 1))))
  have hexpand (s t : ℝ) : planeQuadraticValue a b c d e f (o.1+s,o.2+s*t) =
      s*L.eval t+s^2*W.eval t := by
    simp only [planeQuadraticValue] at ho ⊢
    simp only [W,L,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X]
    linear_combination ho
  refine ⟨U,V,W,hU,hV,hW,?_⟩
  intro p hp hpo
  let dx := p.1-o.1
  let t := (p.2-o.2)/dx
  have hdx : dx ≠ 0 := sub_ne_zero.mpr hpo
  have ht : dx*t = p.2-o.2 := by dsimp only [t]; field_simp [hdx]
  have hparam : (o.1+dx,o.2+dx*t) = p := by
    apply Prod.ext
    · dsimp only [dx]
      ring
    · rw [ht]
      ring
  have hEq : L.eval t + dx*W.eval t = 0 := by
    have hz : dx*L.eval t+dx^2*W.eval t = 0 := by
      rw [← hexpand,hparam]
      exact hp
    have he : dx * (L.eval t + dx*W.eval t) = 0 := by linear_combination hz
    exact (mul_eq_zero.mp he).resolve_left hdx
  have hn : W.eval t ≠ 0 := by
    intro hz
    have hL₀ : L.eval t = 0 := by simpa [hz] using hEq
    obtain ⟨s,hs⟩ := hline t
    exact hs (by simp [hexpand,hz,hL₀])
  refine ⟨hn,Prod.ext ?_ ?_⟩
  · simp only [U,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C]
    apply (eq_div_iff hn).mpr
    dsimp only [dx] at hEq
    linear_combination hEq
  · simp only [V,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
    apply (eq_div_iff hn).mpr
    have hs : (p.2-o.2)*W.eval t + t*L.eval t = 0 := by
      rw [← ht]
      linear_combination t*hEq
    linear_combination hs
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem conic_chart_squared_distance (U V W : Polynomial ℝ) (p : ℝ × ℝ) (t : ℝ)
    (ht : W.eval t ≠ 0) :
    (U.eval t/W.eval t-p.1)^2 + (V.eval t/W.eval t-p.2)^2 =
      ((U-Polynomial.C p.1*W)^2+(V-Polynomial.C p.2*W)^2).eval t/(W^2).eval t := by
  simp only [Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C]
  field_simp
end Diameter100.AlgebraicGeometry
namespace Diameter100.AlgebraicGeometry
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem product_incidence_card_eq_sum {α β γ : Type*}
    (X : Finset α) (Y : Finset β) (C : Finset γ) (I : (α × β) → γ → Prop) :
    (((X ×ˢ Y) ×ˢ C).filter fun p => I p.1 p.2).card =
      ∑ c ∈ C, ((Finset.univ : Finset (X × Y)).filter fun p =>
        I (p.1.val,p.2.val) c).card := by
  classical
  let S := ((X ×ˢ Y) ×ˢ C).filter fun p => I p.1 p.2
  change S.card = _
  have hC (p : (α × β) × γ) (hp : p ∈ S) : p.2 ∈ C :=
    (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) hC]
  apply Finset.sum_congr rfl
  intro c hc
  let e : (X × Y) ↪ ((α × β) × γ) :=
    ⟨fun p => ((p.1.val,p.2.val),c),fun p q h =>
      Prod.ext (Subtype.ext (Prod.ext_iff.mp (Prod.ext_iff.mp h).1).1)
        (Subtype.ext (Prod.ext_iff.mp (Prod.ext_iff.mp h).1).2)⟩
  have he : ((Finset.univ : Finset (X × Y)).filter fun p => I (p.1.val,p.2.val) c).map e =
      S.filter fun p => p.2 = c := by
    ext z
    simp only [S,Finset.mem_map,Finset.mem_filter,Finset.mem_product,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨⟨⟨⟨p.1.property,p.2.property⟩,hc⟩,hp⟩,rfl⟩
    · rintro ⟨⟨⟨⟨h₁,h₂⟩,_⟩,hI⟩,hz⟩
      exact ⟨(⟨z.1.1,h₁⟩,⟨z.1.2,h₂⟩),hz ▸ hI,Prod.ext rfl hz.symm⟩
  rw [← he,Finset.card_map]
end Diameter100.AlgebraicGeometry
namespace Diameter100.LineDistances
open Diameter100.AlgebraicGeometry
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev XY := ℝ × ℝ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def squaredDistance (p q : XY) : ℝ :=
  (p.1-q.1)^2 + (p.2-q.2)^2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def linePoint (x : ℝ) : XY := (x,0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def squaredDistanceValues (A : Finset XY) : Finset ℝ :=
  (A ×ˢ A).image fun p => squaredDistance p.1 p.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def pinHeightsDiffer (p : XY × XY) : Prop := p.1.2^2 ≠ p.2.2^2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def pinPairs (A : Finset XY) : Finset (XY × XY) :=
  (A ×ˢ A).filter pinHeightsDiffer
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def lineDistanceMatch (z : ℝ × ℝ) (p : XY × XY) : Prop :=
  squaredDistance (linePoint z.1) p.1 = squaredDistance (linePoint z.2) p.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lineDistanceMatch_iff (z : ℝ × ℝ) (p : XY × XY) :
    lineDistanceMatch z p ↔ (z.1-p.1.1)^2-(z.2-p.2.1)^2 = p.2.2^2-p.1.2^2 := by
  simp only [lineDistanceMatch,squaredDistance,linePoint,zero_sub,neg_sq]
  constructor <;> intro h <;> linarith only [h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem line_hyperbola_triple_budget (A : Finset XY) (X : Finset ℝ) (K : ℕ)
    (hK : ∀ a : ℝ, (A.filter fun p => p.1 = a).card ≤ K)
    (T : Finset (X × X)) (hT : T.card = 3) :
    ((pinPairs A).filter fun p => ∀ z ∈ T, lineDistanceMatch (z.1.val,z.2.val) p).card ≤ 2*K := by
  classical
  let C := (pinPairs A).filter fun p => ∀ z ∈ T, lineDistanceMatch (z.1.val,z.2.val) p
  rcases C.eq_empty_or_nonempty with hC | ⟨p,hp⟩
  · change C.card ≤ _
    simp [hC]
  obtain ⟨hpP,hpT⟩ := Finset.mem_filter.mp hp
  obtain ⟨_,hpne⟩ := Finset.mem_filter.mp hpP
  have hp₀ : p.2.2^2-p.1.2^2 ≠ 0 := sub_ne_zero.mpr hpne.symm
  obtain ⟨u,v,w,huv,huw,hvw,hU⟩ := Finset.card_eq_three.mp hT
  let coords (z : X × X) : ℝ × ℝ := (z.1.val,z.2.val)
  have hinj : Function.Injective coords := by
    intro z z' h
    exact Prod.ext (Subtype.ext (Prod.ext_iff.mp h).1) (Subtype.ext (Prod.ext_iff.mp h).2)
  have hsub : C ⊆ (A ×ˢ A).filter (fun q =>
      q.1.1 = p.1.1 ∧ q.2.1 = p.2.1 ∧ q.2.2^2-q.1.2^2 = p.2.2^2-p.1.2^2) := by
    intro q hq
    obtain ⟨hqP,hqT⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqA,_⟩ := Finset.mem_filter.mp hqP
    have hBoth (z : X × X) (hz : z ∈ T) :
        ((coords z).1-p.1.1)^2-((coords z).2-p.2.1)^2 = p.2.2^2-p.1.2^2 ∧
        ((coords z).1-q.1.1)^2-((coords z).2-q.2.1)^2 = q.2.2^2-q.1.2^2 :=
      ⟨(lineDistanceMatch_iff _ _).mp (hpT z hz),(lineDistanceMatch_iff _ _).mp (hqT z hz)⟩
    obtain ⟨ha,hb,hc⟩ := line_distance_hyperbolas_eq_of_three_common_points hp₀
      (fun h => huv (hinj h)) (fun h => huw (hinj h)) (fun h => hvw (hinj h)) (by
        intro z hz
        rcases hz with rfl | rfl | rfl
        · exact hBoth u (by simp [hU])
        · exact hBoth v (by simp [hU])
        · exact hBoth w (by simp [hU]))
    exact Finset.mem_filter.mpr ⟨hqA,ha.symm,hb.symm,hc.symm⟩
  exact (Finset.card_le_card hsub).trans
    ((line_hyperbola_pin_multiplicity A p.1.1 p.2.1 (p.2.2^2-p.1.2^2)).trans
      (Nat.mul_le_mul_left 2 (hK p.1.1)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem line_pin_pair_grid_visits (X : Finset ℝ) (p : XY × XY) {i j : ℕ}
    (a : X → Fin i) (b : X → Fin j) (ha : Monotone a) (hb : Monotone b) :
    (((Finset.univ : Finset (X × X)).filter fun z => lineDistanceMatch (z.1.val,z.2.val) p).image
      fun z => (a z.1,b z.2)).card ≤ 4*(i+j) := by
  classical
  apply line_equal_distance_grid_card _ Subtype.val Subtype.val
    (fun _ _ h => h) (fun _ _ h => h) a b ha hb p.1.1 p.2.1 (p.1.2^2) (p.2.2^2)
  intro z hz
  simpa only [lineDistanceMatch,squaredDistance,linePoint,zero_sub,neg_sq] using
    (Finset.mem_filter.mp hz).2
end Diameter100.LineDistances
namespace Diameter100.AlgebraicGeometry
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem scaled_incidence_moment
    (x y n h K r : ℝ) (k : ℕ) (hk : 2 ≤ k) {q : ℝ}
    (hpq : Real.HolderConjugate (k:ℝ) q)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hn : 0 ≤ n) (hh : 0 ≤ h)
    (hK : 0 ≤ K) (hr : 0 < r) :
    (2^k * k.factorial * (4*r^2*K*(4*x*y/r^2)^k) : ℝ)^(1/(k:ℝ)) *
      (4*h*n*r)^(1/q) =
      32 * (k.factorial*K)^(1/(k:ℝ)) * x * y * (h*n/r)^(1/q) := by
  let p := 4*x*y/r^2
  let u := 4*r^2
  let v := h*n/r
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hu : 0 < u := by dsimp [u]; positivity
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hF : 0 ≤ (k.factorial:ℝ)*K := by positivity
  have hsum : 1/(k:ℝ)+1/q = 1 := by
    simpa only [one_div] using (Real.holderConjugate_iff.mp hpq).2
  have hk₀ : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hroot (z : ℝ) (hz : 0 ≤ z) : (z^k)^(1/(k:ℝ)) = z := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hz, show (k:ℝ)*(1/(k:ℝ)) = 1 by field_simp,
      Real.rpow_one]
  have hbase : (2^k * k.factorial * (4*r^2*K*(4*x*y/r^2)^k) : ℝ) =
      (2:ℝ)^k*((k.factorial:ℝ)*K)*u*p^k := by dsimp [p,u]; ring
  have hvol : 4*h*n*r = u*v := by
    dsimp [u,v]
    field_simp [hr.ne']
  have hup : u^(1/(k:ℝ))*u^(1/q) = u := by
    rw [← Real.rpow_add hu,hsum,Real.rpow_one]
  have hpu : p*u = 16*x*y := by
    dsimp [p,u]
    field_simp [hr.ne']
    ring
  rw [hbase,hvol,Real.mul_rpow (by positivity : 0 ≤ (2:ℝ)^k*((k.factorial:ℝ)*K)*u) (pow_nonneg hp _),
    Real.mul_rpow (by positivity : 0 ≤ (2:ℝ)^k*((k.factorial:ℝ)*K)) hu.le,
    Real.mul_rpow (by positivity : 0 ≤ (2:ℝ)^k) hF, Real.mul_rpow hu.le hv, hroot _ hp,
    hroot _ (by norm_num : 0 ≤ (2:ℝ))]
  calc
    _ = 2*((k.factorial:ℝ)*K)^(1/(k:ℝ))*(u^(1/(k:ℝ))*u^(1/q))*p*v^(1/q) := by ring
    _ = 2*((k.factorial:ℝ)*K)^(1/(k:ℝ))*(p*u)*v^(1/q) := by rw [hup]; ring
    _ = _ := by rw [hpu]; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordered_product_curve_incidence_at_scale {α β γ : Type*}
    [LinearOrder α] [LinearOrder β]
    (X : Finset α) (Y : Finset β) (C : Finset γ) (I : (X × Y) → γ → Prop)
    (k K H : ℕ) (hk : 2 ≤ k) {q : ℝ} (hpq : Real.HolderConjugate (k:ℝ) q)
    (r : ℝ) (hr : 1 ≤ r) (hrX : r ≤ X.card) (hrY : r ≤ Y.card)
    (hB : ∀ {i j : ℕ} (a : X → Fin i) (b : Y → Fin j), Monotone a → Monotone b →
      ∀ c ∈ C, (((Finset.univ : Finset (X × Y)).filter fun p => I p c).image fun p =>
        (a p.1,b p.2)).card ≤ H*(i+j))
    (hI : ∀ T : Finset (X × Y), T.card = k → (C.filter fun c => ∀ p ∈ T, I p c).card ≤ K) :
    ((∑ c ∈ C, ((Finset.univ : Finset (X × Y)).filter fun p => I p c).card : ℕ) : ℝ) ≤
      8*(k:ℝ)*H*C.card*r +
      32*(k.factorial*K : ℝ)^(1/(k:ℝ))*X.card*Y.card*((H:ℝ)*C.card/r)^(1/q) := by
  classical
  have hrp : 0 < r := zero_lt_one.trans_le hr
  have hqp : 0 ≤ 1/q :=
    div_nonneg zero_le_one (zero_le_one.trans (Real.holderConjugate_iff.mp hpq.symm).1.le)
  obtain ⟨b₁,hb₁,hb₁',h₁⟩ := choose_ordered_block_size X.card hr hrX
  obtain ⟨b₂,hb₂,hb₂',h₂⟩ := choose_ordered_block_size Y.card hr hrY
  let R := X.card/b₁+1
  let S := Y.card/b₂+1
  let B := H*(R+S)
  have hR : (R:ℝ) ≤ 2*r := h₁
  have hS : (S:ℝ) ≤ 2*r := h₂
  have hcell : (R:ℝ)*(S:ℝ) ≤ 4*r^2 := by
    calc
      _ ≤ (2*r)*(2*r) := by gcongr
      _ = _ := by ring
  have hsize : (b₁:ℝ)*(b₂:ℝ) ≤ 4*(X.card:ℝ)*Y.card/r^2 := by
    calc
      _ ≤ (2*((X.card:ℝ)/r))*(2*((Y.card:ℝ)/r)) := by gcongr
      _ = _ := by field_simp [hrp.ne']; ring
  have hvol : ((C.card*B : ℕ) : ℝ) ≤ 4*(H:ℝ)*C.card*r := by
    have hsum : (R:ℝ)+S ≤ 4*r := by linarith only [hR,hS]
    calc
      _ = (C.card:ℝ)*H*((R:ℝ)+S) := by push_cast [B]; ring
      _ ≤ (C.card:ℝ)*H*(4*r) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by ring
  have hraw := ordered_product_curve_incidence X Y C I b₁ b₂ k K B hb₁ hb₂ hk hpq
    (fun a b ha hb c hc => hB a b ha hb c hc) hI
  refine hraw.trans ?_
  calc
    _ ≤ 2*(k:ℝ)*(4*H*C.card*r) +
        (2^k * k.factorial * (4*r^2*K*(4*(X.card:ℝ)*Y.card/r^2)^k) : ℝ)^(1/(k:ℝ)) *
          (4*H*C.card*r)^(1/q) := by
      refine add_le_add (mul_le_mul_of_nonneg_left hvol (by positivity)) ?_
      refine mul_le_mul (Real.rpow_le_rpow (by positivity) ?_ (by positivity))
        (Real.rpow_le_rpow (by positivity) hvol hqp) (by positivity) (by positivity)
      simp only [Nat.cast_mul,Nat.cast_pow]
      change 2^k * (k.factorial:ℝ) * ((R:ℝ)*(S:ℝ)*K*((b₁:ℝ)*b₂)^k) ≤ _
      gcongr
    _ = _ := by
      rw [scaled_incidence_moment _ _ _ _ _ _ k hk hpq (by positivity) (by positivity)
        (by positivity) (by positivity) (by positivity) hrp]
      ring
end Diameter100.AlgebraicGeometry
namespace Diameter100.LineDistances
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem perpendicular_fiber_incidence_contradiction
    (s m y x₀ x₁ : ℝ) (hs : 1024 ≤ s)
    (hm : s^94 ≤ m) (hy : s^30 ≤ 2*y)
    (_hx₀ : 0 ≤ x₀) (hx₁ : 0 ≤ x₁)
    (h₀ : x₀ ≤ 2*s^100) (h₁ : x₁ ≤ s^100)
    (h : m*(m*y) ≤ 32*(m*y)*s^90 + 64*x₀*x₁*((m*y)/s^90)^(1/2:ℝ)) :
    False := by
  let N := m*y
  let r := s^90
  have hsp : 0 < s := by linarith only [hs]
  have hmp : 0 < m := (by positivity : 0 < s^94).trans_le hm
  have hyp : 0 < y := by nlinarith only [(show 0 < s^30 by positivity),hy]
  have hNp : 0 < N := mul_pos hmp hyp
  have hrp : 0 < r := pow_pos hsp _
  have hN : s^124 ≤ 2*N := by
    calc
      _ = s^94 * s^30 := by rw [← pow_add]
      _ ≤ m*(2*y) := mul_le_mul hm hy (by positivity) hmp.le
      _ = _ := by dsimp [N]; ring
  have hroot : s^107/2 ≤ Real.sqrt (r*N) := by
    have hl : s^214 ≤ r*(2*N) := by
      calc
        _ = r*s^124 := by dsimp [r]; rw [← pow_add]
        _ ≤ _ := mul_le_mul_of_nonneg_left hN hrp.le
    have hp : (s^107:ℝ)^2 = s^214 := by rw [← pow_mul]
    calc
      _ = Real.sqrt ((s^107/2)^2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by rw [div_pow,hp]; nlinarith only [hl,(show 0 ≤ r*N by positivity)])
  have hprod : Real.sqrt (N/r) * Real.sqrt (r*N) = N := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ N/r)]
    rw [show N/r*(r*N) = N^2 by field_simp [hrp.ne'],Real.sqrt_sq hNp.le]
  have hlo : Real.sqrt (N/r) ≤ 2*N/s^107 := by
    apply (le_div_iff₀ (by positivity : 0 < s^107)).mpr
    have h₁ := mul_le_mul_of_nonneg_left hroot (Real.sqrt_nonneg (N/r))
    rw [hprod] at h₁
    linarith only [h₁]
  have hfirst : 64*r ≤ m := by
    have hb : (64:ℝ) ≤ s^4 := by
      exact (by norm_num : (64:ℝ) ≤ (64:ℝ)^4).trans
        (pow_le_pow_left₀ (by norm_num) (by linarith only [hs]) 4)
    refine (mul_le_mul_of_nonneg_right hb hrp.le).trans ?_
    simpa only [r,← pow_add] using hm
  have hsecond : 64*x₀*x₁*Real.sqrt (N/r) ≤ 256*s^93*N := by
    calc
      _ ≤ 64*(2*s^100)*(s^100)*(2*N/s^107) := by gcongr
      _ = _ := by field_simp [hsp.ne']; ring
  have hcap : 1024*s^93 ≤ m := by
    calc
      _ ≤ s*s^93 := mul_le_mul_of_nonneg_right hs (by positivity)
      _ = s^94 := by ring
      _ ≤ _ := hm
  change m*N ≤ 32*N*r + 64*x₀*x₁*(N/r)^(1/2:ℝ) at h
  rw [← Real.sqrt_eq_rpow] at h
  have hfirst' := mul_le_mul_of_nonneg_right hfirst hNp.le
  have hcap' := mul_le_mul_of_nonneg_right hcap hNp.le
  nlinarith only [h,hfirst',hsecond,hcap',mul_pos hmp hNp]
end Diameter100.LineDistances
namespace Diameter100.AlgebraicGeometry
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem translated_squares_at_scale (A C D : Finset ℝ) (r : ℝ) (hr : 1 ≤ r) :
    let P := (A ×ˢ C).image fun p => p.1+p.2
    let Q := (A ×ˢ D).image fun p => p.1^2+p.2
    let L := C ×ˢ D
    r ≤ P.card → r ≤ Q.card →
    (A.card:ℝ)*L.card ≤ 32*(L.card:ℝ)*r +
      64*(P.card:ℝ)*Q.card*((L.card:ℝ)/r)^(1/2:ℝ) := by
  classical
  intro P Q L hrP hrQ
  let J (p : ℝ × ℝ) (c : ℝ × ℝ) := p.2 = (p.1-c.1)^2+c.2
  let I (p : P × Q) (c : ℝ × ℝ) := J (p.1.val,p.2.val) c
  have hK (T : Finset (P × Q)) (hT : T.card = 2) :
      (L.filter fun c => ∀ p ∈ T, I p c).card ≤ 1 := by
    obtain ⟨p,q,hpq,rfl⟩ := Finset.card_eq_two.mp hT
    apply Finset.card_le_one.mpr
    intro c hc d hd
    have hneq : (p.1.val,p.2.val) ≠ (q.1.val,q.2.val) := by
      intro h
      exact hpq (Prod.ext (Subtype.ext (Prod.ext_iff.mp h).1) (Subtype.ext (Prod.ext_iff.mp h).2))
    exact translated_square_parameters_inj _ _ hneq
      ((Finset.mem_filter.mp hc).2 p (by simp)) ((Finset.mem_filter.mp hc).2 q (by simp))
      ((Finset.mem_filter.mp hd).2 p (by simp)) ((Finset.mem_filter.mp hd).2 q (by simp))
  have hB {i j : ℕ} (a : P → Fin i) (b : Q → Fin j) (ha : Monotone a) (hb : Monotone b)
      (c : ℝ × ℝ) (_ : c ∈ L) :
      (((Finset.univ : Finset (P × Q)).filter fun p => I p c).image fun p =>
        (a p.1,b p.2)).card ≤ 2*(i+j) := by
    exact translated_square_grid_card _ Subtype.val Subtype.val (fun _ _ h => h) (fun _ _ h => h)
      a b ha hb c.1 c.2 (fun p hp => ((Finset.mem_filter.mp hp).2).symm)
  have hholder : Real.HolderConjugate (2:ℝ) 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have hu := ordered_product_curve_incidence_at_scale P Q L I 2 1 2 (by decide)
    hholder r hr hrP hrQ hB hK
  have hl := translated_square_grid_incidence_lower A C D
  change A.card*C.card*D.card ≤ (((P ×ˢ Q) ×ˢ L).filter fun p => J p.1 p.2).card at hl
  have hL : L.card = C.card*D.card := Finset.card_product _ _
  rw [Nat.mul_assoc,← hL,product_incidence_card_eq_sum] at hl
  have hc : (A.card:ℝ)*L.card ≤
      ((∑ c ∈ L, ((Finset.univ : Finset (P × Q)).filter fun p => I p c).card : ℕ) : ℝ) := by
    exact_mod_cast hl
  have hfac : (2:ℝ)^(1/2:ℝ)*(2*(L.card:ℝ)/r)^(1/2:ℝ) =
      2*((L.card:ℝ)/r)^(1/2:ℝ) := by
    rw [show (2:ℝ)*L.card/r = 2*((L.card:ℝ)/r) by ring,
      Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) (by positivity), ← mul_assoc,
      ← Real.rpow_add (by norm_num : 0 < (2:ℝ))]
    norm_num
  have hmoment : 32*(2:ℝ)^(1/2:ℝ)*(P.card:ℝ)*Q.card*(2*(L.card:ℝ)/r)^(1/2:ℝ) =
      64*(P.card:ℝ)*Q.card*((L.card:ℝ)/r)^(1/2:ℝ) := by
    calc
      _ = 32*(P.card:ℝ)*Q.card*((2:ℝ)^(1/2:ℝ)*(2*(L.card:ℝ)/r)^(1/2:ℝ)) := by ring
      _ = _ := by rw [hfac]; ring
  norm_num [Nat.factorial_succ] at hu
  rw [hmoment] at hu
  exact hc.trans (by simpa only [Nat.cast_sum] using hu)
end Diameter100.AlgebraicGeometry
namespace Diameter100.LineDistances
open Diameter100.AlgebraicGeometry
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem equal_of_squares_and_sign {u v : ℝ} (h : u^2 = v^2)
    (hs : (0 ≤ u ↔ 0 ≤ v)) : u = v := by
  have hprod : (u-v)*(u+v) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hprod with he | he
  · exact sub_eq_zero.mp he
  · by_cases hu : 0 ≤ u
    · linarith only [hu,hs.mp hu,he]
    · have hv : v < 0 := lt_of_not_ge fun h => hu (hs.mpr h)
      linarith only [lt_of_not_ge hu,hv,he]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem card_le_twice_square_image (S : Finset ℝ) :
    S.card ≤ 2*(S.image fun x => x^2).card := by
  classical
  let f (x : ℝ) : ℝ × Bool := (x^2,decide (0 ≤ x))
  calc
    _ ≤ ((S.image fun x => x^2) ×ˢ (Finset.univ : Finset Bool)).card := by
      apply Finset.card_le_card_of_injOn f
      · intro x hx
        exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx,Finset.mem_univ _⟩
      · intro x _ y _ h
        obtain ⟨hs,hb⟩ := Prod.ext_iff.mp h
        exact equal_of_squares_and_sign hs (decide_eq_decide.mp hb)
    _ = _ := by simp [Nat.mul_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem line_vertical_fiber_bound (A : Finset XY) (X : Finset ℝ)
    (hX : ∀ x ∈ X, linePoint x ∈ A) (s : ℝ) (hs : 1024 ≤ s)
    (hm : s^94 ≤ X.card) (hd : ((squaredDistanceValues A).card:ℝ) ≤ s^100)
    (a : ℝ) : (((A.filter fun p => p.1 = a).card:ℝ)) < s^30 := by
  classical
  let F := A.filter fun p => p.1 = a
  let V := F.image Prod.snd
  let D := V.image fun x => x^2
  let U := X.image fun x => x-a
  let C := U.image fun x => -x
  let P := (U ×ˢ C).image fun p => p.1+p.2
  let Q := (U ×ˢ D).image fun p => p.1^2+p.2
  have hsp : 0 < s := by linarith only [hs]
  have hU : U.card = X.card := Finset.card_image_of_injective _ (by
    intro x y h
    exact sub_left_inj.mp h)
  have hC : C.card = U.card := Finset.card_image_of_injective _ neg_injective
  have hV : V.card = F.card := Finset.card_image_of_injOn (by
    intro p hp q hq he
    exact Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) he)
  by_contra! hF
  have hF' : s^30 ≤ (F.card:ℝ) := hF
  have hD₁ : s^30 ≤ 2*(D.card:ℝ) := by
    have h := card_le_twice_square_image V
    rw [hV] at h
    exact hF'.trans (by exact_mod_cast h)
  have hCne : C.Nonempty := Finset.card_pos.mp (by
    have hp : (0:ℝ) < C.card := by
      rw [hC,hU]
      exact (pow_pos hsp 94).trans_le hm
    exact_mod_cast hp)
  have hDne : D.Nonempty := Finset.card_pos.mp (by
    have hp : (0:ℝ) < D.card := by linarith only [hD₁,pow_pos hsp 30]
    exact_mod_cast hp)
  have hPmin : X.card ≤ P.card := by
    obtain ⟨c,hc⟩ := hCne
    rw [← hU,← Finset.card_image_of_injective (f := fun x => x+c) U (fun _ _ h => add_right_cancel h)]
    apply Finset.card_le_card
    intro x hx
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨(u,c),Finset.mem_product.mpr ⟨hu,hc⟩,rfl⟩
  have hQmin : X.card ≤ 2*Q.card := by
    obtain ⟨d,hd'⟩ := hDne
    let U₂ := U.image fun x => x^2
    have hsub : (U₂.image fun x => x+d) ⊆ Q := by
      intro x hx
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_image.mpr ⟨(u,d),Finset.mem_product.mpr ⟨hu,hd'⟩,rfl⟩
    have hcard : U₂.card ≤ Q.card := by
      rw [← Finset.card_image_of_injective (f := fun x => x+d) U₂ (fun _ _ h => add_right_cancel h)]
      exact Finset.card_le_card hsub
    rw [← hU]
    exact (card_le_twice_square_image U).trans (Nat.mul_le_mul_left 2 hcard)
  have hPmax : P.card ≤ 2*(squaredDistanceValues A).card := by
    have hsubset : (P.image fun x => x^2) ⊆ squaredDistanceValues A := by
      intro z hz
      obtain ⟨pSum,hpSum,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨w,hw,hwSum⟩ := Finset.mem_image.mp hpSum
      obtain ⟨hwU,hwC⟩ := Finset.mem_product.mp hw
      obtain ⟨c,hc,hc'⟩ := Finset.mem_image.mp hwC
      obtain ⟨x,hx,hx'⟩ := Finset.mem_image.mp hwU
      obtain ⟨y,hy,hy'⟩ := Finset.mem_image.mp hc
      refine Finset.mem_image.mpr ⟨(linePoint x,linePoint y),Finset.mem_product.mpr ⟨hX x hx,hX y hy⟩,?_⟩
      rw [← hwSum,← hx',← hc',← hy']
      simp only [squaredDistance,linePoint,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero]
      ring
    exact (card_le_twice_square_image P).trans (Nat.mul_le_mul_left 2 (Finset.card_le_card hsubset))
  have hQmax : Q.card ≤ (squaredDistanceValues A).card := by
    apply Finset.card_le_card
    intro z hz
    obtain ⟨⟨u,d⟩,hud,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hu,hd'⟩ := Finset.mem_product.mp hud
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hd'
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hA,hpx⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_image.mpr ⟨(linePoint x,p),Finset.mem_product.mpr ⟨hX x hx,hA⟩,?_⟩
    simp [squaredDistance,linePoint,hpx]
  have hr : 1 ≤ s^90 := one_le_pow₀ (by linarith only [hs])
  have hs4 : 2 ≤ s^4 := (by norm_num : (2:ℝ) ≤ (2:ℝ)^4).trans
    (pow_le_pow_left₀ (by norm_num) (by linarith only [hs]) 4)
  have hrm : 2*s^90 ≤ X.card := by
    calc
      _ ≤ s^4*s^90 := mul_le_mul_of_nonneg_right hs4 (by positivity)
      _ = s^94 := by rw [← pow_add]
      _ ≤ _ := hm
  have hrP : s^90 ≤ (P.card:ℝ) := by
    have hP : (X.card:ℝ) ≤ P.card := by exact_mod_cast hPmin
    linarith only [hrm,hP,(show 0 ≤ s^90 by positivity)]
  have hrQ : s^90 ≤ (Q.card:ℝ) := by
    have hQ : (X.card:ℝ) ≤ 2*(Q.card:ℝ) := by exact_mod_cast hQmin
    linarith only [hrm,hQ]
  have hPupper : (P.card:ℝ) ≤ 2*s^100 := by
    have hP : (P.card:ℝ) ≤ 2*(squaredDistanceValues A).card := by exact_mod_cast hPmax
    exact hP.trans (mul_le_mul_of_nonneg_left hd (by norm_num))
  have hQupper : (Q.card:ℝ) ≤ s^100 := by
    have hQ : (Q.card:ℝ) ≤ (squaredDistanceValues A).card := by exact_mod_cast hQmax
    exact hQ.trans hd
  have hi := translated_squares_at_scale U C D (s^90) hr hrP hrQ
  simp only [Finset.card_product,hC,hU,Nat.cast_mul] at hi
  exact perpendicular_fiber_incidence_contradiction s X.card D.card P.card Q.card hs hm hD₁
    (by positivity) (by positivity) hPupper hQupper hi
end Diameter100.LineDistances
namespace Diameter100.LineDistances
open Diameter100.AlgebraicGeometry
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def lineMatches (A : Finset XY) (X : Finset ℝ) : Finset (XY × (XY × XY)) :=
  (((X ×ˢ X) ×ˢ (A ×ˢ A)).filter fun p => lineDistanceMatch p.1 p.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def lineRegularMatches (A : Finset XY) (X : Finset ℝ) : Finset (XY × (XY × XY)) :=
  (((X ×ˢ X) ×ˢ pinPairs A).filter fun p => lineDistanceMatch p.1 p.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def lineEqualHeightMatches (A : Finset XY) (X : Finset ℝ) : Finset (XY × (XY × XY)) :=
  (lineMatches A X).filter fun p => ¬ pinHeightsDiffer p.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem line_distance_energy_lower (A : Finset XY) (X : Finset ℝ)
    (hX : ∀ x ∈ X, linePoint x ∈ A) :
    (X.card*A.card)^2 ≤ (squaredDistanceValues A).card*(lineMatches A X).card := by
  classical
  let W := X ×ˢ A
  let d (p : ℝ × XY) := squaredDistance (linePoint p.1) p.2
  let E := (W ×ˢ W).filter fun p => d p.1 = d p.2
  have hcolors : W.image d ⊆ squaredDistanceValues A := by
    intro v hv
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hx,ha⟩ := Finset.mem_product.mp hp
    exact Finset.mem_image.mpr ⟨(linePoint p.1,p.2),Finset.mem_product.mpr ⟨hX p.1 hx,ha⟩,rfl⟩
  let e : (ℝ × XY) × (ℝ × XY) ↪ XY × (XY × XY) :=
    ⟨fun p => ((p.1.1,p.2.1),(p.1.2,p.2.2)),fun p q h => by
      obtain ⟨h₁,h₂⟩ := Prod.ext_iff.mp h
      exact Prod.ext (Prod.ext (Prod.ext_iff.mp h₁).1 (Prod.ext_iff.mp h₂).1)
        (Prod.ext (Prod.ext_iff.mp h₁).2 (Prod.ext_iff.mp h₂).2)⟩
  have he : E.map e = lineMatches A X := by
    ext z
    simp only [E,W,lineMatches,Finset.mem_map,Finset.mem_filter,Finset.mem_product]
    constructor
    · rintro ⟨p,⟨⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩,h⟩,rfl⟩
      exact ⟨⟨⟨h₁,h₃⟩,⟨h₂,h₄⟩⟩,h⟩
    · rintro ⟨⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩,h⟩
      exact ⟨((z.1.1,z.2.1),(z.1.2,z.2.2)),⟨⟨⟨h₁,h₃⟩,⟨h₂,h₄⟩⟩,h⟩,rfl⟩
  have hE : E.card = (lineMatches A X).card := (Finset.card_map _).symm.trans (congrArg Finset.card he)
  have h := square_card_le_image_mul_equal_pairs W d
  change W.card^2 ≤ (W.image d).card*E.card at h
  rw [hE] at h
  simpa only [W,Finset.card_product] using
    h.trans (Nat.mul_le_mul_right _ (Finset.card_le_card hcolors))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem line_matches_split (A : Finset XY) (X : Finset ℝ) :
    (lineMatches A X).card = (lineRegularMatches A X).card + (lineEqualHeightMatches A X).card := by
  classical
  have he : ((lineMatches A X).filter fun p => pinHeightsDiffer p.2) = lineRegularMatches A X := by
    ext p
    simp [lineMatches,lineRegularMatches,pinPairs,and_assoc,and_left_comm,and_comm]
  rw [← he]
  exact (Finset.card_filter_add_card_filter_not (s := lineMatches A X)
    (fun p : XY × (XY × XY) => pinHeightsDiffer p.2)).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem line_equal_height_matches_bound (A : Finset XY) (X : Finset ℝ) :
    (lineEqualHeightMatches A X).card ≤ 4*X.card^2*A.card := by
  classical
  let T := ((X ×ˢ X) ×ˢ A) ×ˢ (Finset.univ : Finset (Bool × Bool))
  let code (p : XY × (XY × XY)) : (XY × XY) × (Bool × Bool) :=
    ((p.1,p.2.1),(decide (0 ≤ p.2.2.2),decide (0 ≤ p.1.2-p.2.2.1)))
  calc
    _ ≤ T.card := by
      apply Finset.card_le_card_of_injOn code
      · intro p hp
        obtain ⟨hp,_⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp,_⟩ := Finset.mem_filter.mp hp
        obtain ⟨hx,ha⟩ := Finset.mem_product.mp hp
        exact Finset.mem_product.mpr
          ⟨Finset.mem_product.mpr ⟨hx,(Finset.mem_product.mp ha).1⟩,Finset.mem_univ _⟩
      · intro p hp q hq he
        have he₁ : (p.1,p.2.1) = (q.1,q.2.1) := (Prod.ext_iff.mp he).1
        have hxy : p.1 = q.1 := (Prod.ext_iff.mp he₁).1
        have hpin : p.2.1 = q.2.1 := (Prod.ext_iff.mp he₁).2
        have he₂ : (decide (0 ≤ p.2.2.2),decide (0 ≤ p.1.2-p.2.2.1)) =
            (decide (0 ≤ q.2.2.2),decide (0 ≤ q.1.2-q.2.2.1)) := (Prod.ext_iff.mp he).2
        obtain ⟨hs₁,hs₂⟩ := Prod.ext_iff.mp he₂
        obtain ⟨hp,hpheight⟩ := Finset.mem_filter.mp hp
        obtain ⟨hq,hqheight⟩ := Finset.mem_filter.mp hq
        have hv : p.2.2.2^2 = q.2.2.2^2 := by
          have hp₀ : p.2.1.2^2 = p.2.2.2^2 := of_not_not hpheight
          have hq₀ : q.2.1.2^2 = q.2.2.2^2 := of_not_not hqheight
          rw [hpin] at hp₀
          exact hp₀.symm.trans hq₀
        have hvs : p.2.2.2 = q.2.2.2 := equal_of_squares_and_sign hv (decide_eq_decide.mp hs₁)
        have hp' := (Finset.mem_filter.mp hp).2
        have hq' := (Finset.mem_filter.mp hq).2
        simp only [lineDistanceMatch,squaredDistance,linePoint,zero_sub,neg_sq] at hp' hq'
        rw [hxy,hpin,hv] at hp'
        have hh : (p.1.2-p.2.2.1)^2 = (q.1.2-q.2.2.1)^2 := by
          rw [hxy]
          linarith only [hp',hq']
        have hhs := equal_of_squares_and_sign hh (decide_eq_decide.mp hs₂)
        rw [hxy] at hhs
        have hhor : p.2.2.1 = q.2.2.1 := by linarith only [hhs]
        exact Prod.ext hxy (Prod.ext hpin (Prod.ext hhor hvs))
    _ = _ := by simp [T,pow_two,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nondegenerate_line_matches_at_scale (A : Finset XY) (X : Finset ℝ) (K : ℕ)
    (hK : ∀ a : ℝ, (A.filter fun p => p.1 = a).card ≤ K)
    (r : ℝ) (hr : 1 ≤ r) (hrX : r ≤ X.card) :
    ((lineRegularMatches A X).card:ℝ) ≤ 96*((pinPairs A).card:ℝ)*r +
      32*(12*(K:ℝ))^(1/3:ℝ)*X.card*X.card*((4:ℝ)*(pinPairs A).card/r)^(2/3:ℝ) := by
  classical
  have hholder : Real.HolderConjugate (3:ℝ) (3/2:ℝ) :=
    Real.holderConjugate_iff.mpr (by norm_num)
  have h := ordered_product_curve_incidence_at_scale X X (pinPairs A)
      (fun z p => lineDistanceMatch (z.1.val,z.2.val) p) 3 (2*K) 4 (by decide)
      hholder r hr hrX hrX
      (fun {i j} a b ha hb p _ => @line_pin_pair_grid_visits X p i j a b ha hb)
      (line_hyperbola_triple_budget A X K hK)
  rw [lineRegularMatches,product_incidence_card_eq_sum]
  have hfac : ((3:ℕ).factorial:ℝ)*((2*K:ℕ):ℝ) = 12*(K:ℝ) := by
    norm_num [Nat.factorial_succ,Nat.cast_mul,mul_assoc]
    ring
  rw [hfac] at h
  norm_num at h ⊢
  exact h
end Diameter100.LineDistances
namespace Diameter100.LineDistances
open Diameter100.AlgebraicGeometry
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem heavy_horizontal_line_distance_bound (A : Finset XY) (X : Finset ℝ)
    (hX : ∀ x ∈ X, linePoint x ∈ A) (s : ℝ) (hs : 1024 ≤ s)
    (hn : (A.card:ℝ) = s^100) (hm : s^94 ≤ X.card) :
    (A.card:ℝ) ≤ 484*(squaredDistanceValues A).card := by
  classical
  let n : ℝ := A.card
  let m : ℝ := X.card
  let d : ℝ := (squaredDistanceValues A).card
  let N : ℝ := (pinPairs A).card
  let r := s^80
  change n ≤ 484*d
  have hsp : 0 < s := by linarith only [hs]
  have hs₁ : 1 ≤ s := by linarith only [hs]
  have hn' : n = s^100 := hn
  have hnp : 0 < n := by rw [hn']; positivity
  have hmp : 0 < m := (pow_pos hsp 94).trans_le hm
  have hdp : 0 ≤ d := by dsimp [d]; positivity
  by_cases hd : d ≤ s^100
  · let K := ⌊s^30⌋₊
    have hK (a : ℝ) : (A.filter fun p => p.1 = a).card ≤ K :=
      Nat.le_floor (line_vertical_fiber_bound A X hX s hs hm hd a).le
    have hK' : (K:ℝ) ≤ s^30 := Nat.floor_le (by positivity)
    have hN : N ≤ s^200 := by
      have hcard : (pinPairs A).card ≤ A.card^2 := by
        simpa only [pinPairs,Finset.card_product,pow_two] using
          (Finset.card_filter_le (s := A ×ˢ A) (p := pinHeightsDiffer))
      have hN : N ≤ n^2 := by dsimp [N,n]; exact_mod_cast hcard
      rw [hn',← pow_mul] at hN
      exact hN
    have hNp : 0 ≤ N := by dsimp [N]; positivity
    have hr : 1 ≤ r := one_le_pow₀ hs₁
    have hrm : r ≤ m := (pow_le_pow_right₀ hs₁ (by decide : (80:ℕ) ≤ 94)).trans hm
    have hreg := nondegenerate_line_matches_at_scale A X K hK r hr hrm
    change ((lineRegularMatches A X).card:ℝ) ≤
      96*N*r + 32*(12*(K:ℝ))^(1/3:ℝ)*m*m*(4*N/r)^(2/3:ℝ) at hreg
    have hfac₁ : (12*(K:ℝ))^(1/3:ℝ) ≤ 3*s^10 := by
      have hbase : 12*(K:ℝ) ≤ (3*s^10)^3 := by
        calc
          _ ≤ 12*s^30 := by gcongr
          _ ≤ 27*s^30 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ = _ := by ring
      refine (Real.rpow_le_rpow (by positivity) hbase (by norm_num)).trans_eq ?_
      rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]
      norm_num
    have hfac₂ : (4*N/r)^(2/3:ℝ) ≤ 4*s^80 := by
      have hbase : 4*N/r ≤ (2*s^40)^3 := by
        apply (div_le_iff₀ (by dsimp [r]; positivity)).mpr
        calc
          _ ≤ 4*s^200 := by gcongr
          _ ≤ 8*s^200 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ = _ := by dsimp [r]; ring
      calc
        _ ≤ ((2*s^40)^3)^(2/3:ℝ) := Real.rpow_le_rpow (by positivity) hbase (by norm_num)
        _ = (2*s^40)^2 := by
          rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]
          norm_num [Real.rpow_two]
        _ = _ := by ring
    have hlinear : 96*N*r ≤ 96*m^2*n := by
      calc
        _ ≤ 96*s^200*r := by gcongr
        _ = 96*s^280 := by dsimp [r]; ring
        _ ≤ 96*s^288 := mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hs₁ (by decide : (280:ℕ) ≤ 288)) (by norm_num)
        _ = 96*(s^94)^2*s^100 := by ring
        _ ≤ _ := by rw [← hn]; gcongr
    have hmoment : 32*(12*(K:ℝ))^(1/3:ℝ)*m*m*(4*N/r)^(2/3:ℝ) ≤ 384*m^2*n := by
      calc
        _ ≤ 32*(3*s^10)*m*m*(4*s^80) := by gcongr
        _ = 384*m^2*s^90 := by ring
        _ ≤ _ := by
          rw [hn']
          gcongr
          decide
    have hdeg : ((lineEqualHeightMatches A X).card:ℝ) ≤ 4*m^2*n := by
      dsimp [m,n]
      exact_mod_cast line_equal_height_matches_bound A X
    have hreg' : ((lineRegularMatches A X).card:ℝ) ≤ 480*m^2*n := by
      nlinarith only [hreg,hlinear,hmoment]
    have htotal : ((lineMatches A X).card:ℝ) ≤ 484*m^2*n := by
      rw [line_matches_split,Nat.cast_add]
      nlinarith only [hreg',hdeg]
    have hlower : (m*n)^2 ≤ d*(lineMatches A X).card := by
      dsimp [m,n,d]
      exact_mod_cast line_distance_energy_lower A X hX
    have h := hlower.trans (mul_le_mul_of_nonneg_left htotal hdp)
    by_contra! hfalse
    have hstrict := mul_lt_mul_of_pos_right hfalse (show 0 < m^2*n by positivity)
    nlinarith only [h,hstrict]
  · have h : n ≤ d := hn'.le.trans (le_of_lt (lt_of_not_ge hd))
    nlinarith only [h,hdp]
end Diameter100.LineDistances
namespace Diameter100.LineDistances
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def lineCoordinates (o v : ℂ) (p : Plane) : XY :=
  let z := (planeIso.symm p-o)/v
  (z.re,z.im)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lineCoordinates_injective (o v : ℂ) (hv : v ≠ 0) :
    Function.Injective (lineCoordinates o v) := by
  intro p q h
  have he : (planeIso.symm p-o)/v = (planeIso.symm q-o)/v :=
    Complex.ext (Prod.ext_iff.mp h).1 (Prod.ext_iff.mp h).2
  have hf := congrArg (fun z : ℂ => z*v) he
  simp only [div_mul_cancel₀ _ hv,sub_left_inj] at hf
  exact planeIso.symm.injective hf
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lineCoordinates_on_line (o v : ℂ) (hv : v ≠ 0) (p : Plane) (t : ℝ)
    (h : planeIso.symm p = o+(t:ℂ)*v) :
    lineCoordinates o v p = linePoint t := by
  have he : (planeIso.symm p-o)/v = (t:ℂ) := by
    rw [h,add_sub_cancel_left,mul_div_cancel_right₀ _ hv]
  simp [lineCoordinates,he,linePoint]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lineCoordinates_squaredDistance (o v : ℂ) (p q : Plane) :
    squaredDistance (lineCoordinates o v p) (lineCoordinates o v q) = (dist p q)^2/‖v‖^2 := by
  let x := planeIso.symm p
  let y := planeIso.symm q
  let a := (x-o)/v
  let b := (y-o)/v
  have he : a-b = (x-y)/v := by
    dsimp [a,b]
    rw [← sub_div]
    congr 1
    ring
  have hxy : ‖x-y‖ = dist p q := by
    rw [← dist_eq_norm]
    exact planeIso.symm.isometry.dist_eq p q
  calc
    _ = ‖a-b‖^2 := by
      change (a.re-b.re)^2+(a.im-b.im)^2 = _
      rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
      ring
    _ = _ := by rw [he,norm_div,div_pow,hxy]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem heavy_affine_line_distance_bound (A X : Finset Plane) (hXA : X ⊆ A)
    (o v : ℂ) (hv : v ≠ 0)
    (hline : ∀ p ∈ X, ∃ t : ℝ, planeIso.symm p = o+(t:ℂ)*v)
    (hn : (1024:ℝ)^100 ≤ A.card)
    (hm : (A.card:ℝ)^(47/50:ℝ) ≤ X.card) :
    (A.card:ℝ) ≤ 484*(lengths A).card := by
  classical
  let s := (A.card:ℝ)^(1/100:ℝ)
  let S := A.image (lineCoordinates o v)
  let Y := X.image (lineCoordinates o v)
  let U := Y.image Prod.fst
  have hs : 1024 ≤ s := by
    calc
      _ = (((1024:ℝ)^100)^(1/100:ℝ)) := by
        rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num)]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hn (by norm_num)
  have hpow (j : ℕ) : s^j = (A.card:ℝ)^((j:ℝ)/100) := by
    dsimp [s]
    rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]
    congr 1
    ring
  have hS : S.card = A.card := Finset.card_image_of_injective _ (lineCoordinates_injective o v hv)
  have hY : Y.card = X.card := Finset.card_image_of_injective _ (lineCoordinates_injective o v hv)
  have hzero (p : XY) (hp : p ∈ Y) : p.2 = 0 := by
    obtain ⟨x,hx,hxp⟩ := Finset.mem_image.mp hp
    obtain ⟨t,ht⟩ := hline x hx
    exact (congrArg Prod.snd hxp).symm.trans
      (congrArg Prod.snd (lineCoordinates_on_line o v hv x t ht))
  have hU : U.card = X.card :=
    (Finset.card_image_of_injOn (fun p hp q hq he =>
      Prod.ext he ((hzero p hp).trans (hzero q hq).symm))).trans hY
  have hUline : ∀ t ∈ U, linePoint t ∈ S := by
    intro t ht
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ht
    have he : linePoint p.1 = p := Prod.ext rfl (hzero p hp).symm
    rw [he]
    exact (Finset.image_subset_image hXA) hp
  have hN : (S.card:ℝ) = s^100 := by rw [hS,hpow]; norm_num
  have hM : s^94 ≤ U.card := by
    rw [hU,hpow]
    norm_num at hm ⊢
    exact hm
  have hD : (squaredDistanceValues S).card ≤ (lengths A).card := by
    refine (Finset.card_le_card (s := squaredDistanceValues S)
      (t := (lengths A).image fun z => z^2/‖v‖^2) ?_).trans Finset.card_image_le
    intro z hz
    obtain ⟨⟨p,q⟩,hpq,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp hpq
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_image.mpr ⟨dist x y,
      Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,rfl⟩,
      (lineCoordinates_squaredDistance o v x y).symm⟩
  rw [← hS]
  exact (heavy_horizontal_line_distance_bound S U hUline s hs hN hM).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hD) (by norm_num))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem heavy_two_affine_lines_distance_bound (A X : Finset Plane) (hXA : X ⊆ A)
    (o₁ v₁ o₂ v₂ : ℂ) (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    (hline : ∀ p ∈ X, (∃ t : ℝ, planeIso.symm p = o₁+(t:ℂ)*v₁) ∨
      (∃ t : ℝ, planeIso.symm p = o₂+(t:ℂ)*v₂))
    (hn : (1024:ℝ)^100 ≤ A.card)
    (hm : (A.card:ℝ)^(19/20:ℝ) ≤ X.card) :
    (A.card:ℝ) ≤ 484*(lengths A).card := by
  classical
  let X₁ := X.filter fun p => ∃ t : ℝ, planeIso.symm p = o₁+(t:ℂ)*v₁
  let X₂ := X.filter fun p => ∃ t : ℝ, planeIso.symm p = o₂+(t:ℂ)*v₂
  have hcover : X ⊆ X₁ ∪ X₂ := by
    intro p hp
    exact Finset.mem_union.mpr ((hline p hp).imp
      (fun h => Finset.mem_filter.mpr ⟨hp,h⟩) (fun h => Finset.mem_filter.mpr ⟨hp,h⟩))
  have hcard : (X.card:ℝ) ≤ (X₁.card:ℝ)+X₂.card := by
    exact_mod_cast (Finset.card_le_card hcover).trans (Finset.card_union_le X₁ X₂)
  have hp : 0 < (A.card:ℝ) := (by positivity : 0 < (1024:ℝ)^100).trans_le hn
  have hstep : 2 ≤ (A.card:ℝ)^(1/100:ℝ) := by
    calc
      _ ≤ (1024:ℝ) := by norm_num
      _ = (((1024:ℝ)^100)^(1/100:ℝ)) := by
        rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num)]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hn (by norm_num)
  have hmass : 2*(A.card:ℝ)^(47/50:ℝ) ≤ X.card := by
    calc
      _ ≤ (A.card:ℝ)^(1/100:ℝ)*(A.card:ℝ)^(47/50:ℝ) :=
        mul_le_mul_of_nonneg_right hstep (by positivity)
      _ = (A.card:ℝ)^(19/20:ℝ) := by rw [← Real.rpow_add hp]; congr 1; norm_num
      _ ≤ _ := hm
  by_cases h₁ : (A.card:ℝ)^(47/50:ℝ) ≤ X₁.card
  · exact heavy_affine_line_distance_bound A X₁ ((Finset.filter_subset ..).trans hXA)
      o₁ v₁ hv₁ (fun _ hp => (Finset.mem_filter.mp hp).2) hn h₁
  · exact heavy_affine_line_distance_bound A X₂ ((Finset.filter_subset ..).trans hXA)
      o₂ v₂ hv₂ (fun _ hp => (Finset.mem_filter.mp hp).2) hn (by linarith only [hmass,hcard,lt_of_not_ge h₁])
end Diameter100.LineDistances
namespace Diameter100.AlgebraicGeometry
open MvPolynomial
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem zero_ne_single_one (i : Fin 2) :
    (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single i 1 := by
  intro h
  have he := DFunLike.congr_fun h i
  simp at he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem planar_affine_polynomial_form (P : MvPolynomial (Fin 2) ℝ) (hP : P.totalDegree ≤ 1) :
    ∃ a b c : ℝ, P = C a*X 0+C b*X 1+C c := by
  classical
  refine ⟨P.coeff (Finsupp.single 0 1),P.coeff (Finsupp.single 1 1),P.coeff 0,?_⟩
  ext m
  have hs : m.sum (fun _ e => e) = m 0 + m 1 := by
    rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two]
  by_cases hm : m 0 + m 1 ≤ 1
  · have h : (m 0 = 0 ∧ m 1 = 0) ∨ (m 0 = 1 ∧ m 1 = 0) ∨ (m 0 = 0 ∧ m 1 = 1) := by omega
    rcases h with h | h | h
    · have he : m = 0 := by
        ext i
        fin_cases i <;> simp [h.1,h.2]
      subst m
      simp [coeff_C,coeff_C_mul,coeff_X]
    · have he : m = Finsupp.single 0 1 := by
        ext i
        fin_cases i <;> simp [h.1,h.2]
      subst m
      simp [coeff_C,coeff_C_mul,coeff_X,Finsupp.single_eq_single_iff,zero_ne_single_one]
    · have he : m = Finsupp.single 1 1 := by
        ext i
        fin_cases i <;> simp [h.1,h.2]
      subst m
      simp [coeff_C,coeff_C_mul,coeff_X,Finsupp.single_eq_single_iff,zero_ne_single_one]
  · have h₀ : m ≠ 0 := fun he => hm (by simp [he])
    have ha : m ≠ Finsupp.single 0 1 := fun he => hm (by simp [he])
    have hb : m ≠ Finsupp.single 1 1 := fun he => hm (by simp [he])
    have hcoeff : P.coeff m = 0 := by
      apply coeff_eq_zero_of_totalDegree_lt
      change P.totalDegree < m.sum (fun _ e => e)
      rw [hs]
      omega
    simp [hcoeff,coeff_C,coeff_C_mul,coeff_X,h₀.symm,ha.symm,hb.symm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem planar_degree_pos_of_not_unit {P : MvPolynomial (Fin 2) ℝ} (hP : P ≠ 0)
    (hn : ¬ IsUnit P) : 0 < P.totalDegree := by
  by_contra! hd
  have hP' := totalDegree_eq_zero_iff_eq_C.mp (by omega : P.totalDegree = 0)
  have hc : P.coeff 0 ≠ 0 := by
    intro hc
    exact hP (by rw [hP',hc,map_zero])
  exact hn (hP'.symm ▸ (isUnit_iff_ne_zero.mpr hc).map C)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem planar_quadratic_factor_cases (P : MvPolynomial (Fin 2) ℝ) (hP : P ≠ 0)
    (hdeg : P.totalDegree ≤ 2) :
    P.totalDegree ≤ 1 ∨ (P.totalDegree = 2 ∧ Prime P) ∨
      ∃ Q R : MvPolynomial (Fin 2) ℝ, P = Q*R ∧ Q ≠ 0 ∧ R ≠ 0 ∧
        Q.totalDegree = 1 ∧ R.totalDegree = 1 := by
  by_cases hlin : P.totalDegree ≤ 1
  · exact Or.inl hlin
  have h₂ : P.totalDegree = 2 := by omega
  by_cases hprime : Prime P
  · exact Or.inr (Or.inl ⟨h₂,hprime⟩)
  have hnirr : ¬ Irreducible P := fun h =>
    hprime (UniqueFactorizationMonoid.irreducible_iff_prime.mp h)
  have hnU : ¬ IsUnit P := by
    rintro ⟨u,hu⟩
    have he : P*(↑(u⁻¹) : MvPolynomial (Fin 2) ℝ) = 1 := by simp [← hu]
    have hd := totalDegree_mul_of_isDomain hP (Units.ne_zero u⁻¹)
    rw [he,totalDegree_one,h₂] at hd
    omega
  have hfac : ∃ Q R : MvPolynomial (Fin 2) ℝ, P = Q*R ∧ ¬ IsUnit Q ∧ ¬ IsUnit R := by
    by_contra hn
    apply hnirr
    refine ⟨hnU,?_⟩
    intro Q R he
    by_cases hQ : IsUnit Q
    · exact Or.inl hQ
    · exact Or.inr (by
        by_contra hR
        exact hn ⟨Q,R,he,hQ,hR⟩)
  obtain ⟨Q,R,hQR,hQ,hR⟩ := hfac
  have hmul : Q*R ≠ 0 := hQR ▸ hP
  have hQ₀ : Q ≠ 0 := (mul_ne_zero_iff.mp hmul).1
  have hR₀ : R ≠ 0 := (mul_ne_zero_iff.mp hmul).2
  have hQdeg := planar_degree_pos_of_not_unit hQ₀ hQ
  have hRdeg := planar_degree_pos_of_not_unit hR₀ hR
  rw [hQR,totalDegree_mul_of_isDomain hQ₀ hR₀] at h₂
  exact Or.inr (Or.inr ⟨Q,R,hQR,hQ₀,hR₀,by omega,by omega⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def complexRealCoordinates (z : ℂ) (i : Fin 2) : ℝ := if i = 0 then z.re else z.im
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem planar_affine_zeros_in_line (P : MvPolynomial (Fin 2) ℝ) (hP : P ≠ 0) (hd : P.totalDegree ≤ 1) :
    ∃ o v : ℂ, v ≠ 0 ∧ ∀ z, eval (complexRealCoordinates z) P = 0 →
      ∃ t : ℝ, z = o+(t:ℂ)*v := by
  obtain ⟨a,b,c,hF⟩ := planar_affine_polynomial_form P hd
  have he (z : ℂ) (hz : eval (complexRealCoordinates z) P = 0) :
      a*z.re+b*z.im+c = 0 := by
    simpa [hF,complexRealCoordinates] using hz
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · have hc : c ≠ 0 := fun h => hP (by simp [hF,ha,hb,h])
      refine ⟨0,1,one_ne_zero,?_⟩
      intro z hz
      exact False.elim (hc (by simpa [ha,hb] using he z hz))
    · let o : ℂ := ⟨0,-c/b⟩
      refine ⟨o,1,one_ne_zero,?_⟩
      intro z hz
      refine ⟨z.re,Complex.ext ?_ ?_⟩
      · simp [o]
      · simp only [mul_one,Complex.add_im,Complex.ofReal_im,add_zero,o]
        apply (eq_div_iff hb).mpr
        have eh := he z hz
        rw [ha,zero_mul,zero_add] at eh
        linarith only [eh]
  · let o : ℂ := ⟨-c/a,0⟩
    let v : ℂ := ⟨-b,a⟩
    have hv : v ≠ 0 := fun h => ha (congrArg Complex.im h)
    refine ⟨o,v,hv,?_⟩
    intro z hz
    refine ⟨z.im/a,Complex.ext ?_ ?_⟩
    · simp [o,v,Complex.mul_re]
      field_simp [ha]
      linear_combination he z hz
    · simp [o,v,Complex.mul_im,ha]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def planarQuadraticPolynomial (a b c d e f : ℝ) : MvPolynomial (Fin 2) ℝ :=
  C a*X 0^2+C b*(X 0*X 1)+C c*X 1^2+C d*X 0+C e*X 1+C f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem planarQuadraticPolynomial_totalDegree (a b c d e f : ℝ) :
    (planarQuadraticPolynomial a b c d e f).totalDegree ≤ 2 := by
  have hm (u : ℝ) (Q : MvPolynomial (Fin 2) ℝ) (hQ : Q.totalDegree ≤ 2) :
      (C u*Q).totalDegree ≤ 2 :=
    (totalDegree_mul ..).trans (by simpa using hQ)
  have hXX (i j : Fin 2) : ((X i : MvPolynomial (Fin 2) ℝ)*X j).totalDegree ≤ 2 :=
    (totalDegree_mul ..).trans (by norm_num)
  have hpow (i : Fin 2) : ((X i : MvPolynomial (Fin 2) ℝ)^2).totalDegree ≤ 2 := by
    rw [pow_two]
    exact hXX i i
  have hlin (i : Fin 2) : (X i : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 := by norm_num
  unfold planarQuadraticPolynomial
  repeat' apply (totalDegree_add ..).trans (max_le ?_ ?_)
  · exact hm a _ (hpow 0)
  · exact hm b _ (hXX 0 1)
  · exact hm c _ (hpow 1)
  · exact hm d _ (hlin 0)
  · exact hm e _ (hlin 1)
  · simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eval_planarQuadraticPolynomial (a b c d e f : ℝ) (z : ℂ) :
    eval (complexRealCoordinates z) (planarQuadraticPolynomial a b c d e f) =
      a*z.re^2+b*z.re*z.im+c*z.im^2+d*z.re+e*z.im+f := by
  simp [planarQuadraticPolynomial,complexRealCoordinates,mul_assoc]
end Diameter100.AlgebraicGeometry
namespace Diameter100.AlgebraicGeometry
open MvPolynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_conic_line_intersections_le_two (P : MvPolynomial (Fin 2) ℝ)
    (hP : Prime P) (hd : P.totalDegree = 2) (a v : Fin 2 → ℝ) (hv : v ≠ 0)
    (T : Finset ℝ) (hz : ∀ t ∈ T, eval (fun i => a i+t*v i) P = 0) :
    T.card ≤ 2 := by
  let L : MvPolynomial (Fin 2) ℝ := C (v 1)*X 0-C (v 0)*X 1-C (v 1*a 0-v 0*a 1)
  have hEval (x : Fin 2 → ℝ) : eval x L = v 1*(x 0-a 0)-v 0*(x 1-a 1) := by
    simp only [L,map_sub,map_mul,eval_C,eval_X]
    ring
  have hL : L ≠ 0 := by
    intro h
    have h₁ : v 1 = 0 := by
      have he := hEval (fun i => if i = 0 then a 0+1 else a 1)
      simpa [h] using he.symm
    have h₀ : v 0 = 0 := by
      have he := hEval (fun i => if i = 0 then a 0 else a 1+1)
      simp [h] at he
      linarith only [he]
    apply hv
    funext i
    fin_cases i
    · exact h₀
    · exact h₁
  have hLd : L.totalDegree ≤ 1 := by
    have hterm (c : ℝ) (i : Fin 2) : (C c*X i : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
      (totalDegree_mul ..).trans (by simp)
    exact (totalDegree_sub ..).trans (max_le
      ((totalDegree_sub ..).trans (max_le (hterm _ _) (hterm _ _))) (by simp only [totalDegree_C,Nat.zero_le]))
  have hPL : ¬ P ∣ L := by
    rintro ⟨Q,hQ⟩
    have hQ₀ : Q ≠ 0 := fun h => hL (by rw [hQ,h,mul_zero])
    rw [hQ,totalDegree_mul_of_isDomain hP.ne_zero hQ₀,hd] at hLd
    omega
  let x (t : T) : Fin 2 → ℝ := fun i => a i+(t:ℝ)*v i
  have hi : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨i,hi⟩ := hi
  have hx : Function.Injective x := by
    intro t u h
    have he : a i+(t:ℝ)*v i = a i+(u:ℝ)*v i := congrFun h i
    exact Subtype.ext (mul_right_cancel₀ hi (add_left_cancel he))
  have hzero (t : T) : eval (x t) P = 0 ∧ eval (x t) L = 0 := by
    refine ⟨hz t t.property,?_⟩
    rw [hEval]
    dsimp [x]
    ring
  have hc := common_planar_zero_count x hx P L hP hPL hzero
  rw [hd] at hc
  simpa only [Fintype.card_coe,Nat.mul_one] using hc.trans (Nat.mul_le_mul_left 2 hLd)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_conic_no_line (P : MvPolynomial (Fin 2) ℝ) (hP : Prime P) (hd : P.totalDegree = 2)
    (a v : Fin 2 → ℝ) (hv : v ≠ 0) :
    ∃ t : ℝ, eval (fun i => a i+t*v i) P ≠ 0 := by
  by_contra! h
  have hcount := prime_conic_line_intersections_le_two P hP hd a v hv
    ({0,1,2} : Finset ℝ) (fun t _ => h t)
  norm_num at hcount
end Diameter100.AlgebraicGeometry
namespace Diameter100.Iteration
open Diameter100.AlgebraicGeometry MvPolynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def HeavyPrimeQuadraticDistanceBound : Prop :=
  ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ (A X : Finset Plane) (P : MvPolynomial (Fin 2) ℝ), N ≤ A.card →
      X ⊆ A → Prime P → P.totalDegree = 2 →
      (∀ x ∈ X, eval (complexRealCoordinates (planeIso.symm x)) P = 0) →
      (A.card:ℝ)^(19/20:ℝ) ≤ X.card → (A.card:ℝ) ≤ C*(lengths A).card
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem heavyConicDistanceBound_of_primeQuadratics (h : HeavyPrimeQuadraticDistanceBound) :
    HeavyConicDistanceBound := by
  obtain ⟨N,C,hC,hbound⟩ := h
  refine ⟨max N (1024^100),max C 484,hC.trans (le_max_left _ _),?_⟩
  intro A X f hn hXA hf hne hz hpop
  obtain ⟨a,b,c,d,e,g,hf⟩ := hf
  let P := planarQuadraticPolynomial a b c d e g
  have he (z : ℂ) : eval (complexRealCoordinates z) P = f z :=
    (eval_planarQuadraticPolynomial a b c d e g z).trans (hf z).symm
  have hP : P ≠ 0 := by
    obtain ⟨z,hz'⟩ := hne
    intro h
    exact hz' (by rw [← he,h,map_zero])
  have hzP (x : Plane) (hx : x ∈ X) : eval (complexRealCoordinates (planeIso.symm x)) P = 0 :=
    (he _).trans (hz x hx)
  have hlarge : (1024:ℝ)^100 ≤ A.card :=
    by exact_mod_cast (le_max_right N (1024^100:ℕ)).trans hn
  have hlift {B : ℝ} (hB : B ≤ max C 484) (hA : (A.card:ℝ) ≤ B*(lengths A).card) :
      (A.card:ℝ) ≤ max C 484*(lengths A).card :=
    hA.trans (mul_le_mul_of_nonneg_right hB (by positivity))
  rcases planar_quadratic_factor_cases P hP (planarQuadraticPolynomial_totalDegree a b c d e g)
    with hlin | ⟨hP₂,hprime⟩ | ⟨Q,R,hQR,hQ,hR,hQd,hRd⟩
  · obtain ⟨o,v,hv,hline⟩ := planar_affine_zeros_in_line P hP hlin
    exact hlift (le_max_right _ _)
      (LineDistances.heavy_two_affine_lines_distance_bound A X hXA o v o v hv hv
        (fun x hx => Or.inl (hline _ (hzP x hx))) hlarge hpop)
  · exact hlift (le_max_left _ _)
      (hbound A X P ((le_max_left N _).trans hn) hXA hprime hP₂ hzP hpop)
  · obtain ⟨o₁,v₁,hv₁,hline₁⟩ := planar_affine_zeros_in_line Q hQ hQd.le
    obtain ⟨o₂,v₂,hv₂,hline₂⟩ := planar_affine_zeros_in_line R hR hRd.le
    apply hlift (le_max_right _ _)
    exact LineDistances.heavy_two_affine_lines_distance_bound A X hXA o₁ v₁ o₂ v₂ hv₁ hv₂
      (fun x hx => by
        have h := hzP x hx
        rw [hQR,map_mul] at h
        exact (mul_eq_zero.mp h).imp (hline₁ _) (hline₂ _)) hlarge hpop
end Diameter100.Iteration
namespace Diameter100.CircleDistances
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev XY := ℝ × ℝ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def radiusSquared (p : XY) : ℝ := p.1^2+p.2^2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def dot (p v : XY) : ℝ := p.1*v.1+p.2*v.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def perpendicularDot (p v : XY) : ℝ := p.1*v.2-p.2*v.1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fixed_radius_and_dot_card_le_two (S : Finset XY) (v : XY) (hv : v ≠ (0,0))
    (R b : ℝ) (h : ∀ p ∈ S, radiusSquared p = R ∧ dot p v = b) : S.card ≤ 2 := by
  classical
  have hvR : radiusSquared v ≠ 0 := by
    intro he
    have h₁ : v.1^2 = 0 := by
      unfold radiusSquared at he
      nlinarith only [he,sq_nonneg v.1,sq_nonneg v.2]
    have h₂ : v.2^2 = 0 := by
      unfold radiusSquared at he
      linarith only [he,h₁]
    simp only [pow_two,mul_eq_zero,or_self] at h₁ h₂
    exact hv (Prod.ext h₁ h₂)
  have hnorm (p : XY) : (dot p v)^2+(perpendicularDot p v)^2 =
      radiusSquared p*radiusSquared v := by
    unfold dot perpendicularDot radiusSquared
    ring
  calc
    _ ≤ (Finset.univ : Finset Bool).card := by
      apply Finset.card_le_card_of_injOn (fun p => decide (0 ≤ perpendicularDot p v))
      · intro p _
        exact Finset.mem_univ _
      · intro p hp q hq hsign
        have hs : 0 ≤ perpendicularDot p v ↔ 0 ≤ perpendicularDot q v :=
          decide_eq_decide.mp hsign
        have hproj : dot p v = dot q v := (h p hp).2.trans (h q hq).2.symm
        have hp' := hnorm p
        have hq' := hnorm q
        rw [(h p hp).1,(h p hp).2] at hp'
        rw [(h q hq).1,(h q hq).2] at hq'
        have he : (perpendicularDot p v)^2 = (perpendicularDot q v)^2 := by
          linarith only [hp',hq']
        have hside : perpendicularDot p v = perpendicularDot q v := by
          rcases (sq_eq_sq_iff_eq_or_eq_neg.mp he) with h | h
          · exact h
          · by_cases hp₀ : 0 ≤ perpendicularDot p v
            · linarith only [h,hp₀,hs.mp hp₀]
            · have hq₀ := lt_of_not_ge (fun h => hp₀ (hs.mpr h))
              linarith only [h,lt_of_not_ge hp₀,hq₀]
        unfold dot at hproj
        unfold perpendicularDot at hside
        have h₁ : (p.1-q.1)*radiusSquared v = 0 := by
          unfold radiusSquared
          linear_combination v.1*hproj+v.2*hside
        have h₂ : (p.2-q.2)*radiusSquared v = 0 := by
          unfold radiusSquared
          linear_combination v.2*hproj-v.1*hside
        exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_right hvR))
          (sub_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_right hvR))
    _ = _ := by simp
end Diameter100.CircleDistances
namespace Diameter100.CircleDistances
open Diameter100.AlgebraicGeometry MvPolynomial
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def circleCoordinates (p : XY) : Fin 2 → ℝ :=
  complexRealCoordinates ⟨p.1,p.2⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem affine_unit_circle_zero_card_le_two (S : Finset XY)
    (hR : ∀ p ∈ S, radiusSquared p = 1)
    (Q : MvPolynomial (Fin 2) ℝ) (hQ : Q ≠ 0) (hd : Q.totalDegree ≤ 1)
    (hz : ∀ p ∈ S, eval (circleCoordinates p) Q = 0) : S.card ≤ 2 := by
  classical
  obtain ⟨a,b,c,hForm⟩ := planar_affine_polynomial_form Q hd
  have hlin (p : XY) (hp : p ∈ S) : a*p.1+b*p.2+c = 0 := by
    simpa [hForm,circleCoordinates,complexRealCoordinates] using hz p hp
  by_cases hv : (a,b) = (0,0)
  · have ha : a = 0 := (Prod.ext_iff.mp hv).1
    have hb : b = 0 := (Prod.ext_iff.mp hv).2
    have hc : c ≠ 0 := fun he => hQ (by simp [hForm,ha,hb,he])
    have he : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun p hp =>
      hc (by simpa [ha,hb] using hlin p hp))
    simp [he]
  · exact fixed_radius_and_dot_card_le_two S (a,b) hv 1 (-c) (fun p hp =>
      ⟨hR p hp,by dsimp [dot]; linear_combination hlin p hp⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def unitCirclePolynomial : MvPolynomial (Fin 2) ℝ :=
  planarQuadraticPolynomial 1 0 1 0 0 (-1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eval_unitCirclePolynomial (p : XY) :
    eval (circleCoordinates p) unitCirclePolynomial = radiusSquared p-1 := by
  rw [unitCirclePolynomial,circleCoordinates,eval_planarQuadraticPolynomial]
  simp [radiusSquared,sub_eq_add_neg]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unitCirclePolynomial_prime : Prime unitCirclePolynomial ∧ unitCirclePolynomial.totalDegree = 2 := by
  classical
  let S : Finset XY := {(1,0),(-1,0),(0,1),(0,-1),(3/5,4/5)}
  have hS : S.card = 5 := by
    norm_num [S,Finset.card_insert_of_notMem,Prod.mk.injEq]
  have hR (p : XY) (hp : p ∈ S) : radiusSquared p = 1 := by
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num [radiusSquared]
  have hzero (p : XY) (hp : p ∈ S) : eval (circleCoordinates p) unitCirclePolynomial = 0 := by
    rw [eval_unitCirclePolynomial,hR p hp,sub_self]
  have hP : unitCirclePolynomial ≠ 0 := by
    intro he
    have he₀ := eval_unitCirclePolynomial (0,0)
    norm_num [he,radiusSquared] at he₀
  have hd := planarQuadraticPolynomial_totalDegree 1 0 1 0 0 (-1)
  rcases planar_quadratic_factor_cases unitCirclePolynomial hP hd with
    hlin | ⟨hdeg,hprime⟩ | ⟨Q,R,hQR,hQ,hR',hQd,hRd⟩
  · have hcount := affine_unit_circle_zero_card_le_two S hR unitCirclePolynomial hP hlin hzero
    omega
  · exact ⟨hprime,hdeg⟩
  · let U := S.filter fun p => eval (circleCoordinates p) Q = 0
    let V := S.filter fun p => eval (circleCoordinates p) R = 0
    have hU : U.card ≤ 2 := affine_unit_circle_zero_card_le_two U
      (fun p hp => hR p (Finset.mem_filter.mp hp).1) Q hQ hQd.le
      (fun _ hp => (Finset.mem_filter.mp hp).2)
    have hV : V.card ≤ 2 := affine_unit_circle_zero_card_le_two V
      (fun p hp => hR p (Finset.mem_filter.mp hp).1) R hR' hRd.le
      (fun _ hp => (Finset.mem_filter.mp hp).2)
    have hsub : S ⊆ U ∪ V := by
      intro p hp
      have h := hzero p hp
      rw [hQR,map_mul] at h
      exact Finset.mem_union.mpr ((mul_eq_zero.mp h).imp
        (fun h => Finset.mem_filter.mpr ⟨hp,h⟩) (fun h => Finset.mem_filter.mpr ⟨hp,h⟩))
    have hcount := (Finset.card_le_card hsub).trans (Finset.card_union_le U V)
    omega
end Diameter100.CircleDistances
namespace Diameter100.CircleDistances
open Diameter100.AlgebraicGeometry MvPolynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem circle_affine_intersections_le_four (S : Finset XY)
    (a b c d u v : ℝ) (hdet : a*d-b*c ≠ 0) (htranslation : (u,v) ≠ (0,0))
    (hS : ∀ p ∈ S, radiusSquared p = 1 ∧
      radiusSquared (a*p.1+b*p.2+u,c*p.1+d*p.2+v) = 1) : S.card ≤ 4 := by
  let F (p : XY) : XY := (a*p.1+b*p.2+u,c*p.1+d*p.2+v)
  let Q := planarQuadraticPolynomial
    (a^2+c^2) (2*(a*b+c*d)) (b^2+d^2) (2*(a*u+c*v)) (2*(b*u+d*v)) (u^2+v^2-1)
  have hQd : Q.totalDegree ≤ 2 := planarQuadraticPolynomial_totalDegree ..
  have he (p : XY) : eval (circleCoordinates p) Q = radiusSquared (F p)-1 := by
    dsimp only [Q,circleCoordinates]
    rw [eval_planarQuadraticPolynomial]
    dsimp [radiusSquared,F]
    ring
  by_contra! hcount
  have hF : 5 ≤ Fintype.card S := by
    simpa only [Fintype.card_coe] using Nat.succ_le_of_lt hcount
  let x (p : S) := circleCoordinates p.val
  have hx : Function.Injective x := by
    intro p q h
    apply Subtype.ext
    exact Prod.ext
      (by simpa [x,circleCoordinates,complexRealCoordinates] using congrFun h (0:Fin 2))
      (by simpa [x,circleCoordinates,complexRealCoordinates] using congrFun h (1:Fin 2))
  obtain ⟨hP,hP₂⟩ := unitCirclePolynomial_prime
  obtain ⟨k,hk⟩ := conic_proportional_of_five_common_zeros x hx hF unitCirclePolynomial Q hP hP₂ hQd
    (fun p => by
      change eval (circleCoordinates p.val) unitCirclePolynomial = 0 ∧ eval (circleCoordinates p.val) Q = 0
      rw [eval_unitCirclePolynomial,he,(hS p p.property).1,(hS p p.property).2,sub_self]
      exact ⟨rfl,rfl⟩)
  have hAll (p : XY) (hp : radiusSquared p = 1) : radiusSquared (F p) = 1 := by
    have hz : eval (circleCoordinates p) Q = 0 := by
      rw [hk,map_mul,eval_unitCirclePolynomial,hp,sub_self,mul_zero]
    exact sub_eq_zero.mp ((he p).symm.trans hz)
  have h₁ : a*u+c*v = 0 := by
    have hx₁ := hAll (1,0) (by norm_num [radiusSquared])
    have hx₂ := hAll (-1,0) (by norm_num [radiusSquared])
    dsimp [F,radiusSquared] at hx₁ hx₂
    linear_combination (1/4:ℝ)*(hx₁-hx₂)
  have h₂ : b*u+d*v = 0 := by
    have hy₁ := hAll (0,1) (by norm_num [radiusSquared])
    have hy₂ := hAll (0,-1) (by norm_num [radiusSquared])
    dsimp [F,radiusSquared] at hy₁ hy₂
    linear_combination (1/4:ℝ)*(hy₁-hy₂)
  have hu : (a*d-b*c)*u = 0 := by linear_combination d*h₁-c*h₂
  have hv : (a*d-b*c)*v = 0 := by linear_combination a*h₂-b*h₁
  exact htranslation (Prod.ext ((mul_eq_zero.mp hu).resolve_left hdet)
    ((mul_eq_zero.mp hv).resolve_left hdet))
end Diameter100.CircleDistances
namespace Diameter100.CircleDistances
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem circle_pairs_with_fixed_projection_card_le_four (T : Finset (XY × XY))
    (v w : XY) (hv : v ≠ (0,0)) (hw : w ≠ (0,0)) (b : ℝ) (f : XY → ℝ)
    (hR : ∀ z ∈ T, radiusSquared z.1 = 1 ∧ radiusSquared z.2 = 1)
    (hP : ∀ z ∈ T, dot z.2 w = b ∧ dot z.1 v = f z.2) : T.card ≤ 4 := by
  classical
  let U := T.image Prod.snd
  have hU : U.card ≤ 2 := by
    apply fixed_radius_and_dot_card_le_two U w hw 1 b
    intro y hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    exact ⟨(hR z hz).2,(hP z hz).1⟩
  have hf (y : XY) : (T.filter fun z => z.2 = y).card ≤ 2 := by
    let F := T.filter fun z => z.2 = y
    let V := F.image Prod.fst
    have he : V.card = F.card := Finset.card_image_of_injOn (by
      intro z hz z' hz' he
      exact Prod.ext he ((Finset.mem_filter.mp hz).2.trans (Finset.mem_filter.mp hz').2.symm))
    change F.card ≤ _
    rw [← he]
    apply fixed_radius_and_dot_card_le_two V v hv 1 (f y)
    intro x hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hzT,hy⟩ := Finset.mem_filter.mp hz
    exact ⟨(hR z hzT).1,((hP z hzT).2).trans (congrArg f hy)⟩
  calc
    _ = ∑ y ∈ U, (T.filter fun z => z.2 = y).card := Finset.card_eq_sum_card_image Prod.snd T
    _ ≤ ∑ _ ∈ U, 2 := Finset.sum_le_sum (fun y _ => hf y)
    _ = U.card*2 := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_right 2 hU
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem planar_rows_proportional (p q : XY) (hp : p ≠ (0,0))
    (hdet : p.1*q.2-p.2*q.1 = 0) :
    ∃ t : ℝ, q = (t*p.1,t*p.2) := by
  by_cases hpx : p.1 = 0
  · have hpy : p.2 ≠ 0 := fun h => hp (Prod.ext hpx h)
    have hqx : q.1 = 0 := by
      have he : p.2*q.1 = 0 := by rw [hpx] at hdet; linarith only [hdet]
      exact (mul_eq_zero.mp he).resolve_left hpy
    refine ⟨q.2/p.2,Prod.ext ?_ ?_⟩
    · simp [hpx,hqx]
    · exact (div_mul_cancel₀ _ hpy).symm
  · refine ⟨q.1/p.1,Prod.ext (div_mul_cancel₀ _ hpx).symm ?_⟩
    apply mul_left_cancel₀ hpx
    field_simp [hpx]
    linear_combination hdet
end Diameter100.CircleDistances
namespace Diameter100.CircleDistances
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def circlePinConstant (p q : XY) : ℝ := (radiusSquared p-radiusSquared q)/2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def circlePinRelation (p q : XY) (z : XY × XY) : Prop :=
  dot z.1 p-dot z.2 q = circlePinConstant p q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def rowDet (p q : XY) : ℝ := p.1*q.2-p.2*q.1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pin_constant_scaled (p q : XY) (t : ℝ) :
    circlePinConstant (t*p.1,t*p.2) (t*q.1,t*q.2) = t^2*circlePinConstant p q := by
  simp only [circlePinConstant,radiusSquared]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem circle_pins_dependent_rows_le_four
    (T : Finset (XY × XY)) (p q p' q' : XY)
    (hp : p ≠ (0,0)) (hp' : p' ≠ (0,0)) (hk : circlePinConstant p q ≠ 0)
    (hne : (p,q) ≠ (p',q')) (hd : rowDet p p' = 0)
    (hT : ∀ z ∈ T, radiusSquared z.1 = 1 ∧ radiusSquared z.2 = 1 ∧
      circlePinRelation p q z ∧ circlePinRelation p' q' z) : T.card ≤ 4 := by
  obtain ⟨t,ht⟩ := planar_rows_proportional p p' hp hd
  let w : XY := (q'.1-t*q.1,q'.2-t*q.2)
  have hwEq (z : XY × XY) (hz : z ∈ T) :
      dot z.2 w = t*circlePinConstant p q-circlePinConstant p' q' := by
    have h₁ := (hT z hz).2.2.1
    have h₂ := (hT z hz).2.2.2
    rw [ht] at h₂
    simp only [circlePinRelation,dot] at h₁ h₂
    simp only [w,dot]
    rw [ht]
    linear_combination t*h₁-h₂
  by_cases hw : w = (0,0)
  · rcases T.eq_empty_or_nonempty with he | ⟨z,hz⟩
    · simp [he]
    have hq' : q' = (t*q.1,t*q.2) := by
      have h₁ : q'.1-t*q.1 = 0 := congrArg Prod.fst hw
      have h₂ : q'.2-t*q.2 = 0 := congrArg Prod.snd hw
      exact Prod.ext (sub_eq_zero.mp h₁) (sub_eq_zero.mp h₂)
    have hratio := hwEq z hz
    rw [hw,ht,hq',pin_constant_scaled] at hratio
    simp only [dot,mul_zero,add_zero] at hratio
    have ht₂ : t^2-t = 0 := by
      have he : (t^2-t)*circlePinConstant p q = 0 := by linear_combination hratio
      exact (mul_eq_zero.mp he).resolve_right hk
    have ht₀ : t ≠ 0 := by
      intro he
      exact hp' (by simp [ht,he])
    have ht₁ : t = 1 := by
      have he : t*(t-1) = 0 := by linear_combination ht₂
      exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left ht₀)
    have he : (p,q) = (p',q') := by
      rw [ht,hq',ht₁]
      simp
    exact False.elim (hne he)
  · exact circle_pairs_with_fixed_projection_card_le_four T p w hp hw
      (t*circlePinConstant p q-circlePinConstant p' q') (fun y => dot y q+circlePinConstant p q)
      (fun z hz => ⟨(hT z hz).1,(hT z hz).2.1⟩)
      (fun z hz => ⟨hwEq z hz,by
        have h := (hT z hz).2.2.1
        unfold circlePinRelation at h
        linarith only [h]⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem affine_graph_of_planar_projection_matches (p q p' q' : XY) (k k' : ℝ)
    (hA : rowDet p p' ≠ 0) (hB : rowDet q q' ≠ 0) :
    ∃ a b c d u v : ℝ, a*d-b*c ≠ 0 ∧ q.1*u+q.2*v = -k ∧
      ∀ x y : XY, dot x p-dot y q = k → dot x p'-dot y q' = k' →
        y = (a*x.1+b*x.2+u,c*x.1+d*x.2+v) := by
  let D := rowDet q q'
  let a := (q'.2*p.1-q.2*p'.1)/D
  let b := (q'.2*p.2-q.2*p'.2)/D
  let c := (q.1*p'.1-q'.1*p.1)/D
  let d := (q.1*p'.2-q'.1*p.2)/D
  let u := (q.2*k'-q'.2*k)/D
  let v := (q'.1*k-q.1*k')/D
  have hD : D ≠ 0 := hB
  have hy (x y : XY) (h₁ : dot x p-dot y q = k) (h₂ : dot x p'-dot y q' = k') :
      y = (a*x.1+b*x.2+u,c*x.1+d*x.2+v) := by
    apply Prod.ext
    · calc
        y.1 = (q'.2*(dot x p-k)-q.2*(dot x p'-k'))/D := by
          apply (eq_div_iff hD).mpr
          simp only [D,rowDet,dot] at h₁ h₂ ⊢
          linear_combination q.2*h₂-q'.2*h₁
        _ = a*x.1+b*x.2+u := by dsimp only [a,b,u,dot]; ring
    · calc
        y.2 = (q.1*(dot x p'-k')-q'.1*(dot x p-k))/D := by
          apply (eq_div_iff hD).mpr
          simp only [D,rowDet,dot] at h₁ h₂ ⊢
          linear_combination q'.1*h₁-q.1*h₂
        _ = c*x.1+d*x.2+v := by dsimp only [c,d,v,dot]; ring
  have hdet : a*d-b*c ≠ 0 := by
    have h : (a*d-b*c)*D^2 = rowDet p p'*D := by
      dsimp only [a,b,c,d]
      field_simp [hD]
      dsimp [D,rowDet]
      ring
    intro he
    rw [he,zero_mul] at h
    exact (mul_ne_zero hA hD) h.symm
  refine ⟨a,b,c,d,u,v,hdet,?_,hy⟩
  dsimp only [u,v]
  field_simp [hD]
  dsimp [D,rowDet]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem circle_pins_independent_rows_le_four
    (T : Finset (XY × XY)) (p q p' q' : XY)
    (hk : circlePinConstant p q ≠ 0) (hA : rowDet p p' ≠ 0) (hB : rowDet q q' ≠ 0)
    (hT : ∀ z ∈ T, radiusSquared z.1 = 1 ∧ radiusSquared z.2 = 1 ∧
      circlePinRelation p q z ∧ circlePinRelation p' q' z) : T.card ≤ 4 := by
  classical
  obtain ⟨a,b,c,d,u,v,hdet,he,hgraph⟩ := affine_graph_of_planar_projection_matches p q p' q'
    (circlePinConstant p q) (circlePinConstant p' q') hA hB
  have hy (z : XY × XY) (hz : z ∈ T) :
      z.2 = (a*z.1.1+b*z.1.2+u,c*z.1.1+d*z.1.2+v) :=
    hgraph z.1 z.2 (hT z hz).2.2.1 (hT z hz).2.2.2
  have htrans : (u,v) ≠ (0,0) := by
    intro hz
    have hu : u = 0 := congrArg Prod.fst hz
    have hv : v = 0 := congrArg Prod.snd hz
    rw [hu,hv,mul_zero,mul_zero,zero_add] at he
    exact hk (neg_eq_zero.mp he.symm)
  have hcard : (T.image Prod.fst).card = T.card := Finset.card_image_of_injOn (by
    intro x hx y hy' h
    exact Prod.ext h ((hy x hx).trans (by rw [h,← hy y hy'])))
  rw [← hcard]
  apply circle_affine_intersections_le_four _ a b c d u v hdet htrans
  intro x hx
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
  exact ⟨(hT z hz).1,(hy z hz) ▸ (hT z hz).2.1⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem circle_pin_intersections_le_four
    (T : Finset (XY × XY)) (p q p' q' : XY)
    (hp : p ≠ (0,0)) (hq : q ≠ (0,0)) (hp' : p' ≠ (0,0)) (hq' : q' ≠ (0,0))
    (hk : circlePinConstant p q ≠ 0) (hne : (p,q) ≠ (p',q'))
    (hT : ∀ z ∈ T, radiusSquared z.1 = 1 ∧ radiusSquared z.2 = 1 ∧
      circlePinRelation p q z ∧ circlePinRelation p' q' z) : T.card ≤ 4 := by
  classical
  by_cases hA : rowDet p p' = 0
  · exact circle_pins_dependent_rows_le_four T p q p' q' hp hp' hk hne hA hT
  by_cases hB : rowDet q q' = 0
  · have hswap : Function.Injective (Prod.swap : XY × XY → XY × XY) := by
      intro x y h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    rw [← Finset.card_image_of_injective T hswap]
    apply circle_pins_dependent_rows_le_four (T.image Prod.swap) q p q' p' hq hq'
      (fun h => hk (by unfold circlePinConstant at h ⊢; linarith only [h]))
      (fun h => hne (hswap h)) hB
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨h₁,h₂,e₁,e₂⟩ := hT x hx
    refine ⟨h₂,h₁,?_,?_⟩
    · simp only [circlePinRelation,circlePinConstant,Prod.swap] at e₁ ⊢
      linarith only [e₁]
    · simp only [circlePinRelation,circlePinConstant,Prod.swap] at e₂ ⊢
      linarith only [e₂]
  · exact circle_pins_independent_rows_le_four T p q p' q' hk hA hB hT
end Diameter100.CircleDistances
namespace Diameter100.CircleDistances
open Diameter100.AlgebraicGeometry
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def circleChart (t : ℝ) : XY :=
  ((1-t^2)/(1+t^2),2*t/(1+t^2))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem circleChart_unit (t : ℝ) : radiusSquared (circleChart t) = 1 := by
  have hn : 1+t^2 ≠ 0 := by positivity
  dsimp [radiusSquared,circleChart]
  field_simp [hn]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem circleChart_leftInverse (t : ℝ) : (circleChart t).2/(1+(circleChart t).1) = t := by
  have hn : 1+t^2 ≠ 0 := by positivity
  have h : 1+(1-t^2)/(1+t^2) = 2/(1+t^2) := by field_simp [hn]; ring
  change (2*t/(1+t^2))/(1+(1-t^2)/(1+t^2)) = t
  rw [h]
  field_simp [hn]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem circleChart_injective : Function.Injective circleChart := by
  intro t u h
  exact (circleChart_leftInverse t).symm.trans
    ((congrArg (fun p : XY => p.2/(1+p.1)) h).trans (circleChart_leftInverse u))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem circleChart_of_unit (p : XY) (hp : radiusSquared p = 1)
    (hne : p ≠ (-1,0)) : circleChart (p.2/(1+p.1)) = p := by
  have hden : 1+p.1 ≠ 0 := by
    intro he
    have hx : p.1 = -1 := by linarith only [he]
    have hy : p.2 = 0 := by
      norm_num [radiusSquared,hx] at hp
      exact hp
    exact hne (Prod.ext hx hy)
  let t := p.2/(1+p.1)
  have hn : 1+t^2 ≠ 0 := by positivity
  apply Prod.ext
  · change (1-t^2)/(1+t^2) = p.1
    apply (div_eq_iff hn).mpr
    dsimp only [t]
    field_simp [hden]
    unfold radiusSquared at hp
    linear_combination -(1+p.1)*hp
  · change 2*t/(1+t^2) = p.2
    apply (div_eq_iff hn).mpr
    dsimp only [t]
    field_simp [hden]
    unfold radiusSquared at hp
    linear_combination -p.2*hp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def circleChartDenom : Polynomial ℝ :=
  1+Polynomial.X^2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def circleChartNumer (p : XY) : Polynomial ℝ :=
  Polynomial.C (1+radiusSquared p-2*p.1)+Polynomial.C (-4*p.2)*Polynomial.X+
    Polynomial.C (1+radiusSquared p+2*p.1)*Polynomial.X^2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def circleChartDistance (p : XY) (t : ℝ) : ℝ :=
  1+radiusSquared p-2*dot (circleChart t) p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem circleChartDistance_eq (p : XY) (t : ℝ) :
    circleChartDistance p t =
      ((circleChart t).1-p.1)^2+((circleChart t).2-p.2)^2 := by
  have h := circleChart_unit t
  unfold radiusSquared at h
  unfold circleChartDistance dot radiusSquared
  linear_combination -h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem circleChartDistance_rational (p : XY) (t : ℝ) :
    circleChartDistance p t = (circleChartNumer p).eval t/circleChartDenom.eval t := by
  have hn : 1+t^2 ≠ 0 := by positivity
  simp only [circleChartDistance,circleChart,dot,circleChartNumer,circleChartDenom,
    Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_one]
  field_simp [hn]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem circleChartDerivative_form (p : XY) :
    (circleChartNumer p).derivative*circleChartDenom-
        circleChartNumer p*circleChartDenom.derivative =
      Polynomial.C (-4*p.2)+Polynomial.C (8*p.1)*Polynomial.X+
        Polynomial.C (4*p.2)*Polynomial.X^2 := by
  have hC (n : ℕ) : Polynomial.C (n:ℝ) = (n:Polynomial ℝ) := map_natCast Polynomial.C n
  simp [circleChartNumer,circleChartDenom,Polynomial.derivative_add,Polynomial.derivative_mul,
    Polynomial.derivative_pow,show Polynomial.C (2:ℝ) = (2:Polynomial ℝ) from hC 2,
    show Polynomial.C (4:ℝ) = (4:Polynomial ℝ) from hC 4,
    show Polynomial.C (8:ℝ) = (8:Polynomial ℝ) from hC 8]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem circleChartDistance_monotone_cover (p : XY) (hp : p ≠ (0,0)) :
    ∃ R : Finset ℝ, R.card ≤ 4 ∧
      ∃ U : Fin (R.card+1) ⊕ R → Set ℝ,
        (∀ x, ∃ i, x ∈ U i) ∧ ∀ i,
          StrictMonoOn (circleChartDistance p) (U i) ∨ StrictAntiOn (circleChartDistance p) (U i) := by
  have hQ : circleChartDenom ≠ 0 := by
    intro he
    have h := congrArg (Polynomial.eval (0:ℝ)) he
    norm_num [circleChartDenom] at h
  have hH : (circleChartNumer p).derivative*circleChartDenom-
      circleChartNumer p*circleChartDenom.derivative ≠ 0 := by
    rw [circleChartDerivative_form]
    intro he
    have h₀ := congrArg (fun P : Polynomial ℝ => P.coeff 0) he
    have h₁ := congrArg (fun P : Polynomial ℝ => P.coeff 1) he
    norm_num [Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow] at h₀ h₁
    simp [h₀] at h₁
    exact hp (Prod.ext (by linarith only [h₁]) (by linarith only [h₀]))
  have hQd : circleChartDenom.natDegree ≤ 2 := by
    unfold circleChartDenom
    exact (Polynomial.natDegree_add_le ..).trans (max_le (by simp) (by simp))
  have hHd : ((circleChartNumer p).derivative*circleChartDenom-
      circleChartNumer p*circleChartDenom.derivative).natDegree ≤ 2 := by
    rw [circleChartDerivative_form]
    have h₁ : (Polynomial.C (8*p.1)*Polynomial.X).natDegree ≤ 2 :=
      (Polynomial.natDegree_mul_le ..).trans (by
        simpa only [Polynomial.natDegree_C,Polynomial.natDegree_X,zero_add] using
          (by decide : (1:ℕ) ≤ 2))
    have h₂ : (Polynomial.C (4*p.2)*Polynomial.X^2).natDegree ≤ 2 :=
      (Polynomial.natDegree_mul_le ..).trans (by simp only [Polynomial.natDegree_C,
        Polynomial.natDegree_X_pow,zero_add,le_refl])
    exact (Polynomial.natDegree_add_le ..).trans (max_le
      ((Polynomial.natDegree_add_le ..).trans
        (max_le (by simp only [Polynomial.natDegree_C,Nat.zero_le]) h₁)) h₂)
  obtain ⟨R,hR,U,hcov,hmono⟩ := rational_distance_monotone_cover _ _ hQ hH
  refine ⟨R,by omega,U,hcov,?_⟩
  rw [show circleChartDistance p = _ from funext (circleChartDistance_rational p)]
  exact hmono
end Diameter100.CircleDistances
namespace Diameter100.AlgebraicGeometry
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def productValueMatches {α β γ : Type*}
    (X : Finset α) (A : Finset β) (v : α → β → γ) : Finset ((α × α) × (β × β)) :=
  ((X ×ˢ X) ×ˢ (A ×ˢ A)).filter fun p => v p.1.1 p.2.1 = v p.1.2 p.2.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem product_value_energy_lower {α β γ : Type*} (X : Finset α) (A : Finset β)
    (v : α → β → γ) (D : Finset γ) (hD : ∀ x ∈ X, ∀ a ∈ A, v x a ∈ D) :
    (X.card*A.card)^2 ≤ D.card*(productValueMatches X A v).card := by
  classical
  let W := X ×ˢ A
  let f (p : α × β) := v p.1 p.2
  let E := (W ×ˢ W).filter fun p => f p.1 = f p.2
  have hsubset : W.image f ⊆ D := by
    intro d hd
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hx,ha⟩ := Finset.mem_product.mp hp
    exact hD p.1 hx p.2 ha
  let e := Equiv.prodProdProdComm α β α β
  have he : E.map e.toEmbedding = productValueMatches X A v := by
    ext z
    simp only [E,W,productValueMatches,Finset.mem_map,Finset.mem_filter,Finset.mem_product]
    constructor
    · rintro ⟨p,⟨⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩,h⟩,rfl⟩
      exact ⟨⟨⟨h₁,h₃⟩,⟨h₂,h₄⟩⟩,h⟩
    · rintro ⟨⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩,h⟩
      exact ⟨((z.1.1,z.2.1),(z.1.2,z.2.2)),⟨⟨⟨h₁,h₃⟩,⟨h₂,h₄⟩⟩,h⟩,rfl⟩
  have hE : E.card = (productValueMatches X A v).card :=
    (Finset.card_map _).symm.trans (congrArg Finset.card he)
  have h := square_card_le_image_mul_equal_pairs W f
  change W.card^2 ≤ (W.image f).card*E.card at h
  rw [hE] at h
  simpa only [W,Finset.card_product] using
    h.trans (Nat.mul_le_mul_right _ (Finset.card_le_card hsubset))
end Diameter100.AlgebraicGeometry

