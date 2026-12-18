import Conjectures.Erdos.P269.Part47
noncomputable section
/- Inlined local module DependentTripleFocalParameters. -/
section



/-! Choose the four actual returns at a single sufficiently large convergent. -/

namespace Erdos269Proof.DependentTriple

open Filter
open scoped Topology

theorem eventually_joint_focal_returns (p : Fin 3 → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    {a b D : ℤ} (hD : 0 < D)
    (hrel : (a : ℝ)/Real.log (p 0) + (b : ℝ)/Real.log (p 1) + (D : ℝ)/Real.log (p 2) = 0)
    {c J β : ℝ} {κ : ℕ} (htype : RotationFiniteType (Real.log (p 0)/Real.log (p 1)) κ c)
    (hJ : 0 < J) (hβ : 0 < β) (hβ' : β < 1/20) :
    let l := fun i : Fin 3 => Real.log (p i)
    ∃ K U C A E : ℝ, 0 < K ∧ 0 < U ∧ 0 < C ∧ 0 < A ∧
      ∀ᶠ N : ℝ in atTop, ∀ s : ConvergentScale (l 0/l 1), (s.denominator : ℝ) = N →
      ∃ u g e d B Q : Fin 3 → ℤ, ∃ ε : ℤ, ∃ w : ℝ,
        |ε| = 1 ∧ 0 < w ∧ w < 4*l 1*(D : ℝ) ∧ A*(Real.log N)^(-E) ≤ w ∧ w ≤ C*(Real.log N)^(-J) ∧
        (∀ i, u i < 0 ∧ |(u i : ℝ)| ≤ U*(Real.log N)^(2*J)) ∧
        (∀ i, |(u i : ℝ)*l i| ≤ K*N ∧ |(g i : ℝ)*l i| ≤ K*N ∧ |(e i : ℝ)*l i| ≤ K*N ∧ |(d i : ℝ)*l i| ≤ K*N) ∧
        (∀ f ∈ ([u,g,e,d] : List (Fin 3 → ℤ)), a*f 0 + b*f 1 + D*f 2 = 0) ∧
        (∀ i, |(u i : ℝ)*l i-(u 0 : ℝ)*l 0| ≤ C*(Real.log N)^(-J) ∧
          |(g i : ℝ)*l i-(g 0 : ℝ)*l 0| ≤ C*(Real.log N)^(-J)) ∧
        (ε : ℝ)*((u 0 : ℝ)*l 0-(u 1 : ℝ)*l 1) ≤ -w ∧ (ε : ℝ)*((g 0 : ℝ)*l 0-(g 1 : ℝ)*l 1) ≤ -w ∧
        l 0*N^(1-10*β) ≤ (d 0 : ℝ)*l 0 ∧ ((D : ℝ)^2*l 0)*N = (e 0 : ℝ)*l 0 ∧
        (∀ i, |(d i : ℝ)*l i| ≤ K*N^(1-β) ∧ |(d i : ℝ)*l i-(d 0 : ℝ)*l 0| ≤ K*N^(-β)) ∧
        (∀ i j, |(e i : ℝ)*l i-(e j : ℝ)*l j| ≤ K*N^(-1 : ℝ)) ∧
        |(e 0 : ℝ)*l 0-(e 1 : ℝ)*l 1| + |(d 0 : ℝ)*l 0-(d 1 : ℝ)*l 1| < w/4 ∧
        (∀ i, |(B i : ℝ)| ≤ K*N^(1-β) ∧ |(Q i : ℝ)| ≤ K*N^(1-β) ∧
          |(B i : ℝ)*l (i+1)+(Q i : ℝ)*l (i+2)-(d i : ℝ)*l i| ≤ K*N^(-1-β)) := by
  intro l
  have hl (i : Fin 3) : 0 < l i := Real.log_pos (by exact_mod_cast (hp i).one_lt)
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  let L := ∑ i : Fin 3, l i
  have hL : 0 < L := Finset.sum_pos (fun i _ => hl i) ⟨0, Finset.mem_univ _⟩
  have hmax (i : Fin 3) : l i ≤ L := Finset.single_le_sum (fun j _ => (hl j).le) (Finset.mem_univ i)
  obtain ⟨R, hR, hrep⟩ := eventually_prime_represented_return p hp hinj hD.ne' hrel hβ hβ'
  obtain ⟨S, hS, hgroup⟩ := grouped_convergent_return l hl hD.ne' hrel
  obtain ⟨U,G,A,C,E,hU,hG,hA,hC,haux⟩ := eventually_oriented_auxiliary_returns l hl hrel htype hJ
  let K := R + 2*S + (D : ℝ)^2*l 0 + G*L + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hKR : R ≤ K := by dsimp [K]; linarith only [hS, mul_nonneg (sq_nonneg (D : ℝ)) (hl 0).le, mul_nonneg hG.le hL.le]
  have hKS : 2*S ≤ K := by dsimp [K]; linarith only [hR, mul_nonneg (sq_nonneg (D : ℝ)) (hl 0).le, mul_nonneg hG.le hL.le]
  have hKT : S + (D : ℝ)^2*l 0 ≤ K := by dsimp [K]; linarith only [hR,hS,mul_nonneg hG.le hL.le]
  have hKG : G*L ≤ K := by dsimp [K]; linarith only [hR,hS,mul_nonneg (sq_nonneg (D : ℝ)) (hl 0).le]
  have hK₁ : 1 ≤ K := by dsimp [K]; linarith only [hR,hS,mul_nonneg (sq_nonneg (D : ℝ)) (hl 0).le,mul_nonneg hG.le hL.le]
  refine ⟨K,U,C,A,E,hK,hU,hC,hA,?_⟩
  have hvanishR : Tendsto (fun N : ℝ => R*N^(-β)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_rpow_neg_atTop hβ)
  have hrelR := eventually_small_return_obeys_relation (hl 0).ne' (hl 1).ne' (hl 2).ne' hrel hvanishR
  have hsmall := eventually_power_gap_lt_log_gap (A := S+R) (C := A/4) (K := E) (by positivity) (by positivity) hβ
  have hUtime := eventually_polylog_deletion_lt_population (A := U*L) (C := 1) (ν := 1) (p := 2*J) (q := 0)
    (by positivity) (by norm_num) (by norm_num)
  have hwidth := Real.tendsto_log_atTop.eventually (eventually_const_mul_rpow_lt (A := C) (B := 4*l 1*(D : ℝ))
    (show -J < 0 by linarith only [hJ]) (mul_pos (mul_pos (by norm_num) (hl 1)) hDR))
  filter_upwards [hrep,haux,hrelR,hsmall,hUtime,hwidth,eventually_ge_atTop (1 : ℝ)] with N hrep haux hrelR hsmall hUtime hwidth hN
  intro s hs
  obtain ⟨d,B,Q,hd₀,hdCap,hdSpread,hdCoef,hdRes⟩ := hrep s hs
  obtain ⟨e,heRel,he₀,heSpread⟩ := hgroup s
  obtain ⟨u,g,ε,w,hε,hw,hwLower,hwUpper,huHeight,huRel,hgRel,huSpread,hgSpread,huSign,hgSign⟩ := haux s hs
  have hwcap : w < 4*l 1*(D : ℝ) := hwUpper.trans_lt (by simpa only [Real.rpow_zero,mul_one] using hwidth)
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  have hRrel : a*d 0 + b*d 1 + D*d 2 = 0 := hrelR _ _ _ (hdSpread 1) (hdSpread 2)
  have hUcap : U*L*(Real.log N)^(2*J) ≤ N := by
    simpa only [sub_self,Real.rpow_zero,mul_one,one_mul,div_one] using hUtime.le
  have hpower : N^(1-β) ≤ N := calc
    _ ≤ N^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN (by linarith only [hβ])
    _ = _ := Real.rpow_one N
  have heSpread' (i : Fin 3) : |(e i : ℝ)*l i - (e 0 : ℝ)*l 0| ≤ S*N^(-1 : ℝ) := by
    simpa only [hs,Real.rpow_neg_one,div_eq_mul_inv] using heSpread i
  have heCap (i : Fin 3) : |(e i : ℝ)*l i| ≤ (S + (D : ℝ)^2*l 0)*N := by
    have htri := abs_sub_le ((e i : ℝ)*l i) ((e 0 : ℝ)*l 0) 0
    simp only [sub_zero] at htri
    have href : |(e 0 : ℝ)*l 0| = ((D : ℝ)^2*l 0)*N := by
      rw [he₀,hs,abs_of_nonneg (by positivity)]
    have hone : N^(-1 : ℝ) ≤ N := calc
      _ ≤ N^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
      _ = _ := Real.rpow_one N
    linarith only [htri,(heSpread' i).trans (mul_le_mul_of_nonneg_left hone hS.le),href]
  have hePair (i j : Fin 3) : |(e i : ℝ)*l i - (e j : ℝ)*l j| ≤ K*N^(-1 : ℝ) := by
    have htri := abs_sub_le ((e i : ℝ)*l i) ((e 0 : ℝ)*l 0) ((e j : ℝ)*l j)
    rw [abs_sub_comm ((e 0 : ℝ)*l 0) ((e j : ℝ)*l j)] at htri
    have hh := mul_le_mul_of_nonneg_right hKS (Real.rpow_nonneg hN₀.le (-1 : ℝ))
    linarith only [htri,heSpread' i,heSpread' j,hh]
  have hTsmall : N^(-1 : ℝ) ≤ N^(-β) := Real.rpow_le_rpow_of_exponent_le hN (by linarith only [hβ'])
  have hET : |(e 0 : ℝ)*l 0-(e 1 : ℝ)*l 1| + |(d 0 : ℝ)*l 0-(d 1 : ℝ)*l 1| < w/4 := by
    rw [abs_sub_comm ((e 0 : ℝ)*l 0),abs_sub_comm ((d 0 : ℝ)*l 0)]
    have h₁ := (heSpread' 1).trans (mul_le_mul_of_nonneg_left hTsmall hS.le)
    have h₂ := hdSpread 1
    linarith only [h₁,h₂,hsmall,hwLower]
  refine ⟨u,g,e,d,B,Q,ε,w,hε,hw,hwcap,hwLower,hwUpper,fun i => ⟨(huHeight i).1,(huHeight i).2.1⟩,
    ?_, ?_, fun i => ⟨huSpread i,hgSpread i⟩,huSign,hgSign,hd₀,?_,?_,hePair,hET,?_⟩
  · intro i
    rw [abs_mul,abs_of_pos (hl i),abs_mul,abs_of_pos (hl i)]
    have huc : |(u i : ℝ)| * l i ≤ U*(Real.log N)^(2*J)*L :=
      mul_le_mul (huHeight i).2.1 (hmax i) (hl i).le
        (mul_nonneg hU.le (Real.rpow_nonneg (Real.log_nonneg hN) _))
    have hgc : |(g i : ℝ)| * l i ≤ G*N*L :=
      mul_le_mul (huHeight i).2.2 (hmax i) (hl i).le (by positivity)
    exact ⟨by linarith only [huc,hUcap,mul_le_mul_of_nonneg_right hK₁ hN₀.le],
      by linarith only [hgc,mul_le_mul_of_nonneg_right hKG hN₀.le],
      (heCap i).trans (mul_le_mul_of_nonneg_right hKT hN₀.le),
      (hdCap i).trans ((mul_le_mul_of_nonneg_left hpower hR.le).trans (mul_le_mul_of_nonneg_right hKR hN₀.le))⟩
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact huRel
    · exact hgRel
    · exact heRel
    · exact hRrel
  · rw [hs] at he₀
    exact he₀.symm
  · intro i
    exact ⟨(hdCap i).trans (mul_le_mul_of_nonneg_right hKR (by positivity)),
      (hdSpread i).trans (mul_le_mul_of_nonneg_right hKR (by positivity))⟩
  · intro i
    have h₁ := mul_le_mul_of_nonneg_right hKR (Real.rpow_nonneg hN₀.le (1-β))
    have h₂ := mul_le_mul_of_nonneg_right hKR (Real.rpow_nonneg hN₀.le (-1-β))
    refine ⟨(hdCoef i).1.trans h₁,(hdCoef i).2.trans h₁,?_⟩
    have h := (hdRes i).trans h₂
    have heq : (B i : ℝ)*l (i+1)+(Q i : ℝ)*l (i+2)-(d i : ℝ)*l i =
        -((d i : ℝ)*l i-(B i : ℝ)*l (i+1)-(Q i : ℝ)*l (i+2)) := by ring
    rwa [heq,abs_neg]

end Erdos269Proof.DependentTriple

end

/- Inlined local module DependentTripleFocalRelation. -/
section


/-! The isolated-pair modulus and the all-unit order are exhaustive after relabeling. -/

namespace Erdos269Proof.DependentTriple

theorem exists_focal_reciprocal_relation (l : Fin 3 → ℝ) (hl : ∀ i, 0 < l i)
    {a b c : ℤ} (hnz : a * b * c ≠ 0)
    (h : (a : ℝ) / l 0 + (b : ℝ) / l 1 + (c : ℝ) / l 2 = 0) :
    ∃ π : Equiv.Perm (Fin 3),
      (∃ x y D : ℤ, 2 ≤ D ∧ Int.gcd (Int.gcd x y : ℤ) D = 1 ∧ x * y * D ≠ 0 ∧
        (x : ℝ) / l (π 0) + (y : ℝ) / l (π 1) + (D : ℝ) / l (π 2) = 0) ∨
      1 / l (π 0) + 1 / l (π 1) = 1 / l (π 2) := by
  classical
  obtain ⟨x, y, z, hg, hxyz, hrel⟩ := reciprocal_relation_primitive hnz h
  have habs (t : ℤ) (ht : t ≠ 0) : |t| = 1 ∨ 2 ≤ |t| := by
    have hpos := abs_pos.mpr ht
    omega
  have hlarge (π : Equiv.Perm (Fin 3)) (u v w : ℤ)
      (hg : Int.gcd (Int.gcd u v : ℤ) w = 1) (hnz : u * v * w ≠ 0) (hw : 2 ≤ |w|)
      (hrel : (u : ℝ) / l (π 0) + (v : ℝ) / l (π 1) + (w : ℝ) / l (π 2) = 0) :
      ∃ x y D : ℤ, 2 ≤ D ∧ Int.gcd (Int.gcd x y : ℤ) D = 1 ∧ x * y * D ≠ 0 ∧
        (x : ℝ) / l (π 0) + (y : ℝ) / l (π 1) + (D : ℝ) / l (π 2) = 0 := by
    rcases le_or_gt 0 w with hw' | hw'
    · exact ⟨u, v, w, by simpa only [abs_of_nonneg hw'] using hw, hg, hnz, hrel⟩
    · refine ⟨-u, -v, -w, by simpa only [abs_of_neg hw'] using hw, ?_, ?_, ?_⟩
      · simpa only [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_neg, Int.natAbs_natCast] using hg
      · simpa only [neg_mul, mul_neg, neg_neg, neg_ne_zero] using hnz
      · simp only [Int.cast_neg, neg_div]
        linarith only [hrel]
  obtain hx | hx := habs x (fun hx => hxyz (by simp [hx]))
  · obtain hy | hy := habs y (fun hy => hxyz (by simp [hy]))
    · obtain hz | hz := habs z (fun hz => hxyz (by simp [hz]))
      · obtain hs | hs | hs := all_unit_reciprocal_relation (hl 0) (hl 1) (hl 2) hx hy hz hrel
        · refine ⟨Equiv.swap 0 2, Or.inr ?_⟩
          have h₀ : Equiv.swap (0 : Fin 3) 2 0 = 2 := by decide
          have h₁ : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
          have h₂ : Equiv.swap (0 : Fin 3) 2 2 = 0 := by decide
          rw [h₀, h₁, h₂]
          linarith only [hs]
        · refine ⟨Equiv.swap 1 2, Or.inr ?_⟩
          have h₀ : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
          have h₁ : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
          have h₂ : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
          rw [h₀, h₁, h₂]
          linarith only [hs]
        · exact ⟨Equiv.refl _, Or.inr hs.symm⟩
      · exact ⟨Equiv.refl _, Or.inl (hlarge (Equiv.refl _) x y z hg hxyz hz hrel)⟩
    · let π := Equiv.swap (1 : Fin 3) 2
      have h₀ : π 0 = 0 := by decide
      have h₁ : π 1 = 2 := by decide
      have h₂ : π 2 = 1 := by decide
      refine ⟨π, Or.inl (hlarge π x z y ?_ ?_ hy ?_)⟩
      · simp only [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast] at hg ⊢
        simpa only [Nat.gcd_assoc, Nat.gcd_left_comm, Nat.gcd_comm] using hg
      · simpa only [mul_right_comm x] using hxyz
      · rw [h₀, h₁, h₂, add_right_comm]
        exact hrel
  · let π := Equiv.swap (0 : Fin 3) 2
    have h₀ : π 0 = 2 := by decide
    have h₁ : π 1 = 1 := by decide
    have h₂ : π 2 = 0 := by decide
    refine ⟨π, Or.inl (hlarge π z y x ?_ ?_ hx ?_)⟩
    · simp only [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast] at hg ⊢
      simpa only [Nat.gcd_assoc, Nat.gcd_left_comm, Nat.gcd_comm] using hg
    · simpa only [mul_assoc, mul_left_comm, mul_comm] using hxyz
    · rw [h₀, h₁, h₂]
      linarith only [hrel]

end Erdos269Proof.DependentTriple

end

/- Inlined local module DependentTripleFocalRows. -/
section



/-! Move between the three analytic coordinates and the actual prime-clock labels. -/

namespace Erdos269Proof.DependentTriple

theorem primeLogSeparation_reindex {ι J : Type*} [Fintype ι] [Fintype J] {p : ι → ℕ} {c κ : ℝ}
    (hsep : PrimeLogSeparation p c κ) (e : J ≃ ι) : PrimeLogSeparation (fun i => p (e i)) c κ := by
  intro H hH z hbound hz
  let v := fun i : ι => z (e.symm i)
  have hv : ∃ i, v i ≠ 0 := by
    obtain ⟨j, hj⟩ := hz
    exact ⟨e j, by simpa only [v, Equiv.symm_apply_apply] using hj⟩
  have heq : primeLogForm p v = primeLogForm (fun i => p (e i)) z := by
    unfold primeLogForm
    rw [← Equiv.sum_comp e]
    simp only [v, Equiv.symm_apply_apply]
  rw [← heq]
  exact hsep H hH v (fun i => hbound (e.symm i)) hv

theorem triple_row_cases {P : Finset ℕ} (e : Fin 3 ≃ P) (p : P) : p = e 0 ∨ p = e 1 ∨ p = e 2 := by
  obtain ⟨i, rfl⟩ := e.surjective p
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem triple_row_erase {P : Finset ℕ} (e : Fin 3 ≃ P) :
    P.erase (e 0 : ℕ) = {(e 1 : ℕ), (e 2 : ℕ)} := by
  have hne (i j : Fin 3) (hij : i ≠ j) : (e i : ℕ) ≠ (e j : ℕ) := by
    intro h
    exact hij (e.injective (Subtype.ext h))
  ext q
  constructor
  · intro h
    obtain ⟨hq, hP⟩ := Finset.mem_erase.mp h
    let p : P := ⟨q, hP⟩
    obtain h₀ | h₁ | h₂ := triple_row_cases e p
    · exact (hq (congrArg Subtype.val h₀)).elim
    · exact Finset.mem_insert.mpr (Or.inl (congrArg Subtype.val h₁))
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (congrArg Subtype.val h₂))
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl
    · exact Finset.mem_erase.mpr ⟨hne 1 0 (by decide), (e 1).property⟩
    · exact Finset.mem_erase.mpr ⟨hne 2 0 (by decide), (e 2).property⟩

end Erdos269Proof.DependentTriple

end

/- Inlined local module DependentTripleFocalOrientation. -/
section



/-! Reorienting a surviving clock comparison preserves the nonzero correction. -/

namespace Erdos269Proof.DependentTriple

theorem focal_pair_comparison {P : Finset ℕ} (p q : P) (base u g e d offset : P → ℤ)
    (forward : Bool) (hrows : ∀ j, offset j = 0 ↔ j = p ∨ j = q)
    (horder : ∀ i, let x := focalRowTime base u g e d i p
      let y := focalRowTime base u g e d i q
      if i.1 = false ∧ i.2.1 = false then (if forward then y < x else x < y)
      else (if forward then x < y else y < x))
    (hc : (rowClockShifts base u g e d p).groupedDifference (fun t => smoothLogCount P t) ≠
      (rowClockShifts base u g e d q).groupedDifference (fun t => smoothLogCount P t)) :
    FocalComparison base u g e d offset := by
  cases forward
  · exact .pair q p (fun j => (hrows j).trans or_comm) (by simpa using horder) hc.symm
  · exact .pair p q hrows (by simpa using horder) hc

theorem focal_triple_comparison {P : Finset ℕ} (p q r : P) (base u g e d offset : P → ℤ)
    (forward : Bool) (hrows : ∀ j, offset j = 0 ↔ j = p ∨ j = r ∨ j = q)
    {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1)
    (hmiddle : ∀ i, let t := focalRowTime base u g e d i
      t r = θ * t p + (1 - θ) * t q)
    (horder : ∀ i, let x := focalRowTime base u g e d i p
      let y := focalRowTime base u g e d i q
      if i.1 = false ∧ i.2.1 = false then (if forward then y < x else x < y)
      else (if forward then x < y else y < x))
    (hc : let f := fun t => (smoothLogCount P t : ℝ)
      let x := (rowClockShifts base u g e d p).groupedDifference f
      let y := (rowClockShifts base u g e d q).groupedDifference f
      let z := (rowClockShifts base u g e d r).groupedDifference f
      let pR := ((p : ℕ) : ℝ)
      let qR := ((q : ℕ) : ℝ)
      let rR := ((r : ℕ) : ℝ)
      (pR - 1) * (qR * rR - 1) * (x - z) - (qR - 1) * (pR * rR - 1) * (y - z) ≠ 0) :
    FocalComparison base u g e d offset := by
  have hleft (i : FourCopies) (h : focalRowTime base u g e d i p < focalRowTime base u g e d i q) :
      focalRowTime base u g e d i p < focalRowTime base u g e d i r ∧
      focalRowTime base u g e d i r < focalRowTime base u g e d i q := by
    rw [hmiddle]
    exact weighted_middle_between hθ hθ' h
  have hright (i : FourCopies) (h : focalRowTime base u g e d i q < focalRowTime base u g e d i p) :
      focalRowTime base u g e d i q < focalRowTime base u g e d i r ∧
      focalRowTime base u g e d i r < focalRowTime base u g e d i p := by
    have hh := weighted_middle_between (by linarith only [hθ'] : 0 < 1-θ)
      (by linarith only [hθ] : 1-θ < 1) h
    rw [hmiddle]
    have heq : θ * focalRowTime base u g e d i p + (1-θ) * focalRowTime base u g e d i q =
        (1-θ) * focalRowTime base u g e d i q + (1-(1-θ)) * focalRowTime base u g e d i p := by ring
    rw [heq]
    exact hh
  cases forward
  · refine .triple q p r (fun j => (hrows j).trans (by tauto)) ?_ ?_
    · intro i
      have hh := horder i
      by_cases hs : i.1 = false ∧ i.2.1 = false
      · simpa only [ite_eq_left hs] using hleft i (by simpa [hs] using hh)
      · simpa only [ite_eq_right hs] using hright i (by simpa [hs] using hh)
    · dsimp only at hc ⊢
      intro hz
      apply hc
      linear_combination -hz
  · refine .triple p q r hrows ?_ hc
    intro i
    have hh := horder i
    by_cases hs : i.1 = false ∧ i.2.1 = false
    · simpa only [ite_eq_left hs] using hright i (by simpa [hs] using hh)
    · simpa only [ite_eq_right hs] using hleft i (by simpa [hs] using hh)

end Erdos269Proof.DependentTriple

end

/- Inlined local module DependentTripleFocalWeights. -/
section


/-! The isolated swap and full reversal share one weighted cubic interface. -/

namespace Erdos269Proof.DependentTriple

def focalWeights (p q r : ℝ) (triple : Bool) : Fin 3 → ℝ :=
  let A := if triple then (p - 1)*(q*r - 1) else 1
  let B := if triple then (q - 1)*(p*r - 1) else 1
  ![A, -B, B-A]

theorem focalWeights_sum (p q r : ℝ) (triple : Bool) :
    focalWeights p q r triple 0 + focalWeights p q r triple 1 + focalWeights p q r triple 2 = 0 := by
  simp [focalWeights] <;> ring

theorem focalWeights_effective {p q r θ : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r) (triple : Bool)
    (hθ : triple = true → 0 < θ ∧ θ < 1) :
    focalWeights p q r triple 1 + (1-θ)*focalWeights p q r triple 2 ≠ 0 := by
  cases triple
  · norm_num [focalWeights]
  · have h := triple_reverse_effective_slope hp hq hr (hθ rfl).1 (hθ rfl).2
    have he : focalWeights p q r true 1 + (1-θ)*focalWeights p q r true 2 =
        -((p-1)*(q*r-1)*(1-θ) + (q-1)*(p*r-1)*θ) := by
      simp [focalWeights] <;> ring
    rw [he]
    exact neg_ne_zero.mpr h.ne'

theorem focal_pair_order_of_oriented_spreads {P : Finset ℕ} (p q : P) (base u g e d : P → ℤ)
    (forward : Bool) {w : ℝ} (hw : 0 < w)
    (hbase : let x := (base p : ℝ)*Real.log (p : ℕ)
      let y := (base q : ℝ)*Real.log (q : ℕ)
      w/4 ≤ (if forward then x-y else y-x) ∧ (if forward then x-y else y-x) ≤ w/2)
    (hu : let x := (u p : ℝ)*Real.log (p : ℕ)
      let y := (u q : ℝ)*Real.log (q : ℕ)
      (if forward then x-y else y-x) ≤ -w)
    (hg : let x := (g p : ℝ)*Real.log (p : ℕ)
      let y := (g q : ℝ)*Real.log (q : ℕ)
      (if forward then x-y else y-x) ≤ -w)
    (hsmall : |(e p : ℝ)*Real.log (p : ℕ) - (e q : ℝ)*Real.log (q : ℕ)| +
      |(d p : ℝ)*Real.log (p : ℕ) - (d q : ℝ)*Real.log (q : ℕ)| < w/4) :
    ∀ i, let x := focalRowTime base u g e d i p
      let y := focalRowTime base u g e d i q
      if i.1 = false ∧ i.2.1 = false then (if forward then y < x else x < y)
      else (if forward then x < y else y < x) := by
  intro i
  cases forward
  · have hsmall' : |(e q : ℝ)*Real.log (q : ℕ) - (e p : ℝ)*Real.log (p : ℕ)| +
        |(d q : ℝ)*Real.log (q : ℕ) - (d p : ℝ)*Real.log (p : ℕ)| < w/4 := by
      rwa [abs_sub_comm ((e q : ℝ)*Real.log (q : ℕ)), abs_sub_comm ((d q : ℝ)*Real.log (q : ℕ))]
    simpa only [focalRowTime, Bool.false_eq_true, ite_false] using
      copied_focal_target_order hw hbase.1 hbase.2 hu hg hsmall' i
  · simpa only [focalRowTime, ite_true] using copied_focal_target_order hw hbase.1 hbase.2 hu hg hsmall i

theorem focal_comparison_of_weighted_digits {P : Finset ℕ} (p q r : P) (base u g e d offset : P → ℤ)
    (forward triple : Bool)
    (hrows : ∀ j, offset j = 0 ↔ j = p ∨ j = q ∨ (triple = true ∧ j = r))
    (horder : ∀ i, let x := focalRowTime base u g e d i p
      let y := focalRowTime base u g e d i q
      if i.1 = false ∧ i.2.1 = false then (if forward then y < x else x < y)
      else (if forward then x < y else y < x))
    {θ : ℝ} (hθ : triple = true → 0 < θ ∧ θ < 1)
    (hmiddle : triple = true → ∀ i, let t := focalRowTime base u g e d i
      t r = θ * t p + (1 - θ) * t q)
    (hcorrection : let weights := focalWeights (p : ℕ) (q : ℕ) (r : ℕ) triple
      let corners : Fin 3 → P := ![p,q,r]
      (∑ i, weights i * (rowClockShifts base u g e d (corners i)).groupedDifference
        (fun t => smoothLogCount P t)) ≠ 0) :
    FocalComparison base u g e d offset := by
  cases triple
  · apply focal_pair_comparison p q base u g e d offset forward (by simpa using hrows) horder
    intro heq
    apply hcorrection
    simp [Fin.sum_univ_three, focalWeights, heq]
  · refine focal_triple_comparison p q r base u g e d offset forward ?_ (hθ rfl).1 (hθ rfl).2
      (hmiddle rfl) horder ?_
    · intro j
      simp [hrows, or_left_comm, or_assoc, or_comm]
    · dsimp only
      intro heq
      apply hcorrection
      simp [focalWeights, Fin.sum_univ_three] <;> linear_combination heq

end Erdos269Proof.DependentTriple

end

/- Inlined local module DependentTripleConic. -/
section









/-! Integer conic and reduction of a pair of its coordinates. -/

namespace Erdos269Proof.DependentTriple

def conic (a b c x y z : ℤ) : ℤ := a * y * z + b * x * z + c * x * y

theorem log_line_conic {a b c : ℤ} {l₁ l₂ l₃ : ℝ}
    (h₁ : l₁ ≠ 0) (h₂ : l₂ ≠ 0) (h₃ : l₃ ≠ 0)
    (h : (a : ℝ) / l₁ + (b : ℝ) / l₂ + (c : ℝ) / l₃ = 0) :
    (a : ℝ) * l₂ * l₃ + (b : ℝ) * l₁ * l₃ + (c : ℝ) * l₁ * l₂ = 0 := by
  field_simp at h
  linear_combination h

theorem conic_expansion {a b c : ℤ} {l₁ l₂ l₃ : ℝ} (h₂ : l₂ ≠ 0)
    (h : (a : ℝ) * l₂ * l₃ + (b : ℝ) * l₁ * l₃ + (c : ℝ) * l₁ * l₂ = 0)
    (x y z : ℤ) :
    (conic a b c x y z : ℝ) =
      ((x : ℝ) - l₁ / l₂ * y) * ((b : ℝ) * z + (c : ℝ) * y) +
      ((z : ℝ) - l₃ / l₂ * y) * (y * ((a : ℝ) + (b : ℝ) * (l₁ / l₂))) := by
  simp only [conic, Int.cast_add, Int.cast_mul]
  field_simp
  linear_combination (y : ℝ)^2 * h

theorem conic_zero_of_small_errors {a b c x y z : ℤ} {l₁ l₂ l₃ H ε : ℝ}
    (h₂ : l₂ ≠ 0)
    (h : (a : ℝ) * l₂ * l₃ + (b : ℝ) * l₁ * l₃ + (c : ℝ) * l₁ * l₂ = 0)
    (hy : |(y : ℝ)| ≤ H) (hz : |(z : ℝ)| ≤ H)
    (hxerr : |(x : ℝ) - l₁ / l₂ * y| ≤ ε)
    (hzerr : |(z : ℝ) - l₃ / l₂ * y| ≤ ε)
    (hsmall : ε * H * (|(b : ℝ)| + |(c : ℝ)| + |(a : ℝ) + (b : ℝ) * (l₁ / l₂)|) < 1) :
    conic a b c x y z = 0 := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans hxerr
  have hbcz : |(b : ℝ) * z + (c : ℝ) * y| ≤ H * (|(b : ℝ)| + |(c : ℝ)|) := by
    calc
      _ ≤ |(b : ℝ) * z| + |(c : ℝ) * y| := abs_add_le ..
      _ ≤ |(b : ℝ)| * H + |(c : ℝ)| * H := by
        simpa only [abs_mul] using add_le_add
          (mul_le_mul_of_nonneg_left hz (abs_nonneg (b : ℝ)))
          (mul_le_mul_of_nonneg_left hy (abs_nonneg (c : ℝ)))
      _ = _ := by ring
  have hay : |(y : ℝ) * ((a : ℝ) + (b : ℝ) * (l₁ / l₂))| ≤
      H * |(a : ℝ) + (b : ℝ) * (l₁ / l₂)| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hy (abs_nonneg _)
  have habs : |(conic a b c x y z : ℝ)| < 1 := calc
    _ ≤ |(x : ℝ) - l₁ / l₂ * y| * |(b : ℝ) * z + (c : ℝ) * y| +
        |(z : ℝ) - l₃ / l₂ * y| * |(y : ℝ) * ((a : ℝ) + (b : ℝ) * (l₁ / l₂))| := by
      rw [conic_expansion h₂ h]
      simpa only [abs_mul] using abs_add_le
        (((x : ℝ) - l₁ / l₂ * y) * ((b : ℝ) * z + (c : ℝ) * y))
        (((z : ℝ) - l₃ / l₂ * y) * (y * ((a : ℝ) + (b : ℝ) * (l₁ / l₂))))
    _ ≤ ε * (H * (|(b : ℝ)| + |(c : ℝ)|)) +
        ε * (H * |(a : ℝ) + (b : ℝ) * (l₁ / l₂)|) :=
      (add_le_add) (mul_le_mul hxerr hbcz (abs_nonneg _) hε)
        (mul_le_mul hzerr hay (abs_nonneg _) hε)
    _ < 1 := by linear_combination hsmall
  have hzint : |conic a b c x y z| < (1 : ℤ) := by exact_mod_cast habs
  have hzrange := abs_lt.mp hzint
  omega

theorem reduced_coefficient_dvd {a b c d x y z : ℤ} (hd : d ≠ 0)
    (hcoprime : Int.gcd x y = 1) (hconic : conic a b c (d * x) (d * y) z = 0) :
    a * y + b * x ∣ a * b * c * d := by
  let L : ℤ := a * y + b * x
  unfold conic at hconic
  have hzero : L * z + c * d * x * y = 0 := by
    apply (mul_eq_zero.mp (show d * (L * z + c * d * x * y) = 0 by
      simpa only [L, conic] using (show
        d * ((a * y + b * x) * z + c * d * x * y) = 0 by
        linear_combination hconic))).resolve_left hd
  let u := Int.gcdA x y
  let v := Int.gcdB x y
  have hbezout : x * u + y * v = 1 := by
    simpa [hcoprime, u, v] using (Int.gcd_eq_gcd_ab x y).symm
  let k := a * u - b * v
  have ha : a = k * x + v * L := by
    dsimp [k, L]
    linear_combination -a * hbezout
  have hb : b = -k * y + u * L := by
    dsimp [k, L]
    linear_combination -b * hbezout
  change L ∣ a * b * c * d
  refine ⟨k^2 * z + c * d * (k * x * u - v * k * y + v * u * L), ?_⟩
  rw [ha, hb]
  linear_combination -k^2 * hzero

theorem reduced_pair_sq_le {a b c d x y z : ℤ} {δ : ℝ}
    (hd : 0 < d) (hconst : a * b * c ≠ 0) (hcoprime : Int.gcd x y = 1)
    (hconic : conic a b c (d * x) (d * y) z = 0)
    (hcompare : δ * max |(x : ℝ)| |(y : ℝ)| ≤ |((a * y + b * x : ℤ) : ℝ)|) :
    δ * (max |(x : ℝ)| |(y : ℝ)|)^2 ≤
      |((a * b * c : ℤ) : ℝ)| * max |((d * x : ℤ) : ℝ)| |((d * y : ℤ) : ℝ)| := by
  obtain ⟨k, hk⟩ := reduced_coefficient_dvd hd.ne' hcoprime hconic
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact (mul_ne_zero hconst hd.ne') (by simpa using hk)
  have hk1Z : (1 : ℤ) ≤ |k| := by
    rcases lt_or_gt_of_ne hk0 with hkneg | hkpos
    · rw [abs_of_neg hkneg]
      omega
    · exact (show (1 : ℤ) ≤ k by omega).trans (le_abs_self _)
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast hk1Z
  have hL : |((a * y + b * x : ℤ) : ℝ)| ≤ |((a * b * c : ℤ) : ℝ)| * (d : ℝ) := calc
    _ ≤ |((a * y + b * x : ℤ) : ℝ)| * |(k : ℝ)| := le_mul_of_one_le_right (abs_nonneg _) hk1
    _ = _ := by
      have hdR : (0 : ℝ) < d := by exact_mod_cast hd
      rw [← abs_mul, ← Int.cast_mul (a * y + b * x) k, ← hk, Int.cast_mul (a * b * c) d,
        abs_mul, abs_of_pos hdR]
  have hmax : max |((d * x : ℤ) : ℝ)| |((d * y : ℤ) : ℝ)| =
      (d : ℝ) * max |(x : ℝ)| |(y : ℝ)| := by
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    simp only [Int.cast_mul, abs_mul, abs_of_pos hdR, mul_max_of_nonneg _ _ hdR.le]
  rw [hmax, pow_two, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hcompare.trans hL) ((abs_nonneg _).trans (le_max_left _ _))

/-- The two chosen coordinates reduce to height proportional to the square root of the normal height. -/
theorem conic_pair_height {a b c X Y Z : ℤ} {r H ε : ℝ}
    (hY : Y ≠ 0) (hconst : a * b * c ≠ 0) (hconic : conic a b c X Y Z = 0)
    (hr : 0 ≤ r) (hε : ε ≤ 1) (hε' : 2 * |(b : ℝ)| * ε ≤ |(a : ℝ) + (b : ℝ) * r|)
    (hclose : |(X : ℝ) - r * Y| ≤ ε) (hH : max |(X : ℝ)| |(Y : ℝ)| ≤ H) :
    ∃ d x y : ℤ, 0 < d ∧ d * x = X ∧ d * y = Y ∧ y ≠ 0 ∧ Int.gcd x y = 1 ∧
      (|(a : ℝ) + (b : ℝ) * r| / (2 * (r + 1))) * (max |(x : ℝ)| |(y : ℝ)|)^2 ≤
        |((a * b * c : ℤ) : ℝ)| * H := by
  have hgcd : 0 < Int.gcd X Y := by
    apply Nat.pos_of_ne_zero
    intro hg
    have hdvd := Int.gcd_dvd_right X Y
    rw [hg, Nat.cast_zero, zero_dvd_iff] at hdvd
    exact hY hdvd
  obtain ⟨d, x, y, hd, hxy, hx, hy⟩ := Int.exists_gcd_one' hgcd
  rw [mul_comm] at hx hy
  have hy0 : y ≠ 0 := by
    intro hy0
    exact hY (by simp [hy, hy0])
  have hdZ : (0 : ℤ) < d := by exact_mod_cast hd
  refine ⟨d, x, y, hdZ, hx.symm, hy.symm, hy0, hxy, ?_⟩
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdabs : |(d : ℝ)| = (d : ℝ) := abs_of_nonneg (Nat.cast_nonneg d)
  have hcast (w : ℤ) (W : ℤ) (h : W = (d : ℤ) * w) : (W : ℝ) = (d : ℝ) * w := by exact_mod_cast h
  have hreduced : |(x : ℝ) - r * y| ≤ ε := calc
    _ ≤ (d : ℝ) * |(x : ℝ) - r * y| := le_mul_of_one_le_left (abs_nonneg _) hd1
    _ = |(d : ℝ) * ((x : ℝ) - r * y)| := by rw [abs_mul, hdabs]
    _ = |(X : ℝ) - r * Y| := by
      rw [hcast _ _ hx, hcast _ _ hy]
      congr 1
      ring
    _ ≤ _ := hclose
  have hy1 : (1 : ℝ) ≤ |(y : ℝ)| := by
    have hyZ : (1 : ℤ) ≤ |y| := by
      rcases lt_or_gt_of_ne hy0 with hyneg | hypos
      · rw [abs_of_neg hyneg]; omega
      · exact (show (1 : ℤ) ≤ y by omega).trans (le_abs_self _)
    exact_mod_cast hyZ
  have hheight : max |(x : ℝ)| |(y : ℝ)| ≤ (r + 1) * |(y : ℝ)| := by
    apply max_le
    · calc
        _ = |((x : ℝ) - r * y) + r * y| := by ring_nf
        _ ≤ |(x : ℝ) - r * y| + |r * y| := abs_add_le ..
        _ ≤ |(y : ℝ)| + r * |(y : ℝ)| := by
          rw [abs_mul, abs_of_nonneg hr]
          exact add_le_add (hreduced.trans (hε.trans hy1)) le_rfl
        _ = _ := by ring
    · exact le_mul_of_one_le_left (abs_nonneg _) (by linarith)
  let A := |(a : ℝ) + (b : ℝ) * r|
  have hA0 : 0 ≤ A := abs_nonneg _
  have herror : |(b : ℝ) * ((x : ℝ) - r * y)| ≤ A * |(y : ℝ)| / 2 := by
    rw [abs_mul]
    have hb := mul_le_mul_of_nonneg_left hreduced (abs_nonneg (b : ℝ))
    have ha := le_mul_of_one_le_right hA0 hy1
    change 2 * |(b : ℝ)| * ε ≤ A at hε'
    linarith
  have hcoef : A * |(y : ℝ)| / 2 ≤ |((a * y + b * x : ℤ) : ℝ)| := by
    have heq : ((a : ℝ) + (b : ℝ) * r) * y = ((a * y + b * x : ℤ) : ℝ) -
        (b : ℝ) * ((x : ℝ) - r * y) := by push_cast; ring
    have hb := abs_sub_le ((a * y + b * x : ℤ) : ℝ) (0 : ℝ)
      ((b : ℝ) * ((x : ℝ) - r * y))
    simp only [sub_zero, zero_sub, abs_neg, ← heq, abs_mul] at hb
    rw [abs_mul] at herror
    change A * |(y : ℝ)| ≤ _ at hb
    linarith
  have hδ : 0 ≤ A / (2 * (r + 1)) := div_nonneg hA0 (by linarith)
  have hcompare : A / (2 * (r + 1)) * max |(x : ℝ)| |(y : ℝ)| ≤
      |((a * y + b * x : ℤ) : ℝ)| := calc
    _ ≤ A / (2 * (r + 1)) * ((r + 1) * |(y : ℝ)|) := mul_le_mul_of_nonneg_left hheight hδ
    _ = A * |(y : ℝ)| / 2 := by
      have hpos : r + 1 ≠ 0 := by linarith
      field_simp
    _ ≤ _ := hcoef
  have hconic' : conic a b c ((d : ℤ) * x) ((d : ℤ) * y) Z = 0 := by rwa [← hx, ← hy]
  have hbound := reduced_pair_sq_le hdZ hconst hxy hconic' hcompare
  rw [← hx, ← hy] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_left hH (abs_nonneg _))

theorem integral_normal_excluded {a b c X Y Z : ℤ} {l₁ l₂ l₃ H ε εpair E L : ℝ}
    (h₁ : 0 < l₁) (h₂ : 0 < l₂) (h₃ : 0 < l₃) (hcst : a * b * c ≠ 0)
    (h : (a : ℝ) / l₁ + (b : ℝ) / l₂ + (c : ℝ) / l₃ = 0)
    (hε : ε < 1) (hgap : εpair < L) (hE : 0 ≤ E)
    (hεcoef : 2 * |(b : ℝ)| * ε ≤ |(a : ℝ) + (b : ℝ) * (l₁ / l₂)|)
    (hsize : |((a * b * c : ℤ) : ℝ)| * H <
      (|(a : ℝ) + (b : ℝ) * (l₁ / l₂)| / (2 * (l₁ / l₂ + 1))) * E^2)
    (hround : ε * H * (|(b : ℝ)| + |(c : ℝ)| + |(a : ℝ) + (b : ℝ) * (l₁ / l₂)|) < 1)
    (hheight : max |(X : ℝ)| |(Y : ℝ)| ≤ H) (hheightZ : |(Z : ℝ)| ≤ H)
    (hx : |(X : ℝ) - l₁ / l₂ * Y| ≤ ε) (hz : |(Z : ℝ) - l₃ / l₂ * Y| ≤ ε)
    (hxpair : |(X : ℝ) - l₁ / l₂ * Y| ≤ εpair)
    (hsep : ∀ x y : ℤ, y ≠ 0 → max |(x : ℝ)| |(y : ℝ)| < E →
      L ≤ |(x : ℝ) - l₁ / l₂ * y|) : X = 0 ∧ Y = 0 ∧ Z = 0 := by
  by_cases hy : Y = 0
  · subst Y
    simp only [Int.cast_zero, mul_zero, sub_zero] at hx hz
    have elim (x : ℤ) (h' : |(x : ℝ)| < 1) : x = 0 := by
      have hZ : |x| < (1 : ℤ) := by exact_mod_cast h'
      have hb := abs_lt.mp hZ
      omega
    exact ⟨elim X (hx.trans_lt hε), rfl, elim Z (hz.trans_lt hε)⟩
  exfalso
  have hline := log_line_conic h₁.ne' h₂.ne' h₃.ne' h
  have hconic := conic_zero_of_small_errors h₂.ne' hline
    ((le_max_right _ _).trans hheight) hheightZ hx hz hround
  obtain ⟨d, x, y, hd, hx', hy', hy0, _, hbound⟩ :=
    conic_pair_height hy hcst hconic (div_nonneg h₁.le h₂.le) hε.le hεcoef hx hheight
  let δ := |(a : ℝ) + (b : ℝ) * (l₁ / l₂)| / (2 * (l₁ / l₂ + 1))
  have hδ : 0 ≤ δ := div_nonneg (abs_nonneg _) (by positivity)
  have hheight' : max |(x : ℝ)| |(y : ℝ)| < E := by
    by_contra! hge
    have hs := pow_le_pow_left₀ hE hge 2
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_left hs hδ)) (hbound.trans_lt hsize)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show (1 : ℤ) ≤ d by omega)
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hxR : (X : ℝ) = (d : ℝ) * x := by exact_mod_cast hx'.symm
  have hyR : (Y : ℝ) = (d : ℝ) * y := by exact_mod_cast hy'.symm
  have heq : |(X : ℝ) - l₁ / l₂ * Y| = (d : ℝ) * |(x : ℝ) - l₁ / l₂ * y| := by
    have hh : (X : ℝ) - l₁ / l₂ * Y = (d : ℝ) * ((x : ℝ) - l₁ / l₂ * y) := by
      rw [hxR, hyR]
      ring
    rw [hh, abs_mul, abs_of_pos hdR]
  have hv : |(x : ℝ) - l₁ / l₂ * y| ≤ |(X : ℝ) - l₁ / l₂ * Y| := by
    rw [heq]
    exact le_mul_of_one_le_left (abs_nonneg _) hd1
  exact (not_lt_of_ge (hsep x y hy0 hheight')) ((hv.trans hxpair).trans_lt hgap)

end Erdos269Proof.DependentTriple

end

/- Inlined local module DependentTripleSlabCoordinates. -/
section





/-! Cross-product coordinates for the two normalized three-dimensional slabs. -/

namespace Erdos269Proof.DependentTriple

abbrev cross (v w : Fin 3 → ℝ) : Fin 3 → ℝ := crossProduct v w

def logLinear (l v : Fin 3 → ℝ) : ℝ := l 0 * v 0 + l 1 * v 1 + l 2 * v 2

noncomputable def slabNormalize (l : Fin 3 → ℝ) (L₀ L₁ W : ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![v 0 / L₀, v 1 / L₁, logLinear l v / W]

theorem normalized_cross_coordinates (l v w : Fin 3 → ℝ) {L₀ L₁ W : ℝ}
    (hL₀ : L₀ ≠ 0) (hL₁ : L₁ ≠ 0) (hW : W ≠ 0) :
    cross (slabNormalize l L₀ L₁ W v) (slabNormalize l L₀ L₁ W w) =
      ![cross l (cross v w) 1 / (L₁ * W), -cross l (cross v w) 0 / (L₀ * W),
        cross v w 2 / (L₀ * L₁)] := by
  funext i
  fin_cases i <;> simp [cross, cross_apply, slabNormalize, logLinear] <;> field_simp <;> ring

theorem normalized_cross_bounds (l v w : Fin 3 → ℝ) {L₀ L₁ W D : ℝ}
    (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hW : 0 < W)
    (hpack : ∀ i, |cross (slabNormalize l L₀ L₁ W v) (slabNormalize l L₀ L₁ W w) i| ≤ D) :
    |cross l (cross v w) 1| ≤ D * (L₁ * W) ∧
      |cross l (cross v w) 0| ≤ D * (L₀ * W) ∧
      |cross v w 2| ≤ D * (L₀ * L₁) := by
  have h := normalized_cross_coordinates l v w hL₀.ne' hL₁.ne' hW.ne'
  rw [h] at hpack
  refine ⟨(div_le_iff₀ (mul_pos hL₁ hW)).mp ?_, (div_le_iff₀ (mul_pos hL₀ hW)).mp ?_,
    (div_le_iff₀ (mul_pos hL₀ hL₁)).mp ?_⟩
  · simpa [abs_div, abs_of_pos (mul_pos hL₁ hW)] using hpack 0
  · simpa [abs_div, abs_of_pos (mul_pos hL₀ hW)] using hpack 1
  · simpa [abs_div, abs_of_pos (mul_pos hL₀ hL₁)] using hpack 2

theorem cross_orthogonal (l C : Fin 3 → ℝ) : logLinear l (cross l C) = 0 := by
  simp [cross, cross_apply, logLinear]
  ring

theorem cross_residuals (l C : Fin 3 → ℝ) (hl : 0 < l 2) :
    |C 0 - l 0 / l 2 * C 2| = |cross l C 1| / l 2 ∧
      |C 1 - l 1 / l 2 * C 2| = |cross l C 0| / l 2 := by
  have h₀ : C 0 - l 0 / l 2 * C 2 = cross l C 1 / l 2 := by
    simp [cross, cross_apply]
    field_simp [hl.ne']
  have h₁ : C 1 - l 1 / l 2 * C 2 = -cross l C 0 / l 2 := by
    simp [cross, cross_apply]
    field_simp [hl.ne']
  rw [h₀, h₁]
  simp only [abs_div, abs_neg, abs_of_pos hl, and_self]

theorem normalize_det (l : Fin 3 → ℝ) (L₀ L₁ W : ℝ) :
    Matrix.det (Matrix.of ![![1 / L₀, 0, 0], ![0, 1 / L₁, 0],
      ![l 0 / W, l 1 / W, l 2 / W]]) =
      l 2 / (L₀ * L₁ * W) := by
  rw [Matrix.det_fin_three]
  simp [div_eq_mul_inv, mul_inv_rev]
  ring

theorem packing_cross_excluded (l : Fin 3 → ℝ) (hl : ∀ i, 0 < l i)
    (v w : Fin 3 → ℤ) {a b c : ℤ} {L₀ L₁ W D H ε εpair E L : ℝ}
    (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hW : 0 < W)
    (hrel : (a : ℝ) / l 1 + (b : ℝ) / l 2 + (c : ℝ) / l 0 = 0)
    (hcst : a * b * c ≠ 0)
    (hpack : ∀ i, |cross (slabNormalize l L₀ L₁ W (fun j => v j))
      (slabNormalize l L₀ L₁ W (fun j => w j)) i| ≤ D)
    (hC₂ : D * (L₀ * L₁) ≤ H)
    (hC₁ : (l 1 / l 2) * (D * (L₀ * L₁)) + D * (L₀ * W) / l 2 ≤ H)
    (hC₀ : (l 0 / l 2) * (D * (L₀ * L₁)) + D * (L₁ * W) / l 2 ≤ H)
    (hres₁ : D * (L₀ * W) / l 2 ≤ εpair) (hpair : εpair ≤ ε)
    (hres₀ : D * (L₁ * W) / l 2 ≤ ε)
    (hε : ε < 1) (hgap : εpair < L) (hE : 0 ≤ E)
    (hεcoef : 2 * |(b : ℝ)| * ε ≤ |(a : ℝ) + (b : ℝ) * (l 1 / l 2)|)
    (hsize : |((a * b * c : ℤ) : ℝ)| * H <
      (|(a : ℝ) + (b : ℝ) * (l 1 / l 2)| / (2 * (l 1 / l 2 + 1))) * E^2)
    (hround : ε * H * (|(b : ℝ)| + |(c : ℝ)| + |(a : ℝ) + (b : ℝ) * (l 1 / l 2)|) < 1)
    (hsep : ∀ x y : ℤ, y ≠ 0 → max |(x : ℝ)| |(y : ℝ)| < E →
      L ≤ |(x : ℝ) - l 1 / l 2 * y|) : cross (fun j => v j) (fun j => w j) = 0 := by
  let C := cross (fun j => v j) (fun j => w j)
  let X := v 2 * w 0 - v 0 * w 2
  let Y := v 0 * w 1 - v 1 * w 0
  let Z := v 1 * w 2 - v 2 * w 1
  have hX : C 1 = (X : ℝ) := by simp [C, cross_apply, X]
  have hY : C 2 = (Y : ℝ) := by simp [C, cross_apply, Y]
  have hZ : C 0 = (Z : ℝ) := by simp [C, cross_apply, Z]
  obtain ⟨hb₀, hb₁, hb₂⟩ := normalized_cross_bounds l (fun j => v j) (fun j => w j) hL₀ hL₁ hW hpack
  change |cross l C 1| ≤ _ at hb₀
  change |cross l C 0| ≤ _ at hb₁
  change |C 2| ≤ _ at hb₂
  obtain ⟨hclose₀, hclose₁⟩ := cross_residuals l C (hl 2)
  have hclose₀' : |C 0 - l 0 / l 2 * C 2| ≤ D * (L₁ * W) / l 2 := by
    rw [hclose₀]
    exact div_le_div_of_nonneg_right hb₀ (hl 2).le
  have hclose₁' : |C 1 - l 1 / l 2 * C 2| ≤ D * (L₀ * W) / l 2 := by
    rw [hclose₁]
    exact div_le_div_of_nonneg_right hb₁ (hl 2).le
  have hheight (i : Fin 3) {E₀ : ℝ} (hd : |C i - l i / l 2 * C 2| ≤ E₀) :
      |C i| ≤ (l i / l 2) * (D * (L₀ * L₁)) + E₀ := by
    have hratio : 0 ≤ l i / l 2 := div_nonneg (hl i).le (hl 2).le
    have heq : C i = l i / l 2 * C 2 + (C i - l i / l 2 * C 2) := by ring
    rw [heq]
    refine (abs_add_le _ _).trans (add_le_add ?_ hd)
    rw [abs_mul, abs_of_nonneg hratio]
    exact mul_le_mul_of_nonneg_left hb₂ hratio
  have hheight₀ := (hheight 0 hclose₀').trans hC₀
  have hheight₁ := (hheight 1 hclose₁').trans hC₁
  have hheight₂ := hb₂.trans hC₂
  have hclose₀'' := hclose₀'.trans hres₀
  have hclose₁'' := hclose₁'.trans hres₁
  rw [hX] at hheight₁ hclose₁''
  rw [hY] at hheight₂ hclose₀'' hclose₁''
  rw [hZ] at hheight₀ hclose₀''
  obtain ⟨hx, hy, hz⟩ := integral_normal_excluded (hl 1) (hl 2) (hl 0) hcst hrel hε hgap hE
    hεcoef hsize hround (max_le hheight₁ hheight₂) hheight₀ (hclose₁''.trans hpair) hclose₀'' hclose₁'' hsep
  change C = 0
  funext i
  fin_cases i
  · simpa [hz] using hZ
  · simpa [hx] using hX
  · simpa [hy] using hY

end Erdos269Proof.DependentTriple

end

/- Inlined local module DependentTripleSlabPacking. -/
section



/-! Converting the population in a normalized box into covolume and minor bounds. -/

namespace Erdos269Proof.DependentTriple

open MeasureTheory
open scoped ENNReal

theorem unit_cube_determinant_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Module.Basis ι ℤ L) (points : Finset L)
    (hpoints : ∀ x ∈ points, ∀ i, |(x : ι → ℝ) i| ≤ 1)
    (hspan : Submodule.span ℝ ((Set.pi Set.univ (fun _ : ι => Set.Icc (-1 : ℝ) 1)) ∩
      (L : Set (ι → ℝ))) = ⊤) :
    (points.card : ℝ) * |(Matrix.of ((↑) ∘ b)).det| ≤
      (2 + Fintype.card ι : ℝ) ^ Fintype.card ι * 2 ^ Fintype.card ι := by
  let B : Set (ι → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-1 : ℝ) 1)
  have hconv : Convex ℝ B := convex_pi (by intro _ _; exact convex_Icc _ _)
  have hzero : (0 : ι → ℝ) ∈ B := by
    intro i _
    change (-1 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1
    norm_num
  have hsym : ∀ x ∈ B, -x ∈ B := by
    intro x hx i hi
    have hh := abs_le.mpr (hx i hi)
    change (-1 : ℝ) ≤ -(x i) ∧ -(x i) ≤ 1
    exact abs_le.mp (show |-(x i)| ≤ (1 : ℝ) by simpa using hh)
  have hb : Bornology.IsBounded B := (isCompact_univ_pi (fun _ => isCompact_Icc)).isBounded
  have hp : ∀ x ∈ points, (x : ι → ℝ) ∈ B := fun x hx i _ => abs_le.mp (hpoints x hx i)
  have hvol : volume B = ENNReal.ofReal (2 ^ Fintype.card ι : ℝ) := by
    rw [volume_pi, Measure.pi_pi]
    simp only [Real.volume_Icc, sub_neg_eq_add, one_add_one_eq_two, Finset.prod_const, Finset.card_univ]
    exact (ENNReal.ofReal_pow (by norm_num) _).symm
  have hvol' : volume.real B = (2 : ℝ) ^ Fintype.card ι := by
    rw [measureReal_def, hvol, ENNReal.toReal_ofReal (by positivity)]
  have hcount := lattice_count_spanning_body L hconv hzero hsym hb hspan points hp
  have hcovol := ZLattice.covolume_pos L
  rw [← ZLattice.covolume_eq_det L b]
  rw [hvol', ← mul_div_assoc] at hcount
  exact (le_div_iff₀ hcovol).mp hcount

theorem unit_cube_determinant_bound_div {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Module.Basis ι ℤ L) (points : Finset L) (hne : points.Nonempty)
    (hpoints : ∀ x ∈ points, ∀ i, |(x : ι → ℝ) i| ≤ 1)
    (hspan : Submodule.span ℝ ((Set.pi Set.univ (fun _ : ι => Set.Icc (-1 : ℝ) 1)) ∩
      (L : Set (ι → ℝ))) = ⊤) :
    |(Matrix.of ((↑) ∘ b)).det| ≤
      ((2 + Fintype.card ι : ℝ) ^ Fintype.card ι * 2 ^ Fintype.card ι) / points.card := by
  have hcard : (0 : ℝ) < points.card := by exact_mod_cast Finset.card_pos.mpr hne
  apply (le_div_iff₀ hcard).mpr
  rw [mul_comm]
  exact unit_cube_determinant_bound L b points hpoints hspan

theorem projected_cube_determinant_bound {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [DecidableEq ι] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Module.Basis ι ℤ L) (e : (ι → ℝ) ≃L[ℝ] E)
    (points : Finset L)
    (hpoints : ∀ x ∈ points, ∀ i, |e.symm (x : E) i| ≤ 1)
    (hspan : Submodule.span ℝ ((Subtype.val : L → E) '' (points : Set L)) = ⊤) :
    (points.card : ℝ) * |(Matrix.of fun i => e.symm (b i : E)).det| ≤
      (2 + Fintype.card ι : ℝ) ^ Fintype.card ι * 2 ^ Fintype.card ι := by
  let K := ZLattice.comap ℝ L e.toLinearMap
  let eK := ZLattice.comap_equiv ℝ L e.toLinearEquiv
  let : DiscreteTopology K := inferInstanceAs (DiscreteTopology (ZLattice.comap ℝ L e.toLinearMap))
  let : IsZLattice ℝ K := inferInstanceAs (IsZLattice ℝ (ZLattice.comap ℝ L e.toLinearMap))
  let proj := points.map eK.toEmbedding
  have hcard : proj.card = points.card := Finset.card_map _
  have hproj : ∀ x ∈ proj, ∀ i, |(x : ι → ℝ) i| ≤ 1 := by
    intro x hx i
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    exact hpoints y hy i
  have hsub : e.symm '' ((Subtype.val : L → E) '' (points : Set L)) ⊆
      (Set.pi Set.univ (fun _ : ι => Set.Icc (-1 : ℝ) 1)) ∩ (K : Set (ι → ℝ)) := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨fun i _ => abs_le.mp (hpoints x hx i), ?_⟩
    exact (eK x).property
  have hip : Submodule.span ℝ (e.symm '' ((Subtype.val : L → E) '' (points : Set L))) = ⊤ := by
    change Submodule.span ℝ (e.symm.toLinearMap '' _) = ⊤
    rw [← Submodule.map_span, hspan, Submodule.map_top, LinearMap.range_eq_top.mpr e.symm.surjective]
  have hK := top_le_iff.mp (hip ▸ Submodule.span_mono (R := ℝ) hsub)
  have h := unit_cube_determinant_bound K (b.ofZLatticeComap ℝ L e.toLinearEquiv) proj hproj hK
  have heq : Matrix.of ((↑) ∘ b.ofZLatticeComap ℝ L e.toLinearEquiv) = Matrix.of (fun i => e.symm (b i : E)) := by
    ext i j
    simp [Function.comp_apply]
  rw [← hcard, ← heq]
  exact h

theorem cube_determinant_bound_of_linear_map {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Module.Basis ι ℤ L) (f : E →ₗ[ℝ] (ι → ℝ)) (points : Finset L)
    (hpoints : ∀ x ∈ points, ∀ i, |f (x : E) i| ≤ 1)
    (hspan : Submodule.span ℝ ((Subtype.val : L → E) '' (points : Set L)) = ⊤) :
    (points.card : ℝ) * |(Matrix.of fun i => f (b i : E)).det| ≤
      (2 + Fintype.card ι : ℝ) ^ Fintype.card ι * 2 ^ Fintype.card ι := by
  let A := Matrix.of fun i => f (b i : E)
  by_cases hz : A.det = 0
  · change (points.card : ℝ) * |A.det| ≤ _
    rw [hz, abs_zero, mul_zero]
    positivity
  let bE := b.ofZLatticeBasis ℝ L
  have hli : LinearIndependent ℝ (fun i => f (b i : E)) :=
    Matrix.linearIndependent_rows_of_det_ne_zero hz
  let bF := basisOfLinearIndependentOfCardEqFinrank hli (Module.finrank_pi ℝ).symm
  let e := (bE.equiv bF (Equiv.refl ι)).toContinuousLinearEquiv
  have heq : e.toLinearMap = f := by
    apply bE.ext
    intro i
    change bE.equiv bF (Equiv.refl ι) (bE i) = f (bE i)
    rw [Module.Basis.equiv_apply]
    simp [bF, bE]
  have hv : ∀ x ∈ points, ∀ i, |e (x : E) i| ≤ 1 := by
    intro x hx i
    change |e.toLinearMap (x : E) i| ≤ 1
    rw [heq]
    exact hpoints x hx i
  have hdet := projected_cube_determinant_bound L b e.symm points hv hspan
  have he : ∀ x : E, e.symm.symm x = f x := by
    intro x
    change e.toLinearMap x = f x
    rw [heq]
  simpa only [he] using hdet

end Erdos269Proof.DependentTriple

end

/- Inlined local module DependentTripleActualSpan. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Integral bases and determinant bounds in the span of actual anchored log points. -/

namespace Erdos269Proof.DependentTriple

theorem actual_integral_span_certificate {m r : ℕ} (points : Finset (Fin m → ℤ)) (hr : 0 < r)
    (hrank : Module.finrank ℝ (Submodule.span ℝ
      (integerEuclideanCast m '' (points : Set (Fin m → ℤ)))) = r) :
    ∃ z : Fin r → Fin m → ℤ, LinearIndependent ℝ (fun i => integerEuclideanCast m (z i)) ∧
      ∀ f : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] (Fin r → ℝ),
        (∀ x ∈ points, ∀ i, |f (integerEuclideanCast m x) i| ≤ 1) →
        (points.card : ℝ) * |(Matrix.of fun i => f (integerEuclideanCast m (z i))).det| ≤
          (2 + r : ℝ)^r * 2^r := by
  classical
  let W := integerEuclideanCast m '' (points : Set (Fin m → ℤ))
  let V := Submodule.span ℝ W
  let L := witnessIntegerLattice V
  have hW : ∀ x ∈ W, ∃ z : Fin m → ℤ, x = WithLp.toLp 2 (fun i => (z i : ℝ)) := by
    rintro _ ⟨z, _, rfl⟩
    exact ⟨z, rfl⟩
  let : IsZLattice ℝ L := witnessIntegerLattice_full W hW
  let b₀ := Module.Free.chooseBasis ℤ L
  let bR := b₀.ofZLatticeBasis ℝ L
  let := FiniteDimensional.fintypeBasisIndex bR
  let e := Fintype.equivOfCardEq (by rw [← Module.finrank_eq_card_basis bR, hrank, Fintype.card_fin] :
    Fintype.card (Module.Free.ChooseBasisIndex ℤ L) = Fintype.card (Fin r))
  let b := b₀.reindex e
  have hb (i : Fin r) : ∃ z : Fin m → ℤ, (((b i : L) : V) : EuclideanSpace ℝ (Fin m)) =
      integerEuclideanCast m z :=
    (mem_integerEuclideanLattice _).mp (b i).property
  choose z hz using hb
  refine ⟨z, ?_, ?_⟩
  · have hli := (b.ofZLatticeBasis ℝ L).linearIndependent.map' V.subtype
      (LinearMap.ker_eq_bot.mpr V.injective_subtype)
    have heq : V.subtype ∘ (b.ofZLatticeBasis ℝ L) = fun i => integerEuclideanCast m (z i) := by
      funext i
      change V.subtype (b.ofZLatticeBasis ℝ L i) = _
      rw [Module.Basis.ofZLatticeBasis_apply, Submodule.subtype_apply]
      exact hz i
    rw [← heq]
    exact hli
  · intro f hf
    let lift (x : points) : L := ⟨⟨integerEuclideanCast m x.1,
      Submodule.subset_span ⟨x.1, x.2, rfl⟩⟩,
      (mem_integerEuclideanLattice _).mpr ⟨x.1, rfl⟩⟩
    have hlift : Function.Injective lift := by
      intro x y heq
      apply Subtype.ext
      exact integerEuclideanCast_injective m (congrArg (fun a : L =>
        ((a : V) : EuclideanSpace ℝ (Fin m))) heq)
    let S := points.attach.map ⟨lift, hlift⟩
    have hS : S.card = points.card := by simp [S]
    have hproj : V.subtype '' ((Subtype.val : L → V) '' (S : Set L)) = W := by
      ext x
      constructor
      · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
        obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hq
        exact ⟨a.1, a.2, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        let q := lift ⟨a, ha⟩
        have hq : q ∈ S := Finset.mem_map.mpr ⟨⟨a, ha⟩, by simp, rfl⟩
        exact ⟨(q : V), ⟨q, hq, rfl⟩, rfl⟩
    have hspan : Submodule.span ℝ ((Subtype.val : L → V) '' (S : Set L)) = ⊤ := by
      apply (Submodule.map_injective_of_injective V.injective_subtype).eq_iff.mp
      rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, hproj]
    have hpoints : ∀ q ∈ S, ∀ i, |(f.comp V.subtype) (q : V) i| ≤ 1 := by
      intro q hq i
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hq
      exact hf a.1 a.2 i
    let : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    have h := cube_determinant_bound_of_linear_map L b (f.comp V.subtype) S hpoints hspan
    have hmat : Matrix.of (fun i => (f.comp V.subtype) (b i : V)) =
        Matrix.of (fun i => f (integerEuclideanCast m (z i))) := by
      ext i j
      simp [hz]
    rw [hS, hmat, Fintype.card_fin] at h
    exact h

end Erdos269Proof.DependentTriple

end

/- Inlined local module DependentTripleSlabRanks. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Rank-one steps and rank-two integer normals forced by the actual slab points. -/

namespace Erdos269Proof.DependentTriple

noncomputable def slabMap (l : Fin 3 → ℝ) (L₀ L₁ W : ℝ) :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] (Fin 3 → ℝ) :=
  let x (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
    (LinearMap.proj i).comp (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap
  LinearMap.pi ![L₀⁻¹ • x 0, L₁⁻¹ • x 1,
    W⁻¹ • (l 0 • x 0 + l 1 • x 1 + l 2 • x 2)]

theorem slabMap_apply (l : Fin 3 → ℝ) (L₀ L₁ W : ℝ) (x : Fin 3 → ℤ) :
    slabMap l L₀ L₁ W (integerEuclideanCast 3 x) = slabNormalize l L₀ L₁ W (fun i => x i) := by
  funext i
  fin_cases i
  · simp [slabMap, slabNormalize, integerEuclideanCast, integerVectorCast_apply, div_eq_mul_inv, mul_comm]
  · simp [slabMap, slabNormalize, integerEuclideanCast, integerVectorCast_apply, div_eq_mul_inv, mul_comm]
  · simp [slabMap, slabNormalize, logLinear, integerEuclideanCast, integerVectorCast_apply,
      div_eq_mul_inv, mul_comm]
    ring

theorem rank_two_normal_minors (l : Fin 3 → ℝ) (L₀ L₁ W : ℝ)
    (S : Finset (Fin 3 → ℤ))
    (hr : Module.finrank ℝ (Submodule.span ℝ (integerEuclideanCast 3 '' (S : Set _))) = 2)
    (hS : ∀ x ∈ S, ∀ i, |slabNormalize l L₀ L₁ W (fun j => x j) i| ≤ 1) :
    ∃ v w : Fin 3 → ℤ, cross (fun j => v j) (fun j => w j) ≠ 0 ∧
      ∀ i, (S.card : ℝ) * |cross (slabNormalize l L₀ L₁ W (fun j => v j))
          (slabNormalize l L₀ L₁ W (fun j => w j)) i| ≤ 64 := by
  obtain ⟨z, hli, hdet⟩ := actual_integral_span_certificate S (by decide : 0 < 2) hr
  refine ⟨z 0, z 1, ?_, ?_⟩
  · have h' := hli.map' (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap
      (LinearMap.ker_eq_bot.mpr (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).injective)
    have hvec : (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap ∘
        (fun i => integerEuclideanCast 3 (z i)) = ![fun j => (z 0 j : ℝ), fun j => (z 1 j : ℝ)] := by
      funext i j
      fin_cases i <;> rfl
    exact crossProduct_ne_zero_iff_linearIndependent.mpr (hvec ▸ h')
  · let select (j k : Fin 3) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
      LinearMap.pi ![LinearMap.proj j, LinearMap.proj k]
    have hselect (j k : Fin 3) := hdet ((select j k).comp (slabMap l L₀ L₁ W)) (by
      intro x hx i
      fin_cases i
      · simpa [select, slabMap_apply] using hS x hx j
      · simpa [select, slabMap_apply] using hS x hx k)
    have hminor (j k : Fin 3) :
        (S.card : ℝ) * |slabNormalize l L₀ L₁ W (fun i => z 0 i) j *
          slabNormalize l L₀ L₁ W (fun i => z 1 i) k -
          slabNormalize l L₀ L₁ W (fun i => z 0 i) k *
          slabNormalize l L₀ L₁ W (fun i => z 1 i) j| ≤ 64 := by
      have h := hselect j k
      rw [Matrix.det_fin_two] at h
      norm_num [select, slabMap_apply] at h
      exact h
    intro i
    fin_cases i
    · exact hminor 1 2
    · exact hminor 2 0
    · exact hminor 0 1

theorem rank_one_step_bounds (l : Fin 3 → ℝ) (L₀ L₁ W : ℝ)
    (S : Finset (Fin 3 → ℤ))
    (hr : Module.finrank ℝ (Submodule.span ℝ (integerEuclideanCast 3 '' (S : Set _))) = 1)
    (hS : ∀ x ∈ S, ∀ i, |slabNormalize l L₀ L₁ W (fun j => x j) i| ≤ 1) :
    ∃ v : Fin 3 → ℤ, v ≠ 0 ∧ ∀ i,
      (S.card : ℝ) * |slabNormalize l L₀ L₁ W (fun j => v j) i| ≤ 6 := by
  obtain ⟨z, hli, hdet⟩ := actual_integral_span_certificate S (by decide : 0 < 1) hr
  refine ⟨z 0, ?_, ?_⟩
  · intro h
    apply hli.ne_zero 0
    rw [h]
    exact map_zero _
  · intro j
    let select : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) := LinearMap.pi (fun _ => LinearMap.proj j)
    have h := hdet (select.comp (slabMap l L₀ L₁ W)) (by
      intro x hx i
      simpa [select, slabMap_apply] using hS x hx j)
    rw [Matrix.det_fin_one] at h
    norm_num [select, slabMap_apply] at h
    exact h

theorem rank_three_volume_bound (l : Fin 3 → ℝ) {L₀ L₁ W : ℝ}
    (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hW : 0 < W) (hl : 0 < l 2)
    (S : Finset (Fin 3 → ℤ))
    (hr : Module.finrank ℝ (Submodule.span ℝ (integerEuclideanCast 3 '' (S : Set _))) = 3)
    (hS : ∀ x ∈ S, ∀ i, |slabNormalize l L₀ L₁ W (fun j => x j) i| ≤ 1) :
    (S.card : ℝ) ≤ 1000 * (L₀ * L₁ * W) / l 2 := by
  obtain ⟨z, hli, hdet⟩ := actual_integral_span_certificate S (by decide : 0 < 3) hr
  let A : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of z
  let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => (z i j : ℝ)
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of
    ![![1 / L₀, 0, 0], ![0, 1 / L₁, 0], ![l 0 / W, l 1 / W, l 2 / W]]
  have hcast : (A.det : ℝ) = B.det := (Int.castRingHom ℝ).map_det A
  have hliR : LinearIndependent ℝ (fun i j => (z i j : ℝ)) := by
    have h' := hli.map' (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap
      (LinearMap.ker_eq_bot.mpr (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).injective)
    exact h'
  let b := basisOfLinearIndependentOfCardEqFinrank hliR (Module.finrank_pi ℝ).symm
  have hB : B.det ≠ 0 := by
    have h := (Pi.basisFun ℝ (Fin 3)).isUnit_det b
    change (Matrix.of (fun i j => (z i j : ℝ))).det ≠ 0
    rw [← Pi.basisFun_det_apply]
    have hb : ⇑b = fun i j => (z i j : ℝ) := coe_basisOfLinearIndependentOfCardEqFinrank _ _
    simpa only [hb] using h.ne_zero
  have hA : A.det ≠ 0 := by
    intro h
    exact hB (by simpa only [h, Int.cast_zero] using hcast.symm)
  have hA' : (1 : ℤ) ≤ |A.det| := by
    rcases lt_or_gt_of_ne hA with hneg | hpos
    · rw [abs_of_neg hneg]; omega
    · exact (show (1 : ℤ) ≤ A.det by omega).trans (le_abs_self _)
  have hB' : (1 : ℝ) ≤ |B.det| := by rw [← hcast]; exact_mod_cast hA'
  have hM : M.det = l 2 / (L₀ * L₁ * W) := normalize_det l L₀ L₁ W
  have hN : Matrix.of (fun i => slabMap l L₀ L₁ W (integerEuclideanCast 3 (z i))) = B * M.transpose := by
    ext i j
    fin_cases j <;> simp [slabMap_apply, slabNormalize, logLinear, B, M, Matrix.mul_apply,
      Fin.sum_univ_three, div_eq_mul_inv] <;> ring
  have h := hdet (slabMap l L₀ L₁ W) (by simpa only [slabMap_apply] using hS)
  rw [hN, Matrix.det_mul, Matrix.det_transpose, hM, abs_mul,
    abs_of_pos (div_pos hl (mul_pos (mul_pos hL₀ hL₁) hW))] at h
  norm_num at h
  have hc : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg _
  have hv := calc
    (S.card : ℝ) * (l 2 / (L₀ * L₁ * W))
        = (S.card : ℝ) * (1 * (l 2 / (L₀ * L₁ * W))) := by rw [one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB'
      (div_nonneg hl.le (by positivity))) hc
    _ ≤ 1000 := h
  apply (le_div_iff₀ hl).mpr
  exact (div_le_iff₀ (by positivity : 0 < L₀ * L₁ * W)).mp (by
    simpa only [mul_div_assoc] using hv)

/-- A uniform cardinal bound follows from the rank-one, rank-two, and volume thresholds. -/
theorem slab_card_lt_of_rank_thresholds (l : Fin 3 → ℝ) {L₀ L₁ W U : ℝ}
    (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hW : 0 < W) (hl : 0 < l 2) (hU : 1 < U)
    (hvolume : 1000 * (L₀ * L₁ * W) / l 2 < U)
    (hline : ∀ v : Fin 3 → ℤ, v ≠ 0 → ∃ i,
      6 < U * |slabNormalize l L₀ L₁ W (fun j => v j) i|)
    (hplane : ∀ v w : Fin 3 → ℤ, cross (fun j => v j) (fun j => w j) ≠ 0 →
      ∃ i, 64 < U * |cross (slabNormalize l L₀ L₁ W (fun j => v j))
        (slabNormalize l L₀ L₁ W (fun j => w j)) i|)
    (S : Finset (Fin 3 → ℤ))
    (hS : ∀ x y, x ∈ S → y ∈ S → ∀ i, |slabNormalize l L₀ L₁ W (fun j => (x j - y j : ℤ)) i| ≤ 1) :
    (S.card : ℝ) < U := by
  classical
  by_contra! hcard
  have hne : S.Nonempty := Finset.card_pos.mp (by
    exact_mod_cast (show (0 : ℝ) < S.card by linarith))
  obtain ⟨a, ha⟩ := hne
  let T := S.image (fun x => x - a)
  have hTcard : T.card = S.card := Finset.card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
  have hT : ∀ x ∈ T, ∀ i, |slabNormalize l L₀ L₁ W (fun j => x j) i| ≤ 1 := by
    intro x hx i
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
    exact hS b a hb ha i
  let V := Submodule.span ℝ (integerEuclideanCast 3 '' (T : Set (Fin 3 → ℤ)))
  have hmax : Module.finrank ℝ V ≤ 3 := by
    simpa only [finrank_euclideanSpace_fin] using Submodule.finrank_le V
  interval_cases hr : Module.finrank ℝ V
  · have hbot : V = ⊥ := Submodule.finrank_eq_zero.mp hr
    have hsub : T ⊆ {0} := by
      intro x hx
      have hv : integerEuclideanCast 3 x ∈ V := Submodule.subset_span ⟨x, hx, rfl⟩
      rw [hbot, Submodule.mem_bot] at hv
      exact Finset.mem_singleton.mpr (integerEuclideanCast_injective 3 (by simpa only [map_zero] using hv))
    have hb := Finset.card_le_card hsub
    rw [hTcard, Finset.card_singleton] at hb
    have hbR : (S.card : ℝ) ≤ 1 := by exact_mod_cast hb
    linarith
  · obtain ⟨v, hv, hb⟩ := rank_one_step_bounds l L₀ L₁ W T hr hT
    obtain ⟨i, hi⟩ := hline v hv
    rw [hTcard] at hb
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right hcard (abs_nonneg _)).trans (hb i))) hi
  · obtain ⟨v, w, hvw, hb⟩ := rank_two_normal_minors l L₀ L₁ W T hr hT
    obtain ⟨i, hi⟩ := hplane v w hvw
    rw [hTcard] at hb
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right hcard (abs_nonneg _)).trans (hb i))) hi
  · have hb := rank_three_volume_bound l hL₀ hL₁ hW hl T hr hT
    rw [hTcard] at hb
    exact (not_lt_of_ge (hcard.trans hb)) hvolume

end Erdos269Proof.DependentTriple

end

/- Inlined local module DependentTripleSlabThresholds. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Separation thresholds for the rank-one and rank-two parts of the slab argument. -/

namespace Erdos269Proof.DependentTriple

theorem line_threshold_from_log_separation (l : Fin 3 → ℝ) (hl : ∀ i, 0 < l i)
    {L₀ L₁ W U H A : ℝ} (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hW : 0 < W) (hU : 0 < U)
    (hH₀ : (6 / U) * L₀ ≤ H) (hH₁ : (6 / U) * L₁ ≤ H)
    (hH₂ : (6 / U) * (W + l 0 * L₀ + l 1 * L₁) / l 2 ≤ H)
    (hsmall : (6 / U) * W < A)
    (hsep : ∀ v : Fin 3 → ℤ, v ≠ 0 → (∀ i, |(v i : ℝ)| ≤ H) →
      A ≤ |logLinear l (fun i => v i)|) :
    ∀ v : Fin 3 → ℤ, v ≠ 0 → ∃ i, 6 < U * |slabNormalize l L₀ L₁ W (fun j => v j) i| := by
  intro v hv
  by_contra! h
  have hb (i : Fin 3) : |slabNormalize l L₀ L₁ W (fun j => v j) i| ≤ 6 / U :=
    (le_div_iff₀ hU).mpr (by rw [mul_comm]; exact h i)
  have hv₀ : |(v 0 : ℝ)| ≤ (6 / U) * L₀ := (div_le_iff₀ hL₀).mp (by
    simpa [slabNormalize, abs_div, abs_of_pos hL₀] using hb 0)
  have hv₁ : |(v 1 : ℝ)| ≤ (6 / U) * L₁ := (div_le_iff₀ hL₁).mp (by
    simpa [slabNormalize, abs_div, abs_of_pos hL₁] using hb 1)
  have hW' : |logLinear l (fun i => v i)| ≤ (6 / U) * W := (div_le_iff₀ hW).mp (by
    simpa [slabNormalize, abs_div, abs_of_pos hW] using hb 2)
  have hv₂ : |(v 2 : ℝ)| ≤ H := by
    have heq : l 2 * (v 2 : ℝ) = logLinear l (fun i => v i) - (l 0 * v 0 + l 1 * v 1) := by
      unfold logLinear
      ring
    have ht : |l 2 * (v 2 : ℝ)| ≤ (6 / U) * (W + l 0 * L₀ + l 1 * L₁) := by
      rw [heq]
      calc
        _ ≤ |logLinear l (fun i => v i)| + |l 0 * (v 0 : ℝ) + l 1 * (v 1 : ℝ)| := abs_sub ..
        _ ≤ (6 / U) * W + (|l 0 * (v 0 : ℝ)| + |l 1 * (v 1 : ℝ)|) :=
          (add_le_add) hW' (abs_add_le ..)
        _ ≤ (6 / U) * W + (l 0 * ((6 / U) * L₀) + l 1 * ((6 / U) * L₁)) := by
          simp only [abs_mul, abs_of_pos (hl 0), abs_of_pos (hl 1)]
          exact add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left hv₀ (hl 0).le)
            (mul_le_mul_of_nonneg_left hv₁ (hl 1).le))
        _ = _ := by ring
    rw [abs_mul, abs_of_pos (hl 2), mul_comm] at ht
    exact ((le_div_iff₀ (hl 2)).mpr ht).trans hH₂
  have hvH : ∀ i, |(v i : ℝ)| ≤ H := by
    intro i
    fin_cases i
    · exact hv₀.trans hH₀
    · exact hv₁.trans hH₁
    · exact hv₂
  exact (not_lt_of_ge (hsep v hv hvH)) (hW'.trans_lt hsmall)

theorem plane_threshold_from_cross_exclusion (l : Fin 3 → ℝ) {L₀ L₁ W U : ℝ}
    (hU : 0 < U)
    (hexclude : ∀ v w : Fin 3 → ℤ,
      (∀ i, |cross (slabNormalize l L₀ L₁ W (fun j => v j))
        (slabNormalize l L₀ L₁ W (fun j => w j)) i| ≤ 64 / U) →
      cross (fun j => v j) (fun j => w j) = 0) :
    ∀ v w : Fin 3 → ℤ, cross (fun j => v j) (fun j => w j) ≠ 0 → ∃ i,
      64 < U * |cross (slabNormalize l L₀ L₁ W (fun j => v j))
        (slabNormalize l L₀ L₁ W (fun j => w j)) i| := by
  intro v w hne
  by_contra! h
  apply hne (hexclude v w ?_)
  intro i
  apply (le_div_iff₀ hU).mpr
  rw [mul_comm]
  exact h i

theorem reciprocal_slab_population (l : Fin 3 → ℝ) (hl : ∀ i, 0 < l i)
    {L₀ L₁ W U H₁ H₂ A ε εpair E lref α : ℝ}
    {a b c D rᵢ sᵢ rⱼ sⱼ : ℤ} (s : ConvergentScale α)
    (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hW : 0 < W) (hU : 1 < U)
    (hvolume : 1000 * (L₀ * L₁ * W) / l 2 < U)
    (hstep₀ : (6 / U) * L₀ ≤ H₁) (hstep₁ : (6 / U) * L₁ ≤ H₁)
    (hstep₂ : (6 / U) * (W + l 0 * L₀ + l 1 * L₁) / l 2 ≤ H₁)
    (hsmall : (6 / U) * W < A)
    (hsep : ∀ v : Fin 3 → ℤ, v ≠ 0 → (∀ i, |(v i : ℝ)| ≤ H₁) →
      A ≤ |logLinear l (fun i => v i)|)
    (hrel : (a : ℝ) / l 1 + (b : ℝ) / l 2 + (c : ℝ) / l 0 = 0)
    (hcst : a * b * c ≠ 0)
    (hC₂ : (64 / U) * (L₀ * L₁) ≤ H₂)
    (hC₁ : (l 1 / l 2) * ((64 / U) * (L₀ * L₁)) + (64 / U) * (L₀ * W) / l 2 ≤ H₂)
    (hC₀ : (l 0 / l 2) * ((64 / U) * (L₀ * L₁)) + (64 / U) * (L₁ * W) / l 2 ≤ H₂)
    (hres₁ : (64 / U) * (L₀ * W) / l 2 ≤ εpair) (hpair : εpair ≤ ε)
    (hres₀ : (64 / U) * (L₁ * W) / l 2 ≤ ε)
    (hε : ε < 1) (hE : 0 ≤ E)
    (hεcoef : 2 * |(b : ℝ)| * ε ≤ |(a : ℝ) + (b : ℝ) * (l 1 / l 2)|)
    (hsize : |((a * b * c : ℤ) : ℝ)| * H₂ <
      (|(a : ℝ) + (b : ℝ) * (l 1 / l 2)| / (2 * (l 1 / l 2 + 1))) * E^2)
    (hround : ε * H₂ * (|(b : ℝ)| + |(c : ℝ)| + |(a : ℝ) + (b : ℝ) * (l 1 / l 2)|) < 1)
    (hD : D ≠ 0) (href : 0 < lref)
    (hri : (D : ℝ) * (lref / l 1) = rᵢ + (sᵢ : ℝ) * α)
    (hrj : (D : ℝ) * (lref / l 2) = rⱼ + (sⱼ : ℝ) * α)
    (hEsize : E * (|(sᵢ : ℝ)| + |(sⱼ : ℝ)|) < s.denominator)
    (hgap : εpair < ((1 / (2 * (s.denominator : ℝ))) / |(D : ℝ) * lref / (l 1 * l 2)|) / l 2)
    (hnozero : ∀ x y : ℤ, y ≠ 0 → (x : ℝ) * l 2 - (y : ℝ) * l 1 ≠ 0)
    (S : Finset (Fin 3 → ℤ))
    (hS : ∀ x y, x ∈ S → y ∈ S → ∀ i, |slabNormalize l L₀ L₁ W (fun j => (x j - y j : ℤ)) i| ≤ 1) :
    (S.card : ℝ) < U := by
  have hU₀ := zero_lt_one.trans hU
  refine slab_card_lt_of_rank_thresholds l hL₀ hL₁ hW (hl 2) hU hvolume
    (line_threshold_from_log_separation l hl hL₀ hL₁ hW hU₀ hstep₀ hstep₁ hstep₂ hsmall hsep) ?_ S hS
  apply plane_threshold_from_cross_exclusion l hU₀
  intro v w hpack
  refine packing_cross_excluded l hl v w hL₀ hL₁ hW hrel hcst hpack hC₂ hC₁ hC₀ hres₁ hpair hres₀
    hε hgap hE hεcoef hsize hround ?_
  intro x y hy hh
  exact (normalized_pair_separation s (hl 1) (hl 2) href hD hri hrj hEsize hh (hnozero x y hy)).le

end Erdos269Proof.DependentTriple

end

/- Inlined local module DependentTripleSlabScales. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The power schedule for the narrow slab and the slab with one short ordinary coordinate. -/

namespace Erdos269Proof.DependentTriple

open Filter

private theorem reciprocal_slab_step_identities (l : Fin 3 → ℝ) {C N u w ν : ℝ}
    (hC : 0 < C) (hN : 1 < N) (hu : u ≤ 1) (hw : w ≤ u) :
    let A₁ := 6 * C
    let A₂ := 64 * C^2
    let J := A₂ / l 2
    let U := N^(1 - ν)
    let L₀ := C * N^u
    let L₁ := C * N
    let W := C * N^w
    let ε := J * N^(w + ν)
    let εpair := J * N^(u + w - 1 + ν)
    L₀ * L₁ = C^2 * N^(u + 1) ∧
    (6 / U) * L₀ ≤ A₁ * N^ν ∧
    (6 / U) * L₁ = A₁ * N^ν ∧
    (6 / U) * W = A₁ * N^(w - 1 + ν) ∧
    (6 / U) * W ≤ A₁ * N^ν ∧
    (64 / U) * (L₀ * L₁) = A₂ * N^(u + ν) ∧
    (64 / U) * (L₀ * W) / l 2 = εpair ∧
    (64 / U) * (L₁ * W) / l 2 = ε := by
  intro A₁ A₂ J U L₀ L₁ W ε εpair
  have hN' : 0 < N := zero_lt_one.trans hN
  have hA₁ : 0 < A₁ := by positivity
  have hp (a b : ℝ) (h : a ≤ b) : N^a ≤ N^b := Real.rpow_le_rpow_of_exponent_le hN.le h
  have hscale (x y v : ℝ) : (x / U) * (y * N^v) = x * y * N^(v - (1 - ν)) := by
    dsimp [U]
    rw [Real.rpow_sub hN' v (1 - ν)]
    ring
  have hLprod : L₀ * L₁ = C^2 * N^(u + 1) := by
    dsimp [L₀, L₁]
    rw [Real.rpow_add hN', Real.rpow_one]
    ring
  have hWprod₀ : L₀ * W = C^2 * N^(u + w) := by
    dsimp [L₀, W]
    rw [Real.rpow_add hN']
    ring
  have hWprod₁ : L₁ * W = C^2 * N^(1 + w) := by
    dsimp [L₁, W]
    rw [Real.rpow_add hN', Real.rpow_one]
    ring
  have hstep₀ : (6 / U) * L₀ ≤ A₁ * N^ν := by
    dsimp [L₀]
    rw [hscale]
    exact mul_le_mul_of_nonneg_left (hp _ _ (by linarith only [hu, hw])) hA₁.le
  have hstep₁ : (6 / U) * L₁ = A₁ * N^ν := by
    have hL : L₁ = C * N^(1 : ℝ) := by simp [L₁]
    rw [hL, hscale]
    congr 1
    congr 1
    ring
  have hstepW : (6 / U) * W = A₁ * N^(w - 1 + ν) := by
    dsimp [W]
    rw [hscale]
    congr 1
    congr 1
    ring
  have hstepW' : (6 / U) * W ≤ A₁ * N^ν := by
    rw [hstepW]
    exact mul_le_mul_of_nonneg_left (hp _ _ (by linarith only [hu, hw])) hA₁.le
  have hdet₂ : (64 / U) * (L₀ * L₁) = A₂ * N^(u + ν) := by
    rw [hLprod, hscale]
    congr 1
    congr 1
    ring
  have hres₀ : (64 / U) * (L₁ * W) / l 2 = ε := by
    rw [hWprod₁, hscale]
    have hex : (1 + w) - (1 - ν) = w + ν := by ring
    rw [hex]
    dsimp [ε, J, A₂]
    ring
  have hres₁ : (64 / U) * (L₀ * W) / l 2 = εpair := by
    rw [hWprod₀, hscale]
    have hex : (u + w) - (1 - ν) = u + w - 1 + ν := by ring
    rw [hex]
    dsimp [εpair, J, A₂]
    ring
  exact ⟨hLprod, hstep₀, hstep₁, hstepW, hstepW', hdet₂, hres₁, hres₀⟩

private theorem reciprocal_slab_cross_height {R A J X Y K : ℝ}
    (hX : 0 ≤ X) (hY : Y ≤ J * X) (hK : R * A + J ≤ K) :
    R * (A * X) + Y ≤ K * X := by
  calc
    R * (A * X) + Y ≤ R * (A * X) + J * X := add_le_add le_rfl hY
    _ = (R * A + J) * X := by ring
    _ ≤ K * X := mul_le_mul_of_nonneg_right hK hX

private theorem reciprocal_slab_scales_at (l : Fin 3 → ℝ) (hl : ∀ i, 0 < l i)
    {a b c D rᵢ sᵢ rⱼ sⱼ : ℤ} {α lref κ cOrd C u w ν : ℝ}
    (hrel : (a : ℝ) / l 1 + (b : ℝ) / l 2 + (c : ℝ) / l 0 = 0)
    (hcst : a * b * c ≠ 0) (hD : D ≠ 0) (href : 0 < lref)
    (hri : (D : ℝ) * (lref / l 1) = rᵢ + (sᵢ : ℝ) * α)
    (hrj : (D : ℝ) * (lref / l 2) = rⱼ + (sⱼ : ℝ) * α)
    (hOrd : 0 < cOrd) (hC : 0 < C)
    (hsep : ∀ H : ℝ, 1 ≤ H → ∀ v : Fin 3 → ℤ, v ≠ 0 → (∀ i, |(v i : ℝ)| ≤ H) →
      cOrd * H^(-κ) ≤ |logLinear l (fun i => v i)|)
    (hnozero : ∀ x y : ℤ, y ≠ 0 → (x : ℝ) * l 2 - (y : ℝ) * l 1 ≠ 0)
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (hu : u ≤ 1) (hw : w ≤ u)
    (hheight : 0 ≤ u + ν) (hsq : u + ν < 2) (hround : u + w + 2 * ν < 0)
    (hline : w - 1 + ν < -κ * ν) :
    let A₁ := 6 * C
    let A₂ := 64 * C^2
    let R₀ := l 0 / l 2
    let R₁ := l 1 / l 2
    let J := A₂ / l 2
    let K₁ := 1 + A₁ + A₁ * (1 + l 0 + l 1) / l 2
    let K₂ := A₂ + R₀ * A₂ + R₁ * A₂ + J
    let V := |(a : ℝ) + (b : ℝ) * R₁|
    let δ := V / (2 * (R₁ + 1))
    let Z := |(sᵢ : ℝ)| + |(sⱼ : ℝ)|
    let γ := 1 / (2 * (1 + Z))
    let factor := |(D : ℝ) * lref / (l 1 * l 2)|
    let gap := 1 / (2 * factor * l 2)
    ∀ N : ℝ, 1 < N →
    ((1000 * C^3 / l 2) * N^(u+1+w) < 1 * N^(1-ν)) →
    (J * N^(w+ν) < 1 * N^(0 : ℝ)) →
    ((2 * |(b : ℝ)| * J) * N^(w+ν) < V * N^(0 : ℝ)) →
    (J * N^(u+w-1+ν) < gap * N^(-1 : ℝ)) →
    ((|((a * b * c : ℤ) : ℝ)| * K₂) * N^(u+ν) < (δ * γ^2) * N^(2 : ℝ)) →
    ((J * K₂ * (|(b : ℝ)| + |(c : ℝ)| + V)) * N^((w+ν)+(u+ν)) < 1 * N^(0 : ℝ)) →
    (A₁ * N^(w-1+ν) < (cOrd * K₁^(-κ)) * N^(-κ*ν)) →
    ∀ s : ConvergentScale α, (s.denominator : ℝ) = N →
      ∀ S : Finset (Fin 3 → ℤ),
        (∀ x y, x ∈ S → y ∈ S → ∀ i,
          |slabNormalize l (C * N^u) (C * N) (C * N^w) (fun j => (x j - y j : ℤ)) i| ≤ 1) →
        (S.card : ℝ) < N^(1 - ν) := by
  intro A₁ A₂ R₀ R₁ J K₁ K₂ V δ Z γ factor gap N hN hNv hNe hNec hNg hNsq hNr hNs
  have hA₁ : 0 < A₁ := by positivity
  have hA₂ : 0 < A₂ := by positivity
  have hR₀ : 0 < R₀ := div_pos (hl 0) (hl 2)
  have hR₁ : 0 < R₁ := div_pos (hl 1) (hl 2)
  have hJ : 0 < J := div_pos hA₂ (hl 2)
  have hAterm : 0 ≤ A₁ * (1 + l 0 + l 1) / l 2 :=
    div_nonneg (mul_nonneg hA₁.le (by linarith only [hl 0, hl 1])) (hl 2).le
  have hK₁ : 1 ≤ K₁ := by
    dsimp [K₁]
    linarith only [hA₁, hAterm]
  have hA₁K : A₁ ≤ K₁ := by
    dsimp [K₁]
    linarith only [hAterm]
  have hK₁' : 0 < K₁ := zero_lt_one.trans_le hK₁
  have hcZ : c ≠ 0 := fun h => hcst (by simp [h])
  have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hcZ
  have hV : 0 < V := by
    apply abs_pos.mpr
    intro h
    have he := reference_ratio_affine (hl 1).ne' (hl 2).ne' (hl 0).ne' hrel
    change (a : ℝ) + (b : ℝ) * (l 1 / l 2) = 0 at h
    exact (mul_ne_zero hcR (div_pos (hl 1) (hl 0)).ne') (by linarith)
  have hδ : 0 < δ := by positivity
  have hZ : 0 ≤ Z := by positivity
  have hγ : 0 < γ := by positivity
  have hf : 0 < factor := abs_pos.mpr (div_ne_zero
    (mul_ne_zero (by exact_mod_cast hD) href.ne') (mul_ne_zero (hl 1).ne' (hl 2).ne'))
  have hgap : 0 < gap := one_div_pos.mpr (mul_pos (mul_pos (by norm_num) hf) (hl 2))
  intro s hNden S hS
  have hN' : 0 < N := zero_lt_one.trans hN
  let U := N^(1 - ν)
  let L₀ := C * N^u
  let L₁ := C * N
  let W := C * N^w
  let H₁ := K₁ * N^ν
  let H₂ := K₂ * N^(u + ν)
  let ε := J * N^(w + ν)
  let εpair := J * N^(u + w - 1 + ν)
  let E := γ * N
  have hU : 1 < U := Real.one_lt_rpow hN (by linarith only [hν₁])
  have hL₀ : 0 < L₀ := by positivity
  have hL₁ : 0 < L₁ := by positivity
  have hW : 0 < W := by positivity
  have hp (a b : ℝ) (h : a ≤ b) : N^a ≤ N^b := Real.rpow_le_rpow_of_exponent_le hN.le h
  have hstep :
      L₀ * L₁ = C^2 * N^(u + 1) ∧
      (6 / U) * L₀ ≤ A₁ * N^ν ∧
      (6 / U) * L₁ = A₁ * N^ν ∧
      (6 / U) * W = A₁ * N^(w - 1 + ν) ∧
      (6 / U) * W ≤ A₁ * N^ν ∧
      (64 / U) * (L₀ * L₁) = A₂ * N^(u + ν) ∧
      (64 / U) * (L₀ * W) / l 2 = εpair ∧
      (64 / U) * (L₁ * W) / l 2 = ε :=
    reciprocal_slab_step_identities l hC hN hu hw
  obtain ⟨hLprod, hstep₀, hstep₁, hstepW, hstepW', hdet₂, hres₁, hres₀⟩ := hstep
  have hEsize : E * Z < N := by
    have hpro := (div_lt_iff₀ (by positivity : 0 < 2 * (1 + Z))).mpr
      (show Z < 1 * (2 * (1 + Z)) by linarith)
    have heq : E * Z = (Z / (2 * (1 + Z))) * N := by dsimp [E, γ]; ring
    rw [heq]
    simpa only [one_mul] using mul_lt_mul_of_pos_right hpro hN'
  refine reciprocal_slab_population l hl (H₁ := H₁) (H₂ := H₂) (A := (cOrd * K₁^(-κ)) * N^(-κ * ν))
    (ε := ε) (εpair := εpair) (E := E) s hL₀ hL₁ hW hU ?_ ?_ ?_ ?_ ?_ ?_ hrel hcst
    ?_ ?_ ?_ hres₁.le ?_ hres₀.le ?_ (by positivity : 0 ≤ E) ?_ ?_ ?_ hD href hri hrj ?_ ?_ hnozero S hS
  · have hv' : 1000 * (L₀ * L₁ * W) / l 2 = (1000 * C^3 / l 2) * N^(u + 1 + w) := by
      rw [hLprod, Real.rpow_add hN' (u + 1) w]
      dsimp [W]
      ring
    simpa only [hv', U, one_mul] using hNv
  · exact hstep₀.trans (mul_le_mul_of_nonneg_right hA₁K (Real.rpow_nonneg hN'.le _))
  · rw [hstep₁]
    exact mul_le_mul_of_nonneg_right hA₁K (Real.rpow_nonneg hN'.le _)
  · rw [mul_add, mul_add]
    have h₀ : (6 / U) * (l 0 * L₀) ≤ l 0 * (A₁ * N^ν) := calc
      _ = l 0 * ((6 / U) * L₀) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hstep₀ (hl 0).le
    have h₁ : (6 / U) * (l 1 * L₁) ≤ l 1 * (A₁ * N^ν) := calc
      _ = l 1 * ((6 / U) * L₁) := by ring
      _ ≤ _ := by rw [hstep₁]
    have hh := add_le_add (add_le_add hstepW' h₀) h₁
    refine (div_le_div_of_nonneg_right hh (hl 2).le).trans ?_
    have heq : (A₁ * N^ν + l 0 * (A₁ * N^ν) + l 1 * (A₁ * N^ν)) / l 2 =
        (A₁ * (1 + l 0 + l 1) / l 2) * N^ν := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right (by dsimp [K₁]; linarith only [hA₁]) (Real.rpow_nonneg hN'.le _)
  · rw [hstepW]
    exact hNs
  · intro v hvv hh
    have hH₁ : 1 ≤ H₁ := hK₁.trans (le_mul_of_one_le_right (zero_le_one.trans hK₁)
      (Real.one_le_rpow hN.le hν₀.le))
    have heq : cOrd * H₁^(-κ) = (cOrd * K₁^(-κ)) * N^(-κ * ν) := by
      dsimp [H₁]
      rw [Real.mul_rpow hK₁'.le (Real.rpow_nonneg hN'.le _), ← Real.rpow_mul hN'.le]
      rw [mul_comm ν]
      ring
    rw [← heq]
    exact hsep H₁ hH₁ v hvv hh
  · rw [hdet₂]
    exact mul_le_mul_of_nonneg_right (by
      dsimp [K₂]
      linarith only [hJ, mul_nonneg hR₀.le hA₂.le, mul_nonneg hR₁.le hA₂.le]) (Real.rpow_nonneg hN'.le _)
  · rw [hdet₂, hres₁]
    have he' : εpair ≤ J * N^(u + ν) :=
      mul_le_mul_of_nonneg_left (hp _ _ (by linarith only [hu, hw])) hJ.le
    exact reciprocal_slab_cross_height (Real.rpow_nonneg hN'.le _) he' (by
      dsimp [K₂]
      linarith only [hA₂.le, mul_nonneg hR₀.le hA₂.le])
  · rw [hdet₂, hres₀]
    have he' : ε ≤ J * N^(u + ν) :=
      mul_le_mul_of_nonneg_left (hp _ _ (by linarith only [hw])) hJ.le
    exact reciprocal_slab_cross_height (Real.rpow_nonneg hN'.le _) he' (by
      dsimp [K₂]
      linarith only [hA₂.le, mul_nonneg hR₁.le hA₂.le])
  · exact mul_le_mul_of_nonneg_left (hp _ _ (by linarith only [hu])) hJ.le
  · simpa only [ε, Real.rpow_zero, one_mul] using hNe
  · dsimp [ε]
    simpa only [mul_assoc, Real.rpow_zero, mul_one] using hNec.le
  · have hE' : E^2 = γ^2 * N^(2 : ℝ) := by dsimp [E]; rw [mul_pow, Real.rpow_two]
    change |((a * b * c : ℤ) : ℝ)| * H₂ < δ * E^2
    simpa only [hE', H₂, mul_assoc] using hNsq
  · let F := |(b : ℝ)| + |(c : ℝ)| + V
    change ε * H₂ * F < 1
    have heq : ε * H₂ * F = (J * K₂ * F) * N^((w + ν) + (u + ν)) := by
      dsimp only [ε, H₂]
      rw [Real.rpow_add hN' (w + ν) (u + ν)]
      ring
    rw [heq]
    simpa only [Real.rpow_zero, one_mul] using hNr
  · rw [hNden]
    exact hEsize
  · rw [hNden]
    have hg' : gap * N^(-1 : ℝ) = ((1 / (2 * N)) / factor) / l 2 := by
      rw [Real.rpow_neg_one]
      dsimp [gap]
      ring
    rw [← hg']
    exact hNg

theorem eventually_reciprocal_slab_scales (l : Fin 3 → ℝ) (hl : ∀ i, 0 < l i)
    {a b c D rᵢ sᵢ rⱼ sⱼ : ℤ} {α lref κ cOrd C u w ν : ℝ}
    (hrel : (a : ℝ) / l 1 + (b : ℝ) / l 2 + (c : ℝ) / l 0 = 0)
    (hcst : a * b * c ≠ 0) (hD : D ≠ 0) (href : 0 < lref)
    (hri : (D : ℝ) * (lref / l 1) = rᵢ + (sᵢ : ℝ) * α)
    (hrj : (D : ℝ) * (lref / l 2) = rⱼ + (sⱼ : ℝ) * α)
    (hOrd : 0 < cOrd) (hC : 0 < C)
    (hsep : ∀ H : ℝ, 1 ≤ H → ∀ v : Fin 3 → ℤ, v ≠ 0 → (∀ i, |(v i : ℝ)| ≤ H) →
      cOrd * H^(-κ) ≤ |logLinear l (fun i => v i)|)
    (hnozero : ∀ x y : ℤ, y ≠ 0 → (x : ℝ) * l 2 - (y : ℝ) * l 1 ≠ 0)
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (hu : u ≤ 1) (hw : w ≤ u)
    (hheight : 0 ≤ u + ν) (hsq : u + ν < 2) (hround : u + w + 2 * ν < 0)
    (hline : w - 1 + ν < -κ * ν) :
    ∀ᶠ N : ℝ in atTop, ∀ s : ConvergentScale α, (s.denominator : ℝ) = N →
      ∀ S : Finset (Fin 3 → ℤ),
        (∀ x y, x ∈ S → y ∈ S → ∀ i,
          |slabNormalize l (C * N^u) (C * N) (C * N^w) (fun j => (x j - y j : ℤ)) i| ≤ 1) →
        (S.card : ℝ) < N^(1 - ν) := by
  let A₁ := 6 * C
  let A₂ := 64 * C^2
  let R₀ := l 0 / l 2
  let R₁ := l 1 / l 2
  let J := A₂ / l 2
  let K₁ := 1 + A₁ + A₁ * (1 + l 0 + l 1) / l 2
  let K₂ := A₂ + R₀ * A₂ + R₁ * A₂ + J
  let V := |(a : ℝ) + (b : ℝ) * R₁|
  let δ := V / (2 * (R₁ + 1))
  let Z := |(sᵢ : ℝ)| + |(sⱼ : ℝ)|
  let γ := 1 / (2 * (1 + Z))
  let factor := |(D : ℝ) * lref / (l 1 * l 2)|
  let gap := 1 / (2 * factor * l 2)
  have hA₁ : 0 < A₁ := by positivity
  have hA₂ : 0 < A₂ := by positivity
  have hR₀ : 0 < R₀ := div_pos (hl 0) (hl 2)
  have hR₁ : 0 < R₁ := div_pos (hl 1) (hl 2)
  have hJ : 0 < J := div_pos hA₂ (hl 2)
  have hAterm : 0 ≤ A₁ * (1 + l 0 + l 1) / l 2 :=
    div_nonneg (mul_nonneg hA₁.le (by linarith only [hl 0, hl 1])) (hl 2).le
  have hK₁ : 1 ≤ K₁ := by
    dsimp [K₁]
    linarith only [hA₁, hAterm]
  have hA₁K : A₁ ≤ K₁ := by
    dsimp [K₁]
    linarith only [hAterm]
  have hK₁' : 0 < K₁ := zero_lt_one.trans_le hK₁
  have hcZ : c ≠ 0 := fun h => hcst (by simp [h])
  have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hcZ
  have hV : 0 < V := by
    apply abs_pos.mpr
    intro h
    have he := reference_ratio_affine (hl 1).ne' (hl 2).ne' (hl 0).ne' hrel
    change (a : ℝ) + (b : ℝ) * (l 1 / l 2) = 0 at h
    exact (mul_ne_zero hcR (div_pos (hl 1) (hl 0)).ne') (by linarith)
  have hδ : 0 < δ := by positivity
  have hZ : 0 ≤ Z := by positivity
  have hγ : 0 < γ := by positivity
  have hf : 0 < factor := abs_pos.mpr (div_ne_zero
    (mul_ne_zero (by exact_mod_cast hD) href.ne') (mul_ne_zero (hl 1).ne' (hl 2).ne'))
  have hgap : 0 < gap := one_div_pos.mpr (mul_pos (mul_pos (by norm_num) hf) (hl 2))
  have hvolₑ : u + 1 + w < 1 - ν := by linarith
  have hεₑ : w + ν < 0 := by linarith
  have hpairₑ : u + w - 1 + ν < -1 := by linarith
  have hv := eventually_const_mul_rpow_lt (A := 1000 * C^3 / l 2) hvolₑ (show (0 : ℝ) < 1 by norm_num)
  have he := eventually_const_mul_rpow_lt (A := J) hεₑ (show (0 : ℝ) < 1 by norm_num)
  have hec := eventually_const_mul_rpow_lt (A := 2 * |(b : ℝ)| * J) hεₑ hV
  have hg := eventually_const_mul_rpow_lt (A := J) hpairₑ hgap
  have hsq' := eventually_const_mul_rpow_lt (A := |((a * b * c : ℤ) : ℝ)| * K₂) hsq
    (show 0 < δ * γ^2 by positivity)
  have hr := eventually_const_mul_rpow_lt
    (A := J * K₂ * (|(b : ℝ)| + |(c : ℝ)| + V)) (show (w + ν) + (u + ν) < 0 by linarith)
    (show (0 : ℝ) < 1 by norm_num)
  have hs := eventually_const_mul_rpow_lt (A := A₁) hline (show 0 < cOrd * K₁^(-κ) by positivity)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hv, he, hec, hg, hsq', hr, hs] with N hN hNv hNe hNec hNg hNsq hNr hNs
  exact reciprocal_slab_scales_at l hl hrel hcst hD href hri hrj hOrd hC hsep hnozero
    hν₀ hν₁ hu hw hheight hsq hround hline N hN hNv hNe hNec hNg hNsq hNr hNs

theorem eventually_two_sparse_slabs (l : Fin 3 → ℝ) (hl : ∀ i, 0 < l i)
    {a b c D rᵢ sᵢ rⱼ sⱼ : ℤ} {α lref κ cOrd C b₀ : ℝ}
    (hrel : (a : ℝ) / l 1 + (b : ℝ) / l 2 + (c : ℝ) / l 0 = 0)
    (hcst : a * b * c ≠ 0) (hD : D ≠ 0) (href : 0 < lref)
    (hri : (D : ℝ) * (lref / l 1) = rᵢ + (sᵢ : ℝ) * α)
    (hrj : (D : ℝ) * (lref / l 2) = rⱼ + (sⱼ : ℝ) * α)
    (hOrd : 0 < cOrd) (hC : 0 < C)
    (hsep : ∀ H : ℝ, 1 ≤ H → ∀ v : Fin 3 → ℤ, v ≠ 0 → (∀ i, |(v i : ℝ)| ≤ H) →
      cOrd * H^(-κ) ≤ |logLinear l (fun i => v i)|)
    (hnozero : ∀ x y : ℤ, y ≠ 0 → (x : ℝ) * l 2 - (y : ℝ) * l 1 ≠ 0)
    (hb : 0 < b₀) (hb' : b₀ < 1 / 20) (hsmall : (κ + 1) * (b₀ / 10) < 1) :
    let ν := b₀ / 10
    ∀ᶠ N : ℝ in atTop,
      (∀ s : ConvergentScale α, (s.denominator : ℝ) = N → ∀ S : Finset (Fin 3 → ℤ),
        (∀ x y, x ∈ S → y ∈ S → ∀ i,
          |slabNormalize l (C * N) (C * N) (C * N^(-1 - b₀)) (fun j => (x j - y j : ℤ)) i| ≤ 1) →
        (S.card : ℝ) < N^(1 - ν)) ∧
      (∀ s : ConvergentScale α, (s.denominator : ℝ) = N → ∀ S : Finset (Fin 3 → ℤ),
        (∀ x y, x ∈ S → y ∈ S → ∀ i,
          |slabNormalize l (C * N^(1 - b₀)) (C * N) (C * N^(-1 + b₀ / 2)) (fun j => (x j - y j : ℤ)) i| ≤ 1) →
        (S.card : ℝ) < N^(1 - ν)) := by
  intro ν
  obtain ⟨⟨h₁sq, h₁round, _, _, h₁line⟩, ⟨h₂sq, h₂round, _, _, h₂line⟩⟩ := two_slab_exponent_margins hb hb' hsmall
  have hν₀ : 0 < ν := by dsimp [ν]; linarith
  have hν₁ : ν < 1 := by dsimp [ν]; linarith
  have hn := eventually_reciprocal_slab_scales l hl (u := 1) (w := -1 - b₀) (ν := ν)
    hrel hcst hD href hri hrj hOrd hC hsep hnozero hν₀ hν₁ le_rfl (by linarith)
    (by linarith) h₁sq (by dsimp [ν]; linarith only [h₁round]) (by dsimp [ν]; linarith only [h₁line])
  have hw := eventually_reciprocal_slab_scales l hl (u := 1 - b₀) (w := -1 + b₀ / 2) (ν := ν)
    hrel hcst hD href hri hrj hOrd hC hsep hnozero hν₀ hν₁ (by linarith) (by linarith)
    (by linarith) h₂sq (by dsimp [ν]; linarith only [h₂round]) (by dsimp [ν]; linarith only [h₂line])
  simpa only [Real.rpow_one] using hn.and hw

end Erdos269Proof.DependentTriple

end

/- Inlined local module DependentTripleSlabSupport. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Projecting the actual strict-count exceptions from the two sparse slabs. -/

namespace Erdos269Proof.DependentTriple

open scoped Classical

def SlabPopulationBound (l : Fin 3 → ℝ) (L₀ L₁ W U : ℝ) : Prop :=
  ∀ S : Finset (Fin 3 → ℤ),
    (∀ x y, x ∈ S → y ∈ S → ∀ i,
      |slabNormalize l L₀ L₁ W (fun j => (x j - y j : ℤ)) i| ≤ 1) → (S.card : ℝ) < U

theorem projected_slab_witness_bound (F : Finset ℤ) (row : Fin 3) (l : Fin 3 → ℝ)
    {L₀ L₁ W U c₀ c₁ t : ℝ} (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hW : 0 < W)
    (hslab : SlabPopulationBound l L₀ L₁ W U)
    (hwit : ∀ n ∈ F, ∃ x : Fin 3 → ℤ, x row = -n ∧
      (x 0 : ℝ) ∈ Set.Icc c₀ (c₀ + L₀) ∧ (x 1 : ℝ) ∈ Set.Icc c₁ (c₁ + L₁) ∧
      |logLinear l (fun i => x i) - t| ≤ W / 2) : (F.card : ℝ) < U := by
  classical
  have hw : ∀ n : F, ∃ x : Fin 3 → ℤ, x row = -(n : ℤ) ∧
      (x 0 : ℝ) ∈ Set.Icc c₀ (c₀ + L₀) ∧ (x 1 : ℝ) ∈ Set.Icc c₁ (c₁ + L₁) ∧
      |logLinear l (fun i => x i) - t| ≤ W / 2 := fun n => hwit n n.property
  choose x hx using hw
  have hi : Function.Injective x := by
    intro n m h
    apply Subtype.ext
    have he := congrArg (fun z : Fin 3 → ℤ => z row) h
    rw [(hx n).1, (hx m).1] at he
    exact neg_injective he
  let S := F.attach.map ⟨x, hi⟩
  have hcard : S.card = F.card := by simp [S]
  rw [← hcard]
  apply hslab S
  intro xa xb ha hb i
  obtain ⟨n, _, rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨m, _, rfl⟩ := Finset.mem_map.mp hb
  have h₀a := (hx n).2.1
  have h₀b := (hx m).2.1
  have h₁a := (hx n).2.2.1
  have h₁b := (hx m).2.2.1
  have hnorm (y z A : ℝ) (hA : 0 < A) (h : |y - z| ≤ A) : |(y - z) / A| ≤ 1 := by
    rw [abs_div, abs_of_pos hA]
    exact (div_le_iff₀ hA).mpr (by simpa only [one_mul] using h)
  fin_cases i
  · change |((x n 0 - x m 0 : ℤ) : ℝ) / L₀| ≤ 1
    push_cast
    exact hnorm _ _ L₀ hL₀ (abs_le.mpr ⟨by linarith only [h₀a.1, h₀b.2], by linarith only [h₀a.2, h₀b.1]⟩)
  · change |((x n 1 - x m 1 : ℤ) : ℝ) / L₁| ≤ 1
    push_cast
    exact hnorm _ _ L₁ hL₁ (abs_le.mpr ⟨by linarith only [h₁a.1, h₁b.2], by linarith only [h₁a.2, h₁b.1]⟩)
  · change |logLinear l (fun j => (x n j - x m j : ℤ)) / W| ≤ 1
    have heq : logLinear l (fun j => (x n j - x m j : ℤ)) =
        (logLinear l (fun i => x n i) - t) - (logLinear l (fun i => x m i) - t) := by
      simp only [logLinear, Int.cast_sub]
      ring
    rw [heq]
    exact hnorm _ _ W hW ((abs_sub ..).trans (by linarith [(hx n).2.2.2, (hx m).2.2.2]))

theorem narrow_support_card_lt (F : Finset ℤ) {l₀ l₁ l₂ L₀ L₁ W U n₀ t u ε T : ℝ}
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hW : 0 < W)
    (hslab : SlabPopulationBound ![l₀, l₁, l₂] L₀ L₁ W U)
    (hbase : ∀ n ∈ F, -(n : ℝ) ∈ Set.Icc n₀ (n₀ + L₀)) (hε : |ε| ≤ W / 2)
    (htime : ∀ n ∈ F, max ((n : ℝ) * l₀ + t + u) ((n : ℝ) * l₀ + t + u + ε) ≤ T)
    (hT : T ≤ L₁ * l₁) :
    let bad := F.filter (fun n : ℤ => ∃ a b : ℕ,
      min ((n : ℝ) * l₀ + t + u) ((n : ℝ) * l₀ + t + u + ε) ≤ (a : ℝ) * l₁ + (b : ℝ) * l₂ ∧
      (a : ℝ) * l₁ + (b : ℝ) * l₂ < max ((n : ℝ) * l₀ + t + u) ((n : ℝ) * l₀ + t + u + ε))
    (bad.card : ℝ) < U := by
  classical
  intro bad
  apply projected_slab_witness_bound bad 0 ![l₀, l₁, l₂] hL₀ hL₁ hW hslab (c₀ := n₀) (c₁ := 0) (t := t + u)
  intro n hn
  obtain ⟨hnF, a, b, hx⟩ := Finset.mem_filter.mp hn
  refine ⟨![-n, (a : ℤ), (b : ℤ)], rfl, ?_, ?_, ?_⟩
  · simpa using hbase n hnF
  · have ha : (a : ℝ) ≤ L₁ := by
      apply le_of_mul_le_mul_right _ hl₁
      have hh := hx.2.le.trans ((htime n hnF).trans hT)
      linarith only [hh, mul_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b) hl₂.le]
    have ha' : ((a : ℤ) : ℝ) ∈ Set.Icc (0 : ℝ) (0 + L₁) := by
      rw [Int.cast_natCast, zero_add]
      exact ⟨Nat.cast_nonneg _, ha⟩
    exact ha'
  · have hh := crossing_residual_bound hx
    have hre : (n : ℝ) * l₀ + t + u + ε - ((n : ℝ) * l₀ + t + u) = ε := by ring
    rw [hre] at hh
    refine le_trans ?_ hε
    have heq : logLinear ![l₀, l₁, l₂] (fun i => (![(-n), (a : ℤ), (b : ℤ)] i : ℝ)) - (t + u) =
        (a : ℝ) * l₁ + (b : ℝ) * l₂ - ((n : ℝ) * l₀ + t + u) := by
      simp [logLinear]
      ring
    rw [heq]
    exact hh

theorem wide_support_card_lt (F : Finset ℤ) {l₀ l₁ l₂ L₀ L₁ W U n₀ s₀ t ε : ℝ}
    (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hW : 0 < W)
    (hslab : SlabPopulationBound ![l₁, l₀, l₂] L₀ L₁ W U)
    (hbase : ∀ n ∈ F, -(n : ℝ) ∈ Set.Icc n₀ (n₀ + L₁))
    (hε : ε ≤ W / 2) :
    let bad := F.filter (fun n : ℤ => ∃ s k : ℤ, -(s : ℝ) ∈ Set.Icc s₀ (s₀ + L₀) ∧
      |(k : ℝ) * l₂ - ((n : ℝ) * l₀ + t + (s : ℝ) * l₁)| ≤ ε)
    (bad.card : ℝ) < U := by
  classical
  intro bad
  apply projected_slab_witness_bound bad 1 ![l₁, l₀, l₂] hL₀ hL₁ hW hslab (c₀ := s₀) (c₁ := n₀) (t := t)
  intro n hn
  obtain ⟨hnF, s, k, hs, hk⟩ := Finset.mem_filter.mp hn
  refine ⟨![-s, -n, k], rfl, ?_, ?_, ?_⟩
  · simpa using hs
  · simpa using hbase n hnF
  · have heq : logLinear ![l₁, l₀, l₂] (fun i => (![-s, -n, k] i : ℝ)) - t =
        (k : ℝ) * l₂ - ((n : ℝ) * l₀ + t + (s : ℝ) * l₁) := by
      simp [logLinear]
      ring
    rw [heq]
    exact hk.trans hε

end Erdos269Proof.DependentTriple

end

/- Inlined local module DependentTripleSparseDigits. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! At most four narrow slabs and four short-coordinate slabs support a third digit difference. -/

namespace Erdos269Proof.DependentTriple

open scoped Classical

private theorem union_population_le {I X : Type*} [DecidableEq X] (labels : Finset I)
    (family : I → Finset X) {U : ℝ} (hU : 0 ≤ U) {K : ℕ} (hcard : labels.card ≤ K)
    (h : ∀ i ∈ labels, ((family i).card : ℝ) ≤ U) : ((labels.biUnion family).card : ℝ) ≤ K * U := by
  have hsum : ((labels.biUnion family).card : ℝ) ≤ ∑ i ∈ labels, ((family i).card : ℝ) := by
    exact_mod_cast (Finset.card_biUnion_le : (labels.biUnion family).card ≤ ∑ i ∈ labels, (family i).card)
  calc
    _ ≤ ∑ i ∈ labels, U := hsum.trans (Finset.sum_le_sum h)
    _ = (labels.card : ℝ) * U := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hU

theorem third_difference_exception_card (F : Finset ℤ) {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {l₀ L M W₁ W₂ U a₀ T d e g : ℝ} {B C Eₚ E_q : ℤ}
    (hL : 0 < L) (hM : 0 < M) (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) (hU : 0 ≤ U)
    (hslab : SlabPopulationBound ![l₀, Real.log p, Real.log q] L L W₁ U)
    (hslabₚ : SlabPopulationBound ![Real.log p, l₀, Real.log q] M L W₂ U)
    (hslab_q : SlabPopulationBound ![Real.log q, l₀, Real.log p] M L W₂ U)
    (hbase : ∀ n ∈ F, -(n : ℝ) ∈ Set.Icc a₀ (a₀ + L))
    (hT : T ≤ L * Real.log p)
    (hcap : ∀ n ∈ F, ∀ u ∈ ({0, e, g, g + e} : Finset ℝ),
      max ((n : ℝ) * l₀ + u + d) ((n : ℝ) * l₀ + u + B * Real.log p + C * Real.log q) ≤ T)
    (hB : |(B : ℝ)| ≤ M / 2) (hC : |(C : ℝ)| ≤ M / 2)
    (hR : |(B : ℝ) * Real.log p + (C : ℝ) * Real.log q - d| ≤ W₁ / 2)
    (hEₚ : |e - (Eₚ : ℝ) * Real.log p| ≤ W₂ / 2) (hE_q : |e - (E_q : ℝ) * Real.log q| ≤ W₂ / 2)
    (hposₚ : ∀ n ∈ F, ∀ u ∈ ({0, e, g, g + e} : Finset ℝ), ∀ s : ℤ, min 0 B < s → s ≤ max 0 B →
      0 ≤ (n : ℝ) * l₀ + u + s * Real.log p ∧
      0 ≤ (n : ℝ) * l₀ + u + s * Real.log p + C * Real.log q)
    (hpos_q : ∀ n ∈ F, ∀ u ∈ ({0, e, g, g + e} : Finset ℝ), ∀ s : ℤ, min 0 C < s → s ≤ max 0 C →
      0 ≤ (n : ℝ) * l₀ + u + s * Real.log q) :
    ((F.filter (fun n : ℤ => delta g (delta e (delta d (count {p, q}))) ((n : ℝ) * l₀) ≠ 0)).card : ℝ) ≤
      8 * U := by
  let ℓ₁ := Real.log p
  let ℓ₂ := Real.log q
  let Rshifts : Finset ℝ := {0, e, g, g + e}
  let Tshifts : Finset ℝ := {0, g}
  let ε := (B : ℝ) * ℓ₁ + (C : ℝ) * ℓ₂ - d
  let N (u : ℝ) := F.filter (fun n : ℤ => ∃ a b : ℕ,
    min ((n : ℝ) * l₀ + u + d) ((n : ℝ) * l₀ + u + d + ε) ≤ (a : ℝ) * ℓ₁ + (b : ℝ) * ℓ₂ ∧
    (a : ℝ) * ℓ₁ + (b : ℝ) * ℓ₂ < max ((n : ℝ) * l₀ + u + d) ((n : ℝ) * l₀ + u + d + ε))
  let Wp (u : ℝ) := F.filter (fun n : ℤ => ∃ s k : ℤ,
    -(s : ℝ) ∈ Set.Icc (-M / 2) (-M / 2 + M) ∧ |(k : ℝ) * ℓ₂ - ((n : ℝ) * l₀ + u + (s : ℝ) * ℓ₁)| ≤ W₂ / 2)
  let Wq (u : ℝ) := F.filter (fun n : ℤ => ∃ s k : ℤ,
    -(s : ℝ) ∈ Set.Icc (-M / 2) (-M / 2 + M) ∧ |(k : ℝ) * ℓ₁ - ((n : ℝ) * l₀ + u + (s : ℝ) * ℓ₂)| ≤ W₂ / 2)
  have hℓ₁ : 0 < ℓ₁ := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hℓ₂ : 0 < ℓ₂ := Real.log_pos (by exact_mod_cast hq.one_lt)
  have heq (n : ℤ) (u : ℝ) : (n : ℝ) * l₀ + u + d + ε = (n : ℝ) * l₀ + u + B * ℓ₁ + C * ℓ₂ := by
    dsimp [ε]
    ring
  have hN (u : ℝ) (hu : u ∈ Rshifts) : ((N u).card : ℝ) ≤ U := by
    apply le_of_lt
    exact narrow_support_card_lt F hℓ₁ hℓ₂ hL hL hW₁ hslab hbase hR
      (t := u) (u := d) (by intro n hn; rw [heq]; exact hcap n hn u hu) hT
  have hWp (u : ℝ) : ((Wp u).card : ℝ) ≤ U :=
    (wide_support_card_lt F hM hL hW₂ hslabₚ hbase (t := u) (s₀ := -M/2) (ε := W₂/2) le_rfl).le
  have hWq (u : ℝ) : ((Wq u).card : ℝ) ≤ U :=
    (wide_support_card_lt F hM hL hW₂ hslab_q hbase (t := u) (s₀ := -M/2) (ε := W₂/2) le_rfl).le
  have hshort (Z s : ℤ) (hZ : |(Z : ℝ)| ≤ M/2) (hmin : min 0 Z < s) (hmax : s ≤ max 0 Z) :
      -(s : ℝ) ∈ Set.Icc (-M/2) (-M/2 + M) := by
    have h := abs_le.mp hZ
    by_cases hh : 0 ≤ Z
    · rw [min_eq_left hh] at hmin
      rw [max_eq_right hh] at hmax
      have h₀ : (0 : ℝ) ≤ s := by exact_mod_cast hmin.le
      have h₁ : (s : ℝ) ≤ Z := by exact_mod_cast hmax
      exact ⟨by linarith, by linarith⟩
    · have hh' := le_of_lt (lt_of_not_ge hh)
      rw [min_eq_right hh'] at hmin
      rw [max_eq_left hh'] at hmax
      have h₀ : (Z : ℝ) ≤ s := by exact_mod_cast hmin.le
      have h₁ : (s : ℝ) ≤ 0 := by exact_mod_cast hmax
      exact ⟨by linarith, by linarith⟩
  let Bad := (Rshifts.biUnion N) ∪ ((Tshifts.biUnion Wp) ∪ (Tshifts.biUnion Wq))
  have hBad : F.filter (fun n : ℤ => delta g (delta e (delta d (count {p, q}))) ((n : ℝ) * l₀) ≠ 0) ⊆ Bad := by
    intro n hn
    obtain ⟨hnF, hnz⟩ := Finset.mem_filter.mp hn
    obtain h | h | h := third_difference_support hp hq hpq (Eₚ := Eₚ) (E_q := E_q)
      (hposₚ n hnF) (hpos_q n hnF) hnz
    · obtain ⟨u, hu, a, b, h⟩ := h
      apply Finset.mem_union_left _
      apply Finset.mem_biUnion.mpr
      exact ⟨u, hu, Finset.mem_filter.mpr ⟨hnF, a, b, by rw [heq]; exact h⟩⟩
    · obtain ⟨u, hu, s, hs, ht, k, he⟩ := h
      apply Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
      exact Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_filter.mpr ⟨hnF, s, k, hshort B s hB hs ht, he.trans hE_q⟩⟩
    · obtain ⟨u, hu, s, hs, ht, k, he⟩ := h
      apply Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
      exact Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_filter.mpr ⟨hnF, s, k, hshort C s hC hs ht, he.trans hEₚ⟩⟩
  have hRcount : Rshifts.card ≤ 4 := by
    dsimp [Rshifts]
    exact (Finset.card_insert_le ..).trans (Nat.add_le_add_right
      ((Finset.card_insert_le ..).trans (Nat.add_le_add_right
        ((Finset.card_insert_le ..).trans_eq (by simp)) 1)) 1)
  have hTcount : Tshifts.card ≤ 2 := by
    dsimp [Tshifts]
    exact (Finset.card_insert_le ..).trans_eq (by simp)
  have hOne := union_population_le Rshifts N hU hRcount hN
  have hTwo := union_population_le Tshifts Wp hU hTcount (fun u _ => hWp u)
  have hThree := union_population_le Tshifts Wq hU hTcount (fun u _ => hWq u)
  have hcardR : (Bad.card : ℝ) ≤ ((Rshifts.biUnion N).card : ℝ) +
      (((Tshifts.biUnion Wp).card : ℝ) + ((Tshifts.biUnion Wq).card : ℝ)) := by
    have h := Finset.card_union_le (Rshifts.biUnion N) ((Tshifts.biUnion Wp) ∪ (Tshifts.biUnion Wq))
    have h' := Finset.card_union_le (Tshifts.biUnion Wp) (Tshifts.biUnion Wq)
    exact_mod_cast h.trans (Nat.add_le_add_left h' _)
  have hcount : (((F.filter (fun n : ℤ => delta g (delta e (delta d (count {p, q}))) ((n : ℝ) * l₀) ≠ 0)).card) : ℝ) ≤ Bad.card := by
    exact_mod_cast Finset.card_le_card hBad
  norm_num only [Nat.cast_ofNat] at hOne hTwo hThree
  linarith only [hcount, hcardR, hOne, hTwo, hThree]

end Erdos269Proof.DependentTriple

end

/- Inlined local module DependentTripleObservation. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! Turning uniform slab bounds into actual exceptional index sets on a linear time window. -/

namespace Erdos269Proof.DependentTriple

open Filter
open scoped Classical

theorem eventually_observed_third_difference_exceptions {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {α l₀ low high K b : ℝ} (hl₀ : 0 < l₀) (hK : 0 < K) (hhigh : low ≤ high)
    (hlow : 2*K + K*(Real.log p + Real.log q) < low) (hb : 0 < b)
    (hslabs : ∀ C : ℝ, 0 < C → ∀ᶠ N : ℝ in atTop,
      ∀ s : ConvergentScale α, (s.denominator : ℝ) = N →
      SlabPopulationBound ![l₀, Real.log p, Real.log q] (C*N) (C*N) (C*N^(-1-b)) (N^(1-b/10)) ∧
      SlabPopulationBound ![Real.log p, l₀, Real.log q] (C*N^(1-b)) (C*N) (C*N^(-1+b/2)) (N^(1-b/10)) ∧
      SlabPopulationBound ![Real.log q, l₀, Real.log p] (C*N^(1-b)) (C*N) (C*N^(-1+b/2)) (N^(1-b/10))) :
    ∀ᶠ N : ℝ in atTop, ∀ s : ConvergentScale α, (s.denominator : ℝ) = N → ∀ F : Finset ℤ,
      (∀ n ∈ F, low*N ≤ (n : ℝ)*l₀ ∧ (n : ℝ)*l₀ ≤ high*N) →
      ∀ d e g : ℝ, ∀ B C Eₚ E_q : ℤ,
      |d| ≤ K*N → |e| ≤ K*N → |g| ≤ K*N →
      |(B : ℝ)| ≤ K*N^(1-b) → |(C : ℝ)| ≤ K*N^(1-b) →
      |(B : ℝ) * Real.log p + (C : ℝ) * Real.log q - d| ≤ K*N^(-1-b) →
      |e - (Eₚ : ℝ) * Real.log p| ≤ K*N^(-1 : ℝ) → |e - (E_q : ℝ) * Real.log q| ≤ K*N^(-1 : ℝ) →
      ∃ bad : Finset ℤ, (bad.card : ℝ) ≤ 8 * N^(1-b/10) ∧
        ∀ n ∈ F, delta g (delta e (delta d (count {p,q}))) ((n : ℝ)*l₀) ≠ 0 → n ∈ bad := by
  let lₚ := Real.log p
  let lq := Real.log q
  have hlₚ : 0 < lₚ := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hlq : 0 < lq := Real.log_pos (by exact_mod_cast hq.one_lt)
  let D := high + 3*K + K*(lₚ + lq)
  have hlow₀ : 0 < low := (by positivity : 0 < 2*K + K*(lₚ + lq)).trans hlow
  have hhigh₀ := hlow₀.trans_le hhigh
  have hD : 0 < D := by dsimp [D]; positivity
  let A := 2*K + high/l₀ + D/lₚ + 1
  have hA : 0 < A := by dsimp [A]; positivity
  have hcapA : 2*K ≤ A := by dsimp [A]; linarith only [div_pos hhigh₀ hl₀, div_pos hD hlₚ]
  have hcapB : high/l₀ ≤ A := by dsimp [A]; linarith only [hK, (div_pos hD hlₚ)]
  have hcapD : D ≤ A*lₚ := (div_le_iff₀ hlₚ).mp (by dsimp [A]; linarith only [hK, div_pos hhigh₀ hl₀])
  filter_upwards [hslabs A hA, eventually_ge_atTop (1 : ℝ)] with N hslabsN hN
  intro s hs F hF d e g B C Eₚ E_q hd he hg hB hC hR hEp hEq
  obtain ⟨hslab, hslabₚ, hslab_q⟩ := hslabsN s hs
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  have hNpow : N^(1-b) ≤ N := by
    calc
      _ ≤ N^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN (by linarith only [hb])
      _ = _ := Real.rpow_one N
  have hNwide : N^(-1 : ℝ) ≤ N^(-1+b/2) := Real.rpow_le_rpow_of_exponent_le hN (by linarith only [hb])
  have hhalf : K ≤ A/2 := by linarith only [hcapA]
  have hB' := hB.trans (mul_le_mul_of_nonneg_left hNpow hK.le)
  have hC' := hC.trans (mul_le_mul_of_nonneg_left hNpow hK.le)
  have hshort (Z s : ℤ) (hZ : |(Z : ℝ)| ≤ K*N) (hmin : min 0 Z < s) (hmax : s ≤ max 0 Z) :
      |(s : ℝ)| ≤ K*N := by
    have hm : (min 0 (Z : ℝ)) ≤ s := by exact_mod_cast hmin.le
    have hM : (s : ℝ) ≤ max 0 (Z : ℝ) := by exact_mod_cast hmax
    have hKN : 0 ≤ K*N := by positivity
    have hZ' := abs_le.mp hZ
    exact abs_le.mpr ⟨(le_min (neg_nonpos.mpr hKN) hZ'.1).trans hm, hM.trans (max_le hKN hZ'.2)⟩
  have hu (u : ℝ) (hm : u ∈ ({0, e, g, g + e} : Finset ℝ)) : |u| ≤ 2*K*N := by
    have hKN : 0 ≤ K*N := by positivity
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · simpa only [abs_zero] using (by positivity : 0 ≤ 2*K*N)
    · linarith only [he, hKN]
    · linarith only [hg, hKN]
    · linarith only [abs_add_le g e, hg, he]
  let bad := F.filter (fun n : ℤ => delta g (delta e (delta d (count {p,q}))) ((n : ℝ)*l₀) ≠ 0)
  refine ⟨bad, ?_, fun n hn hz => Finset.mem_filter.mpr ⟨hn, hz⟩⟩
  have hcap : ∀ n ∈ F, ∀ u ∈ ({0, e, g, g+e} : Finset ℝ),
      max ((n : ℝ)*l₀ + u + d) ((n : ℝ)*l₀ + u + B*lₚ + C*lq) ≤ D*N := by
    intro n hn u hm
    have hz := (hF n hn).2
    have hU := (abs_le.mp (hu u hm)).2
    have hd' := (abs_le.mp hd).2
    have hBp := mul_le_mul_of_nonneg_right (abs_le.mp hB').2 hlₚ.le
    have hCq := mul_le_mul_of_nonneg_right (abs_le.mp hC').2 hlq.le
    have hsum : 0 ≤ K*N*(lₚ + lq) := by positivity
    have hKN : 0 ≤ K*N := by positivity
    dsimp [D]
    exact max_le (by linarith only [hz, hU, hd', hsum]) (by linarith only [hz, hU, hBp, hCq, hKN])
  have hposₚ : ∀ n ∈ F, ∀ u ∈ ({0, e, g, g+e} : Finset ℝ), ∀ s : ℤ,
      min 0 B < s → s ≤ max 0 B →
      0 ≤ (n : ℝ)*l₀ + u + s*lₚ ∧ 0 ≤ (n : ℝ)*l₀ + u + s*lₚ + C*lq := by
    intro n hn u hm s hs hs'
    have hz := (hF n hn).1
    have hU := (abs_le.mp (hu u hm)).1
    have hsₚ := mul_le_mul_of_nonneg_right (abs_le.mp (hshort B s hB' hs hs')).1 hlₚ.le
    have hCq := mul_le_mul_of_nonneg_right (abs_le.mp hC').1 hlq.le
    have hbottom := mul_le_mul_of_nonneg_right hlow.le hN₀.le
    have hq₀ : 0 ≤ K*N*lq := by positivity
    exact ⟨by linarith only [hz, hU, hsₚ, hbottom, hq₀], by linarith only [hz, hU, hsₚ, hbottom, hCq]⟩
  have hpos_q : ∀ n ∈ F, ∀ u ∈ ({0, e, g, g+e} : Finset ℝ), ∀ s : ℤ,
      min 0 C < s → s ≤ max 0 C → 0 ≤ (n : ℝ)*l₀ + u + s*lq := by
    intro n hn u hm s hs hs'
    have hz := (hF n hn).1
    have hU := (abs_le.mp (hu u hm)).1
    have hsq := mul_le_mul_of_nonneg_right (abs_le.mp (hshort C s hC' hs hs')).1 hlq.le
    have hbottom := mul_le_mul_of_nonneg_right hlow.le hN₀.le
    have hp₀ : 0 ≤ K*N*lₚ := by positivity
    linarith only [hz, hU, hsq, hbottom, hp₀]
  have hbase : ∀ n ∈ F, -(n : ℝ) ∈ Set.Icc (-(high*N/l₀)) (-(high*N/l₀) + A*N) := by
    intro n hn
    have hn₁ := (le_div_iff₀ hl₀).mpr (hF n hn).2
    have hn₀ : 0 ≤ (n : ℝ) := nonneg_of_mul_nonneg_left ((by positivity : 0 ≤ low*N).trans (hF n hn).1) hl₀
    have hNA := mul_le_mul_of_nonneg_right hcapB hN₀.le
    have heq : high / l₀ * N = high*N/l₀ := by ring
    rw [heq] at hNA
    exact ⟨neg_le_neg hn₁, by linarith only [hn₀, hNA]⟩
  have hTb : D*N ≤ (A*N)*lₚ := by
    have h := mul_le_mul_of_nonneg_right hcapD hN₀.le
    simpa only [mul_right_comm A] using h
  have hhalfMul (t : ℝ) (ht : 0 ≤ t) : K*t ≤ A*t/2 := by
    linarith only [mul_le_mul_of_nonneg_right hhalf ht]
  have hwide : K * N^(-1 : ℝ) ≤ A * N^(-1+b/2)/2 :=
    (mul_le_mul_of_nonneg_left hNwide hK.le).trans (hhalfMul _ (Real.rpow_nonneg hN₀.le _))
  exact third_difference_exception_card F hp hq hpq (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) hslab hslabₚ hslab_q hbase hTb hcap
    (hB.trans (hhalfMul _ (by positivity))) (hC.trans (hhalfMul _ (by positivity)))
    (hR.trans (hhalfMul _ (by positivity))) (hEp.trans hwide) (hEq.trans hwide) hposₚ hpos_q

end Erdos269Proof.DependentTriple

end

/- Inlined local module DependentTriplePrimeSlabs. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! The slab bounds for every coordinate ordering of an actual dependent prime triple. -/

namespace Erdos269Proof.DependentTriple

open Filter

theorem prime_dependent_slab_bounds (p : Fin 3 → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (a : Fin 3 → ℤ) (ha : ∃ i, a i ≠ 0)
    (hrel : (∑ i, (a i : ℝ) / Real.log (p i)) = 0) :
    ∃ c κ : ℝ, 0 < c ∧ 2 ≤ κ ∧ PrimeLogSeparation p c κ ∧
      ∀ b : ℝ, 0 < b → b < 1/20 → (κ + 1) * (b/10) < 1 → ∀ C : ℝ, 0 < C →
        ∀ᶠ N : ℝ in atTop, ∀ s : ConvergentScale (Real.log (p 0) / Real.log (p 1)),
          (s.denominator : ℝ) = N → ∀ π : Equiv.Perm (Fin 3),
          let l := fun i => Real.log (p (π i))
          (∀ S : Finset (Fin 3 → ℤ),
            (∀ x y, x ∈ S → y ∈ S → ∀ i,
              |slabNormalize l (C*N) (C*N) (C*N^(-1-b)) (fun j => (x j-y j : ℤ)) i| ≤ 1) →
            (S.card : ℝ) < N^(1-b/10)) ∧
          (∀ S : Finset (Fin 3 → ℤ),
            (∀ x y, x ∈ S → y ∈ S → ∀ i,
              |slabNormalize l (C*N^(1-b)) (C*N) (C*N^(-1+b/2)) (fun j => (x j-y j : ℤ)) i| ≤ 1) →
            (S.card : ℝ) < N^(1-b/10)) := by
  let l := fun i : Fin 3 => Real.log (p i)
  have hl (i : Fin 3) : 0 < l i := Real.log_pos (by exact_mod_cast (hp i).one_lt)
  have ha₀ : a 0 ≠ 0 ∨ a 1 ≠ 0 ∨ a 2 ≠ 0 := by
    obtain ⟨i, hi⟩ := ha
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
  have hrel₀ : (a 0 : ℝ) / l 0 + (a 1 : ℝ) / l 1 + (a 2 : ℝ) / l 2 = 0 := by
    simpa only [Fin.sum_univ_three, l] using hrel
  have hprod := reciprocal_triple_coefficients_nonzero (hp 0) (hp 1) (hp 2)
    (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide)) ha₀ hrel₀
  have hnonzero (i : Fin 3) : a i ≠ 0 := by
    fin_cases i
    · intro h
      change a 0 = 0 at h
      exact hprod (by simp [h])
    · intro h
      change a 1 = 0 at h
      exact hprod (by simp [h])
    · intro h
      change a 2 = 0 at h
      exact hprod (by simp [h])
  obtain ⟨c, κ, hc, _, hκ, hsep⟩ := exists_primeLogSeparation_exponent_ge hp hinj 2
  obtain ⟨r, t, haff⟩ := reciprocal_affine_clock_ratios l hl hrel₀
  refine ⟨c, κ, hc, hκ, hsep, ?_⟩
  intro b hb hb' hbκ C hC
  have hperm (π : Equiv.Perm (Fin 3)) :
      ∀ᶠ N : ℝ in atTop, ∀ s : ConvergentScale (l 0 / l 1), (s.denominator : ℝ) = N →
        (∀ S : Finset (Fin 3 → ℤ),
          (∀ x y, x ∈ S → y ∈ S → ∀ i,
            |slabNormalize (fun i => l (π i)) (C*N) (C*N) (C*N^(-1-b)) (fun j => (x j-y j : ℤ)) i| ≤ 1) →
          (S.card : ℝ) < N^(1-b/10)) ∧
        (∀ S : Finset (Fin 3 → ℤ),
          (∀ x y, x ∈ S → y ∈ S → ∀ i,
            |slabNormalize (fun i => l (π i)) (C*N^(1-b)) (C*N) (C*N^(-1+b/2)) (fun j => (x j-y j : ℤ)) i| ≤ 1) →
          (S.card : ℝ) < N^(1-b/10)) := by
    have hrelπ : (a (π 1) : ℝ) / l (π 1) + (a (π 2) : ℝ) / l (π 2) + (a (π 0) : ℝ) / l (π 0) = 0 := by
      have h := Equiv.sum_comp π (fun i => (a i : ℝ) / l i)
      simp only [Fin.sum_univ_three] at h
      linarith only [h, hrel₀]
    have hsepπ : ∀ H : ℝ, 1 ≤ H → ∀ v : Fin 3 → ℤ, v ≠ 0 → (∀ i, |(v i : ℝ)| ≤ H) →
        c * H^(-κ) ≤ |logLinear (fun i => l (π i)) (fun i => v i)| := by
      intro H hH v hv hbound
      let z := fun i => v (π.symm i)
      have hnonzero : ∃ i, z i ≠ 0 := by
        by_contra! hzero
        apply hv
        funext i
        simpa [z] using hzero (π i)
      have heq : primeLogForm p z = logLinear (fun i => l (π i)) (fun i => v i) := by
        unfold primeLogForm
        rw [← Equiv.sum_comp π]
        simp [z, logLinear, Fin.sum_univ_three, l, mul_comm, add_assoc]
      rw [← heq]
      exact hsep H hH z (fun i => hbound _) hnonzero
    have hpair : ∀ x y : ℤ, y ≠ 0 → (x : ℝ) * l (π 2) - (y : ℝ) * l (π 1) ≠ 0 := by
      intro x y hy h
      have hz := pair_log_coefficients_zero (hp (π 2)) (hp (π 1))
        (hinj.ne (π.injective.ne (by decide))) (u := x) (v := -y)
        (by simpa only [l, Int.cast_neg, neg_mul, sub_eq_add_neg] using h)
      exact hy (neg_eq_zero.mp hz.2)
    have h := eventually_two_sparse_slabs (fun i => l (π i)) (fun i => hl _)
      hrelπ (mul_ne_zero (mul_ne_zero (hnonzero _) (hnonzero _)) (hnonzero _)) (hnonzero 2) (hl 0)
      (haff (π 1)) (haff (π 2)) hc hC hsepπ hpair hb hb' hbκ
    filter_upwards [h] with N hN
    intro s hs
    exact ⟨hN.1 s hs, hN.2 s hs⟩
  have hh := eventually_all.mpr hperm
  filter_upwards [hh] with N hN s hs π
  exact hN π s hs

end Erdos269Proof.DependentTriple

end

/- Inlined local module DependentTriplePrimeObservation. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Convergent-scale sparse observations uniformly on every row of an actual prime triple. -/

namespace Erdos269Proof.DependentTriple

open Filter

theorem prime_dependent_observed_exception_bounds (p : Fin 3 → ℕ) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (a : Fin 3 → ℤ) (ha : ∃ i, a i ≠ 0)
    (hrel : (∑ i, (a i : ℝ) / Real.log (p i)) = 0) :
    ∃ c κ : ℝ, 0 < c ∧ 2 ≤ κ ∧ PrimeLogSeparation p c κ ∧
      ∀ b : ℝ, 0 < b → b < 1/20 → (κ + 1) * (b/10) < 1 →
      ∀ low high K : ℝ, 0 < K → low ≤ high →
      (∀ i j : Fin 3, 2*K + K*(Real.log (p i) + Real.log (p j)) < low) →
      ∀ᶠ N : ℝ in atTop, ∀ s : ConvergentScale (Real.log (p 0) / Real.log (p 1)),
      (s.denominator : ℝ) = N → ∀ π : Equiv.Perm (Fin 3), ∀ F : Finset ℤ,
      let l₀ := Real.log (p (π 0))
      let l₁ := Real.log (p (π 1))
      let l₂ := Real.log (p (π 2))
      (∀ n ∈ F, low*N ≤ (n : ℝ)*l₀ ∧ (n : ℝ)*l₀ ≤ high*N) →
      ∀ d e g : ℝ, ∀ B C E₁ E₂ : ℤ,
      |d| ≤ K*N → |e| ≤ K*N → |g| ≤ K*N →
      |(B : ℝ)| ≤ K*N^(1-b) → |(C : ℝ)| ≤ K*N^(1-b) →
      |(B : ℝ) * l₁ + (C : ℝ) * l₂ - d| ≤ K*N^(-1-b) →
      |e - (E₁ : ℝ) * l₁| ≤ K*N^(-1 : ℝ) → |e - (E₂ : ℝ) * l₂| ≤ K*N^(-1 : ℝ) →
      ∃ bad : Finset ℤ, (bad.card : ℝ) ≤ 8 * N^(1-b/10) ∧
        ∀ n ∈ F, delta g (delta e (delta d (count {p (π 1), p (π 2)}))) ((n : ℝ)*l₀) ≠ 0 → n ∈ bad := by
  obtain ⟨c, κ, hc, hκ, hsep, hslab⟩ := prime_dependent_slab_bounds p hp hinj a ha hrel
  refine ⟨c, κ, hc, hκ, hsep, ?_⟩
  intro b hb hb' hbκ low high K hK hhigh hlow
  classical
  have hrows (π : Equiv.Perm (Fin 3)) := eventually_observed_third_difference_exceptions
    (hp (π 1)) (hp (π 2)) (hinj.ne (π.injective.ne (by decide)))
    (l₀ := Real.log (p (π 0))) (Real.log_pos (by exact_mod_cast (hp (π 0)).one_lt))
    hK hhigh (hlow (π 1) (π 2)) hb (α := Real.log (p 0) / Real.log (p 1)) (by
      intro C hC
      filter_upwards [hslab b hb hb' hbκ C hC] with N hN
      intro s hs
      let σ₁ := Equiv.swap (0 : Fin 3) 1
      let σ₂ := (Equiv.swap (0 : Fin 3) 2).trans (Equiv.swap 0 1)
      have h₀ : (fun i => Real.log (p (π i))) = ![Real.log (p (π 0)), Real.log (p (π 1)), Real.log (p (π 2))] := by
        funext i
        fin_cases i <;> rfl
      have h₁ : (fun i => Real.log (p ((σ₁.trans π) i))) = ![Real.log (p (π 1)), Real.log (p (π 0)), Real.log (p (π 2))] := by
        funext i
        fin_cases i <;> rfl
      have h₂ : (fun i => Real.log (p ((σ₂.trans π) i))) = ![Real.log (p (π 2)), Real.log (p (π 0)), Real.log (p (π 1))] := by
        funext i
        fin_cases i <;> rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [← h₀]
        exact (hN s hs π).1
      · rw [← h₁]
        exact (hN s hs (σ₁.trans π)).2
      · rw [← h₂]
        exact (hN s hs (σ₂.trans π)).2)
  filter_upwards [eventually_all.mpr hrows] with N hN
  intro s hs π
  exact hN π s hs

end Erdos269Proof.DependentTriple

end
