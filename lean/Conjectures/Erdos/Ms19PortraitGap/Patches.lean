import Conjectures.Erdos.Ms19PortraitGap.Packet

/-! A finite set of logarithmic charts. For every valuation with residue
characteristic zero at least one of these charts has a unit argument and
its logarithmic Jacobian has the desired lower bound. -/

noncomputable section
namespace Portrait
open Cardinal
open scoped Classical

variable {K : Type} [Field K] {c z p : K} {D t n : ℕ}

def signedZ (c z p : K) (t n : ℕ) : K :=
  if t = 0 ∧ z = p then -jacZ c z p t n else jacZ c z p t n

def patches (c z p : K) (t n : ℕ) : Finset (K × K) :=
  let A := jacC c z p t n
  let W := signedZ c z p t n
  ({(c,A/c),(c-1,A/(c-1)),(z,W/z),(z-1,W/(z-1)),((p+1)/p,jacInf c z p t n)} :
    Finset (K × K)).filter (fun a => a.1 ≠ 0 ∧ a.2 ≠ 0)

lemma mem_patches {a : K × K} :
    a ∈ patches c z p t n ↔
    (a = (c,jacC c z p t n/c) ∨ a = (c-1,jacC c z p t n/(c-1)) ∨
     a = (z,signedZ c z p t n/z) ∨ a = (z-1,signedZ c z p t n/(z-1)) ∨
     a = ((p+1)/p,jacInf c z p t n)) ∧ a.1 ≠ 0 ∧ a.2 ≠ 0 := by
  simp only [patches,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]

lemma patches_nonempty [CharZero K] (ht : Transcendental ℚ c) (h : Marked c z p t n) :
    Nonempty ↥(patches c z p t n) :=
  ⟨⟨(c,jacC c z p t n/c),mem_patches.mpr ⟨Or.inl rfl,ht.ne_zero,
    div_ne_zero (jacC_ne ht h) ht.ne_zero⟩⟩⟩

variable (O : ValuationSubring K)

lemma translate_unit (x : K) (hx : O.valuation x ≤ 1) : O.valuation x = 1 ∨ O.valuation (x-1) = 1 := by
  rcases hx.eq_or_lt with e|e
  · exact Or.inl e
  right
  rw [O.valuation.map_sub_eq_of_lt_right (by rwa [map_one]),map_one]

lemma val_signedZ (c z p : K) (t n : ℕ) : O.valuation (signedZ c z p t n) = O.valuation (jacZ c z p t n) := by
  unfold signedZ
  split <;> simp

variable [CharZero (IsLocalRing.ResidueField O)] [CharZero K]

theorem good_patch (hK : #K ≤ ℵ₀) (ht : Transcendental ℚ c) (l : Length D t n)
    (h : Marked c z p t n) :
    ∃ a : ↥(patches c z p t n), O.valuation a.val.1 = 1 ∧
      O.valuation (packet n (it c p))^2 * max (O.valuation c) 1 ^ slope D n ≤ O.valuation a.val.2 ^ (2*width n) := by
  let P := O.valuation (packet n (it c p))^2 * max (O.valuation c) 1 ^ slope D n
  have hP : 0 < P := mul_pos
    (pow_pos (O.valuation.pos_iff.mpr (packet_nonzero ht h)) 2)
    (pow_pos (zero_lt_one.trans_le (le_max_right _ _)) _)
  have rn {j : K} (e : P ≤ O.valuation j ^ (2*width n)) : j ≠ 0 := by
    rintro rfl
    rw [map_zero,zero_pow (by have := width_pos n;omega)] at e
    exact hP.not_ge e
  have un {x : K} (hx : O.valuation x = 1) : x ≠ 0 := O.valuation.ne_zero_iff.mp (hx ▸ one_ne_zero)
  have div {j x : K} (hx : O.valuation x = 1) (e : P ≤ O.valuation j ^ (2*width n)) :
      P ≤ O.valuation (j/x) ^ (2*width n) := by rwa [map_div₀,hx,div_one]
  rcases le_or_gt (O.valuation c) 1 with hc|hc
  · have e := finite_slope (D := D) O hK h hc
    rw [← val_signedZ O] at e
    rcases le_total (O.valuation (signedZ c z p t n)) (O.valuation (jacC c z p t n)) with he|he
    · rw [max_eq_left he] at e
      rcases translate_unit O c hc with u|u
      · exact ⟨⟨_,mem_patches.mpr ⟨.inl rfl,un u,rn (div u e)⟩⟩,u,div u e⟩
      · exact ⟨⟨_,mem_patches.mpr ⟨.inr (.inl rfl),un u,rn (div u e)⟩⟩,u,div u e⟩
    · rw [max_eq_right he] at e
      rcases translate_unit O z (integral_orbit O.valuation h.bounded hc) with u|u
      · exact ⟨⟨_,mem_patches.mpr ⟨.inr (.inr (.inl rfl)),un u,rn (div u e)⟩⟩,u,div u e⟩
      · exact ⟨⟨_,mem_patches.mpr ⟨.inr (.inr (.inr (.inl rfl))),un u,rn (div u e)⟩⟩,u,div u e⟩
  · have u := polar_unit O.valuation h.cycleBound hc
    have e := pole_slope O l h hc
    exact ⟨⟨_,mem_patches.mpr ⟨.inr (.inr (.inr (.inr rfl))),un u,rn e⟩⟩,u,e⟩

end Portrait
end
