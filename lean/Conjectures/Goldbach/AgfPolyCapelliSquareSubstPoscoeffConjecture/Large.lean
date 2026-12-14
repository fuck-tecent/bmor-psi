import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Select
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.LargeDegree

/-! Large degrees. The binary sieve bounds are from PosSplit.LargeDegree.
The additional exceptional set injects into the odd-index coefficients. -/

namespace CapelliSplit
open Polynomial PosSplit Finset
open scoped Classical

private theorem firstProduct (u v : ℤ[X]) {k : ℕ} (hz : ∀ j < k, u.coeff j = 0) :
    (u*v).coeff k = u.coeff k * v.coeff 0 := by
  rw [coeff_mul, Finset.sum_eq_single (k,0)]
  · rintro ⟨i,j⟩ hij hne
    have he : i+j = k := mem_antidiagonal.mp hij
    have hi : i < k := by
      by_contra h
      exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
    exact mul_eq_zero_of_left (hz i hi) _
  · exact fun h => (h (mem_antidiagonal.mpr (Nat.add_zero k))).elim

private def oddPart (n : ℕ) (G : R) : Fin (n/2+1) → F := fun i => G.coeff (2*i.val+1)

private theorem determined {f : ℤ[X]} {G J : R} {n : ℕ}
    (hn : 4 ≤ n) (hf : Good f n) (hG : Usable f n G) (hJ : Usable f n J)
    (hc : Compatible G J) (ho : oddPart n G = oddPart n J) : G = J := by
  let u := f - liftH f n G
  let v := f - liftH f n J
  have hu : red u = G := red_complement (by omega) hf hG.1
  have hv : red v = J := red_complement (by omega) hf hJ.1
  have h0 : u.coeff 0 = v.coeff 0 := by
    simp only [u,v,coeff_sub,coeff_liftH _ _ _ (Nat.zero_le n),liftAt,ite_true]
  have hu0 : ¬ (2:ℤ) ∣ u.coeff 0 := by
    have h01 := prime_zero (by omega : 2 ≤ n) hG.1
    rw [← hu,coeff_red] at h01
    intro hz
    have hw := (ZMod.intCast_zmod_eq_zero_iff_dvd (u.coeff 0) 2).mpr hz
    exact zero_ne_one (hw.symm.trans h01)
  suffices u = v by rw [← hu, ← hv, this]
  ext k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : n < k
    · have hdu := candidateDegree (liftCandidate hn hf hG) hf
      have hdv := candidateDegree (liftCandidate hn hf hJ) hf
      exact (coeff_eq_zero_of_natDegree_lt (hdu.trans_lt hk)).trans
        (coeff_eq_zero_of_natDegree_lt (hdv.trans_lt hk)).symm
    have hclose : |u.coeff k - v.coeff k| ≤ 1 := by
      have hx := abs_le.mp (liftNear f n G J k (by omega))
      rw [abs_le]
      simp only [u,v,coeff_sub]
      omega
    by_cases hke : Even k
    · obtain ⟨i,rfl⟩ := hke
      by_cases hi : i = 0
      · simpa [hi] using h0
      have hgi : G.coeff i = J.coeff i := by
        rw [← hu,← hv,coeff_red,coeff_red,ih i (by omega)]
      have hmod := hc u v hu hv i hgi
      have hp : (4:ℤ) ∣ ((u-v)*(u+v)).coeff (i+i) := by
        rw [mul_comm (u-v),← sq_sub_sq,← two_mul, coeff_sub]
        exact Int.modEq_iff_dvd.mp hmod.symm
      rw [firstProduct _ _ (fun j hj => by rw [coeff_sub, ih j hj, sub_self]),coeff_sub,
        coeff_add,← h0,← two_mul (u.coeff 0)] at hp
      have htwo : (2:ℤ) ∣ (u.coeff (i+i) - v.coeff (i+i))*u.coeff 0 := by
        apply (mul_dvd_mul_iff_left (by decide : (2:ℤ) ≠ 0)).mp
        rw [← mul_assoc, mul_comm 2 (u.coeff _ - v.coeff _), mul_assoc]
        exact hp
      have hdiff := ((Int.prime_iff_natAbs_prime.mpr (by decide) :
        Prime (2:ℤ)).dvd_or_dvd htwo).resolve_right hu0
      have := abs_le.mp hclose
      omega
    · obtain ⟨i,rfl⟩ := Nat.not_even_iff_odd.mp hke
      have hgi : G.coeff (2*i+1) = J.coeff (2*i+1) :=
        congrFun ho ⟨i,by omega⟩
      have hmod : ((2:ℕ):ℤ) ∣ u.coeff (2*i+1) - v.coeff (2*i+1) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, ← coeff_red, ← coeff_red,
          hu,hv,hgi,sub_self]
      norm_num at hmod
      have := abs_le.mp hclose
      omega

private theorem exp_gap (n : ℕ) (hn : 128 ≤ n) :
    (2:ℝ)^(n/2+1)+1 < (1/1000:ℝ) * 2^n / n := by
  have hb (k : ℕ) (hk : 64 ≤ k) : 10000*(k+1) < 2^k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [pow_succ]; omega
  have hpow := hb (n/2) (by omega)
  have h' : 1000*n*(2^(n/2+1)+1) < 2^n := by
    have ha : 1000*n*3 < 2^(n/2) := by omega
    have hpos : 0 < 2^(n/2) := by positivity
    calc
      _ ≤ 1000*n*3*2^(n/2) := by
        rw [mul_assoc (1000*n) 3, pow_succ]
        exact Nat.mul_le_mul_left _ (by omega)
      _ < 2^(n/2)*2^(n/2) := Nat.mul_lt_mul_of_pos_right ha hpos
      _ ≤ 2^n := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have h'' : 1000*(n:ℝ)*(2^(n/2+1)+1) < 2^n := by exact_mod_cast h'
  rw [lt_div_iff₀ (by exact_mod_cast (show 0 < n by omega))]
  linarith

theorem largeStrong {n : ℕ} (hn : 128 ≤ n) {f : Polynomial ℤ} (hf : Good f n)
    (hs : ∃ k ≤ n, f.coeff k ≤ 6) : Solved f n := by
  obtain ⟨a,b,ha,hb,hab,h⟩ := good_pair (red f) n
  have hd : (red f).natDegree ≤ n := natDegree_map_le.trans hf.1.le
  let A := pairBase n a b
  let B := A.filter (fun G => badRev (red f - G))
  let C := A.filter (fun G => (liftH f n G).eval (-1) = 0)
  let D := A.filter (fun G => (liftH f n G).reverse = liftH f n G)
  have hA := pairBase_lower (show 64 ≤ n by omega) ha hb hab
  have hB := badRev_bound_of_upper (fun hn hm b => small_prime_upper hn hm b) hn hd h
  have hC := badEval_bound128 f hn a b
  have hD := symm_bound f hn a b
  have hcard : A.card ≤ (A \ (B ∪ C ∪ D)).card + B.card + C.card + D.card := by
    have h₁ : A.card ≤ (A \ (B ∪ C ∪ D)).card + (B ∪ C ∪ D).card :=
      card_le_card_sdiff_add_card
    have h₂ := card_union_le B C
    have h₃ := card_union_le (B ∪ C) D
    omega
  have hbig : 2^(n/2+1)+1 < (A \ (B ∪ C ∪ D)).card := by
    have hc : (A.card:ℝ) ≤ ((A \ (B ∪ C ∪ D)).card:ℝ) + B.card + C.card + D.card := by
      exact_mod_cast hcard
    have hg := exp_gap n (by omega)
    have hgoal : (2:ℝ)^(n/2+1)+1 < ((A \ (B ∪ C ∪ D)).card:ℝ) := by
      dsimp only [A,B,C,D] at hc ⊢
      rw [mul_div_assoc] at hA hB hC hD hg
      linarith only [hA,hB,hC,hD,hg,hc]
    exact_mod_cast hgoal
  have use (G : R) (hG : G ∈ A \ (B ∪ C ∪ D)) : Usable f n G := by
    obtain ⟨hg,h'⟩ := mem_sdiff.mp hG
    refine ⟨(mem_pairBase.mp hg).1, ?_, ?_, fun _ _ => ?_⟩
    · intro hb'
      exact h' (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hg,hb'⟩)))
    · intro hc'
      exact h' (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hg,hc'⟩)))
    · intro hd'
      exact h' (mem_union_right _ (mem_filter.mpr ⟨hg,hd'⟩))

  let S := A \ (B ∪ C ∪ D)
  let T := S.filter fun G => (f - liftH f n G).IsPrimitive
  by_contra hno
  have hbad : (S \ T).card ≤ 1 := by
    rw [card_le_one]
    intro G hg J hj
    obtain ⟨hg,hg'⟩ := mem_sdiff.mp hg
    obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
    exact eqBadLift (by omega) hf hs (use G hg) (use J hj)
      (fun h => hg' (mem_filter.mpr ⟨hg,h⟩)) (fun h => hj' (mem_filter.mpr ⟨hj,h⟩))
  have hT : T.card ≤ 2^(n/2+1) := by
    have hinj : Set.InjOn (oddPart n) T := by
      intro G hg J hj e
      obtain ⟨hg,hp⟩ := mem_filter.mp hg
      obtain ⟨hj,hq⟩ := mem_filter.mp hj
      exact determined (by omega) hf (use G hg) (use J hj)
        (liftCompat (by omega) hf hno (use G hg) (use J hj) hp hq) e
    have hi := card_le_card_of_injOn (oddPart n) (s := T)
      (t := (univ : Finset (Fin (n/2+1) → F))) (fun x _ => mem_univ _) hinj
    simpa [F, Fintype.card_fun, ZMod.card] using hi
  have hh : S.card ≤ (S \ T).card + T.card := card_le_card_sdiff_add_card
  change 2^(n/2+1)+1 < S.card at hbig
  omega

end CapelliSplit
