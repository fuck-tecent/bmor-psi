import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.RowsFrame
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Plan
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Reflect

namespace FullMoment.Affine.HVar
open FullMoment.Forms FullMoment.Forms.Koszul Dwork TgfqtLongProof TgfqtLongProof.EvalSum
open FullMoment.Kummer Filter Topology Finset Polynomial
open scoped Classical
noncomputable section

variable {J : Type} [Fintype J] {e M l n : ℕ} {D : Polynomial K}
  {h : J} {tag : Fin n → J} {w : Order J} {B : Finset J}
  {E : K → J → Module.End K (PosRows e D n)} {π : K} {ρ q : ℝ}
  {a : TBlock.Primary D.natDegree}

theorem rows_reflect
    (htag : Function.Injective tag) (hne : ∀ i, tag i ≠ h)
    (hB : ∀ j, j ∈ B ↔ j = h ∨ ∃ i, tag i = j) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hl : 0 < l) (hn : M+1 = D.natDegree*l) (hr : 1 < ρ) (hrq : ρ < q)
    {L F : J → ROp (Rows e D n)} {Q : ROp (Rows e D n)}
    {R : K → J → Module.End K (DomRows e D n hr)}
    {T : K → J → Module.End K (LaurRows e D n)}
    (hL : ∀ i, L (tag i) = liftHRow (rowMain e D a l n i))
    (hfr : Frame h B w _ hr π (ρ^(M+1)) L F Q R)
    (hf : ∀ c, Flat w B (T c))
    (hext : ∀ c, ‖c‖ ≤ 1 → Extension B h (E c) (T c) (posMap _))
    (hc : ∀ c j x, (R c j x).val = (T c j (rowInclude hr x)).val) :
    ∃ (d : ℕ) (c : FF 3 d 1), 0 < d ∧ ClearOn w B (E (lift 3 d 1 c)) B.card
      (fun x => Rapid q (lineDeg (rowWeight e D n)) x.val) := by
  have pl := Plan.rows e D a hl (zero_lt_one.trans hr) htag hne hB hL
  rw [← hn] at pl
  obtain ⟨d,c,hd,hrt⟩ := pl.clear hfr hπ
  refine ⟨d,c,hd,clearOn_of_maps (hext _ (lift_bound c)) (hf _) (rowInclude_injective hr) ?_ ?_ hrt⟩
  · intro j _ x
    exact Subtype.ext (hc _ j x).symm
  · intro x hx
    exact ⟨⟨posH x.val,hx.row_pos hr hrq⟩,rfl⟩

variable {P : Poly} {S U : Polynomial K} {N : ℕ} {A : Fin (e-1) → BiPoly}

theorem choose_rows (hd : Mono (liftUni P)) (hp : Squarefree P)
    (Z L r : ℕ) :
    ∃ (M l : ℕ) (ρ q : ℝ) (a : TBlock.Primary (liftUni P).natDegree),
      0 < M ∧ 0 < l ∧ M+1 = (liftUni P).natDegree*l ∧ 1 < ρ ∧ ρ < q ∧
      q^(M+Z) ≤ Action.maxDist 3 ∧ q^L ≤ 3 ∧ ρ^r ≤ 3 ∧
      ‖dworkGamma 3‖⁻¹ * ρ^(r+1) < ρ^(M+1) ∧ GradBound hd M l a := by
  obtain ⟨M,l,ρ,q,hr,hrq,hm,hn,h3,hq,ht,hk⟩ :=
    choose_speed Z (L+r+1) (liftUni P).natDegree hd.pos
  have hl : 0 < l := by
    by_contra! h
    rw [show l = 0 by omega,mul_zero] at hn
    omega
  obtain ⟨a,hg⟩ := TBlock.gradient_error hd hp hl h3 hn
  have hq3 : q^(L+r+1) ≤ 3 := hk.trans (by norm_num)
  have hq1 := (hr.trans hrq).le
  refine ⟨M,l,ρ,q,a,hm,hl,hn,hr,hrq,hq,?_,?_,?_,@hg⟩
  · exact (pow_le_pow_right₀ hq1 (show L ≤ L+r+1 by omega)).trans hq3
  · exact (pow_le_pow_left₀ (zero_lt_one.trans hr).le hrq.le r).trans
      ((pow_le_pow_right₀ hq1 (show r ≤ L+r+1 by omega)).trans hq3)
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hr.le (show r+1 ≤ L+r+1 by omega)) (by positivity)) ht

theorem rows_clear (hd : Mono (liftUni P)) (hp : Squarefree P)
    (hu : Bound U 1) (he : Bound ((liftUni P)^N-S*U) (1/3))
    (ha : ∀ j i, Bound ((A j).coeff i) 1) (Z L : ℕ) :
    ∃ (M : ℕ) (q : ℝ), 0 < M ∧ 1 < q ∧ q^(M+Z) ≤ Action.maxDist 3 ∧ q^L ≤ 3 ∧
      ∀ {n : ℕ} {J : Type} [Fintype J] {h : J} {tag : Fin n → J}
        {w : Order J} {B : Finset J}
        {E : K → J → Module.End K (PosRows e (liftUni P) n)},
        Function.Injective tag → (∀ i, tag i ≠ h) →
        (∀ j, j ∈ B ↔ j = h ∨ ∃ i, tag i = j) →
        (∀ c, Flat w B (E c)) →
        (∀ c, PositiveRows h tag (dworkGamma 3) hd e M S A c (E c)) →
        ∃ (d : ℕ) (c : FF 3 d 1), 0 < d ∧ ClearOn w B (E (lift 3 d 1 c)) B.card
          (fun x => Rapid q (lineDeg (rowWeight e (liftUni P) n)) x.val) := by
  obtain ⟨M,l,ρ,q,a,hm,hl,hn,hr,hrq,hq,hL,hk,ht,hg⟩ :=
    choose_rows hd hp Z L (TBlock.regDegree (liftUni P) S U N e A)
  refine ⟨M,q,hm,hr.trans hrq,hq,hL,?_⟩
  intro n J inst h tag w B E htag hne hB hf hpos
  obtain ⟨L,F,Q,R,T,hmain,hfr,hflat,hext,hc⟩ :=
    rows_frame htag hne hB gamma_norm_three hu he ha hg hm hl hn hr hk ht hf hpos
  exact rows_reflect htag hne hB gamma_norm_three hl hn hr hrq hmain hfr hflat hext hc


end
end FullMoment.Affine.HVar
