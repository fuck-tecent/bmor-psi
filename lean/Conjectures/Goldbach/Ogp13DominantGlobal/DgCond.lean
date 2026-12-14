import Conjectures.Goldbach.Ogp13DominantTail.OgQPre
import Conjectures.Goldbach.Ogp13DominantTail.OgQGroup
import Conjectures.Goldbach.Ogp13DominantTail.OgQPRGroup
import Conjectures.Goldbach.Anon13Eventual.ApBaseC
import Conjectures.Goldbach.Anon13Eventual.ApElim
import Conjectures.Goldbach.Anon13Eventual.ApDecide

namespace DG
open OG OG.Q AP.Q Polynomial
noncomputable section

abbrev Cert := ℕ × List ℤ × ℕ

def Tight (p : Cert) {m d : ℕ} (K : ℕ) (ρ : ℝ) (a w : Fin m → ℂ)
    (b : Fin d → Polynomial ℂ) (y : Fin d → ℂ) : Prop :=
  (∀ i, aeval ((p.1:ℂ)*a i) (AP.charP p.2.1) = 0 ∧
    aeval ((p.1:ℂ)*w i) (AP.charP p.2.1) = 0 ∧ 1 ≤ (p.2.2:ℝ)*‖a i‖) ∧
  (∀ i, (p.2.2:ℝ)*‖y i‖ < ((p.2.2-2:ℕ):ℝ)*ρ ∧ ∀ j : Fin K, ‖(b i).coeff j.val‖ < (p.2.2:ℝ))

def tightC (p : Cert) (sz : Size) (ds : OG.Q.Dats) : Cond :=
  let (K,m,d,_) := sz
  let (t,aw,by') := ds
  andC (allN m fun i =>
    andC (charC p.2.1 (cmul (cc p.1) (getC aw.1 i))) <|
    andC (charC p.2.1 (cmul (cc p.1) (getC aw.2 i)))
      (notC (lessC (cmul (cc p.2.2) (getC aw.1 i)) (mc 1)))) <|
  allN d fun i => andC
    (lessC (cmul (cc p.2.2) (getC by'.2 i)) (mmul (mc ((p.2.2-2:ℕ):ℤ)) t))
    (allN K fun j => lessC (getC by'.1 (i*K+j)) (mc p.2.2))

private theorem unpack_at (d K : ℕ) (v : Fin (d*K) → ℂ) (i : Fin d) (j : Fin K) :
    (unpack d K v i).coeff j.val = v (flat i j) := by
  simp only [unpack, finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj, Fintype.sum_ite_eq]

theorem sat_tight (e : Env) (p : Cert) (K m d r : ℕ) (t : MP) (a w b y : Vec)
    (ht : 0 < ev e t) (hp : 4 ≤ p.2.2) :
    Sat e (tightC p (K,m,d,r) (t,(a,w),(b,y))) ↔ Tight p K (ev e t)
      (arr e m a) (arr e m w) (unpack d K (arr e (d*K) b)) (arr e d y) := by
  have h₁ : 0 < ev e (mc 1) := by simp [ev_mc]
  have hg : 0 < ev e (mc p.2.2) := by rw [ev_mc, Int.cast_natCast]; exact_mod_cast (show 0 < p.2.2 by omega)
  have hy : 0 < ev e (mmul (mc ((p.2.2-2:ℕ):ℤ)) t) := by
    rw [ev_mmul,ev_mc,Int.cast_natCast]
    exact mul_pos (by exact_mod_cast (show 0 < p.2.2 - 2 by omega)) ht
  simp only [tightC, Tight, sat_andC, sat_allFin, sat_charC, sat_notC, sat_lessC e _ _ h₁,
    sat_lessC e _ _ hg, sat_lessC e _ _ hy, ce_cmul, ce_cc, Int.cast_natCast, ev_mmul, ev_mc,
    Int.cast_one, norm_mul, Complex.norm_natCast, not_lt, unpack_at]
  rfl

end
end DG
