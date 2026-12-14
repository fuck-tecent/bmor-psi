import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K10
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MChainS
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.WordBase
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.UnitCore
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.LongEstimate

section
/-! Adapted from wanyank, Task6e0f1bf5168b5b9e6f14218d, K12 (Apache-2.0). -/
noncomputable section
open CutSound

namespace PrimeAP
namespace ChainCXS
open CutSound.ChainCXS
open Finset CutSound.Word CutSound.Signed CutSound.Layout CutSound.LayoutNat CutSound.Guard CutSound.ChainR
  CutSound.ChainC CutSound.ChainX CutSound.ChainPXS CutSound.SokG
def sgIR (s0 sw sr sa sm : Bool) (I : ChainR.SIn) : ChainR.SIn :=
  ⟨I.n0, I.nw, I.nr, I.na, I.nm, GaussG.zsv s0 I.p0, GaussG.zsv sw I.wv, GaussG.zsv sr I.r1, GaussG.zsv sa I.av,
    GaussG.zsv sm I.am⟩
theorem fdt_sv (t : ℤ) (h : ℕ) (s : Bool) (u : ℕ → ℕ → ℤ) : fdt t h (GaussG.zsv s u) = GaussG.zsv s (fdt t h u) := by
  funext L x
  cases s <;> simp only [fdt, fdat2, zsc, GaussG.zsv, sgv, Bool.cond_true, Bool.cond_false]; split_ifs <;> ring
theorem ua_sg (h : ℕ) (s0 sw sr sa sm : Bool) (I : ChainR.SIn) :
    ChainR.ua h (sgIR s0 sw sr sa sm I) = GaussG.zsv s0 (GaussG.zsv sw (ChainR.ua h I)) := by
  show ucv h I.n0 I.nw (GaussG.zsv s0 I.p0) (GaussG.zsv sw I.wv) =
    GaussG.zsv s0 (GaussG.zsv sw (ucv h I.n0 I.nw I.p0 I.wv))
  rw [GaussG.ucv_sv_l, GaussG.ucv_sv_r]
theorem ub_sg (h : ℕ) (s0 sw sr sa sm : Bool) (I : ChainR.SIn) :
    ChainR.ub h (sgIR s0 sw sr sa sm I) = ChainR.ub h I := by
  show ucv h I.nr (1 + I.nr) (GaussG.zsv sr I.r1) (lsh (GaussG.zsv sr I.r1)) = ucv h I.nr (1 + I.nr) I.r1 (lsh I.r1)
  rw [SokC.lsh_sv, GaussG.ucv_sv_l, GaussG.ucv_sv_r, zsv_inv]
theorem r2c_sg (t : ℤ) (h : ℕ) (s0 sw sr sa sm : Bool) (I : ChainR.SIn) :
    r2c t h (!(Pilot.ChainH.sx s0 sw)) (sgIR s0 sw sr sa sm I) = r2c t h false I := by
  funext l x
  show ChainR.sg (!(Pilot.ChainH.sx s0 sw)) (fdt t h (ChainR.ua h (sgIR s0 sw sr sa sm I)) l x)
      (fdt t h (ChainR.ub h (sgIR s0 sw sr sa sm I)) l x) =
    ChainR.sg false (fdt t h (ChainR.ua h I) l x) (fdt t h (ChainR.ub h I) l x)
  rw [ua_sg, ub_sg, fdt_sv, fdt_sv]
  cases s0 <;> cases sw <;> simp [ChainR.sg, GaussG.zsv, sgv, Pilot.ChainH.sx] <;> ring
theorem r3c_sg (t : ℤ) (h : ℕ) (s0 sw sr sa sm : Bool) (I : ChainR.SIn) (m : ChainG.Len) :
    r3c t h (!(Pilot.ChainH.sx s0 sw)) (sgIR s0 sw sr sa sm I) m = GaussG.zsv sm (r3c t h false I m) := by
  show fdt t h (ucv h m.m2 I.nm (r2c t h (!(Pilot.ChainH.sx s0 sw)) (sgIR s0 sw sr sa sm I)) (GaussG.zsv sm I.am)) =
    GaussG.zsv sm (fdt t h (ucv h m.m2 I.nm (r2c t h false I) I.am))
  rw [r2c_sg, GaussG.ucv_sv_r, fdt_sv]
theorem r4c_sg (t : ℤ) (h : ℕ) (s0 sw sr sa sm : Bool) (I : ChainR.SIn) (m : ChainG.Len) :
    r4c t h (!(Pilot.ChainH.sx s0 sw)) (sgIR s0 sw sr sa sm I) m = r4c t h false I m := by
  show fdt t h (ucv h m.m4 m.m4 (r2c t h (!(Pilot.ChainH.sx s0 sw)) (sgIR s0 sw sr sa sm I))
      (r2c t h (!(Pilot.ChainH.sx s0 sw)) (sgIR s0 sw sr sa sm I))) =
    fdt t h (ucv h m.m4 m.m4 (r2c t h false I) (r2c t h false I))
  rw [r2c_sg]
theorem r5c_sg (t : ℤ) (h : ℕ) (s0 sw sr sa sm : Bool) (I : ChainR.SIn) (m : ChainG.Len) :
    r5c t h (!(Pilot.ChainH.sx s0 sw)) (sgIR s0 sw sr sa sm I) m = GaussG.zsv sa (r5c t h false I m) := by
  show fdt t h (ucv h m.m4 (1 + I.na) (r4c t h (!(Pilot.ChainH.sx s0 sw)) (sgIR s0 sw sr sa sm I) m)
      (lsh (GaussG.zsv sa I.av))) =
    GaussG.zsv sa (fdt t h (ucv h m.m4 (1 + I.na) (r4c t h false I m) (lsh I.av)))
  rw [r4c_sg, SokC.lsh_sv, GaussG.ucv_sv_r, fdt_sv]
theorem r6c_sg (t : ℤ) (h : ℕ) (s0 sw sr sa sm : Bool) (I : ChainR.SIn) (m : ChainG.Len) :
    r6c t h (!(Pilot.ChainH.sx s0 sw)) (sgIR s0 sw sr sa sm I) m = r6c t h false I m := by
  show fdt t h (ucv h m.m6 m.m6 (r4c t h (!(Pilot.ChainH.sx s0 sw)) (sgIR s0 sw sr sa sm I) m)
      (r2c t h (!(Pilot.ChainH.sx s0 sw)) (sgIR s0 sw sr sa sm I))) =
    fdt t h (ucv h m.m6 m.m6 (r4c t h false I m) (r2c t h false I))
  rw [r4c_sg, r2c_sg]
theorem r7c_sg (t : ℤ) (h : ℕ) (s0 sw sr sa sm : Bool) (I : ChainR.SIn) (m : ChainG.Len) :
    r7c t h (!(Pilot.ChainH.sx s0 sw)) (sgIR s0 sw sr sa sm I) m = GaussG.zsv sa (r7c t h false I m) := by
  show fdt t h (ucv h m.m7 m.m7 (r5c t h (!(Pilot.ChainH.sx s0 sw)) (sgIR s0 sw sr sa sm I) m)
      (r2c t h (!(Pilot.ChainH.sx s0 sw)) (sgIR s0 sw sr sa sm I))) =
    GaussG.zsv sa (fdt t h (ucv h m.m7 m.m7 (r5c t h false I m) (r2c t h false I)))
  rw [r5c_sg, r2c_sg, GaussG.ucv_sv_l, fdt_sv]
theorem r2c_one (h : ℕ) (neg : Bool) (I : ChainR.SIn) : r2c 1 h neg I = ChainR.r2 h neg I := by
  funext l x
  show ChainR.sg neg (fdt 1 h (ChainR.ua h I) l x) (fdt 1 h (ChainR.ub h I) l x) =
    ChainR.sg neg (fdat h (ChainR.ua h I) l x) (fdat h (ChainR.ub h I) l x)
  rw [fdt_one, fdt_one]
theorem r3c_one (h : ℕ) (neg : Bool) (I : ChainR.SIn) (m : ChainG.Len) : r3c 1 h neg I m = ChainR.r3 h neg I m := by
  show fdt 1 h (ucv h m.m2 I.nm (r2c 1 h neg I) I.am) = fdat h (ucv h m.m2 I.nm (ChainR.r2 h neg I) I.am)
  rw [r2c_one, fdt_one]
theorem r4c_one (h : ℕ) (neg : Bool) (I : ChainR.SIn) (m : ChainG.Len) : r4c 1 h neg I m = ChainR.r4 h neg I m := by
  show fdt 1 h (ucv h m.m4 m.m4 (r2c 1 h neg I) (r2c 1 h neg I)) =
    fdat h (ucv h m.m4 m.m4 (ChainR.r2 h neg I) (ChainR.r2 h neg I))
  rw [r2c_one, fdt_one]
theorem r5c_one (h : ℕ) (neg : Bool) (I : ChainR.SIn) (m : ChainG.Len) : r5c 1 h neg I m = ChainR.r5 h neg I m := by
  show fdt 1 h (ucv h m.m4 (1 + I.na) (r4c 1 h neg I m) (lsh I.av)) =
    fdat h (ucv h m.m4 (1 + I.na) (ChainR.r4 h neg I m) (lsh I.av))
  rw [r4c_one, fdt_one]
theorem r6c_one (h : ℕ) (neg : Bool) (I : ChainR.SIn) (m : ChainG.Len) : r6c 1 h neg I m = ChainR.r6 h neg I m := by
  show fdt 1 h (ucv h m.m6 m.m6 (r4c 1 h neg I m) (r2c 1 h neg I)) =
    fdat h (ucv h m.m6 m.m6 (ChainR.r4 h neg I m) (ChainR.r2 h neg I))
  rw [r4c_one, r2c_one, fdt_one]
theorem r7c_one (h : ℕ) (neg : Bool) (I : ChainR.SIn) (m : ChainG.Len) : r7c 1 h neg I m = ChainR.r7 h neg I m := by
  show fdt 1 h (ucv h m.m7 m.m7 (r5c 1 h neg I m) (r2c 1 h neg I)) =
    fdat h (ucv h m.m7 m.m7 (ChainR.r5 h neg I m) (ChainR.r2 h neg I))
  rw [r5c_one, r2c_one, fdt_one]
theorem flip_bz {h w m : ℕ} (hw : 0 < w) {E : ℕ → ℕ → ℤ} (h1 : ∀ l < m, ∀ s < h, -(2:ℤ)^(w-1) ≤ E l s)
    (h2 : ∀ l < m, ∀ s < h, E l s ≤ 2^(w-1)) :
    (cdW h w m <<< 1) - enc (2^w) h m (bz w E) = enc (2^w) h m (bz w (GaussG.zsv false E)) := by
  have e1 := bz_sub hw h1
  have e2 := bz_sub (D := GaussG.zsv false E) hw (fun l hl s hs => by
    show -(2:ℤ)^(w-1) ≤ -(E l s)
    linarith [h2 l hl s hs])
  rw [enc_sv] at e2
  have e3 : ((enc (2^w) h m (bz w E) : ℕ) : ℤ) + ((enc (2^w) h m (bz w (GaussG.zsv false E)) : ℕ) : ℤ) =
      ((cdW h w m : ℕ) : ℤ) * 2 := by
    simp only [sgv, Bool.cond_false] at e2
    linarith
  rw [Nat.shiftLeft_eq, pow_one]
  omega
theorem fixR_true {h w : ℕ} (hw : 0 < w) (cs : Pilot.ChainH.CS) (m : ChainG.Len) (hx : CSX h w m cs)
    (sAm sA : Bool) {E2 E3 E4 E5 E6 E7 : ℕ → ℕ → ℤ} (d3 : DR h w m.m3 (GaussG.zsv sAm E3))
    (d5 : DR h w m.m5 (GaussG.zsv sA E5)) (d7 : DR h w m.m7 (GaussG.zsv sA E7)) :
    Pilot.CheckP.fixR cs sAm sA [enc (2^w) h m.m2 (bz w E2), enc (2^w) h m.m3 (bz w (GaussG.zsv sAm E3)),
      enc (2^w) h m.m4 (bz w E4), enc (2^w) h m.m5 (bz w (GaussG.zsv sA E5)), enc (2^w) h m.m6 (bz w E6),
      enc (2^w) h m.m7 (bz w (GaussG.zsv sA E7))] =
    [enc (2^w) h m.m2 (bz w E2), enc (2^w) h m.m3 (bz w E3), enc (2^w) h m.m4 (bz w E4),
      enc (2^w) h m.m5 (bz w E5), enc (2^w) h m.m6 (bz w E6), enc (2^w) h m.m7 (bz w E7)] := by
  have f3 := flip_bz hw (fun l hl s hs => (d3 l hl s hs).1) (fun l hl s hs => le_of_lt (d3 l hl s hs).2)
  have f5 := flip_bz hw (fun l hl s hs => (d5 l hl s hs).1) (fun l hl s hs => le_of_lt (d5 l hl s hs).2)
  have f7 := flip_bz hw (fun l hl s hs => (d7 l hl s hs).1) (fun l hl s hs => le_of_lt (d7 l hl s hs).2)
  cases sAm <;> cases sA <;>
    simp only [Pilot.CheckP.fixR, Bool.cond_true, Bool.cond_false, hx.cd3, hx.cd5, hx.cd7, SokC.zsv_true, f3, f5, f7, zsv_inv]
theorem rc_sg_out {h w : ℕ} (hw : 0 < w) (cs : Pilot.ChainH.CS) (m : ChainG.Len) (hx : CSX h w m cs) (t : ℤ)
    (s0 sw sr sa sm : Bool) (I : ChainR.SIn)
    (S : SOKc t h w (!(Pilot.ChainH.sx s0 sw)) (sgIR s0 sw sr sa sm I) m) :
    Pilot.CheckP.fixR cs sm sa
      [enc (2^w) h m.m2 (bz w (r2c t h (!(Pilot.ChainH.sx s0 sw)) (sgIR s0 sw sr sa sm I))),
        enc (2^w) h m.m3 (bz w (r3c t h (!(Pilot.ChainH.sx s0 sw)) (sgIR s0 sw sr sa sm I) m)),
        enc (2^w) h m.m4 (bz w (r4c t h (!(Pilot.ChainH.sx s0 sw)) (sgIR s0 sw sr sa sm I) m)),
        enc (2^w) h m.m5 (bz w (r5c t h (!(Pilot.ChainH.sx s0 sw)) (sgIR s0 sw sr sa sm I) m)),
        enc (2^w) h m.m6 (bz w (r6c t h (!(Pilot.ChainH.sx s0 sw)) (sgIR s0 sw sr sa sm I) m)),
        enc (2^w) h m.m7 (bz w (r7c t h (!(Pilot.ChainH.sx s0 sw)) (sgIR s0 sw sr sa sm I) m))] =
      [enc (2^w) h m.m2 (bz w (r2c t h false I)), enc (2^w) h m.m3 (bz w (r3c t h false I m)),
        enc (2^w) h m.m4 (bz w (r4c t h false I m)), enc (2^w) h m.m5 (bz w (r5c t h false I m)),
        enc (2^w) h m.m6 (bz w (r6c t h false I m)), enc (2^w) h m.m7 (bz w (r7c t h false I m))] := by
  have d3 : DR h w m.m3 (r3c t h (!(Pilot.ChainH.sx s0 sw)) (sgIR s0 sw sr sa sm I) m) :=
    fun l hl s hs => (S.s3 l hl s hs).2
  have d5 : DR h w m.m5 (r5c t h (!(Pilot.ChainH.sx s0 sw)) (sgIR s0 sw sr sa sm I) m) :=
    fun l hl s hs => (S.s5 l hl s hs).2
  have d7 : DR h w m.m7 (r7c t h (!(Pilot.ChainH.sx s0 sw)) (sgIR s0 sw sr sa sm I) m) :=
    fun l hl s hs => (S.s7 l hl s hs).2
  rw [r3c_sg] at d3
  rw [r5c_sg] at d5
  rw [r7c_sg] at d7
  rw [r2c_sg, r3c_sg, r4c_sg, r5c_sg, r6c_sg, r7c_sg]
  exact fixR_true hw cs m hx sm sa d3 d5 d7
def rcLev (t : ℤ) (h : ℕ) (I : ChainR.SIn) (m : ChainG.Len) : ChainLinkCG.PLev :=
  ⟨r2c t h false I, r3c t h false I m, r4c t h false I m, r5c t h false I m, r6c t h false I m, r7c t h false I m,
    fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0⟩
theorem rmulT_re (h La Lb : ℕ) (t : ℤ) (ar ai br bi : ℕ → ℕ → ℤ) (l s : ℕ) :
    ChainLinkT.rmulT h La Lb 1 0 0 t 0 0 ar ai br bi l s = fdt t h (ucv h La Lb ar br) l s := by
  simp only [ChainLinkT.rmulT, fdt, fdat2, zsc]
  split_ifs <;> ring
theorem rmulT_z (h La Lb : ℕ) (ar ai br bi : ℕ → ℕ → ℤ) (l s : ℕ) :
    ChainLinkT.rmulT h La Lb 0 0 0 0 0 0 ar ai br bi l s = 0 := by
  simp only [ChainLinkT.rmulT]
  split_ifs <;> ring
theorem rc_atchain (t : ℤ) (h : ℕ) (I : ChainR.SIn) (m : ChainG.Len) (T : SokC.CT) (e0 : T.P0re = I.p0)
    (ew : T.Wre = I.wv) (er : T.R1re = I.r1) (ea : T.Are = I.av) (em : T.Amre = I.am) :
    ChainLinkTA.ATChain h ⟨1, 0, 0, t, 0, 0⟩ ⟨0, 0, 0, 0, 0, 0⟩ I.n0 I.nw I.nr I.na I.nm m T (rcLev t h I m) := by
  refine ⟨fun l s => ?_, fun l s => ?_, fun l s => ?_, fun l s => ?_, fun l s => ?_, fun l s => ?_,
    fun l s => ?_, fun l s => ?_, fun l s => ?_, fun l s => ?_, fun l s => ?_, fun l s => ?_⟩
  · show r2c t h false I l s = ChainLinkT.rmulT h I.n0 I.nw 1 0 0 t 0 0 T.P0re T.P0im T.Wre T.Wim l s +
      ChainLinkT.rmulT h I.nr (1 + I.nr) 1 0 0 t 0 0 T.R1re T.R1im (lsh T.R1re) (lsh T.R1im) l s
    rw [rmulT_re, rmulT_re, e0, ew, er]
    rfl
  · show (0:ℤ) = ChainLinkT.rmulT h I.n0 I.nw 0 0 0 0 0 0 T.P0re T.P0im T.Wre T.Wim l s +
      ChainLinkT.rmulT h I.nr (1 + I.nr) 0 0 0 0 0 0 T.R1re T.R1im (lsh T.R1re) (lsh T.R1im) l s
    rw [rmulT_z, rmulT_z, add_zero]
  · show r3c t h false I m l s =
      ChainLinkT.rmulT h m.m2 I.nm 1 0 0 t 0 0 (r2c t h false I) (fun _ _ => 0) T.Amre T.Amim l s
    rw [rmulT_re, em]
    rfl
  · show (0:ℤ) = ChainLinkT.rmulT h m.m2 I.nm 0 0 0 0 0 0 (r2c t h false I) (fun _ _ => 0) T.Amre T.Amim l s
    rw [rmulT_z]
  · show r4c t h false I m l s = ChainLinkT.rmulT h m.m4 m.m4 1 0 0 t 0 0 (r2c t h false I) (fun _ _ => 0)
      (r2c t h false I) (fun _ _ => 0) l s
    rw [rmulT_re]
    rfl
  · show (0:ℤ) = ChainLinkT.rmulT h m.m4 m.m4 0 0 0 0 0 0 (r2c t h false I) (fun _ _ => 0) (r2c t h false I)
      (fun _ _ => 0) l s
    rw [rmulT_z]
  · show r5c t h false I m l s = ChainLinkT.rmulT h m.m4 (1 + I.na) 1 0 0 t 0 0 (r4c t h false I m) (fun _ _ => 0)
      (lsh T.Are) (lsh T.Aim) l s
    rw [rmulT_re, ea]
    rfl
  · show (0:ℤ) = ChainLinkT.rmulT h m.m4 (1 + I.na) 0 0 0 0 0 0 (r4c t h false I m) (fun _ _ => 0)
      (lsh T.Are) (lsh T.Aim) l s
    rw [rmulT_z]
  · show r6c t h false I m l s = ChainLinkT.rmulT h m.m6 m.m6 1 0 0 t 0 0 (r4c t h false I m) (fun _ _ => 0)
      (r2c t h false I) (fun _ _ => 0) l s
    rw [rmulT_re]
    rfl
  · show (0:ℤ) = ChainLinkT.rmulT h m.m6 m.m6 0 0 0 0 0 0 (r4c t h false I m) (fun _ _ => 0) (r2c t h false I)
      (fun _ _ => 0) l s
    rw [rmulT_z]
  · show r7c t h false I m l s = ChainLinkT.rmulT h m.m7 m.m7 1 0 0 t 0 0 (r5c t h false I m) (fun _ _ => 0)
      (r2c t h false I) (fun _ _ => 0) l s
    rw [rmulT_re]
    rfl
  · show (0:ℤ) = ChainLinkT.rmulT h m.m7 m.m7 0 0 0 0 0 0 (r5c t h false I m) (fun _ _ => 0) (r2c t h false I)
      (fun _ _ => 0) l s
    rw [rmulT_z]
theorem zsc_dom {t : ℤ} (ht : t = 1 ∨ t = -1) {u U : ℕ → ℕ → ℤ} (hu : Dom u U) : Dom (zsc t u) U := by
  intro l s
  show |t * u l s| ≤ U l s
  rw [abs_mul]
  rcases ht with rfl | rfl <;> simp only [abs_one, abs_neg, one_mul] <;> exact hu l s
theorem levc_dom {t : ℤ} (ht : t = 1 ∨ t = -1) {h La Lb : ℕ} {a b : ℕ → ℕ → ℤ} {A B : ℕ → ℕ → ℕ}
    (ha : Dom a (castA A)) (hb : Dom b (castA B)) :
    Dom (fdt t h (ucv h La Lb a b)) (castA (fdat h (ucv h La Lb A B))) ∧
      Dom (fgt t h (ucv h La Lb a b)) (castA (fgar h (ucv h La Lb A B))) := by
  have hu := ucv_dom (h := h) (La := La) (Lb := Lb) ha hb
  rw [← castA_ucv] at hu
  rw [castA_fdat, castA_fgar]
  exact fd2_dom hu (zsc_dom ht hu)
theorem r2c_dom {t : ℤ} (ht : t = 1 ∨ t = -1) {h : ℕ} {I : ChainR.SIn} {J : ChainG.GIn} (neg : Bool)
    (D : DomIn I J) :
    Dom (r2c t h neg I) (castA (ChainG.g2 h J)) ∧
      Dom (q2c t h neg I) (fun l s => castA (fgar h (ChainG.u2a h J)) l s + castA (fgar h (ChainG.u2b h J)) l s) := by
  have a := fd2_dom (h := h) (ua_dom (h := h) D) (zsc_dom ht (ua_dom (h := h) D))
  have b := fd2_dom (h := h) (ub_dom (h := h) D) (zsc_dom ht (ub_dom (h := h) D))
  rw [← castA_fdat, ← castA_fgar] at a b
  refine ⟨fun l s => ?_, fun l s => sg_dom neg (a.2 l s) (b.2 l s)⟩
  have e : castA (ChainG.g2 h J) l s =
      castA (fdat h (ChainG.u2a h J)) l s + castA (fdat h (ChainG.u2b h J)) l s := by
    simp only [castA, ChainG.g2, Nat.cast_add]
  rw [e]
  exact sg_dom neg (a.1 l s) (b.1 l s)
theorem r3c_dom {t : ℤ} (ht : t = 1 ∨ t = -1) {h : ℕ} {I : ChainR.SIn} {J : ChainG.GIn} (neg : Bool)
    (m : ChainG.Len) (D : DomIn I J) :
    Dom (r3c t h neg I m) (castA (ChainG.g3 h J m)) ∧
      Dom (fgt t h (u3c t h neg I m)) (castA (fgar h (ChainG.u3 h J m))) := by
  show Dom (fdt t h (ucv h m.m2 I.nm (r2c t h neg I) I.am))
      (castA (fdat h (ucv h m.m2 J.nm (ChainG.g2 h J) J.am))) ∧
    Dom (fgt t h (ucv h m.m2 I.nm (r2c t h neg I) I.am)) (castA (fgar h (ucv h m.m2 J.nm (ChainG.g2 h J) J.am)))
  rw [D.nm]
  exact levc_dom ht (r2c_dom ht neg D).1 D.am
theorem r4c_dom {t : ℤ} (ht : t = 1 ∨ t = -1) {h : ℕ} {I : ChainR.SIn} {J : ChainG.GIn} (neg : Bool)
    (m : ChainG.Len) (D : DomIn I J) :
    Dom (r4c t h neg I m) (castA (ChainG.g4 h J m)) ∧
      Dom (fgt t h (u4c t h neg I m)) (castA (fgar h (ChainG.u4 h J m))) :=
  levc_dom ht (r2c_dom ht neg D).1 (r2c_dom ht neg D).1
theorem r5c_dom {t : ℤ} (ht : t = 1 ∨ t = -1) {h : ℕ} {I : ChainR.SIn} {J : ChainG.GIn} (neg : Bool)
    (m : ChainG.Len) (D : DomIn I J) :
    Dom (r5c t h neg I m) (castA (ChainG.g5 h J m)) ∧
      Dom (fgt t h (u5c t h neg I m)) (castA (fgar h (ChainG.u5 h J m))) := by
  show Dom (fdt t h (ucv h m.m4 (1 + I.na) (r4c t h neg I m) (lsh I.av)))
      (castA (fdat h (ucv h m.m4 (1 + J.na) (ChainG.g4 h J m) (lsh J.av)))) ∧
    Dom (fgt t h (ucv h m.m4 (1 + I.na) (r4c t h neg I m) (lsh I.av)))
      (castA (fgar h (ucv h m.m4 (1 + J.na) (ChainG.g4 h J m) (lsh J.av))))
  rw [D.na]
  exact levc_dom ht (r4c_dom ht neg m D).1 (lshA_dom D.av)
theorem r6c_dom {t : ℤ} (ht : t = 1 ∨ t = -1) {h : ℕ} {I : ChainR.SIn} {J : ChainG.GIn} (neg : Bool)
    (m : ChainG.Len) (D : DomIn I J) :
    Dom (r6c t h neg I m) (castA (ChainG.g6 h J m)) ∧
      Dom (fgt t h (u6c t h neg I m)) (castA (fgar h (ChainG.u6 h J m))) :=
  levc_dom ht (r4c_dom ht neg m D).1 (r2c_dom ht neg D).1
theorem r7c_dom {t : ℤ} (ht : t = 1 ∨ t = -1) {h : ℕ} {I : ChainR.SIn} {J : ChainG.GIn} (neg : Bool)
    (m : ChainG.Len) (D : DomIn I J) :
    Dom (r7c t h neg I m) (castA (ChainG.g7 h J m)) ∧
      Dom (fgt t h (u7c t h neg I m)) (castA (fgar h (ChainG.u7 h J m))) :=
  levc_dom ht (r5c_dom ht neg m D).1 (r2c_dom ht neg D).1
theorem sokc_of_dom {h w b : ℕ} (hbw : b + 2 ≤ w) {t : ℤ} (ht : t = 1 ∨ t = -1) (neg : Bool) {I : ChainR.SIn}
    {J : ChainG.GIn} (m : ChainG.Len) (D : DomIn I J)
    (B2 : ∀ l < m.m2, ∀ s < h, ChainG.g2 h J l s < 2^b) (B3 : ∀ l < m.m3, ∀ s < h, ChainG.g3 h J m l s < 2^b)
    (B4 : ∀ l < m.m4, ∀ s < h, ChainG.g4 h J m l s < 2^b) (B5 : ∀ l < m.m5, ∀ s < h, ChainG.g5 h J m l s < 2^b)
    (B6 : ∀ l < m.m6, ∀ s < h, ChainG.g6 h J m l s < 2^b) (B7 : ∀ l < m.m7, ∀ s < h, ChainG.g7 h J m l s < 2^b) :
    SOKc t h w neg I m :=
  ⟨sb_of_dom (r2c_dom ht neg D).2 (r2c_dom ht neg D).1
      (garb2_bound (U := ChainG.u2a h J) (V := ChainG.u2b h J) hbw B2) (data_bound hbw B2),
   sb_of_dom (r3c_dom ht neg m D).2 (r3c_dom ht neg m D).1 (garb_bound (U := ChainG.u3 h J m) hbw B3)
     (data_bound hbw B3),
   sb_of_dom (r4c_dom ht neg m D).2 (r4c_dom ht neg m D).1 (garb_bound (U := ChainG.u4 h J m) hbw B4)
     (data_bound hbw B4),
   sb_of_dom (r5c_dom ht neg m D).2 (r5c_dom ht neg m D).1 (garb_bound (U := ChainG.u5 h J m) hbw B5)
     (data_bound hbw B5),
   sb_of_dom (r6c_dom ht neg m D).2 (r6c_dom ht neg m D).1 (garb_bound (U := ChainG.u6 h J m) hbw B6)
     (data_bound hbw B6),
   sb_of_dom (r7c_dom ht neg m D).2 (r7c_dom ht neg m D).1 (garb_bound (U := ChainG.u7 h J m) hbw B7)
     (data_bound hbw B7)⟩
theorem dom_sv {s : Bool} {a A : ℕ → ℕ → ℤ} (h : Dom a A) : Dom (GaussG.zsv s a) A := by
  intro l t
  cases s
  · show |-(a l t)| ≤ A l t
    rw [abs_neg]
    exact h l t
  · exact h l t
theorem domIn_sg (s0 sw sr sa sm : Bool) {I : ChainR.SIn} {J : ChainG.GIn} (D : DomIn I J) :
    DomIn (sgIR s0 sw sr sa sm I) J :=
  ⟨D.n0, D.nw, D.nr, D.na, D.nm, dom_sv D.p0, dom_sv D.wv, dom_sv D.r1, dom_sv D.av, dom_sv D.am⟩
def rcWords (h w : ℕ) (m : ChainG.Len) (t : ℤ) (I : ChainR.SIn) : List ℕ :=
  [enc (2^w) h m.m2 (bz w (r2c t h false I)), enc (2^w) h m.m3 (bz w (r3c t h false I m)),
   enc (2^w) h m.m4 (bz w (r4c t h false I m)), enc (2^w) h m.m5 (bz w (r5c t h false I m)),
   enc (2^w) h m.m6 (bz w (r6c t h false I m)), enc (2^w) h m.m7 (bz w (r7c t h false I m))]
theorem bodyR_fix (tau h w : ℕ) (hw : 0 < w) (hh : 0 < h) (hlb : 2 ≤ 2*h*w) (m : ChainG.Len)
    (o3 : m.m3 ≤ m.m2) (o4 : m.m4 ≤ m.m2) (o5 : m.m5 ≤ m.m4) (o6 : m.m6 ≤ m.m4) (o7 : m.m7 ≤ m.m6)
    (o75 : m.m7 ≤ m.m5) (t : ℤ) (hcc : ((Pilot.CheckP.foldC tau h w : ℕ) : ℤ) = ((2:ℤ)^w)^h + t)
    (negPW s0 sw sr sa sm : Bool) (hneg : negPW = !(Pilot.ChainH.sx s0 sw)) (I : ChainR.SIn)
    (x : Pilot.Check95.WR)
    (hP0 : TR h w m.m2 x.P0 (enc ((2:ℤ)^w) h (sgIR s0 sw sr sa sm I).n0 (sgIR s0 sw sr sa sm I).p0))
    (hWc : TR h w m.m2 (x.W * Pilot.CheckP.foldC tau h w)
      (enc ((2:ℤ)^w) h (sgIR s0 sw sr sa sm I).nw (sgIR s0 sw sr sa sm I).wv * (((2:ℤ)^w)^h + t)))
    (hR1 : TR h w m.m2 x.R1 (enc ((2:ℤ)^w) h (sgIR s0 sw sr sa sm I).nr (sgIR s0 sw sr sa sm I).r1))
    (hR1cT : TR h w m.m2 (x.R1 * (Pilot.CheckP.foldC tau h w <<< (2 * h * w)))
      (enc ((2:ℤ)^w) h (1 + (sgIR s0 sw sr sa sm I).nr) (lsh (sgIR s0 sw sr sa sm I).r1) * (((2:ℤ)^w)^h + t)))
    (hAcT : TR h w m.m4 (x.A * (Pilot.CheckP.foldC tau h w <<< (2 * h * w)))
      (enc ((2:ℤ)^w) h (1 + (sgIR s0 sw sr sa sm I).na) (lsh (sgIR s0 sw sr sa sm I).av) * (((2:ℤ)^w)^h + t)))
    (hAmc : TR h w m.m2 (x.Am * Pilot.CheckP.foldC tau h w)
      (enc ((2:ℤ)^w) h (sgIR s0 sw sr sa sm I).nm (sgIR s0 sw sr sa sm I).am * (((2:ℤ)^w)^h + t)))
    (S : SOKc t h w (!(Pilot.ChainH.sx s0 sw)) (sgIR s0 sw sr sa sm I) m) :
    Pilot.ChainH.cstS h w m.m2 m.m3 m.m4 m.m5 m.m6 m.m7
        (fun cs => Pilot.CheckP.bodyR tau h w cs negPW x (fun _ F => Pilot.CheckP.fixR cs sm sa F)) =
      rcWords h w m t I := by
  subst hneg
  have hc := csRaw_ok h w hw hlb m o3 o4 (by omega) (by omega) (by omega)
  rw [cstS_spec, bodyR_eq]
  refine (chainRc_spec (k := Pilot.CheckP.fixR (csRaw h w m.m2 m.m3 m.m4 m.m5 m.m6 m.m7) sm sa) h w hw hh _ m hc
    _ t hcc _ _ _ _ _ _ _ _ o3 o4 o5 o6 o7 o75 hP0 hWc hR1 hR1cT hAcT hAmc S).trans ?_
  exact rc_sg_out hw _ m (csRaw_okX h w hw hlb m o3 o4 (by omega) (by omega) (by omega)) t s0 sw sr sa sm I S
end ChainCXS

end PrimeAP
end
end

section
/-!
Adapted from wanyank, Task6e0f1bf5168b5b9e6f14218d.K12 (Apache-2.0).
-/

open CutSound
section
noncomputable section
namespace PrimeAP.PWord95
open CutSound.Word CutSound.SegQ CutSound.PWordSeg PrimeAP.PWordKind
def WRep (h w n : ℕ) (s : Bool) (V : ℕ) (X : ℕ → ℕ → ℤ) : Prop :=
  1 ≤ V → (V : ℤ) = ChainC.sgv s (Layout.enc ((2:ℤ) ^ w) h n X)
structure CoordRep {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {h : ℕ} (S : LinkG.Slot G h) (w : ℕ)
    (c : G → ℤ) (a0 n : ℕ) (P0 W R1 A Am : G → ℕ → ℕ) (s0 sw sr sa sm : Bool) (V0 Vw Vr Va Vm : ℕ) : Prop where
  p0 : WRep h w n s0 V0 (fun l b => LinkG.prjc S c P0 (a0 + l) b)
  wv : WRep h w (n + 1) sw Vw (fun l b => LinkG.prjc S c W (a0 + l) b)
  r1 : WRep h w n sr Vr (fun l b => LinkG.prjc S c R1 (a0 + l) b)
  av : WRep h w n sa Va (fun l b => LinkG.prjc S c A (a0 + l) b)
  am : WRep h w (n + 1) sm Vm (fun l b => LinkG.prjc S c Am (a0 + l) b)
structure GRep {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {h : ℕ} (S : LinkG.Slot G h) (w a0 n : ℕ)
    (P0 W R1 A Am : G → ℕ → ℕ) (V0 Vw Vr Va Vm : ℕ) : Prop where
  p0 : V0 = Layout.enc (2 ^ w) h n (fun l b => ∑ x ∈ Finset.univ.filter (fun x : G => S.sl x = b), P0 x (a0 + l))
  wv : Vw = Layout.enc (2 ^ w) h (n + 1)
    (fun l b => ∑ x ∈ Finset.univ.filter (fun x : G => S.sl x = b), W x (a0 + l))
  r1 : Vr = Layout.enc (2 ^ w) h n (fun l b => ∑ x ∈ Finset.univ.filter (fun x : G => S.sl x = b), R1 x (a0 + l))
  av : Va = Layout.enc (2 ^ w) h n (fun l b => ∑ x ∈ Finset.univ.filter (fun x : G => S.sl x = b), A x (a0 + l))
  am : Vm = Layout.enc (2 ^ w) h (n + 1)
    (fun l b => ∑ x ∈ Finset.univ.filter (fun x : G => S.sl x = b), Am x (a0 + l))
theorem irQ_eq {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {h : ℕ} (S : LinkG.Slot G h) (c : G → ℤ)
    (a0 n : ℕ) (P0 W R1 A Am : G → ℕ → ℕ) :
    OrdQD.irQ S c a0 n P0 W R1 A Am = ⟨n, n + 1, n, n, n + 1, fun l b => LinkG.prjc S c P0 (a0 + l) b,
      fun l b => LinkG.prjc S c W (a0 + l) b, fun l b => LinkG.prjc S c R1 (a0 + l) b,
      fun l b => LinkG.prjc S c A (a0 + l) b, fun l b => LinkG.prjc S c Am (a0 + l) b⟩ := rfl
theorem gQ_eq {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {h : ℕ} (S : LinkG.Slot G h) (a0 n : ℕ)
    (P0 W R1 A Am : G → ℕ → ℕ) :
    DomQ.gQ S a0 n P0 W R1 A Am = ⟨n, n + 1, n, n, n + 1,
      fun l b => ∑ x ∈ Finset.univ.filter (fun x : G => S.sl x = b), P0 x (a0 + l),
      fun l b => ∑ x ∈ Finset.univ.filter (fun x : G => S.sl x = b), W x (a0 + l),
      fun l b => ∑ x ∈ Finset.univ.filter (fun x : G => S.sl x = b), R1 x (a0 + l),
      fun l b => ∑ x ∈ Finset.univ.filter (fun x : G => S.sl x = b), A x (a0 + l),
      fun l b => ∑ x ∈ Finset.univ.filter (fun x : G => S.sl x = b), Am x (a0 + l)⟩ := rfl
theorem prjc_zero {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {h : ℕ} (S : LinkG.Slot G h) (c : G → ℤ)
    {F : G → ℕ → ℕ} {L : ℕ} (hF : ∀ x, F x L = 0) (b : ℕ) : LinkG.prjc S c F L b = 0 := by
  unfold LinkG.prjc LaneG.prj
  exact Finset.sum_eq_zero (fun x _ => by rw [hF x, Nat.cast_zero, mul_zero])
theorem prjc_one {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {h : ℕ} (S : LinkG.Slot G h) {c : G → ℤ}
    (hc : ∀ x, c x = 1) (F : G → ℕ → ℕ) (L b : ℕ) :
    LinkG.prjc S c F L b = ((∑ x ∈ Finset.univ.filter (fun x : G => S.sl x = b), F x L : ℕ) : ℤ) := by
  unfold LinkG.prjc LaneG.prj
  rw [Nat.cast_sum]
  exact Finset.sum_congr rfl (fun x _ => by rw [hc x, one_mul])
theorem enc_natCast (w h n : ℕ) (Y : ℕ → ℕ → ℕ) :
    ((Layout.enc (2 ^ w) h n Y : ℕ) : ℤ) = Layout.enc ((2:ℤ) ^ w) h n (fun l s => (Y l s : ℤ)) := by
  rw [← dw_enc]
  exact dw_cast w h n Y
theorem g_of {w h n V : ℕ} {X : ℕ → ℕ → ℤ} {Y : ℕ → ℕ → ℕ} (hV : (V : ℤ) = Layout.enc ((2:ℤ) ^ w) h n X)
    (hX : ∀ l s, s < h → X l s = (Y l s : ℤ)) : V = Layout.enc (2 ^ w) h n Y := by
  have e : ((Layout.enc (2 ^ w) h n Y : ℕ) : ℤ) = Layout.enc ((2:ℤ) ^ w) h n X := by
    rw [enc_natCast]
    exact PWordW5.enc_congr _ h n (fun l s hs => (hX l s hs).symm)
  exact Nat.cast_injective (hV.trans e.symm)
theorem sumF_neg0 (F : ℕ → ℕ → ℕ) (b J : ℕ) :
    ∀ es : List (ℕ × ℕ × Bool), (∀ e ∈ es, e.2.2 = false) → sumF F b J true es = 0
  | [], _ => rfl
  | (a, c, g) :: r, hpos => by
    have hg : g = false := hpos (a, c, g) List.mem_cons_self
    have ih := sumF_neg0 F b J r (fun e he => hpos e (List.mem_cons_of_mem _ he))
    show (if c = b ∧ g = true then F a J else 0) + sumF F b J true r = 0
    rw [ite_eq_right (fun hh : c = b ∧ g = true => absurd (hg.symm.trans hh.2) (by decide)), ih]
theorem digF0_lt {q hs w fs mode : ℕ} {es : List (ℕ × ℕ × Bool)}
    (hX : SegPSem.partOk q (hs, w, fs, mode, 0, es) = true) {F : ℕ → ℕ → ℕ} {J : ℕ}
    (hF : ∀ a < q, F a J < 64) (b : ℕ) : digF fs 0 F es b J < 2 ^ fs := by
  obtain ⟨_, _, _, _, hes, hslot⟩ := SegPSem.partOk_iff hX
  have hrows : ∀ e ∈ es, e.1 < q := fun e he => (hes e he).1
  have hP := PWordW5.sumF_le F hF false es hrows (b := b)
  have hp1 : 0 < 2 ^ fs := Nat.two_pow_pos fs
  have hd : digF fs 0 F es b J = sumF F b J false es := by
    unfold digF
    exact ite_eq_left rfl
  rw [hd]
  by_cases hb : b < hs
  · have hsb := (SegPSem.slot_bounds (hslot b hb)).1 rfl
    omega
  · have z0 := PWordW5.cntS_zero false (Nat.le_of_not_lt hb) es (fun e he => (hes e he).2)
    omega
theorem phi0_eq {fs lo hi a0 : ℕ} {F : ℕ → ℕ → ℕ} {es : List (ℕ × ℕ × Bool)} {Ψ : ℕ → ℕ → ℕ → ℤ} {r b : ℕ}
    (hneg : ∀ J, sumF F b J true es = 0)
    (hP : ∀ L, lo ≤ 3 * L + r → 3 * L + r < hi →
      ((sumF F b (3 * L + r) false es : ℕ) : ℤ) - ((sumF F b (3 * L + r) true es : ℕ) : ℤ) = Ψ r L b)
    (hZ : ∀ L, (3 * L + r < lo ∨ hi ≤ 3 * L + r) → Ψ r L b = 0) (l : ℕ) :
    pZ (digF fs 0 F es) lo hi a0 r l b = Ψ r (a0 + l) b := by
  unfold pZ pW winD
  have e : 3 * a0 + (3 * l + r) = 3 * (a0 + l) + r := by ring
  rw [e]
  by_cases hw : lo ≤ 3 * (a0 + l) + r ∧ 3 * (a0 + l) + r < hi
  · have hd : digF fs 0 F es b (3 * (a0 + l) + r) = sumF F b (3 * (a0 + l) + r) false es := by
      unfold digF
      exact ite_eq_left rfl
    rw [ite_eq_left hw, hd, ← hP (a0 + l) hw.1 hw.2, hneg, Nat.cast_zero, sub_zero]
  · rw [ite_eq_right hw, hZ (a0 + l) (by omega), Nat.cast_zero]
end PrimeAP.PWord95
end
end
section
noncomputable section
namespace PrimeAP.PWordG
open CutSound.Word CutSound.SegQ CutSound.PWordSeg PrimeAP.PWordKind
section Fine
variable {α : Type*}
variable {hh jj vv : α → ℕ} {q R3 cap a0 lo hi n K : ℕ} {cfg : S1DigQ.CfgT} {segs : List α} {hl ls : List ℕ}
theorem c64_of (C : FineCtx hh jj vv q R3 cap a0 lo hi n K cfg segs hl ls) {pfx sfx : S1DigQ.CfgT}
    {hs w fs mode bia : ℕ} {es : List (ℕ × ℕ × Bool)} (hsp : cfg = pfx ++ (hs, w, fs, mode, bia, es) :: sfx) :
    ∀ J, lo ≤ J → J < hi → ∀ a < q, fcntQ q R3 cap a J < 64 := by
  intro J h1 h2
  exact PWordW5.win64 hh jj vv segs lo C.hc (segOK_of C hsp rfl) J h1 (by rw [C.hend]; exact h2)
end Fine
section Parts
variable {q : ℕ} [NeZero q] {h : ℕ}
theorem zeroG (S : LinkG.Slot (ZMod q)ˣ h) (c : (ZMod q)ˣ → ℤ) {R B lo hi : ℕ} (hR0 : 0 < R)
    (elo : Edge.ideal (3 * R) lo ≤ 43) (ehi : B + 1 ≤ Edge.ideal (3 * R) hi) {r : ℕ} (hr : r < 3) (b L : ℕ)
    (hL : 3 * L + r < lo ∨ hi ≤ 3 * L + r) : LinkG.prjc S c (UnitTree.Pa q R B r) L b = 0 :=
  PWord95.prjc_zero (F := UnitTree.Pa q R B r) (L := L) S c
    (fun x => UnitTree.pa_zero_win hR0 elo ehi hr hL x) b
theorem coordG (S : LinkG.Slot (ZMod q)ˣ h) {t : Pilot.NodesL.Tab} {pm : List (List ℕ)}
    {ck : List (List (ℕ × ℕ × ℤ))} {cfg : S1DigQ.CfgT} (TC : TabCtx q t pm ck cfg)
    (hS : ∀ u, S.sl u = ClassQ.slq t u) {R M B a0 n lm p0 rt lo hi R3 cap : ℕ}
    (WC : WinCtx R M B a0 n lm p0 rt lo hi) (hR3 : 3 * R = R3) (hcap : B + 1 = cap)
    {i j w fs mode : ℕ} (hj : j < t.J) (hpm : pm.getD j [] = [i])
    (hX : PWordG.partOk q (h, w, fs, mode, 1, S1DigQ.ent cfg i) = true)
    (h64 : ∀ J, lo ≤ J → J < hi → ∀ a < q, fcntQ q R3 cap a J < 64) {F : ℕ}
    (hF : fw w h fs n (pW (digF fs 1 (fcntQ q R3 cap) (S1DigQ.ent cfg i)) lo hi a0) = F)
    (s0 s1 s2 s3 s4 : Bool) :
    PWord95.CoordRep S w (ClassQ.chq t j) a0 n (UnitTree.P0c q R B)
      (UnitTree.Wc q R B) (UnitTree.R1c q R B)
      (UnitTree.Fk q R M B 1) (UnitTree.Amc q R M B) s0 s1 s2 s3 s4
      (Pilot.WordsP.wordB h w fs n lm p0 rt 0 1 s0 [F]) (Pilot.WordsP.wordB h w fs n lm p0 rt 1 1 s1 [F])
      (Pilot.WordsP.wordB h w fs n lm p0 rt 2 1 s2 [F]) (Pilot.WordsP.wordB h w fs n lm p0 rt 3 1 s3 [F])
      (Pilot.WordsP.wordB h w fs n lm p0 rt 4 1 s4 [F]) := by
  subst hF hR3 hcap
  obtain ⟨R0, B1, n2, lmn, p02, rt2, a01, hlo, hhi, elo, ehi, emx⟩ := WC
  obtain ⟨hfs8, -, hw3, hhw, -, -⟩ := PWordG.partOk_iff hX
  have hhs : 0 < h := Nat.pos_of_ne_zero (fun h0 => by rw [h0, Nat.zero_mul] at hhw; omega)
  have hfs : 0 < fs := by omega
  have hD : ∀ b J, lo ≤ J → J < hi → digF fs 1 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i) b J < 2 ^ fs :=
    fun b J h1 h2 => (PWordW5.digF_lt (partOk_wide hX) (h64 J h1 h2) b).1
  have hN : ∀ b J, lo ≤ J → J < hi →
      sumF (fcntQ q (3 * R) (B + 1)) b J true (S1DigQ.ent cfg i) ≤ 2 ^ (fs - 1) :=
    fun b J h1 h2 => (PWordW5.digF_lt (partOk_wide hX) (h64 J h1 h2) b).2
  have hΦ : PWordW5.PhiOK S (ClassQ.chq t j) R B h fs n p0 rt a0 lo hi
      (digF fs 1 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i)) := by
    intro r hr l b _
    rw [hlo, hhi]
    exact PWordW5.phi_eq
      (Ψ := fun r L b => LinkG.prjc S (ClassQ.chq t j) (UnitTree.Pa q R B r) L b)
      (hN b) (fun L h1 _ => PWordW5.sgn_glob S hS TC.res TC.tabk TC.cfgk hj hpm TC.odd R0 B1 hr
        (by omega) b)
      (fun L hL => zeroG S _ R0 elo ehi hr b L hL) l
  have hZ1 : ∀ b, LinkG.prjc S (ClassQ.chq t j) (UnitTree.Pa q R B 2) (a0 - 1) b = 0 :=
    fun b => zeroG S _ R0 elo ehi (by norm_num) b _ (Or.inl (by omega))
  have hloM : Edge.ideal (3 * R) (3 * (a0 + lm)) ≤ M :=
    le_trans (PArr.ideal_mono (by omega)) (le_of_eq emx.symm)
  have hhiM : M ≤ Edge.ideal (3 * R) (3 * (a0 + lm) + 2) := le_of_eq emx
  have hhi3 : hi ≤ 3 * a0 + 3 * n := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact PWordW5.rep0 S (ClassQ.chq t j) (lm := lm) (s := s0) hhs hw3 hfs n2 p02 rt2 hD hhi3 hΦ
  · exact PWordW5.rep1 S (ClassQ.chq t j) (lm := lm) (s := s1) hhs hw3 hfs n2 p02 rt2 a01 hD hhi3
      hΦ hZ1
  · exact PWordW5.rep2 S (ClassQ.chq t j) (lm := lm) (s := s2) hhs hw3 hfs n2 p02 rt2 hD hhi3 hΦ
  · exact PWordW5.rep3 S (ClassQ.chq t j) (M := M) (lm := lm) (s := s3) hhs hw3 hfs n2 p02 rt2 hD
      hhi3 hΦ
  · exact PWordW5.rep4 S (ClassQ.chq t j) (s := s4) R0 hloM hhiM hhs hw3 hfs n2 lmn p02 rt2 hD
      hhi3 hΦ
theorem gG (S : LinkG.Slot (ZMod q)ˣ h) {t : Pilot.NodesL.Tab} {pm : List (List ℕ)}
    {ck : List (List (ℕ × ℕ × ℤ))} {cfg : S1DigQ.CfgT} (TC : TabCtx q t pm ck cfg)
    (hS : ∀ u, S.sl u = ClassQ.slq t u) {R M B a0 n lm p0 rt lo hi R3 cap : ℕ}
    (WC : WinCtx R M B a0 n lm p0 rt lo hi) (hR3 : 3 * R = R3) (hcap : B + 1 = cap)
    {i w fs mode : ℕ} (hj : 0 < t.J) (hpm : pm.getD 0 [] = [i])
    (hc1 : ∀ x : (ZMod q)ˣ, ClassQ.chq (q := q) t 0 x = 1)
    (hX : PWordG.partOk q (h, w, fs, mode, 0, S1DigQ.ent cfg i) = true)
    (hneg : ∀ e ∈ S1DigQ.ent cfg i, e.2.2 = false)
    (h64 : ∀ J, lo ≤ J → J < hi → ∀ a < q, fcntQ q R3 cap a J < 64) {F : ℕ}
    (hF : fw w h fs n (pW (digF fs 0 (fcntQ q R3 cap) (S1DigQ.ent cfg i)) lo hi a0) = F) (s : Bool) :
    PWord95.GRep S w a0 n (UnitTree.P0c q R B) (UnitTree.Wc q R B)
      (UnitTree.R1c q R B) (UnitTree.Fk q R M B 1) (UnitTree.Amc q R M B)
      (Pilot.WordsP.wordB h w fs n lm p0 rt 0 0 s [F]) (Pilot.WordsP.wordB h w fs n lm p0 rt 1 0 s [F])
      (Pilot.WordsP.wordB h w fs n lm p0 rt 2 0 s [F]) (Pilot.WordsP.wordB h w fs n lm p0 rt 3 0 s [F])
      (Pilot.WordsP.wordB h w fs n lm p0 rt 4 0 s [F]) := by
  subst hF hR3 hcap
  obtain ⟨R0, B1, n2, lmn, p02, rt2, a01, hlo, hhi, elo, ehi, emx⟩ := WC
  obtain ⟨hfs8, -, hw3, hhw, -, -⟩ := PWordG.partOk_iff hX
  have hhs : 0 < h := Nat.pos_of_ne_zero (fun h0 => by rw [h0, Nat.zero_mul] at hhw; omega)
  have hfs : 0 < fs := by omega
  have hφ : ∀ r l b, pW (digF fs 0 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i)) lo hi a0 r l b < 2 ^ fs :=
    fun r l b => PWordW5.winD_lt' (D := digF fs 0 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i)) (lo := lo)
      (hi := hi) (fun b J h1 h2 => PWord95.digF0_lt (partOk_wide hX) (h64 J h1 h2) b) _ _
  have hz : ∀ r l b, n ≤ l → pW (digF fs 0 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i)) lo hi a0 r l b = 0 :=
    fun r l b hl => winD_hi (by omega)
  have hΦ : ∀ r < 3, ∀ l b, b < h →
      ((pW (digF fs 0 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i)) lo hi a0 r l b : ℕ) : ℤ) - 0 =
        LinkG.prjc S (ClassQ.chq t 0) (UnitTree.Pa q R B r) (a0 + l) b := by
    intro r hr l b _
    rw [sub_zero]
    exact PWord95.phi0_eq
      (Ψ := fun r L b => LinkG.prjc S (ClassQ.chq t 0) (UnitTree.Pa q R B r) L b)
      (fun J => PWord95.sumF_neg0 _ b J _ hneg)
      (fun L h1 _ => PWordW5.sgn_glob S hS TC.res TC.tabk TC.cfgk hj hpm TC.odd R0 B1 hr (by omega) b)
      (fun L hL => zeroG S _ R0 elo ehi hr b L hL) l
  have hZ1 : ∀ b, LinkG.prjc S (ClassQ.chq t 0) (UnitTree.Pa q R B 2) (a0 - 1) b = 0 :=
    fun b => zeroG S _ R0 elo ehi (by norm_num) b _ (Or.inl (by omega))
  have hloM : Edge.ideal (3 * R) (3 * (a0 + lm)) ≤ M :=
    le_trans (PArr.ideal_mono (by omega)) (le_of_eq emx.symm)
  have hhiM : M ≤ Edge.ideal (3 * R) (3 * (a0 + lm) + 2) := le_of_eq emx
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have e := kind0_enc (w := w) (hs := h) (fs := fs) (S := n) (lm := lm)
      (pW (digF fs 0 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i)) lo hi a0) hhs hw3 hfs hφ
    rw [← wordB_m0 h w fs n lm p0 rt 0 s] at e
    refine PWord95.g_of e (fun l b hb => ?_)
    have e1 := PWordW5.lane_kA0
      (Ψp := fun r l b => ((pW (digF fs 0 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i)) lo hi a0 r l b : ℕ) : ℤ))
      (Ψb := fun _ _ _ => (0:ℤ))
      (Ψ := fun r L b => LinkG.prjc S (ClassQ.chq t 0) (UnitTree.Pa q R B r) L b)
      (a0 := a0) (hs := h) hΦ l b hb
    have z : kA0 (fun _ _ _ => (0:ℤ)) l b = 0 := rfl
    rw [z, sub_zero] at e1
    have e2 : kA0 (fun r l b => ((pW (digF fs 0 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i)) lo hi a0
        r l b : ℕ) : ℤ)) l b =
        LinkG.prjc S (ClassQ.chq t 0) (UnitTree.P0c q R B) (a0 + l) b := e1
    exact e2.trans (PWord95.prjc_one S hc1 _ _ _)
  · have e := kind1_enc (w := w) (hs := h) (fs := fs) (S := n) (lm := lm)
      (pW (digF fs 0 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i)) lo hi a0) hhs hw3 hfs hφ hz
    rw [← wordB_m0 h w fs n lm p0 rt 1 s] at e
    refine PWord95.g_of e (fun l b hb => ?_)
    have e1 := PWordW5.lane_kA1
      (Ψp := fun r l b => ((pW (digF fs 0 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i)) lo hi a0 r l b : ℕ) : ℤ))
      (Ψb := fun _ _ _ => (0:ℤ))
      (Ψ := fun r L b => LinkG.prjc S (ClassQ.chq t 0) (UnitTree.Pa q R B r) L b)
      (a0 := a0) (hs := h) a01 hΦ hZ1 l b hb
    have z : kA1 (fun _ _ _ => (0:ℤ)) l b = 0 := by simp only [kA1, mul_zero, add_zero, ite_self]
    rw [z, sub_zero] at e1
    have e2 : kA1 (fun r l b => ((pW (digF fs 0 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i)) lo hi a0
        r l b : ℕ) : ℤ)) l b =
        LinkG.prjc S (ClassQ.chq t 0) (UnitTree.Wc q R B) (a0 + l) b := by
      rw [PWordW5.prjc_wc]
      exact e1
    exact e2.trans (PWord95.prjc_one S hc1 _ _ _)
  · have e := kind2_enc (w := w) (hs := h) (fs := fs) (S := n) (lm := lm)
      (pW (digF fs 0 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i)) lo hi a0) hhs hw3 hfs hφ
    rw [← wordB_m0 h w fs n lm p0 rt 2 s] at e
    refine PWord95.g_of e (fun l b hb => ?_)
    have e1 := PWordW5.lane_kA2
      (Ψp := fun r l b => ((pW (digF fs 0 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i)) lo hi a0 r l b : ℕ) : ℤ))
      (Ψb := fun _ _ _ => (0:ℤ))
      (Ψ := fun r L b => LinkG.prjc S (ClassQ.chq t 0) (UnitTree.Pa q R B r) L b)
      (a0 := a0) (hs := h) hΦ l b hb
    have z : kA2 (fun _ _ _ => (0:ℤ)) l b = 0 := by simp only [kA2, add_zero]
    rw [z, sub_zero] at e1
    have e2 : kA2 (fun r l b => ((pW (digF fs 0 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i)) lo hi a0
        r l b : ℕ) : ℤ)) l b =
        LinkG.prjc S (ClassQ.chq t 0) (UnitTree.R1c q R B) (a0 + l) b := by
      rw [PWordW5.prjc_r1]
      exact e1
    exact e2.trans (PWord95.prjc_one S hc1 _ _ _)
  · have e := kind3_enc (w := w) (hs := h) (fs := fs) (S := n) (lm := lm)
      (pW (digF fs 0 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i)) lo hi a0) hhs hw3 hfs hφ
    rw [← wordB_m0 h w fs n lm p0 rt 3 s] at e
    refine PWord95.g_of e (fun l b hb => ?_)
    have e1 := PWordW5.lane_kA3
      (Ψp := fun r l b => ((pW (digF fs 0 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i)) lo hi a0 r l b : ℕ) : ℤ))
      (Ψb := fun _ _ _ => (0:ℤ))
      (Ψ := fun r L b => LinkG.prjc S (ClassQ.chq t 0) (UnitTree.Pa q R B r) L b)
      (a0 := a0) (hs := h) hΦ l b hb
    have z : kA3 (fun _ _ _ => (0:ℤ)) l b = 0 := by simp only [kA3, add_zero]
    rw [z, sub_zero] at e1
    have e2 : kA3 (fun r l b => ((pW (digF fs 0 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i)) lo hi a0
        r l b : ℕ) : ℤ)) l b =
        LinkG.prjc S (ClassQ.chq t 0) (UnitTree.Fk q R M B 1) (a0 + l) b := by
      rw [PWordW5.prjc_fk1]
      exact e1
    exact e2.trans (PWord95.prjc_one S hc1 _ _ _)
  · have e := kind4_enc (w := w) (hs := h) (fs := fs) (S := n) (lm := lm)
      (pW (digF fs 0 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i)) lo hi a0) hhs hw3 hfs hφ hz lmn
    rw [← wordB_m0 h w fs n lm p0 rt 4 s] at e
    refine PWord95.g_of e (fun l b hb => ?_)
    have e1 := PWordW5.lane_kA4 (lm := lm)
      (Ψp := fun r l b => ((pW (digF fs 0 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i)) lo hi a0 r l b : ℕ) : ℤ))
      (Ψb := fun _ _ _ => (0:ℤ))
      (Ψ := fun r L b => LinkG.prjc S (ClassQ.chq t 0) (UnitTree.Pa q R B r) L b)
      (a0 := a0) (hs := h) hΦ l b hb
    have z : kA4 lm (fun _ _ _ => (0:ℤ)) l b = 0 := by simp only [kA4, add_zero, ite_self]
    rw [z, sub_zero] at e1
    have e2 : kA4 lm (fun r l b => ((pW (digF fs 0 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i)) lo hi a0
        r l b : ℕ) : ℤ)) l b =
        LinkG.prjc S (ClassQ.chq t 0) (UnitTree.Amc q R M B) (a0 + l) b := by
      rw [PWordW5.prjc_amc S (ClassQ.chq t 0) R0 hloM hhiM]
      exact e1
    exact e2.trans (PWord95.prjc_one S hc1 _ _ _)
theorem tinsG (S : LinkG.Slot (ZMod q)ˣ h) {t : Pilot.NodesL.Tab} (hR : ClassQ.resB t q = true) {us : List ℕ}
    (hp : ((List.range t.nc).map (fun x => S1DigQ.rowI q (t.res.getD x 0))).Perm us)
    (hq2 : Nat.mod q 2 = 1) {R M B a0 n lm p0 rt lo hi R3 cap : ℕ}
    (WC : WinCtx R M B a0 n lm p0 rt lo hi) (hR3 : 3 * R = R3) (hcap : B + 1 = cap) {ft TW : ℕ}
    (hTW : 3 * ft = TW) (hft : 0 < ft) (fit : Fits ft (3 * n) (PArr.winF (PArr.dT q R3 cap us) lo hi a0))
    {FT : ℕ} (hFT : FT = packed ft (3 * n) (PArr.winF (PArr.dT q R3 cap us) lo hi a0)) :
    S1I.TIns h TW (DomQ.gQ S a0 n (UnitTree.P0c q R B) (UnitTree.Wc q R B)
      (UnitTree.R1c q R B) (UnitTree.Fk q R M B 1) (UnitTree.Amc q R M B))
      (Pilot.Words9.kind ft n lm 0 FT) (Pilot.Words9.kind ft n lm 1 FT) (Pilot.Words9.kind ft n lm 2 FT)
      (Pilot.Words9.kind ft n lm 3 FT) (Pilot.Words9.kind ft n lm 4 FT) := by
  have cov := WC.cov
  have hloM := WC.mlo
  have hhiM := WC.mhi
  obtain ⟨R0, B1, n2, lmn, p02, rt2, a01, hlo, hhi, elo, ehi, emx⟩ := WC
  refine PWordT.tins_gQ S (UnitTree.TPa q R B) hTW hft hFT fit lmn a01 ?_
    (fun r i hi => UnitTree.tpa_out cov r hi) (UnitTree.tot_p0 q R B) (UnitTree.tot_wc q R B)
    (UnitTree.tot_r1 q R B) (UnitTree.tot_fk1 q R M B) (UnitTree.tot_amc q R0 hloM hhiM)
  intro r hr l _
  exact (UnitTree.tpa_win (R := R) (B := B) (lo := lo) (hi := hi) (a0 := a0) hR hp hq2 R0 B1 hR3 hcap
    (by omega) elo ehi hr l).symm
theorem tpaG {t : Pilot.NodesL.Tab} (hR : ClassQ.resB t q = true) {us : List ℕ}
    (hp : ((List.range t.nc).map (fun x => S1DigQ.rowI q (t.res.getD x 0))).Perm us)
    (hq2 : Nat.mod q 2 = 1) {R M B a0 n lm p0 rt lo hi R3 cap : ℕ}
    (WC : WinCtx R M B a0 n lm p0 rt lo hi) (hR3 : 3 * R = R3) (hcap : B + 1 = cap) {ft : ℕ}
    (fit : Fits ft (3 * n) (PArr.winF (PArr.dT q R3 cap us) lo hi a0)) {r : ℕ} (hr : r < 3) (i : ℕ) :
    UnitTree.TPa q R B r i < 2 ^ ft := by
  have cov := WC.cov
  obtain ⟨R0, B1, n2, lmn, p02, rt2, a01, hlo, hhi, elo, ehi, emx⟩ := WC
  by_cases hout : i < a0 ∨ a0 + n ≤ i
  · rw [UnitTree.tpa_out (q := q) cov r hout]
    exact Nat.two_pow_pos _
  · obtain ⟨l, rfl⟩ : ∃ l, i = a0 + l := ⟨i - a0, by omega⟩
    rw [UnitTree.tpa_win (R := R) (B := B) (lo := lo) (hi := hi) (a0 := a0) hR hp hq2 R0 B1 hR3 hcap
      (by omega) elo ehi hr l]
    exact fit (3 * l + r) (by omega)
theorem gslG (S : LinkG.Slot (ZMod q)ˣ h) {t : Pilot.NodesL.Tab} {pm : List (List ℕ)}
    {ck : List (List (ℕ × ℕ × ℤ))} {cfg : S1DigQ.CfgT} (TC : TabCtx q t pm ck cfg)
    (hS : ∀ u, S.sl u = ClassQ.slq t u) {R M B a0 n lm p0 rt lo hi R3 cap : ℕ}
    (WC : WinCtx R M B a0 n lm p0 rt lo hi) (hR3 : 3 * R = R3) (hcap : B + 1 = cap)
    {i hs w fs mode : ℕ} (hj : 0 < t.J) (hpm : pm.getD 0 [] = [i])
    (hc1 : ∀ x : (ZMod q)ˣ, ClassQ.chq (q := q) t 0 x = 1)
    (hX : PWordG.partOk q (hs, w, fs, mode, 0, S1DigQ.ent cfg i) = true)
    (hneg : ∀ e ∈ S1DigQ.ent cfg i, e.2.2 = false)
    (h64 : ∀ J, lo ≤ J → J < hi → ∀ a < q, fcntQ q R3 cap a J < 64) {r : ℕ} (hr : r < 3) (l b : ℕ) :
    ∑ x ∈ Finset.univ.filter (fun x : (ZMod q)ˣ => S.sl x = b),
      UnitTree.Pa q R B r x (a0 + l) < 2 ^ fs := by
  subst hR3 hcap
  obtain ⟨R0, B1, n2, lmn, p02, rt2, a01, hlo, hhi, elo, ehi, emx⟩ := WC
  have hφ : pW (digF fs 0 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i)) lo hi a0 r l b < 2 ^ fs :=
    PWordW5.winD_lt' (D := digF fs 0 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i)) (lo := lo) (hi := hi)
      (fun b J h1 h2 => PWord95.digF0_lt (partOk_wide hX) (h64 J h1 h2) b) _ _
  have e := PWord95.phi0_eq (fs := fs) (lo := lo) (hi := hi) (a0 := a0) (F := fcntQ q (3 * R) (B + 1))
    (es := S1DigQ.ent cfg i)
    (Ψ := fun r L b => LinkG.prjc S (ClassQ.chq t 0) (UnitTree.Pa q R B r) L b) (r := r) (b := b)
    (fun J => PWord95.sumF_neg0 _ b J _ hneg)
    (fun L h1 _ => PWordW5.sgn_glob S hS TC.res TC.tabk TC.cfgk hj hpm TC.odd R0 B1 hr (by omega) b)
    (fun L hL => zeroG S _ R0 elo ehi hr b L hL) l
  have e2 : ((pW (digF fs 0 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i)) lo hi a0 r l b : ℕ) : ℤ) =
      LinkG.prjc S (ClassQ.chq t 0) (UnitTree.Pa q R B r) (a0 + l) b := e
  rw [PWord95.prjc_one S hc1] at e2
  have e3 : pW (digF fs 0 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i)) lo hi a0 r l b =
      ∑ x ∈ Finset.univ.filter (fun x : (ZMod q)ˣ => S.sl x = b), UnitTree.Pa q R B r x (a0 + l) := by
    exact_mod_cast e2
  rw [← e3]
  exact hφ
end Parts
section Words
variable {α : Type*} {hh jj vv : α → ℕ} {cfg : S1DigQ.CfgT} {segs : List α} {hl ls : List ℕ}
variable {q : ℕ} [NeZero q] {h : ℕ}
theorem coordW (S : LinkG.Slot (ZMod q)ˣ h) {t : Pilot.NodesL.Tab} {pm : List (List ℕ)}
    {ck : List (List (ℕ × ℕ × ℤ))} (TC : TabCtx q t pm ck cfg) (hS : ∀ u, S.sl u = ClassQ.slq t u)
    {R M B a0 n lm p0 rt lo hi R3 cap K : ℕ} (WC : WinCtx R M B a0 n lm p0 rt lo hi)
    (C : FineCtx hh jj vv q R3 cap a0 lo hi n K cfg segs hl ls) (hR3 : 3 * R = R3) (hcap : B + 1 = cap)
    {i j w fs pre L : ℕ} (hj : j < t.J) (hpm : pm.getD j [] = [i]) (hic : i < cfg.length)
    (hpt : (cfg.getD i (0, 0, 0, 0, 0, [])).1 = h ∧ (cfg.getD i (0, 0, 0, 0, 0, [])).2.1 = w ∧
      (cfg.getD i (0, 0, 0, 0, 0, [])).2.2.1 = fs ∧ (cfg.getD i (0, 0, 0, 0, 0, [])).2.2.2.2.1 = 1)
    (hpre : cfgWQ (cfg.take i) = pre) (hL : 2 * h * w = L) {F : ℕ}
    (hF : F = Pilot.WordsP.catS L K (Pilot.WordsP.leavesH a0 pre h w lo hl ls)) (s0 s1 s2 s3 s4 : Bool) :
    PWord95.CoordRep S w (ClassQ.chq t j) a0 n (UnitTree.P0c q R B)
      (UnitTree.Wc q R B) (UnitTree.R1c q R B)
      (UnitTree.Fk q R M B 1) (UnitTree.Amc q R M B) s0 s1 s2 s3 s4
      (Pilot.WordsP.wordB h w fs n lm p0 rt 0 1 s0 [F]) (Pilot.WordsP.wordB h w fs n lm p0 rt 1 1 s1 [F])
      (Pilot.WordsP.wordB h w fs n lm p0 rt 2 1 s2 [F]) (Pilot.WordsP.wordB h w fs n lm p0 rt 3 1 s3 [F])
      (Pilot.WordsP.wordB h w fs n lm p0 rt 4 1 s4 [F]) :=
  coordG S TC hS WC hR3 hcap (M := M) (lm := lm) hj hpm (partOk_of C (part_of hic hpt))
    (c64_of C (part_of hic hpt)) ((hF.trans (fine_of C (part_of hic hpt) hpre hL)).symm) s0 s1 s2 s3 s4
theorem gW (S : LinkG.Slot (ZMod q)ˣ h) {t : Pilot.NodesL.Tab} {pm : List (List ℕ)}
    {ck : List (List (ℕ × ℕ × ℤ))} (TC : TabCtx q t pm ck cfg) (hS : ∀ u, S.sl u = ClassQ.slq t u)
    {R M B a0 n lm p0 rt lo hi R3 cap K : ℕ} (WC : WinCtx R M B a0 n lm p0 rt lo hi)
    (C : FineCtx hh jj vv q R3 cap a0 lo hi n K cfg segs hl ls) (hR3 : 3 * R = R3) (hcap : B + 1 = cap)
    {i w fs pre L : ℕ} (hj : 0 < t.J) (hpm : pm.getD 0 [] = [i])
    (hc1 : ∀ x : (ZMod q)ˣ, ClassQ.chq (q := q) t 0 x = 1)
    (hic : i < cfg.length)
    (hpt : (cfg.getD i (0, 0, 0, 0, 0, [])).1 = h ∧ (cfg.getD i (0, 0, 0, 0, 0, [])).2.1 = w ∧
      (cfg.getD i (0, 0, 0, 0, 0, [])).2.2.1 = fs ∧ (cfg.getD i (0, 0, 0, 0, 0, [])).2.2.2.2.1 = 0)
    (hneg : ∀ e ∈ S1DigQ.ent cfg i, e.2.2 = false)
    (hpre : cfgWQ (cfg.take i) = pre) (hL : 2 * h * w = L) {F : ℕ}
    (hF : F = Pilot.WordsP.catS L K (Pilot.WordsP.leavesH a0 pre h w lo hl ls)) (s : Bool) :
    PWord95.GRep S w a0 n (UnitTree.P0c q R B) (UnitTree.Wc q R B)
      (UnitTree.R1c q R B) (UnitTree.Fk q R M B 1) (UnitTree.Amc q R M B)
      (Pilot.WordsP.wordB h w fs n lm p0 rt 0 0 s [F]) (Pilot.WordsP.wordB h w fs n lm p0 rt 1 0 s [F])
      (Pilot.WordsP.wordB h w fs n lm p0 rt 2 0 s [F]) (Pilot.WordsP.wordB h w fs n lm p0 rt 3 0 s [F])
      (Pilot.WordsP.wordB h w fs n lm p0 rt 4 0 s [F]) :=
  gG S TC hS WC hR3 hcap (M := M) (lm := lm) hj hpm hc1 (partOk_of C (part_of hic hpt)) hneg
    (c64_of C (part_of hic hpt)) ((hF.trans (fine_of C (part_of hic hpt) hpre hL)).symm) s
theorem tinsW (S : LinkG.Slot (ZMod q)ˣ h) {t : Pilot.NodesL.Tab} (hR : ClassQ.resB t q = true) {us : List ℕ}
    (hp : ((List.range t.nc).map (fun x => S1DigQ.rowI q (t.res.getD x 0))).Perm us)
    (hq2 : Nat.mod q 2 = 1) {R M B a0 n lm p0 rt lo hi R3 cap K : ℕ}
    (WC : WinCtx R M B a0 n lm p0 rt lo hi) (C : FineCtx hh jj vv q R3 cap a0 lo hi n K cfg segs hl ls)
    {ft : ℕ} (T : FineT hh jj vv q R3 cap ft cfg us segs) (hR3 : 3 * R = R3) (hcap : B + 1 = cap) {TW lw : ℕ}
    (hTW : 3 * ft = TW) (hft : 0 < ft) (hlw : cfgWQ cfg = lw) {FT : ℕ}
    (hFT : FT = Pilot.WordsP.catS ft K (Pilot.WordsP.leavesT a0 lw ft lo hl ls)) :
    S1I.TIns h TW (DomQ.gQ S a0 n (UnitTree.P0c q R B) (UnitTree.Wc q R B)
      (UnitTree.R1c q R B) (UnitTree.Fk q R M B 1) (UnitTree.Amc q R M B))
      (Pilot.Words9.kind ft n lm 0 FT) (Pilot.Words9.kind ft n lm 1 FT) (Pilot.Words9.kind ft n lm 2 FT)
      (Pilot.Words9.kind ft n lm 3 FT) (Pilot.Words9.kind ft n lm 4 FT) :=
  tinsG S hR hp hq2 WC hR3 hcap hTW hft (fitT_of C T) (hFT.trans (fineT_of C T hlw))
end Words
end PrimeAP.PWordG
end
end
end

section
/-! Adapted from wanyank, Task6e0f1bf5168b5b9e6f14218d, K12 (Apache-2.0). -/
noncomputable section
open CutSound

namespace PrimeAP
namespace One95
open Finset
theorem enc_sum (w h n : ℕ) (X : ℕ → ℕ → ℤ) :
    Layout.enc ((2:ℤ) ^ w) h n X =
      ∑ l ∈ range n, ∑ b ∈ range h, X l b * 2 ^ (2 * h * w * l + (h + b) * w) := by
  simp only [Layout.enc, Signed.gword, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun b _ => ?_))
  have e : ((2:ℤ) ^ w) ^ h * ((2:ℤ) ^ w) ^ b * (((2:ℤ) ^ w) ^ (2 * h)) ^ l =
      (2:ℤ) ^ (2 * h * w * l + (h + b) * w) := by
    simp only [← pow_mul, ← pow_add]
    congr 1
    ring
  rw [← e]
  ring
theorem one_of {p : Pilot.NodesPK.ParamsP} {j n h w V : ℕ} {s : Bool} {X f : ℕ → ℕ → ℤ}
    (hn1 : p.n1 = n) (hhs : p.hs = h) (hw : p.w.getD j 0 = w) (hlb : p.lb.getD j 0 = 2 * h * w)
    (hV : (V : ℤ) = ChainC.sgv s (Layout.enc ((2:ℤ) ^ w) h n X)) (hX : ∀ l b, b < h → X l b = f l b) :
    (V : ℤ) = if s then BridgeP.vOne p j f else - BridgeP.vOne p j f := by
  have e : Layout.enc ((2:ℤ) ^ w) h n X = BridgeP.vOne p j f := by
    unfold BridgeP.vOne
    rw [hn1, hhs, hw, hlb, enc_sum]
    exact Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun b hb => by
      rw [hX l b (Finset.mem_range.mp hb)]))
  rw [hV, e]
  cases s
  · rw [ChainC.sgv_false, ite_eq_right (show ¬ (false = true) by decide)]
  · rw [ChainC.sgv_true, ite_eq_left (show true = true from rfl)]
section Low
variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
theorem low_k {a0 : ℕ} {P0 W R1 A Am F2 F3 F4 F5 F6 F7 : G → ℕ → ℕ}
    (T : ChainLinkG.Tree P0 W R1 A Am F2 F3 F4 F5 F6 F7) {n0 nw nr na nm : ℕ}
    (Wn : ChainLinkG.OWin a0 P0 W R1 A Am n0 nw nr na nm) :
    LinkG.Low F2 (a0 + a0) ∧ LinkG.Low F3 (a0 + a0 + a0) ∧ LinkG.Low F4 (a0 + a0 + (a0 + a0)) ∧
      LinkG.Low F5 (a0 + a0 + (a0 + a0) + a0) ∧ LinkG.Low F6 (a0 + a0 + (a0 + a0) + (a0 + a0)) ∧
      LinkG.Low F7 (a0 + a0 + (a0 + a0) + a0 + (a0 + a0)) := by
  obtain ⟨l2, l4, l5⟩ := ChainLinkG.tree_lows T Wn
  refine ⟨l2, fun j hj x => ?_, l4, l5, fun j hj x => ?_, fun j hj x => ?_⟩
  · rw [T.t3]
    exact LinkG.cconv_low l2 Wn.lm j hj x
  · rw [T.t6]
    exact LinkG.cconv_low l4 l2 j hj x
  · rw [T.t7]
    exact LinkG.cconv_low l5 l2 j hj x
end Low
section Cnt
variable {q : ℕ} [NeZero q]
theorem low_of {t : Pilot.NodesL.Tab} (hR : ClassQ.resB t q = true)
    {R M B a0 n : ℕ} (hC : OrdQD.Cov R B a0 n) {k : ℕ} (hk1 : 1 ≤ k) (hk7 : k ≤ 7) {x : ℕ} (hx : x < t.nc)
    {b : ℕ} (hb : b < LaneQ.bsk a0 k) :
    Refined.cnt q (Refined.idx (B := B) R M k) (t.res.getD x 0) b = 0 := by
  have hco := ((ClassQ.resB_spec hR).2 x hx).2.1
  rw [UnitTree.cnt_kq _ hco]
  have Wn := UnitTree.owin_cov (q := q) (M := M) hC
  obtain ⟨l2, l3, l4, l5, l6, l7⟩ := low_k (UnitTree.treeQ q R M B) Wn
  interval_cases k
  · exact Wn.la b hb _
  · change b < 2 * a0 - 1 at hb
    exact l2 b (by omega) _
  · change b < 3 * a0 - 2 at hb
    exact l3 b (by omega) _
  · change b < 4 * a0 - 3 at hb
    exact l4 b (by omega) _
  · change b < 5 * a0 - 5 at hb
    exact l5 b (by omega) _
  · change b < 6 * a0 - 5 at hb
    exact l6 b (by omega) _
  · change b < 7 * a0 - 7 at hb
    exact l7 b (by omega) _
omit [NeZero q] in
theorem high1_of {t : Pilot.NodesL.Tab} (hR : ClassQ.resB t q = true)
    {R M B a0 n : ℕ} (hC : OrdQD.Cov R B a0 n) {x : ℕ} (hx : x < t.nc) {b : ℕ} (hb : a0 + n ≤ b) :
    Refined.cnt q (Refined.idx (B := B) R M 1) (t.res.getD x 0) b = 0 := by
  have hco := ((ClassQ.resB_spec hR).2 x hx).2.1
  rw [UnitTree.cnt_kq _ hco]
  exact UnitTree.fa_out (q := q) (M := M) hC (Or.inr hb) _
end Cnt
end One95

end PrimeAP
end
end

section
/-! Adapted from wanyank, Task6e0f1bf5168b5b9e6f14218d, K13 (Apache-2.0). -/
noncomputable section
open CutSound

namespace PrimeAP
namespace Out95G
open Finset
theorem dig_split {X M B lo d K : ℕ} (hX : X = lo + M * (d + B * K)) (hlo : lo < M) (hd : d < B) :
    Nat.mod (X / M) B = d := by
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le lo) hlo
  rw [hX, Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt hlo, zero_add, Layout.lmod_add_mul, Layout.lmod_of_lt hd]
theorem gw_lt (b : ℕ) (f : ℕ → ℕ) (hb : 0 < b) : ∀ n, (∀ i < n, f i < b) → Signed.gword b n f < b ^ n
  | 0, _ => by simp [Signed.gword]
  | n + 1, hf => by
    have ih := gw_lt b f hb n (fun i hi => hf i (by omega))
    have h1 : f n + 1 ≤ b := hf n (by omega)
    have e := Nat.mul_le_mul h1 (le_refl (b ^ n))
    rw [Layout.gword_succ, pow_succ]
    nlinarith
theorem gw_split3 (B s t : ℕ) (f : ℕ → ℕ) :
    Signed.gword B (s + (1 + t)) f =
      Signed.gword B s f + B ^ s * (f s + B * Signed.gword B t (fun j => f (s + (1 + j)))) := by
  rw [Layout.gword_split B s (1 + t) f, Layout.gword_split B 1 t]
  simp only [Signed.gword, Finset.sum_range_one, pow_zero, mul_one, add_zero, pow_one]
theorem enc_digit (w h n : ℕ) (D : ℕ → ℕ → ℕ) (hD : ∀ l < n, ∀ s < h, D l s < 2 ^ w) {l s : ℕ}
    (hl : l < n) (hs : s < h) :
    Nat.mod (Layout.enc (2 ^ w) h n D / 2 ^ (2 * h * w * l + (h + s) * w)) (2 ^ w) = D l s := by
  have hM : (2:ℕ) ^ (2 * h * w * l + (h + s) * w) = (((2:ℕ) ^ w) ^ (2 * h)) ^ l * (2 ^ w) ^ h * (2 ^ w) ^ s := by
    simp only [← pow_mul, ← pow_add]
    congr 1
    ring
  have hd := hD l hl s hs
  have hB : 0 < 2 ^ w := Nat.two_pow_pos w
  rw [hM]
  obtain ⟨r, rfl⟩ : ∃ r, n = l + (1 + r) := ⟨n - (l + 1), by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, h = s + (1 + t) := ⟨h - (s + 1), by omega⟩
  have hP : 0 < ((2:ℕ) ^ w) ^ (s + (1 + t)) := pow_pos hB _
  have hQ : 0 < ((2:ℕ) ^ w) ^ (2 * (s + (1 + t))) := pow_pos hB _
  have hV : ∀ i < l, ((2:ℕ) ^ w) ^ (s + (1 + t)) * Signed.gword (2 ^ w) (s + (1 + t)) (D i) <
      ((2:ℕ) ^ w) ^ (2 * (s + (1 + t))) := by
    intro i hi
    have g := gw_lt (2 ^ w) (D i) hB (s + (1 + t)) (fun j hj => hD i (by omega) j hj)
    have e : ((2:ℕ) ^ w) ^ (2 * (s + (1 + t))) = ((2:ℕ) ^ w) ^ (s + (1 + t)) * ((2:ℕ) ^ w) ^ (s + (1 + t)) := by
      ring
    rw [e]
    nlinarith
  have hG1 := gw_lt (((2:ℕ) ^ w) ^ (2 * (s + (1 + t))))
    (fun i => ((2:ℕ) ^ w) ^ (s + (1 + t)) * Signed.gword (2 ^ w) (s + (1 + t)) (D i)) hQ l hV
  have hGs : Signed.gword (2 ^ w) s (D l) + 1 ≤ ((2:ℕ) ^ w) ^ s :=
    gw_lt (2 ^ w) (D l) hB s (fun j hj => hD l (by omega) j (by omega))
  refine dig_split (lo := Signed.gword (((2:ℕ) ^ w) ^ (2 * (s + (1 + t)))) l
      (fun i => ((2:ℕ) ^ w) ^ (s + (1 + t)) * Signed.gword (2 ^ w) (s + (1 + t)) (D i)) +
      ((((2:ℕ) ^ w) ^ (2 * (s + (1 + t)))) ^ l * (((2:ℕ) ^ w) ^ (s + (1 + t)) * Signed.gword (2 ^ w) s (D l))))
    (K := Signed.gword (2 ^ w) t (fun j => D l (s + (1 + j))) + ((2:ℕ) ^ w) ^ t *
      Signed.gword (((2:ℕ) ^ w) ^ (2 * (s + (1 + t)))) r
        (fun j => ((2:ℕ) ^ w) ^ (s + (1 + t)) * Signed.gword (2 ^ w) (s + (1 + t)) (D (l + (1 + j))))) ?_ ?_ hd
  · unfold Layout.enc
    rw [gw_split3 _ l r, gw_split3 (2 ^ w) s t (D l)]
    ring
  · have a1 := Nat.mul_le_mul (le_refl ((((2:ℕ) ^ w) ^ (2 * (s + (1 + t)))) ^ l * ((2:ℕ) ^ w) ^ (s + (1 + t)))) hGs
    have a2 := Nat.mul_le_mul (le_refl ((((2:ℕ) ^ w) ^ (2 * (s + (1 + t)))) ^ l))
      (show 1 ≤ ((2:ℕ) ^ w) ^ (s + (1 + t)) from hP)
    nlinarith
theorem enc_lt (w h n : ℕ) (D : ℕ → ℕ → ℕ) (hD : ∀ l < n, ∀ s < h, D l s < 2 ^ w) :
    Layout.enc (2 ^ w) h n D < 2 ^ (2 * h * w * n) := by
  have hB : 0 < 2 ^ w := Nat.two_pow_pos w
  have e : (2:ℕ) ^ (2 * h * w * n) = (((2:ℕ) ^ w) ^ (2 * h)) ^ n := by
    simp only [← pow_mul]
    congr 1
    ring
  rw [e]
  unfold Layout.enc
  refine gw_lt _ _ (pow_pos hB _) n (fun i hi => ?_)
  show ((2:ℕ) ^ w) ^ h * Signed.gword (2 ^ w) h (D i) < ((2:ℕ) ^ w) ^ (2 * h)
  have g := gw_lt (2 ^ w) (D i) hB h (fun j hj => hD i hi j hj)
  have hP : 0 < ((2:ℕ) ^ w) ^ h := pow_pos hB _
  have e2 : ((2:ℕ) ^ w) ^ (2 * h) = ((2:ℕ) ^ w) ^ h * ((2:ℕ) ^ w) ^ h := by ring
  rw [e2]
  nlinarith
theorem slotD_enc {p : Pilot.NodesPK.ParamsP} {j h w n : ℕ} (hlb : p.lb.getD j 0 = 2 * h * w) (hhs : p.hs = h)
    (hw : p.w.getD j 0 = w) (D : ℕ → ℕ → ℕ) (hD : ∀ l < n, ∀ s < h, D l s < 2 ^ w) :
    (∀ l < n, ∀ b < p.hs, BridgeP.slotD p j (Layout.enc (2 ^ w) h n D) l b = D l b) ∧
      Layout.enc (2 ^ w) h n D < 2 ^ (p.lb.getD j 0 * n) := by
  refine ⟨fun l hl b hb => ?_, ?_⟩
  · have hb' : b < h := hhs ▸ hb
    unfold BridgeP.slotD
    rw [hlb, hhs, hw]
    exact enc_digit w h n D hD hl hb'
  · rw [hlb]
    exact enc_lt w h n D hD
theorem bz_val {w : ℕ} (hw : 2 ≤ w) (E : ℕ → ℕ → ℤ) (l s : ℕ) (hx : |E l s| < 2 ^ (w - 2)) :
    ((ChainR.bz w E l s : ℕ) : ℤ) = E l s + 2 ^ (w - 1) ∧ ChainR.bz w E l s < 2 ^ w := by
  unfold ChainR.bz
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 2 := ⟨w - 2, by omega⟩
  rw [show v + 2 - 2 = v by omega] at hx
  rw [show v + 2 - 1 = v + 1 by omega]
  have e1 : (2:ℤ) ^ (v + 1) = 2 * 2 ^ v := by ring
  have e2 : (2:ℕ) ^ (v + 2) = 4 * 2 ^ v := by ring
  obtain ⟨h1, h2⟩ := abs_lt.mp hx
  have hp : (0:ℤ) ≤ E l s + 2 ^ (v + 1) := by
    rw [e1]
    linarith
  have hc := Int.toNat_of_nonneg hp
  refine ⟨hc, ?_⟩
  have h3 : (((E l s + 2 ^ (v + 1)).toNat : ℕ) : ℤ) < ((4 * 2 ^ v : ℕ) : ℤ) := by
    rw [hc]
    push_cast
    rw [e1]
    linarith
  rw [e2]
  exact_mod_cast h3
theorem dig_lev {p : Pilot.NodesPK.ParamsP} {j h w n : ℕ} (hlb : p.lb.getD j 0 = 2 * h * w) (hhs : p.hs = h)
    (hw : p.w.getD j 0 = w) (hw2 : 2 ≤ w) (E : ℕ → ℕ → ℤ) (hE : ∀ l < n, ∀ s < h, |E l s| < 2 ^ (w - 2)) :
    (∀ l < n, ∀ b < p.hs,
      (BridgeP.slotD p j (Layout.enc (2 ^ w) h n (ChainR.bz w E)) l b : ℤ) = E l b + 2 ^ (w - 1)) ∧
      Layout.enc (2 ^ w) h n (ChainR.bz w E) < 2 ^ (p.lb.getD j 0 * n) := by
  have hD : ∀ l < n, ∀ s < h, ChainR.bz w E l s < 2 ^ w := fun l hl s hs => (bz_val hw2 E l s (hE l hl s hs)).2
  obtain ⟨h1, h2⟩ := slotD_enc hlb hhs hw (ChainR.bz w E) hD
  refine ⟨fun l hl b hb => ?_, h2⟩
  have hb' : b < h := hhs ▸ hb
  rw [h1 l hl b hb]
  exact (bz_val hw2 E l b (hE l hl b hb')).1
structure GBd (h b : ℕ) (J : ChainG.GIn) (m : ChainG.Len) : Prop where
  b2 : ∀ l < m.m2, ∀ s < h, ChainG.g2 h J l s < 2 ^ b
  b3 : ∀ l < m.m3, ∀ s < h, ChainG.g3 h J m l s < 2 ^ b
  b4 : ∀ l < m.m4, ∀ s < h, ChainG.g4 h J m l s < 2 ^ b
  b5 : ∀ l < m.m5, ∀ s < h, ChainG.g5 h J m l s < 2 ^ b
  b6 : ∀ l < m.m6, ∀ s < h, ChainG.g6 h J m l s < 2 ^ b
  b7 : ∀ l < m.m7, ∀ s < h, ChainG.g7 h J m l s < 2 ^ b
def gk (h : ℕ) (J : ChainG.GIn) (m : ChainG.Len) (k : ℕ) : ℕ → ℕ → ℕ :=
  match k with
  | 2 => ChainG.g2 h J
  | 3 => ChainG.g3 h J m
  | 4 => ChainG.g4 h J m
  | 5 => ChainG.g5 h J m
  | 6 => ChainG.g6 h J m
  | _ => ChainG.g7 h J m
theorem gb_k {h b : ℕ} {J : ChainG.GIn} {m : ChainG.Len} (B : GBd h b J m) :
    ∀ k, 2 ≤ k → k ≤ 7 → ∀ l < LaneQ.mlk 0 m k, ∀ s < h, gk h J m k l s < 2 ^ b := by
  intro k h2 h7
  interval_cases k
  · exact B.b2
  · exact B.b3
  · exact B.b4
  · exact B.b5
  · exact B.b6
  · exact B.b7
theorem real_dom {h : ℕ} {I : ChainR.SIn} {J : ChainG.GIn} (m : ChainG.Len) (D : SokG.DomIn I J) :
    ∀ k, 2 ≤ k → k ≤ 7 → ∀ l s, |LaneQ.levR h I m k l s| ≤ (gk h J m k l s : ℤ) := by
  intro k h2 h7 l s
  interval_cases k
  · have q := (ChainCXS.r2c_dom (h := h) (Or.inl rfl) false D).1 l s
    rw [ChainCXS.r2c_one] at q
    exact q
  · have q := (ChainCXS.r3c_dom (h := h) (Or.inl rfl) false m D).1 l s
    rw [ChainCXS.r3c_one] at q
    exact q
  · have q := (ChainCXS.r4c_dom (h := h) (Or.inl rfl) false m D).1 l s
    rw [ChainCXS.r4c_one] at q
    exact q
  · have q := (ChainCXS.r5c_dom (h := h) (Or.inl rfl) false m D).1 l s
    rw [ChainCXS.r5c_one] at q
    exact q
  · have q := (ChainCXS.r6c_dom (h := h) (Or.inl rfl) false m D).1 l s
    rw [ChainCXS.r6c_one] at q
    exact q
  · have q := (ChainCXS.r7c_dom (h := h) (Or.inl rfl) false m D).1 l s
    rw [ChainCXS.r7c_one] at q
    exact q
theorem stw_of {h w m n : ℕ} {s : Bool} {V : ℕ} {X : ℕ → ℕ → ℤ} (H : PWord95.WRep h w n s V X) (hV : 1 ≤ V) :
    ChainCXS.STw h w m s V (Layout.enc ((2:ℤ) ^ w) h n X) := by
  have e := H hV
  unfold ChainCXS.STw ChainR.TR Int.ModEq
  rw [← e]
theorem r_get (h w n : ℕ) (m : ChainG.Len) (A : ℕ) (I : ChainR.SIn) :
    ∀ k, 2 ≤ k → k ≤ 7 → (A :: ChainCXS.rcWords h w m 1 I).getD (k - 1) 0 =
      Layout.enc (2 ^ w) h (LaneQ.mlk n m k) (ChainR.bz w (LaneQ.levR h I m k)) := by
  intro k h2 h7
  interval_cases k
  · show Layout.enc (2 ^ w) h m.m2 (ChainR.bz w (ChainPXS.r2c 1 h false I)) =
      Layout.enc (2 ^ w) h m.m2 (ChainR.bz w (ChainR.r2 h false I))
    rw [ChainCXS.r2c_one]
  · show Layout.enc (2 ^ w) h m.m3 (ChainR.bz w (ChainPXS.r3c 1 h false I m)) =
      Layout.enc (2 ^ w) h m.m3 (ChainR.bz w (ChainR.r3 h false I m))
    rw [ChainCXS.r3c_one]
  · show Layout.enc (2 ^ w) h m.m4 (ChainR.bz w (ChainPXS.r4c 1 h false I m)) =
      Layout.enc (2 ^ w) h m.m4 (ChainR.bz w (ChainR.r4 h false I m))
    rw [ChainCXS.r4c_one]
  · show Layout.enc (2 ^ w) h m.m5 (ChainR.bz w (ChainPXS.r5c 1 h false I m)) =
      Layout.enc (2 ^ w) h m.m5 (ChainR.bz w (ChainR.r5 h false I m))
    rw [ChainCXS.r5c_one]
  · show Layout.enc (2 ^ w) h m.m6 (ChainR.bz w (ChainPXS.r6c 1 h false I m)) =
      Layout.enc (2 ^ w) h m.m6 (ChainR.bz w (ChainR.r6 h false I m))
    rw [ChainCXS.r6c_one]
  · show Layout.enc (2 ^ w) h m.m7 (ChainR.bz w (ChainPXS.r7c 1 h false I m)) =
      Layout.enc (2 ^ w) h m.m7 (ChainR.bz w (ChainR.r7 h false I m))
    rw [ChainCXS.r7c_one]
end Out95G
namespace BoxG
open Finset
def cuW (h w m2 m3 m4 m5 m6 m7 : ℕ) : Pilot.ChainH.CU :=
  ⟨Word.packed (2 * h * w) m2 (fun _ => 1), ChainG.mhW h w m2, ChainG.mhW h w m3, ChainG.mhW h w m4,
    ChainG.mhW h w m5, ChainG.mhW h w m6, ChainG.mhW h w m7⟩
theorem cstU_eq {α : Type} (h w m2 m3 m4 m5 m6 m7 : ℕ) (k : Pilot.ChainH.CU → α) :
    Pilot.ChainH.cstU h w m2 m3 m4 m5 m6 m7 k =
      ChainG.cstU h w m2 m3 m4 m5 m6 m7 (fun cu => k ⟨cu.one, cu.mh2, cu.mh3, cu.mh4, cu.mh5, cu.mh6, cu.mh7⟩) :=
  rfl
theorem cstU_pk {α : Type} (h w m2 m3 m4 m5 m6 m7 : ℕ) (hlb : 2 ≤ 2 * h * w) (k : Pilot.ChainH.CU → α)
    (h3 : m3 ≤ m2) (h4 : m4 ≤ m2) (h5 : m5 ≤ m2) (h6 : m6 ≤ m2) (h7 : m7 ≤ m2) :
    Pilot.ChainH.cstU h w m2 m3 m4 m5 m6 m7 k = k (cuW h w m2 m3 m4 m5 m6 m7) := by
  rw [cstU_eq]
  exact ChainG.cstU_spec h w m2 m3 m4 m5 m6 m7 hlb
    (fun cu => k ⟨cu.one, cu.mh2, cu.mh3, cu.mh4, cu.mh5, cu.mh6, cu.mh7⟩) h3 h4 h5 h6 h7
theorem chainG_pc {α : Type} (h : ℕ) (cu : Pilot.ChainH.CU) (w P0 W R1 A Am : ℕ) (k : List ℕ → α) :
    Pilot.ChainH.chainG h cu w P0 (W * Pilot.ChainH.cm h w) R1 (R1 * (Pilot.ChainH.cm h w <<< (2 * h * w)))
        (A * (Pilot.ChainH.cm h w <<< (2 * h * w))) (Am * Pilot.ChainH.cm h w) k =
      ChainG.chainG h ⟨cu.one, cu.mh2, cu.mh3, cu.mh4, cu.mh5, cu.mh6, cu.mh7⟩ w P0 (W * LayoutNat.cm h w) R1
        (R1 * LayoutNat.cT h w) (A * LayoutNat.cT h w) (Am * LayoutNat.cm h w) k :=
  rfl
set_option maxHeartbeats 8000000 in
theorem tB_eq (TW B t2 t3 t4 t5 t6 t7 P0 W R1 A Am : ℕ) :
    Pilot.ChainH.chainT TW B t2 t3 t4 t5 t6 t7 P0 W R1 A Am (fun _ D => D.all (fun d => d == 0)) =
      S1I.tBool TW B ⟨t2, t3, t4, t5, t6, t7⟩ P0 W R1 A Am := by
  simp only [S1I.tBool, Pilot.ChainH.chainT, ChainT.chainT, ChainUW.natStrict_eq, Word.strict_eq,
    Pilot.ChainH.tchk, ChainT.tchk]
set_option maxHeartbeats 8000000 in
theorem bodyGT_ok (h w b TW B t2 t3 t4 t5 t6 t7 : ℕ) (cu : Pilot.ChainH.CU) (G T : Pilot.Check95.WR) :
    Pilot.CheckP.bodyGT h w b TW B t2 t3 t4 t5 t6 t7 cu G T (fun ok _ => ok) =
      ((Pilot.ChainH.chainT TW B t2 t3 t4 t5 t6 t7 T.P0 T.W T.R1 T.A T.Am (fun _ D => D.all (fun d => d == 0)) &&
        (Pilot.CheckP.bodyGT h w b TW B t2 t3 t4 t5 t6 t7 cu G T (fun _ F => F)).all
          (fun f => (f &&& Pilot.ChainH.chkWord cu h w b) == 0)) && G.toList.all (fun v => Nat.ble 1 v)) := by
  simp only [Pilot.CheckP.bodyGT, Pilot.ChainH.chainG, Pilot.ChainH.chainT, ChainUW.natStrict_eq]
set_option maxHeartbeats 8000000 in
theorem bodyGT_out (h w b TW B t2 t3 t4 t5 t6 t7 : ℕ) (cu : Pilot.ChainH.CU) (G T : Pilot.Check95.WR) :
    Pilot.CheckP.bodyGT h w b TW B t2 t3 t4 t5 t6 t7 cu G T (fun _ F => F) =
      Pilot.ChainH.chainG h cu w G.P0 (G.W * Pilot.ChainH.cm h w) G.R1 (G.R1 * (Pilot.ChainH.cm h w <<< (2 * h * w)))
        (G.A * (Pilot.ChainH.cm h w <<< (2 * h * w))) (G.Am * Pilot.ChainH.cm h w) (fun F => F) := by
  simp only [Pilot.CheckP.bodyGT, Pilot.ChainH.chainG, Pilot.ChainH.chainT, ChainUW.natStrict_eq]
theorem tins_wr {h TW : ℕ} {J : ChainG.GIn} {re : Pilot.Check95.WR} {V0 Vw Vr Va Vm : ℕ}
    (hre : re = ⟨V0, Vw, Vr, Va, Vm⟩) (H : S1I.TIns h TW J V0 Vw Vr Va Vm) :
    S1I.TIns h TW J re.P0 re.W re.R1 re.A re.Am := by
  subst hre
  exact H
theorem levR_gk (h : ℕ) (J : ChainG.GIn) (m : ChainG.Len) :
    ∀ k, 2 ≤ k → k ≤ 7 → LaneQ.levR h (ChainLinkG.toS J) m k = SokG.castA (Out95G.gk h J m k) := by
  obtain ⟨-, e2, e3, e4, e5, e6, e7⟩ := LaneQ.levR_toS h J m
  intro k h2 h7
  interval_cases k
  · exact e2
  · exact e3
  · exact e4
  · exact e5
  · exact e6
  · exact e7
theorem gfit {h w : ℕ} {J : ChainG.GIn} {m : ChainG.Len} (ok : ChainG.GOK h w J m) (n : ℕ) :
    ∀ k, 2 ≤ k → k ≤ 7 → ∀ l < LaneQ.mlk n m k, ∀ s < h, Out95G.gk h J m k l s < 2 ^ w := by
  intro k h2 h7
  interval_cases k
  · exact ChainG.g2_fit h w m.m2 J ok.U2
  · exact (LayoutNat.fold_fits w h m.m3 _ ok.U3).2
  · exact (LayoutNat.fold_fits w h m.m4 _ ok.U4).2
  · exact (LayoutNat.fold_fits w h m.m5 _ ok.U5).2
  · exact (LayoutNat.fold_fits w h m.m6 _ ok.U6).2
  · exact (LayoutNat.fold_fits w h m.m7 _ ok.U7).2
theorem g_get (h w n m2 m3 m4 m5 m6 m7 A : ℕ) (J : ChainG.GIn) :
    ∀ k, 2 ≤ k → k ≤ 7 → (A :: [Layout.enc (2 ^ w) h m2 (ChainG.g2 h J),
      Layout.enc (2 ^ w) h m3 (ChainG.g3 h J ⟨m2, m3, m4, m5, m6, m7⟩),
      Layout.enc (2 ^ w) h m4 (ChainG.g4 h J ⟨m2, m3, m4, m5, m6, m7⟩),
      Layout.enc (2 ^ w) h m5 (ChainG.g5 h J ⟨m2, m3, m4, m5, m6, m7⟩),
      Layout.enc (2 ^ w) h m6 (ChainG.g6 h J ⟨m2, m3, m4, m5, m6, m7⟩),
      Layout.enc (2 ^ w) h m7 (ChainG.g7 h J ⟨m2, m3, m4, m5, m6, m7⟩)]).getD (k - 1) 0 =
      Layout.enc (2 ^ w) h (LaneQ.mlk n ⟨m2, m3, m4, m5, m6, m7⟩ k) (Out95G.gk h J ⟨m2, m3, m4, m5, m6, m7⟩ k) := by
  intro k h2 h7
  interval_cases k <;> rfl
section Gen
variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {h : ℕ}
theorem grep_wr {S : LinkG.Slot G h} {w a0 n : ℕ} {P0 W R1 A Am : G → ℕ → ℕ} {re : Pilot.Check95.WR}
    {V0 Vw Vr Va Vm : ℕ} (hre : re = ⟨V0, Vw, Vr, Va, Vm⟩)
    (H : PWord95.GRep S w a0 n P0 W R1 A Am V0 Vw Vr Va Vm) :
    PWord95.GRep S w a0 n P0 W R1 A Am re.P0 re.W re.R1 re.A re.Am := by
  subst hre
  exact H
theorem irQ_toS (S : LinkG.Slot G h) {c : G → ℤ} (hc : ∀ x, c x = 1) (a0 n : ℕ) (P0 W R1 A Am : G → ℕ → ℕ) :
    OrdQD.irQ S c a0 n P0 W R1 A Am = ChainLinkG.toS (DomQ.gQ S a0 n P0 W R1 A Am) := by
  have e : ∀ F : G → ℕ → ℕ, (fun l b => LinkG.prjc S c F (a0 + l) b) =
      SokG.castA (fun l b => ∑ x ∈ Finset.univ.filter (fun x : G => S.sl x = b), F x (a0 + l)) := fun F => by
    funext l b
    exact PWord95.prjc_one S hc F (a0 + l) b
  rw [PWord95.irQ_eq, e P0, e W, e R1, e A, e Am]
  rfl
set_option maxHeartbeats 4000000 in
theorem gbox (S : LinkG.Slot G h) {w b TW a0 n m2 m3 m4 m5 m6 m7 t2 t3 t4 t5 t6 t7 : ℕ}
    {P0 W R1 A Am : G → ℕ → ℕ} {Gw Tw : Pilot.Check95.WR}
    (hw : 0 < w) (hh : 0 < h) (hbw : b ≤ w) (hlb : 2 ≤ 2 * h * w)
    (h3 : m3 ≤ m2) (h4 : m4 ≤ m2) (h5 : m5 ≤ m2) (h6 : m6 ≤ m2) (h7 : m7 ≤ m2)
    (hGR : PWord95.GRep S w a0 n P0 W R1 A Am Gw.P0 Gw.W Gw.R1 Gw.A Gw.Am)
    (hTI : S1I.TIns h TW (DomQ.gQ S a0 n P0 W R1 A Am) Tw.P0 Tw.W Tw.R1 Tw.A Tw.Am)
    (lit : S1I.TLit TW w ⟨t2, t3, t4, t5, t6, t7⟩)
    (hl : ChainLink.LinkLen ⟨m2, m3, m4, m5, m6, m7⟩ ⟨t2, t3, t4, t5, t6, t7⟩)
    (b0 : ∀ i, ChainLink.tot h (DomQ.gQ S a0 n P0 W R1 A Am).p0 i < 2 ^ (TW - 1))
    (bw : ∀ i, ChainLink.tot h (DomQ.gQ S a0 n P0 W R1 A Am).wv i < 2 ^ (TW - 1))
    (br : ∀ i, ChainLink.tot h (DomQ.gQ S a0 n P0 W R1 A Am).r1 i < 2 ^ (TW - 1))
    (ba : ∀ i, ChainLink.tot h (DomQ.gQ S a0 n P0 W R1 A Am).av i < 2 ^ (TW - 1))
    (bm : ∀ i, ChainLink.tot h (DomQ.gQ S a0 n P0 W R1 A Am).am i < 2 ^ (TW - 1))
    (hG : Pilot.ChainH.cstU h w m2 m3 m4 m5 m6 m7 (fun cu => Pilot.CheckP.bodyGT h w b TW w t2 t3 t4 t5 t6 t7
      cu Gw Tw (fun ok _ => ok)) = true) :
    Pilot.ChainH.cstU h w m2 m3 m4 m5 m6 m7 (fun cu => Pilot.CheckP.bodyGT h w b TW w t2 t3 t4 t5 t6 t7
        cu Gw Tw (fun _ F => F)) =
      [Layout.enc (2 ^ w) h m2 (ChainG.g2 h (DomQ.gQ S a0 n P0 W R1 A Am)),
       Layout.enc (2 ^ w) h m3 (ChainG.g3 h (DomQ.gQ S a0 n P0 W R1 A Am) ⟨m2, m3, m4, m5, m6, m7⟩),
       Layout.enc (2 ^ w) h m4 (ChainG.g4 h (DomQ.gQ S a0 n P0 W R1 A Am) ⟨m2, m3, m4, m5, m6, m7⟩),
       Layout.enc (2 ^ w) h m5 (ChainG.g5 h (DomQ.gQ S a0 n P0 W R1 A Am) ⟨m2, m3, m4, m5, m6, m7⟩),
       Layout.enc (2 ^ w) h m6 (ChainG.g6 h (DomQ.gQ S a0 n P0 W R1 A Am) ⟨m2, m3, m4, m5, m6, m7⟩),
       Layout.enc (2 ^ w) h m7 (ChainG.g7 h (DomQ.gQ S a0 n P0 W R1 A Am) ⟨m2, m3, m4, m5, m6, m7⟩)] ∧
    ChainG.GOK h w (DomQ.gQ S a0 n P0 W R1 A Am) ⟨m2, m3, m4, m5, m6, m7⟩ ∧
    Out95G.GBd h b (DomQ.gQ S a0 n P0 W R1 A Am) ⟨m2, m3, m4, m5, m6, m7⟩ := by
  have hG2 : Pilot.CheckP.bodyGT h w b TW w t2 t3 t4 t5 t6 t7 (cuW h w m2 m3 m4 m5 m6 m7) Gw Tw
      (fun ok _ => ok) = true :=
    (cstU_pk h w m2 m3 m4 m5 m6 m7 hlb (fun cu => Pilot.CheckP.bodyGT h w b TW w t2 t3 t4 t5 t6 t7 cu Gw Tw
      (fun ok _ => ok)) h3 h4 h5 h6 h7).symm.trans hG
  rw [bodyGT_ok] at hG2
  obtain ⟨hTC, -⟩ := ChainCXS.band_split hG2
  obtain ⟨hT, hC⟩ := ChainCXS.band_split hTC
  rw [tB_eq] at hT
  have tok := S1I.tok_of_S1 h TW w (DomQ.gQ S a0 n P0 W R1 A Am) ⟨t2, t3, t4, t5, t6, t7⟩ Tw.P0 Tw.W Tw.R1 Tw.A
    Tw.Am hTI lit (fun i _ => b0 i) (fun i _ => bw i) (fun i _ => br i) (fun i _ => ba i) (fun i _ => bm i) hT
  have ok := ChainLink.GOK_of_TOK h TW w (DomQ.gQ S a0 n P0 W R1 A Am) ⟨m2, m3, m4, m5, m6, m7⟩
    ⟨t2, t3, t4, t5, t6, t7⟩ hl tok
  have hout : Pilot.CheckP.bodyGT h w b TW w t2 t3 t4 t5 t6 t7 (cuW h w m2 m3 m4 m5 m6 m7) Gw Tw (fun _ F => F) =
      [Layout.enc (2 ^ w) h m2 (ChainG.g2 h (DomQ.gQ S a0 n P0 W R1 A Am)),
       Layout.enc (2 ^ w) h m3 (ChainG.g3 h (DomQ.gQ S a0 n P0 W R1 A Am) ⟨m2, m3, m4, m5, m6, m7⟩),
       Layout.enc (2 ^ w) h m4 (ChainG.g4 h (DomQ.gQ S a0 n P0 W R1 A Am) ⟨m2, m3, m4, m5, m6, m7⟩),
       Layout.enc (2 ^ w) h m5 (ChainG.g5 h (DomQ.gQ S a0 n P0 W R1 A Am) ⟨m2, m3, m4, m5, m6, m7⟩),
       Layout.enc (2 ^ w) h m6 (ChainG.g6 h (DomQ.gQ S a0 n P0 W R1 A Am) ⟨m2, m3, m4, m5, m6, m7⟩),
       Layout.enc (2 ^ w) h m7 (ChainG.g7 h (DomQ.gQ S a0 n P0 W R1 A Am) ⟨m2, m3, m4, m5, m6, m7⟩)] := by
    rw [bodyGT_out, chainG_pc, hGR.p0, hGR.wv, hGR.r1, hGR.av, hGR.am, LayoutNat.enc_mul_cT,
      LayoutNat.enc_mul_cT]
    exact ChainG.chainG_spec h w hw hh _ (DomQ.gQ S a0 n P0 W R1 A Am) ⟨m2, m3, m4, m5, m6, m7⟩ (fun F => F)
      (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) ok
  have hck : Pilot.ChainH.chkWord (cuW h w m2 m3 m4 m5 m6 m7) h w b =
      Word.packed (2 * h * w) m2 (fun _ => LayoutNat.patChk h w b) :=
    Guard.one_mul_const (2 * h * w) m2 (Pilot.ChainH.patChk h w b)
  rw [hout, hck] at hC
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hC
  obtain ⟨c2, c3, c4, c5, c6, c7⟩ := hC
  have fit := gfit ok 0
  refine ⟨(cstU_pk h w m2 m3 m4 m5 m6 m7 hlb (fun cu => Pilot.CheckP.bodyGT h w b TW w t2 t3 t4 t5 t6 t7 cu Gw Tw
    (fun _ F => F)) h3 h4 h5 h6 h7).trans hout, ok, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact Bridge95.gchk_digits w h m2 m2 b hw hh hbw (le_refl _) (ChainG.g2 h (DomQ.gQ S a0 n P0 W R1 A Am))
      (fit 2 (by norm_num) (by norm_num)) c2
  · exact Bridge95.gchk_digits w h m3 m2 b hw hh hbw h3
      (ChainG.g3 h (DomQ.gQ S a0 n P0 W R1 A Am) ⟨m2, m3, m4, m5, m6, m7⟩) (fit 3 (by norm_num) (by norm_num)) c3
  · exact Bridge95.gchk_digits w h m4 m2 b hw hh hbw h4
      (ChainG.g4 h (DomQ.gQ S a0 n P0 W R1 A Am) ⟨m2, m3, m4, m5, m6, m7⟩) (fit 4 (by norm_num) (by norm_num)) c4
  · exact Bridge95.gchk_digits w h m5 m2 b hw hh hbw h5
      (ChainG.g5 h (DomQ.gQ S a0 n P0 W R1 A Am) ⟨m2, m3, m4, m5, m6, m7⟩) (fit 5 (by norm_num) (by norm_num)) c5
  · exact Bridge95.gchk_digits w h m6 m2 b hw hh hbw h6
      (ChainG.g6 h (DomQ.gQ S a0 n P0 W R1 A Am) ⟨m2, m3, m4, m5, m6, m7⟩) (fit 6 (by norm_num) (by norm_num)) c6
  · exact Bridge95.gchk_digits w h m7 m2 b hw hh hbw h7
      (ChainG.g7 h (DomQ.gQ S a0 n P0 W R1 A Am) ⟨m2, m3, m4, m5, m6, m7⟩) (fit 7 (by norm_num) (by norm_num)) c7
theorem coord_wr {S : LinkG.Slot G h} {w : ℕ} {c : G → ℤ} {a0 n : ℕ} {P0 W R1 A Am : G → ℕ → ℕ}
    {s0 sw sr sa sm : Bool} {re : Pilot.Check95.WR} {V0 Vw Vr Va Vm : ℕ} (hre : re = ⟨V0, Vw, Vr, Va, Vm⟩)
    (H : PWord95.CoordRep S w c a0 n P0 W R1 A Am s0 sw sr sa sm V0 Vw Vr Va Vm) :
    PWord95.CoordRep S w c a0 n P0 W R1 A Am s0 sw sr sa sm re.P0 re.W re.R1 re.A re.Am := by
  subst hre
  exact H
end Gen
theorem x_posA {x : Pilot.Check95.WR} (hx : x.toList.all (fun v => Nat.ble 1 v) = true) : 1 ≤ x.A :=
  Nat.le_of_ble_eq_true (List.all_eq_true.mp hx x.A (by simp [Pilot.Check95.WR.toList]))
theorem wrA (a b c d e : ℕ) : (Pilot.Check95.WR.mk a b c d e).A = d := rfl
def trunc (p : Pilot.NodesPK.ParamsP) (d : ℕ → ℕ → ℕ → ℕ → ℤ) (j k l b : ℕ) : ℤ :=
  if 1 ≤ k ∧ k ≤ 7 ∧ l < BridgeP.lenP p k ∧ b < p.hs then d j k l b else 0
theorem trunc_eq {p : Pilot.NodesPK.ParamsP} {d : ℕ → ℕ → ℕ → ℕ → ℤ} {j k l b : ℕ} (h1 : 1 ≤ k) (h7 : k ≤ 7)
    (hl : l < BridgeP.lenP p k) (hb : b < p.hs) : trunc p d j k l b = d j k l b := by
  unfold trunc
  rw [ite_eq_left ⟨h1, h7, hl, hb⟩]
theorem lanesOK_trunc {p : Pilot.NodesPK.ParamsP} {outs : List (List ℕ)} {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hslot : ∀ x < p.t.nc, p.slot.getD x 0 < p.hs)
    (len : outs.length = p.t.J)
    (one : ∀ j < p.t.J, ((outs.getD j []).getD 0 0 : ℤ) =
      (if p.pos1.getD j true then BridgeP.vOne p j (d j 1) else - BridgeP.vOne p j (d j 1)))
    (dig : ∀ j < p.t.J, ∀ k, 2 ≤ k → k ≤ 7 → ∀ l < BridgeP.lenP p k, ∀ b < p.hs,
      (BridgeP.slotD p j ((outs.getD j []).getD (k - 1) 0) l b : ℤ) =
        d j k l b + (p.t.biasA j : ℤ) * 2 ^ (p.w.getD j 0 - 1))
    (top : ∀ j < p.t.J, ∀ k, 2 ≤ k → k ≤ 7 → (outs.getD j []).getD (k - 1) 0 < 2 ^ (p.lb.getD j 0 * BridgeP.lenP p k))
    (bnd : ∀ j < p.t.J, ∀ k, 1 ≤ k → k ≤ 7 → ∀ l < BridgeP.lenP p k, ∀ b < p.hs,
      |d j k l b| < 2 ^ (p.w.getD j 0 - 2))
    (lane : ∀ k, 1 ≤ k → k ≤ 7 → ∀ l < BridgeP.lenP p k, ∀ x < p.t.nc,
      (p.t.N : ℤ) * (BridgeP.cntP p k x (BridgeP.baseP p k + l) : ℤ) =
        ∑ j ∈ range p.t.J, p.t.kA j x * d j k l (p.slot.getD x 0))
    (low : ∀ k, 1 ≤ k → k ≤ 7 → ∀ x < p.t.nc, ∀ b < BridgeP.baseP p k, BridgeP.cntP p k x b = 0)
    (high1 : ∀ x < p.t.nc, ∀ b, p.a0 + p.n1 ≤ b → BridgeP.cntP p 1 x b = 0) :
    BridgeP.LanesOKP p outs (trunc p d) := by
  have hv : ∀ j, BridgeP.vOne p j (trunc p d j 1) = BridgeP.vOne p j (d j 1) := fun j => by
    unfold BridgeP.vOne
    refine Finset.sum_congr rfl (fun l hl => Finset.sum_congr rfl (fun b hb => ?_))
    have hl' : l < BridgeP.lenP p 1 := by
      unfold BridgeP.lenP
      rw [ite_eq_left rfl]
      exact Finset.mem_range.mp hl
    rw [trunc_eq (le_refl 1) (by norm_num) hl' (Finset.mem_range.mp hb)]
  refine ⟨len, fun j hj => ?_, fun j hj k h2 h7 l hl b hb => ?_, top, fun j hj k l b => ?_,
    fun k h1 h7 l hl x hx => ?_, low, high1⟩
  · rw [hv j]
    exact one j hj
  · rw [trunc_eq (by omega) h7 hl hb]
    exact dig j hj k h2 h7 l hl b hb
  · by_cases hc : (1 ≤ k ∧ k ≤ 7 ∧ l < BridgeP.lenP p k ∧ b < p.hs)
    · unfold trunc
      rw [ite_eq_left hc]
      exact bnd j hj k hc.1 hc.2.1 l hc.2.2.1 b hc.2.2.2
    · unfold trunc
      rw [ite_eq_right hc, abs_zero]
      exact pow_pos (by norm_num) _
  · rw [lane k h1 h7 l hl x hx]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [trunc_eq h1 h7 hl (hslot x hx)]
end BoxG
namespace CompG
open Finset CutSound.PDesc
def tabC (p : Pilot.NodesPK.ParamsP) : Pilot.NodesL.Tab := { p.t with sl := p.slot }
theorem tabC_self {p : Pilot.NodesPK.ParamsP} (h : p.slot = p.t.sl) : tabC p = p.t := by
  unfold tabC
  rw [h]
structure CompOK (p : Pilot.NodesPK.ParamsP) (o : List Pilot.Check95.WR) (d : ℕ → ℕ → ℕ → ℕ → ℤ) (j : ℕ) :
    Prop where
  one : ((((p.outs o).getD j []).getD 0 0 : ℕ) : ℤ) =
    (if p.pos1.getD j true then BridgeP.vOne p j (d j 1) else - BridgeP.vOne p j (d j 1))
  dig : ∀ k, 2 ≤ k → k ≤ 7 → ∀ l < BridgeP.lenP p k, ∀ b < p.hs,
    (BridgeP.slotD p j (((p.outs o).getD j []).getD (k - 1) 0) l b : ℤ) =
      d j k l b + (p.t.biasA j : ℤ) * 2 ^ (p.w.getD j 0 - 1)
  top : ∀ k, 2 ≤ k → k ≤ 7 → ((p.outs o).getD j []).getD (k - 1) 0 < 2 ^ (p.lb.getD j 0 * BridgeP.lenP p k)
  bnd : ∀ k, 1 ≤ k → k ≤ 7 → ∀ l < BridgeP.lenP p k, ∀ b < p.hs, |d j k l b| < 2 ^ (p.w.getD j 0 - 2)
structure JFacts (D : PDesc) (p : Pilot.NodesPK.ParamsP) (t : Pilot.NodesL.Tab) (kd : List ℕ) : Prop where
  hJ : p.t.J = t.J
  J0 : 0 < t.J
  k0 : kd.getD 0 0 = 0
  lb0 : p.lb.getD 0 0 = 2 * D.hs * D.wG
  w0 : p.w.getD 0 0 = D.wG
  b0 : p.t.biasA 0 = 0
  pos0 : p.pos1.getD 0 true = true
  lbj : ∀ j < t.J, 1 ≤ j → p.lb.getD j 0 = 2 * D.hs * D.w
  wj : ∀ j < t.J, 1 ≤ j → p.w.getD j 0 = D.w
  bj : ∀ j < t.J, 1 ≤ j → p.t.biasA j = 1
theorem zlt {a b : ℕ} {x : ℤ} (hx : x < 2 ^ a) (hab : a ≤ b) : x < 2 ^ b := by
  have h : (2:ℕ) ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hab
  have h' : (2:ℤ) ^ a ≤ 2 ^ b := by exact_mod_cast h
  exact lt_of_lt_of_le hx h'
theorem comp_fields {q : ℕ} {D : PDesc} {p : Pilot.NodesPK.ParamsP} {o : List Pilot.Check95.WR}
    (X : PCtx q D p) {d : ℕ → ℕ → ℕ → ℕ → ℤ} {j : ℕ} {E : ℕ → ℕ → ℕ → ℤ}
    (hlbj : p.lb.getD j 0 = 2 * D.hs * D.w) (hwj : p.w.getD j 0 = D.w) (hbias : p.t.biasA j = 1)
    (hw2 : 2 ≤ D.w)
    (hL : ∀ k, 2 ≤ k → k ≤ 7 → ((p.outs o).getD j []).getD (k - 1) 0 =
      Layout.enc (2 ^ D.w) D.hs (LaneQ.mlk D.n ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ k) (ChainR.bz D.w (E k)))
    (hE : ∀ k, 2 ≤ k → k ≤ 7 → ∀ l < LaneQ.mlk D.n ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ k, ∀ s < D.hs,
      |E k l s| < 2 ^ (D.w - 2))
    (hd : ∀ k l b, d j k l b = E k l b) :
    (∀ k, 2 ≤ k → k ≤ 7 → ∀ l < BridgeP.lenP p k, ∀ b < p.hs,
      (BridgeP.slotD p j (((p.outs o).getD j []).getD (k - 1) 0) l b : ℤ) =
        d j k l b + (p.t.biasA j : ℤ) * 2 ^ (p.w.getD j 0 - 1)) ∧
    (∀ k, 2 ≤ k → k ≤ 7 → ((p.outs o).getD j []).getD (k - 1) 0 < 2 ^ (p.lb.getD j 0 * BridgeP.lenP p k)) ∧
    (∀ k, 2 ≤ k → k ≤ 7 → ∀ l < BridgeP.lenP p k, ∀ b < p.hs, |d j k l b| < 2 ^ (p.w.getD j 0 - 2)) := by
  refine ⟨fun k h2 h7 l hl b hb => ?_, fun k h2 h7 => ?_, fun k h2 h7 l hl b hb => ?_⟩
  · rw [lenP_eq X (by omega) h7] at hl
    obtain ⟨hdg, -⟩ := Out95G.dig_lev hlbj X.phs hwj hw2 (E k) (hE k h2 h7)
    rw [hL k h2 h7, hdg l hl b hb, hd, hbias, hwj, Nat.cast_one, one_mul]
  · obtain ⟨-, htop⟩ := Out95G.dig_lev hlbj X.phs hwj hw2 (E k) (hE k h2 h7)
    rw [hL k h2 h7, lenP_eq X (by omega) h7]
    exact htop
  · rw [lenP_eq X (by omega) h7] at hl
    rw [hd, hwj]
    exact hE k h2 h7 l hl b (by rw [← X.phs]; exact hb)
end CompG

end PrimeAP
end
end

section
/-! Adapted from wanyank, Task6e0f1bf5168b5b9e6f14218d, K20 (Apache-2.0). -/
noncomputable section
open CutSound

namespace PrimeAP.CompT
open Finset CutSound.PDesc
section Dig
variable {q : ℕ} [NeZero q] {D : PDesc} {t : Pilot.NodesL.Tab} {kd : List ℕ} {tr ti : List ℤ}
theorem d0_eqT (TF : TabFactsT q D.hs t kd tr ti) (hk0 : kd.getD 0 0 = 0) {k : ℕ} (h2 : 2 ≤ k) (h7 : k ≤ 7)
    (l b : ℕ) :
    dTT q D t kd tr ti TF 0 k l b =
      ((Out95G.gk D.hs (gQDT q D t kd tr ti TF) ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ k l b : ℕ) : ℤ) := by
  have hc1 : ∀ x, ClassQ.chq t 0 x = 1 := DomQ.ch0_one TF.res TF.chk
  rw [d_rT TF hk0 k l b, BoxG.irQ_toS (LaneQT.slotQT t q D.hs kd tr ti TF.res TF.mul) hc1 D.a0 D.n
    (UnitTree.P0c q D.R Node.cap) (UnitTree.Wc q D.R Node.cap)
    (UnitTree.R1c q D.R Node.cap) (UnitTree.Fk q D.R D.M Node.cap 1)
    (UnitTree.Amc q D.R D.M Node.cap)]
  exact congrFun (congrFun (BoxG.levR_gk D.hs (gQDT q D t kd tr ti TF) ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ k h2
    h7) l) b
end Dig
structure WordCtxT {α : Type*} (q : ℕ) (D : PDesc) (t : Pilot.NodesL.Tab) (kd : List ℕ) (tr ti : List ℤ)
    (pm : List (List ℕ)) (ck : List (List (ℕ × ℕ × ℤ))) (cfg : S1DigQ.CfgT) (hh jj vv : α → ℕ) (R3 cap K : ℕ)
    (segs : List α) (hl ls : List ℕ) : Prop where
  TF : TabFactsT q D.hs t kd tr ti
  TC : PWordG.TabCtx q t pm ck cfg
  WC : PWordG.WinCtx D.R D.M Node.cap D.a0 D.n D.lm D.p0 D.rt D.lo D.hi
  C : PWordG.FineCtx hh jj vv q R3 cap D.a0 D.lo D.hi D.n K cfg segs hl ls
  hR3 : 3 * D.R = R3
  hcap : Node.cap + 1 = cap
  N : NumOK D
structure GInfoT (q : ℕ) [NeZero q] (D : PDesc) (t : Pilot.NodesL.Tab) (kd : List ℕ) (tr ti : List ℤ)
    (TF : TabFactsT q D.hs t kd tr ti) : Prop where
  GB : Out95G.GBd D.hs D.bG (gQDT q D t kd tr ti TF) ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩
  gs : ∀ r < 3, ∀ l b, ∑ x ∈ Finset.univ.filter
    (fun x : (ZMod q)ˣ => (LaneQT.slotQT t q D.hs kd tr ti TF.res TF.mul).sl x = b),
    UnitTree.Pa q D.R Node.cap r x (D.a0 + l) < 2 ^ D.fsG
abbrev CRepT (q : ℕ) [NeZero q] (D : PDesc) (t : Pilot.NodesL.Tab) (kd : List ℕ) (tr ti : List ℤ)
    (TF : TabFactsT q D.hs t kd tr ti) (c : (ZMod q)ˣ → ℤ) (s0 sw sr sa sm : Bool) (x : Pilot.Check95.WR) :
    Prop :=
  PWord95.CoordRep (LaneQT.slotQT t q D.hs kd tr ti TF.res TF.mul) D.w c D.a0 D.n
    (UnitTree.P0c q D.R Node.cap) (UnitTree.Wc q D.R Node.cap)
    (UnitTree.R1c q D.R Node.cap) (UnitTree.Fk q D.R D.M Node.cap 1)
    (UnitTree.Amc q D.R D.M Node.cap) s0 sw sr sa sm x.P0 x.W x.R1 x.A x.Am
section Comp
variable {α : Type*} {q : ℕ} [NeZero q] {D : PDesc} {t : Pilot.NodesL.Tab} {kd : List ℕ} {tr ti : List ℤ}
  {pm : List (List ℕ)} {ck : List (List (ℕ × ℕ × ℤ))} {cfg : S1DigQ.CfgT} {hh jj vv : α → ℕ} {R3 cap K : ℕ}
  {segs : List α} {hl ls : List ℕ} {p : Pilot.NodesPK.ParamsP} {o : List Pilot.Check95.WR}
theorem crep_ofT (W : WordCtxT q D t kd tr ti pm ck cfg hh jj vv R3 cap K segs hl ls) {j i pre F : ℕ}
    {s0 sw sr sa sm : Bool} {x : Pilot.Check95.WR}
    (hE : x = ⟨Pilot.WordsP.wordB D.hs D.w D.fs D.n D.lm D.p0 D.rt 0 1 s0 [F],
      Pilot.WordsP.wordB D.hs D.w D.fs D.n D.lm D.p0 D.rt 1 1 sw [F],
      Pilot.WordsP.wordB D.hs D.w D.fs D.n D.lm D.p0 D.rt 2 1 sr [F],
      Pilot.WordsP.wordB D.hs D.w D.fs D.n D.lm D.p0 D.rt 3 1 sa [F],
      Pilot.WordsP.wordB D.hs D.w D.fs D.n D.lm D.p0 D.rt 4 1 sm [F]⟩)
    (hj : j < t.J) (hpm : pm.getD j [] = [i]) (hic : i < cfg.length)
    (hpt : (cfg.getD i (0, 0, 0, 0, 0, [])).1 = D.hs ∧ (cfg.getD i (0, 0, 0, 0, 0, [])).2.1 = D.w ∧
      (cfg.getD i (0, 0, 0, 0, 0, [])).2.2.1 = D.fs ∧ (cfg.getD i (0, 0, 0, 0, 0, [])).2.2.2.2.1 = 1)
    (hpre : SegQ.cfgWQ (cfg.take i) = pre)
    (hF : F = Pilot.WordsP.catS D.lb K (Pilot.WordsP.leavesH D.a0 pre D.hs D.w D.lo hl ls)) :
    CRepT q D t kd tr ti W.TF (ClassQ.chq t j) s0 sw sr sa sm x :=
  BoxG.coord_wr hE (PWordG.coordW (LaneQT.slotQT t q D.hs kd tr ti W.TF.res W.TF.mul) W.TC (fun _ => rfl) W.WC
    W.C W.hR3 W.hcap hj hpm hic hpt hpre W.N.hlb hF s0 sw sr sa sm)
theorem one_ltT (TF : TabFactsT q D.hs t kd tr ti)
    (gs : ∀ r < 3, ∀ l b, ∑ x ∈ Finset.univ.filter
      (fun x : (ZMod q)ˣ => (LaneQT.slotQT t q D.hs kd tr ti TF.res TF.mul).sl x = b),
      UnitTree.Pa q D.R Node.cap r x (D.a0 + l) < 2 ^ D.fsG)
    {j : ℕ} (hj : j < t.J)
    (hk : kd.getD j 0 = 0 ∨ (¬ kd.getD j 0 = 0 ∧ ¬ kd.getD j 0 = 2) ∨
      (kd.getD j 0 = 2 ∧ 1 ≤ j ∧ ¬ kd.getD (j - 1) 0 = 5)) (l b : ℕ) :
    |dTT q D t kd tr ti TF j 1 l b| < 3 * 2 ^ D.fsG := by
  rw [d_oneT TF hk l b]
  have h1 := DomQ.prj_le (LaneQT.slotQT t q D.hs kd tr ti TF.res TF.mul) (DomQ.chq_abs TF.res TF.chk hj)
    (UnitTree.Fk q D.R D.M Node.cap 1) (D.a0 + l) b
  have hs : ∑ x ∈ Finset.univ.filter
      (fun x : (ZMod q)ˣ => (LaneQT.slotQT t q D.hs kd tr ti TF.res TF.mul).sl x = b),
      UnitTree.Fk q D.R D.M Node.cap 1 x (D.a0 + l) < 3 * 2 ^ D.fsG := by
    simp only [UnitTree.fk1_pa, Finset.sum_add_distrib]
    have a0 := gs 0 (by norm_num) l b
    have a1 := gs 1 (by norm_num) l b
    have a2 := gs 2 (by norm_num) l b
    omega
  have hs' : ((∑ x ∈ Finset.univ.filter
      (fun x : (ZMod q)ˣ => (LaneQT.slotQT t q D.hs kd tr ti TF.res TF.mul).sl x = b),
      UnitTree.Fk q D.R D.M Node.cap 1 x (D.a0 + l) : ℕ) : ℤ) < 3 * 2 ^ D.fsG := by
    exact_mod_cast hs
  exact lt_of_le_of_lt h1 hs'
theorem one_ltT' (TF : TabFactsT q D.hs t kd tr ti)
    (gs : ∀ r < 3, ∀ l b, ∑ x ∈ Finset.univ.filter
      (fun x : (ZMod q)ˣ => (LaneQT.slotQT t q D.hs kd tr ti TF.res TF.mul).sl x = b),
      UnitTree.Pa q D.R Node.cap r x (D.a0 + l) < 2 ^ D.fsG)
    {j w : ℕ} (hj : j < t.J)
    (hk : kd.getD j 0 = 0 ∨ (¬ kd.getD j 0 = 0 ∧ ¬ kd.getD j 0 = 2) ∨
      (kd.getD j 0 = 2 ∧ 1 ≤ j ∧ ¬ kd.getD (j - 1) 0 = 5))
    (h3 : 3 * 2 ^ D.fsG ≤ 2 ^ (w - 2)) (l b : ℕ) :
    |dTT q D t kd tr ti TF j 1 l b| < 2 ^ (w - 2) := by
  have e := one_ltT TF gs hj hk l b
  have h3' : ((3 * 2 ^ D.fsG : ℕ) : ℤ) ≤ ((2 ^ (w - 2) : ℕ) : ℤ) := by exact_mod_cast h3
  push_cast at h3'
  exact lt_of_lt_of_le e h3'
set_option maxHeartbeats 4000000 in
theorem g_okT (W : WordCtxT q D t kd tr ti pm ck cfg hh jj vv R3 cap K segs hl ls) (X : PCtx q D p)
    (JF : CompG.JFacts D p t kd) {us : List ℕ} (T : PWordG.FineT hh jj vv q R3 cap D.ft cfg us segs)
    (hp : ((List.range t.nc).map (fun x => S1DigQ.rowI q (t.res.getD x 0))).Perm us)
    {i0 pre0 F0 FT : ℕ}
    (hO : (p.outs o).getD 0 [] = (o.getD 1 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.ChainH.cstU D.hs D.wG D.m2 D.m3 D.m4 D.m5
      D.m6 D.m7 (fun cu => Pilot.CheckP.bodyGT D.hs D.wG D.bG D.TW D.wG D.t2 D.t3 D.t4 D.t5 D.t6 D.t7 cu
        (o.getD 1 ⟨0, 0, 0, 0, 0⟩) (o.getD 0 ⟨0, 0, 0, 0, 0⟩) (fun _ F => F)))
    (hE1 : o.getD 1 ⟨0, 0, 0, 0, 0⟩ = ⟨Pilot.WordsP.wordB D.hs D.wG D.fsG D.n D.lm D.p0 D.rt 0 0 true [F0],
      Pilot.WordsP.wordB D.hs D.wG D.fsG D.n D.lm D.p0 D.rt 1 0 true [F0],
      Pilot.WordsP.wordB D.hs D.wG D.fsG D.n D.lm D.p0 D.rt 2 0 true [F0],
      Pilot.WordsP.wordB D.hs D.wG D.fsG D.n D.lm D.p0 D.rt 3 0 true [F0],
      Pilot.WordsP.wordB D.hs D.wG D.fsG D.n D.lm D.p0 D.rt 4 0 true [F0]⟩)
    (hE0 : o.getD 0 ⟨0, 0, 0, 0, 0⟩ = ⟨Pilot.Words9.kind D.ft D.n D.lm 0 FT, Pilot.Words9.kind D.ft D.n D.lm 1 FT,
      Pilot.Words9.kind D.ft D.n D.lm 2 FT, Pilot.Words9.kind D.ft D.n D.lm 3 FT,
      Pilot.Words9.kind D.ft D.n D.lm 4 FT⟩)
    (hpm : pm.getD 0 [] = [i0]) (hic : i0 < cfg.length)
    (hpt : (cfg.getD i0 (0, 0, 0, 0, 0, [])).1 = D.hs ∧ (cfg.getD i0 (0, 0, 0, 0, 0, [])).2.1 = D.wG ∧
      (cfg.getD i0 (0, 0, 0, 0, 0, [])).2.2.1 = D.fsG ∧ (cfg.getD i0 (0, 0, 0, 0, 0, [])).2.2.2.2.1 = 0)
    (hneg : ∀ e ∈ S1DigQ.ent cfg i0, e.2.2 = false) (hpre : SegQ.cfgWQ (cfg.take i0) = pre0)
    (hF0 : F0 = Pilot.WordsP.catS D.lbG K (Pilot.WordsP.leavesH D.a0 pre0 D.hs D.wG D.lo hl ls))
    (hlw : SegQ.cfgWQ cfg = D.lw)
    (hFT : FT = Pilot.WordsP.catS D.ft K (Pilot.WordsP.leavesT D.a0 D.lw D.ft D.lo hl ls))
    (lit : S1I.TLit D.TW D.wG ⟨D.t2, D.t3, D.t4, D.t5, D.t6, D.t7⟩)
    (hlk : ChainLink.LinkLen ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ ⟨D.t2, D.t3, D.t4, D.t5, D.t6, D.t7⟩)
    (hG : Pilot.ChainH.cstU D.hs D.wG D.m2 D.m3 D.m4 D.m5 D.m6 D.m7 (fun cu => Pilot.CheckP.bodyGT D.hs D.wG D.bG
      D.TW D.wG D.t2 D.t3 D.t4 D.t5 D.t6 D.t7 cu (o.getD 1 ⟨0, 0, 0, 0, 0⟩) (o.getD 0 ⟨0, 0, 0, 0, 0⟩)
        (fun ok _ => ok)) = true) :
    CompG.CompOK p o (dTT q D t kd tr ti W.TF) 0 ∧ GInfoT q D t kd tr ti W.TF := by
  obtain ⟨R0, n2, lmn, p02, rt2, a01, hlo, hhi, hs0, wG2, w2, bG2, fsG1, fsG0, ft0, hTW, hT5, o3, o4, o5, o6, o7,
    o75, hlb, hlbG, hlb2, hlbG2⟩ := W.N
  have hc1 : ∀ x, ClassQ.chq t 0 x = 1 := DomQ.ch0_one W.TF.res W.TF.chk
  have hS : ∀ u, (LaneQT.slotQT t q D.hs kd tr ti W.TF.res W.TF.mul).sl u = ClassQ.slq t u := fun u => rfl
  have GR := BoxG.grep_wr hE1 (PWordG.gW (LaneQT.slotQT t q D.hs kd tr ti W.TF.res W.TF.mul) W.TC hS W.WC W.C
    W.hR3 W.hcap JF.J0 hpm hc1 hic hpt hneg hpre hlbG hF0 true)
  have TI := BoxG.tins_wr hE0 (PWordG.tinsW (LaneQT.slotQT t q D.hs kd tr ti W.TF.res W.TF.mul) W.TF.res hp
    W.TC.odd W.WC W.C T W.hR3 W.hcap hTW ft0 hlw hFT)
  have fitT := PWordG.fitT_of W.C T
  have htpa : ∀ r < 3, ∀ i, UnitTree.TPa q D.R Node.cap r i < 2 ^ D.ft := fun r hr i =>
    PWordG.tpaG W.TF.res hp W.TC.odd W.WC W.hR3 W.hcap fitT hr i
  have hloM := W.WC.mlo
  have hhiM := W.WC.mhi
  have hX0 : 0 < 2 ^ D.ft := Nat.two_pow_pos _
  have b0 : ∀ i, ChainLink.tot D.hs (gQDT q D t kd tr ti W.TF).p0 i < 2 ^ (D.TW - 1) := by
    intro i
    show ChainLink.tot D.hs (DomQ.gQ (LaneQT.slotQT t q D.hs kd tr ti W.TF.res W.TF.mul) D.a0 D.n
      (UnitTree.P0c q D.R Node.cap) (UnitTree.Wc q D.R Node.cap)
      (UnitTree.R1c q D.R Node.cap) (UnitTree.Fk q D.R D.M Node.cap 1)
      (UnitTree.Amc q D.R D.M Node.cap)).p0 i < 2 ^ (D.TW - 1)
    rw [PWordT.gq_p0, UnitTree.tot_p0]
    have a := htpa 0 (by norm_num) (D.a0 + i)
    omega
  have bw : ∀ i, ChainLink.tot D.hs (gQDT q D t kd tr ti W.TF).wv i < 2 ^ (D.TW - 1) := by
    intro i
    show ChainLink.tot D.hs (DomQ.gQ (LaneQT.slotQT t q D.hs kd tr ti W.TF.res W.TF.mul) D.a0 D.n
      (UnitTree.P0c q D.R Node.cap) (UnitTree.Wc q D.R Node.cap)
      (UnitTree.R1c q D.R Node.cap) (UnitTree.Fk q D.R D.M Node.cap 1)
      (UnitTree.Amc q D.R D.M Node.cap)).wv i < 2 ^ (D.TW - 1)
    rw [PWordT.gq_wv, UnitTree.tot_wc]
    have a := htpa 0 (by norm_num) (D.a0 + i)
    have b := htpa 1 (by norm_num) (D.a0 + i)
    have c : (if 1 ≤ D.a0 + i then UnitTree.TPa q D.R Node.cap 2 (D.a0 + i - 1) else 0) < 2 ^ D.ft := by
      split_ifs
      · exact htpa 2 (by norm_num) _
      · exact hX0
    omega
  have br : ∀ i, ChainLink.tot D.hs (gQDT q D t kd tr ti W.TF).r1 i < 2 ^ (D.TW - 1) := by
    intro i
    show ChainLink.tot D.hs (DomQ.gQ (LaneQT.slotQT t q D.hs kd tr ti W.TF.res W.TF.mul) D.a0 D.n
      (UnitTree.P0c q D.R Node.cap) (UnitTree.Wc q D.R Node.cap)
      (UnitTree.R1c q D.R Node.cap) (UnitTree.Fk q D.R D.M Node.cap 1)
      (UnitTree.Amc q D.R D.M Node.cap)).r1 i < 2 ^ (D.TW - 1)
    rw [PWordT.gq_r1, UnitTree.tot_r1]
    have a := htpa 1 (by norm_num) (D.a0 + i)
    have b := htpa 2 (by norm_num) (D.a0 + i)
    omega
  have ba : ∀ i, ChainLink.tot D.hs (gQDT q D t kd tr ti W.TF).av i < 2 ^ (D.TW - 1) := by
    intro i
    show ChainLink.tot D.hs (DomQ.gQ (LaneQT.slotQT t q D.hs kd tr ti W.TF.res W.TF.mul) D.a0 D.n
      (UnitTree.P0c q D.R Node.cap) (UnitTree.Wc q D.R Node.cap)
      (UnitTree.R1c q D.R Node.cap) (UnitTree.Fk q D.R D.M Node.cap 1)
      (UnitTree.Amc q D.R D.M Node.cap)).av i < 2 ^ (D.TW - 1)
    rw [PWordT.gq_av, UnitTree.tot_fk1]
    have a := htpa 0 (by norm_num) (D.a0 + i)
    have b := htpa 1 (by norm_num) (D.a0 + i)
    have c := htpa 2 (by norm_num) (D.a0 + i)
    omega
  have bm : ∀ i, ChainLink.tot D.hs (gQDT q D t kd tr ti W.TF).am i < 2 ^ (D.TW - 1) := by
    intro i
    show ChainLink.tot D.hs (DomQ.gQ (LaneQT.slotQT t q D.hs kd tr ti W.TF.res W.TF.mul) D.a0 D.n
      (UnitTree.P0c q D.R Node.cap) (UnitTree.Wc q D.R Node.cap)
      (UnitTree.R1c q D.R Node.cap) (UnitTree.Fk q D.R D.M Node.cap 1)
      (UnitTree.Amc q D.R D.M Node.cap)).am i < 2 ^ (D.TW - 1)
    rw [PWordT.gq_am, UnitTree.tot_amc q R0 hloM hhiM]
    have a := htpa 0 (by norm_num) (D.a0 + i)
    have b := htpa 1 (by norm_num) (D.a0 + i)
    have c1 : (if D.a0 + i < D.a0 + D.lm then UnitTree.TPa q D.R Node.cap 2 (D.a0 + i) else 0) <
        2 ^ D.ft := by
      split_ifs
      · exact htpa 2 (by norm_num) _
      · exact hX0
    have c2 : (if D.a0 + D.lm + 1 ≤ D.a0 + i then UnitTree.TPa q D.R Node.cap 2 (D.a0 + i - 1) else 0) <
        2 ^ D.ft := by
      split_ifs
      · exact htpa 2 (by norm_num) _
      · exact hX0
    omega
  obtain ⟨hout, ok, GB⟩ := BoxG.gbox (LaneQT.slotQT t q D.hs kd tr ti W.TF.res W.TF.mul) (w := D.wG) (b := D.bG)
    (TW := D.TW) (a0 := D.a0) (n := D.n) (m2 := D.m2) (m3 := D.m3) (m4 := D.m4) (m5 := D.m5) (m6 := D.m6)
    (m7 := D.m7) (t2 := D.t2) (t3 := D.t3) (t4 := D.t4) (t5 := D.t5) (t6 := D.t6) (t7 := D.t7) (by omega) hs0
    (by omega) hlbG2 o3 o4 (by omega) (by omega) (by omega) GR TI lit hlk b0 bw br ba bm hG
  have fit := BoxG.gfit ok D.n
  have gsl : ∀ r < 3, ∀ l b, ∑ x ∈ Finset.univ.filter
      (fun x : (ZMod q)ˣ => (LaneQT.slotQT t q D.hs kd tr ti W.TF.res W.TF.mul).sl x = b),
      UnitTree.Pa q D.R Node.cap r x (D.a0 + l) < 2 ^ D.fsG := fun r hr l b =>
    PWordG.gslG (LaneQT.slotQT t q D.hs kd tr ti W.TF.res W.TF.mul) W.TC hS W.WC W.hR3 W.hcap JF.J0 hpm hc1
      (PWordG.partOk_of W.C (PWordG.part_of hic hpt)) hneg (PWordG.c64_of W.C (PWordG.part_of hic hpt)) hr l b
  have hA0 : ((p.outs o).getD 0 []).getD 0 0 = (o.getD 1 ⟨0, 0, 0, 0, 0⟩).A :=
    (congrArg (fun L => List.getD L 0 0) hO).trans rfl
  refine ⟨⟨?_, fun k h2 h7 l hl b hb => ?_, fun k h2 h7 => ?_, fun k h1 h7 l hl b hb => ?_⟩, ⟨GB, gsl⟩⟩
  ·
    have hV0 := congrArg (Nat.cast : ℕ → ℤ) GR.av
    rw [PWord95.enc_natCast] at hV0
    have hV := hV0.trans (ChainC.sgv_true _).symm
    rw [hA0, JF.pos0]
    exact One95.one_of X.pn1 X.phs JF.w0 JF.lb0 hV (fun l b _ => by
      rw [d_oneT W.TF (j := 0) (Or.inl JF.k0) l b,
        PWord95.prjc_one (LaneQT.slotQT t q D.hs kd tr ti W.TF.res W.TF.mul) hc1])
  · rw [lenP_eq X (by omega) h7] at hl
    obtain ⟨hdig, -⟩ := Out95G.slotD_enc (p := p) (j := 0) (h := D.hs) (w := D.wG)
      (n := LaneQ.mlk D.n ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ k) JF.lb0 X.phs JF.w0
      (Out95G.gk D.hs (gQDT q D t kd tr ti W.TF) ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ k) (fit k h2 h7)
    rw [hO, hout, BoxG.g_get D.hs D.wG D.n D.m2 D.m3 D.m4 D.m5 D.m6 D.m7 _ (gQDT q D t kd tr ti W.TF) k h2 h7,
      hdig l hl b hb, d0_eqT W.TF JF.k0 h2 h7 l b, JF.b0, Nat.cast_zero, zero_mul, add_zero]
  · rw [hO, hout, BoxG.g_get D.hs D.wG D.n D.m2 D.m3 D.m4 D.m5 D.m6 D.m7 _ (gQDT q D t kd tr ti W.TF) k h2 h7,
      lenP_eq X (by omega) h7]
    exact (Out95G.slotD_enc (p := p) (j := 0) (h := D.hs) (w := D.wG)
      (n := LaneQ.mlk D.n ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ k) JF.lb0 X.phs JF.w0
      (Out95G.gk D.hs (gQDT q D t kd tr ti W.TF) ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ k) (fit k h2 h7)).2
  · rw [JF.w0]
    rcases Nat.lt_or_ge k 2 with hk | hk
    · have hk1 : k = 1 := by omega
      subst hk1
      exact one_ltT' W.TF gsl JF.J0 (Or.inl JF.k0) fsG0 l b
    · rw [lenP_eq X h1 h7] at hl
      rw [d0_eqT W.TF JF.k0 hk h7 l b]
      have g := Out95G.gb_k GB k hk h7 l (by interval_cases k <;> exact hl) b (by rw [← X.phs]; exact hb)
      have g' : ((Out95G.gk D.hs (gQDT q D t kd tr ti W.TF) ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ k l b : ℕ) : ℤ) <
          2 ^ D.bG := by
        exact_mod_cast g
      have g0 : (0:ℤ) ≤
          ((Out95G.gk D.hs (gQDT q D t kd tr ti W.TF) ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ k l b : ℕ) : ℤ) :=
        Nat.cast_nonneg _
      rw [abs_of_nonneg g0]
      exact CompG.zlt g' (by omega)
end Comp
section Cert
variable {q : ℕ} [NeZero q] {D : PDesc} {t : Pilot.NodesL.Tab} {kd : List ℕ} {tr ti : List ℤ}
  {p : Pilot.NodesPK.ParamsP} {o : List Pilot.Check95.WR}
theorem lane_ofT (X : PCtx q D p) (N : NumOK D) (TF : TabFactsT q D.hs t kd tr ti) (htc : CompG.tabC p = t)
    (WC : PWordG.WinCtx D.R D.M Node.cap D.a0 D.n D.lm D.p0 D.rt D.lo D.hi) :
    ∀ k, 1 ≤ k → k ≤ 7 → ∀ l < BridgeP.lenP p k, ∀ x < p.t.nc,
      (p.t.N : ℤ) * (BridgeP.cntP p k x (BridgeP.baseP p k + l) : ℤ) =
        ∑ j ∈ range p.t.J, p.t.kA j x * dTT q D t kd tr ti TF j k l (p.slot.getD x 0) := by
  subst htc
  intro k hk1 hk7 l hl x hx
  rw [lenP_eq X hk1 hk7] at hl
  rw [baseP_eq X hk1 hk7, cntP_eq X]
  exact laneTabCT TF.res TF.mul TF.kds TF.orth WC.R0 WC.clo WC.chi WC.a01
    (m := ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩) N.o3 N.o4 N.o5 N.o6 N.o75 ⟨x, hx⟩ hk1 hk7 l hl
theorem lowCert_ofT {X : ℕ} (ctx : PCtx q D p) (N : NumOK D) (TF : TabFactsT q D.hs t kd tr ti) (htc : CompG.tabC p = t)
    (WC : PWordG.WinCtx D.R D.M Node.cap D.a0 D.n D.lm D.p0 D.rt D.lo D.hi) {Dl : ℕ}
    (hq : 0 < q) (lc : PrimeAP.LongCert q Dl) (hN : PrimeAP.BridgeP.NodeSoundP X p o Dl)
    (hslot : ∀ x < p.t.nc, p.slot.getD x 0 < p.hs) (hlen : (p.outs o).length = p.t.J)
    (hC : ∀ j < p.t.J, CompG.CompOK p o (dTT q D t kd tr ti TF) j) : PrimeAP.LowCert X q := by
  have e := ctx.pq
  have hl : BridgeP.LanesOKP p (p.outs o) (BoxG.trunc p (dTT q D t kd tr ti TF)) :=
    BoxG.lanesOK_trunc hslot hlen (fun j hj => (hC j hj).one) (fun j hj => (hC j hj).dig) (fun j hj => (hC j hj).top)
      (fun j hj => (hC j hj).bnd) (lane_ofT ctx N TF htc WC)
      (fun k hk1 hk7 x hx b hb => by
        rw [baseP_eq ctx hk1 hk7] at hb
        rw [cntP_eq ctx]
        subst htc
        exact One95.low_of (q := q) TF.res WC.cov hk1 hk7 hx hb)
      (fun x hx b hb => by
        have hb' : D.a0 + D.n ≤ b := by rw [← ctx.pa0, ← ctx.pn1]; exact hb
        rw [cntP_eq ctx]
        subst htc
        exact One95.high1_of (q := q) TF.res WC.cov hx hb')
  have hcov : S1I.Cover p.R Node.cap p.a0 p.n := by
    rw [ctx.pR, ctx.pa0, ctx.pn]
    exact WC.cov
  have hR : 0 < p.R := by rw [ctx.pR]; exact N.R0
  rw [← e]
  exact PrimeAP.BridgeP.lowCert_of_nodeSoundP (by rw [e]; exact hq) hR (by rw [e]; exact lc) hN hcov hl
end Cert
end PrimeAP.CompT
end
end

section
/-! Adapted from wanyank, Task6e0f1bf5168b5b9e6f14218d, K20 (Apache-2.0). -/
noncomputable section
open CutSound
namespace PrimeAP.TwG
open Finset CutSound.PDesc
set_option maxHeartbeats 8000000 in
theorem okR_eqT (tau h w : ℕ) (cs : Pilot.ChainH.CS) (neg : Bool) (x : Pilot.Check95.WR) :
    Pilot.CheckP.bodyR tau h w cs neg x (fun ok _ => ok) = x.toList.all (fun v => Nat.ble 1 v) := by
  simp only [Pilot.CheckP.bodyR, Pilot.ChainPX.chainRc, ChainUW.natStrict_eq]
theorem boxR_okT (tau h w m2 m3 m4 m5 m6 m7 : ℕ) (neg : Bool) (x : Pilot.Check95.WR) :
    Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.CheckP.bodyR tau h w cs neg x (fun ok _ => ok)) =
      x.toList.all (fun v => Nat.ble 1 v) := by
  rw [Bridge95.cstS_cps]
  exact okR_eqT tau h w _ neg x
theorem lev_ltR {h b w : ℕ} {J : ChainG.GIn} {m : ChainG.Len} {E : ℕ → ℕ → ℕ → ℤ} (GB : Out95G.GBd h b J m)
    (hbw : b + 2 ≤ w) (B : ∀ k, 2 ≤ k → k ≤ 7 → ∀ l s, |E k l s| ≤ (Out95G.gk h J m k l s : ℤ)) (n : ℕ) :
    ∀ k, 2 ≤ k → k ≤ 7 → ∀ l < LaneQ.mlk n m k, ∀ s < h, |E k l s| < 2 ^ (w - 2) := by
  intro k h2 h7 l hl s hs
  have gk := Out95G.gb_k GB k h2 h7 l (by interval_cases k <;> exact hl) s hs
  have g' : ((Out95G.gk h J m k l s : ℕ) : ℤ) < 2 ^ b := by
    exact_mod_cast gk
  exact CompG.zlt (lt_of_le_of_lt (B k h2 h7 l s) g') (by omega)
theorem rc_getX (h w n : ℕ) (m : ChainG.Len) (A : ℕ) (t : ℤ) (I : ChainR.SIn) (T : SokC.CT)
    {X : ChainLinkCG.PLev} (e : ChainCXS.rcLev t h I m = X) :
    ∀ k, 2 ≤ k → k ≤ 7 → (A :: ChainCXS.rcWords h w m t I).getD (k - 1) 0 =
      Layout.enc (2 ^ w) h (LaneQ.mlk n m k) (ChainR.bz w (LaneQ.levPr ⟨T, X⟩ k)) := by
  subst e
  intro k h2 h7
  interval_cases k <;> rfl
theorem rc_domX {t : ℤ} (ht : t = 1 ∨ t = -1) {h : ℕ} {I : ChainR.SIn} {J : ChainG.GIn} (m : ChainG.Len)
    (D : SokG.DomIn I J) (T : SokC.CT) {X : ChainLinkCG.PLev} (e : ChainCXS.rcLev t h I m = X) :
    ∀ k, 2 ≤ k → k ≤ 7 → ∀ l s, |LaneQ.levPr ⟨T, X⟩ k l s| ≤ (Out95G.gk h J m k l s : ℤ) := by
  subst e
  intro k h2 h7 l s
  interval_cases k
  · exact (ChainCXS.r2c_dom (h := h) ht false D).1 l s
  · exact (ChainCXS.r3c_dom (h := h) ht false m D).1 l s
  · exact (ChainCXS.r4c_dom (h := h) ht false m D).1 l s
  · exact (ChainCXS.r5c_dom (h := h) ht false m D).1 l s
  · exact (ChainCXS.r6c_dom (h := h) ht false m D).1 l s
  · exact (ChainCXS.r7c_dom (h := h) ht false m D).1 l s
section Chain
variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {h : ℕ}
set_option maxHeartbeats 1000000 in
theorem r_wordsG (S : LinkG.Slot G h) {w b a0 n : ℕ} (hbw : b + 2 ≤ w) (hw : 0 < w) (hh : 0 < h)
    (hlb : 2 ≤ 2 * h * w) (m2 m3 m4 m5 m6 m7 : ℕ) (o3 : m3 ≤ m2) (o4 : m4 ≤ m2) (o5 : m5 ≤ m4)
    (o6 : m6 ≤ m4) (o7 : m7 ≤ m6) (o75 : m7 ≤ m5) {tau : ℕ} {t : ℤ}
    (hcc : ((Pilot.CheckP.foldC tau h w : ℕ) : ℤ) = ((2:ℤ) ^ w) ^ h + t) (ht : t = 1 ∨ t = -1)
    {c : G → ℤ} (hc : ∀ x, |c x| ≤ 1) {P0 W R1 A Am : G → ℕ → ℕ} {s0 sw sr sa sm negPW : Bool}
    (hneg : negPW = !(Pilot.ChainH.sx s0 sw)) {x : Pilot.Check95.WR}
    (H : PWord95.CoordRep S w c a0 n P0 W R1 A Am s0 sw sr sa sm x.P0 x.W x.R1 x.A x.Am)
    (hx : x.toList.all (fun v => Nat.ble 1 v) = true)
    (GB : Out95G.GBd h b (DomQ.gQ S a0 n P0 W R1 A Am) ⟨m2, m3, m4, m5, m6, m7⟩) :
    Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7
        (fun cs => Pilot.CheckP.bodyR tau h w cs negPW x (fun _ F => Pilot.CheckP.fixR cs sm sa F)) =
      ChainCXS.rcWords h w ⟨m2, m3, m4, m5, m6, m7⟩ t (OrdQD.irQ S c a0 n P0 W R1 A Am) := by
  have pos : ∀ v ∈ x.toList, 1 ≤ v := fun v hv => Nat.le_of_ble_eq_true (List.all_eq_true.mp hx v hv)
  have p0 : 1 ≤ x.P0 := pos _ (by simp [Pilot.Check95.WR.toList])
  have pW : 1 ≤ x.W := pos _ (by simp [Pilot.Check95.WR.toList])
  have pR : 1 ≤ x.R1 := pos _ (by simp [Pilot.Check95.WR.toList])
  have pA : 1 ≤ x.A := pos _ (by simp [Pilot.Check95.WR.toList])
  have pM : 1 ≤ x.Am := pos _ (by simp [Pilot.Check95.WR.toList])
  refine ChainCXS.bodyR_fix tau h w hw hh hlb ⟨m2, m3, m4, m5, m6, m7⟩ o3 o4 o5 o6 o7 o75 t hcc
    negPW s0 sw sr sa sm hneg (OrdQD.irQ S c a0 n P0 W R1 A Am) x ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · show ChainR.TR h w m2 x.P0
      (Layout.enc ((2:ℤ) ^ w) h n (GaussG.zsv s0 (fun l b => LinkG.prjc S c P0 (a0 + l) b)))
    rw [ChainCXS.enc_sv]
    exact Out95G.stw_of H.p0 p0
  · show ChainR.TR h w m2 (x.W * Pilot.CheckP.foldC tau h w)
      (Layout.enc ((2:ℤ) ^ w) h (n + 1) (GaussG.zsv sw (fun l b => LinkG.prjc S c W (a0 + l) b)) *
        (((2:ℤ) ^ w) ^ h + t))
    rw [ChainCXS.enc_sv, ← hcc, ← ChainCXS.sgv_mulr]
    exact ChainCXS.stw_mulc _ (Out95G.stw_of H.wv pW)
  · show ChainR.TR h w m2 x.R1
      (Layout.enc ((2:ℤ) ^ w) h n (GaussG.zsv sr (fun l b => LinkG.prjc S c R1 (a0 + l) b)))
    rw [ChainCXS.enc_sv]
    exact Out95G.stw_of H.r1 pR
  · show ChainR.TR h w m2 (x.R1 * (Pilot.CheckP.foldC tau h w <<< (2 * h * w)))
      (Layout.enc ((2:ℤ) ^ w) h (1 + n) (Layout.lsh (GaussG.zsv sr (fun l b => LinkG.prjc S c R1 (a0 + l) b))) *
        (((2:ℤ) ^ w) ^ h + t))
    rw [SokC.lsh_sv, ChainCXS.enc_sv, ← hcc, ← ChainCXS.sgv_mulr, Nat.shiftLeft_eq,
      show x.R1 * (Pilot.CheckP.foldC tau h w * 2 ^ (2 * h * w)) =
        x.R1 * 2 ^ (2 * h * w) * Pilot.CheckP.foldC tau h w by ring]
    exact ChainCXS.stw_mulc _ (ChainCXS.stw_lsh (Out95G.stw_of H.r1 pR))
  · show ChainR.TR h w m4 (x.A * (Pilot.CheckP.foldC tau h w <<< (2 * h * w)))
      (Layout.enc ((2:ℤ) ^ w) h (1 + n) (Layout.lsh (GaussG.zsv sa (fun l b => LinkG.prjc S c A (a0 + l) b))) *
        (((2:ℤ) ^ w) ^ h + t))
    rw [SokC.lsh_sv, ChainCXS.enc_sv, ← hcc, ← ChainCXS.sgv_mulr, Nat.shiftLeft_eq,
      show x.A * (Pilot.CheckP.foldC tau h w * 2 ^ (2 * h * w)) =
        x.A * 2 ^ (2 * h * w) * Pilot.CheckP.foldC tau h w by ring]
    exact ChainCXS.stw_mulc _ (ChainCXS.stw_lsh (Out95G.stw_of H.av pA))
  · show ChainR.TR h w m2 (x.Am * Pilot.CheckP.foldC tau h w)
      (Layout.enc ((2:ℤ) ^ w) h (n + 1) (GaussG.zsv sm (fun l b => LinkG.prjc S c Am (a0 + l) b)) *
        (((2:ℤ) ^ w) ^ h + t))
    rw [ChainCXS.enc_sv, ← hcc, ← ChainCXS.sgv_mulr]
    exact ChainCXS.stw_mulc _ (Out95G.stw_of H.am pM)
  · exact ChainCXS.sokc_of_dom hbw ht _ _
      (ChainCXS.domIn_sg s0 sw sr sa sm (DomQ.domIn_irQ S hc a0 n P0 W R1 A Am))
      GB.b2 GB.b3 GB.b4 GB.b5 GB.b6 GB.b7
omit [DecidableEq G] in
theorem rc_tlev (t : ℤ) (S : LinkG.Slot G h) (c : G → ℤ) (a0 n : ℕ) (P0 W R1 A Am : G → ℕ → ℕ)
    (m : ChainG.Len) :
    ChainCXS.rcLev t h (OrdQD.irQ S c a0 n P0 W R1 A Am) m =
      CompT.tLev h ⟨1, 0, 0, t, 0, 0⟩ ⟨0, 0, 0, 0, 0, 0⟩ n (n + 1) n n (n + 1) m
        (OrdQD.ctQ S c (fun _ => 0) a0 P0 W R1 A Am) := by
  have C1 : ChainLinkTA.ATChain h ⟨1, 0, 0, t, 0, 0⟩ ⟨0, 0, 0, 0, 0, 0⟩ n (n + 1) n n (n + 1) m
      (OrdQD.ctQ S c (fun _ => 0) a0 P0 W R1 A Am) (ChainCXS.rcLev t h (OrdQD.irQ S c a0 n P0 W R1 A Am) m) :=
    ChainCXS.rc_atchain t h (OrdQD.irQ S c a0 n P0 W R1 A Am) m (OrdQD.ctQ S c (fun _ => 0) a0 P0 W R1 A Am)
      rfl rfl rfl rfl rfl
  exact CompT.atchain_unique C1 (CompT.tLev_atchain h _ _ n (n + 1) n n (n + 1) m _)
end Chain
section Comp
variable {α : Type*} {q : ℕ} [NeZero q] {D : PDesc} {t : Pilot.NodesL.Tab} {kd : List ℕ} {tr ti : List ℤ}
  {pm : List (List ℕ)} {ck : List (List (ℕ × ℕ × ℤ))} {cfg : S1DigQ.CfgT} {hh jj vv : α → ℕ} {R3 cap K : ℕ}
  {segs : List α} {hl ls : List ℕ} {p : Pilot.NodesPK.ParamsP} {o : List Pilot.Check95.WR}
set_option maxHeartbeats 4000000 in
theorem real0T_ok (W : CompT.WordCtxT q D t kd tr ti pm ck cfg hh jj vv R3 cap K segs hl ls) (X : PCtx q D p)
    (JF : CompG.JFacts D p t kd) (GI : CompT.GInfoT q D t kd tr ti W.TF) {j e : ℕ}
    {s0 sw sr sa sm negPW : Bool}
    (hO : (p.outs o).getD j [] = (o.getD e ⟨0, 0, 0, 0, 0⟩).A :: Pilot.ChainH.cstS D.hs D.w D.m2 D.m3 D.m4 D.m5 D.m6
      D.m7 (fun cs => Pilot.CheckP.bodyR 0 D.hs D.w cs negPW (o.getD e ⟨0, 0, 0, 0, 0⟩)
        (fun _ F => Pilot.CheckP.fixR cs sm sa F)))
    (H : CompT.CRepT q D t kd tr ti W.TF (ClassQ.chq t j) s0 sw sr sa sm (o.getD e ⟨0, 0, 0, 0, 0⟩))
    (hneg : negPW = !(Pilot.ChainH.sx s0 sw))
    (hj : j < t.J) (h1j : 1 ≤ j) (hk : kd.getD j 0 = 0)
    (hx : Pilot.ChainH.cstS D.hs D.w D.m2 D.m3 D.m4 D.m5 D.m6 D.m7 (fun cs => Pilot.CheckP.bodyR 0 D.hs D.w cs negPW
      (o.getD e ⟨0, 0, 0, 0, 0⟩) (fun ok _ => ok)) = true)
    (hpos : p.pos1.getD j true = sa) :
    CompG.CompOK p o (CompT.dTT q D t kd tr ti W.TF) j := by
  obtain ⟨R0, n2, lmn, p02, rt2, a01, hlo, hhi, hs0, wG2, w2, bG2, fsG1, fsG0, ft0, hTW, hT5, o3, o4, o5, o6, o7,
    o75, hlb, hlbG, hlb2, hlbG2⟩ := W.N
  have px : (o.getD e ⟨0, 0, 0, 0, 0⟩).toList.all (fun v => Nat.ble 1 v) = true :=
    (boxR_okT 0 D.hs D.w D.m2 D.m3 D.m4 D.m5 D.m6 D.m7 negPW (o.getD e ⟨0, 0, 0, 0, 0⟩)).symm.trans hx
  have hc : ∀ x, |ClassQ.chq t j x| ≤ 1 := DomQ.chq_abs W.TF.res W.TF.chk hj
  have hrw := r_wordsG (LaneQT.slotQT t q D.hs kd tr ti W.TF.res W.TF.mul) (w := D.w) (b := D.bG) (a0 := D.a0)
    (n := D.n) w2 (by omega) hs0 hlb2 D.m2 D.m3 D.m4 D.m5 D.m6 D.m7 o3 o4 o5 o6 o7 o75 (ChainCXS.fc0 D.hs D.w)
    (Or.inl rfl) hc hneg H px GI.GB
  have L := hO.trans (congrArg (List.cons (o.getD e ⟨0, 0, 0, 0, 0⟩).A) hrw)
  have RB := Out95G.real_dom (h := D.hs) ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩
    (DomQ.domIn_irQ (LaneQT.slotQT t q D.hs kd tr ti W.TF.res W.TF.mul) hc D.a0 D.n
      (UnitTree.P0c q D.R Node.cap) (UnitTree.Wc q D.R Node.cap)
      (UnitTree.R1c q D.R Node.cap) (UnitTree.Fk q D.R D.M Node.cap 1)
      (UnitTree.Amc q D.R D.M Node.cap))
  have HL := lev_ltR GI.GB w2 RB D.n
  have F1 := CompG.comp_fields (o := o) X (d := CompT.dTT q D t kd tr ti W.TF) (j := j) (JF.lbj j hj h1j)
    (JF.wj j hj h1j) (JF.bj j hj h1j) (by omega)
    (fun k h2 h7 => by rw [L]; exact Out95G.r_get D.hs D.w D.n _ _ _ k h2 h7)
    (fun k h2 h7 l hl s hs => HL k h2 h7 l hl s hs)
    (fun k l b => CompT.d_rT W.TF hk k l b)
  have hA1 : ((p.outs o).getD j []).getD 0 0 = (o.getD e ⟨0, 0, 0, 0, 0⟩).A :=
    (congrArg (fun L => List.getD L 0 0) hO).trans rfl
  refine ⟨?_, F1.1, F1.2.1, fun k h1 h7 l hl b hb => ?_⟩
  · rw [hA1, hpos]
    exact One95.one_of X.pn1 X.phs (JF.wj j hj h1j) (JF.lbj j hj h1j)
      (PWord95.CoordRep.av H (BoxG.x_posA px)) (fun l b _ => (CompT.d_oneT W.TF (Or.inl hk) l b).symm)
  · rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · have hk1 : k = 1 := by omega
      subst hk1
      rw [JF.wj j hj h1j]
      exact CompT.one_ltT' W.TF GI.gs hj (Or.inl hk) fsG1 l b
    · exact F1.2.2 k hk2 h7 l hl b hb
set_option maxHeartbeats 4000000 in
theorem real5T_ok (W : CompT.WordCtxT q D t kd tr ti pm ck cfg hh jj vv R3 cap K segs hl ls) (X : PCtx q D p)
    (JF : CompG.JFacts D p t kd) (GI : CompT.GInfoT q D t kd tr ti W.TF) {j e : ℕ}
    {s0 sw sr sa sm negPW : Bool}
    (hO : (p.outs o).getD j [] = (o.getD e ⟨0, 0, 0, 0, 0⟩).A :: Pilot.ChainH.cstS D.hs D.w D.m2 D.m3 D.m4 D.m5 D.m6
      D.m7 (fun cs => Pilot.CheckP.bodyR 1 D.hs D.w cs negPW (o.getD e ⟨0, 0, 0, 0, 0⟩)
        (fun _ F => Pilot.CheckP.fixR cs sm sa F)))
    (H : CompT.CRepT q D t kd tr ti W.TF (ClassQ.chq t j) s0 sw sr sa sm (o.getD e ⟨0, 0, 0, 0, 0⟩))
    (hneg : negPW = !(Pilot.ChainH.sx s0 sw))
    (hj : j < t.J) (h1j : 1 ≤ j) (hk : kd.getD j 0 = 5) (htr : tr.getD j 1 = -1)
    (hx : Pilot.ChainH.cstS D.hs D.w D.m2 D.m3 D.m4 D.m5 D.m6 D.m7 (fun cs => Pilot.CheckP.bodyR 1 D.hs D.w cs negPW
      (o.getD e ⟨0, 0, 0, 0, 0⟩) (fun ok _ => ok)) = true)
    (hpos : p.pos1.getD j true = sa) :
    CompG.CompOK p o (CompT.dTT q D t kd tr ti W.TF) j := by
  obtain ⟨R0, n2, lmn, p02, rt2, a01, hlo, hhi, hs0, wG2, w2, bG2, fsG1, fsG0, ft0, hTW, hT5, o3, o4, o5, o6, o7,
    o75, hlb, hlbG, hlb2, hlbG2⟩ := W.N
  have h0 : ¬ kd.getD j 0 = 0 := by omega
  have h2 : ¬ kd.getD j 0 = 2 := by omega
  have px : (o.getD e ⟨0, 0, 0, 0, 0⟩).toList.all (fun v => Nat.ble 1 v) = true :=
    (boxR_okT 1 D.hs D.w D.m2 D.m3 D.m4 D.m5 D.m6 D.m7 negPW (o.getD e ⟨0, 0, 0, 0, 0⟩)).symm.trans hx
  have hc : ∀ x, |ClassQ.chq t j x| ≤ 1 := DomQ.chq_abs W.TF.res W.TF.chk hj
  have hrw := r_wordsG (LaneQT.slotQT t q D.hs kd tr ti W.TF.res W.TF.mul) (w := D.w) (b := D.bG) (a0 := D.a0)
    (n := D.n) w2 (by omega) hs0 hlb2 D.m2 D.m3 D.m4 D.m5 D.m6 D.m7 o3 o4 o5 o6 o7 o75 (ChainCXS.fc1 D.hs D.w)
    (Or.inr rfl) hc hneg H px GI.GB
  have L := hO.trans (congrArg (List.cons (o.getD e ⟨0, 0, 0, 0, 0⟩).A) hrw)
  have U := rc_tlev (-1) (LaneQT.slotQT t q D.hs kd tr ti W.TF.res W.TF.mul) (ClassQ.chq t j) D.a0 D.n
    (UnitTree.P0c q D.R Node.cap) (UnitTree.Wc q D.R Node.cap)
    (UnitTree.R1c q D.R Node.cap) (UnitTree.Fk q D.R D.M Node.cap 1)
    (UnitTree.Amc q D.R D.M Node.cap) ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩
  have RB := rc_domX (t := -1) (h := D.hs) (Or.inr rfl) ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩
    (DomQ.domIn_irQ (LaneQT.slotQT t q D.hs kd tr ti W.TF.res W.TF.mul) hc D.a0 D.n
      (UnitTree.P0c q D.R Node.cap) (UnitTree.Wc q D.R Node.cap)
      (UnitTree.R1c q D.R Node.cap) (UnitTree.Fk q D.R D.M Node.cap 1)
      (UnitTree.Amc q D.R D.M Node.cap))
    (OrdQD.ctQ (LaneQT.slotQT t q D.hs kd tr ti W.TF.res W.TF.mul) (ClassQ.chq t j) (fun _ => 0) D.a0
      (UnitTree.P0c q D.R Node.cap) (UnitTree.Wc q D.R Node.cap)
      (UnitTree.R1c q D.R Node.cap) (UnitTree.Fk q D.R D.M Node.cap 1)
      (UnitTree.Amc q D.R D.M Node.cap)) U
  have HL := lev_ltR GI.GB w2 RB D.n
  have F1 := CompG.comp_fields (o := o) X (d := CompT.dTT q D t kd tr ti W.TF) (j := j) (JF.lbj j hj h1j)
    (JF.wj j hj h1j) (JF.bj j hj h1j) (by omega)
    (fun k h2 h7 => by rw [L]; exact rc_getX D.hs D.w D.n ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ _ (-1) _ _ U k h2 h7)
    (fun k h2 h7 l hl s hs => HL k h2 h7 l hl s hs)
    (fun k l b => CompT.d_r5T W.TF hk htr k l b)
  have hA1 : ((p.outs o).getD j []).getD 0 0 = (o.getD e ⟨0, 0, 0, 0, 0⟩).A :=
    (congrArg (fun L => List.getD L 0 0) hO).trans rfl
  refine ⟨?_, F1.1, F1.2.1, fun k h1 h7 l hl b hb => ?_⟩
  · rw [hA1, hpos]
    exact One95.one_of X.pn1 X.phs (JF.wj j hj h1j) (JF.lbj j hj h1j)
      (PWord95.CoordRep.av H (BoxG.x_posA px))
      (fun l b _ => (CompT.d_oneT W.TF (Or.inr (Or.inl ⟨h0, h2⟩)) l b).symm)
  · rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · have hk1 : k = 1 := by omega
      subst hk1
      rw [JF.wj j hj h1j]
      exact CompT.one_ltT' W.TF GI.gs hj (Or.inr (Or.inl ⟨h0, h2⟩)) fsG1 l b
    · exact F1.2.2 k hk2 h7 l hl b hb
end Comp
end PrimeAP.TwG
end
end

section
/-!
Adapted from wanyank, Task6e0f1bf5168b5b9e6f14218d.K21 and K28 (Apache-2.0).
The two real rows share the same cyclic slots. The second row changes sign
at a wrap. The unsigned computation bounds the digits of both rows.
-/

noncomputable section
open CutSound CutSound.PDesc
namespace PrimeAP.WordPair

structure Box (D : PDesc) (o : List Pilot.Check95.WR) : Prop where
  hG : Pilot.ChainH.cstU D.hs D.wG D.m2 D.m3 D.m4 D.m5 D.m6 D.m7 (fun cu =>
    Pilot.CheckP.bodyGT D.hs D.wG D.bG D.TW D.wG D.t2 D.t3 D.t4 D.t5 D.t6 D.t7 cu
      (o.getD 1 ⟨0, 0, 0, 0, 0⟩) (o.getD 0 ⟨0, 0, 0, 0, 0⟩) (fun ok _ => ok)) = true
  pos2 : (o.getD 2 ⟨0, 0, 0, 0, 0⟩).toList.all (fun v => Nat.ble 1 v) = true

structure Layout (q : ℕ) (D : PDesc) (p : Pilot.NodesPK.ParamsP) (o : List Pilot.Check95.WR)
    (s0 sw sr sa sm negPW : Bool) (F0 F1 FT : ℕ) : Prop where
  allowed : Cyclic.Allowed q
  half : D.hs = Cyclic.half q
  num : NumOK D
  ctx : PCtx q D p
  tab : p.t = Cyclic.tab q
  slot : p.slot = p.t.sl
  pos : p.pos1 = [true, sa]
  lb : p.lb = [D.lbG, D.lb]
  w : p.w = [D.wG, D.w]
  len : (p.outs o).length = 2
  neg : negPW = !(Pilot.ChainH.sx s0 sw)
  outs0 : (p.outs o).getD 0 [] = (o.getD 1 ⟨0, 0, 0, 0, 0⟩).A ::
    Pilot.ChainH.cstU D.hs D.wG D.m2 D.m3 D.m4 D.m5 D.m6 D.m7 (fun cu =>
      Pilot.CheckP.bodyGT D.hs D.wG D.bG D.TW D.wG D.t2 D.t3 D.t4 D.t5 D.t6 D.t7 cu
        (o.getD 1 ⟨0, 0, 0, 0, 0⟩) (o.getD 0 ⟨0, 0, 0, 0, 0⟩) (fun _ F => F))
  outs1 : (p.outs o).getD 1 [] = (o.getD 2 ⟨0, 0, 0, 0, 0⟩).A ::
    Pilot.ChainH.cstS D.hs D.w D.m2 D.m3 D.m4 D.m5 D.m6 D.m7 (fun cs =>
      Pilot.CheckP.bodyR 1 D.hs D.w cs negPW (o.getD 2 ⟨0, 0, 0, 0, 0⟩)
        (fun _ F => Pilot.CheckP.fixR cs sm sa F))
  eG : o.getD 1 ⟨0, 0, 0, 0, 0⟩ =
    ⟨Pilot.WordsP.wordB D.hs D.wG D.fsG D.n D.lm D.p0 D.rt 0 0 true [F0],
     Pilot.WordsP.wordB D.hs D.wG D.fsG D.n D.lm D.p0 D.rt 1 0 true [F0],
     Pilot.WordsP.wordB D.hs D.wG D.fsG D.n D.lm D.p0 D.rt 2 0 true [F0],
     Pilot.WordsP.wordB D.hs D.wG D.fsG D.n D.lm D.p0 D.rt 3 0 true [F0],
     Pilot.WordsP.wordB D.hs D.wG D.fsG D.n D.lm D.p0 D.rt 4 0 true [F0]⟩
  eR : o.getD 2 ⟨0, 0, 0, 0, 0⟩ =
    ⟨Pilot.WordsP.wordB D.hs D.w D.fs D.n D.lm D.p0 D.rt 0 1 s0 [F1],
     Pilot.WordsP.wordB D.hs D.w D.fs D.n D.lm D.p0 D.rt 1 1 sw [F1],
     Pilot.WordsP.wordB D.hs D.w D.fs D.n D.lm D.p0 D.rt 2 1 sr [F1],
     Pilot.WordsP.wordB D.hs D.w D.fs D.n D.lm D.p0 D.rt 3 1 sa [F1],
     Pilot.WordsP.wordB D.hs D.w D.fs D.n D.lm D.p0 D.rt 4 1 sm [F1]⟩
  eT : o.getD 0 ⟨0, 0, 0, 0, 0⟩ =
    ⟨Pilot.Words9.kind D.ft D.n D.lm 0 FT, Pilot.Words9.kind D.ft D.n D.lm 1 FT,
     Pilot.Words9.kind D.ft D.n D.lm 2 FT, Pilot.Words9.kind D.ft D.n D.lm 3 FT,
     Pilot.Words9.kind D.ft D.n D.lm 4 FT⟩
  lit : S1I.TLit D.TW D.wG ⟨D.t2, D.t3, D.t4, D.t5, D.t6, D.t7⟩
  link : ChainLink.LinkLen ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ ⟨D.t2, D.t3, D.t4, D.t5, D.t6, D.t7⟩

structure Inputs (D : PDesc) (cfg : S1DigQ.CfgT) (K : ℕ) (hl ls : List ℕ) (pre F0 F1 FT : ℕ) : Prop where
  len : 1 < cfg.length
  cfg0 : (cfg.getD 0 (0, 0, 0, 0, 0, [])).1 = D.hs ∧ (cfg.getD 0 (0, 0, 0, 0, 0, [])).2.1 = D.wG ∧
      (cfg.getD 0 (0, 0, 0, 0, 0, [])).2.2.1 = D.fsG ∧ (cfg.getD 0 (0, 0, 0, 0, 0, [])).2.2.2.2.1 = 0
  cfg1 : (cfg.getD 1 (0, 0, 0, 0, 0, [])).1 = D.hs ∧ (cfg.getD 1 (0, 0, 0, 0, 0, [])).2.1 = D.w ∧
      (cfg.getD 1 (0, 0, 0, 0, 0, [])).2.2.1 = D.fs ∧ (cfg.getD 1 (0, 0, 0, 0, 0, [])).2.2.2.2.1 = 1
  nonneg : ∀ e ∈ S1DigQ.ent cfg 0, e.2.2 = false
  off : SegQ.cfgWQ (cfg.take 1) = pre
  total : SegQ.cfgWQ cfg = D.lw
  hF0 : F0 = Pilot.WordsP.catS D.lbG K (Pilot.WordsP.leavesH D.a0 0 D.hs D.wG D.lo hl ls)
  hF1 : F1 = Pilot.WordsP.catS D.lb K (Pilot.WordsP.leavesH D.a0 pre D.hs D.w D.lo hl ls)
  hFT : FT = Pilot.WordsP.catS D.ft K (Pilot.WordsP.leavesT D.a0 D.lw D.ft D.lo hl ls)

variable {q : ℕ} {D : PDesc} {p : Pilot.NodesPK.ParamsP} {o : List Pilot.Check95.WR}
  {s0 sw sr sa sm negPW : Bool} {pre F0 F1 FT : ℕ}

theorem Layout.facts (P : Layout q D p o s0 sw sr sa sm negPW F0 F1 FT) :
    CompG.JFacts D p (Cyclic.tab q) Cyclic.kd where
  hJ := by rw [P.tab]
  J0 := Nat.zero_lt_succ 1
  k0 := rfl
  lb0 := by rw [P.lb]; exact P.num.hlbG.symm
  w0 := by rw [P.w]; rfl
  b0 := by rw [P.tab]; rfl
  pos0 := by rw [P.pos]; rfl
  lbj := by
    intro j hj hj'
    change j < 2 at hj
    rw [show j = 1 by omega, P.lb]
    exact P.num.hlb.symm
  wj := by
    intro j hj hj'
    change j < 2 at hj
    rw [show j = 1 by omega, P.w]
    rfl
  bj := by
    intro j hj hj'
    change j < 2 at hj
    rw [show j = 1 by omega, P.tab]
    rfl

theorem Layout.slot_lt (P : Layout q D p o s0 sw sr sa sm negPW F0 F1 FT) :
    ∀ x < p.t.nc, p.slot.getD x 0 < p.hs := by
  rw [P.slot, P.tab, P.ctx.phs, P.half, Cyclic.nc_eq]
  intro x hx
  change (Cyclic.tab q).slA x < _
  rw [Cyclic.tab_sl hx]
  exact Nat.mod_lt _ (Cyclic.half_pos P.allowed)

theorem lowCert {α : Type*} {ck : List (List (ℕ × ℕ × ℤ))} {cfg : S1DigQ.CfgT}
    {hh jj vv : α → ℕ} {R3 cap K : ℕ} {segs : List α} {hl ls us : List ℕ} {X Dl : ℕ}
    (P : Layout q D p o s0 sw sr sa sm negPW F0 F1 FT)
    (I : Inputs D cfg K hl ls pre F0 F1 FT)
    (WC : PWordG.WinCtx D.R D.M Node.cap D.a0 D.n D.lm D.p0 D.rt D.lo D.hi)
    (TC : PWordG.TabCtx q (Cyclic.tab q) [[0], [1]] ck cfg)
    (C : PWordG.FineCtx hh jj vv q R3 cap D.a0 D.lo D.hi D.n K cfg segs hl ls)
    (T : PWordG.FineT hh jj vv q R3 cap D.ft cfg us segs)
    (hp : ((List.range (Cyclic.tab q).nc).map (fun x =>
      S1DigQ.rowI q ((Cyclic.tab q).res.getD x 0))).Perm us)
    (hR3 : 3 * D.R = R3) (hcap : Node.cap + 1 = cap)
    (lc : PrimeAP.LongCert q Dl) (hn : PrimeAP.BridgeP.NodeSoundP X p o Dl) (B : Box D o) :
    PrimeAP.LowCert X q := by
  let : NeZero q := ⟨(Cyclic.q_pos P.allowed).ne'⟩
  have TF : CompT.TabFactsT q D.hs (Cyclic.tab q) Cyclic.kd Cyclic.tr Cyclic.ti := by
    rw [P.half]
    exact Cyclic.tab_facts P.allowed
  have W : CompT.WordCtxT q D (Cyclic.tab q) Cyclic.kd Cyclic.tr Cyclic.ti
      [[0], [1]] ck cfg hh jj vv R3 cap K segs hl ls := ⟨TF, TC, WC, C, hR3, hcap, P.num⟩
  have G := CompT.g_okT W P.ctx P.facts T hp (i0 := 0) (pre0 := 0) P.outs0 P.eG P.eT
    rfl (Nat.lt_trans (by decide : 0 < 1) I.len) I.cfg0 I.nonneg rfl I.hF0 I.total I.hFT P.lit P.link B.hG
  have C1 := CompT.crep_ofT W (j := 1) (i := 1) P.eR (Nat.lt_succ_self 1) rfl I.len
    I.cfg1 I.off I.hF1
  have H := TwG.real5T_ok W P.ctx P.facts G.2 (j := 1) (e := 2) P.outs1 C1 P.neg
    (Nat.lt_succ_self 1) le_rfl rfl rfl
    ((TwG.boxR_okT 1 D.hs D.w D.m2 D.m3 D.m4 D.m5 D.m6 D.m7 negPW
      (o.getD 2 ⟨0, 0, 0, 0, 0⟩)).trans B.pos2) (by rw [P.pos]; rfl)
  have hJ : p.t.J = 2 := P.facts.hJ
  refine CompT.lowCert_ofT P.ctx P.num W.TF ((CompG.tabC_self P.slot).trans P.tab) WC
    (Cyclic.q_pos P.allowed) lc hn P.slot_lt (P.len.trans hJ.symm) ?_
  intro j hj
  rw [hJ] at hj
  interval_cases j
  · exact G.1
  · exact H

end PrimeAP.WordPair
end
end
