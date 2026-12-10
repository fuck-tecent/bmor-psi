import Conjectures.Cuts.Taskaf9de710fbe2647053d3ac17.CarriedBS1
import Conjectures.Cuts.Taskaf9de710fbe2647053d3ac17.CarriedBS2
import Conjectures.Cuts.Taskaf9de710fbe2647053d3ac17.CarriedBS3
import Conjectures.Cuts.Taskaf9de710fbe2647053d3ac17.CarriedBS4
import Conjectures.Cuts.Taskaf9de710fbe2647053d3ac17.CarriedBS5
import Conjectures.Cuts.Taskaf9de710fbe2647053d3ac17.CarriedBS6

-- Carried library definitions and engine lemmas from Conjectures.Cuts.Task6f45adaf7a957b962a2f766b
-- Original author: zhangyanzt, commit b0ae3c5adcaa83d70acb314ef4897116f647f620.

noncomputable section

namespace B6f45
open Real Finset

namespace BaseSieve
open Finset Words Edges Tiles TilesChecked IntegerBin LogShort AtomTuples BinTransfer CoarseShort Center ShiftPack WheelSheets FoldCore EdgeTable

noncomputable def zeH:ℕ → zk × zk × zk × zk
  | 0 =>zhy.val
  | 1 =>zhz.val
  | 2 =>zhK.val
  | _ =>zhV.val
noncomputable def zoy:∀ r,r < 4 → zeH r = ZS (0+r)
  | 0,_ =>by rw [show 0+0 = 0 from rfl]; exact zhy.property
  | 1,_ =>by rw [show 0+1 = 1 from rfl]; exact zhz.property
  | 2,_ =>by rw [show 0+2 = 2 from rfl]; exact zhK.property
  | 3,_ =>by rw [show 0+3 = 3 from rfl]; exact zhV.property
  | _+4,h =>absurd h (by omega)
noncomputable def zeI:ℕ → zk × zk × zk × zk
  | 0 =>zh6.val
  | 1 =>zih.val
  | 2 =>zis.val
  | _ =>zix.val
noncomputable def zoF:∀ r,r < 4 → zeI r = ZS (4+r)
  | 0,_ =>by rw [show 4+0 = 4 from rfl]; exact zh6.property
  | 1,_ =>by rw [show 4+1 = 5 from rfl]; exact zih.property
  | 2,_ =>by rw [show 4+2 = 6 from rfl]; exact zis.property
  | 3,_ =>by rw [show 4+3 = 7 from rfl]; exact zix.property
  | _+4,h =>absurd h (by omega)
noncomputable def zeP:ℕ → zk × zk × zk × zk
  | 0 =>ziy.val
  | 1 =>ziz.val
  | 2 =>zhA.val
  | _ =>zhB.val
noncomputable def zoG:∀ r,r < 4 → zeP r = ZS (8+r)
  | 0,_ =>by rw [show 8+0 = 8 from rfl]; exact ziy.property
  | 1,_ =>by rw [show 8+1 = 9 from rfl]; exact ziz.property
  | 2,_ =>by rw [show 8+2 = 10 from rfl]; exact zhA.property
  | 3,_ =>by rw [show 8+3 = 11 from rfl]; exact zhB.property
  | _+4,h =>absurd h (by omega)
noncomputable def zeQ:ℕ → zk × zk × zk × zk
  | 0 =>zhC.val
  | 1 =>zhD.val
  | 2 =>zhE.val
  | _ =>zhF.val
noncomputable def zoH:∀ r,r < 4 → zeQ r = ZS (12+r)
  | 0,_ =>by rw [show 12+0 = 12 from rfl]; exact zhC.property
  | 1,_ =>by rw [show 12+1 = 13 from rfl]; exact zhD.property
  | 2,_ =>by rw [show 12+2 = 14 from rfl]; exact zhE.property
  | 3,_ =>by rw [show 12+3 = 15 from rfl]; exact zhF.property
  | _+4,h =>absurd h (by omega)
noncomputable def zeR:ℕ → zk × zk × zk × zk
  | 0 =>zhG.val
  | 1 =>zhH.val
  | 2 =>zhI.val
  | _ =>zhJ.val
noncomputable def zoI:∀ r,r < 4 → zeR r = ZS (16+r)
  | 0,_ =>by rw [show 16+0 = 16 from rfl]; exact zhG.property
  | 1,_ =>by rw [show 16+1 = 17 from rfl]; exact zhH.property
  | 2,_ =>by rw [show 16+2 = 18 from rfl]; exact zhI.property
  | 3,_ =>by rw [show 16+3 = 19 from rfl]; exact zhJ.property
  | _+4,h =>absurd h (by omega)
noncomputable def zeS:ℕ → zk × zk × zk × zk
  | 0 =>zhL.val
  | 1 =>zhM.val
  | 2 =>zhN.val
  | _ =>zhO.val
noncomputable def zoJ:∀ r,r < 4 → zeS r = ZS (20+r)
  | 0,_ =>by rw [show 20+0 = 20 from rfl]; exact zhL.property
  | 1,_ =>by rw [show 20+1 = 21 from rfl]; exact zhM.property
  | 2,_ =>by rw [show 20+2 = 22 from rfl]; exact zhN.property
  | 3,_ =>by rw [show 20+3 = 23 from rfl]; exact zhO.property
  | _+4,h =>absurd h (by omega)
noncomputable def zeT:ℕ → zk × zk × zk × zk
  | 0 =>zhP.val
  | 1 =>zhQ.val
  | 2 =>zhR.val
  | _ =>zhS.val
noncomputable def zoK:∀ r,r < 4 → zeT r = ZS (24+r)
  | 0,_ =>by rw [show 24+0 = 24 from rfl]; exact zhP.property
  | 1,_ =>by rw [show 24+1 = 25 from rfl]; exact zhQ.property
  | 2,_ =>by rw [show 24+2 = 26 from rfl]; exact zhR.property
  | 3,_ =>by rw [show 24+3 = 27 from rfl]; exact zhS.property
  | _+4,h =>absurd h (by omega)
noncomputable def zeU:ℕ → zk × zk × zk × zk
  | 0 =>zhT.val
  | 1 =>zhU.val
  | 2 =>zhW.val
  | _ =>zhX.val
noncomputable def zoL:∀ r,r < 4 → zeU r = ZS (28+r)
  | 0,_ =>by rw [show 28+0 = 28 from rfl]; exact zhT.property
  | 1,_ =>by rw [show 28+1 = 29 from rfl]; exact zhU.property
  | 2,_ =>by rw [show 28+2 = 30 from rfl]; exact zhW.property
  | 3,_ =>by rw [show 28+3 = 31 from rfl]; exact zhX.property
  | _+4,h =>absurd h (by omega)
noncomputable def zeV:ℕ → zk × zk × zk × zk
  | 0 =>zhY.val
  | 1 =>zhZ.val
  | 2 =>zh0.val
  | _ =>zh1.val
noncomputable def zoM:∀ r,r < 4 → zeV r = ZS (32+r)
  | 0,_ =>by rw [show 32+0 = 32 from rfl]; exact zhY.property
  | 1,_ =>by rw [show 32+1 = 33 from rfl]; exact zhZ.property
  | 2,_ =>by rw [show 32+2 = 34 from rfl]; exact zh0.property
  | 3,_ =>by rw [show 32+3 = 35 from rfl]; exact zh1.property
  | _+4,h =>absurd h (by omega)
noncomputable def zeW:ℕ → zk × zk × zk × zk
  | 0 =>zh2.val
  | 1 =>zh3.val
  | 2 =>zh4.val
  | _ =>zh5.val
noncomputable def zoN:∀ r,r < 4 → zeW r = ZS (36+r)
  | 0,_ =>by rw [show 36+0 = 36 from rfl]; exact zh2.property
  | 1,_ =>by rw [show 36+1 = 37 from rfl]; exact zh3.property
  | 2,_ =>by rw [show 36+2 = 38 from rfl]; exact zh4.property
  | 3,_ =>by rw [show 36+3 = 39 from rfl]; exact zh5.property
  | _+4,h =>absurd h (by omega)
noncomputable def zeJ:ℕ → zk × zk × zk × zk
  | 0 =>zh7.val
  | 1 =>zh8.val
  | 2 =>zh9.val
  | _ =>zia.val
noncomputable def zoz:∀ r,r < 4 → zeJ r = ZS (40+r)
  | 0,_ =>by rw [show 40+0 = 40 from rfl]; exact zh7.property
  | 1,_ =>by rw [show 40+1 = 41 from rfl]; exact zh8.property
  | 2,_ =>by rw [show 40+2 = 42 from rfl]; exact zh9.property
  | 3,_ =>by rw [show 40+3 = 43 from rfl]; exact zia.property
  | _+4,h =>absurd h (by omega)
noncomputable def zeK:ℕ → zk × zk × zk × zk
  | 0 =>zib.val
  | 1 =>zic.val
  | 2 =>zid.val
  | _ =>zie.val
noncomputable def zoA:∀ r,r < 4 → zeK r = ZS (44+r)
  | 0,_ =>by rw [show 44+0 = 44 from rfl]; exact zib.property
  | 1,_ =>by rw [show 44+1 = 45 from rfl]; exact zic.property
  | 2,_ =>by rw [show 44+2 = 46 from rfl]; exact zid.property
  | 3,_ =>by rw [show 44+3 = 47 from rfl]; exact zie.property
  | _+4,h =>absurd h (by omega)
noncomputable def zeL:ℕ → zk × zk × zk × zk
  | 0 =>zif.val
  | 1 =>zig.val
  | 2 =>zii.val
  | _ =>zij.val
noncomputable def zoB:∀ r,r < 4 → zeL r = ZS (48+r)
  | 0,_ =>by rw [show 48+0 = 48 from rfl]; exact zif.property
  | 1,_ =>by rw [show 48+1 = 49 from rfl]; exact zig.property
  | 2,_ =>by rw [show 48+2 = 50 from rfl]; exact zii.property
  | 3,_ =>by rw [show 48+3 = 51 from rfl]; exact zij.property
  | _+4,h =>absurd h (by omega)
noncomputable def zeM:ℕ → zk × zk × zk × zk
  | 0 =>zik.val
  | 1 =>zil.val
  | 2 =>zim.val
  | _ =>zin.val
noncomputable def zoC:∀ r,r < 4 → zeM r = ZS (52+r)
  | 0,_ =>by rw [show 52+0 = 52 from rfl]; exact zik.property
  | 1,_ =>by rw [show 52+1 = 53 from rfl]; exact zil.property
  | 2,_ =>by rw [show 52+2 = 54 from rfl]; exact zim.property
  | 3,_ =>by rw [show 52+3 = 55 from rfl]; exact zin.property
  | _+4,h =>absurd h (by omega)
noncomputable def zeN:ℕ → zk × zk × zk × zk
  | 0 =>zio.val
  | 1 =>zip.val
  | 2 =>ziq.val
  | _ =>zir.val
noncomputable def zoD:∀ r,r < 4 → zeN r = ZS (56+r)
  | 0,_ =>by rw [show 56+0 = 56 from rfl]; exact zio.property
  | 1,_ =>by rw [show 56+1 = 57 from rfl]; exact zip.property
  | 2,_ =>by rw [show 56+2 = 58 from rfl]; exact ziq.property
  | 3,_ =>by rw [show 56+3 = 59 from rfl]; exact zir.property
  | _+4,h =>absurd h (by omega)
noncomputable def zeO:ℕ → zk × zk × zk × zk
  | 0 =>zit.val
  | 1 =>ziu.val
  | 2 =>ziv.val
  | _ =>ziw.val
noncomputable def zoE:∀ r,r < 4 → zeO r = ZS (60+r)
  | 0,_ =>by rw [show 60+0 = 60 from rfl]; exact zit.property
  | 1,_ =>by rw [show 60+1 = 61 from rfl]; exact ziu.property
  | 2,_ =>by rw [show 60+2 = 62 from rfl]; exact ziv.property
  | 3,_ =>by rw [show 60+3 = 63 from rfl]; exact ziw.property
  | _+4,h =>absurd h (by omega)
noncomputable def zdl (k:ℕ):zk × zk × zk × zk :=
  match Nat.div k 4 with
  | 0 =>zeH (Nat.mod k 4)
  | 1 =>zeI (Nat.mod k 4)
  | 2 =>zeP (Nat.mod k 4)
  | _ =>zeQ (Nat.mod k 4)
noncomputable def zoO (k:ℕ) (hk:k < 16):zdl k = ZS (0+k):=by
  unfold zdl; rw [KH,Kc]
  have hq:k/4 < 4:=by omega
  have hr:k % 4 < 4:=Nat.mod_lt k (by decide)
  have hdm:k = 4*(k/4)+k % 4:=(Nat.div_add_mod k 4).symm
  rcases h:k/4 with _ | _ | _ | _ | n
  · change zeH (k % 4) = _; rw [zoy (k % 4) (by omega),show 0+k % 4 = 0+k by omega]
  · change zeI (k % 4) = _; rw [zoF (k % 4) (by omega),show 4+k % 4 = 0+k by omega]
  · change zeP (k % 4) = _; rw [zoG (k % 4) (by omega),show 8+k % 4 = 0+k by omega]
  · change zeQ (k % 4) = _; rw [zoH (k % 4) (by omega),show 12+k % 4 = 0+k by omega]
  · omega
noncomputable def zdm (k:ℕ):zk × zk × zk × zk :=
  match Nat.div k 4 with
  | 0 =>zeR (Nat.mod k 4)
  | 1 =>zeS (Nat.mod k 4)
  | 2 =>zeT (Nat.mod k 4)
  | _ =>zeU (Nat.mod k 4)
noncomputable def zoP (k:ℕ) (hk:k < 16):zdm k = ZS (16+k):=by
  unfold zdm; rw [KH,Kc]
  have hq:k/4 < 4:=by omega
  have hr:k % 4 < 4:=Nat.mod_lt k (by decide)
  have hdm:k = 4*(k/4)+k % 4:=(Nat.div_add_mod k 4).symm
  rcases h:k/4 with _ | _ | _ | _ | n
  · change zeR (k % 4) = _; rw [zoI (k % 4) (by omega),show 16+k % 4 = 16+k by omega]
  · change zeS (k % 4) = _; rw [zoJ (k % 4) (by omega),show 20+k % 4 = 16+k by omega]
  · change zeT (k % 4) = _; rw [zoK (k % 4) (by omega),show 24+k % 4 = 16+k by omega]
  · change zeU (k % 4) = _; rw [zoL (k % 4) (by omega),show 28+k % 4 = 16+k by omega]
  · omega
noncomputable def zdn (k:ℕ):zk × zk × zk × zk :=
  match Nat.div k 4 with
  | 0 =>zeV (Nat.mod k 4)
  | 1 =>zeW (Nat.mod k 4)
  | 2 =>zeJ (Nat.mod k 4)
  | _ =>zeK (Nat.mod k 4)
noncomputable def zoQ (k:ℕ) (hk:k < 16):zdn k = ZS (32+k):=by
  unfold zdn; rw [KH,Kc]
  have hq:k/4 < 4:=by omega
  have hr:k % 4 < 4:=Nat.mod_lt k (by decide)
  have hdm:k = 4*(k/4)+k % 4:=(Nat.div_add_mod k 4).symm
  rcases h:k/4 with _ | _ | _ | _ | n
  · change zeV (k % 4) = _; rw [zoM (k % 4) (by omega),show 32+k % 4 = 32+k by omega]
  · change zeW (k % 4) = _; rw [zoN (k % 4) (by omega),show 36+k % 4 = 32+k by omega]
  · change zeJ (k % 4) = _; rw [zoz (k % 4) (by omega),show 40+k % 4 = 32+k by omega]
  · change zeK (k % 4) = _; rw [zoA (k % 4) (by omega),show 44+k % 4 = 32+k by omega]
  · omega
noncomputable def zdo (k:ℕ):zk × zk × zk × zk :=
  match Nat.div k 4 with
  | 0 =>zeL (Nat.mod k 4)
  | 1 =>zeM (Nat.mod k 4)
  | 2 =>zeN (Nat.mod k 4)
  | _ =>zeO (Nat.mod k 4)
noncomputable def zoR (k:ℕ) (hk:k < 16):zdo k = ZS (48+k):=by
  unfold zdo; rw [KH,Kc]
  have hq:k/4 < 4:=by omega
  have hr:k % 4 < 4:=Nat.mod_lt k (by decide)
  have hdm:k = 4*(k/4)+k % 4:=(Nat.div_add_mod k 4).symm
  rcases h:k/4 with _ | _ | _ | _ | n
  · change zeL (k % 4) = _; rw [zoB (k % 4) (by omega),show 48+k % 4 = 48+k by omega]
  · change zeM (k % 4) = _; rw [zoC (k % 4) (by omega),show 52+k % 4 = 48+k by omega]
  · change zeN (k % 4) = _; rw [zoD (k % 4) (by omega),show 56+k % 4 = 48+k by omega]
  · change zeO (k % 4) = _; rw [zoE (k % 4) (by omega),show 60+k % 4 = 48+k by omega]
  · omega
noncomputable def zeX (k:ℕ):zk × zk × zk × zk :=
  match Nat.div k 16 with
  | 0 =>zdl (Nat.mod k 16)
  | 1 =>zdm (Nat.mod k 16)
  | 2 =>zdn (Nat.mod k 16)
  | _ =>zdo (Nat.mod k 16)
noncomputable def zoS (k:ℕ) (hk:k < 64):zeX k = ZS (0+k):=by
  unfold zeX; rw [KH,Kc]
  have hq:k/16 < 4:=by omega
  have hr:k % 16 < 16:=Nat.mod_lt k (by decide)
  have hdm:k = 16*(k/16)+k % 16:=(Nat.div_add_mod k 16).symm
  rcases h:k/16 with _ | _ | _ | _ | n
  · change zdl (k % 16) = _; rw [zoO (k % 16) (by omega),show 0+k % 16 = 0+k by omega]
  · change zdm (k % 16) = _; rw [zoP (k % 16) (by omega),show 16+k % 16 = 0+k by omega]
  · change zdn (k % 16) = _; rw [zoQ (k % 16) (by omega),show 32+k % 16 = 0+k by omega]
  · change zdo (k % 16) = _; rw [zoR (k % 16) (by omega),show 48+k % 16 = 0+k by omega]
  · omega
noncomputable def KS:=zeX
noncomputable def zoT (k:ℕ) (hk:k < 64):KS k = ZS k:=by
  simpa only [KS,Nat.zero_add] using zoS k hk
noncomputable def j2 (sh a b:ℕ):ℕ:=Nat.add a (Nat.shiftLeft b sh)
noncomputable def zaO:ℕ → ℕ → (ℕ → ℕ) → ℕ → ℕ
  | 0,_,f,base =>f base
  | d+1,sh,f,base =>
    j2 (Nat.shiftLeft sh d) (zaO d sh f base) (zaO d sh f (Nat.add base (Nat.shiftLeft 1 d)))
noncomputable def Uk (sh:ℕ) (f:ℕ → ℕ):ℕ:=zaO 6 sh f 0
noncomputable def zqG (N1 N2:ℕ) (g:ℕ → ℕ) :
    j2 (8*N1) (word (2^8) N1 g) (word (2^8) N2 (fun i =>g (N1+i))) =
      word (2^8) (N1+N2) g:=by
  unfold j2
  rw [Zg,ZP,Nat.shiftLeft_eq,pow_mul,Words.split (2^8) N1 N2,Nat.mul_comm _ ((2^8)^N1)]
noncomputable def zqH (d N:ℕ) (g:ℕ → ℕ) (f:ℕ → ℕ) :
    ∀ base,(∀ k,base ≤ k → k < base+2^d → f k = word (2^8) N (fun i =>g (N*k+i))) →
    zaO d (8*N) f base = word (2^8) (2^d*N) (fun i =>g (N*base+i)):=by
  induction d with
  | zero =>
    intro base hf
    simpa [zaO] using hf base (by omega) (by omega)
  | succ d ih =>
    intro base hf
    have hL:=ih base (fun k h1 h2 =>hf k h1 (by rw [pow_succ']; omega))
    have hR:=ih (base+2^d) (fun k h1 h2 =>hf k (by omega) (by rw [pow_succ']; omega))
    unfold zaO
    rw [Zg,ZP,ZP,Nat.one_shiftLeft,Nat.shiftLeft_eq,hL,hR]
    have hsh:8*N*2^d = 8*(2^d*N):=by ring
    have hfn:(fun i =>g (N*(base+2^d)+i)) = (fun i =>g (N*base+(2^d*N+i))) :=
      funext fun i =>congrArg g (by ring)
    rw [hsh,hfn,zqG (2^d*N) (2^d*N) (fun i =>g (N*base+i)),
      show 2^d*N+2^d*N = 2^(d+1)*N by rw [pow_succ']; ring]
noncomputable def zdH (N:ℕ) (g:ℕ → ℕ) (f:ℕ → ℕ)
    (hf:∀ k < 64,f k = word (2^8) N (fun i =>g (N*k+i))) :
    Uk (8*N) f = word (2^8) (64*N) g:=by
  simpa only [Uk,Nat.mul_zero,Nat.zero_add,show (2:ℕ)^6 = 64 by decide] using
    zqH 6 N g f 0 (fun k _ hk =>hf k (by omega))
noncomputable def scaleOf (q:ℕ):ℕ :=
  match q with
  | 17 =>1
  | 19 =>1
  | 21 =>1
  | 23 =>1
  | 25 =>1
  | 27 =>1
  | 29 =>2
  | 31 =>2
  | 32 =>1
  | 33 =>1
  | 35 =>2
  | 36 =>1
  | 37 =>3
  | 39 =>2
  | 40 =>1
  | 41 =>3
  | 43 =>3
  | 44 =>1
  | 45 =>2
  | 47 =>3
  | 48 =>1
  | 49 =>3
  | 51 =>3
  | 52 =>2
  | 53 =>4
  | 55 =>3
  | 56 =>1
  | 57 =>3
  | 59 =>4
  | 60 =>1
  | 61 =>4
  | 63 =>3
  | 64 =>2
  | 65 =>4
  | 67 =>4
  | _ =>1
noncomputable def QC (q:ℕ):ℕ :=
  match q with
  | 17 =>0
  | 19 =>17
  | 21 =>36
  | 23 =>57
  | 25 =>80
  | 27 =>105
  | 29 =>0
  | 31 =>29
  | 32 =>132
  | 33 =>164
  | 35 =>60
  | 36 =>197
  | 37 =>0
  | 39 =>95
  | 40 =>233
  | 41 =>37
  | 43 =>78
  | 44 =>273
  | 45 =>134
  | 47 =>121
  | 48 =>317
  | 49 =>168
  | 51 =>217
  | 52 =>179
  | 53 =>0
  | 55 =>268
  | 56 =>365
  | 57 =>323
  | 59 =>53
  | 60 =>421
  | 61 =>112
  | 63 =>380
  | 64 =>231
  | 65 =>173
  | 67 =>238
  | _ =>0
noncomputable def Zo (depth b:ℕ):List Bool :=
  (List.range depth).map (fun j =>b.testBit (depth - 1 - j))
noncomputable def Jo (q a k:ℕ):ℕ :=
  let b:=QC q+a
  match scaleOf q with
  | 1 =>VH (Zo 9 b) (KS k).1
  | 2 =>VH (Zo 9 b) (KS k).2.1
  | 3 =>VH (Zo 9 b) (KS k).2.2.1
  | 4 =>VH (Zo 9 b) (KS k).2.2.2
  | _ =>0
noncomputable def zaV (q a:ℕ):ℕ :=
  match scaleOf q with
  | 1 =>Uk 98304 (Jo q a)
  | 2 =>Uk 49152 (Jo q a)
  | 3 =>Uk 32768 (Jo q a)
  | 4 =>Uk 24576 (Jo q a)
  | _ =>0
noncomputable def zqR:zk → zk
 | .node l _ =>l
 | _ =>.leaf 0
noncomputable def zsV:zk → zk
 | .node _ r =>r
 | _ =>.leaf 0
noncomputable def zww:zk → ℕ
 | .leaf v =>v
 | _ =>0
noncomputable def I2 (sh:ℕ):List Bool → (ℕ → zk) → ℕ
 | [],f =>Uk sh fun k =>zww (f k)
 | false :: rest,f =>I2 sh rest (fun k =>zqR (f k))
 | true :: rest,f =>I2 sh rest (fun k =>zsV (f k))
noncomputable def bz (p:List Bool):VH p (.leaf 0) = 0:=by
  cases p with
  | nil =>rfl
  | cons b t =>cases b <;> rfl
noncomputable def zoU (sh:ℕ) (p:List Bool) (f:ℕ → zk) :
    I2 sh p f = Uk sh (fun k =>VH p (f k)):=by
  induction p generalizing f with
  | nil =>rw [I2]; apply congrArg (Uk sh); funext k; cases f k <;> rfl
  | cons b p ih =>
    cases b <;> rw [I2,ih] <;> apply congrArg (Uk sh) <;> funext k <;> cases f k
    all_goals first | rfl | exact bz p
noncomputable def JK (q a:ℕ):ℕ :=
  let p:=Zo 9 (QC q+a)
  match scaleOf q with
  | 1 =>I2 98304 p (fun k =>(KS k).1)
  | 2 =>I2 49152 p (fun k =>(KS k).2.1)
  | 3 =>I2 32768 p (fun k =>(KS k).2.2.1)
  | 4 =>I2 24576 p (fun k =>(KS k).2.2.2)
  | _ =>0
noncomputable def zmh (q a:ℕ):JK q a = zaV q a:=by
  unfold JK zaV Jo
  dsimp only
  generalize scaleOf q = s
  match s with
  | 1 | 2 | 3 | 4 =>exact zoU _ _ _
  | 0 | _+5 =>rfl
noncomputable def Vd {q sz off offBits szBits s0 L a:ℕ} (hq:0 < q) (ha:a < q) (hsz:q ≤ sz)
    (hoff:offBits = 8*off) (hszb:szBits = 8*sz)
    {x:ℕ} (zqp:(x >>> offBits) % 2^szBits = zn q s0 (Z1 s0 L))
    (hL:L/q+1 ≤ 254) :
    (x >>> (8*(off+a))) % 256 = Ua q s0 L a:=by
  subst hoff; subst hszb
  have h1:x >>> (8*(off+a)) = (x >>> (8*off)) >>> (8*a):=by
    rw [Nat.mul_add,Zk]
  have hlt_slot:8*a+8 ≤ 8*sz:=by omega
  have hmod_shr:((x >>> (8*off)) >>> (8*a)) % 256 =
      (((x >>> (8*off)) % 2^(8*sz)) >>> (8*a)) % 256:=by
    set y:=x >>> (8*off)
    rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]
    have hdvd:2^8 ∣ 2^(8*sz - 8*a):=Nat.pow_dvd_pow 2 (by omega)
    have h2:(y % 2^(8*sz))/2^(8*a) =
        (y/2^(8*a)) % 2^(8*sz - 8*a):=by
      rw [show 8*sz = 8*a+(8*sz - 8*a) by omega,pow_add,
        Nat.mod_mul_right_div_self,Nat.add_sub_cancel_left]
    rw [h2,show (256:ℕ) = 2^8 by decide,Nat.mod_mod_of_dvd _ hdvd]
  rw [h1,hmod_shr,zqp,znM hq hL]
  have YX:∀ r < q,Ua q s0 L r < 2^8:=fun r _ =>
    (cellCount_le q s0 L r hq).trans_lt (by omega)
  simpa only [ZT,show (2^8:ℕ) = 256 by decide] using Kp 8 q (Ua q s0 L) YX ha
noncomputable def Ul {q a k off:ℕ} (hs:scaleOf q = 1) (ho:QC q = off) :
    Jo q a k = VH (Zo 9 (off+a)) (KS k).1:=by
  unfold Jo; dsimp only; rw [hs,ho]; rfl
noncomputable def Ex {q a k off:ℕ} (hs:scaleOf q = 2) (ho:QC q = off) :
    Jo q a k = VH (Zo 9 (off+a)) (KS k).2.1:=by
  unfold Jo; dsimp only; rw [hs,ho]; rfl
noncomputable def Fe {q a k off:ℕ} (hs:scaleOf q = 3) (ho:QC q = off) :
    Jo q a k = VH (Zo 9 (off+a)) (KS k).2.2.1:=by
  unfold Jo; dsimp only; rw [hs,ho]; rfl
noncomputable def zca {q a k off:ℕ} (hs:scaleOf q = 4) (ho:QC q = off) :
    Jo q a k = VH (Zo 9 (off+a)) (KS k).2.2.2:=by
  unfold Jo; dsimp only; rw [hs,ho]; rfl
noncomputable def zqQ {q a k:ℕ} (hq:ScanData.EffMod q) (ha:a < q) (hc:a.Coprime q) (hk:k < 64) :
    Jo q a k = word (2^8) (12288/scaleOf q) (fun i =>
      if (12288/scaleOf q)*k+i < zw/scaleOf q then
        count q B (zc (scaleOf q)) 1 a ((12288/scaleOf q)*k+i)
      else 0):=by
  have hfb:EZ k (KS k):=(zoT k hk).symm ▸ znx k
  dsimp only [EZ] at hfb
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hlive:ZO Vx (Zo 9 (0+a)) = true:=by
      have za:∀ r:Fin 17,r.val.Coprime 17 → ZO Vx (Zo 9 (0+r.val)) = true:=by decide +kernel
      exact za ⟨a,ha⟩ hc
    have hsc:scaleOf 17 = 1:=rfl
    have hmo:QC 17 = 0:=rfl
    rw [Ul hsc hmo,hsc]
    dsimp only [Zo] at hlive ⊢
    rw [hfb.1 (0+a) (by omega) hlive]
    change word (2^8) 12288 _ = word (2^8) 12288 _
    apply sum_congr rfl; intro i _
    dsimp only; refine congrArg (· * (2^8)^i) ?_
    set idx:=12288*k+i
    by_cases hi:idx < zw/1
    · rw [if_pos hi]; unfold Qc; rw [if_pos (by dsimp only [zw] at hi ⊢; omega)]
      have hgap:(eRaw (origin+1*idx+1) - eRaw (origin+1*idx))/17+1 ≤ 254:=by
        have hg:=eRaw_gap (j:=origin+1*idx) (s:=1) (Nat.le_add_right _ _) (by dsimp only [origin,zw] at hi ⊢; omega)
        have hd:=Nat.div_le_div_right (c:=17) hg; omega
      have hbe:=Vd (q:=17) (sz:=17) (off:=0) (a:=a) (by decide) ha (by decide)
        (by decide) (by decide) (znP (eRaw (origin+1*idx)+1) _) hgap
      simp only [Nat.one_mul] at hbe; rw [hbe]; simpa only [Nat.one_mul,Nat.add_assoc] using cellCount_eq_count (by decide:0 < 1) ha hi (by decide)
    · rw [if_neg hi]; unfold Qc; rw [if_neg (by dsimp only [zw] at hi ⊢; omega)]; simp
  · have hlive:ZO Vx (Zo 9 (17+a)) = true:=by
      have za:∀ r:Fin 19,r.val.Coprime 19 → ZO Vx (Zo 9 (17+r.val)) = true:=by decide +kernel
      exact za ⟨a,ha⟩ hc
    have hsc:scaleOf 19 = 1:=rfl
    have hmo:QC 19 = 17:=rfl
    rw [Ul hsc hmo,hsc]
    dsimp only [Zo] at hlive ⊢
    rw [hfb.1 (17+a) (by omega) hlive]
    change word (2^8) 12288 _ = word (2^8) 12288 _
    apply sum_congr rfl; intro i _
    dsimp only; refine congrArg (· * (2^8)^i) ?_
    set idx:=12288*k+i
    by_cases hi:idx < zw/1
    · rw [if_pos hi]; unfold Qc; rw [if_pos (by dsimp only [zw] at hi ⊢; omega)]
      have hgap:(eRaw (origin+1*idx+1) - eRaw (origin+1*idx))/19+1 ≤ 254:=by
        have hg:=eRaw_gap (j:=origin+1*idx) (s:=1) (Nat.le_add_right _ _) (by dsimp only [origin,zw] at hi ⊢; omega)
        have hd:=Nat.div_le_div_right (c:=19) hg; omega
      have hbe:=Vd (q:=19) (sz:=19) (off:=17) (a:=a) (by decide) ha (by decide)
        (by decide) (by decide) (znQ (eRaw (origin+1*idx)+1) _) hgap
      simp only [Nat.one_mul] at hbe; rw [hbe]; simpa only [Nat.one_mul,Nat.add_assoc] using cellCount_eq_count (by decide:0 < 1) ha hi (by decide)
    · rw [if_neg hi]; unfold Qc; rw [if_neg (by dsimp only [zw] at hi ⊢; omega)]; simp
  · have hlive:ZO Vx (Zo 9 (36+a)) = true:=by
      have za:∀ r:Fin 21,r.val.Coprime 21 → ZO Vx (Zo 9 (36+r.val)) = true:=by decide +kernel
      exact za ⟨a,ha⟩ hc
    have hsc:scaleOf 21 = 1:=rfl
    have hmo:QC 21 = 36:=rfl
    rw [Ul hsc hmo,hsc]
    dsimp only [Zo] at hlive ⊢
    rw [hfb.1 (36+a) (by omega) hlive]
    change word (2^8) 12288 _ = word (2^8) 12288 _
    apply sum_congr rfl; intro i _
    dsimp only; refine congrArg (· * (2^8)^i) ?_
    set idx:=12288*k+i
    by_cases hi:idx < zw/1
    · rw [if_pos hi]; unfold Qc; rw [if_pos (by dsimp only [zw] at hi ⊢; omega)]
      have hgap:(eRaw (origin+1*idx+1) - eRaw (origin+1*idx))/21+1 ≤ 254:=by
        have hg:=eRaw_gap (j:=origin+1*idx) (s:=1) (Nat.le_add_right _ _) (by dsimp only [origin,zw] at hi ⊢; omega)
        have hd:=Nat.div_le_div_right (c:=21) hg; omega
      have hbe:=Vd (q:=21) (sz:=21) (off:=36) (a:=a) (by decide) ha (by decide)
        (by decide) (by decide) (znR (eRaw (origin+1*idx)+1) _) hgap
      simp only [Nat.one_mul] at hbe; rw [hbe]; simpa only [Nat.one_mul,Nat.add_assoc] using cellCount_eq_count (by decide:0 < 1) ha hi (by decide)
    · rw [if_neg hi]; unfold Qc; rw [if_neg (by dsimp only [zw] at hi ⊢; omega)]; simp
  · have hlive:ZO Vx (Zo 9 (57+a)) = true:=by
      have za:∀ r:Fin 23,r.val.Coprime 23 → ZO Vx (Zo 9 (57+r.val)) = true:=by decide +kernel
      exact za ⟨a,ha⟩ hc
    have hsc:scaleOf 23 = 1:=rfl
    have hmo:QC 23 = 57:=rfl
    rw [Ul hsc hmo,hsc]
    dsimp only [Zo] at hlive ⊢
    rw [hfb.1 (57+a) (by omega) hlive]
    change word (2^8) 12288 _ = word (2^8) 12288 _
    apply sum_congr rfl; intro i _
    dsimp only; refine congrArg (· * (2^8)^i) ?_
    set idx:=12288*k+i
    by_cases hi:idx < zw/1
    · rw [if_pos hi]; unfold Qc; rw [if_pos (by dsimp only [zw] at hi ⊢; omega)]
      have hgap:(eRaw (origin+1*idx+1) - eRaw (origin+1*idx))/23+1 ≤ 254:=by
        have hg:=eRaw_gap (j:=origin+1*idx) (s:=1) (Nat.le_add_right _ _) (by dsimp only [origin,zw] at hi ⊢; omega)
        have hd:=Nat.div_le_div_right (c:=23) hg; omega
      have hbe:=Vd (q:=23) (sz:=23) (off:=57) (a:=a) (by decide) ha (by decide)
        (by decide) (by decide) (znS (eRaw (origin+1*idx)+1) _) hgap
      simp only [Nat.one_mul] at hbe; rw [hbe]; simpa only [Nat.one_mul,Nat.add_assoc] using cellCount_eq_count (by decide:0 < 1) ha hi (by decide)
    · rw [if_neg hi]; unfold Qc; rw [if_neg (by dsimp only [zw] at hi ⊢; omega)]; simp
  · have hlive:ZO Vx (Zo 9 (80+a)) = true:=by
      have za:∀ r:Fin 25,r.val.Coprime 25 → ZO Vx (Zo 9 (80+r.val)) = true:=by decide +kernel
      exact za ⟨a,ha⟩ hc
    have hsc:scaleOf 25 = 1:=rfl
    have hmo:QC 25 = 80:=rfl
    rw [Ul hsc hmo,hsc]
    dsimp only [Zo] at hlive ⊢
    rw [hfb.1 (80+a) (by omega) hlive]
    change word (2^8) 12288 _ = word (2^8) 12288 _
    apply sum_congr rfl; intro i _
    dsimp only; refine congrArg (· * (2^8)^i) ?_
    set idx:=12288*k+i
    by_cases hi:idx < zw/1
    · rw [if_pos hi]; unfold Qc; rw [if_pos (by dsimp only [zw] at hi ⊢; omega)]
      have hgap:(eRaw (origin+1*idx+1) - eRaw (origin+1*idx))/25+1 ≤ 254:=by
        have hg:=eRaw_gap (j:=origin+1*idx) (s:=1) (Nat.le_add_right _ _) (by dsimp only [origin,zw] at hi ⊢; omega)
        have hd:=Nat.div_le_div_right (c:=25) hg; omega
      have hbe:=Vd (q:=25) (sz:=25) (off:=80) (a:=a) (by decide) ha (by decide)
        (by decide) (by decide) (znT (eRaw (origin+1*idx)+1) _) hgap
      simp only [Nat.one_mul] at hbe; rw [hbe]; simpa only [Nat.one_mul,Nat.add_assoc] using cellCount_eq_count (by decide:0 < 1) ha hi (by decide)
    · rw [if_neg hi]; unfold Qc; rw [if_neg (by dsimp only [zw] at hi ⊢; omega)]; simp
  · have hlive:ZO Vx (Zo 9 (105+a)) = true:=by
      have za:∀ r:Fin 27,r.val.Coprime 27 → ZO Vx (Zo 9 (105+r.val)) = true:=by decide +kernel
      exact za ⟨a,ha⟩ hc
    have hsc:scaleOf 27 = 1:=rfl
    have hmo:QC 27 = 105:=rfl
    rw [Ul hsc hmo,hsc]
    dsimp only [Zo] at hlive ⊢
    rw [hfb.1 (105+a) (by omega) hlive]
    change word (2^8) 12288 _ = word (2^8) 12288 _
    apply sum_congr rfl; intro i _
    dsimp only; refine congrArg (· * (2^8)^i) ?_
    set idx:=12288*k+i
    by_cases hi:idx < zw/1
    · rw [if_pos hi]; unfold Qc; rw [if_pos (by dsimp only [zw] at hi ⊢; omega)]
      have hgap:(eRaw (origin+1*idx+1) - eRaw (origin+1*idx))/27+1 ≤ 254:=by
        have hg:=eRaw_gap (j:=origin+1*idx) (s:=1) (Nat.le_add_right _ _) (by dsimp only [origin,zw] at hi ⊢; omega)
        have hd:=Nat.div_le_div_right (c:=27) hg; omega
      have hbe:=Vd (q:=27) (sz:=27) (off:=105) (a:=a) (by decide) ha (by decide)
        (by decide) (by decide) (znU (eRaw (origin+1*idx)+1) _) hgap
      simp only [Nat.one_mul] at hbe; rw [hbe]; simpa only [Nat.one_mul,Nat.add_assoc] using cellCount_eq_count (by decide:0 < 1) ha hi (by decide)
    · rw [if_neg hi]; unfold Qc; rw [if_neg (by dsimp only [zw] at hi ⊢; omega)]; simp
  · have hlive:ZO J9 (Zo 9 (0+a)) = true:=by
      have za:∀ r:Fin 29,r.val.Coprime 29 → ZO J9 (Zo 9 (0+r.val)) = true:=by decide +kernel
      exact za ⟨a,ha⟩ hc
    have hsc:scaleOf 29 = 2:=rfl
    have hmo:QC 29 = 0:=rfl
    rw [Ex hsc hmo,hsc]
    dsimp only [Zo] at hlive ⊢
    rw [hfb.2.1 (0+a) (by omega) hlive]
    change word (2^8) 6144 _ = word (2^8) 6144 _
    apply sum_congr rfl; intro i _
    dsimp only; refine congrArg (· * (2^8)^i) ?_
    set idx:=6144*k+i
    by_cases hi:idx < zw/2
    · rw [if_pos hi]; unfold QR; rw [if_pos (by dsimp only [zw] at hi ⊢; omega)]
      have hgap:(eRaw (origin+2*idx+2) - eRaw (origin+2*idx))/29+1 ≤ 254:=by
        have hg:=eRaw_gap (j:=origin+2*idx) (s:=2) (Nat.le_add_right _ _) (by dsimp only [origin,zw] at hi ⊢; omega)
        have hd:=Nat.div_le_div_right (c:=29) hg; omega
      have hbe:=Vd (q:=29) (sz:=29) (off:=0) (a:=a) (by decide) ha (by decide)
        (by decide) (by decide) (zn4 (eRaw (origin+2*idx)+1) _) hgap
      rw [hbe,show origin+2*idx+2 = origin+2*(idx+1) by ring]; exact cellCount_eq_count (by decide) ha hi (by decide)
    · rw [if_neg hi]; unfold QR; rw [if_neg (by dsimp only [zw] at hi ⊢; omega)]; simp
  · have hlive:ZO J9 (Zo 9 (29+a)) = true:=by
      have za:∀ r:Fin 31,r.val.Coprime 31 → ZO J9 (Zo 9 (29+r.val)) = true:=by decide +kernel
      exact za ⟨a,ha⟩ hc
    have hsc:scaleOf 31 = 2:=rfl
    have hmo:QC 31 = 29:=rfl
    rw [Ex hsc hmo,hsc]
    dsimp only [Zo] at hlive ⊢
    rw [hfb.2.1 (29+a) (by omega) hlive]
    change word (2^8) 6144 _ = word (2^8) 6144 _
    apply sum_congr rfl; intro i _
    dsimp only; refine congrArg (· * (2^8)^i) ?_
    set idx:=6144*k+i
    by_cases hi:idx < zw/2
    · rw [if_pos hi]; unfold QR; rw [if_pos (by dsimp only [zw] at hi ⊢; omega)]
      have hgap:(eRaw (origin+2*idx+2) - eRaw (origin+2*idx))/31+1 ≤ 254:=by
        have hg:=eRaw_gap (j:=origin+2*idx) (s:=2) (Nat.le_add_right _ _) (by dsimp only [origin,zw] at hi ⊢; omega)
        have hd:=Nat.div_le_div_right (c:=31) hg; omega
      have hbe:=Vd (q:=31) (sz:=31) (off:=29) (a:=a) (by decide) ha (by decide)
        (by decide) (by decide) (zn5 (eRaw (origin+2*idx)+1) _) hgap
      rw [hbe,show origin+2*idx+2 = origin+2*(idx+1) by ring]; exact cellCount_eq_count (by decide) ha hi (by decide)
    · rw [if_neg hi]; unfold QR; rw [if_neg (by dsimp only [zw] at hi ⊢; omega)]; simp
  · have hlive:ZO Vx (Zo 9 (132+a)) = true:=by
      have za:∀ r:Fin 32,r.val.Coprime 32 → ZO Vx (Zo 9 (132+r.val)) = true:=by decide +kernel
      exact za ⟨a,ha⟩ hc
    have hsc:scaleOf 32 = 1:=rfl
    have hmo:QC 32 = 132:=rfl
    rw [Ul hsc hmo,hsc]
    dsimp only [Zo] at hlive ⊢
    rw [hfb.1 (132+a) (by omega) hlive]
    change word (2^8) 12288 _ = word (2^8) 12288 _
    apply sum_congr rfl; intro i _
    dsimp only; refine congrArg (· * (2^8)^i) ?_
    set idx:=12288*k+i
    by_cases hi:idx < zw/1
    · rw [if_pos hi]; unfold Qc; rw [if_pos (by dsimp only [zw] at hi ⊢; omega)]
      have hgap:(eRaw (origin+1*idx+1) - eRaw (origin+1*idx))/32+1 ≤ 254:=by
        have hg:=eRaw_gap (j:=origin+1*idx) (s:=1) (Nat.le_add_right _ _) (by dsimp only [origin,zw] at hi ⊢; omega)
        have hd:=Nat.div_le_div_right (c:=32) hg; omega
      have hbe:=Vd (q:=32) (sz:=32) (off:=132) (a:=a) (by decide) ha (by decide)
        (by decide) (by decide) (znV (eRaw (origin+1*idx)+1) _) hgap
      simp only [Nat.one_mul] at hbe; rw [hbe]; simpa only [Nat.one_mul,Nat.add_assoc] using cellCount_eq_count (by decide:0 < 1) ha hi (by decide)
    · rw [if_neg hi]; unfold Qc; rw [if_neg (by dsimp only [zw] at hi ⊢; omega)]; simp
  · have hlive:ZO Vx (Zo 9 (164+a)) = true:=by
      have za:∀ r:Fin 33,r.val.Coprime 33 → ZO Vx (Zo 9 (164+r.val)) = true:=by decide +kernel
      exact za ⟨a,ha⟩ hc
    have hsc:scaleOf 33 = 1:=rfl
    have hmo:QC 33 = 164:=rfl
    rw [Ul hsc hmo,hsc]
    dsimp only [Zo] at hlive ⊢
    rw [hfb.1 (164+a) (by omega) hlive]
    change word (2^8) 12288 _ = word (2^8) 12288 _
    apply sum_congr rfl; intro i _
    dsimp only; refine congrArg (· * (2^8)^i) ?_
    set idx:=12288*k+i
    by_cases hi:idx < zw/1
    · rw [if_pos hi]; unfold Qc; rw [if_pos (by dsimp only [zw] at hi ⊢; omega)]
      have hgap:(eRaw (origin+1*idx+1) - eRaw (origin+1*idx))/33+1 ≤ 254:=by
        have hg:=eRaw_gap (j:=origin+1*idx) (s:=1) (Nat.le_add_right _ _) (by dsimp only [origin,zw] at hi ⊢; omega)
        have hd:=Nat.div_le_div_right (c:=33) hg; omega
      have hbe:=Vd (q:=33) (sz:=33) (off:=164) (a:=a) (by decide) ha (by decide)
        (by decide) (by decide) (znW (eRaw (origin+1*idx)+1) _) hgap
      simp only [Nat.one_mul] at hbe; rw [hbe]; simpa only [Nat.one_mul,Nat.add_assoc] using cellCount_eq_count (by decide:0 < 1) ha hi (by decide)
    · rw [if_neg hi]; unfold Qc; rw [if_neg (by dsimp only [zw] at hi ⊢; omega)]; simp
  · have hlive:ZO J9 (Zo 9 (60+a)) = true:=by
      have za:∀ r:Fin 35,r.val.Coprime 35 → ZO J9 (Zo 9 (60+r.val)) = true:=by decide +kernel
      exact za ⟨a,ha⟩ hc
    have hsc:scaleOf 35 = 2:=rfl
    have hmo:QC 35 = 60:=rfl
    rw [Ex hsc hmo,hsc]
    dsimp only [Zo] at hlive ⊢
    rw [hfb.2.1 (60+a) (by omega) hlive]
    change word (2^8) 6144 _ = word (2^8) 6144 _
    apply sum_congr rfl; intro i _
    dsimp only; refine congrArg (· * (2^8)^i) ?_
    set idx:=6144*k+i
    by_cases hi:idx < zw/2
    · rw [if_pos hi]; unfold QR; rw [if_pos (by dsimp only [zw] at hi ⊢; omega)]
      have hgap:(eRaw (origin+2*idx+2) - eRaw (origin+2*idx))/35+1 ≤ 254:=by
        have hg:=eRaw_gap (j:=origin+2*idx) (s:=2) (Nat.le_add_right _ _) (by dsimp only [origin,zw] at hi ⊢; omega)
        have hd:=Nat.div_le_div_right (c:=35) hg; omega
      have hbe:=Vd (q:=35) (sz:=35) (off:=60) (a:=a) (by decide) ha (by decide)
        (by decide) (by decide) (zn6 (eRaw (origin+2*idx)+1) _) hgap
      rw [hbe,show origin+2*idx+2 = origin+2*(idx+1) by ring]; exact cellCount_eq_count (by decide) ha hi (by decide)
    · rw [if_neg hi]; unfold QR; rw [if_neg (by dsimp only [zw] at hi ⊢; omega)]; simp
  · have hlive:ZO Vx (Zo 9 (197+a)) = true:=by
      have za:∀ r:Fin 36,r.val.Coprime 36 → ZO Vx (Zo 9 (197+r.val)) = true:=by decide +kernel
      exact za ⟨a,ha⟩ hc
    have hsc:scaleOf 36 = 1:=rfl
    have hmo:QC 36 = 197:=rfl
    rw [Ul hsc hmo,hsc]
    dsimp only [Zo] at hlive ⊢
    rw [hfb.1 (197+a) (by omega) hlive]
    change word (2^8) 12288 _ = word (2^8) 12288 _
    apply sum_congr rfl; intro i _
    dsimp only; refine congrArg (· * (2^8)^i) ?_
    set idx:=12288*k+i
    by_cases hi:idx < zw/1
    · rw [if_pos hi]; unfold Qc; rw [if_pos (by dsimp only [zw] at hi ⊢; omega)]
      have hgap:(eRaw (origin+1*idx+1) - eRaw (origin+1*idx))/36+1 ≤ 254:=by
        have hg:=eRaw_gap (j:=origin+1*idx) (s:=1) (Nat.le_add_right _ _) (by dsimp only [origin,zw] at hi ⊢; omega)
        have hd:=Nat.div_le_div_right (c:=36) hg; omega
      have hbe:=Vd (q:=36) (sz:=36) (off:=197) (a:=a) (by decide) ha (by decide)
        (by decide) (by decide) (znX (eRaw (origin+1*idx)+1) _) hgap
      simp only [Nat.one_mul] at hbe; rw [hbe]; simpa only [Nat.one_mul,Nat.add_assoc] using cellCount_eq_count (by decide:0 < 1) ha hi (by decide)
    · rw [if_neg hi]; unfold Qc; rw [if_neg (by dsimp only [zw] at hi ⊢; omega)]; simp
  · have hlive:ZO Jp (Zo 9 (0+a)) = true:=by
      have za:∀ r:Fin 37,r.val.Coprime 37 → ZO Jp (Zo 9 (0+r.val)) = true:=by decide +kernel
      exact za ⟨a,ha⟩ hc
    have hsc:scaleOf 37 = 3:=rfl
    have hmo:QC 37 = 0:=rfl
    rw [Fe hsc hmo,hsc]
    dsimp only [Zo] at hlive ⊢
    rw [hfb.2.2.1 (0+a) (by omega) hlive]
    change word (2^8) 4096 _ = word (2^8) 4096 _
    apply sum_congr rfl; intro i _
    dsimp only; refine congrArg (· * (2^8)^i) ?_
    set idx:=4096*k+i
    by_cases hi:idx < zw/3
    · rw [if_pos hi]; unfold Vp; rw [if_pos (by dsimp only [zw] at hi ⊢; omega)]
      have hgap:(eRaw (origin+3*idx+3) - eRaw (origin+3*idx))/37+1 ≤ 254:=by
        have hg:=eRaw_gap (j:=origin+3*idx) (s:=3) (Nat.le_add_right _ _) (by dsimp only [origin,zw] at hi ⊢; omega)
        have hd:=Nat.div_le_div_right (c:=37) hg; omega
      have hbe:=Vd (q:=37) (sz:=37) (off:=0) (a:=a) (by decide) ha (by decide)
        (by decide) (by decide) (zod (eRaw (origin+3*idx)+1) _) hgap
      rw [hbe,show origin+3*idx+3 = origin+3*(idx+1) by ring]; exact cellCount_eq_count (by decide) ha hi (by decide)
    · rw [if_neg hi]; unfold Vp; rw [if_neg (by dsimp only [zw] at hi ⊢; omega)]; simp
  · have hlive:ZO J9 (Zo 9 (95+a)) = true:=by
      have za:∀ r:Fin 39,r.val.Coprime 39 → ZO J9 (Zo 9 (95+r.val)) = true:=by decide +kernel
      exact za ⟨a,ha⟩ hc
    have hsc:scaleOf 39 = 2:=rfl
    have hmo:QC 39 = 95:=rfl
    rw [Ex hsc hmo,hsc]
    dsimp only [Zo] at hlive ⊢
    rw [hfb.2.1 (95+a) (by omega) hlive]
    change word (2^8) 6144 _ = word (2^8) 6144 _
    apply sum_congr rfl; intro i _
    dsimp only; refine congrArg (· * (2^8)^i) ?_
    set idx:=6144*k+i
    by_cases hi:idx < zw/2
    · rw [if_pos hi]; unfold QR; rw [if_pos (by dsimp only [zw] at hi ⊢; omega)]
      have hgap:(eRaw (origin+2*idx+2) - eRaw (origin+2*idx))/39+1 ≤ 254:=by
        have hg:=eRaw_gap (j:=origin+2*idx) (s:=2) (Nat.le_add_right _ _) (by dsimp only [origin,zw] at hi ⊢; omega)
        have hd:=Nat.div_le_div_right (c:=39) hg; omega
      have hbe:=Vd (q:=39) (sz:=39) (off:=95) (a:=a) (by decide) ha (by decide)
        (by decide) (by decide) (zn7 (eRaw (origin+2*idx)+1) _) hgap
      rw [hbe,show origin+2*idx+2 = origin+2*(idx+1) by ring]; exact cellCount_eq_count (by decide) ha hi (by decide)
    · rw [if_neg hi]; unfold QR; rw [if_neg (by dsimp only [zw] at hi ⊢; omega)]; simp
  · have hlive:ZO Vx (Zo 9 (233+a)) = true:=by
      have za:∀ r:Fin 40,r.val.Coprime 40 → ZO Vx (Zo 9 (233+r.val)) = true:=by decide +kernel
      exact za ⟨a,ha⟩ hc
    have hsc:scaleOf 40 = 1:=rfl
    have hmo:QC 40 = 233:=rfl
    rw [Ul hsc hmo,hsc]
    dsimp only [Zo] at hlive ⊢
    rw [hfb.1 (233+a) (by omega) hlive]
    change word (2^8) 12288 _ = word (2^8) 12288 _
    apply sum_congr rfl; intro i _
    dsimp only; refine congrArg (· * (2^8)^i) ?_
    set idx:=12288*k+i
    by_cases hi:idx < zw/1
    · rw [if_pos hi]; unfold Qc; rw [if_pos (by dsimp only [zw] at hi ⊢; omega)]
      have hgap:(eRaw (origin+1*idx+1) - eRaw (origin+1*idx))/40+1 ≤ 254:=by
        have hg:=eRaw_gap (j:=origin+1*idx) (s:=1) (Nat.le_add_right _ _) (by dsimp only [origin,zw] at hi ⊢; omega)
        have hd:=Nat.div_le_div_right (c:=40) hg; omega
      have hbe:=Vd (q:=40) (sz:=40) (off:=233) (a:=a) (by decide) ha (by decide)
        (by decide) (by decide) (znY (eRaw (origin+1*idx)+1) _) hgap
      simp only [Nat.one_mul] at hbe; rw [hbe]; simpa only [Nat.one_mul,Nat.add_assoc] using cellCount_eq_count (by decide:0 < 1) ha hi (by decide)
    · rw [if_neg hi]; unfold Qc; rw [if_neg (by dsimp only [zw] at hi ⊢; omega)]; simp
  · have hlive:ZO Jp (Zo 9 (37+a)) = true:=by
      have za:∀ r:Fin 41,r.val.Coprime 41 → ZO Jp (Zo 9 (37+r.val)) = true:=by decide +kernel
      exact za ⟨a,ha⟩ hc
    have hsc:scaleOf 41 = 3:=rfl
    have hmo:QC 41 = 37:=rfl
    rw [Fe hsc hmo,hsc]
    dsimp only [Zo] at hlive ⊢
    rw [hfb.2.2.1 (37+a) (by omega) hlive]
    change word (2^8) 4096 _ = word (2^8) 4096 _
    apply sum_congr rfl; intro i _
    dsimp only; refine congrArg (· * (2^8)^i) ?_
    set idx:=4096*k+i
    by_cases hi:idx < zw/3
    · rw [if_pos hi]; unfold Vp; rw [if_pos (by dsimp only [zw] at hi ⊢; omega)]
      have hgap:(eRaw (origin+3*idx+3) - eRaw (origin+3*idx))/41+1 ≤ 254:=by
        have hg:=eRaw_gap (j:=origin+3*idx) (s:=3) (Nat.le_add_right _ _) (by dsimp only [origin,zw] at hi ⊢; omega)
        have hd:=Nat.div_le_div_right (c:=41) hg; omega
      have hbe:=Vd (q:=41) (sz:=41) (off:=37) (a:=a) (by decide) ha (by decide)
        (by decide) (by decide) (zoe (eRaw (origin+3*idx)+1) _) hgap
      rw [hbe,show origin+3*idx+3 = origin+3*(idx+1) by ring]; exact cellCount_eq_count (by decide) ha hi (by decide)
    · rw [if_neg hi]; unfold Vp; rw [if_neg (by dsimp only [zw] at hi ⊢; omega)]; simp
  · have hlive:ZO Jp (Zo 9 (78+a)) = true:=by
      have za:∀ r:Fin 43,r.val.Coprime 43 → ZO Jp (Zo 9 (78+r.val)) = true:=by decide +kernel
      exact za ⟨a,ha⟩ hc
    have hsc:scaleOf 43 = 3:=rfl
    have hmo:QC 43 = 78:=rfl
    rw [Fe hsc hmo,hsc]
    dsimp only [Zo] at hlive ⊢
    rw [hfb.2.2.1 (78+a) (by omega) hlive]
    change word (2^8) 4096 _ = word (2^8) 4096 _
    apply sum_congr rfl; intro i _
    dsimp only; refine congrArg (· * (2^8)^i) ?_
    set idx:=4096*k+i
    by_cases hi:idx < zw/3
    · rw [if_pos hi]; unfold Vp; rw [if_pos (by dsimp only [zw] at hi ⊢; omega)]
      have hgap:(eRaw (origin+3*idx+3) - eRaw (origin+3*idx))/43+1 ≤ 254:=by
        have hg:=eRaw_gap (j:=origin+3*idx) (s:=3) (Nat.le_add_right _ _) (by dsimp only [origin,zw] at hi ⊢; omega)
        have hd:=Nat.div_le_div_right (c:=43) hg; omega
      have hbe:=Vd (q:=43) (sz:=43) (off:=78) (a:=a) (by decide) ha (by decide)
        (by decide) (by decide) (zof (eRaw (origin+3*idx)+1) _) hgap
      rw [hbe,show origin+3*idx+3 = origin+3*(idx+1) by ring]; exact cellCount_eq_count (by decide) ha hi (by decide)
    · rw [if_neg hi]; unfold Vp; rw [if_neg (by dsimp only [zw] at hi ⊢; omega)]; simp
  · have hlive:ZO Vx (Zo 9 (273+a)) = true:=by
      have za:∀ r:Fin 44,r.val.Coprime 44 → ZO Vx (Zo 9 (273+r.val)) = true:=by decide +kernel
      exact za ⟨a,ha⟩ hc
    have hsc:scaleOf 44 = 1:=rfl
    have hmo:QC 44 = 273:=rfl
    rw [Ul hsc hmo,hsc]
    dsimp only [Zo] at hlive ⊢
    rw [hfb.1 (273+a) (by omega) hlive]
    change word (2^8) 12288 _ = word (2^8) 12288 _
    apply sum_congr rfl; intro i _
    dsimp only; refine congrArg (· * (2^8)^i) ?_
    set idx:=12288*k+i
    by_cases hi:idx < zw/1
    · rw [if_pos hi]; unfold Qc; rw [if_pos (by dsimp only [zw] at hi ⊢; omega)]
      have hgap:(eRaw (origin+1*idx+1) - eRaw (origin+1*idx))/44+1 ≤ 254:=by
        have hg:=eRaw_gap (j:=origin+1*idx) (s:=1) (Nat.le_add_right _ _) (by dsimp only [origin,zw] at hi ⊢; omega)
        have hd:=Nat.div_le_div_right (c:=44) hg; omega
      have hbe:=Vd (q:=44) (sz:=44) (off:=273) (a:=a) (by decide) ha (by decide)
        (by decide) (by decide) (znZ (eRaw (origin+1*idx)+1) _) hgap
      simp only [Nat.one_mul] at hbe; rw [hbe]; simpa only [Nat.one_mul,Nat.add_assoc] using cellCount_eq_count (by decide:0 < 1) ha hi (by decide)
    · rw [if_neg hi]; unfold Qc; rw [if_neg (by dsimp only [zw] at hi ⊢; omega)]; simp
  · have hlive:ZO J9 (Zo 9 (134+a)) = true:=by
      have za:∀ r:Fin 45,r.val.Coprime 45 → ZO J9 (Zo 9 (134+r.val)) = true:=by decide +kernel
      exact za ⟨a,ha⟩ hc
    have hsc:scaleOf 45 = 2:=rfl
    have hmo:QC 45 = 134:=rfl
    rw [Ex hsc hmo,hsc]
    dsimp only [Zo] at hlive ⊢
    rw [hfb.2.1 (134+a) (by omega) hlive]
    change word (2^8) 6144 _ = word (2^8) 6144 _
    apply sum_congr rfl; intro i _
    dsimp only; refine congrArg (· * (2^8)^i) ?_
    set idx:=6144*k+i
    by_cases hi:idx < zw/2
    · rw [if_pos hi]; unfold QR; rw [if_pos (by dsimp only [zw] at hi ⊢; omega)]
      have hgap:(eRaw (origin+2*idx+2) - eRaw (origin+2*idx))/45+1 ≤ 254:=by
        have hg:=eRaw_gap (j:=origin+2*idx) (s:=2) (Nat.le_add_right _ _) (by dsimp only [origin,zw] at hi ⊢; omega)
        have hd:=Nat.div_le_div_right (c:=45) hg; omega
      have hbe:=Vd (q:=45) (sz:=45) (off:=134) (a:=a) (by decide) ha (by decide)
        (by decide) (by decide) (zn8 (eRaw (origin+2*idx)+1) _) hgap
      rw [hbe,show origin+2*idx+2 = origin+2*(idx+1) by ring]; exact cellCount_eq_count (by decide) ha hi (by decide)
    · rw [if_neg hi]; unfold QR; rw [if_neg (by dsimp only [zw] at hi ⊢; omega)]; simp
  · have hlive:ZO Jp (Zo 9 (121+a)) = true:=by
      have za:∀ r:Fin 47,r.val.Coprime 47 → ZO Jp (Zo 9 (121+r.val)) = true:=by decide +kernel
      exact za ⟨a,ha⟩ hc
    have hsc:scaleOf 47 = 3:=rfl
    have hmo:QC 47 = 121:=rfl
    rw [Fe hsc hmo,hsc]
    dsimp only [Zo] at hlive ⊢
    rw [hfb.2.2.1 (121+a) (by omega) hlive]
    change word (2^8) 4096 _ = word (2^8) 4096 _
    apply sum_congr rfl; intro i _
    dsimp only; refine congrArg (· * (2^8)^i) ?_
    set idx:=4096*k+i
    by_cases hi:idx < zw/3
    · rw [if_pos hi]; unfold Vp; rw [if_pos (by dsimp only [zw] at hi ⊢; omega)]
      have hgap:(eRaw (origin+3*idx+3) - eRaw (origin+3*idx))/47+1 ≤ 254:=by
        have hg:=eRaw_gap (j:=origin+3*idx) (s:=3) (Nat.le_add_right _ _) (by dsimp only [origin,zw] at hi ⊢; omega)
        have hd:=Nat.div_le_div_right (c:=47) hg; omega
      have hbe:=Vd (q:=47) (sz:=47) (off:=121) (a:=a) (by decide) ha (by decide)
        (by decide) (by decide) (zog (eRaw (origin+3*idx)+1) _) hgap
      rw [hbe,show origin+3*idx+3 = origin+3*(idx+1) by ring]; exact cellCount_eq_count (by decide) ha hi (by decide)
    · rw [if_neg hi]; unfold Vp; rw [if_neg (by dsimp only [zw] at hi ⊢; omega)]; simp
  · have hlive:ZO Vx (Zo 9 (317+a)) = true:=by
      have za:∀ r:Fin 48,r.val.Coprime 48 → ZO Vx (Zo 9 (317+r.val)) = true:=by decide +kernel
      exact za ⟨a,ha⟩ hc
    have hsc:scaleOf 48 = 1:=rfl
    have hmo:QC 48 = 317:=rfl
    rw [Ul hsc hmo,hsc]
    dsimp only [Zo] at hlive ⊢
    rw [hfb.1 (317+a) (by omega) hlive]
    change word (2^8) 12288 _ = word (2^8) 12288 _
    apply sum_congr rfl; intro i _
    dsimp only; refine congrArg (· * (2^8)^i) ?_
    set idx:=12288*k+i
    by_cases hi:idx < zw/1
    · rw [if_pos hi]; unfold Qc; rw [if_pos (by dsimp only [zw] at hi ⊢; omega)]
      have hgap:(eRaw (origin+1*idx+1) - eRaw (origin+1*idx))/48+1 ≤ 254:=by
        have hg:=eRaw_gap (j:=origin+1*idx) (s:=1) (Nat.le_add_right _ _) (by dsimp only [origin,zw] at hi ⊢; omega)
        have hd:=Nat.div_le_div_right (c:=48) hg; omega
      have hbe:=Vd (q:=48) (sz:=48) (off:=317) (a:=a) (by decide) ha (by decide)
        (by decide) (by decide) (zn0 (eRaw (origin+1*idx)+1) _) hgap
      simp only [Nat.one_mul] at hbe; rw [hbe]; simpa only [Nat.one_mul,Nat.add_assoc] using cellCount_eq_count (by decide:0 < 1) ha hi (by decide)
    · rw [if_neg hi]; unfold Qc; rw [if_neg (by dsimp only [zw] at hi ⊢; omega)]; simp
  · have hlive:ZO Jp (Zo 9 (168+a)) = true:=by
      have za:∀ r:Fin 49,r.val.Coprime 49 → ZO Jp (Zo 9 (168+r.val)) = true:=by decide +kernel
      exact za ⟨a,ha⟩ hc
    have hsc:scaleOf 49 = 3:=rfl
    have hmo:QC 49 = 168:=rfl
    rw [Fe hsc hmo,hsc]
    dsimp only [Zo] at hlive ⊢
    rw [hfb.2.2.1 (168+a) (by omega) hlive]
    change word (2^8) 4096 _ = word (2^8) 4096 _
    apply sum_congr rfl; intro i _
    dsimp only; refine congrArg (· * (2^8)^i) ?_
    set idx:=4096*k+i
    by_cases hi:idx < zw/3
    · rw [if_pos hi]; unfold Vp; rw [if_pos (by dsimp only [zw] at hi ⊢; omega)]
      have hgap:(eRaw (origin+3*idx+3) - eRaw (origin+3*idx))/49+1 ≤ 254:=by
        have hg:=eRaw_gap (j:=origin+3*idx) (s:=3) (Nat.le_add_right _ _) (by dsimp only [origin,zw] at hi ⊢; omega)
        have hd:=Nat.div_le_div_right (c:=49) hg; omega
      have hbe:=Vd (q:=49) (sz:=49) (off:=168) (a:=a) (by decide) ha (by decide)
        (by decide) (by decide) (zoh (eRaw (origin+3*idx)+1) _) hgap
      rw [hbe,show origin+3*idx+3 = origin+3*(idx+1) by ring]; exact cellCount_eq_count (by decide) ha hi (by decide)
    · rw [if_neg hi]; unfold Vp; rw [if_neg (by dsimp only [zw] at hi ⊢; omega)]; simp
  · have hlive:ZO Jp (Zo 9 (217+a)) = true:=by
      have za:∀ r:Fin 51,r.val.Coprime 51 → ZO Jp (Zo 9 (217+r.val)) = true:=by decide +kernel
      exact za ⟨a,ha⟩ hc
    have hsc:scaleOf 51 = 3:=rfl
    have hmo:QC 51 = 217:=rfl
    rw [Fe hsc hmo,hsc]
    dsimp only [Zo] at hlive ⊢
    rw [hfb.2.2.1 (217+a) (by omega) hlive]
    change word (2^8) 4096 _ = word (2^8) 4096 _
    apply sum_congr rfl; intro i _
    dsimp only; refine congrArg (· * (2^8)^i) ?_
    set idx:=4096*k+i
    by_cases hi:idx < zw/3
    · rw [if_pos hi]; unfold Vp; rw [if_pos (by dsimp only [zw] at hi ⊢; omega)]
      have hgap:(eRaw (origin+3*idx+3) - eRaw (origin+3*idx))/51+1 ≤ 254:=by
        have hg:=eRaw_gap (j:=origin+3*idx) (s:=3) (Nat.le_add_right _ _) (by dsimp only [origin,zw] at hi ⊢; omega)
        have hd:=Nat.div_le_div_right (c:=51) hg; omega
      have hbe:=Vd (q:=51) (sz:=51) (off:=217) (a:=a) (by decide) ha (by decide)
        (by decide) (by decide) (zoi (eRaw (origin+3*idx)+1) _) hgap
      rw [hbe,show origin+3*idx+3 = origin+3*(idx+1) by ring]; exact cellCount_eq_count (by decide) ha hi (by decide)
    · rw [if_neg hi]; unfold Vp; rw [if_neg (by dsimp only [zw] at hi ⊢; omega)]; simp
  · have hlive:ZO J9 (Zo 9 (179+a)) = true:=by
      have za:∀ r:Fin 52,r.val.Coprime 52 → ZO J9 (Zo 9 (179+r.val)) = true:=by decide +kernel
      exact za ⟨a,ha⟩ hc
    have hsc:scaleOf 52 = 2:=rfl
    have hmo:QC 52 = 179:=rfl
    rw [Ex hsc hmo,hsc]
    dsimp only [Zo] at hlive ⊢
    rw [hfb.2.1 (179+a) (by omega) hlive]
    change word (2^8) 6144 _ = word (2^8) 6144 _
    apply sum_congr rfl; intro i _
    dsimp only; refine congrArg (· * (2^8)^i) ?_
    set idx:=6144*k+i
    by_cases hi:idx < zw/2
    · rw [if_pos hi]; unfold QR; rw [if_pos (by dsimp only [zw] at hi ⊢; omega)]
      have hgap:(eRaw (origin+2*idx+2) - eRaw (origin+2*idx))/52+1 ≤ 254:=by
        have hg:=eRaw_gap (j:=origin+2*idx) (s:=2) (Nat.le_add_right _ _) (by dsimp only [origin,zw] at hi ⊢; omega)
        have hd:=Nat.div_le_div_right (c:=52) hg; omega
      have hbe:=Vd (q:=52) (sz:=52) (off:=179) (a:=a) (by decide) ha (by decide)
        (by decide) (by decide) (zn9 (eRaw (origin+2*idx)+1) _) hgap
      rw [hbe,show origin+2*idx+2 = origin+2*(idx+1) by ring]; exact cellCount_eq_count (by decide) ha hi (by decide)
    · rw [if_neg hi]; unfold QR; rw [if_neg (by dsimp only [zw] at hi ⊢; omega)]; simp
  · have hlive:ZO Um (Zo 9 (0+a)) = true:=by
      have za:∀ r:Fin 53,r.val.Coprime 53 → ZO Um (Zo 9 (0+r.val)) = true:=by decide +kernel
      exact za ⟨a,ha⟩ hc
    have hsc:scaleOf 53 = 4:=rfl
    have hmo:QC 53 = 0:=rfl
    rw [zca hsc hmo,hsc]
    dsimp only [Zo] at hlive ⊢
    rw [hfb.2.2.2 (0+a) (by omega) hlive]
    change word (2^8) 3072 _ = word (2^8) 3072 _
    apply sum_congr rfl; intro i _
    dsimp only; refine congrArg (· * (2^8)^i) ?_
    set idx:=3072*k+i
    by_cases hi:idx < zw/4
    · rw [if_pos hi]; unfold Vq; rw [if_pos (by dsimp only [zw] at hi ⊢; omega)]
      have hgap:(eRaw (origin+4*idx+4) - eRaw (origin+4*idx))/53+1 ≤ 254:=by
        have hg:=eRaw_gap (j:=origin+4*idx) (s:=4) (Nat.le_add_right _ _) (by dsimp only [origin,zw] at hi ⊢; omega)
        have hd:=Nat.div_le_div_right (c:=53) hg; omega
      have hbe:=Vd (q:=53) (sz:=53) (off:=0) (a:=a) (by decide) ha (by decide)
        (by decide) (by decide) (zoo (eRaw (origin+4*idx)+1) _) hgap
      rw [hbe,show origin+4*idx+4 = origin+4*(idx+1) by ring]; exact cellCount_eq_count (by decide) ha hi (by decide)
    · rw [if_neg hi]; unfold Vq; rw [if_neg (by dsimp only [zw] at hi ⊢; omega)]; simp
  · have hlive:ZO Jp (Zo 9 (268+a)) = true:=by
      have za:∀ r:Fin 55,r.val.Coprime 55 → ZO Jp (Zo 9 (268+r.val)) = true:=by decide +kernel
      exact za ⟨a,ha⟩ hc
    have hsc:scaleOf 55 = 3:=rfl
    have hmo:QC 55 = 268:=rfl
    rw [Fe hsc hmo,hsc]
    dsimp only [Zo] at hlive ⊢
    rw [hfb.2.2.1 (268+a) (by omega) hlive]
    change word (2^8) 4096 _ = word (2^8) 4096 _
    apply sum_congr rfl; intro i _
    dsimp only; refine congrArg (· * (2^8)^i) ?_
    set idx:=4096*k+i
    by_cases hi:idx < zw/3
    · rw [if_pos hi]; unfold Vp; rw [if_pos (by dsimp only [zw] at hi ⊢; omega)]
      have hgap:(eRaw (origin+3*idx+3) - eRaw (origin+3*idx))/55+1 ≤ 254:=by
        have hg:=eRaw_gap (j:=origin+3*idx) (s:=3) (Nat.le_add_right _ _) (by dsimp only [origin,zw] at hi ⊢; omega)
        have hd:=Nat.div_le_div_right (c:=55) hg; omega
      have hbe:=Vd (q:=55) (sz:=55) (off:=268) (a:=a) (by decide) ha (by decide)
        (by decide) (by decide) (zoj (eRaw (origin+3*idx)+1) _) hgap
      rw [hbe,show origin+3*idx+3 = origin+3*(idx+1) by ring]; exact cellCount_eq_count (by decide) ha hi (by decide)
    · rw [if_neg hi]; unfold Vp; rw [if_neg (by dsimp only [zw] at hi ⊢; omega)]; simp
  · have hlive:ZO Vx (Zo 9 (365+a)) = true:=by
      have za:∀ r:Fin 56,r.val.Coprime 56 → ZO Vx (Zo 9 (365+r.val)) = true:=by decide +kernel
      exact za ⟨a,ha⟩ hc
    have hsc:scaleOf 56 = 1:=rfl
    have hmo:QC 56 = 365:=rfl
    rw [Ul hsc hmo,hsc]
    dsimp only [Zo] at hlive ⊢
    rw [hfb.1 (365+a) (by omega) hlive]
    change word (2^8) 12288 _ = word (2^8) 12288 _
    apply sum_congr rfl; intro i _
    dsimp only; refine congrArg (· * (2^8)^i) ?_
    set idx:=12288*k+i
    by_cases hi:idx < zw/1
    · rw [if_pos hi]; unfold Qc; rw [if_pos (by dsimp only [zw] at hi ⊢; omega)]
      have hgap:(eRaw (origin+1*idx+1) - eRaw (origin+1*idx))/56+1 ≤ 254:=by
        have hg:=eRaw_gap (j:=origin+1*idx) (s:=1) (Nat.le_add_right _ _) (by dsimp only [origin,zw] at hi ⊢; omega)
        have hd:=Nat.div_le_div_right (c:=56) hg; omega
      have hbe:=Vd (q:=56) (sz:=56) (off:=365) (a:=a) (by decide) ha (by decide)
        (by decide) (by decide) (zn1 (eRaw (origin+1*idx)+1) _) hgap
      simp only [Nat.one_mul] at hbe; rw [hbe]; simpa only [Nat.one_mul,Nat.add_assoc] using cellCount_eq_count (by decide:0 < 1) ha hi (by decide)
    · rw [if_neg hi]; unfold Qc; rw [if_neg (by dsimp only [zw] at hi ⊢; omega)]; simp
  · have hlive:ZO Jp (Zo 9 (323+a)) = true:=by
      have za:∀ r:Fin 57,r.val.Coprime 57 → ZO Jp (Zo 9 (323+r.val)) = true:=by decide +kernel
      exact za ⟨a,ha⟩ hc
    have hsc:scaleOf 57 = 3:=rfl
    have hmo:QC 57 = 323:=rfl
    rw [Fe hsc hmo,hsc]
    dsimp only [Zo] at hlive ⊢
    rw [hfb.2.2.1 (323+a) (by omega) hlive]
    change word (2^8) 4096 _ = word (2^8) 4096 _
    apply sum_congr rfl; intro i _
    dsimp only; refine congrArg (· * (2^8)^i) ?_
    set idx:=4096*k+i
    by_cases hi:idx < zw/3
    · rw [if_pos hi]; unfold Vp; rw [if_pos (by dsimp only [zw] at hi ⊢; omega)]
      have hgap:(eRaw (origin+3*idx+3) - eRaw (origin+3*idx))/57+1 ≤ 254:=by
        have hg:=eRaw_gap (j:=origin+3*idx) (s:=3) (Nat.le_add_right _ _) (by dsimp only [origin,zw] at hi ⊢; omega)
        have hd:=Nat.div_le_div_right (c:=57) hg; omega
      have hbe:=Vd (q:=57) (sz:=57) (off:=323) (a:=a) (by decide) ha (by decide)
        (by decide) (by decide) (zok (eRaw (origin+3*idx)+1) _) hgap
      rw [hbe,show origin+3*idx+3 = origin+3*(idx+1) by ring]; exact cellCount_eq_count (by decide) ha hi (by decide)
    · rw [if_neg hi]; unfold Vp; rw [if_neg (by dsimp only [zw] at hi ⊢; omega)]; simp
  · have hlive:ZO Um (Zo 9 (53+a)) = true:=by
      have za:∀ r:Fin 59,r.val.Coprime 59 → ZO Um (Zo 9 (53+r.val)) = true:=by decide +kernel
      exact za ⟨a,ha⟩ hc
    have hsc:scaleOf 59 = 4:=rfl
    have hmo:QC 59 = 53:=rfl
    rw [zca hsc hmo,hsc]
    dsimp only [Zo] at hlive ⊢
    rw [hfb.2.2.2 (53+a) (by omega) hlive]
    change word (2^8) 3072 _ = word (2^8) 3072 _
    apply sum_congr rfl; intro i _
    dsimp only; refine congrArg (· * (2^8)^i) ?_
    set idx:=3072*k+i
    by_cases hi:idx < zw/4
    · rw [if_pos hi]; unfold Vq; rw [if_pos (by dsimp only [zw] at hi ⊢; omega)]
      have hgap:(eRaw (origin+4*idx+4) - eRaw (origin+4*idx))/59+1 ≤ 254:=by
        have hg:=eRaw_gap (j:=origin+4*idx) (s:=4) (Nat.le_add_right _ _) (by dsimp only [origin,zw] at hi ⊢; omega)
        have hd:=Nat.div_le_div_right (c:=59) hg; omega
      have hbe:=Vd (q:=59) (sz:=59) (off:=53) (a:=a) (by decide) ha (by decide)
        (by decide) (by decide) (zop (eRaw (origin+4*idx)+1) _) hgap
      rw [hbe,show origin+4*idx+4 = origin+4*(idx+1) by ring]; exact cellCount_eq_count (by decide) ha hi (by decide)
    · rw [if_neg hi]; unfold Vq; rw [if_neg (by dsimp only [zw] at hi ⊢; omega)]; simp
  · have hlive:ZO Vx (Zo 9 (421+a)) = true:=by
      have za:∀ r:Fin 60,r.val.Coprime 60 → ZO Vx (Zo 9 (421+r.val)) = true:=by decide +kernel
      exact za ⟨a,ha⟩ hc
    have hsc:scaleOf 60 = 1:=rfl
    have hmo:QC 60 = 421:=rfl
    rw [Ul hsc hmo,hsc]
    dsimp only [Zo] at hlive ⊢
    rw [hfb.1 (421+a) (by omega) hlive]
    change word (2^8) 12288 _ = word (2^8) 12288 _
    apply sum_congr rfl; intro i _
    dsimp only; refine congrArg (· * (2^8)^i) ?_
    set idx:=12288*k+i
    by_cases hi:idx < zw/1
    · rw [if_pos hi]; unfold Qc; rw [if_pos (by dsimp only [zw] at hi ⊢; omega)]
      have hgap:(eRaw (origin+1*idx+1) - eRaw (origin+1*idx))/60+1 ≤ 254:=by
        have hg:=eRaw_gap (j:=origin+1*idx) (s:=1) (Nat.le_add_right _ _) (by dsimp only [origin,zw] at hi ⊢; omega)
        have hd:=Nat.div_le_div_right (c:=60) hg; omega
      have hbe:=Vd (q:=60) (sz:=60) (off:=421) (a:=a) (by decide) ha (by decide)
        (by decide) (by decide) (zn2 (eRaw (origin+1*idx)+1) _) hgap
      simp only [Nat.one_mul] at hbe; rw [hbe]; simpa only [Nat.one_mul,Nat.add_assoc] using cellCount_eq_count (by decide:0 < 1) ha hi (by decide)
    · rw [if_neg hi]; unfold Qc; rw [if_neg (by dsimp only [zw] at hi ⊢; omega)]; simp
  · have hlive:ZO Um (Zo 9 (112+a)) = true:=by
      have za:∀ r:Fin 61,r.val.Coprime 61 → ZO Um (Zo 9 (112+r.val)) = true:=by decide +kernel
      exact za ⟨a,ha⟩ hc
    have hsc:scaleOf 61 = 4:=rfl
    have hmo:QC 61 = 112:=rfl
    rw [zca hsc hmo,hsc]
    dsimp only [Zo] at hlive ⊢
    rw [hfb.2.2.2 (112+a) (by omega) hlive]
    change word (2^8) 3072 _ = word (2^8) 3072 _
    apply sum_congr rfl; intro i _
    dsimp only; refine congrArg (· * (2^8)^i) ?_
    set idx:=3072*k+i
    by_cases hi:idx < zw/4
    · rw [if_pos hi]; unfold Vq; rw [if_pos (by dsimp only [zw] at hi ⊢; omega)]
      have hgap:(eRaw (origin+4*idx+4) - eRaw (origin+4*idx))/61+1 ≤ 254:=by
        have hg:=eRaw_gap (j:=origin+4*idx) (s:=4) (Nat.le_add_right _ _) (by dsimp only [origin,zw] at hi ⊢; omega)
        have hd:=Nat.div_le_div_right (c:=61) hg; omega
      have hbe:=Vd (q:=61) (sz:=61) (off:=112) (a:=a) (by decide) ha (by decide)
        (by decide) (by decide) (zoq (eRaw (origin+4*idx)+1) _) hgap
      rw [hbe,show origin+4*idx+4 = origin+4*(idx+1) by ring]; exact cellCount_eq_count (by decide) ha hi (by decide)
    · rw [if_neg hi]; unfold Vq; rw [if_neg (by dsimp only [zw] at hi ⊢; omega)]; simp
  · have hlive:ZO Jp (Zo 9 (380+a)) = true:=by
      have za:∀ r:Fin 63,r.val.Coprime 63 → ZO Jp (Zo 9 (380+r.val)) = true:=by decide +kernel
      exact za ⟨a,ha⟩ hc
    have hsc:scaleOf 63 = 3:=rfl
    have hmo:QC 63 = 380:=rfl
    rw [Fe hsc hmo,hsc]
    dsimp only [Zo] at hlive ⊢
    rw [hfb.2.2.1 (380+a) (by omega) hlive]
    change word (2^8) 4096 _ = word (2^8) 4096 _
    apply sum_congr rfl; intro i _
    dsimp only; refine congrArg (· * (2^8)^i) ?_
    set idx:=4096*k+i
    by_cases hi:idx < zw/3
    · rw [if_pos hi]; unfold Vp; rw [if_pos (by dsimp only [zw] at hi ⊢; omega)]
      have hgap:(eRaw (origin+3*idx+3) - eRaw (origin+3*idx))/63+1 ≤ 254:=by
        have hg:=eRaw_gap (j:=origin+3*idx) (s:=3) (Nat.le_add_right _ _) (by dsimp only [origin,zw] at hi ⊢; omega)
        have hd:=Nat.div_le_div_right (c:=63) hg; omega
      have hbe:=Vd (q:=63) (sz:=63) (off:=380) (a:=a) (by decide) ha (by decide)
        (by decide) (by decide) (zol (eRaw (origin+3*idx)+1) _) hgap
      rw [hbe,show origin+3*idx+3 = origin+3*(idx+1) by ring]; exact cellCount_eq_count (by decide) ha hi (by decide)
    · rw [if_neg hi]; unfold Vp; rw [if_neg (by dsimp only [zw] at hi ⊢; omega)]; simp
  · have hlive:ZO J9 (Zo 9 (231+a)) = true:=by
      have za:∀ r:Fin 64,r.val.Coprime 64 → ZO J9 (Zo 9 (231+r.val)) = true:=by decide +kernel
      exact za ⟨a,ha⟩ hc
    have hsc:scaleOf 64 = 2:=rfl
    have hmo:QC 64 = 231:=rfl
    rw [Ex hsc hmo,hsc]
    dsimp only [Zo] at hlive ⊢
    rw [hfb.2.1 (231+a) (by omega) hlive]
    change word (2^8) 6144 _ = word (2^8) 6144 _
    apply sum_congr rfl; intro i _
    dsimp only; refine congrArg (· * (2^8)^i) ?_
    set idx:=6144*k+i
    by_cases hi:idx < zw/2
    · rw [if_pos hi]; unfold QR; rw [if_pos (by dsimp only [zw] at hi ⊢; omega)]
      have hgap:(eRaw (origin+2*idx+2) - eRaw (origin+2*idx))/64+1 ≤ 254:=by
        have hg:=eRaw_gap (j:=origin+2*idx) (s:=2) (Nat.le_add_right _ _) (by dsimp only [origin,zw] at hi ⊢; omega)
        have hd:=Nat.div_le_div_right (c:=64) hg; omega
      have hbe:=Vd (q:=64) (sz:=64) (off:=231) (a:=a) (by decide) ha (by decide)
        (by decide) (by decide) (zoa (eRaw (origin+2*idx)+1) _) hgap
      rw [hbe,show origin+2*idx+2 = origin+2*(idx+1) by ring]; exact cellCount_eq_count (by decide) ha hi (by decide)
    · rw [if_neg hi]; unfold QR; rw [if_neg (by dsimp only [zw] at hi ⊢; omega)]; simp
  · have hlive:ZO Um (Zo 9 (173+a)) = true:=by
      have za:∀ r:Fin 65,r.val.Coprime 65 → ZO Um (Zo 9 (173+r.val)) = true:=by decide +kernel
      exact za ⟨a,ha⟩ hc
    have hsc:scaleOf 65 = 4:=rfl
    have hmo:QC 65 = 173:=rfl
    rw [zca hsc hmo,hsc]
    dsimp only [Zo] at hlive ⊢
    rw [hfb.2.2.2 (173+a) (by omega) hlive]
    change word (2^8) 3072 _ = word (2^8) 3072 _
    apply sum_congr rfl; intro i _
    dsimp only; refine congrArg (· * (2^8)^i) ?_
    set idx:=3072*k+i
    by_cases hi:idx < zw/4
    · rw [if_pos hi]; unfold Vq; rw [if_pos (by dsimp only [zw] at hi ⊢; omega)]
      have hgap:(eRaw (origin+4*idx+4) - eRaw (origin+4*idx))/65+1 ≤ 254:=by
        have hg:=eRaw_gap (j:=origin+4*idx) (s:=4) (Nat.le_add_right _ _) (by dsimp only [origin,zw] at hi ⊢; omega)
        have hd:=Nat.div_le_div_right (c:=65) hg; omega
      have hbe:=Vd (q:=65) (sz:=65) (off:=173) (a:=a) (by decide) ha (by decide)
        (by decide) (by decide) (zor (eRaw (origin+4*idx)+1) _) hgap
      rw [hbe,show origin+4*idx+4 = origin+4*(idx+1) by ring]; exact cellCount_eq_count (by decide) ha hi (by decide)
    · rw [if_neg hi]; unfold Vq; rw [if_neg (by dsimp only [zw] at hi ⊢; omega)]; simp
  · have hlive:ZO Um (Zo 9 (238+a)) = true:=by
      have za:∀ r:Fin 67,r.val.Coprime 67 → ZO Um (Zo 9 (238+r.val)) = true:=by decide +kernel
      exact za ⟨a,ha⟩ hc
    have hsc:scaleOf 67 = 4:=rfl
    have hmo:QC 67 = 238:=rfl
    rw [zca hsc hmo,hsc]
    dsimp only [Zo] at hlive ⊢
    rw [hfb.2.2.2 (238+a) (by omega) hlive]
    change word (2^8) 3072 _ = word (2^8) 3072 _
    apply sum_congr rfl; intro i _
    dsimp only; refine congrArg (· * (2^8)^i) ?_
    set idx:=3072*k+i
    by_cases hi:idx < zw/4
    · rw [if_pos hi]; unfold Vq; rw [if_pos (by dsimp only [zw] at hi ⊢; omega)]
      have hgap:(eRaw (origin+4*idx+4) - eRaw (origin+4*idx))/67+1 ≤ 254:=by
        have hg:=eRaw_gap (j:=origin+4*idx) (s:=4) (Nat.le_add_right _ _) (by dsimp only [origin,zw] at hi ⊢; omega)
        have hd:=Nat.div_le_div_right (c:=67) hg; omega
      have hbe:=Vd (q:=67) (sz:=67) (off:=238) (a:=a) (by decide) ha (by decide)
        (by decide) (by decide) (zos (eRaw (origin+4*idx)+1) _) hgap
      rw [hbe,show origin+4*idx+4 = origin+4*(idx+1) by ring]; exact cellCount_eq_count (by decide) ha hi (by decide)
    · rw [if_neg hi]; unfold Vq; rw [if_neg (by dsimp only [zw] at hi ⊢; omega)]; simp
noncomputable def zti {q:ℕ} (hq:ScanData.EffMod q) :
    scaleOf q = 1 ∨ scaleOf q = 2 ∨ scaleOf q = 3 ∨ scaleOf q = 4:=by
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide
noncomputable def IS {q a:ℕ} (hq:ScanData.EffMod q) (ha:a < q) (hc:a.Coprime q) :
    JK q a = word (2^8) (zw/scaleOf q) (count q B (zc (scaleOf q)) 1 a):=by
  let g:ℕ → ℕ:=fun idx =>if idx < zw/scaleOf q then count q B (zc (scaleOf q)) 1 a idx else 0
  rw [zmh]
  have hleaf:∀ k < 64,Jo q a k = word (2^8) (12288/scaleOf q) (fun i =>g ((12288/scaleOf q)*k+i)) :=
    fun k hk =>zqQ hq ha hc hk
  rcases zti hq with hs | hs | hs | hs
  · rw [hs,show (12288:ℕ)/1 = 12288 by omega] at hleaf; unfold zaV; rw [hs]
    change Uk 98304 (Jo q a) = word (2^8) (zw/1) (count q B (zc 1) 1 a)
    rw [show (98304:ℕ) = 8*12288 by omega,zdH 12288 g (Jo q a) hleaf]
    simpa only [g,hs] using (Z9 (by decide +kernel:zw/1 ≤ 64*12288) (count q B (zc 1) 1 a)).symm
  · rw [hs,show (12288:ℕ)/2 = 6144 by omega] at hleaf; unfold zaV; rw [hs]
    change Uk 49152 (Jo q a) = word (2^8) (zw/2) (count q B (zc 2) 1 a)
    rw [show (49152:ℕ) = 8*6144 by omega,zdH 6144 g (Jo q a) hleaf]
    simpa only [g,hs] using (Z9 (by decide +kernel:zw/2 ≤ 64*6144) (count q B (zc 2) 1 a)).symm
  · rw [hs,show (12288:ℕ)/3 = 4096 by omega] at hleaf; unfold zaV; rw [hs]
    change Uk 32768 (Jo q a) = word (2^8) (zw/3) (count q B (zc 3) 1 a)
    rw [show (32768:ℕ) = 8*4096 by omega,zdH 4096 g (Jo q a) hleaf]
    simpa only [g,hs] using (Z9 (by decide +kernel:zw/3 ≤ 64*4096) (count q B (zc 3) 1 a)).symm
  · rw [hs,show (12288:ℕ)/4 = 3072 by omega] at hleaf; unfold zaV; rw [hs]
    change Uk 24576 (Jo q a) = word (2^8) (zw/4) (count q B (zc 4) 1 a)
    rw [show (24576:ℕ) = 8*3072 by omega,zdH 3072 g (Jo q a) hleaf]
    simpa only [g,hs] using (Z9 (by decide +kernel:zw/4 ≤ 64*3072) (count q B (zc 4) 1 a)).symm

end BaseSieve

end B6f45

end
