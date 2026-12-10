import Conjectures.Cuts.Taskaf9de710fbe2647053d3ac17.Carried04

-- Carried library definitions and engine lemmas from Conjectures.Cuts.Task6f45adaf7a957b962a2f766b
-- Original author: zhangyanzt, commit b0ae3c5adcaa83d70acb314ef4897116f647f620.

noncomputable section

namespace B6f45
open Real Finset

section
namespace NodeBase
open Finset Edges Words Tiles ShiftPack LogShort Center
abbrev J0:ℕ:=1120768
abbrev B0:ℕ:=4378
abbrev IP:ℕ:=940
abbrev zU:ℕ:=120320
abbrev VA:ℕ:=60160
abbrev zD:ℕ:=120319
abbrev zP:ℕ:=60159
abbrev zgh:ℕ:=131072
noncomputable def za2:{v:ℕ // v = zm 288 256}:=by
  refine ⟨?v,?h⟩; case h =>reduce; rfl
noncomputable def zfN:{v:ℕ // v = Nat.mul (Nat.sub (Nat.shiftLeft 1 224) 1) za2.val}:=by
  refine ⟨?v,?h⟩; case h =>reduce; rfl
noncomputable def zcq:{v:ℕ // v = Nat.mul (Nat.sub (Nat.shiftLeft 1 48) 1) za2.val}:=by
  refine ⟨?v,?h⟩; case h =>reduce; rfl
noncomputable def zkV:za2.val = Tiles.rep:=by
  rw [za2.property,QG 288 256 (by decide)]
  unfold Tiles.rep
  have h1:=zcs 288 256 (by decide)
  rw [← pow_mul] at h1
  have Qo:0 < 2^288 - 1:=Nat.sub_pos_of_lt (Nat.one_lt_pow (by decide) (by decide))
  rw [← h1,Nat.mul_div_cancel _ Qo]
noncomputable def zsZ:zfN.val = Tiles.roundInput:=by
  rw [zfN.property,zkV]; unfold Tiles.roundInput
  simp only [Zh,ZN,ZP,Nat.one_shiftLeft]
noncomputable def zfH:zcq.val = Tiles.outputMask:=by
  rw [zcq.property,zkV]; unfold Tiles.outputMask
  simp only [Zh,ZN,ZP,Nat.one_shiftLeft]
noncomputable def Uu (b:ℕ):ℕ :=
  zb (Kd b).1 fun s =>
  Nat.land (Nat.shiftRight (Nat.add (Nat.mul lower s) zfN.val) 224) zcq.val
noncomputable def zlg {b:ℕ} (hb:b < 5385) :
    Uu b = word (2^288) 256 (fun i =>Tiles.edge (256*b+i)):=by
  have hpass:Tiles.passes b = true:=TilesChecked.allValid b (Nat.zero_le _) hb
  have Vs:(Kd b).2 ≤ 2^153:=of_decide_eq_true (Bool.and_eq_true_iff.mp hpass).1
  have hlo_cap:(Kd b).1 ≤ 2^153:=(Tiles.ordered (Seeds.seed_covers b)).trans Vs
  have hfit_e:∀ i < 256,Tiles.edge (256*b+i) < 2^288:=fun i hi =>by
    have h1:=Tiles.packed_at (fun k =>(VM k).1) Tiles.lower_spec hlo_cap
      (fun k hk =>(Tiles.ordered (Edges.atIndex_covers k)).trans (Tiles.micro_upper hk)) hi
    have h2:ZT 288 i (Tiles.packed lower (Kd b).1) < 2^288:=Nat.mod_lt _ (Nat.two_pow_pos 288)
    have heq:Tiles.edge (256*b+i) = Tiles.ceilProd (Kd b).1 (VM i).1:=by
      unfold Tiles.edge
      rw [Nat.mul_add_div (by decide:0 < 256),Nat.div_eq_of_lt hi,Nat.add_zero,
        Nat.mul_add_mod,Nat.mod_eq_of_lt hi]
    rw [heq,← h1]; exact h2
  have hte:Uu b = Tiles.packed lower (Kd b).1:=by
    unfold Uu; rw [bindN_eq,zsZ,zfH]; rfl
  have h48_lt:2^48 - 1 < 2^288 :=
    (Nat.sub_lt (Nat.two_pow_pos 48) (by decide)).trans (Nat.pow_lt_pow_right (by decide) (by decide))
  have hwhole:Uu b < (2^288)^256:=by
    rw [hte]; unfold Tiles.packed
    have VP:Tiles.outputMask = word (2^288) 256 (fun _ =>2^48 - 1):=by
      rw [← zfH,zcq.property,za2.property,QG 288 256 (by decide)]
      simp only [Zh,ZN,ZP,Nat.one_shiftLeft,zgd,Nat.mul_one]
    exact lt_of_le_of_lt Nat.and_le_right (VP ▸ QD _ _ _ (Nat.two_pow_pos 288) (fun _ _ =>h48_lt))
  apply zlW (by decide) hwhole hfit_e
  intro i hi
  rw [hte,Tiles.packed_at (fun k =>(VM k).1) Tiles.lower_spec hlo_cap
    (fun k hk =>(Tiles.ordered (Edges.atIndex_covers k)).trans (Tiles.micro_upper hk)) hi]
  unfold Tiles.edge
  rw [Nat.mul_add_div (by decide:0 < 256),Nat.div_eq_of_lt hi,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt hi]
noncomputable def Fr {b i:ℕ} (hb:b < 5385) (hi:i < 256) :
    Tiles.edge (256*b+i) < 2^48:=by
  have hpass:Tiles.passes b = true:=TilesChecked.allValid b (Nat.zero_le _) hb
  have Vs:(Kd b).2 ≤ 2^153:=of_decide_eq_true (Bool.and_eq_true_iff.mp hpass).1
  have hlo_cap:(Kd b).1 ≤ 2^153:=(Tiles.ordered (Seeds.seed_covers b)).trans Vs
  have h1:=Tiles.packed_at (fun k =>(VM k).1) Tiles.lower_spec hlo_cap
    (fun k hk =>(Tiles.ordered (Edges.atIndex_covers k)).trans (Tiles.micro_upper hk)) hi
  have heq:Tiles.edge (256*b+i) = Tiles.ceilProd (Kd b).1 (VM i).1:=by
    unfold Tiles.edge
    rw [Nat.mul_add_div (by decide:0 < 256),Nat.div_eq_of_lt hi,Nat.add_zero,
      Nat.mul_add_mod,Nat.mod_eq_of_lt hi]
  rw [heq,← h1]
  unfold Tiles.packed
  have h48_lt:2^48 - 1 < 2^288 :=
    (Nat.sub_lt (Nat.two_pow_pos 48) (by decide)).trans (Nat.pow_lt_pow_right (by decide) (by decide))
  have VP:Tiles.outputMask = word (2^288) 256 (fun _ =>2^48 - 1):=by
    rw [← zfH,zcq.property,za2.property,QG 288 256 (by decide)]
    simp only [Zh,ZN,ZP,Nat.one_shiftLeft,zgd,Nat.mul_one]
  rw [zfu (w:=288) (k:=48) (s:=224) (by decide)
    (VP ▸ Kp 288 256 _ (fun _ _ =>h48_lt) hi)]
  exact Nat.mod_lt _ (Nat.two_pow_pos 48)
noncomputable def zjj:{v:ℕ // v = Yj 6 1152 96}:=by refine ⟨?v,?h⟩; case h =>reduce; rfl
noncomputable def zjk:{v:ℕ // v = Yj 5 2304 192}:=by refine ⟨?v,?h⟩; case h =>reduce; rfl
noncomputable def zjs:{v:ℕ // v = Yj 4 4608 384}:=by refine ⟨?v,?h⟩; case h =>reduce; rfl
noncomputable def zjt:{v:ℕ // v = Yj 3 9216 768}:=by refine ⟨?v,?h⟩; case h =>reduce; rfl
noncomputable def zju:{v:ℕ // v = Yj 2 18432 1536}:=by refine ⟨?v,?h⟩; case h =>reduce; rfl
noncomputable def zjv:{v:ℕ // v = Yj 1 36864 3072}:=by refine ⟨?v,?h⟩; case h =>reduce; rfl
noncomputable def zjw:{v:ℕ // v = Yj 0 73728 6144}:=by refine ⟨?v,?h⟩; case h =>reduce; rfl
noncomputable def EA:{v:ℕ // v = Yj 7 576 48}:=by refine ⟨?v,?h⟩; case h =>reduce; rfl
noncomputable def zjl:{v:ℕ // v = Yj 6 1152 128}:=by refine ⟨?v,?h⟩; case h =>reduce; rfl
noncomputable def zjm:{v:ℕ // v = Yj 5 2304 256}:=by refine ⟨?v,?h⟩; case h =>reduce; rfl
noncomputable def zjn:{v:ℕ // v = Yj 4 4608 512}:=by refine ⟨?v,?h⟩; case h =>reduce; rfl
noncomputable def zjo:{v:ℕ // v = Yj 3 9216 1024}:=by refine ⟨?v,?h⟩; case h =>reduce; rfl
noncomputable def zjp:{v:ℕ // v = Yj 2 18432 2048}:=by refine ⟨?v,?h⟩; case h =>reduce; rfl
noncomputable def zjq:{v:ℕ // v = Yj 1 36864 4096}:=by refine ⟨?v,?h⟩; case h =>reduce; rfl
noncomputable def zjr:{v:ℕ // v = Yj 0 73728 8192}:=by refine ⟨?v,?h⟩; case h =>reduce; rfl
noncomputable def zfz:{v:ℕ // v = Yj 7 128 64}:=by refine ⟨?v,?h⟩; case h =>reduce; rfl
noncomputable def zjc:{v:ℕ // v = Yj 6 256 96}:=by refine ⟨?v,?h⟩; case h =>reduce; rfl
noncomputable def zjd:{v:ℕ // v = Yj 5 512 192}:=by refine ⟨?v,?h⟩; case h =>reduce; rfl
noncomputable def zje:{v:ℕ // v = Yj 4 1024 384}:=by refine ⟨?v,?h⟩; case h =>reduce; rfl
noncomputable def zjf:{v:ℕ // v = Yj 3 2048 768}:=by refine ⟨?v,?h⟩; case h =>reduce; rfl
noncomputable def zjg:{v:ℕ // v = Yj 2 4096 1536}:=by refine ⟨?v,?h⟩; case h =>reduce; rfl
noncomputable def zjh:{v:ℕ // v = Yj 1 8192 3072}:=by refine ⟨?v,?h⟩; case h =>reduce; rfl
noncomputable def zji:{v:ℕ // v = Yj 0 16384 6144}:=by refine ⟨?v,?h⟩; case h =>reduce; rfl
noncomputable def zfY (x:ℕ):ℕ :=
  zb (Va zjj.val 576 96 x) fun x =>
  zb (Va zjk.val 1152 192 x) fun x =>
  zb (Va zjs.val 2304 384 x) fun x =>
  zb (Va zjt.val 4608 768 x) fun x =>
  zb (Va zju.val 9216 1536 x) fun x =>
  zb (Va zjv.val 18432 3072 x) fun x =>
  Va zjw.val 36864 6144 x
noncomputable def ztX (x:ℕ):zfY x = VS 7 576 96 x:=by
  unfold zfY
  simp only [bindN_eq,Va,zjj.property,zjk.property,zjs.property,
    zjt.property,zju.property,zjv.property,zjw.property]
  simp only [VS,bindN_eq]
noncomputable def zfX (x:ℕ):ℕ :=
  zb (Va zjl.val 576 128 x) fun x =>
  zb (Va zjm.val 1152 256 x) fun x =>
  zb (Va zjn.val 2304 512 x) fun x =>
  zb (Va zjo.val 4608 1024 x) fun x =>
  zb (Va zjp.val 9216 2048 x) fun x =>
  zb (Va zjq.val 18432 4096 x) fun x =>
  Va zjr.val 36864 8192 x
noncomputable def ztW (x:ℕ):zfX x = VS 7 576 128 x:=by
  unfold zfX
  simp only [bindN_eq,Va,zjl.property,zjm.property,zjn.property,
    zjo.property,zjp.property,zjq.property,zjr.property]
  simp only [VS,bindN_eq]
noncomputable def zfW (x:ℕ):ℕ :=
  zb (Va zjc.val 128 96 x) fun x =>
  zb (Va zjd.val 256 192 x) fun x =>
  zb (Va zje.val 512 384 x) fun x =>
  zb (Va zjf.val 1024 768 x) fun x =>
  zb (Va zjg.val 2048 1536 x) fun x =>
  zb (Va zjh.val 4096 3072 x) fun x =>
  Va zji.val 8192 6144 x
noncomputable def ztV (x:ℕ):zfW x = VS 7 128 96 x:=by
  unfold zfW
  simp only [bindN_eq,Va,zjc.property,zjd.property,zje.property,
    zjf.property,zjg.property,zjh.property,zji.property]
  simp only [VS,bindN_eq]
noncomputable def zed (par b:ℕ):ℕ :=
  zb (Uu b) fun te =>
  zfY (Nat.land (Nat.shiftRight te (Nat.mul 288 par)) EA.val)
noncomputable def zec (par b:ℕ):ℕ :=
  zb (Uu b) fun te =>
  zb (zfX (Nat.land (Nat.shiftRight te (Nat.mul 288 par)) EA.val)) fun x128 =>
  zb (Nat.div Kv (Nat.mul 2 (Nat.add (Nat.mul 256 b) 258))) fun mb =>
  zfW (Nat.land (Nat.shiftRight (Nat.mul x128 mb) 64) zfz.val)
noncomputable def zlh {b par:ℕ} (hb:b < 5385) (hpar:par ≤ 1) :
    (Uu b >>> (288*par)) &&& EA.val =
      word (2^576) 128 (fun i =>Tiles.edge (256*b+2*i+par)):=by
  rw [zlg hb,EA.property,Kz,show (2^7:ℕ) = 128 by decide]
  have hgrp:word (2^288) 256 (fun i =>Tiles.edge (256*b+i)) =
      word (2^576) 128 (fun i =>Tiles.edge (256*b+2*i)+Tiles.edge (256*b+2*i+1)*2^288):=by
    have h1:=word_pair_group 288 128 (fun i =>Tiles.edge (256*b+i))
    simpa only [show 2*128 = 256 by decide,show 2*288 = 576 by decide,Nat.add_assoc] using h1
  have zeY:2^48 < 2^288:=Nat.pow_lt_pow_right (by decide) (by decide)
  have YX:∀ i < 128,Tiles.edge (256*b+2*i)+Tiles.edge (256*b+2*i+1)*2^288 < 2^576:=fun i hi =>by
    have h0:=(Fr hb (show 2*i < 256 by omega)).trans zeY
    have h1:=(Fr hb (show 2*i+1 < 256 by omega)).trans zeY
    rw [show 256*b+(2*i+1) = 256*b+2*i+1 by omega] at h1
    have hp:2^576 = 2^288*2^288:=by rw [← pow_add]
    have hmul:(Tiles.edge (256*b+2*i+1)+1)*2^288 ≤ 2^288*2^288 :=
      Nat.mul_le_mul_right _ h1
    rw [hp]
    exact (Nat.add_lt_add_right h0 _).trans_le (by rwa [Nat.add_mul,Nat.one_mul,Nat.add_comm] at hmul)
  rw [hgrp,VT (by decide:0 < 576) (by omega:48+288*par ≤ 576) _ YX]
  apply sum_congr rfl; intro i hi
  have hlt:=mem_range.mp hi
  have h0:=Fr hb (show 2*i < 256 by omega)
  have h1:=Fr hb (show 2*i+1 < 256 by omega)
  rw [show 256*b+(2*i+1) = 256*b+2*i+1 by omega] at h1
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hpar with rfl | rfl
  · simp only [Nat.mul_zero,Nat.shiftRight_zero,Nat.add_zero]
    have hdvd:2^48 ∣ 2^288:=Nat.pow_dvd_pow 2 (by decide)
    obtain ⟨c,hc⟩:=hdvd
    rw [hc,show Tiles.edge (256*b+2*i)+Tiles.edge (256*b+2*i+1)*(2^48*c) =
      Tiles.edge (256*b+2*i)+2^48*(Tiles.edge (256*b+2*i+1)*c) by ring,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h0]
  · simp only [Nat.mul_one]
    rw [Nat.shiftRight_eq_div_pow,Nat.add_mul_div_right _ _ (Nat.two_pow_pos 288),
      Nat.div_eq_of_lt (h0.trans zeY),Nat.zero_add,Nat.mod_eq_of_lt h1]
noncomputable def zwq {b par:ℕ} (hb:b < 5385) (hpar:par ≤ 1) :
    zed par b = word (2^96) 128 (fun i =>Tiles.edge (256*b+2*i+par)):=by
  unfold zed; rw [bindN_eq,ztX]
  change VS 7 576 96 ((Uu b >>> (288*par)) &&& EA.val) = _
  rw [zlh hb hpar,show (128:ℕ) = 2^7 by decide]
  exact Pd 7 576 96 (by decide) (by decide) _ (fun i hi =>
    (by have:=Fr hb (show 2*i+par < 256 by omega)
        rw [show 256*b+(2*i+par) = 256*b+2*i+par by omega] at this
        exact this.trans (Nat.pow_lt_pow_right (by decide) (by decide))))
noncomputable def Ip (par b i:ℕ):ℕ :=
  (Tiles.edge (256*b+2*i+par)*(Kv/(2*(256*b+258))))/2^64
noncomputable def zwo {b par:ℕ} (hb0:B0 ≤ b) (hb:b < 5385) (hpar:par ≤ 1) :
    zec par b = word (2^96) 128 (Ip par b):=by
  unfold zec
  simp only [bindN_eq,ztW,ztV]
  change VS 7 128 96 (((VS 7 576 128 ((Uu b >>> (288*par)) &&& EA.val) *
    (Kv/(2*(256*b+258)))) >>> 64) &&& zfz.val) = _
  have hsh1:VS 7 576 128 ((Uu b >>> (288*par)) &&& EA.val) =
      word (2^128) 128 (fun i =>Tiles.edge (256*b+2*i+par)):=by
    rw [zlh hb hpar,show (128:ℕ) = 2^7 by decide]
    exact Pd 7 576 128 (by decide) (by decide) _ (fun i hi =>
      (by have:=Fr hb (show 2*i+par < 256 by omega)
          rw [show 256*b+(2*i+par) = 256*b+2*i+par by omega] at this
          exact this.trans (Nat.pow_lt_pow_right (by decide) (by decide))))
  rw [hsh1,ZQ,zfz.property,Kz,show (2^7:ℕ) = 128 by decide]
  have hmb:Kv/(2*(256*b+258)) ≤ 2^76:=by
    have h1:2*(256*B0+258) ≤ 2*(256*b+258):=by omega
    exact (Nat.div_le_div_left h1 (by decide)).trans (by decide +kernel)
  have hfit_p:∀ i < 128,Tiles.edge (256*b+2*i+par)*(Kv/(2*(256*b+258))) < 2^128:=fun i hi =>by
    have he:=Fr hb (show 2*i+par < 256 by omega)
    rw [show 256*b+(2*i+par) = 256*b+2*i+par by omega] at he
    have:Tiles.edge (256*b+2*i+par)*(Kv/(2*(256*b+258))) < 2^48*(2^76+1) :=
      Nat.mul_lt_mul'' he (Nat.lt_succ_of_le hmb)
    exact this.trans_le (by decide +kernel)
  rw [VT (by decide:0 < 128) (by decide:64+64 ≤ 128) _ hfit_p]
  have ziC:2^128 ≤ 2^64*2^64:=by rw [← pow_add]
  have hmod_eq:∀ i < 128,((Tiles.edge (256*b+2*i+par)*(Kv/(2*(256*b+258)))) >>> 64) % 2^64 =
      Ip par b i:=fun i hi =>by
    rw [Nat.shiftRight_eq_div_pow]
    have hlt:Tiles.edge (256*b+2*i+par)*(Kv/(2*(256*b+258)))/2^64 < 2^64 :=
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 64)).mpr ((hfit_p i hi).trans_le ziC)
    exact Nat.mod_eq_of_lt hlt
  have zbX:word (2^128) 128 (fun i =>((Tiles.edge (256*b+2*i+par)*(Kv/(2*(256*b+258)))) >>> 64) % 2^64) =
      word (2^128) 128 (Ip par b) :=
    sum_congr rfl fun i hi =>by dsimp only; rw [hmod_eq i (mem_range.mp hi)]
  rw [zbX,show (128:ℕ) = 2^7 by decide]
  exact Pd 7 128 96 (by decide) (by decide) _ (fun i hi =>by
    have hlt:Ip par b i < 2^64:=(Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 64)).mpr ((hfit_p i hi).trans_le ziC)
    exact hlt.trans (Nat.pow_lt_pow_right (by decide) (by decide)))
noncomputable def zgt {par b i δ:ℕ} (hδ:2*i+par+δ ≤ 258) :
    Ip par b i*(2*(256*b+2*i+par+δ)) ≤ R*R*Tiles.edge (256*b+2*i+par):=by
  have hjle:2*(256*b+2*i+par+δ) ≤ 2*(256*b+258):=by omega
  have h1:Ip par b i*(2*(256*b+2*i+par+δ))*2^64 ≤
      (R*R*Tiles.edge (256*b+2*i+par))*2^64:=by
    have ha:=Nat.div_mul_le_self (Tiles.edge (256*b+2*i+par)*(Kv/(2*(256*b+258)))) (2^64)
    have hb:=Nat.div_mul_le_self Kv (2*(256*b+258))
    have hc:Kv = R*R*2^64:=by decide +kernel
    calc
      Ip par b i*(2*(256*b+2*i+par+δ))*2^64
        = (Ip par b i*2^64)*(2*(256*b+2*i+par+δ)):=by ring
      _ ≤ (Tiles.edge (256*b+2*i+par)*(Kv/(2*(256*b+258))))*(2*(256*b+258)) :=
          Nat.mul_le_mul ha hjle
      _ = Tiles.edge (256*b+2*i+par)*((Kv/(2*(256*b+258)))*(2*(256*b+258))):=by ring
      _ ≤ Tiles.edge (256*b+2*i+par)*Kv:=Nat.mul_le_mul_left _ hb
      _ = (R*R*Tiles.edge (256*b+2*i+par))*2^64:=by rw [hc]; ring
  exact Nat.le_of_mul_le_mul_right h1 (Nat.two_pow_pos 64)
noncomputable def Fw (fTile:ℕ → ℕ):ℕ → ℕ → ℕ
  | 0,b =>if Nat.ble (Nat.add B0 IP) b then 0 else fTile b
  | d+1,b =>
    zb (Nat.shiftLeft 1 d) fun h =>
    Nat.add (Fw fTile d b) (Nat.shiftLeft (Fw fTile d (Nat.add b h)) (Nat.mul 12288 h))
noncomputable def zgv (fTile:ℕ → ℕ) (g:ℕ → ℕ)
    (hspec:∀ b,B0 ≤ b → b < B0+IP → fTile b = word (2^96) 128 (fun r =>g (128*(b - B0)+r))) :
    Fw fTile 10 B0 = word (2^96) zU g:=by
  have hgen:∀ d b,B0 ≤ b →
      Fw fTile d b =
        word (2^96) (128*2^d) (fun k =>
          if b - B0+k/128 < IP then g (128*(b - B0)+k) else 0):=by
    intro d
    induction d with
    | zero =>
      intro b hb
      rw [Fw,pow_zero,Nat.mul_one]
      by_cases hlt:b < B0+IP
      · have hbf:Nat.ble (Nat.add B0 IP) b = false :=
          Bool.eq_false_iff.mpr (fun h =>by
            have hle:=Nat.le_of_ble_eq_true h
            rw [Zg] at hle; omega)
        rw [hbf,if_neg Bool.false_ne_true,hspec b hb hlt]
        apply sum_congr rfl; intro r hr
        dsimp only
        have hrl:r < 128:=mem_range.mp hr
        have hdiv0:r/128 = 0:=Nat.div_eq_of_lt hrl
        rw [hdiv0,Nat.add_zero,if_pos (by omega)]
      · have hbt:Nat.ble (Nat.add B0 IP) b = true:=by
          rw [Zg]; exact Nat.ble_eq.mpr (by omega)
        rw [hbt,if_pos rfl]
        symm; apply sum_eq_zero; intro r _
        dsimp only
        rw [if_neg (by omega),Nat.zero_mul]
    | succ d ih =>
      intro b hb
      rw [Fw,bindN_eq]
      simp only [Zg,Zh,ZP,Nat.one_shiftLeft]
      have h2d:0 < 2^d:=Nat.two_pow_pos d
      rw [ih b hb,ih (b+2^d) (by omega),
        show 128*2^(d+1) = 128*2^d+128*2^d by rw [pow_succ']; ring,
        Words.split (2^96) (128*2^d) (128*2^d),
        Nat.shiftLeft_eq,show 12288*2^d = 96*(128*2^d) by ring,pow_mul,
        Nat.mul_comm _ ((2^96)^(128*2^d))]
      refine congrArg (fun z =>word (2^96) (128*2^d) _+((2^96)^(128*2^d))*z) ?_
      apply sum_congr rfl; intro k _
      dsimp only
      have YW:(128*2^d+k)/128 = 2^d+k/128:=by
        rw [Nat.mul_add_div (by decide:0 < 128)]
      have Qm:b+2^d - B0 = b - B0+2^d:=by omega
      have zE:128*(b+2^d - B0)+k = 128*(b - B0)+(128*2^d+k):=by omega
      rw [YW,zE,Qm,Nat.add_assoc]
  rw [hgen 10 B0 le_rfl,Z9 (by decide +kernel:zU ≤ 128*2^10) g]
  apply sum_congr rfl; intro k _
  simp only [Nat.sub_self,Nat.zero_add,Nat.mul_zero]
  have hiff:k/128 < IP ↔ k < zU:=by
    rw [Nat.div_lt_iff_lt_mul (by decide:0 < 128)]; rfl
  by_cases h:k < zU
  · rw [if_pos (hiff.mpr h),if_pos h]
  · rw [if_neg (fun hc =>h (hiff.mp hc)),if_neg h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Kw:{v:ℕ // v = Fw (zed 0) 10 B0}:=by refine ⟨?v,?h⟩; case h =>reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def zcO:{v:ℕ // v = Fw (zec 0) 10 B0}:=by refine ⟨?v,?h⟩; case h =>reduce; rfl
noncomputable def Uy:Kw.val = word (2^96) zU (fun i =>Tiles.edge (J0+2*i)):=by
  rw [Kw.property]
  refine zgv (zed 0) (fun i =>Tiles.edge (J0+2*i)) (fun b hb0 hb =>?_)
  rw [zwq (by dsimp only [B0,IP] at *; omega) (by decide)]
  apply sum_congr rfl; intro r _
  dsimp only [J0,B0] at hb0 ⊢; refine congrArg (· * (2^96)^r) ?_; congr 1; omega
noncomputable def KQ (par i:ℕ):ℕ:=Ip par (B0+i/128) (i % 128)
noncomputable def zgf:zcO.val = word (2^96) zU (KQ 0):=by
  rw [zcO.property]
  refine zgv (zec 0) (KQ 0) (fun b hb0 hb =>?_)
  rw [zwo hb0 (by dsimp only [B0,IP] at *; omega) (by decide)]
  apply sum_congr rfl; intro r hr
  dsimp only
  have hrl:=mem_range.mp hr
  unfold KQ
  rw [Nat.mul_add_div (by decide:0 < 128),Nat.div_eq_of_lt hrl,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt hrl,show B0+(b - B0) = b by omega]
noncomputable def zbm {par i:ℕ} (hi:i < zU) (hpar:par ≤ 1):KQ par i < 2^64:=by
  unfold KQ Ip
  have hb0:B0 ≤ B0+i/128:=Nat.le_add_right _ _
  have hb:B0+i/128 < 5385:=by dsimp only [B0,zU] at *; omega
  have hr:2*(i % 128)+par < 256:=by have:=Nat.mod_lt i (by decide:0 < 128); omega
  have he:=Fr hb hr
  rw [show 256*(B0+i/128)+(2*(i % 128)+par) = 256*(B0+i/128)+2*(i % 128)+par by omega] at he
  have hmb:Kv/(2*(256*(B0+i/128)+258)) ≤ 2^76 :=
    (Nat.div_le_div_left (by omega:2*(256*B0+258) ≤ 2*(256*(B0+i/128)+258)) (by decide)).trans (by decide +kernel)
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 64)).mpr
  exact (Nat.mul_lt_mul'' he (Nat.lt_succ_of_le hmb)).trans_le (by decide +kernel)
noncomputable def zmn {par i:ℕ} (hpar:par ≤ 1) :
    KQ par i*(2*(J0+2*i+par+3)) ≤ R*R*Tiles.edge (J0+2*i+par):=by
  have hm:=Nat.mod_lt i (by decide:0 < 128)
  have h:=zgt (par:=par) (b:=B0+i/128) (i:=i % 128) (δ:=3) (by omega)
  have zE:256*(B0+i/128)+2*(i % 128)+par = J0+2*i+par:=by
    have hdm:=Nat.div_add_mod i 128; dsimp only [J0,B0]; omega
  simpa only [KQ,zE] using h
noncomputable def zmo {k:ℕ} :
    KQ 0 (2*k)*(2*(J0+4*k+5)) ≤ R*R*Tiles.edge (J0+4*k):=by
  have hm:(2*k) % 128 ≤ 126:=by omega
  have h:=zgt (par:=0) (b:=B0+(2*k)/128) (i:=(2*k) % 128) (δ:=5) (by omega)
  have zE:256*(B0+(2*k)/128)+2*((2*k) % 128)+0 = J0+4*k:=by
    have hdm:=Nat.div_add_mod (2*k) 128; dsimp only [J0,B0]; omega
  simpa only [KQ,zE] using h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def zaS:{v:ℕ // v = Yj 17 160 80}:=⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def zaW:{v:ℕ // v = zm 160 zgh}:=⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def zbj:{v:ℕ // v = expand 17 96 160 Kw.val}:=⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def zfs:{v:ℕ // v = EG 160 17 zbj.val 0}:=⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def zc2:{v:ℕ // v = Nat.add (Nat.mul zbj.val (Nat.sub J0 R)) (Nat.shiftLeft zfs.val 1)}:=⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def zen:{v:ℕ // v = Nat.land (Nat.shiftRight (Nat.mul zc2.val Ux) 80) zaS.val}:=⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def UQ:{v:ℕ // v = VS 17 160 128 zen.val}:=by
  refine ⟨?v,?h⟩; case h =>reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def zem:{v:ℕ //
    v = Nat.land (Nat.shiftRight (Nat.add (Nat.add (Nat.mul zc2.val Jc) (Nat.mul zbj.val Jd))
      (Nat.mul zaW.val (Nat.sub (Nat.shiftLeft 1 80) 1))) 80) zaS.val}:=⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def UP:{v:ℕ // v = VS 17 160 128 zem.val}:=by
  refine ⟨?v,?h⟩; case h =>reduce; rfl
noncomputable def VZ (par i:ℕ):ℕ :=
  (Tiles.edge (J0+2*i+par)*(J0+2*i+par - R)*Ux)/2^80
noncomputable def Qu (par i:ℕ):ℕ :=
  (Tiles.edge (J0+2*i+par)*(J0+2*i+par - R)*Jc +
    Tiles.edge (J0+2*i+par)*Jd+(2^80 - 1))/2^80
noncomputable def Ub {par i:ℕ} (hi:i < zU) (hpar:par ≤ 1) :
    Tiles.edge (J0+2*i+par) < 2^48:=by
  have hb:B0+i/128 < 5385:=by dsimp only [B0,zU] at *; omega
  have hr:2*(i % 128)+par < 256:=by have:=Nat.mod_lt i (by decide:0 < 128); omega
  have h:=Fr hb hr
  have zE:256*(B0+i/128)+(2*(i % 128)+par) = J0+2*i+par:=by
    have hdm:=Nat.div_add_mod i 128; dsimp only [J0,B0]; omega
  rwa [zE] at h
noncomputable def zxc {par:ℕ} (hpar:par ≤ 1) (X X160 iX XJ XLo160 XLo XHi160 XHi:ℕ)
    (hX:X = word (2^96) zU (fun i =>Tiles.edge (J0+2*i+par)))
    (zpQ:X160 = expand 17 96 160 X)
    (hiX:iX = EG 160 17 X160 0)
    (hXJ:XJ = Nat.add (Nat.mul X160 (Nat.sub (Nat.add J0 par) R)) (Nat.shiftLeft iX 1))
    (zpr:XLo160 = Nat.land (Nat.shiftRight (Nat.mul XJ Ux) 80) zaS.val)
    (hLo:XLo = VS 17 160 128 XLo160)
    (zph:XHi160 = Nat.land (Nat.shiftRight (Nat.add (Nat.add (Nat.mul XJ Jc) (Nat.mul X160 Jd))
      (Nat.mul zaW.val (Nat.sub (Nat.shiftLeft 1 80) 1))) 80) zaS.val)
    (hHi:XHi = VS 17 160 128 XHi160) :
    XLo = word (2^128) zU (VZ par) ∧
    XHi = word (2^128) zU (Qu par):=by
  let fx:ℕ → ℕ:=fun i =>if i < zU then Tiles.edge (J0+2*i+par) else 0
  have hfx48:∀ i < 2^17,fx i < 2^48:=fun i _ =>by
    dsimp [fx]; split_ifs with h; exact Ub h hpar; exact Nat.two_pow_pos 48
  have hfx96:∀ i < 2^17,fx i < 2^96:=fun i hi =>(hfx48 i hi).trans (Nat.pow_lt_pow_right (by decide) (by decide))
  have hfx160:∀ i < 2^17,fx i < 2^160:=fun i hi =>(hfx48 i hi).trans (Nat.pow_lt_pow_right (by decide) (by decide))
  have zpW:X = word (2^96) (2^17) fx:=hX.trans (Z9 (by decide +kernel:zU ≤ 2^17) _)
  have zfj:X160 = word (2^160) (2^17) fx:=by
    rw [zpQ,zpW,znF 17 96 160 (by decide) (by decide) fx hfx96]
  have hiX_w:iX = word (2^160) (2^17) (fun i =>i*fx i):=by
    rw [hiX,zfj,zri (by decide) fx hfx160]
  have ziQ:XJ = word (2^160) (2^17) (fun i =>fx i*(J0+2*i+par - R)):=by
    rw [hXJ,zfj,hiX_w]
    simp only [Zg,ZN,Zh,ZP,Nat.shiftLeft_eq,ZQ,Z2]
    apply sum_congr rfl; intro i _
    dsimp only; refine congrArg (· * (2^160)^i) ?_
    have:J0+2*i+par - R = (J0+par - R)+2*i:=by dsimp only [J0,R]; omega
    rw [this]; ring
  have hlo_fit:∀ i < 2^17,fx i*(J0+2*i+par - R)*Ux < 2^160:=fun i hi =>by
    have h1:=hfx48 i hi
    have h2:J0+2*i+par - R < 2^21:=by dsimp only [J0,R]; omega
    have h3:Ux < 2^87:=by decide +kernel
    have h12:fx i*(J0+2*i+par - R) < 2^48*2^21:=Nat.mul_lt_mul'' h1 h2
    exact (Nat.mul_lt_mul'' h12 h3).trans_le (by decide +kernel)
  have hhi_fit:∀ i < 2^17,
      fx i*(J0+2*i+par - R)*Jc+fx i*Jd+(2^80 - 1) < 2^160:=fun i hi =>by
    have h1:=hfx48 i hi
    have h2:J0+2*i+par - R < 2^21:=by dsimp only [J0,R]; omega
    have h3:Jc < 2^87:=by decide +kernel
    have h4:Jd < 2^71:=by decide +kernel
    have ha:fx i*(J0+2*i+par - R)*Jc < 2^48*2^21*2^87 :=
      Nat.mul_lt_mul'' (Nat.mul_lt_mul'' h1 h2) h3
    have hb:fx i*Jd < 2^48*2^71:=Nat.mul_lt_mul'' h1 h4
    have ZM:2^48*2^21*2^87+2^48*2^71+(2^80 - 1) < 2^160:=by decide +kernel
    exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add ha.le hb.le) _) ZM
  have zdt:2^160 ≤ 2^80*2^80:=by rw [← pow_add]
  have ziE:2^80 < 2^128:=Nat.pow_lt_pow_right (by decide) (by decide)
  constructor
  · have zps:XLo160 = word (2^160) (2^17) (fun i =>if i < zU then VZ par i else 0):=by
      rw [zpr,ziQ,zaS.property,Kz]
      simp only [Zh,Qv,Qy]
      rw [ZQ,VT (by decide:0 < 160) (by decide:80+80 ≤ 160) _ hlo_fit]
      have hlt80:∀ i < 2^17,fx i*(J0+2*i+par - R)*Ux/2^80 < 2^80:=fun i hi =>
        (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 80)).mpr ((hlo_fit i hi).trans_le zdt)
      apply sum_congr rfl; intro i hi
      dsimp only
      refine congrArg (· * (2^160)^i) ?_
      have hlt:=mem_range.mp hi
      rw [Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt (hlt80 i hlt)]
      dsimp only [fx,VZ]
      by_cases h:i < zU
      · rw [if_pos h,if_pos h]
      · rw [if_neg h,if_neg h,Nat.zero_mul,Nat.zero_mul,Nat.zero_div]
    have hlt80:∀ i < 2^17,fx i*(J0+2*i+par - R)*Ux/2^80 < 2^80:=fun i hi =>
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 80)).mpr ((hlo_fit i hi).trans_le zdt)
    rw [hLo,zps,Pd 17 160 128 (by decide) (by decide) _ (fun i hi =>by
      split_ifs with h
      · have:=hlt80 i hi; dsimp [fx] at this; rw [if_pos h] at this; exact this.trans ziE
      · exact Nat.two_pow_pos 128)]
    exact (Z9 (by decide +kernel:zU ≤ 2^17) (VZ par)).symm
  · have zpi:XHi160 = word (2^160) (2^17) (fun i =>if i < zU then Qu par i else 0):=by
      have hones_w:zaW.val = word (2^160) (2^17) (fun _ =>1) :=
        zaW.property.trans ((congrArg (zm 160) (by decide +kernel:zgh = 2^17)).trans (QG 160 (2^17) (by decide)))
      have hsum3:(XJ*Jc+X160*Jd)+zaW.val*(2^80 - 1) =
          word (2^160) (2^17) (fun i =>fx i*(J0+2*i+par - R)*Jc+fx i*Jd+(2^80 - 1)):=by
        have ha:XJ*Jc = word (2^160) (2^17) (fun i =>fx i*(J0+2*i+par - R)*Jc) :=
          (congrArg (· * Jc) ziQ).trans (ZQ _ _ _ _)
        have hb:X160*Jd = word (2^160) (2^17) (fun i =>fx i*Jd) :=
          (congrArg (· * Jd) zfj).trans (ZQ _ _ _ _)
        have hc:zaW.val*(2^80 - 1) = word (2^160) (2^17) (fun _ =>2^80 - 1) :=
          (congrArg (· * (2^80 - 1)) hones_w).trans
            ((ZQ _ _ _ _).trans (zT fun _ _ =>Nat.one_mul _))
        have hab:=(congrArg₂ (· + ·) ha hb).trans (Z2 _ _ _ _)
        exact (congrArg₂ (· + ·) hab hc).trans (Z2 _ _ _ _)
      rw [zph]
      simp only [Zg,ZN,Zh,ZP,Qv,Qy,Nat.one_shiftLeft]
      rw [hsum3,zaS.property,Kz,
        VT (by decide:0 < 160) (by decide:80+80 ≤ 160) _ hhi_fit]
      have hlt80:∀ i < 2^17,(fx i*(J0+2*i+par - R)*Jc+fx i*Jd+(2^80 - 1))/2^80 < 2^80:=fun i hi =>
        (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 80)).mpr ((hhi_fit i hi).trans_le zdt)
      apply sum_congr rfl; intro i hi
      dsimp only
      refine congrArg (· * (2^160)^i) ?_
      have hlt:=mem_range.mp hi
      rw [Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt (hlt80 i hlt)]
      dsimp only [fx,Qu]
      by_cases h:i < zU
      · rw [if_pos h,if_pos h]
      · rw [if_neg h,if_neg h,Nat.zero_mul,Nat.zero_mul,Nat.zero_mul,Nat.zero_add]
        exact Nat.div_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos 80) (by decide))
    have hlt80:∀ i < 2^17,(fx i*(J0+2*i+par - R)*Jc+fx i*Jd+(2^80 - 1))/2^80 < 2^80:=fun i hi =>
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 80)).mpr ((hhi_fit i hi).trans_le zdt)
    rw [hHi,zpi,Pd 17 160 128 (by decide) (by decide) _ (fun i hi =>by
      split_ifs with h
      · have:=hlt80 i hi; dsimp [fx] at this; rw [if_pos h] at this; exact this.trans ziE
      · exact Nat.two_pow_pos 128)]
    exact (Z9 (by decide +kernel:zU ≤ 2^17) (Qu par)).symm
noncomputable def J6 :
    UQ.val = word (2^128) zU (VZ 0) ∧
    UP.val = word (2^128) zU (Qu 0) :=
  zxc (by decide) Kw.val zbj.val zfs.val zc2.val
    zen.val UQ.val zem.val UP.val
    (by simpa using Uy) zbj.property zfs.property zc2.property
    zen.property UQ.property zem.property UP.property
noncomputable def zlZ (par i:ℕ) :
    VZ par i*zh ≤ V5*Tiles.edge (J0+2*i+par)*(J0+2*i+par - R):=by
  have hk:Ux*zh ≤ V5*2^80:=by decide +kernel
  have h1:VZ par i*zh*2^80 ≤ V5*Tiles.edge (J0+2*i+par)*(J0+2*i+par - R)*2^80:=by
    have hd:=Nat.div_mul_le_self (Tiles.edge (J0+2*i+par)*(J0+2*i+par - R)*Ux) (2^80)
    calc
      VZ par i*zh*2^80 = (VZ par i*2^80)*zh:=by ring
      _ ≤ (Tiles.edge (J0+2*i+par)*(J0+2*i+par - R)*Ux)*zh:=Nat.mul_le_mul_right zh hd
      _ = Tiles.edge (J0+2*i+par)*(J0+2*i+par - R)*(Ux*zh):=by ring
      _ ≤ Tiles.edge (J0+2*i+par)*(J0+2*i+par - R)*(V5*2^80):=Nat.mul_le_mul_left _ hk
      _ = V5*Tiles.edge (J0+2*i+par)*(J0+2*i+par - R)*2^80:=by ring
  exact Nat.le_of_mul_le_mul_right h1 (Nat.two_pow_pos 80)
noncomputable def zlY (par i:ℕ) :
    V5*Tiles.edge (J0+2*i+par)*(S2*(J0+2*i+par - R)+1) ≤
      Qu par i*(S2*zh):=by
  have hk1:V5*2^80 ≤ Jc*zh:=by decide +kernel
  have hk2:V5*2^80 ≤ Jd*(S2*zh):=by decide +kernel
  set x:=Tiles.edge (J0+2*i+par)
  set jR:=J0+2*i+par - R
  have hd:x*jR*Jc+x*Jd ≤ Qu par i*2^80:=by
    unfold Qu
    have zo2:0 < 2^80:=Nat.two_pow_pos 80
    set B80:=2^80
    change x*jR*Jc+x*Jd ≤ (x*jR*Jc+x*Jd+(B80 - 1))/B80*B80
    have hdm:=Nat.div_add_mod (x*jR*Jc+x*Jd+(B80 - 1)) B80
    have hrm:=Nat.mod_lt (x*jR*Jc+x*Jd+(B80 - 1)) zo2
    rw [Nat.mul_comm] at hdm; omega
  have h1:V5*x*(S2*jR+1)*2^80 ≤ Qu par i*(S2*zh)*2^80:=by
    calc
      V5*x*(S2*jR+1)*2^80
        = x*jR*S2*(V5*2^80)+x*(V5*2^80):=by ring
      _ ≤ x*jR*S2*(Jc*zh)+x*(Jd*(S2*zh)) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hk1) (Nat.mul_le_mul_left _ hk2)
      _ = (x*jR*Jc+x*Jd)*(S2*zh):=by ring
      _ ≤ (Qu par i*2^80)*(S2*zh):=Nat.mul_le_mul_right _ hd
      _ = Qu par i*(S2*zh)*2^80:=by ring
  exact Nat.le_of_mul_le_mul_right h1 (Nat.two_pow_pos 80)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def zaX:{v:ℕ // v = zm 96 zU}:=⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def za0:{v:ℕ // v = Nat.sub (prefixW 96 zU zaX.val) zaX.val}:=⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def K8:{v:ℕ // v = Nat.add (Nat.mul zaX.val (Nat.add J0 1)) (Nat.shiftLeft za0.val 1)}:=by
  refine ⟨?v,?h⟩; case h =>reduce; rfl
noncomputable def zrH:za0.val = word (2^96) zU (fun i =>i):=by
  rw [za0.property,zaX.property,QG 96 zU (by decide)]
  rw [ZN,zaZ (by decide) _ (by simp; decide +kernel),J4 _ _ _ _ (fun i _ =>by simp)]
  apply sum_congr rfl; intro i _; simp
noncomputable def Pe:K8.val = word (2^96) zU (fun i =>J0+2*i+1):=by
  have h1:Nat.mul zaX.val (Nat.add J0 1) = word (2^96) zU (fun _ =>1*(J0+1)):=by
    rw [Zh,Zg]
    exact (congrArg (· * (J0+1)) (zaX.property.trans (QG 96 zU (by decide)))).trans (ZQ _ _ _ _)
  have h2:Nat.shiftLeft za0.val 1 = word (2^96) zU (fun i =>i*2):=by
    have hs:Nat.shiftLeft za0.val 1 = za0.val*2:=by rw [ZP,Nat.shiftLeft_eq]
    exact hs.trans ((congrArg (· * 2) zrH).trans (ZQ _ _ _ _))
  have h3:K8.val = word (2^96) zU (fun i =>1*(J0+1)+i*2):=by
    rw [K8.property,Zg]
    exact (congrArg₂ (· + ·) h1 h2).trans (Z2 _ _ _ _)
  exact h3.trans (zT fun i _ =>by ring)
end NodeBase
end
section
namespace RegTable
open Finset Edges Boxes Words Tiles ShiftPack LogShort Long FastMoeb Center NodeBase
open scoped ArithmeticFunction.Moebius
noncomputable def FD (j:ℕ):ℕ :=
  zb (Nat.div j 256) fun b =>
  zb (Nat.mod j 256) fun r =>
  zb (Kd b).1 fun s =>
  zb (Nat.land (Nat.shiftRight Tiles.lower (Nat.mul 288 r)) (Nat.sub (Nat.shiftLeft 1 120) 1)) fun m =>
  Nat.shiftRight (Nat.add (Nat.mul s m) (Nat.sub (Nat.shiftLeft 1 224) 1)) 224
noncomputable def edgeFast_eq (j:ℕ):FD j = Tiles.edge j:=by
  unfold FD Tiles.edge Tiles.ceilProd
  simp only [bindN_eq]
  have hr:j % 256 < 256:=Nat.mod_lt j (by decide)
  have hm_fit:∀ i < 256,(VM i).1 < 2^120:=fun i hi =>
    ((Tiles.ordered (Edges.atIndex_covers i)).trans (Tiles.micro_upper hi)).trans_lt (Nat.pow_lt_pow_right (by decide) (by decide))
  have hlane:((Tiles.lower >>> (288*(j % 256))) &&& ((1 <<< 120) - 1)) = (VM (j % 256)).1:=by
    rw [Tiles.lower_spec,Nat.one_shiftLeft,Nat.and_two_pow_sub_one_eq_mod]
    have hlw:=Kp 288 256 (fun i =>(VM i).1)
      (fun i hi =>(hm_fit i hi).trans (Nat.pow_lt_pow_right (by decide) (by decide))) hr
    unfold ZT at hlw
    have hdiv_mod:(word (2^288) 256 (fun i =>(VM i).1) >>> (288*(j % 256))) % 2^120 =
        ((word (2^288) 256 (fun i =>(VM i).1) >>> (288*(j % 256))) % 2^288) % 2^120:=by
      exact (Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide:120 ≤ 288))).symm
    rw [hdiv_mod,hlw,Nat.mod_eq_of_lt (hm_fit _ hr)]
  simp only [Zg,ZN,Zh,KH,Kc,ZP,Qv,Qy]
  rw [hlane,Nat.one_shiftLeft,Nat.shiftRight_eq_div_pow]
end RegTable
end

end B6f45

end
