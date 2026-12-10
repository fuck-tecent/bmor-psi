import Conjectures.Cuts.Taskaf9de710fbe2647053d3ac17.Carried05a

-- Carried library definitions and engine lemmas from Conjectures.Cuts.Task6f45adaf7a957b962a2f766b
-- Original author: zhangyanzt, commit b0ae3c5adcaa83d70acb314ef4897116f647f620.

noncomputable section

namespace B6f45
open Real Finset

section
namespace RegTable
open Finset Edges Boxes Words Tiles ShiftPack LogShort Long FastMoeb Center NodeBase
open scoped ArithmeticFunction.Moebius
noncomputable def zl5:ℕ:=0x6c5476c5186c5006c4dd6c4966c48a6c4726c4666c44f6c3fc6c3e46c3c06c3796c36d6c3496c3256c30d6c3016c2c66c2ba6c2966c27e6c24e6c2126c1ca6c19a6c1826c15e6c1526c1096c0cd6c0a96c0786c0546c02f6bff36bfc26bfaa6bf9e6bf866bf796bf616bf306bef36becf6bec36be796be176bdf36bdce6bdc16bd9d6bd5f6bd536bd096bca66bc816bc5c6bc506bc066bbed6bbc86bb966bb716bb4b6bb266bb0d6bab66ba9d6ba916ba786ba526b9fb6b9e26b9af6b9716b9646b93e6b9196b8f36b8da6b8826b8686b8436b7ab6b79e6b7856b75f6b7396b72c6b6ec6b6e06b6c66b6a06b6476b62d6b6206b5fa6b5e06b5ba6b5876b56d6b5476b53a6b4ed6b4c66b4ad6b4396b3de6b3c46b39e6b3776b36a6b3436b31c6b3026b2f56b2b46b2a76b2666b2596b2326b2186b1e46b1bd6b1a26b1956b1546b11f6b0f86b0de6b0d16b0a96b08f6b0196b00b6afe46af956af6d6af1e6af036aedb6ae646ae3c6ae076addf6adc46adb76ad9c6ad4c6ad3e6acfb6acd36acc66ac836ac4d6ac326ac256ac0a6abe16abab6ab836aaee6aab86aa8f6aa746aa4b6aa156a9d16a9a86a99b6a97f6a9206a8f76a8ce6a8b26a8896a87b6a8376a8006a7bb6a7686a75b6a7316a6de6a6b56a68b6a6706a61c6a60e6a5c96a5bb6a5756a5146a4f86a4c06a4a46a46c6a4426a4266a3fc6a3ee6a3d26a3a86a36f6a3456a31b6a2ff6a2d46a2c66a27f6a2716a2556a19d6a1726a1556a12b6a11d6a0f26a0c76a0aa6a0556a0466a01b69ff069fa969f7e69f4469f2769f1969efc69e6c69e2369e1569dcd69dbe69d6769d4a69d3b69cf369c8d69c6f69c6169c0969bc069b9469b8569b6869b3c69b2d69b0169ae469ab769a8b69a5f69a5069a2469a06699ae6994669928698cf698936980d697ef697c2697b369786697596973b6972c6970e696a569687696786964b695a56959669577695686951c694e0694c16943869429693dd693ce693a06938169353692e8692ba6929b6925e69211691e2691b4691866917669148690fb690cc6908e6905f6904069031690126900268fb468fa468f4768f2768ef868ec968eba68e8b68e5c68e0d68d7f68d4068d2068cf168cb268c9268c8268c5268bf368bc368b7468b6468b4468b1468ad468a8468a7468a23689e3689c3689836893268922688d1688c1688a0688706882f687fe687ce687ad6877c6874b6873b686a868687685f4685e3685b2685916854f6851e684fd684cc68458683f4683d3683a16832d682fb682da682c968275682656821168200681ce681ac6817a681696813768115680b06807d6803a680186800767fd467f7f67f3b67f1967f0867eb367e1a67de667dd567db367d3b67d0767cd467c7e67c6c67c3867c1667be267b7a67b6967b1267b0167ade67acd67aaa67a7567a6467a30679d8679a46795e678c06789d6786867821677fe677c9677b767794676ae6768a67655676436760d675d8675b4675a267501674dd674cb674956743b67429673cf6739967387673636732d6731b672c0672ae6728a672536720a671d46719d671666710b67066670536702f66fae66f5166ee366ed066e9866e6166e3c66dcc66db966d8266d1266cb466c3166c0b66bf966bd366b2966b1666ab866a6c66a3366a0d669c16699b66916668dd668b7668a3667f7667d1667976675d66724667106669c666626663c665ee665b46658d6653f664ca664696642e6641b663b9663a56636a6634366308662cd662426621b66207661a46616966119660dd660b5660a26602a65fc665f8a65f4d65f1165efd65e8465e4865de365dcf65d5565d1865cb365c3865c2465bfb65b8065b6c65b2e65b0565af165ac8659d0659bc6597e65954658c36589a6585b658466581d6578b657616570d656e36568f65650655e7655d2655a8655686555365514654e9654d4654aa6542a6536a653556532a652ea65294651e8651a86519265126651116500c64fe164fcb64fa064f5e64ec564e5864e4264dbe64d7c64d3a64d0e64cf864ccc64c8964c0464bc264bab64b2664ab664aa064a5d64a306499364922648df648846484064813647fc647b86478b646a764635645d964595645226450b64498644806443b643c7643b06433c64325642df642b16429964253641de641526413a6410b640f4640c56407e63ff163fd963faa63f1b63f0463ebc63e8d63e7563db663d2663cde63cc663c9663c3663bee63b2c63ae363acb63a08639bf639766395e63914638cb6389963881637ed63759636dd6367a63630635e5635b36351d63504634b9634876346e63423633f0633a56330d632a86327563210631c4631446312b630f86304462ff762fc462faa62f2a62ec262e7562e4162d8b62d0962cef62cbb62ca062b8062b6662b3162ae262a7862a29629f46298a62955629056284a62815627fa62759626d26268262631625df6257362522624eb624996242c623da623a46235162336622ac6229162207621eb62198621616210e620f26209f620676204b61fbf61f6c61ec361e5361d1c61d0061cc761cab61c7261c0061b1b61aff619fc619a66196c61915618be618a1617b96179b61709616ec6163c61601615a96155161533614db6149f61446613ed61394613766131d611d36111f61100610c4610a660ff060f9560f5860ede60ea160e2760dcb60d1260cd560c7860bbe60b9f60b6160a87609eb609cb6092e608d0608b060813606d56067660636605b660576605166049560455603d460393602b06026f601ec6014960128600c65ff5b5ff3a5fed75fe735fe305fd475fc7e5fc3a5fbd55fb705fb4e5fae95fa835f9d95f9735f9515f8845f81d5f7d85f7715f6e65f67f5f6395f5465f42e5f40b5f3c55f35b5f3385f2645f21d5f1b35f0b95f0725f04e5efe35ef2f5ef0b5ee565edea5edc65ed7d5ed105ecec5ec7e5ec355ec115ebc75eb595eaeb5ea585ea0e5e9e95e92f5e82b5e7bb5e7705e74a5e6ff5e6695e53a5e5145e4305e28b5e2185e1f15e17d5e1305e1095e0955dfd25de725de4b5dd865dc985dc715dc215dbaa5db0a5da1a5d9a15d9515d8355d7e45d7bb5d7415d64c5d5d15d57f5d5035d4da5d4875d40b5d2e85d26b5d2175d1995d16f5d0f15cf1f5cef55cdf45cd9f5cd1e5cc9d5cc725cbf05cb9a5cb6e5ca955ca125c9635c90b5c8e05c77f5c6cd5c6485c5ef5c42e5c3d45c34d5c23d5c1865c0a15c0745c0185bf8d5bf5f5bded5bdbe5bca65bbbb5bb8c5bb2e5bafe5b9e25b9535b8655b7145b6235b5f25b5605b4ff5b46d5b3a95b3465b3155b2b35b21f5b1585b0c35af975ae9c5ae695acd45aca15ac3b5aad55aa3b5a9a05a8685a7645a72f5a6c65a6925a6295a58a5a4175a26c5a1945a05059f4059df759dc059d5259cac59b2859ab859a1059967598be59886597dc596bf596865952e5940e593d459360590a25906758ff158f4058ceb58bbe58b0858acb58a155899b5895e588a65882b587725867a585fe58504584875838b582ce5824f581905801057f0f57e4d57d8a57c0257b3d57ab957a77579f3579b057863576d157606575c25753b5742a5735d572d45728f572055701f56ec156c4456b2756a4f569775649c563bd56372561b15611b560cf5603855f5455f0855e2255d8955d3c55a82558fa5572055631555e1554f0553fe5535d551745502b54f3454e3a54c9954b485499f5494a545955448f54388542275411c5401053f5c53f0253e4e53b1953a04539a8537d653779535a2534855342653247531e7530c45300252db652c8d52aff529d2528a3527d85250b523d55229c521cb5202651e1251c6451b8c5174451666515f651516511ff5111b510a850fc350c9550a48509d1508e35086b5061150597502b95004c4fcda4fbdb4f9d94f8d64f74f4f5404f4374f2a64f1124eef34ec424ea144e7524e5164e3644e2414decc4de384dc764dab04d97f4d8e64d5e14d2324d1934d0534ce704cc874cbe34c9f54c8014c4b44c2b24c2064bffd4bdee4ba744b8564b1d64b11a4aca14aa5a4a8d24a5b74a4254a0f749c1849a714999c497f04948c491f74903948d9448cb14882f48745482a247ed747cea479014760547401470f146dd4469994665c4642c4631245d7445a01451b544f4544e0a44b8e4429743bed43a90437cf4339b4322f42dda4296c424e341d1441b7b41699413464119740e2d4038e3f8503f6603f26f3f06f3e61c3e3fa3dd6e3d6a73d2003cacc3c3513c0c13b36b3b0a23a8093a21538ba8384bd3812e379de3761a36e5835dd13506a346ef337c43326f3274d3154930ee32fa4b2e33a2d2262c9012b54b00000
noncomputable def znC:ℕ:=0x4601800c01102400600c00600b02a00c01202300601201200c00601e00601200c01801e02401800c01200602401e01201901201201e01900c00600c00600c01901e01200602503101201300601201f00602503201201300602500c01301901201301300c02c00c00600d01302b00d01901f00701301201300d02c00d01204c00700c01301300702000600d01302c00d00701300d01301900d01300702601400c03a02e00d01301300701301400d00602100602100601400d01a01400d00602101a01400d00601400d03b00701402701402800d01403c01401a01400e00600e02800702101400702101b00e00600e01401b01404b01b01400e01401b02201500600e03001401500e01400702201c02202a00601502a01401500e02a00702200702303100e01c00e01c01500e01500700e01501c01501500e01600702300700e05c01600e01500801501500f02a00801501602301601d00e00700f04802400702400802b00f00702403300f00702c02501600700f01600701600f01601601600801600f02c03400f02c01e04300f01700701701600f00800f03400f00801605300800f00802601e00f04500702600801700f01703601700f01f02601801701700801702701701f01701000701000802700802e01001801700801701802704702001001702001000801802f01802800801001802002800802802001002002900802800801101802001901801001901800804a01004a00801901002101901001903a03201001903a01901100802a00802a00901901101900801901103301902201100801a02a02201100902a04d01a00801103c01a01a02b00901a01101a03400802c00801200901101a00901a02c01a02304f01101b02301201a00901207301201a00901b01b01200905001200901b02d00902d01b00901201b00902e00901201b02501b01b01c02d05300901204102e03800901c01b01303800901c03802f04101300a01205500a02f02601c01302601304301c01300a05601301d01d01d00a03a01d01302701d01302703b03001e00903100a01e01301e01d04601300a03201e02701e01400a03c03201e01e01e00a03d01e03200a03d01f03303d00a01403e00a01f01400a01507c00a01f01504801501f00b01404901502a01502a02003400b01502000a02001500b01504006000a01602002b05602000b03600a08301500b01602104c03700b04202102101600b01602104302100b04303800b02101704e03902102e02201600c02201607203902e02203a00b03a00c02203a00c03a00b02301700c02303b04600c01700c01702404600c01804700c02401700c06004802400c01803002406102400c06202402500c02502401900c04a04a03e03202502501904b00d02501900d02501a02504c03301903302604000c01a05a02601a00d04003402601a05b04100d01b00d09000d01a02803502701b03501a02805e01a00e05004402802802903602901b02903702901b02900e04500d04500e02a01b02a00e02901c00e04602a05403809c00e01c00f01c03907200e08202b01d02b02c00e07400f04900f05801d02c02c00f02c01e02d02c02d00f02c0a505a01001e00f05b02d01f03d01e03d02e05d01e02f05d00f01f06d04e01004f02f01004e09f0300200400200300400200410200720200420510110310b501103203102207406502203203301103203305503301106703302303304603302307a08c01102303501206a02303507d02401203505a01205b03601202403701203702401202503703704a02501205d08203802601302504b0980130720d203a01303a02701303a0620b001306307701302803c05007803c02908d02901403d07b03d02903e01502903e09203e02a03f01503f0e901508102a04104001604102b01606c04205702c0160b005904302c0e102d04308805c07201702e0450170ba01708c07501802f01808e0470770a907801904903004906203201803104b06304a09607e0190cb0190330b304d04e09c08201a03501a0340500b90d606c0a20880a401c0370530c203805405405501c05508e01d0ac09001d03a15f01d03b05912a09705b01e05b03d01f05c03d05d07c03e07d03e07e05f03f0600c00800610620c40620420210420220a60c90660220430890660450220450f30af13f08e06c06c26e06f0260e004c02504c07202607304c02715d0c40ed0770280790790500f50a407c07d0d10a80d402b1da0830840b008608605a02d05a19a08b02e0e902e0ec08e0300ef0300920611260940c709709706616609b09d0680d310a0d706c22406f03807018b07203a07319612703b07703c12d03d16f1371b907f1010820c31080840c90ca10f15911716111e0d90911bb04a0e10e309804d1821d804f0a00f20f40520f70fa1a71010561041081bd10f34005e23c1240c418d0c91972700d306b0d61b214a0df1530712410752521e50f71f417e10218818f21d19f11808d2cf1b942613809e13e47b3560ae16021a0b622b2372443e80cc2711aa0d71b555059f0f81f810052a11134636325439a3bd1486ab16544c2fab373751c83a81e23e18436b44bd7962aa5916bd
noncomputable def FB (p:ℕ):ℕ :=
  match p with
  | 37 =>0x12d005500059f000f8001f8001000052a001110034600363002540039a003bd00148006ab001650044c002fa00b3700376001c7003a8001e2003e100843006b4004be00795002aa00592009010033400a4b00b890088a004921323d
  | 41 =>0x241000f8001f8001000052a001110034600363002540039a003be00147006ac001640044c002fb00b3600376001c7003a8001e2003e100844006b3004be00795002ab00591009010033400a4b00b890088a00e6d1323d
  | 43 =>0x9f00100005290011200345003640025400399003be00148006ab001640044d002fa00b3600376001c7003a9001e2003e100843006b3004be00795002ab00591009020033300a4c00b8900d1c009db136cf
  | 47 =>0x295003640025400399003be00148006ab001640044d002fa00b3700375001c7003a9001e2003e100843006b3004be00795002ab00591009020033300a4c0141300492009db13f59
  | 53 =>0x5e003bd00148006ab001650044c002fa00b3700376001c7003a8001e2003e100843006b4004be00795002ab005910090100334015d40088a00492009db14ae2
  | 59 =>0x1c3001640044d002fa00b3600376001c7003a8001e2003e100844006b3004be00795002ab005910090200d7f00b880088a00493009db1552d
  | 61 =>0x440002fa00b3700376001c7003a8001e2003e100843006b4004be00795002ab0059100c3500a4b00b890088a00492009db15861
  | 67 =>0x96f00376001c7003a8001e2003e100844006b3004be00795002ab00e930033300a4c00b880088a00493009db15aa5006bd
  | _ =>0
noncomputable def FC (p:ℕ):ℕ :=
  match p with
  | 37 =>0x6c3796b8da6ad9c6abab6a7bb6a5bb69b6869946692ba68bf36874b680186789d6760d668b7665ee65d5565761640f463a086367a62f2a62b66623a46131d605b65fc3a5ed105e7bb5dc985ca955c42e5af97598865877257e4d2b54b
  | 41 =>0x6c1526bf616bb716b9716af1e6acfb6a67069fa969b01693ce68c52689c367c6c679a46710b66b16654aa64dbe64a30642df63f1b63759626d26196c60ff0600c65fb705f04e5de4b5d7e45c34d5ac3b59b2857e4d2c901
  | 43 =>0x6c4966c2966b8436b6206af956a8ce6a42669cf369577692e868591682c967a306743b65dcf656e36535564c04648406407e62ff76229161915609eb604955f9735e7705e1095cc725b56059b28587722d226
  | 47 =>0x6c0a96b9e26b53a6ae076a68b6a3fc696a5693dd68b446854f66ee3667f76646965d1865954651926410b633a562a2961aff615a960a875f8845f21d5dd865b5605ac3b598862e33a
  | 53 =>0x6c5186bd9d6bb0d6adb76aaee6a25569c61685f467f0867b7a6742967066668a36581d64ab66413a6321062cbb6219860f956092e5dd865cc725c34d5af972fa4b
  | 59 =>0x6c24e6bf866b6ec6b0f869a8b693a069012688c1684fd67d3b66cb465f4d655d2646a764152636306242c6092e5f21d5e1095d7e45c42e30ee3
  | 61 =>0x6bd536b75f6a0f269a066967868f2768b64683a16731b665b465c3864d0e647b863c966242c60f955f8845e7705de4b5ca9531549
  | 67 =>0x6b2f56ac0a6a87b6a12b69d67695a56851e677b766e3c65f11659bc63c96636306219860a875f9735f04e5dc983274d
  | _ =>0
structure KO where
  il:ℤ
  iu:ℤ
  mass:ℤ
  ll:ℤ
  lu:ℤ
  nz:ℕ
noncomputable def zfL:KO:=⟨0,0,0,0,0,0⟩
noncomputable def EJ (s:KO) (m:ℤ) (j d:ℕ):KO :=
  let inv:=za1 ((F:ℤ)*m) d
  let b:=times m ⟨j,(j:ℤ)+1⟩
  ⟨s.il+inv.lo,s.iu+inv.hi,s.mass+m,s.ll+b.lo,s.lu+b.hi,s.nz+(if m = 0 then 0 else 1)⟩
noncomputable def zsj (s:KO) (j d:ℕ):EJ s 0 j d = s:=by
  cases s; simp [EJ,za1,times]
noncomputable def VQ (D:Finset ℕ):KO :=
  ⟨(VJ D).lo,(VJ D).hi,EF D,(FQ D).lo,(FQ D).hi,Jh D⟩
noncomputable def zkT {d:ℕ} {D:Finset ℕ} (fresh:d ∉ D) :
    VQ (insert d D) = EJ (VQ D) (μ d) (YP d) d:=by
  have hnz:d ∉ D.filter (fun e =>μ e ≠ 0):=by simp [fresh]
  by_cases active:μ d = 0
  · simp [VQ,EJ,zaR,VJ,FQ,EF,Jh,Boxes.sum,
      fresh,filter_insert,active,za1,times,add_comm]
  · simp [VQ,EJ,zaR,VJ,FQ,EF,Jh,Boxes.sum,
      fresh,filter_insert,active,hnz,add_comm]
noncomputable def Ky (s:KO):ℤ :=
  let b:=add (times s.mass ⟨(lbB:ℤ) - R,(lbB:ℤ)+1 - R⟩) ⟨s.ll,s.lu⟩
  ((UO:ℤ)*b.lo)/(zh:ℤ)
noncomputable def Kx (s:KO):ℤ :=
  let b:=add (times s.mass ⟨(lbB:ℤ) - R,(lbB:ℤ)+1 - R⟩) ⟨s.ll,s.lu⟩
  (-((-((UO:ℤ)*b.hi))/(zh:ℤ)))
noncomputable def zgo (D:Finset ℕ):Ky (VQ D) = Blo D:=rfl
noncomputable def zgn (D:Finset ℕ):Kx (VQ D) = Bhi D:=rfl
structure Il where
  dLo:ℕ
  dHi:ℕ
  len:ℕ
  st :KO
structure KN where
  ok:Bool
  d:ℕ
  logsW:ℕ
  lensW:ℕ
  curSt:KO
  prevD:ℕ
  acc:List Il
noncomputable def zba (filterP ZJ:ℕ) (st:KN):KN :=
  match st with
  | ⟨false,d,logsW,lensW,curSt,prevD,acc⟩ =>⟨false,d,logsW,lensW,curSt,prevD,acc⟩
  | ⟨true,d,logsW,lensW,curSt,prevD,acc⟩ =>
    match (Nat.beq filterP 0 || Nat.beq (Nat.mod d filterP) 0) with
    | false =>
      if Nat.ble d 62 then ⟨true,Nat.add d 1,logsW,lensW,curSt,d,acc⟩
      else ⟨true,Nat.add d 1,logsW,lensW,curSt,prevD,acc⟩
    | true =>
      match IZ d with
      | m =>
        match (m != 0) with
        | false =>
          if Nat.ble d 62 then ⟨true,Nat.add d 1,logsW,lensW,curSt,d,acc⟩
          else ⟨true,Nat.add d 1,logsW,lensW,curSt,prevD,acc⟩
        | true =>
          zb (Nat.land logsW 1048575) fun j =>
          if !(Nat.ble (FD j) d && Nat.ble (Nat.add d 1) (FD (Nat.add j 1))) then
            ⟨false,d,0,0,curSt,prevD,[]⟩
          else
            zb (Nat.shiftRight logsW 20) fun logsW' =>
            match EJ curSt m j d with
            | nextSt =>
              if Nat.ble d 62 then ⟨true,Nat.add d 1,logsW',lensW,nextSt,d,acc⟩
              else
                zb (Nat.land lensW (Nat.sub (Nat.shiftLeft 1 ZJ) 1)) fun L =>
                zb (Nat.shiftRight lensW ZJ) fun lensW' =>
                ⟨true,Nat.add d 1,logsW',lensW',nextSt,d,⟨prevD,d,L,curSt⟩ :: acc⟩
noncomputable def Fm (f:KN → KN):ℕ → KN → KN
  | 0,st =>f st
  | k+1,st =>
    match Fm f k st with
    | st1 =>Fm f k st1
noncomputable def zkZ (f:KN → KN) (st:KN):KN :=
  Fm f 5 (Fm f 7 (Fm f 13 st))
noncomputable def zdk (ZJ:ℕ) (st:KN):Bool × List Il :=
  if !st.ok then (false,[])
  else
    let zq4:=Nat.sub (Nat.shiftLeft 1 ZJ) 1
    let L:=Nat.land st.lensW zq4
    (true,(⟨st.prevD,st.d,L,st.curSt⟩ :: st.acc).reverse)
noncomputable def zgu (filterP ZJ logsW lensW:ℕ):Bool × List Il :=
  zdk ZJ (zkZ (zba filterP ZJ) ⟨true,1,logsW,lensW,zfL,0,[]⟩)
noncomputable def YS (filterP m:ℕ):Finset ℕ :=
  if filterP = 0 then (Icc 1 m).filter (fun d =>d.Coprime zh)
  else (Icc 1 m).filter (fun d =>d.Coprime zh ∧ filterP ∣ d)
noncomputable def zmL (x:ℕ):YS 0 (x/B) = VO B x:=by
  unfold YS VO; simp
noncomputable def FA {p:ℕ} (hp:0 < p) (x:ℕ):YS p (x/B) = KB p B x:=by
  unfold YS KB VO
  rw [if_neg hp.ne']
  ext d; simp only [mem_filter]; tauto
noncomputable def Ik (filterP targetD:ℕ) (st:KN):Prop :=
  st.ok = true →
    st.d = targetD ∧
    (62 ≤ st.d - 1 ∨ st.acc = []) ∧
    st.prevD ≤ st.d - 1 ∧
    (∀ m,st.prevD ≤ m → m < st.d → VQ (YS filterP m) = st.curSt) ∧
    (∀ pc ∈ st.acc,∀ m,pc.dLo ≤ m → m < pc.dHi → VQ (YS filterP m) = pc.st)
noncomputable def zug (filterP ZJ targetD:ℕ) (hd_pos:0 < targetD) (hd_le:targetD ≤ 11840)
    (st:KN) (hinv:Ik filterP targetD st) :
    Ik filterP (targetD+1) (zba filterP ZJ st):=by
  rcases st with ⟨ok,d,logsW,lensW,curSt,prevD,acc⟩
  cases ok
  · intro h; exact absurd h Bool.false_ne_true
  · dsimp only [Ik] at hinv
    obtain ⟨rfl,hd_or,hprev,hcur,hacc⟩:=hinv rfl
    have hm_eq:IZ d = if d.Coprime zh then μ d else 0:=znI (by omega)
    have hprev_st:VQ (YS filterP (d - 1)) = curSt:=hcur (d - 1) hprev (by omega)
    have Ix:Icc 1 d = insert d (Icc 1 (d - 1)):=by
      ext k; simp only [mem_Icc,mem_insert]; omega
    have hfresh:d ∉ YS filterP (d - 1):=by
      unfold YS; split_ifs <;> simp <;> omega
    have hbranch_same:∀ (logsW':ℕ) (hnext:VQ (YS filterP d) = curSt),
        Ik filterP (d+1)
          (if Nat.ble d 62 then ⟨true,Nat.add d 1,logsW',lensW,curSt,d,acc⟩
           else ⟨true,Nat.add d 1,logsW',lensW,curSt,prevD,acc⟩):=by
      intro logsW' hnext
      by_cases hd62:Nat.ble d 62 = true
      · rw [if_pos hd62]
        have hd_le62:d ≤ 62:=Nat.le_of_ble_eq_true hd62
        have hacc_nil:acc = []:=hd_or.resolve_left (by omega)
        intro _
        refine ⟨rfl,Or.inr hacc_nil,by dsimp only; rw [Zg]; omega,?_,hacc⟩
        intro m hm1 hm2; dsimp only at hm1 hm2; rw [Zg] at hm2
        have hmd:m = d:=by omega
        subst hmd; exact hnext
      · rw [if_neg hd62]
        have hd_gt62:¬ d ≤ 62:=fun h =>hd62 (Nat.ble_eq.mpr h)
        intro _
        refine ⟨rfl,Or.inl (by dsimp only; rw [Zg]; omega),by dsimp only; rw [Zg]; omega,?_,hacc⟩
        intro m hm1 hm2; dsimp only at hm1 hm2; rw [Zg] at hm2
        by_cases hmd:m = d
        · subst hmd; exact hnext
        · exact hcur m hm1 (by omega)
    unfold zba
    dsimp only
    cases hfilt:(Nat.beq filterP 0 || Nat.beq (Nat.mod d filterP) 0)
    · have hf0:filterP ≠ 0:=by
        intro h; subst h; simp at hfilt
      have hndvd:¬ filterP ∣ d:=by
        intro hdvd
        have Ye:Nat.beq (Nat.mod d filterP) 0 = true:=by
          change Nat.beq (d % filterP) 0 = true; rw [Nat.mod_eq_zero_of_dvd hdvd]; rfl
        rw [Ye,Bool.or_true] at hfilt; cases hfilt
      have hnext:VQ (YS filterP d) = curSt:=by
        have hsame:YS filterP d = YS filterP (d - 1):=by
          unfold YS
          rw [if_neg hf0,if_neg hf0,Ix,filter_insert,if_neg (fun hc =>hndvd hc.2)]
        rw [hsame,hprev_st]
      exact hbranch_same logsW hnext
    · cases hact:(IZ d != 0)
      · have hm0:IZ d = 0:=by simpa using hact
        have hnext:VQ (YS filterP d) = curSt:=by
          by_cases Yf:d.Coprime zh
          · have hmu0:μ d = 0:=by rw [hm_eq,ite_eq_left Yf] at hm0; exact hm0
            by_cases YW:filterP = 0 ∨ filterP ∣ d
            · have hins:YS filterP d = insert d (YS filterP (d - 1)):=by
                unfold YS
                rcases YW with rfl | hdvd
                · rw [if_pos rfl,if_pos rfl,Ix,filter_insert,if_pos Yf]
                · by_cases hf0:filterP = 0
                  · rw [if_pos hf0,if_pos hf0,Ix,filter_insert,if_pos Yf]
                  · rw [if_neg hf0,if_neg hf0,Ix,filter_insert,if_pos ⟨Yf,hdvd⟩]
              rw [hins,zkT hfresh,hmu0,zsj,hprev_st]
            · have hsame:YS filterP d = YS filterP (d - 1):=by
                unfold YS
                have hf0:filterP ≠ 0:=fun h =>YW (Or.inl h)
                have hndvd:¬ filterP ∣ d:=fun h =>YW (Or.inr h)
                rw [if_neg hf0,if_neg hf0,Ix,filter_insert,if_neg (fun hc =>hndvd hc.2)]
              rw [hsame,hprev_st]
          · have hsame:YS filterP d = YS filterP (d - 1):=by
              unfold YS
              by_cases hf0:filterP = 0
              · rw [if_pos hf0,if_pos hf0,Ix,filter_insert,if_neg Yf]
              · rw [if_neg hf0,if_neg hf0,Ix,filter_insert,if_neg (fun hc =>Yf hc.1)]
            rw [hsame,hprev_st]
        exact hbranch_same logsW hnext
      · simp only [bindN_eq]
        set j:=Nat.land logsW 1048575
        by_cases hokLog:(Nat.ble (FD j) d && Nat.ble (Nat.add d 1) (FD (Nat.add j 1))) = true
        · rw [hokLog,Bool.not_true,if_neg Bool.false_ne_true]
          have hm_ne:IZ d ≠ 0:=by simpa using hact
          have Yf:d.Coprime zh:=by
            by_contra hnc; rw [hm_eq,ite_eq_right hnc] at hm_ne; exact hm_ne rfl
          have hmu_eq:IZ d = μ d:=by rw [hm_eq,ite_eq_left Yf]
          have hdiv_ins:YS filterP d = insert d (YS filterP (d - 1)):=by
            unfold YS
            rcases Bool.or_eq_true_iff.mp hfilt with hf0 | hfd
            · have hf0':filterP = 0:=Nat.eq_of_beq_eq_true hf0
              rw [if_pos hf0',if_pos hf0',Ix,filter_insert,if_pos Yf]
            · by_cases hf0':filterP = 0
              · rw [if_pos hf0',if_pos hf0',Ix,filter_insert,if_pos Yf]
              · have hdvd:filterP ∣ d:=Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hfd)
                rw [if_neg hf0',if_neg hf0',Ix,filter_insert,if_pos ⟨Yf,hdvd⟩]
          obtain ⟨hle1,hle2⟩:=Bool.and_eq_true_iff.mp hokLog
          have hj_cap:j+1 ≤ 1378559:=by
            have:j < 2^20:=by
              change logsW &&& ((1 <<< 20) - 1) < 2^20
              rw [Nat.one_shiftLeft,Nat.and_two_pow_sub_one_eq_mod]
              exact Nat.mod_lt _ (by decide)
            omega
          have he1:Tiles.edge j ≤ d:=by
            have:=Nat.le_of_ble_eq_true hle1; rwa [edgeFast_eq] at this
          have he2:d < Tiles.edge (j+1):=by
            have:=Nat.le_of_ble_eq_true hle2; rw [edgeFast_eq,Zg,Zg] at this; omega
          have hj_le:j ≤ YP d:=(TilesChecked.cutoff (by omega) hd_pos).mp he1
          have hj_lt:YP d < j+1 :=
            Nat.lt_of_not_ge fun hge =>he2.not_ge ((TilesChecked.cutoff hj_cap hd_pos).mpr hge)
          have hj_eq:j = YP d:=by omega
          have hnext:VQ (YS filterP d) = EJ curSt (IZ d) j d:=by
            rw [hdiv_ins,zkT hfresh,hprev_st,hmu_eq,hj_eq]
          by_cases hd62:Nat.ble d 62 = true
          · rw [if_pos hd62]
            have hd_le62:d ≤ 62:=Nat.le_of_ble_eq_true hd62
            have hacc_nil:acc = []:=hd_or.resolve_left (by omega)
            intro _
            refine ⟨rfl,Or.inr hacc_nil,by dsimp only; rw [Zg]; omega,?_,hacc⟩
            intro m hm1 hm2; dsimp only at hm1 hm2; rw [Zg] at hm2
            have hmd:m = d:=by omega
            subst hmd; exact hnext
          · rw [if_neg hd62]
            have hd_gt62:¬ d ≤ 62:=fun h =>hd62 (Nat.ble_eq.mpr h)
            intro _
            refine ⟨rfl,Or.inl (by dsimp only; rw [Zg]; omega),by dsimp only; rw [Zg]; omega,?_,?_⟩
            · intro m hm1 hm2; dsimp only at hm1 hm2; rw [Zg] at hm2
              have hmd:m = d:=by omega
              subst hmd; exact hnext
            · intro pc hpc m hm1 hm2
              simp only [List.mem_cons] at hpc
              rcases hpc with rfl | hmem
              · exact hcur m hm1 hm2
              · exact hacc pc hmem m hm1 hm2
        · have hbf:(Nat.ble (FD j) d && Nat.ble (Nat.add d 1) (FD (Nat.add j 1))) = false :=
            Bool.eq_false_iff.mpr hokLog
          rw [hbf,Bool.not_false,if_pos rfl]
          intro h; exact absurd h Bool.false_ne_true
noncomputable def zfM (filterP ZJ:ℕ) :
    ∀ k d st,0 < d → d+2^k ≤ 11841 →
    Ik filterP d st →
    Ik filterP (d+2^k) (Fm (zba filterP ZJ) k st):=by
  intro k
  induction k with
  | zero =>
    intro d st hd hle hinv
    simpa [Fm] using zug filterP ZJ d hd (by omega) st hinv
  | succ k ih =>
    intro d st hd hle hinv
    dsimp only [Fm]
    have h2k:=Nat.two_pow_pos k
    have h1:=ih d st hd (by rw [pow_succ'] at hle; omega) hinv
    have h2:=ih (d+2^k) (Fm (zba filterP ZJ) k st) (by omega) (by rw [pow_succ'] at hle; omega) h1
    simpa only [pow_succ',Nat.two_mul,Nat.add_assoc] using h2
noncomputable def znL (filterP ZJ targetD:ℕ) (st:KN)
    (hinv:Ik filterP targetD st) :
    (zdk ZJ st).1 = true →
    ∀ pc ∈ (zdk ZJ st).2,∀ m,pc.dLo ≤ m → m < pc.dHi → VQ (YS filterP m) = pc.st:=by
  intro hok pc hpc m hm1 hm2
  unfold zdk at hok hpc
  cases hst_ok:st.ok
  · rw [hst_ok,Bool.not_false,if_pos rfl] at hok; exact absurd hok Bool.false_ne_true
  · rw [hst_ok,Bool.not_true,if_neg Bool.false_ne_true] at hpc
    obtain ⟨_,_,_,hcur,hacc⟩:=hinv hst_ok
    simp only [List.mem_reverse,List.mem_cons] at hpc
    rcases hpc with rfl | hmem
    · exact hcur m hm1 hm2
    · exact hacc pc hmem m hm1 hm2
noncomputable def zs4 (filterP ZJ:ℕ) (st0:KN)
    (h0:Ik filterP 1 st0) :
    Ik filterP 8353 (zkZ (zba filterP ZJ) st0):=by
  have h1:=zfM filterP ZJ 13 1 st0 (by decide +kernel) (by decide +kernel) h0
  have h2:=zfM filterP ZJ 7 (1+2^13) _ (by decide +kernel) (by decide +kernel) h1
  have h3:=zfM filterP ZJ 5 (1+2^13+2^7) _ (by decide +kernel) (by decide +kernel) h2
  exact h3
noncomputable def zmq (filterP ZJ logsW lensW:ℕ) :
    let res:=zgu filterP ZJ logsW lensW
    res.1 = true →
    ∀ pc ∈ res.2,∀ m,pc.dLo ≤ m → m < pc.dHi → VQ (YS filterP m) = pc.st:=by
  have h0:Ik filterP 1 ⟨true,1,logsW,lensW,zfL,0,[]⟩:=by
    intro _; refine ⟨rfl,Or.inr rfl,le_rfl,?_,fun _ h =>by cases h⟩
    intro m _ hm; dsimp only at hm; have:m = 0:=by omega
    subst this; simp [VQ,YS,zfL,VJ,FQ,EF,Jh,Boxes.sum]
  exact znL filterP ZJ 8353 _ (zs4 filterP ZJ _ h0)
noncomputable def VF:List Il → ℕ
  | [] =>0
  | p :: ps =>Nat.add p.len (VF ps)
noncomputable def zdJ (divp:Bool) (xW xlLoW xlHiW j1W:ℕ) (pc:Il):Bool × ℕ × ℕ × ℕ :=
  let L:=pc.len
  if Nat.beq L 0 then (false,0,0,0)
  else
    let xFirst:=Nat.land xW (Nat.sub (Nat.shiftLeft 1 96) 1)
    let xLast:=Nat.shiftRight xW (Nat.mul 96 (Nat.sub L 1))
    let okX:=Nat.ble (Nat.mul pc.dLo B) xFirst && Nat.ble (Nat.add xLast 1) (Nat.mul pc.dHi B)
    let blo:=Ky pc.st
    let bhi:=Kx pc.st
    if !divp then
      let okS:=decide (0 ≤ pc.st.il ∧ 0 ≤ pc.st.iu ∧ pc.st.iu ≤ F ∧
        bhi ≤ (QJ:ℤ) ∧ blo ≤ (QJ:ℤ) ∧
        ((QJ:ℤ) - blo).toNat < 2^68 ∧ ((QJ:ℤ) - bhi).toNat < 2^68)
      if !(okX && okS) then (false,0,0,0)
      else
        zb (zm 128 L) fun Fk =>
        zb (Nat.mul Fk (Nat.sub (Nat.shiftLeft 1 68) 1)) fun zch =>
        zb (Nat.add (Nat.land (Nat.shiftRight (Nat.mul xlLoW pc.st.il.toNat) 44) zch)
          (Nat.mul Fk ((QJ:ℤ) - bhi).toNat)) fun gLo =>
        zb (Nat.add (Nat.land (Nat.shiftRight (Nat.add (Nat.mul xlHiW pc.st.iu.toNat)
          (Nat.mul Fk (Nat.sub F 1))) 44) zch)
          (Nat.mul Fk ((QJ:ℤ) - blo).toNat)) fun gHi =>
        zb (Nat.mul j1W pc.st.nz) fun nzJ =>
        (true,gLo,gHi,nzJ)
    else
      let okS:=decide (pc.st.il ≤ 0 ∧ pc.st.iu ≤ 0 ∧ (-pc.st.il) ≤ F ∧
        -(Vc:ℤ) ≤ blo ∧ -(Vc:ℤ) ≤ bhi ∧
        (blo+(Vc:ℤ)).toNat < 2^64 ∧ (bhi+(Vc:ℤ)).toNat < 2^64)
      if !(okX && okS) then (false,0,0,0)
      else
        zb (zm 128 L) fun Fk =>
        zb (Nat.mul Fk (Nat.sub (Nat.shiftLeft 1 68) 1)) fun zch =>
        zb (Nat.add (Nat.land (Nat.shiftRight (Nat.mul xlLoW (-pc.st.iu).toNat) 44) zch)
          (Nat.mul Fk (blo+(Vc:ℤ)).toNat)) fun dLo =>
        zb (Nat.add (Nat.land (Nat.shiftRight (Nat.add (Nat.mul xlHiW (-pc.st.il).toNat)
          (Nat.mul Fk (Nat.sub F 1))) 44) zch)
          (Nat.mul Fk (bhi+(Vc:ℤ)).toNat)) fun dHi =>
        zb (Nat.mul j1W pc.st.nz) fun nzJ =>
        (true,dLo,dHi,nzJ)
noncomputable def JL (divp:Bool):ℕ → List Il → ℕ → ℕ → ℕ → ℕ → Bool × ℕ × ℕ × ℕ
  | _,[],_,_,_,_ =>(true,0,0,0)
  | _,[pc],xW,xlLoW,xlHiW,j1W =>zdJ divp xW xlLoW xlHiW j1W pc
  | 0,_,_,_,_,_ =>(false,0,0,0)
  | fuel+1,ps,xW,xlLoW,xlHiW,j1W =>
    let half:=Nat.div ps.length 2
    let leftPs:=ps.take half
    let rightPs:=ps.drop half
    zb (VF leftPs) fun nL =>
    zb (Nat.mul 96 nL) fun s96 =>
    zb (Nat.mul 128 nL) fun s128 =>
    zb (Nat.shiftRight xW s96) fun xR =>
    zb (Nat.sub xW (Nat.shiftLeft xR s96)) fun xL =>
    zb (Nat.shiftRight xlLoW s128) fun lR =>
    zb (Nat.sub xlLoW (Nat.shiftLeft lR s128)) fun lL =>
    zb (Nat.shiftRight xlHiW s128) fun hR =>
    zb (Nat.sub xlHiW (Nat.shiftLeft hR s128)) fun hL =>
    zb (Nat.shiftRight j1W s96) fun jR =>
    zb (Nat.sub j1W (Nat.shiftLeft jR s96)) fun jL =>
    match JL divp fuel leftPs xL lL hL jL with
    | (okL,gLoL,gHiL,nzL) =>
      match JL divp fuel rightPs xR lR hR jR with
      | (okR,gLoR,gHiR,nzR) =>
        (okL && okR,
         Nat.add gLoL (Nat.shiftLeft gLoR s128),
         Nat.add gHiL (Nat.shiftLeft gHiR s128),
         Nat.add nzL (Nat.shiftLeft nzR s96))
noncomputable def zfO (filterP fuel:ℕ) (bp:Bool × List Il) (xW xlLoW xlHiW j1W:ℕ):Bool × ℕ × ℕ × ℕ :=
  match bp with
  | (okBp,ps) =>
    if !okBp || !Nat.beq (VF ps) zU then (false,0,0,0)
    else
      match JL (filterP != 0) fuel ps xW xlLoW xlHiW j1W with
      | (okEv,gLo,gHi,nzJ) =>
        if !okEv then (false,0,0,0)
        else (true,VS 17 128 96 gLo,VS 17 128 96 gHi,nzJ)
noncomputable def IL (filterP ZJ fuel logsW lensW xW xlLoW xlHiW j1W:ℕ):Bool × ℕ × ℕ × ℕ :=
  zfO filterP fuel (zgu filterP ZJ logsW lensW) xW xlLoW xlHiW j1W
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def zbD:{r:Bool × ℕ × ℕ × ℕ //
    r = IL 0 12 14 zl5 znC Kw.val UQ.val UP.val K8.val}:=by
  refine ⟨?v,?h⟩; case h =>reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def zbr:{r:Bool × ℕ × ℕ × ℕ //
    r = IL 37 20 8 (FC 37) (FB 37) Kw.val UQ.val UP.val K8.val}:=by
  refine ⟨?v,?h⟩; case h =>reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def zbs:{r:Bool × ℕ × ℕ × ℕ //
    r = IL 41 20 8 (FC 41) (FB 41) Kw.val UQ.val UP.val K8.val}:=by
  refine ⟨?v,?h⟩; case h =>reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def zbt:{r:Bool × ℕ × ℕ × ℕ //
    r = IL 43 20 8 (FC 43) (FB 43) Kw.val UQ.val UP.val K8.val}:=by
  refine ⟨?v,?h⟩; case h =>reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def zbu:{r:Bool × ℕ × ℕ × ℕ //
    r = IL 47 20 8 (FC 47) (FB 47) Kw.val UQ.val UP.val K8.val}:=by
  refine ⟨?v,?h⟩; case h =>reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def zbv:{r:Bool × ℕ × ℕ × ℕ //
    r = IL 53 20 8 (FC 53) (FB 53) Kw.val UQ.val UP.val K8.val}:=by
  refine ⟨?v,?h⟩; case h =>reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def zbw:{r:Bool × ℕ × ℕ × ℕ //
    r = IL 59 20 8 (FC 59) (FB 59) Kw.val UQ.val UP.val K8.val}:=by
  refine ⟨?v,?h⟩; case h =>reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def zbx:{r:Bool × ℕ × ℕ × ℕ //
    r = IL 61 20 8 (FC 61) (FB 61) Kw.val UQ.val UP.val K8.val}:=by
  refine ⟨?v,?h⟩; case h =>reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def zby:{r:Bool × ℕ × ℕ × ℕ //
    r = IL 67 20 8 (FC 67) (FB 67) Kw.val UQ.val UP.val K8.val}:=by
  refine ⟨?v,?h⟩; case h =>reduce; rfl
noncomputable def zox:zbD.val.1 = true:=by decide +kernel
noncomputable def zmM:zbr.val.1 = true:=by decide +kernel
noncomputable def zmN:zbs.val.1 = true:=by decide +kernel
noncomputable def zmO:zbt.val.1 = true:=by decide +kernel
noncomputable def zmP:zbu.val.1 = true:=by decide +kernel
noncomputable def zmQ:zbv.val.1 = true:=by decide +kernel
noncomputable def zmR:zbw.val.1 = true:=by decide +kernel
noncomputable def zmS:zbx.val.1 = true:=by decide +kernel
noncomputable def zmT:zby.val.1 = true:=by decide +kernel
noncomputable def za9 {w nL nR:ℕ} (hw:0 < w) (f:ℕ → ℕ)
    (hf:∀ i < nL+nR,f i < 2^w) :
    let W:=word (2^w) (nL+nR) f
    let s:=w*nL
    W >>> s = word (2^w) nR (fun j =>f (nL+j)) ∧
    W - ((W >>> s) <<< s) = word (2^w) nL f:=by
  intro W s
  have hsp:W = word (2^w) nL f+(2^w)^nL*word (2^w) nR (fun j =>f (nL+j)) :=
    Words.split (2^w) nL nR f
  have hlo:=QD (2^w) nL f (Nat.two_pow_pos w) (fun i hi =>hf i (by omega))
  have VD:2^s = (2^w)^nL:=by dsimp [s]; rw [pow_mul]
  have hr:W >>> s = word (2^w) nR (fun j =>f (nL+j)):=by
    rw [Nat.shiftRight_eq_div_pow,VD,hsp,Nat.add_mul_div_left _ _ (Nat.pow_pos (Nat.two_pow_pos w)),
      Nat.div_eq_of_lt hlo,Nat.zero_add]
  refine ⟨hr,?_⟩
  rw [hr,Nat.shiftLeft_eq,VD,hsp,Nat.mul_comm _ ((2^w)^nL),Nat.add_sub_cancel]
noncomputable def zi5 {filterP par off:ℕ} {pc:Il}
    (hdivp:(filterP != 0) = (if filterP = 0 then false else true))
    (hoff:off+pc.len ≤ zU) (hpar:par ≤ 1)
    (hspec:∀ m,pc.dLo ≤ m → m < pc.dHi → VQ (YS filterP m) = pc.st)
    (hok:(zdJ (filterP != 0)
      (word (2^96) pc.len (fun k =>Tiles.edge (J0+2*(off+k)+par)))
      (word (2^128) pc.len (fun k =>VZ par (off+k)))
      (word (2^128) pc.len (fun k =>Qu par (off+k)))
      (word (2^96) pc.len (fun k =>J0+2*(off+k)+par+1)) pc).1 = true) :
    let res:=zdJ (filterP != 0)
      (word (2^96) pc.len (fun k =>Tiles.edge (J0+2*(off+k)+par)))
      (word (2^128) pc.len (fun k =>VZ par (off+k)))
      (word (2^128) pc.len (fun k =>Qu par (off+k)))
      (word (2^96) pc.len (fun k =>J0+2*(off+k)+par+1)) pc
    ∃ (fLo fHi fNz:ℕ → ℕ),
      res.2.1 = word (2^128) pc.len fLo ∧
      res.2.2.1 = word (2^128) pc.len fHi ∧
      res.2.2.2 = word (2^96) pc.len fNz ∧
      (∀ k < pc.len,fLo k < 2^69 ∧ fHi k < 2^69 ∧ fNz k < 2^37) ∧
      (∀ k < pc.len,
        let i:=off+k
        let j:=J0+2*i+par
        let x:=Tiles.edge j
        let D:=YS filterP (x/B)
        fNz k = Jh D*(j+1) ∧
        (if filterP = 0 then
          ((fLo k:ℝ) - QJ ≤ (420*(R:ℝ)*zO/zh) * ∑ d ∈ D,(μ d:ℝ)*Y1 B x d ∧
           (420*(R:ℝ)*zO/zh) * ∑ d ∈ D,(μ d:ℝ)*Y1 B x d ≤ (fHi k:ℝ) - QJ)
        else
          ((fLo k:ℝ) - Vc ≤ -(420*(R:ℝ)*zO/zh) * ∑ d ∈ D,(μ d:ℝ)*Y1 B x d ∧
           -(420*(R:ℝ)*zO/zh) * ∑ d ∈ D,(μ d:ℝ)*Y1 B x d ≤ (fHi k:ℝ) - Vc))):=by
  intro res
  dsimp only [res]
  unfold zdJ at hok ⊢
  dsimp only at hok ⊢
  by_cases hL0:pc.len = 0
  · have hbt:Nat.beq pc.len 0 = true:=by rw [hL0]; rfl
    rw [hbt,if_pos rfl] at hok; exact absurd hok Bool.false_ne_true
  have zaL:0 < pc.len:=Nat.pos_of_ne_zero hL0
  have hbfL:Nat.beq pc.len 0 = false:=Bool.eq_false_iff.mpr (fun h =>hL0 (Nat.eq_of_beq_eq_true h))
  rw [hbfL,if_neg Bool.false_ne_true] at hok ⊢
  have hxfit:∀ k < pc.len,Tiles.edge (J0+2*(off+k)+par) < 2^96:=fun k hk =>
    (Ub (by omega) hpar).trans (Nat.pow_lt_pow_right (by decide) (by decide))
  have hxFirst:(word (2^96) pc.len (fun k =>Tiles.edge (J0+2*(off+k)+par)) &&& ((1 <<< 96) - 1)) =
      Tiles.edge (J0+2*off+par):=by
    rw [Nat.one_shiftLeft,Nat.and_two_pow_sub_one_eq_mod]
    have h1:=Kp 96 pc.len (fun k =>Tiles.edge (J0+2*(off+k)+par)) hxfit zaL
    simpa [ZT] using h1
  have hxLast:(word (2^96) pc.len (fun k =>Tiles.edge (J0+2*(off+k)+par)) >>> (96*(pc.len - 1))) =
      Tiles.edge (J0+2*(off+(pc.len - 1))+par):=by
    have hlt:pc.len - 1 < pc.len:=by omega
    have h1:=Kp 96 pc.len (fun k =>Tiles.edge (J0+2*(off+k)+par)) hxfit hlt
    have hwhole:=QD (2^96) pc.len (fun k =>Tiles.edge (J0+2*(off+k)+par)) (Nat.two_pow_pos 96) hxfit
    have hdiv_lt:word (2^96) pc.len (fun k =>Tiles.edge (J0+2*(off+k)+par))/(2^96)^(pc.len - 1) < 2^96:=by
      apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (Nat.two_pow_pos 96))).mpr
      rwa [← pow_succ',show (pc.len - 1)+1 = pc.len by omega]
    rw [Nat.shiftRight_eq_div_pow,pow_mul,← Nat.mod_eq_of_lt hdiv_lt]
    simpa [ZT,Nat.shiftRight_eq_div_pow,pow_mul] using h1
  have hedge_mono:∀ j1 j2,j1 ≤ j2 → j2 ≤ 1378559 → Tiles.edge j1 ≤ Tiles.edge j2:=fun j1 j2 h12 h2 =>by
    have hpos2:0 < Tiles.edge j2:=by
      by_contra! hz; have h0:Tiles.edge j2 = 0:=by omega
      have h1:=(TilesChecked.cutoff h2 (by decide:0 < 1)).mp (by omega:Tiles.edge j2 ≤ 1)
      have hlb:YP 1 = 0:=by
        have h:=IT (n:=1) (by decide); simp at h
        exact Nat.eq_zero_of_le_zero (by exact_mod_cast (by linarith only [h.1]:(YP 1:ℝ) ≤ 0))
      have:j2 = 0:=by omega
      subst this; exact absurd h0 (by rw [← edgeFast_eq]; decide +kernel)
    exact (TilesChecked.cutoff (by omega) hpos2).mpr (h12.trans ((TilesChecked.cutoff h2 hpos2).mp le_rfl))
  have hlog_tight:∀ k < pc.len,
      let j:=J0+2*(off+k)+par
      (j:ℝ)/R ≤ Real.log (Tiles.edge j:ℝ) ∧ Real.log (Tiles.edge j:ℝ) ≤ (j:ℝ)/R+1/((R:ℝ)*S2):=fun k hk =>by
    have hge:7000000000 ≤ Tiles.edge (J0+2*(off+k)+par) :=
      (by decide +kernel:7000000000 ≤ Tiles.edge J0).trans (hedge_mono J0 _ (by omega) (by dsimp only [J0,zU] at *; omega))
    have ht:=TilesChecked.edge_log_ok (by dsimp only [J0,zU] at *; omega) hge
    have hc:(1:ℝ)/4294967296 ≤ 1/((R:ℝ)*S2):=by norm_num [R,S2]
    exact ⟨ht.1,by linarith only [ht.2,hc]⟩
  have hxl_fit:∀ k < pc.len,VZ par (off+k) < 2^68 ∧ Qu par (off+k) < 2^68:=fun k hk =>by
    have he41:Tiles.edge (J0+2*(off+k)+par) ≤ 1516000000000 :=
      (hedge_mono _ 1378559 (by dsimp only [J0,zU] at *; omega) le_rfl).trans (by decide +kernel)
    have hjR':J0+2*(off+k)+par - R ≤ 1330000:=by dsimp only [J0,zU,R] at *; omega
    constructor
    · unfold VZ
      apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 80)).mpr
      exact (Nat.mul_le_mul_right Ux (Nat.mul_le_mul he41 hjR')).trans_lt (by decide +kernel)
    · unfold Qu
      apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 80)).mpr
      have h1:=Nat.mul_le_mul_right Jc (Nat.mul_le_mul he41 hjR')
      have h2:=Nat.mul_le_mul_right Jd he41
      have Vs:1516000000000*1330000*Jc+1516000000000*Jd+(2^80 - 1) < 2^68*2^80:=by decide +kernel
      exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add h1 h2) _) Vs
  have hj1_fit:∀ k < pc.len,J0+2*(off+k)+par+1 < 2^22:=fun k hk =>by
    dsimp only [J0,zU] at *; omega
  by_cases hf0:filterP = 0
  · subst hf0
    simp only [bne_self_eq_false,Bool.not_false,↓reduceIte] at hok ⊢
    by_cases hboth:((Nat.ble (Nat.mul pc.dLo B) (Nat.land (word (2^96) pc.len (fun k =>Tiles.edge (J0+2*(off+k)+par))) (Nat.sub (Nat.shiftLeft 1 96) 1)) &&
        Nat.ble (Nat.add (Nat.shiftRight (word (2^96) pc.len (fun k =>Tiles.edge (J0+2*(off+k)+par))) (Nat.mul 96 (Nat.sub pc.len 1))) 1) (Nat.mul pc.dHi B)) &&
        decide (0 ≤ pc.st.il ∧ 0 ≤ pc.st.iu ∧ pc.st.iu ≤ F ∧
          Kx pc.st ≤ (QJ:ℤ) ∧ Ky pc.st ≤ (QJ:ℤ) ∧
          ((QJ:ℤ) - Ky pc.st).toNat < 2^68 ∧ ((QJ:ℤ) - Kx pc.st).toNat < 2^68)) = true
    · rw [hboth,Bool.not_true,if_neg Bool.false_ne_true]
      simp only [bindN_eq]
      obtain ⟨hokX,hokS⟩:=Bool.and_eq_true_iff.mp hboth
      obtain ⟨hx1,hx2⟩:=Bool.and_eq_true_iff.mp hokX
      have hfirst:pc.dLo*B ≤ Tiles.edge (J0+2*off+par):=by
        have hle:=Nat.le_of_ble_eq_true hx1
        simp only [Zh,ZN,ZP,Qy] at hle; rwa [hxFirst] at hle
      have hlast:Tiles.edge (J0+2*(off+(pc.len - 1))+par) < pc.dHi*B:=by
        have hle:=Nat.le_of_ble_eq_true hx2
        simp only [Zg,ZN,Zh,Qv] at hle; rw [hxLast] at hle; omega
      obtain ⟨hil0,hiu0,hiuF,hbhi_le,hblo_le,hblo68,hbhi68⟩:=of_decide_eq_true hokS
      have hst_at:∀ k < pc.len,VQ (YS 0 (Tiles.edge (J0+2*(off+k)+par)/B)) = pc.st:=fun k hk =>by
        have hlo_k:pc.dLo*B ≤ Tiles.edge (J0+2*(off+k)+par) :=
          hfirst.trans (hedge_mono _ _ (by omega) (by dsimp only [J0,zU] at *; omega))
        have hhi_k:Tiles.edge (J0+2*(off+k)+par) < pc.dHi*B :=
          lt_of_le_of_lt (hedge_mono _ _ (by omega) (by dsimp only [J0,zU] at *; omega)) hlast
        have hm1:pc.dLo ≤ Tiles.edge (J0+2*(off+k)+par)/B:=(Nat.le_div_iff_mul_le (by decide)).mpr hlo_k
        have hm2:Tiles.edge (J0+2*(off+k)+par)/B < pc.dHi:=(Nat.div_lt_iff_lt_mul (by decide)).mpr hhi_k
        exact hspec _ hm1 hm2
      have hnz_cap:pc.st.nz ≤ 11841:=by
        have h0:=hst_at 0 zaL
        rw [← h0]; unfold VQ Jh YS
        have Qm:((Icc 1 (Tiles.edge (J0+2*(off+0)+par)/B)).filter (fun d =>d.Coprime zh)).filter (fun d =>μ d ≠ 0) ⊆
            Icc 1 11841:=by
          intro d hd
          have hmem:=(mem_filter.mp (mem_filter.mp hd).1).1
          exact mem_Icc.mpr ⟨(mem_Icc.mp hmem).1,by
            have:=(mem_Icc.mp hmem).2
            have he_exact:Tiles.edge (J0+2*(off+0)+par) ≤ Tiles.edge 1378559 :=
              hedge_mono _ _ (by dsimp only [J0,zU] at *; omega) le_rfl
            have he_ex2:Tiles.edge 1378559/B ≤ 11841:=by decide +kernel
            exact this.trans ((Nat.div_le_div_right he_exact).trans he_ex2)⟩
        exact (Finset.card_le_card Qm).trans (by simp)
      let fLo:ℕ → ℕ:=fun k =>(VZ par (off+k)*pc.st.il.toNat)/F+((QJ:ℤ) - Kx pc.st).toNat
      let fHi:ℕ → ℕ:=fun k =>(Qu par (off+k)*pc.st.iu.toNat+(F - 1))/F+((QJ:ℤ) - Ky pc.st).toNat
      let fNz:ℕ → ℕ:=fun k =>(J0+2*(off+k)+par+1)*pc.st.nz
      refine ⟨fLo,fHi,fNz,?_,?_,?_,?_,?_⟩
      · simp only [Zg,ZN,Zh,ZP,Qv,Qy]
        have hilF:pc.st.il.toNat ≤ F:=by
          have h0:=hst_at 0 zaL
          have hle:pc.st.il ≤ pc.st.iu:=by
            rw [← h0]; have hinv:=zb9 (YS 0 (Tiles.edge (J0+2*(off+0)+par)/B)) (fun d hd =>by unfold YS at hd; simp at hd; exact hd.1.1)
            exact_mod_cast hinv.1.trans hinv.2
          omega
        have hfit1:∀ k < pc.len,VZ par (off+k)*pc.st.il.toNat < 2^128:=fun k hk =>by
          have h1:=(hxl_fit k hk).1
          have h2:pc.st.il.toNat < 2^45:=by dsimp only [F] at *; omega
          exact (Nat.mul_lt_mul'' h1 h2).trans_le (by decide +kernel)
        rw [QG 128 pc.len (by decide),Nat.one_shiftLeft,ZQ,ZQ,ZQ,
          show word (2^128) pc.len (fun _ =>1*(2^68 - 1)) = word (2^128) pc.len (fun _ =>2^68 - 1) by simp,
          VT (by decide:0 < 128) (by decide:68+44 ≤ 128) _ hfit1,Z2]
        apply sum_congr rfl; intro k hk
        dsimp only
        have hlt68:VZ par (off+k)*pc.st.il.toNat/2^44 < 2^68:=by
          apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 44)).mpr
          have h1:=(hxl_fit k (mem_range.mp hk)).1
          exact (Nat.mul_le_mul_left _ hilF).trans_lt (Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos 44))
        have Ef:(2^44:ℕ) = F:=by decide +kernel
        rw [Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt hlt68]
        simp only [fLo,Ef,one_mul]
      · simp only [Zg,ZN,Zh,ZP,Qv,Qy]
        have hiu_nat:pc.st.iu.toNat ≤ F:=by omega
        have hfit2:∀ k < pc.len,Qu par (off+k)*pc.st.iu.toNat+(F - 1) < 2^128:=fun k hk =>by
          have h1:=(hxl_fit k hk).2
          have h2:pc.st.iu.toNat < 2^45:=by dsimp only [F] at *; omega
          have h3:=Nat.mul_lt_mul'' h1 h2
          exact lt_of_le_of_lt (Nat.add_le_add_right h3.le _) (by decide +kernel)
        rw [QG 128 pc.len (by decide),Nat.one_shiftLeft,ZQ,ZQ,ZQ,ZQ,Z2,
          show word (2^128) pc.len (fun k =>Qu par (off+k)*pc.st.iu.toNat+1*(F - 1)) =
            word (2^128) pc.len (fun k =>Qu par (off+k)*pc.st.iu.toNat+(F - 1)) by simp,
          show word (2^128) pc.len (fun _ =>1*(2^68 - 1)) = word (2^128) pc.len (fun _ =>2^68 - 1) by simp,
          VT (by decide:0 < 128) (by decide:68+44 ≤ 128) _ hfit2,Z2]
        apply sum_congr rfl; intro k hk
        dsimp only
        have hlt68:(Qu par (off+k)*pc.st.iu.toNat+(F - 1))/2^44 < 2^68:=by
          apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 44)).mpr
          have h1:=(hxl_fit k (mem_range.mp hk)).2
          have h2:(Qu par (off+k)+1)*F ≤ 2^68*F:=Nat.mul_le_mul_right F h1
          have h3:Qu par (off+k)*pc.st.iu.toNat ≤ Qu par (off+k)*F:=Nat.mul_le_mul_left _ hiu_nat
          have hF1:F - 1 < F:=Nat.sub_lt (by decide +kernel) (by decide)
          rw [Nat.add_mul,Nat.one_mul] at h2
          change _ < 2^68*F
          exact (Nat.add_lt_add_of_le_of_lt h3 hF1).trans_le h2
        have Ef:(2^44:ℕ) = F:=by decide +kernel
        rw [Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt hlt68]
        simp only [fHi,Ef,one_mul]
      · rw [Zh,ZQ]
      · intro k hk
        have h1:=(hxl_fit k hk).1; have h2:=(hxl_fit k hk).2
        have hiu_nat:pc.st.iu.toNat ≤ F:=by omega
        have hil_nat:pc.st.il.toNat ≤ F:=by
          have h0:=hst_at 0 zaL
          have hle:pc.st.il ≤ pc.st.iu:=by
            rw [← h0]; have hinv:=zb9 (YS 0 (Tiles.edge (J0+2*(off+0)+par)/B)) (fun d hd =>by unfold YS at hd; simp at hd; exact hd.1.1)
            exact_mod_cast hinv.1.trans hinv.2
          omega
        have zbE:2^68+2^68 = 2^69:=by rw [← Nat.two_mul,← pow_succ']
        have hfLo:fLo k < 2^69:=by
          have hd:(VZ par (off+k)*pc.st.il.toNat)/F < 2^68 :=
            (Nat.div_lt_iff_lt_mul (by decide +kernel)).mpr (lt_of_le_of_lt (Nat.mul_le_mul_left _ hil_nat) (Nat.mul_lt_mul_of_pos_right h1 (by decide +kernel)))
          exact (Nat.add_lt_add hd hbhi68).trans_le zbE.le
        have hfHi:fHi k < 2^69:=by
          have hd:(Qu par (off+k)*pc.st.iu.toNat+(F - 1))/F < 2^68:=by
            apply (Nat.div_lt_iff_lt_mul (by decide +kernel)).mpr
            have h2a:(Qu par (off+k)+1)*F ≤ 2^68*F:=Nat.mul_le_mul_right F h2
            have h3a:Qu par (off+k)*pc.st.iu.toNat ≤ Qu par (off+k)*F:=Nat.mul_le_mul_left _ hiu_nat
            have hF1:F - 1 < F:=Nat.sub_lt (by decide +kernel) (by decide)
            rw [Nat.add_mul,Nat.one_mul] at h2a
            exact (Nat.add_lt_add_of_le_of_lt h3a hF1).trans_le h2a
          exact (Nat.add_lt_add hd hblo68).trans_le zbE.le
        have hfNz:fNz k < 2^37:=by
          have:=hj1_fit k hk; dsimp [fNz]
          exact (Nat.mul_le_mul (by omega:_ ≤ 2^22) hnz_cap).trans_lt (by decide +kernel)
        exact ⟨hfLo,hfHi,hfNz⟩
      · intro k hk
        have hst:=hst_at k hk
        have ze5:∀ d ∈ YS 0 (Tiles.edge (J0+2*(off+k)+par)/B),0 < d:=by
          intro d hd; unfold YS at hd; simp at hd; exact hd.1.1
        have hfb:=znH (YS 0 (Tiles.edge (J0+2*(off+k)+par)/B))
          ze5 (by dsimp only [J0,R]; omega) (by rw [show (VJ _).lo = (VQ _).il from rfl,hst]; exact hil0)
          (hlog_tight k hk) (zlZ par (off+k)) (zlY par (off+k))
        have hnz_eq:Jh (YS 0 (Tiles.edge (J0+2*(off+k)+par)/B)) = pc.st.nz :=
          congrArg KO.nz hst
        have hil_eq:(VJ (YS 0 (Tiles.edge (J0+2*(off+k)+par)/B))).lo = pc.st.il :=
          congrArg KO.il hst
        have hiu_eq:(VJ (YS 0 (Tiles.edge (J0+2*(off+k)+par)/B))).hi = pc.st.iu :=
          congrArg KO.iu hst
        have hblo_eq:Blo (YS 0 (Tiles.edge (J0+2*(off+k)+par)/B)) = Ky pc.st:=by
          rw [← zgo,hst]
        have hbhi_eq:Bhi (YS 0 (Tiles.edge (J0+2*(off+k)+par)/B)) = Kx pc.st:=by
          rw [← zgn,hst]
        refine ⟨by dsimp [fNz]; rw [hnz_eq,Nat.mul_comm],?_,?_⟩
        · dsimp only [fLo]
          have hnn:0 ≤ (QJ:ℤ) - Kx pc.st:=Int.sub_nonneg.mpr hbhi_le
          have Iz:(((QJ:ℤ) - Kx pc.st).toNat:ℝ) = (QJ:ℝ) - (Kx pc.st:ℝ):=by
            rw [← Int.cast_natCast,Int.toNat_of_nonneg hnn,Int.cast_sub,Int.cast_natCast]
          rw [Nat.cast_add,Iz]
          rw [hil_eq,hbhi_eq] at hfb
          linarith only [hfb.1]
        · dsimp only [fHi]
          have hnn:0 ≤ (QJ:ℤ) - Ky pc.st:=Int.sub_nonneg.mpr hblo_le
          have Iz:(((QJ:ℤ) - Ky pc.st).toNat:ℝ) = (QJ:ℝ) - (Ky pc.st:ℝ):=by
            rw [← Int.cast_natCast,Int.toNat_of_nonneg hnn,Int.cast_sub,Int.cast_natCast]
          rw [Nat.cast_add,Iz]
          rw [hiu_eq,hblo_eq] at hfb
          linarith only [hfb.2]
    · have hbf:((_ && _) && _) = false:=Bool.eq_false_iff.mpr hboth
      rw [hbf,Bool.not_false,if_pos rfl] at hok; exact absurd hok Bool.false_ne_true
  · have hbne:(filterP != 0) = true:=by simp [hf0]
    rw [hbne,Bool.not_true,if_neg Bool.false_ne_true] at hok ⊢
    by_cases hboth:((Nat.ble (Nat.mul pc.dLo B) (Nat.land (word (2^96) pc.len (fun k =>Tiles.edge (J0+2*(off+k)+par))) (Nat.sub (Nat.shiftLeft 1 96) 1)) &&
        Nat.ble (Nat.add (Nat.shiftRight (word (2^96) pc.len (fun k =>Tiles.edge (J0+2*(off+k)+par))) (Nat.mul 96 (Nat.sub pc.len 1))) 1) (Nat.mul pc.dHi B)) &&
        decide (pc.st.il ≤ 0 ∧ pc.st.iu ≤ 0 ∧ (-pc.st.il) ≤ F ∧
          -(Vc:ℤ) ≤ Ky pc.st ∧ -(Vc:ℤ) ≤ Kx pc.st ∧
          (Ky pc.st+(Vc:ℤ)).toNat < 2^64 ∧ (Kx pc.st+(Vc:ℤ)).toNat < 2^64)) = true
    · rw [hboth,Bool.not_true,if_neg Bool.false_ne_true]
      simp only [bindN_eq]
      obtain ⟨hokX,hokS⟩:=Bool.and_eq_true_iff.mp hboth
      obtain ⟨hx1,hx2⟩:=Bool.and_eq_true_iff.mp hokX
      have hfirst:pc.dLo*B ≤ Tiles.edge (J0+2*off+par):=by
        have hle:=Nat.le_of_ble_eq_true hx1
        simp only [Zh,ZN,ZP,Qy] at hle; rwa [hxFirst] at hle
      have hlast:Tiles.edge (J0+2*(off+(pc.len - 1))+par) < pc.dHi*B:=by
        have hle:=Nat.le_of_ble_eq_true hx2
        simp only [Zg,ZN,Zh,Qv] at hle; rw [hxLast] at hle; omega
      obtain ⟨hil0,hiu0,hailF,hblo_ge,hbhi_ge,hblo64,hbhi64⟩:=of_decide_eq_true hokS
      have hst_at:∀ k < pc.len,VQ (YS filterP (Tiles.edge (J0+2*(off+k)+par)/B)) = pc.st:=fun k hk =>by
        have hlo_k:pc.dLo*B ≤ Tiles.edge (J0+2*(off+k)+par) :=
          hfirst.trans (hedge_mono _ _ (by omega) (by dsimp only [J0,zU] at *; omega))
        have hhi_k:Tiles.edge (J0+2*(off+k)+par) < pc.dHi*B :=
          lt_of_le_of_lt (hedge_mono _ _ (by omega) (by dsimp only [J0,zU] at *; omega)) hlast
        have hm1:pc.dLo ≤ Tiles.edge (J0+2*(off+k)+par)/B:=(Nat.le_div_iff_mul_le (by decide)).mpr hlo_k
        have hm2:Tiles.edge (J0+2*(off+k)+par)/B < pc.dHi:=(Nat.div_lt_iff_lt_mul (by decide)).mpr hhi_k
        exact hspec _ hm1 hm2
      have hnz_cap:pc.st.nz ≤ 11841:=by
        have h0:=hst_at 0 zaL
        rw [← h0]; unfold VQ Jh YS; rw [if_neg hf0]
        have Qm:((Icc 1 (Tiles.edge (J0+2*(off+0)+par)/B)).filter (fun d =>d.Coprime zh ∧ filterP ∣ d)).filter (fun d =>μ d ≠ 0) ⊆
            Icc 1 11841:=by
          intro d hd
          have hmem:=(mem_filter.mp (mem_filter.mp hd).1).1
          exact mem_Icc.mpr ⟨(mem_Icc.mp hmem).1,by
            have:=(mem_Icc.mp hmem).2
            have he_exact:Tiles.edge (J0+2*(off+0)+par) ≤ Tiles.edge 1378559 :=
              hedge_mono _ _ (by dsimp only [J0,zU] at *; omega) le_rfl
            have he_ex2:Tiles.edge 1378559/B ≤ 11841:=by decide +kernel
            exact this.trans ((Nat.div_le_div_right he_exact).trans he_ex2)⟩
        exact (Finset.card_le_card Qm).trans (by simp)
      have haiu_le:(-pc.st.iu).toNat ≤ (-pc.st.il).toNat:=by
        have h0:=hst_at 0 zaL
        have hle:pc.st.il ≤ pc.st.iu:=by
          rw [← h0]; have hinv:=zb9 (YS filterP (Tiles.edge (J0+2*(off+0)+par)/B)) (fun d hd =>by unfold YS at hd; rw [if_neg hf0] at hd; simp at hd; exact hd.1.1)
          exact_mod_cast hinv.1.trans hinv.2
        omega
      have hail_nat:(-pc.st.il).toNat ≤ F:=by omega
      have haiu_nat:(-pc.st.iu).toNat ≤ F:=haiu_le.trans hail_nat
      let fLo:ℕ → ℕ:=fun k =>(VZ par (off+k)*(-pc.st.iu).toNat)/F+(Ky pc.st+(Vc:ℤ)).toNat
      let fHi:ℕ → ℕ:=fun k =>(Qu par (off+k)*(-pc.st.il).toNat+(F - 1))/F+(Kx pc.st+(Vc:ℤ)).toNat
      let fNz:ℕ → ℕ:=fun k =>(J0+2*(off+k)+par+1)*pc.st.nz
      refine ⟨fLo,fHi,fNz,?_,?_,?_,?_,?_⟩
      · simp only [Zg,ZN,Zh,ZP,Qv,Qy]
        have hfit1:∀ k < pc.len,VZ par (off+k)*(-pc.st.iu).toNat < 2^128:=fun k hk =>by
          have h1:=(hxl_fit k hk).1
          have h2:(-pc.st.iu).toNat < 2^45:=by dsimp only [F] at *; omega
          exact (Nat.mul_lt_mul'' h1 h2).trans_le (by decide +kernel)
        rw [QG 128 pc.len (by decide),Nat.one_shiftLeft,ZQ,ZQ,ZQ,
          show word (2^128) pc.len (fun _ =>1*(2^68 - 1)) = word (2^128) pc.len (fun _ =>2^68 - 1) by simp,
          VT (by decide:0 < 128) (by decide:68+44 ≤ 128) _ hfit1,Z2]
        apply sum_congr rfl; intro k hk
        dsimp only
        have hlt68:VZ par (off+k)*(-pc.st.iu).toNat/2^44 < 2^68:=by
          apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 44)).mpr
          have h1:=(hxl_fit k (mem_range.mp hk)).1
          exact (Nat.mul_le_mul_left _ haiu_nat).trans_lt (Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos 44))
        have Ef:(2^44:ℕ) = F:=by decide +kernel
        rw [Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt hlt68]
        simp only [fLo,Ef,one_mul]
      · simp only [Zg,ZN,Zh,ZP,Qv,Qy]
        have hfit2:∀ k < pc.len,Qu par (off+k)*(-pc.st.il).toNat+(F - 1) < 2^128:=fun k hk =>by
          have h1:=(hxl_fit k hk).2
          have h2:(-pc.st.il).toNat < 2^45:=by dsimp only [F] at *; omega
          have h3:=Nat.mul_lt_mul'' h1 h2
          exact lt_of_le_of_lt (Nat.add_le_add_right h3.le _) (by decide +kernel)
        rw [QG 128 pc.len (by decide),Nat.one_shiftLeft,ZQ,ZQ,ZQ,ZQ,Z2,
          show word (2^128) pc.len (fun k =>Qu par (off+k)*(-pc.st.il).toNat+1*(F - 1)) =
            word (2^128) pc.len (fun k =>Qu par (off+k)*(-pc.st.il).toNat+(F - 1)) by simp,
          show word (2^128) pc.len (fun _ =>1*(2^68 - 1)) = word (2^128) pc.len (fun _ =>2^68 - 1) by simp,
          VT (by decide:0 < 128) (by decide:68+44 ≤ 128) _ hfit2,Z2]
        apply sum_congr rfl; intro k hk
        dsimp only
        have hlt68:(Qu par (off+k)*(-pc.st.il).toNat+(F - 1))/2^44 < 2^68:=by
          apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 44)).mpr
          have h1:=(hxl_fit k (mem_range.mp hk)).2
          have h2:(Qu par (off+k)+1)*F ≤ 2^68*F:=Nat.mul_le_mul_right F h1
          have h3:Qu par (off+k)*(-pc.st.il).toNat ≤ Qu par (off+k)*F:=Nat.mul_le_mul_left _ hail_nat
          have hF1:F - 1 < F:=Nat.sub_lt (by decide +kernel) (by decide)
          rw [Nat.add_mul,Nat.one_mul] at h2
          change _ < 2^68*F
          exact (Nat.add_lt_add_of_le_of_lt h3 hF1).trans_le h2
        have Ef:(2^44:ℕ) = F:=by decide +kernel
        rw [Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt hlt68]
        simp only [fHi,Ef,one_mul]
      · rw [Zh,ZQ]
      · intro k hk
        have h1:=(hxl_fit k hk).1; have h2:=(hxl_fit k hk).2
        have zbE:2^68+2^68 = 2^69:=by rw [← Nat.two_mul,← pow_succ']
        have ziD:2^64 < 2^68:=Nat.pow_lt_pow_right (by decide) (by decide)
        have hfLo:fLo k < 2^69:=by
          have hd:(VZ par (off+k)*(-pc.st.iu).toNat)/F < 2^68 :=
            (Nat.div_lt_iff_lt_mul (by decide +kernel)).mpr (lt_of_le_of_lt (Nat.mul_le_mul_left _ haiu_nat) (Nat.mul_lt_mul_of_pos_right h1 (by decide +kernel)))
          exact (Nat.add_lt_add hd (hblo64.trans ziD)).trans_le zbE.le
        have hfHi:fHi k < 2^69:=by
          have hd:(Qu par (off+k)*(-pc.st.il).toNat+(F - 1))/F < 2^68:=by
            apply (Nat.div_lt_iff_lt_mul (by decide +kernel)).mpr
            have h2a:(Qu par (off+k)+1)*F ≤ 2^68*F:=Nat.mul_le_mul_right F h2
            have h3a:Qu par (off+k)*(-pc.st.il).toNat ≤ Qu par (off+k)*F:=Nat.mul_le_mul_left _ hail_nat
            have hF1:F - 1 < F:=Nat.sub_lt (by decide +kernel) (by decide)
            rw [Nat.add_mul,Nat.one_mul] at h2a
            exact (Nat.add_lt_add_of_le_of_lt h3a hF1).trans_le h2a
          exact (Nat.add_lt_add hd (hbhi64.trans ziD)).trans_le zbE.le
        have hfNz:fNz k < 2^37:=by
          have:=hj1_fit k hk; dsimp [fNz]
          exact (Nat.mul_le_mul (by omega:_ ≤ 2^22) hnz_cap).trans_lt (by decide +kernel)
        exact ⟨hfLo,hfHi,hfNz⟩
      · intro k hk
        have hst:=hst_at k hk
        rw [if_neg hf0]
        have ze5:∀ d ∈ YS filterP (Tiles.edge (J0+2*(off+k)+par)/B),0 < d:=by
          intro d hd; unfold YS at hd; rw [if_neg hf0] at hd; simp at hd; exact hd.1.1
        have hfb:=znG (YS filterP (Tiles.edge (J0+2*(off+k)+par)/B))
          ze5 (by dsimp only [J0,R]; omega) (by rw [show (VJ _).hi = (VQ _).iu from rfl,hst]; exact hiu0)
          (hlog_tight k hk) (zlZ par (off+k)) (zlY par (off+k))
        have hnz_eq:Jh (YS filterP (Tiles.edge (J0+2*(off+k)+par)/B)) = pc.st.nz :=
          congrArg KO.nz hst
        have hil_eq:(VJ (YS filterP (Tiles.edge (J0+2*(off+k)+par)/B))).lo = pc.st.il :=
          congrArg KO.il hst
        have hiu_eq:(VJ (YS filterP (Tiles.edge (J0+2*(off+k)+par)/B))).hi = pc.st.iu :=
          congrArg KO.iu hst
        have hblo_eq:Blo (YS filterP (Tiles.edge (J0+2*(off+k)+par)/B)) = Ky pc.st:=by
          rw [← zgo,hst]
        have hbhi_eq:Bhi (YS filterP (Tiles.edge (J0+2*(off+k)+par)/B)) = Kx pc.st:=by
          rw [← zgn,hst]
        refine ⟨by dsimp [fNz]; rw [hnz_eq,Nat.mul_comm],?_,?_⟩
        · dsimp only [fLo]
          have hnn:0 ≤ Ky pc.st+(Vc:ℤ):=by linarith only [hblo_ge]
          have Iz:((Ky pc.st+(Vc:ℤ)).toNat:ℝ) = (Ky pc.st:ℝ)+(Vc:ℝ):=by
            rw [← Int.cast_natCast,Int.toNat_of_nonneg hnn,Int.cast_add,Int.cast_natCast]
          rw [Nat.cast_add,Iz]
          rw [hiu_eq,hblo_eq] at hfb
          linarith only [hfb.1]
        · dsimp only [fHi]
          have hnn:0 ≤ Kx pc.st+(Vc:ℤ):=by linarith only [hbhi_ge]
          have Iz:((Kx pc.st+(Vc:ℤ)).toNat:ℝ) = (Kx pc.st:ℝ)+(Vc:ℝ):=by
            rw [← Int.cast_natCast,Int.toNat_of_nonneg hnn,Int.cast_add,Int.cast_natCast]
          rw [Nat.cast_add,Iz]
          rw [hil_eq,hbhi_eq] at hfb
          linarith only [hfb.2]
    · have hbf:((_ && _) && _) = false:=Bool.eq_false_iff.mpr hboth
      rw [hbf,Bool.not_false,if_pos rfl] at hok; exact absurd hok Bool.false_ne_true
noncomputable def zuh (l1 l2:List Il):VF (l1 ++ l2) = VF l1+VF l2:=by
  induction l1 with
  | nil =>simp [VF]
  | cons a t ih =>simp [VF,ih]; omega
noncomputable def znB (filterP par:ℕ) (hpar:par ≤ 1) :
    ∀ fuel ps off,
    off+VF ps ≤ zU →
    (∀ pc ∈ ps,∀ m,pc.dLo ≤ m → m < pc.dHi → VQ (YS filterP m) = pc.st) →
    let L:=VF ps
    let res:=JL (filterP != 0) fuel ps
      (word (2^96) L (fun k =>Tiles.edge (J0+2*(off+k)+par)))
      (word (2^128) L (fun k =>VZ par (off+k)))
      (word (2^128) L (fun k =>Qu par (off+k)))
      (word (2^96) L (fun k =>J0+2*(off+k)+par+1))
    res.1 = true →
    ∃ (fLo fHi fNz:ℕ → ℕ),
      res.2.1 = word (2^128) L fLo ∧
      res.2.2.1 = word (2^128) L fHi ∧
      res.2.2.2 = word (2^96) L fNz ∧
      (∀ k < L,fLo k < 2^69 ∧ fHi k < 2^69 ∧ fNz k < 2^37) ∧
      (∀ k < L,
        let i:=off+k
        let j:=J0+2*i+par
        let x:=Tiles.edge j
        let D:=YS filterP (x/B)
        fNz k = Jh D*(j+1) ∧
        (if filterP = 0 then
          ((fLo k:ℝ) - QJ ≤ (420*(R:ℝ)*zO/zh) * ∑ d ∈ D,(μ d:ℝ)*Y1 B x d ∧
           (420*(R:ℝ)*zO/zh) * ∑ d ∈ D,(μ d:ℝ)*Y1 B x d ≤ (fHi k:ℝ) - QJ)
        else
          ((fLo k:ℝ) - Vc ≤ -(420*(R:ℝ)*zO/zh) * ∑ d ∈ D,(μ d:ℝ)*Y1 B x d ∧
           -(420*(R:ℝ)*zO/zh) * ∑ d ∈ D,(μ d:ℝ)*Y1 B x d ≤ (fHi k:ℝ) - Vc))):=by
  intro fuel
  induction fuel with
  | zero =>
    intro ps off hoff hspec
    rcases ps with _ | ⟨pc,_ | ⟨b,rest⟩⟩
    · intro L res _
      refine ⟨fun _ =>0,fun _ =>0,fun _ =>0,?_,?_,?_,fun _ h =>by simp [L,VF] at h,fun _ h =>by simp [L,VF] at h⟩
      all_goals simp [res,L,VF,JL,word]
    · intro L res hok
      have hL:L = pc.len:=by simp [L,VF]
      simpa only [res,JL,hL] using zi5 (by by_cases h:filterP = 0 <;> simp [h])
        (by simpa [VF] using hoff) hpar (hspec pc List.mem_cons_self) (by simpa only [res,JL,hL] using hok)
    · intro L res hok
      simp [res,JL] at hok
  | succ fuel ih =>
    intro ps off hoff hspec
    rcases ps with _ | ⟨pc,_ | ⟨b,rest⟩⟩
    · intro L res _
      refine ⟨fun _ =>0,fun _ =>0,fun _ =>0,?_,?_,?_,fun _ h =>by simp [L,VF] at h,fun _ h =>by simp [L,VF] at h⟩
      all_goals simp [res,L,VF,JL,word]
    · intro L res hok
      have hL:L = pc.len:=by simp [L,VF]
      simpa only [res,JL,hL] using zi5 (by by_cases h:filterP = 0 <;> simp [h])
        (by simpa [VF] using hoff) hpar (hspec pc List.mem_cons_self) (by simpa only [res,JL,hL] using hok)
    · intro L res hok
      set ps':=pc :: b :: rest
      set half:=ps'.length/2
      set leftPs:=ps'.take half
      set rightPs:=ps'.drop half
      set nL:=VF leftPs
      set nR:=VF rightPs
      have ziJ:L = nL+nR:=by
        dsimp [L,nL,nR,leftPs,rightPs]
        rw [← zuh,List.take_append_drop]
      have hoff':off+(nL+nR) ≤ zU:=by rwa [← ziJ]
      have hxf:∀ k < nL+nR,Tiles.edge (J0+2*(off+k)+par) < 2^96:=fun k hk =>
        (Ub (i:=off+k) (by omega) hpar).trans (Nat.pow_lt_pow_right (by decide) (by decide))
      have hxlf:∀ k < nL+nR,VZ par (off+k) < 2^128:=fun k hk =>by
        unfold VZ
        apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 80)).mpr
        have he:=Ub (i:=off+k) (by omega) hpar
        have hj:J0+2*(off+k)+par - R < 2^21:=by dsimp only [J0,zU,R] at *; omega
        exact (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' he hj) (by decide +kernel:Ux < 2^87)).trans_le (by decide +kernel)
      have hxhf:∀ k < nL+nR,Qu par (off+k) < 2^128:=fun k hk =>by
        unfold Qu
        apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 80)).mpr
        have he:=Ub (i:=off+k) (by omega) hpar
        have hj:J0+2*(off+k)+par - R < 2^21:=by dsimp only [J0,zU,R] at *; omega
        have h1:=Nat.mul_lt_mul'' (Nat.mul_lt_mul'' he hj) (by decide +kernel:Jc < 2^87)
        have h2:=Nat.mul_lt_mul'' he (by decide +kernel:Jd < 2^71)
        have Vs:2^48*2^21*2^87+2^48*2^71+(2^80 - 1) < 2^128*2^80:=by decide +kernel
        exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add h1.le h2.le) _) Vs
      have hjf:∀ k < nL+nR,J0+2*(off+k)+par+1 < 2^96:=fun k hk =>
        (by dsimp only [J0,zU] at *; omega:_ < 2^22).trans (Nat.pow_lt_pow_right (by decide) (by decide))
      have hspX:=za9 (w:=96) (nL:=nL) (nR:=nR) (by decide) _ hxf
      have hspL:=za9 (w:=128) (nL:=nL) (nR:=nR) (by decide) _ hxlf
      have hspH:=za9 (w:=128) (nL:=nL) (nR:=nR) (by decide) _ hxhf
      have hspJ:=za9 (w:=96) (nL:=nL) (nR:=nR) (by decide) _ hjf
      have hshift_idx:∀ k,off+(nL+k) = off+nL+k:=fun k =>by omega
      dsimp only [res] at hok ⊢
      rw [ziJ] at hok ⊢
      unfold JL at hok ⊢
      simp only [bindN_eq,Zg,ZN,Zh,KH,ZP,Qv] at hok ⊢
      change (let xR:=_; let xL:=_; let lR:=_; let lL:=_; let hR:=_; let hL:=_; let jR:=_; let jL:=_;
        (JL (filterP != 0) fuel leftPs xL lL hL jL).1 &&
        (JL (filterP != 0) fuel rightPs xR lR hR jR).1) = true at hok
      dsimp only at hok
      have hnL:VF (List.take ((pc :: b :: rest).length/2) (pc :: b :: rest)) = nL:=rfl
      rw [hnL] at hok ⊢
      rw [hspX.2,hspX.1,hspL.2,hspL.1,hspH.2,hspH.1,hspJ.2,hspJ.1] at hok
      simp only [hshift_idx] at hok
      obtain ⟨hokL,hokR⟩:=Bool.and_eq_true_iff.mp hok
      have hspecL:∀ pc ∈ leftPs,∀ m,pc.dLo ≤ m → m < pc.dHi → VQ (YS filterP m) = pc.st :=
        fun pc hpc =>hspec pc (List.mem_of_mem_take hpc)
      have hspecR:∀ pc ∈ rightPs,∀ m,pc.dLo ≤ m → m < pc.dHi → VQ (YS filterP m) = pc.st :=
        fun pc hpc =>hspec pc (List.mem_of_mem_drop hpc)
      obtain ⟨fLoL,fHiL,fNzL,heLoL,heHiL,heNzL,hfitL,hbdL⟩:=ih leftPs off (by omega) hspecL hokL
      obtain ⟨fLoR,fHiR,fNzR,heLoR,heHiR,heNzR,hfitR,hbdR⟩:=ih rightPs (off+nL) (by omega) hspecR hokR
      let fLo:=fun k =>if k < nL then fLoL k else fLoR (k - nL)
      let fHi:=fun k =>if k < nL then fHiL k else fHiR (k - nL)
      let fNz:=fun k =>if k < nL then fNzL k else fNzR (k - nL)
      have zbY (w:ℕ) (gL gR:ℕ → ℕ) :
          word (2^w) nL gL+(word (2^w) nR gR <<< (w*nL)) =
            word (2^w) (nL+nR) (fun k =>if k < nL then gL k else gR (k - nL)):=by
        rw [Words.split (2^w) nL nR,Nat.shiftLeft_eq,pow_mul,Nat.mul_comm _ ((2^w)^nL)]
        congr 1
        · apply sum_congr rfl; intro k hk; dsimp only; simp [mem_range.mp hk]
        · apply congrArg (fun z =>(2^w)^nL*z)
          apply sum_congr rfl; intro k _
          dsimp only; simp [show ¬ nL+k < nL by omega,Nat.add_sub_cancel_left]
      rw [hspX.2,hspX.1,hspL.2,hspL.1,hspH.2,hspH.1,hspJ.2,hspJ.1]
      simp only [hshift_idx]
      refine ⟨fLo,fHi,fNz,?_,?_,?_,?_,?_⟩
      · rw [heLoL,heLoR]; exact zbY 128 fLoL fLoR
      · rw [heHiL,heHiR]; exact zbY 128 fHiL fHiR
      · rw [heNzL,heNzR]; exact zbY 96 fNzL fNzR
      · intro k hk
        dsimp [fLo,fHi,fNz]
        by_cases hkl:k < nL
        · simp [hkl]; exact hfitL k hkl
        · simp [hkl]; exact hfitR (k - nL) (by omega)
      · intro k hk
        dsimp only [fLo,fHi,fNz]
        by_cases hkl:k < nL
        · simp only [if_pos hkl]; exact hbdL k hkl
        · simp only [if_neg hkl]
          have hkr:k - nL < nR:=by omega
          have zE:off+nL+(k - nL) = off+k:=by omega
          simpa only [zE] using hbdR (k - nL) hkr
noncomputable def zs7 {filterP par fuel xW xlLoW xlHiW j1W:ℕ}
    {bp:Bool × List Il}
    (hpar:par ≤ 1)
    (hX:xW = word (2^96) zU (fun i =>Tiles.edge (J0+2*i+par)))
    (hL:xlLoW = word (2^128) zU (fun i =>VZ par i))
    (hH:xlHiW = word (2^128) zU (fun i =>Qu par i))
    (hJ:j1W = word (2^96) zU (fun i =>J0+2*i+par+1))
    (hbp_thm:bp.1 = true → ∀ pc ∈ bp.2,∀ m,pc.dLo ≤ m → m < pc.dHi → VQ (YS filterP m) = pc.st)
    {r:Bool × ℕ × ℕ × ℕ}
    (hdef:r = zfO filterP fuel bp xW xlLoW xlHiW j1W)
    (hok:r.1 = true) :
    ∃ (fLo fHi fNz:ℕ → ℕ),
      r.2.1 = word (2^96) zU fLo ∧
      r.2.2.1 = word (2^96) zU fHi ∧
      r.2.2.2 = word (2^96) zU fNz ∧
      (∀ i < zU,fLo i < 2^69 ∧ fHi i < 2^69 ∧ fNz i < 2^37) ∧
      (∀ i < zU,
        let j:=J0+2*i+par
        let x:=Tiles.edge j
        let D:=YS filterP (x/B)
        fNz i = Jh D*(j+1) ∧
        (if filterP = 0 then
          ((fLo i:ℝ) - QJ ≤ (420*(R:ℝ)*zO/zh) * ∑ d ∈ D,(μ d:ℝ)*Y1 B x d ∧
           (420*(R:ℝ)*zO/zh) * ∑ d ∈ D,(μ d:ℝ)*Y1 B x d ≤ (fHi i:ℝ) - QJ)
        else
          ((fLo i:ℝ) - Vc ≤ -(420*(R:ℝ)*zO/zh) * ∑ d ∈ D,(μ d:ℝ)*Y1 B x d ∧
           -(420*(R:ℝ)*zO/zh) * ∑ d ∈ D,(μ d:ℝ)*Y1 B x d ≤ (fHi i:ℝ) - Vc))):=by
  rcases bp with ⟨okBp,ps⟩
  unfold zfO at hdef
  dsimp only at hdef hbp_thm
  have hbp_ok:okBp = true:=by
    by_contra h; have hf:okBp = false:=Bool.eq_false_iff.mpr h
    rw [hf] at hdef; simp at hdef; rw [hdef] at hok; exact Bool.false_ne_true hok
  have hlen_ok:Nat.beq (VF ps) zU = true:=by
    by_contra h; have hf:Nat.beq (VF ps) zU = false:=Bool.eq_false_iff.mpr h
    rw [hbp_ok,hf] at hdef; simp at hdef; rw [hdef] at hok; exact Bool.false_ne_true hok
  rw [hbp_ok,hlen_ok] at hdef; simp only [Bool.not_true,Bool.or_self,Bool.false_eq_true,↓reduceIte] at hdef
  have hlen:VF ps = zU:=Nat.eq_of_beq_eq_true hlen_ok
  have hbp_spec:∀ pc ∈ ps,∀ m,pc.dLo ≤ m → m < pc.dHi → VQ (YS filterP m) = pc.st :=
    hbp_thm hbp_ok
  cases hev_eq:JL (filterP != 0) fuel ps xW xlLoW xlHiW j1W with
  | mk okEv rest =>
    rcases rest with ⟨gLo,gHi,nzJ⟩
    rw [hev_eq] at hdef
    dsimp only at hdef
    have hev_ok:okEv = true:=by
      by_contra h; have hf:okEv = false:=Bool.eq_false_iff.mpr h
      rw [hf] at hdef; simp at hdef; rw [hdef] at hok; exact Bool.false_ne_true hok
    rw [hev_ok] at hdef; simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte] at hdef
    have hev_ok':(JL (filterP != 0) fuel ps
        (word (2^96) (VF ps) (fun k =>Tiles.edge (J0+2*(0+k)+par)))
        (word (2^128) (VF ps) (fun k =>VZ par (0+k)))
        (word (2^128) (VF ps) (fun k =>Qu par (0+k)))
        (word (2^96) (VF ps) (fun k =>J0+2*(0+k)+par+1))).1 = true:=by
      have h1:(JL (filterP != 0) fuel ps xW xlLoW xlHiW j1W).1 = true:=by rw [hev_eq]; exact hev_ok
      simpa only [hlen,Nat.zero_add,← hX,← hL,← hH,← hJ] using h1
    obtain ⟨fLo,fHi,fNz,heLo,heHi,heNz,YX,hbd⟩ :=
      znB filterP par hpar fuel ps 0 (by omega) hbp_spec hev_ok'
    have heLo':gLo = word (2^128) zU fLo:=by
      have h1:(JL (filterP != 0) fuel ps xW xlLoW xlHiW j1W).2.1 = word (2^128) zU fLo:=by
        simpa only [hlen,Nat.zero_add,← hX,← hL,← hH,← hJ] using heLo
      rwa [hev_eq] at h1
    have heHi':gHi = word (2^128) zU fHi:=by
      have h1:(JL (filterP != 0) fuel ps xW xlLoW xlHiW j1W).2.2.1 = word (2^128) zU fHi:=by
        simpa only [hlen,Nat.zero_add,← hX,← hL,← hH,← hJ] using heHi
      rwa [hev_eq] at h1
    have heNz':nzJ = word (2^96) zU fNz:=by
      have h1:(JL (filterP != 0) fuel ps xW xlLoW xlHiW j1W).2.2.2 = word (2^96) zU fNz:=by
        simpa only [hlen,Nat.zero_add,← hX,← hL,← hH,← hJ] using heNz
      rwa [hev_eq] at h1
    have KD:2^69 < 2^96:=Nat.pow_lt_pow_right (by decide) (by decide)
    have hshLo:VS 17 128 96 gLo = word (2^96) zU fLo:=by
      rw [heLo',Z9 (by decide +kernel:zU ≤ 2^17) fLo,
        Pd 17 128 96 (by decide) (by decide) _ (fun i _ =>by split_ifs with h; exact (YX i (by omega)).1.trans KD; exact Nat.two_pow_pos 96)]
      exact (Z9 (by decide +kernel:zU ≤ 2^17) fLo).symm
    have hshHi:VS 17 128 96 gHi = word (2^96) zU fHi:=by
      rw [heHi',Z9 (by decide +kernel:zU ≤ 2^17) fHi,
        Pd 17 128 96 (by decide) (by decide) _ (fun i _ =>by split_ifs with h; exact (YX i (by omega)).2.1.trans KD; exact Nat.two_pow_pos 96)]
      exact (Z9 (by decide +kernel:zU ≤ 2^17) fHi).symm
    refine ⟨fLo,fHi,fNz,?_,?_,?_,fun i hi =>YX i (by omega),fun i hi =>by
      simpa only [Nat.zero_add] using hbd i (by omega)⟩
    · rw [hdef]; exact hshLo
    · rw [hdef]; exact hshHi
    · rw [hdef]; exact heNz'
noncomputable def Fo {filterP par ZJ fuel logsW lensW xW xlLoW xlHiW j1W:ℕ}
    (hpar:par ≤ 1)
    (hX:xW = word (2^96) zU (fun i =>Tiles.edge (J0+2*i+par)))
    (hL:xlLoW = word (2^128) zU (fun i =>VZ par i))
    (hH:xlHiW = word (2^128) zU (fun i =>Qu par i))
    (hJ:j1W = word (2^96) zU (fun i =>J0+2*i+par+1))
    {r:Bool × ℕ × ℕ × ℕ}
    (hdef:r = IL filterP ZJ fuel logsW lensW xW xlLoW xlHiW j1W)
    (hok:r.1 = true) :
    ∃ (fLo fHi fNz:ℕ → ℕ),
      r.2.1 = word (2^96) zU fLo ∧
      r.2.2.1 = word (2^96) zU fHi ∧
      r.2.2.2 = word (2^96) zU fNz ∧
      (∀ i < zU,fLo i < 2^69 ∧ fHi i < 2^69 ∧ fNz i < 2^37) ∧
      (∀ i < zU,
        let j:=J0+2*i+par
        let x:=Tiles.edge j
        let D:=YS filterP (x/B)
        fNz i = Jh D*(j+1) ∧
        (if filterP = 0 then
          ((fLo i:ℝ) - QJ ≤ (420*(R:ℝ)*zO/zh) * ∑ d ∈ D,(μ d:ℝ)*Y1 B x d ∧
           (420*(R:ℝ)*zO/zh) * ∑ d ∈ D,(μ d:ℝ)*Y1 B x d ≤ (fHi i:ℝ) - QJ)
        else
          ((fLo i:ℝ) - Vc ≤ -(420*(R:ℝ)*zO/zh) * ∑ d ∈ D,(μ d:ℝ)*Y1 B x d ∧
           -(420*(R:ℝ)*zO/zh) * ∑ d ∈ D,(μ d:ℝ)*Y1 B x d ≤ (fHi i:ℝ) - Vc))) :=
  zs7 hpar hX hL hH hJ (zmq filterP ZJ logsW lensW) hdef hok
noncomputable def zbh:ℕ:=zbD.val.2.1
noncomputable def zbg:ℕ:=zbD.val.2.2.1
noncomputable def zbi:ℕ:=zbD.val.2.2.2
noncomputable def zhx :
    ∃ (fLo fHi fNz:ℕ → ℕ),
      zbh = word (2^96) zU fLo ∧ zbg = word (2^96) zU fHi ∧ zbi = word (2^96) zU fNz ∧
      (∀ i < zU,fLo i < 2^69 ∧ fHi i < 2^69 ∧ fNz i < 2^37) ∧
      (∀ i < zU,
        let j:=J0+2*i; let x:=Tiles.edge j
        fNz i = Jh (VO B x)*(j+1) ∧
        (fLo i:ℝ) - QJ ≤ (420*(R:ℝ)*zO/zh) * ∑ d ∈ VO B x,(μ d:ℝ)*Y1 B x d ∧
        (420*(R:ℝ)*zO/zh) * ∑ d ∈ VO B x,(μ d:ℝ)*Y1 B x d ≤ (fHi i:ℝ) - QJ):=by
  have h:=Fo (filterP:=0) (par:=0) (by decide) (by simpa using Uy) J6.1 J6.2
    (by simpa using Pe) zbD.property zox
  simpa only [zbh,zbg,zbi,Nat.add_zero,zmL,↓reduceIte] using h
noncomputable def K7 (p:ℕ):ℕ :=
  match p with
  | 37 =>zbr.val.2.1
  | 41 =>zbs.val.2.1
  | 43 =>zbt.val.2.1
  | 47 =>zbu.val.2.1
  | 53 =>zbv.val.2.1
  | 59 =>zbw.val.2.1
  | 61 =>zbx.val.2.1
  | 67 =>zby.val.2.1
  | _ =>0
noncomputable def K6 (p:ℕ):ℕ :=
  match p with
  | 37 =>zbr.val.2.2.1
  | 41 =>zbs.val.2.2.1
  | 43 =>zbt.val.2.2.1
  | 47 =>zbu.val.2.2.1
  | 53 =>zbv.val.2.2.1
  | 59 =>zbw.val.2.2.1
  | 61 =>zbx.val.2.2.1
  | 67 =>zby.val.2.2.1
  | _ =>0
noncomputable def J5 (p:ℕ):ℕ :=
  match p with
  | 37 =>zbr.val.2.2.2
  | 41 =>zbs.val.2.2.2
  | 43 =>zbt.val.2.2.2
  | 47 =>zbu.val.2.2.2
  | 53 =>zbv.val.2.2.2
  | 59 =>zbw.val.2.2.2
  | 61 =>zbx.val.2.2.2
  | 67 =>zby.val.2.2.2
  | _ =>0
noncomputable def zgN {p:ℕ} (hp:JQ p = true) :
    ∃ (fLo fHi fNz:ℕ → ℕ),
      K7 p = word (2^96) zU fLo ∧ K6 p = word (2^96) zU fHi ∧ J5 p = word (2^96) zU fNz ∧
      (∀ i < zU,fLo i < 2^69 ∧ fHi i < 2^69 ∧ fNz i < 2^37) ∧
      (∀ i < zU,
        let j:=J0+2*i; let x:=Tiles.edge j
        fNz i = Jh (KB p B x)*(j+1) ∧
        (fLo i:ℝ) - Vc ≤ -(420*(R:ℝ)*zO/zh) * ∑ d ∈ KB p B x,(μ d:ℝ)*Y1 B x d ∧
        -(420*(R:ℝ)*zO/zh) * ∑ d ∈ KB p B x,(μ d:ℝ)*Y1 B x d ≤ (fHi i:ℝ) - Vc):=by
  have hcases:p = 37 ∨ p = 41 ∨ p = 43 ∨ p = 47 ∨ p = 53 ∨ p = 59 ∨ p = 61 ∨ p = 67:=by
    simp only [JQ,Bool.or_eq_true,beq_iff_eq] at hp; tauto
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h:=Fo (filterP:=37) (par:=0) (by decide) (by simpa using Uy) J6.1 J6.2
      (by simpa using Pe) zbr.property zmM
    simpa only [Nat.add_zero,FA (by decide:0 < 37),if_neg (by decide:37 ≠ 0),
      K7,K6,J5] using h
  · have h:=Fo (filterP:=41) (par:=0) (by decide) (by simpa using Uy) J6.1 J6.2
      (by simpa using Pe) zbs.property zmN
    simpa only [Nat.add_zero,FA (by decide:0 < 41),if_neg (by decide:41 ≠ 0),
      K7,K6,J5] using h
  · have h:=Fo (filterP:=43) (par:=0) (by decide) (by simpa using Uy) J6.1 J6.2
      (by simpa using Pe) zbt.property zmO
    simpa only [Nat.add_zero,FA (by decide:0 < 43),if_neg (by decide:43 ≠ 0),
      K7,K6,J5] using h
  · have h:=Fo (filterP:=47) (par:=0) (by decide) (by simpa using Uy) J6.1 J6.2
      (by simpa using Pe) zbu.property zmP
    simpa only [Nat.add_zero,FA (by decide:0 < 47),if_neg (by decide:47 ≠ 0),
      K7,K6,J5] using h
  · have h:=Fo (filterP:=53) (par:=0) (by decide) (by simpa using Uy) J6.1 J6.2
      (by simpa using Pe) zbv.property zmQ
    simpa only [Nat.add_zero,FA (by decide:0 < 53),if_neg (by decide:53 ≠ 0),
      K7,K6,J5] using h
  · have h:=Fo (filterP:=59) (par:=0) (by decide) (by simpa using Uy) J6.1 J6.2
      (by simpa using Pe) zbw.property zmR
    simpa only [Nat.add_zero,FA (by decide:0 < 59),if_neg (by decide:59 ≠ 0),
      K7,K6,J5] using h
  · have h:=Fo (filterP:=61) (par:=0) (by decide) (by simpa using Uy) J6.1 J6.2
      (by simpa using Pe) zbx.property zmS
    simpa only [Nat.add_zero,FA (by decide:0 < 61),if_neg (by decide:61 ≠ 0),
      K7,K6,J5] using h
  · have h:=Fo (filterP:=67) (par:=0) (by decide) (by simpa using Uy) J6.1 J6.2
      (by simpa using Pe) zby.property zmT
    simpa only [Nat.add_zero,FA (by decide:0 < 67),if_neg (by decide:67 ≠ 0),
      K7,K6,J5] using h
end RegTable
end

namespace ReqVecs
end ReqVecs

end B6f45

end
