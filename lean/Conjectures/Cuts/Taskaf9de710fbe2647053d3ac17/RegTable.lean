import Conjectures.Cuts.Taskaf9de710fbe2647053d3ac17.CenterNode
import Conjectures.Cuts.Taskaf9de710fbe2647053d3ac17.Carried05b

noncomputable section

namespace RegTable64
open Finset B6f45 B6f45.Edges B6f45.Boxes B6f45.Words B6f45.Tiles B6f45.TilesChecked B6f45.ShiftPack B6f45.LogShort B6f45.Long B6f45.FastMoeb B6f45.Center B6f45.RegTable Center64 NodeBase64
open scoped ArithmeticFunction.Moebius
noncomputable def zl5_64:ℕ := 0x6d7cf6d7ba6d7af6d78f6d77a6d7596d72e6d70e6d6f96d6d86d6776d6576d6166d60b6d5b56d5aa6d5946d5696d5326d5276d5126d5076d4c66d4846d46e6d4646d44e6d42d6d4226d3eb6d3aa6d3896d37e6d35d6d31b6d2e46d2b86d2a26d2976d2816d2606d2346d1dc6d1ba6d1996d14c6d1366d12a6d0f36d0e86d0c66d0b06d0a56d0846d04c6d0416cffe6cfe86cfa56cf786cf616cf566cefd6ced06ceae6ce8c6ce766ce546ce106cdef6cdcd6cd9f6cd7e6cd676cd3a6cd236ccf66ccd46cc906cc796cc576cc4b6cc296cc126cc076cbf06cbe56cbac6cba06cb676cb5c6cb006cad26ca996ca776ca496ca266ca0f6ca046c9ca6c9a76c9796c9626c9566c9346c8b46c8926c8866c86f6c84c6c81d6c7fb6c7e36c79d6c7926c76f6c7576c7346c6e26c6a86c69c6c6856c6626c6336c60f6c5ec6c5d56c5476c5186c5006c4dd6c4966c48a6c4726c4666c44f6c3fc6c3e46c3c06c3796c36d6c3496c3256c30d6c3016c2c66c2ba6c2966c27e6c24e6c2126c1ca6c19a6c1826c15e6c1526c1096c0cd6c0a96c0786c0546c02f6bff36bfc26bfaa6bf9e6bf866bf796bf616bf306bef36becf6bec36be796be176bdf36bdce6bdc16bd9d6bd5f6bd536bd096bca66bc816bc5c6bc506bc066bbed6bbc86bb966bb716bb4b6bb266bb0d6bab66ba9d6ba916ba786ba526b9fb6b9e26b9af6b9716b9646b93e6b9196b8f36b8da6b8826b8686b8436b7ab6b79e6b7856b75f6b7396b72c6b6ec6b6e06b6c66b6a06b6476b62d6b6206b5fa6b5e06b5ba6b5876b56d6b5476b53a6b4ed6b4c66b4ad6b4396b3de6b3c46b39e6b3776b36a6b3436b31c6b3026b2f56b2b46b2a76b2666b2596b2326b2186b1e46b1bd6b1a26b1956b1546b11f6b0f86b0de6b0d16b0a96b08f6b0196b00b6afe46af956af6d6af1e6af036aedb6ae646ae3c6ae076addf6adc46adb76ad9c6ad4c6ad3e6acfb6acd36acc66ac836ac4d6ac326ac256ac0a6abe16abab6ab836aaee6aab86aa8f6aa746aa4b6aa156a9d16a9a86a99b6a97f6a9206a8f76a8ce6a8b26a8896a87b6a8376a8006a7bb6a7686a75b6a7316a6de6a6b56a68b6a6706a61c6a60e6a5c96a5bb6a5756a5146a4f86a4c06a4a46a46c6a4426a4266a3fc6a3ee6a3d26a3a86a36f6a3456a31b6a2ff6a2d46a2c66a27f6a2716a2556a19d6a1726a1556a12b6a11d6a0f26a0c76a0aa6a0556a0466a01b69ff069fa969f7e69f4469f2769f1969efc69e6c69e2369e1569dcd69dbe69d6769d4a69d3b69cf369c8d69c6f69c6169c0969bc069b9469b8569b6869b3c69b2d69b0169ae469ab769a8b69a5f69a5069a2469a06699ae6994669928698cf698936980d697ef697c2697b369786697596973b6972c6970e696a569687696786964b695a56959669577695686951c694e0694c16943869429693dd693ce693a06938169353692e8692ba6929b6925e69211691e2691b4691866917669148690fb690cc6908e6905f6904069031690126900268fb468fa468f4768f2768ef868ec968eba68e8b68e5c68e0d68d7f68d4068d2068cf168cb268c9268c8268c5268bf368bc368b7468b6468b4468b1468ad468a8468a7468a23689e3689c3689836893268922688d1688c1688a0688706882f687fe687ce687ad6877c6874b6873b686a868687685f4685e3685b2685916854f6851e684fd684cc68458683f4683d3683a16832d682fb682da682c968275682656821168200681ce681ac6817a681696813768115680b06807d6803a680186800767fd467f7f67f3b67f1967f0867eb367e1a67de667dd567db367d3b67d0767cd467c7e67c6c67c3867c1667be267b7a67b6967b1267b0167ade67acd67aaa67a7567a6467a30679d8679a46795e678c06789d6786867821677fe677c9677b767794676ae6768a67655676436760d675d8675b4675a267501674dd674cb674956743b67429673cf6739967387673636732d6731b672c0672ae6728a672536720a671d46719d671666710b67066670536702f66fae66f5166ee366ed066e9866e6166e3c66dcc66db966d8266d1266cb466c3166c0b66bf966bd366b2966b1666ab866a6c66a3366a0d669c16699b66916668dd668b7668a3667f7667d1667976675d66724667106669c666626663c665ee665b46658d6653f664ca664696642e6641b663b9663a56636a6634366308662cd662426621b66207661a46616966119660dd660b5660a26602a65fc665f8a65f4d65f1165efd65e8465e4865de365dcf65d5565d1865cb365c3865c2465bfb65b8065b6c65b2e65b0565af165ac8659d0659bc6597e65954658c36589a6585b658466581d6578b657616570d656e36568f65650655e7655d2655a8655686555365514654e9654d4654aa6542a6536a653556532a652ea65294651e8651a86519265126651116500c64fe164fcb64fa064f5e64ec564e5864e4264dbe64d7c64d3a64d0e64cf864ccc64c8964c0464bc264bab64b2664ab664aa064a5d64a306499364922648df648846484064813647fc647b86478b646a764635645d964595645226450b64498644806443b643c7643b06433c64325642df642b16429964253641de641526413a6410b640f4640c56407e63ff163fd963faa63f1b63f0463ebc63e8d63e7563db663d2663cde63cc663c9663c3663bee63b2c63ae363acb63a08639bf639766395e63914638cb6389963881637ed63759636dd6367a63630635e5635b36351d63504634b9634876346e63423633f0633a56330d632a86327563210631c4631446312b630f86304462ff762fc462faa62f2a62ec262e7562e4162d8b62d0962cef62cbb62ca062b8062b6662b3162ae262a7862a29629f46298a62955629056284a62815627fa62759626d26268262631625df6257362522624eb624996242c623da623a46235162336622ac6229162207621eb62198621616210e620f26209f620676204b61fbf61f6c61ec361e5361d1c61d0061cc761cab61c7261c0061b1b61aff619fc619a66196c61915618be618a1617b96179b61709616ec6163c61601615a96155161533614db6149f61446613ed61394613766131d611d36111f61100610c4610a660ff060f9560f5860ede60ea160e2760dcb60d1260cd560c7860bbe60b9f60b6160a87609eb609cb6092e608d0608b060813606d56067660636605b660576605166049560455603d460393602b06026f601ec6014960128600c65ff5b5ff3a5fed75fe735fe305fd475fc7e5fc3a5fbd55fb705fb4e5fae95fa835f9d95f9735f9515f8845f81d5f7d85f7715f6e65f67f5f6395f5465f42e5f40b5f3c55f35b5f3385f2645f21d5f1b35f0b95f0725f04e5efe35ef2f5ef0b5ee565edea5edc65ed7d5ed105ecec5ec7e5ec355ec115ebc75eb595eaeb5ea585ea0e5e9e95e92f5e82b5e7bb5e7705e74a5e6ff5e6695e53a5e5145e4305e28b5e2185e1f15e17d5e1305e1095e0955dfd25de725de4b5dd865dc985dc715dc215dbaa5db0a5da1a5d9a15d9515d8355d7e45d7bb5d7415d64c5d5d15d57f5d5035d4da5d4875d40b5d2e85d26b5d2175d1995d16f5d0f15cf1f5cef55cdf45cd9f5cd1e5cc9d5cc725cbf05cb9a5cb6e5ca955ca125c9635c90b5c8e05c77f5c6cd5c6485c5ef5c42e5c3d45c34d5c23d5c1865c0a15c0745c0185bf8d5bf5f5bded5bdbe5bca65bbbb5bb8c5bb2e5bafe5b9e25b9535b8655b7145b6235b5f25b5605b4ff5b46d5b3a95b3465b3155b2b35b21f5b1585b0c35af975ae9c5ae695acd45aca15ac3b5aad55aa3b5a9a05a8685a7645a72f5a6c65a6925a6295a58a5a4175a26c5a1945a05059f4059df759dc059d5259cac59b2859ab859a1059967598be59886597dc596bf596865952e5940e593d459360590a25906758ff158f4058ceb58bbe58b0858acb58a155899b5895e588a65882b587725867a585fe58504584875838b582ce5824f581905801057f0f57e4d57d8a57c0257b3d57ab957a77579f3579b057863576d157606575c25753b5742a5735d572d45728f572055701f56ec156c4456b2756a4f569775649c563bd56372561b15611b560cf5603855f5455f0855e2255d8955d3c55a82558fa5572055631555e1554f0553fe5535d551745502b54f3454e3a54c9954b485499f5494a545955448f54388542275411c5401053f5c53f0253e4e53b1953a04539a8537d653779535a2534855342653247531e7530c45300252db652c8d52aff529d2528a3527d85250b523d55229c521cb5202651e1251c6451b8c5174451666515f651516511ff5111b510a850fc350c9550a48509d1508e35086b5061150597502b95004c4fcda4fbdb4f9d94f8d64f74f4f5404f4374f2a64f1124eef34ec424ea144e7524e5164e3644e2414decc4de384dc764dab04d97f4d8e64d5e14d2324d1934d0534ce704cc874cbe34c9f54c8014c4b44c2b24c2064bffd4bdee4ba744b8564b1d64b11a4aca14aa5a4a8d24a5b74a4254a0f749c1849a714999c497f04948c491f74903948d9448cb14882f48745482a247ed747cea479014760547401470f146dd4469994665c4642c4631245d7445a01451b544f4544e0a44b8e4429743bed43a90437cf4339b4322f42dda4296c424e341d1441b7b41699413464119740e2d4038e3f8503f6603f26f3f06f3e61c3e3fa3dd6e3d6a73d2003cacc3c3513c0c13b36b3b0a23a8093a21538ba8384bd3812e379de3761a36e5835dd13506a346ef337c43326f3274d3154930ee32fa4b2e33a2d2262c9012b54b00000
noncomputable def znC_64:ℕ := 0x2002c005004000b0040016004000b00400300040021001402b001800b005401c001400b0014021008400b001400b0040006006c021004000600400210070016002c005002c011005802c0044010009c00b001801b0018011002c005004401c0014022002c021005c00b001802c005c011004400b00440220044010005c011002c017002c0170044022002c0110018011003000500300050074006007000600b801700700120058012002c0060074011005c00c00180110100011001800b0048017004400c008c006004400c00480290074006002c012005c012004800b011c018003001100900060030006002c02a0030012008c006004801200300060078006004800c006001e00900180030012001802400780120064012004801e006400c001800c001800c006401e0048006009403100480130018012007c00600940320048013001802500300130064012004c013003002c0030006003401300ac00d006401f001c0130048013003402c003401201300070030013004c0070080006003401300b000d001c0130034013006400d004c0070098014003003a00b800d004c013001c013005000d001802100180210018014003401a005000d001802100680140034006005000d00ec00700500270050028003401400f0014006801400380060038028001c0210050007008401b00380060038014006c014012c01b005000e005001b0088015001800e00c0014005400e0050007008801c008802a001801500a8014005400e00a80070088007008c031003801c003801c005400e005400700380150070015005400e0058007008c007003805c005800e00540080054015003c02a00200150058023005801d0038007003c0480090007009000800ac00f001c02400cc00f001c02c0094016001c00f0058007005800f00580160058008005800f00b0034003c02c0078043003c017001c017005800f002000f00d000f0020016014c008003c008009801e003c045001c0260020017003c01700d8017003c01f0098018005c0170020017009c017007c01700400070040008009c00800b8010006001700200170060027011c02000400170080010002001800bc01800a0008004001800800280020028008001000800290020028002001100600200064018004001900600080128010012800800640100084019004001900e8032004001900e8019004400800a800800a800900640110064008006401100cc0190088011002001a00a8022004400900a804d0068008004403c006801a00ac00900680110068034002002c002001200240110068009006802c0068023013c011006c023004801a002401201cc0120068009006c01b00480090140012002401b00b400900b401b0024012006c00900b8009004801b009401b006c01c00b40530024012010402e00e0009007001b004c038002401c00e002f01040130028012015400a00bc02600700130098013010c01c004c00a0158013007401d007400a00e801d004c0270074013009c03b00c001e0024031002801e004c01e0074046004c00a00c801e009c01e005000a00f0032007801e007800a00f401e00c800a00f401f00cc03d002801400f800a007c014002801501f000a007c0150120015007c00b0050049005402a005402a0080034002c015008000a0080015002c01501000600028016008002b0158020002c0360028083005400b00580210130037002c0420084021005800b0058021010c021002c04300e000b00840170138039008402e00880160030022005807200e402e008803a002c03a003002200e800c00e800b008c017003002300ec0460030017003001700900460030018011c00c009001700300600120024003001800c002401840240030062009002500300250090019003004a012803e00c80250094019012c00d009401900340250068025013003300640330098040003001a0168026006800d0100034009801a016c041003401b0034090003401a00a0035009c01b00d401a00a005e006800e014004400a002800a403600a401b00a403700a401b00a400e011400d011400e00a801b00a800e00a401c003804600a805400e009c003801c003c01c00e4072003808200ac01d00ac02c0038074003c049003c058007402c00b000f00b001e00b402c00b400f00b00a50168010007800f016c02d007c03d007803d00b805d007802f017400f007c06d0138010013c02f004004e027c030008004000800300100020010402001c80200108051004403102d401100c80310088074019402200c8033004403200cc05500cc011019c033008c0330118033008c07a0230011008c035004806a008c03501f402400480350168012016c036004802400dc01200dc024004802500dc0370128025004805d02080380098013009404b026001301c80d200e801300e8027004c03a01880b0004c06301dc01300a003c014007800f00290234029005003d01ec03d00a403e005402900f809200f802a00fc01500fc0e9005408100a80410100016010402b005806c010805700b001602c0059010c02c038402d010c0880170072005c02e011401702e80170230075006002f006008e011c07702a4078006404900c004901880320060031012c063012809601f8019032c01900cc0b3013404e02700820068035006803401400b9035806c0288088029001c00dc05303080380150054015401c015408e00740ac024001d00e815f007403b016412a025c05b007805b00f401f017003d017407c00f807d00f807e017c03f01800c0020006101880c40188042008404200880a6032406600880430224066011402201140f302bc13f023806c01b026e01bc026038004c009404c01c802601cc04c009c15d03100ed01dc02801e407901400f5029007c01f40d102a00d400ac1da020c08402c0086021805a00b405a066808b00b80e900b80ec023803003bc03002480610498094031c097025c066059809b0274068034c10a035c06c089006f00e0070062c07200e8073065812700ec07700f012d00f416f04dc1b901fc10102080c3042008403240ca043c159045c16104780d902441bb01280e1038c0980134182076004f02800f203d005203dc0fa069c101015810404201bd043c340017823c04900c406340c9065c270034c06b03581b205280df054c071090407509481e503dc1f405f8102062018f087419f046008d0b3c1b91098138027813e11ec35602b816008680b608ac23709103e8033027106a80d706d4550167c0f807e010014a81110d18363095039a0ef41481aac16511302fa2cdc37507203a807883e1210c6b412f47960aa859124083332930b892228492276d03c
noncomputable def FB64 (p:ℕ):ℕ :=
  match p with
  | 37 => 0x2ba000cd00270001aa000d8001b4005500059f000f8001f8001000052a001110034600363002540039a003bd00148006ab001650044c002fa00b3700376001c7003a8001e2003e100843006b4004be00795002aa00592009010033400a4b00b890088a00492164810103c
  | 41 => 0x530054f0059f000f8001f8001000052a001110034600363002540039a003be00147006ac001640044c002fb00b3600376001c7003a8001e2003e100844006b3004be00795002ab00591009010033400a4b00b890088a00e6d15aa601a17
  | 43 => 0x10f005a0000f8001f800100005290011200345003640025400399003be00148006ab001640044d002fa00b3600376001c7003a9001e2003e100843006b3004be00795002ab00591009020033300a4c00b8900d1c009db15aa601ea9
  | 47 => 0x115001000052a0011100345003640025400399003be00148006ab001640044d002fa00b3700375001c7003a9001e2003e100843006b3004be00795002ab00591009020033300a4c0141300492009db15aa602733
  | 53 => 0xd00363002540039a003bd00148006ab001650044c002fa00b3700376001c7003a8001e2003e100843006b4004be00795002ab005910090100334015d40088a00492009db15aa6032bc
  | 59 => 0x2d000147006ac001640044d002fa00b3600376001c7003a8001e2003e100844006b3004be00795002ab005910090200d7f00b880088a00493009db15aa503d08
  | 61 => 0xe4006ac001640044c002fa00b3700376001c7003a8001e2003e100843006b4004be00795002ab0059100c3500a4b00b890088a00492009db15aa60403b
  | 67 => 0x43f002fa00b3600376001c7003a8001e2003e100844006b3004be00795002ab00e930033300a4c00b880088a00493009db15aa50493d
  | 71 => 0x1a800b3600376001c7003a8001e2003e100844006b3004be007950083c009020033300a4c00b880088a00493009da15aa604ece
  | 73 => 0xa3300376001c7003a9001e1003e200843006b3004be00a4000591009020033300a4c00b880088a00493009db15aa605178
  | 79 => 0x29e00376001c7003a8001e2003e100844006b300c53002ab00591009020033300a4c00b880088a00493009db15aa50590e
  | 83 => 0x156001c7003a8001e2003e10084400b7100795002ab00591009020033300a4c00b880088a00493009db15aa605dcb
  | 89 => 0x12001e2003e100ef7004be00795002ab00591009010033400a4b00b890088a00493009da15aa60647f
  | 97 => 0x5d5006b3004be00796002aa00591009020033300a4c00b890088a00492009db15aa606cc2
  | 101 => 0x1f4006b3004be00795002ab00591009020033300a4c00b890088a00492009db15aa6070a3
  | 103 => 0x12006b3004be00796002aa00591009020033300a4c00b890088a00492009db15aa607285
  | _ => 0
noncomputable def FC64 (p:ℕ):ℕ :=
  match p with
  | 37 => 0x6d2606d0c66cbe56c8926c6e26c3796b8da6ad9c6abab6a7bb6a5bb69b6869946692ba68bf36874b680186789d6760d668b7665ee65d5565761640f463a086367a62f2a62b66623a46131d605b65fc3a5ed105e7bb5dc985ca955c42e5af97598865877257e4d2b54b
  | 41 => 0x6d72e6cc906c1526bf616bb716b9716af1e6acfb6a67069fa969b01693ce68c52689c367c6c679a46710b66b16654aa64dbe64a30642df63f1b63759626d26196c60ff0600c65fb705f04e5de4b5d7e45c34d5ac3b59b2857e4d2c901
  | 43 => 0x6d5b56ca776c8866c4966c2966b8436b6206af956a8ce6a42669cf369577692e868591682c967a306743b65dcf656e36535564c04648406407e62ff76229161915609eb604955f9735e7705e1095cc725b56059b28587722d226
  | 47 => 0x6d5aa6d3aa6c9566c7346c0a96b9e26b53a6ae076a68b6a3fc696a5693dd68b446854f66ee3667f76646965d1865954651926410b633a562a2961aff615a960a875f8845f21d5dd865b5605ac3b598862e33a
  | 53 => 0x6d7ba6d0f36cc4b6c5186bd9d6bb0d6adb76aaee6a25569c61685f467f0867b7a6742967066668a36581d64ab66413a6321062cbb6219860f956092e5dd865cc725c34d5af972fa4b
  | 59 => 0x6d2346cfa56c24e6bf866b6ec6b0f869a8b693a069012688c1684fd67d3b66cb465f4d655d2646a764152636306242c6092e5f21d5e1095d7e45c42e30ee3
  | 61 => 0x6d60b6c8b46c5ec6bd536b75f6a0f269a066967868f2768b64683a16731b665b465c3864d0e647b863c966242c60f955f8845e7705de4b5ca9531549
  | 67 => 0x6cf566c9626b2f56ac0a6a87b6a12b69d67695a56851e677b766e3c65f11659bc63c96636306219860a875f9735f04e5dc983274d
  | 71 => 0x6d4846be176b72c6b39e6ac4d6a8896a0c769040682da6795e66a33659bc647b86415262cbb615a9604955fb705e7bb3326f
  | 73 => 0x6c36d6bc816b8f36b1a26addf6a61c695966882f67eb366a3365f1164d0e646a76321061aff609eb600c65ed10337c4
  | 79 => 0x6d2976cbac6c81d6c0cd6bd096b5476a4c06975967eb36795e66e3c65c38655d26413a62a296191560ff05fc3a346ef
  | 83 => 0x6d5276d1996ca496c6856bec36ae3c697596882f682da677b7665b465f4d64ab6633a5622916196c605b63506a
  | 89 => 0x6d7af6d3eb6cc296ae3c6a4c069596690406851e6731b66cb46581d6410b62ff7626d26131d35dd1
  | 97 => 0x6cc296bec36b5476a61c6a0c7695a5683a167d3b668a3651926407e63759623a436e58
  | 101 => 0x6d3eb6c6856bd096addf6a88969d6768b64684fd67066659546484063f1b62b663761a
  | 103 => 0x6d7af6ca496c0cd6b1a26ac4d6a12b68f27688c16742965d1864c04642df62f2a379de
  | _ => 0

theorem zkT64 {d:ℕ} {D:Finset ℕ} (fresh:d ∉ D) :
    VQ (insert d D) = EJ (VQ D) (μ d) (B6f45.Edges.YP d) d := by
  have hnz:d ∉ D.filter (fun e => μ e ≠ 0) := by simp [fresh]
  by_cases active:μ d = 0
  · simp [VQ,EJ,B6f45.Boxes.zaR,VJ,FQ,EF,Jh,B6f45.Boxes.sum,
      fresh,filter_insert,active,za1,times,add_comm]
  · simp [VQ,EJ,B6f45.Boxes.zaR,VJ,FQ,EF,Jh,B6f45.Boxes.sum,
      fresh,filter_insert,active,hnz,add_comm]

noncomputable def zba64 (filterP ZJ:ℕ) (st:KN):KN :=
  match st with
  | ⟨false,d,logsW,lensW,curSt,prevD,acc⟩ => ⟨false,d,logsW,lensW,curSt,prevD,acc⟩
  | ⟨true,d,logsW,lensW,curSt,prevD,acc⟩ =>
    match (Nat.beq filterP 0 || Nat.beq (Nat.mod d filterP) 0) with
    | false =>
      if Nat.ble d 30 then ⟨true,Nat.add d 1,logsW,lensW,curSt,d,acc⟩
      else ⟨true,Nat.add d 1,logsW,lensW,curSt,prevD,acc⟩
    | true =>
      match IZ d with
      | m =>
        match (m != 0) with
        | false =>
          if Nat.ble d 30 then ⟨true,Nat.add d 1,logsW,lensW,curSt,d,acc⟩
          else ⟨true,Nat.add d 1,logsW,lensW,curSt,prevD,acc⟩
        | true =>
          zb (Nat.land logsW 1048575) fun j =>
          if !(Nat.ble (FD j) d && Nat.ble (Nat.add d 1) (FD (Nat.add j 1))) then
            ⟨false,d,0,0,curSt,prevD,[]⟩
          else
            zb (Nat.shiftRight logsW 20) fun logsW' =>
            match EJ curSt m j d with
            | nextSt =>
              if Nat.ble d 30 then ⟨true,Nat.add d 1,logsW',lensW,nextSt,d,acc⟩
              else
                zb (Nat.land lensW (Nat.sub (Nat.shiftLeft 1 ZJ) 1)) fun L =>
                zb (Nat.shiftRight lensW ZJ) fun lensW' =>
                ⟨true,Nat.add d 1,logsW',lensW',nextSt,d,⟨prevD,d,L,curSt⟩ :: acc⟩

noncomputable def zkZ64 (f:KN → KN) (st:KN):KN :=
  Fm f 3 (Fm f 4 (Fm f 6 (Fm f 7 (Fm f 8 (Fm f 9 (Fm f 13 st))))))

noncomputable def zgu64 (filterP ZJ logsW lensW:ℕ):Bool × List Il :=
  zdk ZJ (zkZ64 (zba64 filterP ZJ) ⟨true,1,logsW,lensW,zfL,0,[]⟩)

def Ik64 (filterP targetD:ℕ) (st:KN):Prop :=
  st.ok = true →
    st.d = targetD ∧
    (30 ≤ st.d - 1 ∨ st.acc = []) ∧
    st.prevD ≤ st.d - 1 ∧
    (∀ m, st.prevD ≤ m → m < st.d → VQ (YS filterP m) = st.curSt) ∧
    (∀ pc ∈ st.acc, ∀ m, pc.dLo ≤ m → m < pc.dHi → VQ (YS filterP m) = pc.st)

theorem zug64 (filterP ZJ targetD:ℕ) (hd_pos:0 < targetD) (hd_le:targetD ≤ 11840)
    (st:KN) (hinv:Ik64 filterP targetD st) :
    Ik64 filterP (targetD + 1) (zba64 filterP ZJ st) := by
  rcases st with ⟨ok,d,logsW,lensW,curSt,prevD,acc⟩
  cases ok
  · intro h; exact absurd h Bool.false_ne_true
  · dsimp only [Ik64] at hinv
    obtain ⟨rfl,hd_or,hprev,hcur,hacc⟩ := hinv rfl
    have hm_eq:IZ d = if d.Coprime zh then μ d else 0 := znI (by omega)
    have hprev_st:VQ (YS filterP (d - 1)) = curSt := hcur (d - 1) hprev (by omega)
    have Ix:Icc 1 d = insert d (Icc 1 (d - 1)) := by ext k; simp only [mem_Icc,mem_insert]; omega
    have hfresh:d ∉ YS filterP (d - 1) := by unfold YS; split_ifs <;> simp <;> omega
    have hbranch_same:∀ (logsW':ℕ) (hnext:VQ (YS filterP d) = curSt),
        Ik64 filterP (d+1)
          (if Nat.ble d 30 then ⟨true,Nat.add d 1,logsW',lensW,curSt,d,acc⟩
           else ⟨true,Nat.add d 1,logsW',lensW,curSt,prevD,acc⟩) := by
      intro logsW' hnext
      by_cases hd30:Nat.ble d 30 = true
      · rw [if_pos hd30]
        have hd_le30:d ≤ 30 := Nat.le_of_ble_eq_true hd30
        have hacc_nil:acc = [] := hd_or.resolve_left (by omega)
        intro _
        refine ⟨rfl,Or.inr hacc_nil,by dsimp only; rw [Zg]; omega,?_,hacc⟩
        intro m hm1 hm2; dsimp only at hm1 hm2; rw [Zg] at hm2
        have hmd:m = d := by omega
        subst hmd; exact hnext
      · rw [if_neg hd30]
        have hd_gt30:¬ d ≤ 30 := fun h => hd30 (Nat.ble_eq.mpr h)
        intro _
        refine ⟨rfl,Or.inl (by dsimp only; rw [Zg]; omega),by dsimp only; rw [Zg]; omega,?_,hacc⟩
        intro m hm1 hm2; dsimp only at hm1 hm2; rw [Zg] at hm2
        by_cases hmd:m = d
        · subst hmd; exact hnext
        · exact hcur m hm1 (by omega)
    unfold zba64; dsimp only
    cases hfilt:(Nat.beq filterP 0 || Nat.beq (Nat.mod d filterP) 0)
    · have hf0:filterP ≠ 0 := by intro h; subst h; simp at hfilt
      have hndvd:¬ filterP ∣ d := by
        intro hdvd
        have Ye:Nat.beq (Nat.mod d filterP) 0 = true := by
          change Nat.beq (d % filterP) 0 = true; rw [Nat.mod_eq_zero_of_dvd hdvd]; rfl
        rw [Ye,Bool.or_true] at hfilt; cases hfilt
      have hnext:VQ (YS filterP d) = curSt := by
        have hsame:YS filterP d = YS filterP (d - 1) := by
          unfold YS; rw [if_neg hf0,if_neg hf0,Ix,filter_insert,if_neg (fun hc => hndvd hc.2)]
        rw [hsame,hprev_st]
      exact hbranch_same logsW hnext
    · cases hact:(IZ d != 0)
      · have hm0:IZ d = 0 := by simpa using hact
        have hnext:VQ (YS filterP d) = curSt := by
          by_cases Yf:d.Coprime zh
          · have hmu0:μ d = 0 := by rw [hm_eq,ite_eq_left Yf] at hm0; exact hm0
            by_cases YW:filterP = 0 ∨ filterP ∣ d
            · have hins:YS filterP d = insert d (YS filterP (d - 1)) := by
                unfold YS
                rcases YW with rfl | hdvd
                · rw [if_pos rfl,if_pos rfl,Ix,filter_insert,if_pos Yf]
                · by_cases hf0:filterP = 0
                  · rw [if_pos hf0,if_pos hf0,Ix,filter_insert,if_pos Yf]
                  · rw [if_neg hf0,if_neg hf0,Ix,filter_insert,if_pos ⟨Yf,hdvd⟩]
              rw [hins,zkT64 hfresh,hmu0,zsj,hprev_st]
            · have hsame:YS filterP d = YS filterP (d - 1) := by
                unfold YS
                have hf0:filterP ≠ 0 := fun h => YW (Or.inl h)
                have hndvd:¬ filterP ∣ d := fun h => YW (Or.inr h)
                rw [if_neg hf0,if_neg hf0,Ix,filter_insert,if_neg (fun hc => hndvd hc.2)]
              rw [hsame,hprev_st]
          · have hsame:YS filterP d = YS filterP (d - 1) := by
              unfold YS
              by_cases hf0:filterP = 0
              · rw [if_pos hf0,if_pos hf0,Ix,filter_insert,if_neg Yf]
              · rw [if_neg hf0,if_neg hf0,Ix,filter_insert,if_neg (fun hc => Yf hc.1)]
            rw [hsame,hprev_st]
        exact hbranch_same logsW hnext
      · simp only [bindN_eq]
        set j := Nat.land logsW 1048575
        by_cases hokLog:(Nat.ble (FD j) d && Nat.ble (Nat.add d 1) (FD (Nat.add j 1))) = true
        · rw [hokLog,Bool.not_true,if_neg Bool.false_ne_true]
          have hm_ne:IZ d ≠ 0 := by simpa using hact
          have Yf:d.Coprime zh := by
            by_contra hnc; rw [hm_eq,ite_eq_right hnc] at hm_ne; exact hm_ne rfl
          have hmu_eq:IZ d = μ d := by rw [hm_eq,ite_eq_left Yf]
          have hdiv_ins:YS filterP d = insert d (YS filterP (d - 1)) := by
            unfold YS
            rcases Bool.or_eq_true_iff.mp hfilt with hf0 | hfd
            · have hf0':filterP = 0 := Nat.eq_of_beq_eq_true hf0
              rw [if_pos hf0',if_pos hf0',Ix,filter_insert,if_pos Yf]
            · by_cases hf0':filterP = 0
              · rw [if_pos hf0',if_pos hf0',Ix,filter_insert,if_pos Yf]
              · have hdvd:filterP ∣ d := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hfd)
                rw [if_neg hf0',if_neg hf0',Ix,filter_insert,if_pos ⟨Yf,hdvd⟩]
          obtain ⟨hle1,hle2⟩ := Bool.and_eq_true_iff.mp hokLog
          have hj_cap:j + 1 ≤ 1378559 := by
            have:j < 2^20 := by
              change logsW &&& ((1 <<< 20) - 1) < 2^20
              rw [Nat.one_shiftLeft,Nat.and_two_pow_sub_one_eq_mod]
              exact Nat.mod_lt _ (by decide)
            omega
          have he1:B6f45.Tiles.edge j ≤ d := by
            have := Nat.le_of_ble_eq_true hle1; rwa [edgeFast_eq] at this
          have he2:d < B6f45.Tiles.edge (j+1) := by
            have := Nat.le_of_ble_eq_true hle2; rw [edgeFast_eq,Zg,Zg] at this; omega
          have hj_le:j ≤ B6f45.Edges.YP d := (TilesChecked.cutoff (by omega) hd_pos).mp he1
          have hj_lt:B6f45.Edges.YP d < j + 1 :=
            Nat.lt_of_not_ge fun hge => he2.not_ge ((TilesChecked.cutoff hj_cap hd_pos).mpr hge)
          have hj_eq:j = B6f45.Edges.YP d := by omega
          have hnext:VQ (YS filterP d) = EJ curSt (IZ d) j d := by
            rw [hdiv_ins,zkT64 hfresh,hprev_st,hmu_eq,hj_eq]
          by_cases hd30:Nat.ble d 30 = true
          · rw [if_pos hd30]
            have hd_le30:d ≤ 30 := Nat.le_of_ble_eq_true hd30
            have hacc_nil:acc = [] := hd_or.resolve_left (by omega)
            intro _
            refine ⟨rfl,Or.inr hacc_nil,by dsimp only; rw [Zg]; omega,?_,hacc⟩
            intro m hm1 hm2; dsimp only at hm1 hm2; rw [Zg] at hm2
            have hmd:m = d := by omega
            subst hmd; exact hnext
          · rw [if_neg hd30]
            have hd_gt30:¬ d ≤ 30 := fun h => hd30 (Nat.ble_eq.mpr h)
            intro _
            refine ⟨rfl,Or.inl (by dsimp only; rw [Zg]; omega),by dsimp only; rw [Zg]; omega,?_,?_⟩
            · intro m hm1 hm2; dsimp only at hm1 hm2; rw [Zg] at hm2
              have hmd:m = d := by omega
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

theorem zfM64 (filterP ZJ:ℕ) :
    ∀ k d st, 0 < d → d + 2^k ≤ 11841 →
    Ik64 filterP d st →
    Ik64 filterP (d + 2^k) (Fm (zba64 filterP ZJ) k st) := by
  intro k
  induction k with
  | zero => intro d st hd hle hinv; simpa [Fm] using zug64 filterP ZJ d hd (by omega) st hinv
  | succ k ih =>
    intro d st hd hle hinv
    dsimp only [Fm]
    have h2k := Nat.two_pow_pos k
    have h1 := ih d st hd (by rw [pow_succ'] at hle; omega) hinv
    have h2 := ih (d+2^k) (Fm (zba64 filterP ZJ) k st) (by omega) (by rw [pow_succ'] at hle; omega) h1
    simpa only [pow_succ',Nat.two_mul,Nat.add_assoc] using h2

theorem znL64 (filterP ZJ targetD:ℕ) (st:KN) (hinv:Ik64 filterP targetD st) :
    let res := zdk ZJ st
    res.1 = true →
    ∀ pc ∈ res.2, ∀ m, pc.dLo ≤ m → m < pc.dHi → VQ (YS filterP m) = pc.st := by
  intro res hok pc hpc m hm1 hm2
  dsimp only [res] at hok hpc
  unfold zdk at hok hpc
  cases hst_ok:st.ok
  · rw [hst_ok,Bool.not_false,if_pos rfl] at hok; exact absurd hok Bool.false_ne_true
  · rw [hst_ok,Bool.not_true,if_neg Bool.false_ne_true] at hpc
    obtain ⟨_,_,_,hcur,hacc⟩ := hinv hst_ok
    simp only [List.mem_reverse,List.mem_cons] at hpc
    rcases hpc with rfl | hmem
    · exact hcur m hm1 hm2
    · exact hacc pc hmem m hm1 hm2

theorem zmq64 (filterP ZJ logsW lensW:ℕ) :
    let res := zgu64 filterP ZJ logsW lensW
    res.1 = true →
    ∀ pc ∈ res.2, ∀ m, pc.dLo ≤ m → m < pc.dHi → VQ (YS filterP m) = pc.st := by
  have h0:Ik64 filterP 1 ⟨true,1,logsW,lensW,zfL,0,[]⟩ := by
    intro _; refine ⟨rfl,Or.inr rfl,le_rfl,?_,fun _ h => by cases h⟩
    intro m _ hm; dsimp only at hm; have:m = 0 := by omega
    subst this; simp [VQ,YS,zfL,VJ,FQ,EF,Jh,B6f45.Boxes.sum]
  have h1 := zfM64 filterP ZJ 13 1 _ (by decide +kernel) (by decide +kernel) h0
  have h2 := zfM64 filterP ZJ 9 _ _ (by decide +kernel) (by decide +kernel) h1
  have h3 := zfM64 filterP ZJ 8 _ _ (by decide +kernel) (by decide +kernel) h2
  have h4 := zfM64 filterP ZJ 7 _ _ (by decide +kernel) (by decide +kernel) h3
  have h5 := zfM64 filterP ZJ 6 _ _ (by decide +kernel) (by decide +kernel) h4
  have h6 := zfM64 filterP ZJ 4 _ _ (by decide +kernel) (by decide +kernel) h5
  have h7 := zfM64 filterP ZJ 3 _ _ (by decide +kernel) (by decide +kernel) h6
  exact znL64 filterP ZJ _ _ h7

noncomputable def zdJ64 (divp:Bool) (xW xlHiW j1W:ℕ) (pc:Il):Bool × ℕ × ℕ :=
  let L := pc.len
  if Nat.beq L 0 then (false,0,0)
  else
    let xFirst := Nat.land xW (Nat.sub (Nat.shiftLeft 1 96) 1)
    let xLast := Nat.shiftRight xW (Nat.mul 96 (Nat.sub L 1))
    let okX := Nat.ble (Nat.mul pc.dLo B) xFirst && Nat.ble (Nat.add xLast 1) (Nat.mul pc.dHi B)
    let blo := Ky pc.st
    let bhi := Kx pc.st
    if !divp then
      let okS := decide (0 ≤ pc.st.il ∧ 0 ≤ pc.st.iu ∧ pc.st.iu ≤ F ∧
        blo ≤ (QJ:ℤ) ∧ ((QJ:ℤ) - blo).toNat < 2^68)
      if !(okX && okS) then (false,0,0)
      else
        zb (zm 128 L) fun Fk =>
        zb (Nat.mul Fk (Nat.sub (Nat.shiftLeft 1 68) 1)) fun zch =>
        zb (Nat.add (Nat.land (Nat.shiftRight (Nat.add (Nat.mul xlHiW pc.st.iu.toNat)
          (Nat.mul Fk (Nat.sub F 1))) 44) zch)
          (Nat.mul Fk ((QJ:ℤ) - blo).toNat)) fun gHi =>
        zb (Nat.mul j1W pc.st.nz) fun nzJ =>
        (true,gHi,nzJ)
    else
      let okS := decide (pc.st.il ≤ 0 ∧ pc.st.iu ≤ 0 ∧ (-pc.st.il) ≤ F ∧
        -(Vc:ℤ) ≤ bhi ∧ (bhi + (Vc:ℤ)).toNat < 2^64)
      if !(okX && okS) then (false,0,0)
      else
        zb (zm 128 L) fun Fk =>
        zb (Nat.mul Fk (Nat.sub (Nat.shiftLeft 1 68) 1)) fun zch =>
        zb (Nat.add (Nat.land (Nat.shiftRight (Nat.add (Nat.mul xlHiW (-pc.st.il).toNat)
          (Nat.mul Fk (Nat.sub F 1))) 44) zch)
          (Nat.mul Fk (bhi + (Vc:ℤ)).toNat)) fun dHi =>
        zb (Nat.mul j1W pc.st.nz) fun nzJ =>
        (true,dHi,nzJ)

noncomputable def JL64 (divp:Bool):ℕ → List Il → ℕ → ℕ → ℕ → Bool × ℕ × ℕ
  | _,[],_,_,_ => (true,0,0)
  | _,[pc],xW,xlHiW,j1W => zdJ64 divp xW xlHiW j1W pc
  | 0,_,_,_,_ => (false,0,0)
  | fuel+1,ps,xW,xlHiW,j1W =>
    let half := Nat.div ps.length 2
    let leftPs := ps.take half
    let rightPs := ps.drop half
    zb (VF leftPs) fun nL =>
    zb (Nat.mul 96 nL) fun s96 =>
    zb (Nat.mul 128 nL) fun s128 =>
    zb (Nat.shiftRight xW s96) fun xR =>
    zb (Nat.sub xW (Nat.shiftLeft xR s96)) fun xL =>
    zb (Nat.shiftRight xlHiW s128) fun hR =>
    zb (Nat.sub xlHiW (Nat.shiftLeft hR s128)) fun hL =>
    zb (Nat.shiftRight j1W s96) fun jR =>
    zb (Nat.sub j1W (Nat.shiftLeft jR s96)) fun jL =>
    match JL64 divp fuel leftPs xL hL jL with
    | (okL,gHiL,nzL) =>
      match JL64 divp fuel rightPs xR hR jR with
      | (okR,gHiR,nzR) =>
        (okL && okR,
         Nat.add gHiL (Nat.shiftLeft gHiR s128),
         Nat.add nzL (Nat.shiftLeft nzR s96))

noncomputable def zfO64 (filterP fuel:ℕ) (bp:Bool × List Il) (xW xlHiW j1W:ℕ):Bool × ℕ × ℕ :=
  match bp with
  | (okBp,ps) =>
    if !okBp || !Nat.beq (VF ps) zU_64 then (false,0,0)
    else
      match JL64 (filterP != 0) fuel ps xW xlHiW j1W with
      | (okEv,gHi,nzJ) =>
        if !okEv then (false,0,0)
        else (true,VS 18 128 96 gHi,nzJ)

noncomputable def IL64 (filterP ZJ fuel logsW lensW xW xlHiW j1W:ℕ):Bool × ℕ × ℕ :=
  zfO64 filterP fuel (zgu64 filterP ZJ logsW lensW) xW xlHiW j1W

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def zbD_64:{r:Bool × ℕ × ℕ // r = IL64 0 14 12 zl5_64 znC_64 Kw64.val UP64.val K8_64.val} := by
  refine ⟨?v,?h⟩; case h => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def zbp_37:{r:Bool × ℕ × ℕ // r = IL64 37 20 7 (FC64 37) (FB64 37) Kw64.val UP64.val K8_64.val} := by
  refine ⟨?v,?h⟩; case h => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def zbp_41:{r:Bool × ℕ × ℕ // r = IL64 41 20 7 (FC64 41) (FB64 41) Kw64.val UP64.val K8_64.val} := by
  refine ⟨?v,?h⟩; case h => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def zbp_43:{r:Bool × ℕ × ℕ // r = IL64 43 20 7 (FC64 43) (FB64 43) Kw64.val UP64.val K8_64.val} := by
  refine ⟨?v,?h⟩; case h => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def zbp_47:{r:Bool × ℕ × ℕ // r = IL64 47 20 7 (FC64 47) (FB64 47) Kw64.val UP64.val K8_64.val} := by
  refine ⟨?v,?h⟩; case h => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def zbp_53:{r:Bool × ℕ × ℕ // r = IL64 53 20 6 (FC64 53) (FB64 53) Kw64.val UP64.val K8_64.val} := by
  refine ⟨?v,?h⟩; case h => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def zbp_59:{r:Bool × ℕ × ℕ // r = IL64 59 20 6 (FC64 59) (FB64 59) Kw64.val UP64.val K8_64.val} := by
  refine ⟨?v,?h⟩; case h => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def zbp_61:{r:Bool × ℕ × ℕ // r = IL64 61 20 6 (FC64 61) (FB64 61) Kw64.val UP64.val K8_64.val} := by
  refine ⟨?v,?h⟩; case h => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def zbp_67:{r:Bool × ℕ × ℕ // r = IL64 67 20 6 (FC64 67) (FB64 67) Kw64.val UP64.val K8_64.val} := by
  refine ⟨?v,?h⟩; case h => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def zbp_71:{r:Bool × ℕ × ℕ // r = IL64 71 20 6 (FC64 71) (FB64 71) Kw64.val UP64.val K8_64.val} := by
  refine ⟨?v,?h⟩; case h => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def zbp_73:{r:Bool × ℕ × ℕ // r = IL64 73 20 6 (FC64 73) (FB64 73) Kw64.val UP64.val K8_64.val} := by
  refine ⟨?v,?h⟩; case h => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def zbp_79:{r:Bool × ℕ × ℕ // r = IL64 79 20 6 (FC64 79) (FB64 79) Kw64.val UP64.val K8_64.val} := by
  refine ⟨?v,?h⟩; case h => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def zbp_83:{r:Bool × ℕ × ℕ // r = IL64 83 20 6 (FC64 83) (FB64 83) Kw64.val UP64.val K8_64.val} := by
  refine ⟨?v,?h⟩; case h => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def zbp_89:{r:Bool × ℕ × ℕ // r = IL64 89 20 6 (FC64 89) (FB64 89) Kw64.val UP64.val K8_64.val} := by
  refine ⟨?v,?h⟩; case h => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def zbp_97:{r:Bool × ℕ × ℕ // r = IL64 97 20 5 (FC64 97) (FB64 97) Kw64.val UP64.val K8_64.val} := by
  refine ⟨?v,?h⟩; case h => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def zbp_101:{r:Bool × ℕ × ℕ // r = IL64 101 20 5 (FC64 101) (FB64 101) Kw64.val UP64.val K8_64.val} := by
  refine ⟨?v,?h⟩; case h => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def zbp_103:{r:Bool × ℕ × ℕ // r = IL64 103 20 5 (FC64 103) (FB64 103) Kw64.val UP64.val K8_64.val} := by
  refine ⟨?v,?h⟩; case h => reduce; rfl
theorem zox64 : zbD_64.val.1 = true := by decide +kernel
theorem zmp_37 : zbp_37.val.1 = true := by decide +kernel
theorem zmp_41 : zbp_41.val.1 = true := by decide +kernel
theorem zmp_43 : zbp_43.val.1 = true := by decide +kernel
theorem zmp_47 : zbp_47.val.1 = true := by decide +kernel
theorem zmp_53 : zbp_53.val.1 = true := by decide +kernel
theorem zmp_59 : zbp_59.val.1 = true := by decide +kernel
theorem zmp_61 : zbp_61.val.1 = true := by decide +kernel
theorem zmp_67 : zbp_67.val.1 = true := by decide +kernel
theorem zmp_71 : zbp_71.val.1 = true := by decide +kernel
theorem zmp_73 : zbp_73.val.1 = true := by decide +kernel
theorem zmp_79 : zbp_79.val.1 = true := by decide +kernel
theorem zmp_83 : zbp_83.val.1 = true := by decide +kernel
theorem zmp_89 : zbp_89.val.1 = true := by decide +kernel
theorem zmp_97 : zbp_97.val.1 = true := by decide +kernel
theorem zmp_101 : zbp_101.val.1 = true := by decide +kernel
theorem zmp_103 : zbp_103.val.1 = true := by decide +kernel

theorem za9_64 {w nL nR:ℕ} (hw:0 < w) (f:ℕ → ℕ) (hf:∀ i < nL+nR, f i < 2^w) :
    let W := word (2^w) (nL+nR) f
    let s := w*nL
    W >>> s = word (2^w) nR (fun j => f (nL+j)) ∧
    W - ((W >>> s) <<< s) = word (2^w) nL f := by
  intro W s
  have hsp:W = word (2^w) nL f + (2^w)^nL * word (2^w) nR (fun j => f (nL+j)) := Words.split (2^w) nL nR f
  have hlo := QD (2^w) nL f (Nat.two_pow_pos w) (fun i hi => hf i (by omega))
  have VD:2^s = (2^w)^nL := by dsimp [s]; rw [pow_mul]
  have hr:W >>> s = word (2^w) nR (fun j => f (nL+j)) := by
    rw [Nat.shiftRight_eq_div_pow,VD,hsp,Nat.add_mul_div_left _ _ (Nat.pow_pos (Nat.two_pow_pos w)),
      Nat.div_eq_of_lt hlo,Nat.zero_add]
  refine ⟨hr,?_⟩
  rw [hr,Nat.shiftLeft_eq,VD,hsp,Nat.mul_comm _ ((2^w)^nL),Nat.add_sub_cancel]

theorem zi5_64 {filterP off:ℕ} {pc:Il}
    (hoff:off + pc.len ≤ zU_64)
    (hspec:∀ m, pc.dLo ≤ m → m < pc.dHi → VQ (YS filterP m) = pc.st)
    (hok:(zdJ64 (filterP != 0)
      (word (2^96) pc.len (fun k => B6f45.Tiles.edge (J0_64 + 2*(off+k))))
      (word (2^128) pc.len (fun k => Qu64 (off+k)))
      (word (2^96) pc.len (fun k => J0_64 + 2*(off+k) + 1)) pc).1 = true) :
    let res := zdJ64 (filterP != 0)
      (word (2^96) pc.len (fun k => B6f45.Tiles.edge (J0_64 + 2*(off+k))))
      (word (2^128) pc.len (fun k => Qu64 (off+k)))
      (word (2^96) pc.len (fun k => J0_64 + 2*(off+k) + 1)) pc
    ∃ (fHi fNz:ℕ → ℕ),
      res.2.1 = word (2^128) pc.len fHi ∧
      res.2.2 = word (2^96) pc.len fNz ∧
      (∀ k < pc.len, fHi k < 2^69 ∧ fNz k < 2^37) ∧
      (∀ k < pc.len,
        let i := off+k; let j := J0_64 + 2*i; let x := B6f45.Tiles.edge j; let D := YS filterP (x/B)
        fNz k = Jh D * (j+1) ∧
        (if filterP = 0 then
          (420*(R:ℝ)*zO/zh) * ∑ d ∈ D,(μ d:ℝ)*Y1 B x d ≤ (fHi k:ℝ) - QJ
        else
          -(420*(R:ℝ)*zO/zh) * ∑ d ∈ D,(μ d:ℝ)*Y1 B x d ≤ (fHi k:ℝ) - Vc)) := by
  intro res; dsimp only [res]; unfold zdJ64 at hok ⊢; dsimp only at hok ⊢
  by_cases hL0:pc.len = 0
  · have hbt:Nat.beq pc.len 0 = true := by rw [hL0]; rfl
    rw [hbt,if_pos rfl] at hok; exact absurd hok Bool.false_ne_true
  have zaL:0 < pc.len := Nat.pos_of_ne_zero hL0
  have hbfL:Nat.beq pc.len 0 = false := Bool.eq_false_iff.mpr (fun h => hL0 (Nat.eq_of_beq_eq_true h))
  rw [hbfL,if_neg Bool.false_ne_true] at hok ⊢
  have hxfit:∀ k < pc.len, B6f45.Tiles.edge (J0_64 + 2*(off+k)) < 2^96 := fun k hk =>
    (Ub64 (by omega)).trans (Nat.pow_lt_pow_right (by decide) (by decide))
  have hxFirst:(word (2^96) pc.len (fun k => B6f45.Tiles.edge (J0_64 + 2*(off+k))) &&& ((1 <<< 96) - 1)) =
      B6f45.Tiles.edge (J0_64 + 2*off) := by
    rw [Nat.one_shiftLeft,Nat.and_two_pow_sub_one_eq_mod]
    have h1 := Kp 96 pc.len (fun k => B6f45.Tiles.edge (J0_64 + 2*(off+k))) hxfit zaL
    simpa [ZT] using h1
  have hxLast:(word (2^96) pc.len (fun k => B6f45.Tiles.edge (J0_64 + 2*(off+k))) >>> (96*(pc.len - 1))) =
      B6f45.Tiles.edge (J0_64 + 2*(off + (pc.len - 1))) := by
    have hlt:pc.len - 1 < pc.len := by omega
    have h1 := Kp 96 pc.len (fun k => B6f45.Tiles.edge (J0_64 + 2*(off+k))) hxfit hlt
    have hwhole := QD (2^96) pc.len (fun k => B6f45.Tiles.edge (J0_64 + 2*(off+k))) (Nat.two_pow_pos 96) hxfit
    have hdiv_lt:word (2^96) pc.len (fun k => B6f45.Tiles.edge (J0_64 + 2*(off+k))) / (2^96)^(pc.len - 1) < 2^96 := by
      apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (Nat.two_pow_pos 96))).mpr
      rwa [← pow_succ',show (pc.len - 1)+1 = pc.len by omega]
    rw [Nat.shiftRight_eq_div_pow,pow_mul,← Nat.mod_eq_of_lt hdiv_lt]
    simpa [ZT,Nat.shiftRight_eq_div_pow,pow_mul] using h1
  have hedge_mono:∀ j1 j2, j1 ≤ j2 → j2 ≤ 1378559 → B6f45.Tiles.edge j1 ≤ B6f45.Tiles.edge j2 := fun j1 j2 h12 h2 => by
    have hpos2:0 < B6f45.Tiles.edge j2 := by
      by_contra! hz; have h0:B6f45.Tiles.edge j2 = 0 := by omega
      have h1 := (TilesChecked.cutoff h2 (by decide:0 < 1)).mp (by omega:B6f45.Tiles.edge j2 ≤ 1)
      have hlb:B6f45.Edges.YP 1 = 0 := by
        have h := B6f45.Edges.IT (n:=1) (by decide); simp at h
        exact Nat.eq_zero_of_le_zero (by exact_mod_cast (by linarith only [h.1]:(B6f45.Edges.YP 1:ℝ) ≤ 0))
      have:j2 = 0 := by omega
      subst this; exact absurd h0 (by rw [← edgeFast_eq]; decide +kernel)
    exact (TilesChecked.cutoff (by omega) hpos2).mpr (h12.trans ((TilesChecked.cutoff h2 hpos2).mp le_rfl))
  have hlog_tight:∀ k < pc.len,
      let j := J0_64 + 2*(off+k)
      (j:ℝ)/R ≤ Real.log (B6f45.Tiles.edge j:ℝ) ∧ Real.log (B6f45.Tiles.edge j:ℝ) ≤ (j:ℝ)/R + 1/((R:ℝ)*S2) := fun k hk => by
    have hge:3900000000 ≤ B6f45.Tiles.edge (J0_64 + 2*(off+k)) :=
      (by decide +kernel:3900000000 ≤ B6f45.Tiles.edge J0_64).trans (hedge_mono J0_64 _ (by omega) (by dsimp only [J0_64,zU_64] at *; omega))
    have ht := edge_log_tight_39e8 (by dsimp only [J0_64,zU_64] at *; omega) hge
    have hc:(1:ℝ)/3221225472 = 1/((R:ℝ)*S2) := by norm_num [R,S2]
    exact ⟨ht.1, by rw [← hc]; exact ht.2⟩
  have hxl_fit:∀ k < pc.len, Qu64 (off+k) < 2^68 := fun k hk => by
    have he41:B6f45.Tiles.edge (J0_64 + 2*(off+k)) ≤ 1516000000000 :=
      (hedge_mono _ 1378559 (by dsimp only [J0_64,zU_64] at *; omega) le_rfl).trans (by decide +kernel)
    have hjR':J0_64 + 2*(off+k) - R ≤ 1330000 := by dsimp only [J0_64,zU_64,R] at *; omega
    unfold Qu64
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 80)).mpr
    have h1 := Nat.mul_le_mul_right Jc (Nat.mul_le_mul he41 hjR')
    have h2 := Nat.mul_le_mul_right Jd he41
    have Vs:1516000000000*1330000*Jc + 1516000000000*Jd + (2^80 - 1) < 2^68*2^80 := by decide +kernel
    exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add h1 h2) _) Vs
  have hj1_fit:∀ k < pc.len, J0_64 + 2*(off+k) + 1 < 2^22 := fun k hk => by dsimp only [J0_64,zU_64] at *; omega
  by_cases hf0:filterP = 0
  · subst hf0
    simp only [bne_self_eq_false,Bool.not_false,↓reduceIte] at hok ⊢
    by_cases hboth:((Nat.ble (Nat.mul pc.dLo B) (Nat.land (word (2^96) pc.len (fun k => B6f45.Tiles.edge (J0_64+2*(off+k)))) (Nat.sub (Nat.shiftLeft 1 96) 1)) &&
        Nat.ble (Nat.add (Nat.shiftRight (word (2^96) pc.len (fun k => B6f45.Tiles.edge (J0_64+2*(off+k)))) (Nat.mul 96 (Nat.sub pc.len 1))) 1) (Nat.mul pc.dHi B)) &&
        decide (0 ≤ pc.st.il ∧ 0 ≤ pc.st.iu ∧ pc.st.iu ≤ F ∧
          Ky pc.st ≤ (QJ:ℤ) ∧ ((QJ:ℤ) - Ky pc.st).toNat < 2^68)) = true
    · rw [hboth,Bool.not_true,if_neg Bool.false_ne_true]
      simp only [bindN_eq]
      obtain ⟨hokX,hokS⟩ := Bool.and_eq_true_iff.mp hboth
      obtain ⟨hx1,hx2⟩ := Bool.and_eq_true_iff.mp hokX
      have hfirst:pc.dLo*B ≤ B6f45.Tiles.edge (J0_64 + 2*off) := by
        have hle := Nat.le_of_ble_eq_true hx1; simp only [Zh,ZN,ZP,Qy] at hle; rwa [hxFirst] at hle
      have hlast:B6f45.Tiles.edge (J0_64 + 2*(off + (pc.len - 1))) < pc.dHi*B := by
        have hle := Nat.le_of_ble_eq_true hx2; simp only [Zg,ZN,Zh,Qv] at hle; rw [hxLast] at hle; omega
      obtain ⟨hil0,hiu0,hiuF,hblo_le,hblo68⟩ := of_decide_eq_true hokS
      have hst_at:∀ k < pc.len, VQ (YS 0 (B6f45.Tiles.edge (J0_64 + 2*(off+k))/B)) = pc.st := fun k hk => by
        have hlo_k := hfirst.trans (hedge_mono (J0_64 + 2*off) (J0_64 + 2*(off+k)) (by omega) (by dsimp only [J0_64,zU_64] at *; omega))
        have hhi_k := lt_of_le_of_lt (hedge_mono (J0_64 + 2*(off+k)) (J0_64 + 2*(off + (pc.len - 1))) (by omega) (by dsimp only [J0_64,zU_64] at *; omega)) hlast
        exact hspec _ ((Nat.le_div_iff_mul_le (by decide)).mpr hlo_k) ((Nat.div_lt_iff_lt_mul (by decide)).mpr hhi_k)
      have hnz_cap:pc.st.nz ≤ 11841 := by
        have h0 := hst_at 0 zaL; rw [← h0]; unfold VQ Jh YS
        have Qm:((Icc 1 (B6f45.Tiles.edge (J0_64+2*(off+0))/B)).filter (fun d => d.Coprime zh)).filter (fun d => μ d ≠ 0) ⊆ Icc 1 11841 := by
          intro d hd
          have hmem := (mem_filter.mp (mem_filter.mp hd).1).1
          exact mem_Icc.mpr ⟨(mem_Icc.mp hmem).1, by
            have := (mem_Icc.mp hmem).2
            have he_exact := hedge_mono (J0_64 + 2*(off+0)) 1378559 (by dsimp only [J0_64,zU_64] at *; omega) le_rfl
            have he_ex2:B6f45.Tiles.edge 1378559 / B ≤ 11841 := by decide +kernel
            exact this.trans ((Nat.div_le_div_right he_exact).trans he_ex2)⟩
        exact (Finset.card_le_card Qm).trans (by simp)
      let fHi:ℕ → ℕ := fun k => (Qu64 (off+k)*pc.st.iu.toNat + (F - 1))/F + ((QJ:ℤ) - Ky pc.st).toNat
      let fNz:ℕ → ℕ := fun k => (J0_64 + 2*(off+k) + 1)*pc.st.nz
      refine ⟨fHi,fNz,?_,?_,?_,?_⟩
      · simp only [Zg,ZN,Zh,ZP,Qv,Qy]
        have hiu_nat:pc.st.iu.toNat ≤ F := by omega
        have hfit2:∀ k < pc.len, Qu64 (off+k)*pc.st.iu.toNat + (F - 1) < 2^128 := fun k hk => by
          have h1 := hxl_fit k hk
          have h2:pc.st.iu.toNat < 2^45 := by dsimp only [F] at *; omega
          exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_lt_mul'' h1 h2).le _) (by decide +kernel)
        rw [QG 128 pc.len (by decide),Nat.one_shiftLeft,ZQ,ZQ,ZQ,ZQ,Z2,
          show word (2^128) pc.len (fun k => Qu64 (off+k)*pc.st.iu.toNat + 1*(F - 1)) =
            word (2^128) pc.len (fun k => Qu64 (off+k)*pc.st.iu.toNat + (F - 1)) by simp,
          show word (2^128) pc.len (fun _ => 1*(2^68 - 1)) = word (2^128) pc.len (fun _ => 2^68 - 1) by simp,
          VT (by decide:0 < 128) (by decide:68+44 ≤ 128) _ hfit2,Z2]
        apply sum_congr rfl; intro k hk
        dsimp only
        have hlt68:(Qu64 (off+k)*pc.st.iu.toNat + (F - 1))/2^44 < 2^68 := by
          apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 44)).mpr
          have h1 := hxl_fit k (mem_range.mp hk)
          have h2:(Qu64 (off+k)+1)*F ≤ 2^68*F := Nat.mul_le_mul_right F h1
          have h3:Qu64 (off+k)*pc.st.iu.toNat ≤ Qu64 (off+k)*F := Nat.mul_le_mul_left _ hiu_nat
          have hF1:F - 1 < F := Nat.sub_lt (by decide +kernel) (by decide)
          rw [Nat.add_mul,Nat.one_mul] at h2
          change _ < 2^68*F
          exact (Nat.add_lt_add_of_le_of_lt h3 hF1).trans_le h2
        have Ef:(2^44:ℕ) = F := by decide +kernel
        rw [Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt hlt68]
        simp only [fHi,Ef,one_mul]
      · rw [Zh,ZQ]
      · intro k hk
        have h2 := hxl_fit k hk
        have hiu_nat:pc.st.iu.toNat ≤ F := by omega
        have zbE:2^68 + 2^68 = 2^69 := by rw [← Nat.two_mul,← pow_succ']
        have hfHi:fHi k < 2^69 := by
          have hd:(Qu64 (off+k)*pc.st.iu.toNat + (F - 1))/F < 2^68 := by
            apply (Nat.div_lt_iff_lt_mul (by decide +kernel)).mpr
            have h2a:(Qu64 (off+k)+1)*F ≤ 2^68*F := Nat.mul_le_mul_right F h2
            have h3a:Qu64 (off+k)*pc.st.iu.toNat ≤ Qu64 (off+k)*F := Nat.mul_le_mul_left _ hiu_nat
            have hF1:F - 1 < F := Nat.sub_lt (by decide +kernel) (by decide)
            rw [Nat.add_mul,Nat.one_mul] at h2a
            exact (Nat.add_lt_add_of_le_of_lt h3a hF1).trans_le h2a
          exact (Nat.add_lt_add hd hblo68).trans_le zbE.le
        have hfNz:fNz k < 2^37 := by
          have := hj1_fit k hk; dsimp [fNz]
          exact (Nat.mul_le_mul (by omega:_ ≤ 2^22) hnz_cap).trans_lt (by decide +kernel)
        exact ⟨hfHi,hfNz⟩
      · intro k hk
        have hst := hst_at k hk
        have ze5:∀ d ∈ YS 0 (B6f45.Tiles.edge (J0_64+2*(off+k))/B), 0 < d := fun d hd => by
          unfold YS at hd; simp at hd; exact hd.1.1
        have hfb := (znH (YS 0 (B6f45.Tiles.edge (J0_64+2*(off+k))/B))
          ze5 (by dsimp only [J0_64,R]; omega) (by rw [show (VJ _).lo = (VQ _).il from rfl,hst]; exact hil0)
          (hlog_tight k hk) (by simp:0 * zh ≤ _) (zlY64 (off+k))).2
        have hnz_eq:Jh (YS 0 (B6f45.Tiles.edge (J0_64+2*(off+k))/B)) = pc.st.nz := congrArg KO.nz hst
        have hiu_eq:(VJ (YS 0 (B6f45.Tiles.edge (J0_64+2*(off+k))/B))).hi = pc.st.iu := congrArg KO.iu hst
        have hblo_eq:Blo (YS 0 (B6f45.Tiles.edge (J0_64+2*(off+k))/B)) = Ky pc.st := by rw [← zgo,hst]
        refine ⟨by dsimp [fNz]; rw [hnz_eq,Nat.mul_comm],?_⟩
        dsimp only [fHi]
        have hnn:0 ≤ (QJ:ℤ) - Ky pc.st := Int.sub_nonneg.mpr hblo_le
        have Iz:(((QJ:ℤ) - Ky pc.st).toNat:ℝ) = (QJ:ℝ) - (Ky pc.st:ℝ) := by
          rw [← Int.cast_natCast,Int.toNat_of_nonneg hnn,Int.cast_sub,Int.cast_natCast]
        rw [Nat.cast_add,Iz]
        rw [hiu_eq,hblo_eq] at hfb
        linarith only [hfb]
    · have hbf := Bool.eq_false_iff.mpr hboth
      rw [hbf,Bool.not_false,if_pos rfl] at hok; exact absurd hok Bool.false_ne_true
  · have hbne:(filterP != 0) = true := by simp [hf0]
    rw [hbne,Bool.not_true,if_neg Bool.false_ne_true] at hok ⊢
    by_cases hboth:((Nat.ble (Nat.mul pc.dLo B) (Nat.land (word (2^96) pc.len (fun k => B6f45.Tiles.edge (J0_64+2*(off+k)))) (Nat.sub (Nat.shiftLeft 1 96) 1)) &&
        Nat.ble (Nat.add (Nat.shiftRight (word (2^96) pc.len (fun k => B6f45.Tiles.edge (J0_64+2*(off+k)))) (Nat.mul 96 (Nat.sub pc.len 1))) 1) (Nat.mul pc.dHi B)) &&
        decide (pc.st.il ≤ 0 ∧ pc.st.iu ≤ 0 ∧ (-pc.st.il) ≤ F ∧
          -(Vc:ℤ) ≤ Kx pc.st ∧ (Kx pc.st + (Vc:ℤ)).toNat < 2^64)) = true
    · rw [hboth,Bool.not_true,if_neg Bool.false_ne_true]
      simp only [bindN_eq]
      obtain ⟨hokX,hokS⟩ := Bool.and_eq_true_iff.mp hboth
      obtain ⟨hx1,hx2⟩ := Bool.and_eq_true_iff.mp hokX
      have hfirst:pc.dLo*B ≤ B6f45.Tiles.edge (J0_64 + 2*off) := by
        have hle := Nat.le_of_ble_eq_true hx1; simp only [Zh,ZN,ZP,Qy] at hle; rwa [hxFirst] at hle
      have hlast:B6f45.Tiles.edge (J0_64 + 2*(off + (pc.len - 1))) < pc.dHi*B := by
        have hle := Nat.le_of_ble_eq_true hx2; simp only [Zg,ZN,Zh,Qv] at hle; rw [hxLast] at hle; omega
      obtain ⟨hil0,hiu0,hailF,hbhi_ge,hbhi64⟩ := of_decide_eq_true hokS
      have hst_at:∀ k < pc.len, VQ (YS filterP (B6f45.Tiles.edge (J0_64 + 2*(off+k))/B)) = pc.st := fun k hk => by
        have hlo_k := hfirst.trans (hedge_mono (J0_64 + 2*off) (J0_64 + 2*(off+k)) (by omega) (by dsimp only [J0_64,zU_64] at *; omega))
        have hhi_k := lt_of_le_of_lt (hedge_mono (J0_64 + 2*(off+k)) (J0_64 + 2*(off + (pc.len - 1))) (by omega) (by dsimp only [J0_64,zU_64] at *; omega)) hlast
        exact hspec _ ((Nat.le_div_iff_mul_le (by decide)).mpr hlo_k) ((Nat.div_lt_iff_lt_mul (by decide)).mpr hhi_k)
      have hnz_cap:pc.st.nz ≤ 11841 := by
        have h0 := hst_at 0 zaL; rw [← h0]; unfold VQ Jh YS; rw [if_neg hf0]
        have Qm:((Icc 1 (B6f45.Tiles.edge (J0_64+2*(off+0))/B)).filter (fun d => d.Coprime zh ∧ filterP ∣ d)).filter (fun d => μ d ≠ 0) ⊆ Icc 1 11841 := by
          intro d hd
          have hmem := (mem_filter.mp (mem_filter.mp hd).1).1
          exact mem_Icc.mpr ⟨(mem_Icc.mp hmem).1, by
            have := (mem_Icc.mp hmem).2
            have he_exact := hedge_mono (J0_64 + 2*(off+0)) 1378559 (by dsimp only [J0_64,zU_64] at *; omega) le_rfl
            have he_ex2:B6f45.Tiles.edge 1378559 / B ≤ 11841 := by decide +kernel
            exact this.trans ((Nat.div_le_div_right he_exact).trans he_ex2)⟩
        exact (Finset.card_le_card Qm).trans (by simp)
      have hail_nat:(-pc.st.il).toNat ≤ F := by omega
      let fHi:ℕ → ℕ := fun k => (Qu64 (off+k)*(-pc.st.il).toNat + (F - 1))/F + (Kx pc.st + (Vc:ℤ)).toNat
      let fNz:ℕ → ℕ := fun k => (J0_64 + 2*(off+k) + 1)*pc.st.nz
      refine ⟨fHi,fNz,?_,?_,?_,?_⟩
      · simp only [Zg,ZN,Zh,ZP,Qv,Qy]
        have hfit2:∀ k < pc.len, Qu64 (off+k)*(-pc.st.il).toNat + (F - 1) < 2^128 := fun k hk => by
          have h1 := hxl_fit k hk
          have h2:(-pc.st.il).toNat < 2^45 := by dsimp only [F] at *; omega
          exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_lt_mul'' h1 h2).le _) (by decide +kernel)
        rw [QG 128 pc.len (by decide),Nat.one_shiftLeft,ZQ,ZQ,ZQ,ZQ,Z2,
          show word (2^128) pc.len (fun k => Qu64 (off+k)*(-pc.st.il).toNat + 1*(F - 1)) =
            word (2^128) pc.len (fun k => Qu64 (off+k)*(-pc.st.il).toNat + (F - 1)) by simp,
          show word (2^128) pc.len (fun _ => 1*(2^68 - 1)) = word (2^128) pc.len (fun _ => 2^68 - 1) by simp,
          VT (by decide:0 < 128) (by decide:68+44 ≤ 128) _ hfit2,Z2]
        apply sum_congr rfl; intro k hk
        dsimp only
        have hlt68:(Qu64 (off+k)*(-pc.st.il).toNat + (F - 1))/2^44 < 2^68 := by
          apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 44)).mpr
          have h1 := hxl_fit k (mem_range.mp hk)
          have h2:(Qu64 (off+k)+1)*F ≤ 2^68*F := Nat.mul_le_mul_right F h1
          have h3:Qu64 (off+k)*(-pc.st.il).toNat ≤ Qu64 (off+k)*F := Nat.mul_le_mul_left _ hail_nat
          have hF1:F - 1 < F := Nat.sub_lt (by decide +kernel) (by decide)
          rw [Nat.add_mul,Nat.one_mul] at h2
          change _ < 2^68*F
          exact (Nat.add_lt_add_of_le_of_lt h3 hF1).trans_le h2
        have Ef:(2^44:ℕ) = F := by decide +kernel
        rw [Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt hlt68]
        simp only [fHi,Ef,one_mul]
      · rw [Zh,ZQ]
      · intro k hk
        have h2 := hxl_fit k hk
        have zbE:2^68 + 2^68 = 2^69 := by rw [← Nat.two_mul,← pow_succ']
        have ziD:2^64 < 2^68 := Nat.pow_lt_pow_right (by decide) (by decide)
        have hfHi:fHi k < 2^69 := by
          have hd:(Qu64 (off+k)*(-pc.st.il).toNat + (F - 1))/F < 2^68 := by
            apply (Nat.div_lt_iff_lt_mul (by decide +kernel)).mpr
            have h2a:(Qu64 (off+k)+1)*F ≤ 2^68*F := Nat.mul_le_mul_right F h2
            have h3a:Qu64 (off+k)*(-pc.st.il).toNat ≤ Qu64 (off+k)*F := Nat.mul_le_mul_left _ hail_nat
            have hF1:F - 1 < F := Nat.sub_lt (by decide +kernel) (by decide)
            rw [Nat.add_mul,Nat.one_mul] at h2a
            exact (Nat.add_lt_add_of_le_of_lt h3a hF1).trans_le h2a
          exact (Nat.add_lt_add hd (hbhi64.trans ziD)).trans_le zbE.le
        have hfNz:fNz k < 2^37 := by
          have := hj1_fit k hk; dsimp [fNz]
          exact (Nat.mul_le_mul (by omega:_ ≤ 2^22) hnz_cap).trans_lt (by decide +kernel)
        exact ⟨hfHi,hfNz⟩
      · intro k hk
        have hst := hst_at k hk
        rw [if_neg hf0]
        have ze5:∀ d ∈ YS filterP (B6f45.Tiles.edge (J0_64+2*(off+k))/B), 0 < d := fun d hd => by
          unfold YS at hd; rw [if_neg hf0] at hd; simp at hd; exact hd.1.1
        have hfb := (znG (YS filterP (B6f45.Tiles.edge (J0_64+2*(off+k))/B))
          ze5 (by dsimp only [J0_64,R]; omega) (by rw [show (VJ _).hi = (VQ _).iu from rfl,hst]; exact hiu0)
          (hlog_tight k hk) (by simp:0 * zh ≤ _) (zlY64 (off+k))).2
        have hnz_eq:Jh (YS filterP (B6f45.Tiles.edge (J0_64+2*(off+k))/B)) = pc.st.nz := congrArg KO.nz hst
        have hil_eq:(VJ (YS filterP (B6f45.Tiles.edge (J0_64+2*(off+k))/B))).lo = pc.st.il := congrArg KO.il hst
        have hbhi_eq:Bhi (YS filterP (B6f45.Tiles.edge (J0_64+2*(off+k))/B)) = Kx pc.st := by rw [← zgn,hst]
        refine ⟨by dsimp [fNz]; rw [hnz_eq,Nat.mul_comm],?_⟩
        dsimp only [fHi]
        have hnn:0 ≤ Kx pc.st + (Vc:ℤ) := by linarith only [hbhi_ge]
        have Iz:((Kx pc.st + (Vc:ℤ)).toNat:ℝ) = (Kx pc.st:ℝ) + (Vc:ℝ) := by
          rw [← Int.cast_natCast,Int.toNat_of_nonneg hnn,Int.cast_add,Int.cast_natCast]
        rw [Nat.cast_add,Iz]
        rw [hil_eq,hbhi_eq] at hfb
        linarith only [hfb]
    · have hbf := Bool.eq_false_iff.mpr hboth
      rw [hbf,Bool.not_false,if_pos rfl] at hok; exact absurd hok Bool.false_ne_true

theorem zuh64 (l1 l2:List Il):VF (l1 ++ l2) = VF l1 + VF l2 := by
  induction l1 with
  | nil => simp [VF]
  | cons a t ih => simp [VF,ih]; omega

theorem znB64 (filterP:ℕ) :
    ∀ fuel ps off,
    off + VF ps ≤ zU_64 →
    (∀ pc ∈ ps, ∀ m, pc.dLo ≤ m → m < pc.dHi → VQ (YS filterP m) = pc.st) →
    let L := VF ps
    let res := JL64 (filterP != 0) fuel ps
      (word (2^96) L (fun k => B6f45.Tiles.edge (J0_64 + 2*(off+k))))
      (word (2^128) L (fun k => Qu64 (off+k)))
      (word (2^96) L (fun k => J0_64 + 2*(off+k) + 1))
    res.1 = true →
    ∃ (fHi fNz:ℕ → ℕ),
      res.2.1 = word (2^128) L fHi ∧
      res.2.2 = word (2^96) L fNz ∧
      (∀ k < L, fHi k < 2^69 ∧ fNz k < 2^37) ∧
      (∀ k < L,
        let i := off+k; let j := J0_64 + 2*i; let x := B6f45.Tiles.edge j; let D := YS filterP (x/B)
        fNz k = Jh D * (j+1) ∧
        (if filterP = 0 then
          (420*(R:ℝ)*zO/zh) * ∑ d ∈ D,(μ d:ℝ)*Y1 B x d ≤ (fHi k:ℝ) - QJ
        else
          -(420*(R:ℝ)*zO/zh) * ∑ d ∈ D,(μ d:ℝ)*Y1 B x d ≤ (fHi k:ℝ) - Vc)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro ps off hoff hspec
    rcases ps with _ | ⟨pc,_ | ⟨b,rest⟩⟩
    · intro L res _; refine ⟨fun _ => 0,fun _ => 0,?_,?_,fun _ h => by simp [L,VF] at h,fun _ h => by simp [L,VF] at h⟩
      all_goals simp [res,L,VF,JL64,word]
    · intro L res hok
      have hL:L = pc.len := by simp [L,VF]
      simpa only [res,JL64,hL] using zi5_64 (by simpa [VF] using hoff) (hspec pc List.mem_cons_self) (by simpa only [res,JL64,hL] using hok)
    · intro L res hok; simp [res,JL64] at hok
  | succ fuel ih =>
    intro ps off hoff hspec
    rcases ps with _ | ⟨pc,_ | ⟨b,rest⟩⟩
    · intro L res _; refine ⟨fun _ => 0,fun _ => 0,?_,?_,fun _ h => by simp [L,VF] at h,fun _ h => by simp [L,VF] at h⟩
      all_goals simp [res,L,VF,JL64,word]
    · intro L res hok
      have hL:L = pc.len := by simp [L,VF]
      simpa only [res,JL64,hL] using zi5_64 (by simpa [VF] using hoff) (hspec pc List.mem_cons_self) (by simpa only [res,JL64,hL] using hok)
    · intro L res hok
      set ps' := pc :: b :: rest
      set half := ps'.length / 2
      set leftPs := ps'.take half
      set rightPs := ps'.drop half
      set nL := VF leftPs
      set nR := VF rightPs
      have ziJ:L = nL + nR := by dsimp [L,nL,nR,leftPs,rightPs]; rw [← zuh64,List.take_append_drop]
      have hoff':off + (nL + nR) ≤ zU_64 := by rwa [← ziJ]
      have hxf:∀ k < nL+nR, B6f45.Tiles.edge (J0_64 + 2*(off+k)) < 2^96 := fun k hk =>
        (Ub64 (i:=off+k) (by omega)).trans (Nat.pow_lt_pow_right (by decide) (by decide))
      have hxhf:∀ k < nL+nR, Qu64 (off+k) < 2^128 := fun k hk => by
        unfold Qu64
        apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 80)).mpr
        have he := Ub64 (i:=off+k) (by omega)
        have hj:J0_64 + 2*(off+k) - R < 2^21 := by dsimp only [J0_64,zU_64,R] at *; omega
        have h1 := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' he hj) (by decide +kernel:Jc < 2^87)
        have h2 := Nat.mul_lt_mul'' he (by decide +kernel:Jd < 2^71)
        have Vs:2^48*2^21*2^87 + 2^48*2^71 + (2^80 - 1) < 2^128*2^80 := by decide +kernel
        exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add h1.le h2.le) _) Vs
      have hjf:∀ k < nL+nR, J0_64 + 2*(off+k) + 1 < 2^96 := fun k hk =>
        (by dsimp only [J0_64,zU_64] at *; omega:_ < 2^22).trans (Nat.pow_lt_pow_right (by decide) (by decide))
      have hspX := za9_64 (w:=96) (nL:=nL) (nR:=nR) (by decide) _ hxf
      have hspH := za9_64 (w:=128) (nL:=nL) (nR:=nR) (by decide) _ hxhf
      have hspJ := za9_64 (w:=96) (nL:=nL) (nR:=nR) (by decide) _ hjf
      have hshift_idx:∀ k, off + (nL + k) = off + nL + k := fun k => by omega
      dsimp only [res] at hok ⊢; rw [ziJ] at hok ⊢; unfold JL64 at hok ⊢
      simp only [bindN_eq,Zg,ZN,Zh,KH,ZP,Qv] at hok ⊢
      change (let xR := _; let xL := _; let hR := _; let hL := _; let jR := _; let jL := _;
        (JL64 (filterP != 0) fuel leftPs xL hL jL).1 &&
        (JL64 (filterP != 0) fuel rightPs xR hR jR).1) = true at hok
      dsimp only at hok
      have hnL:VF (List.take ((pc :: b :: rest).length / 2) (pc :: b :: rest)) = nL := rfl
      rw [hnL] at hok ⊢
      rw [hspX.2,hspX.1,hspH.2,hspH.1,hspJ.2,hspJ.1] at hok
      simp only [hshift_idx] at hok
      obtain ⟨hokL,hokR⟩ := Bool.and_eq_true_iff.mp hok
      obtain ⟨fHiL,fNzL,heHiL,heNzL,hfitL,hbdL⟩ := ih leftPs off (by omega) (fun pc hpc => hspec pc (List.mem_of_mem_take hpc)) hokL
      obtain ⟨fHiR,fNzR,heHiR,heNzR,hfitR,hbdR⟩ := ih rightPs (off+nL) (by omega) (fun pc hpc => hspec pc (List.mem_of_mem_drop hpc)) hokR
      let fHi := fun k => if k < nL then fHiL k else fHiR (k - nL)
      let fNz := fun k => if k < nL then fNzL k else fNzR (k - nL)
      have zbY (w:ℕ) (gL gR:ℕ → ℕ) :
          word (2^w) nL gL + (word (2^w) nR gR <<< (w*nL)) =
            word (2^w) (nL+nR) (fun k => if k < nL then gL k else gR (k - nL)) := by
        rw [Words.split (2^w) nL nR,Nat.shiftLeft_eq,pow_mul,Nat.mul_comm _ ((2^w)^nL)]
        congr 1
        · apply sum_congr rfl; intro k hk; dsimp only; simp [mem_range.mp hk]
        · apply congrArg (fun z => (2^w)^nL * z)
          apply sum_congr rfl; intro k _; dsimp only; simp [show ¬ nL+k < nL by omega,Nat.add_sub_cancel_left]
      rw [hspX.2,hspX.1,hspH.2,hspH.1,hspJ.2,hspJ.1]
      simp only [hshift_idx]
      refine ⟨fHi,fNz,?_,?_,?_,?_⟩
      · rw [heHiL,heHiR]; exact zbY 128 fHiL fHiR
      · rw [heNzL,heNzR]; exact zbY 96 fNzL fNzR
      · intro k hk; dsimp [fHi,fNz]; by_cases hkl:k < nL
        · simp [hkl]; exact hfitL k hkl
        · simp [hkl]; exact hfitR (k - nL) (by omega)
      · intro k hk; dsimp only [fHi,fNz]; by_cases hkl:k < nL
        · simp only [if_pos hkl]; exact hbdL k hkl
        · simp only [if_neg hkl]
          have zE:off + nL + (k - nL) = off + k := by omega
          simpa only [zE] using hbdR (k - nL) (by omega)

theorem Fo64_aux {filterP fuel xW xlHiW j1W:ℕ} {bp:Bool × List Il}
    (hX:xW = word (2^96) zU_64 (fun i => B6f45.Tiles.edge (J0_64 + 2*i)))
    (hH:xlHiW = word (2^128) zU_64 Qu64)
    (hJ:j1W = word (2^96) zU_64 (fun i => J0_64 + 2*i + 1))
    (hbp_thm:bp.1 = true → ∀ pc ∈ bp.2, ∀ m, pc.dLo ≤ m → m < pc.dHi → VQ (YS filterP m) = pc.st)
    {r:Bool × ℕ × ℕ}
    (hdef:r = zfO64 filterP fuel bp xW xlHiW j1W)
    (hok:r.1 = true) :
    ∃ (fHi fNz:ℕ → ℕ),
      r.2.1 = word (2^96) zU_64 fHi ∧
      r.2.2 = word (2^96) zU_64 fNz ∧
      (∀ i < zU_64, fHi i < 2^69 ∧ fNz i < 2^37) ∧
      (∀ i < zU_64,
        let j := J0_64 + 2*i; let x := B6f45.Tiles.edge j; let D := YS filterP (x/B)
        fNz i = Jh D * (j+1) ∧
        (if filterP = 0 then
          (420*(R:ℝ)*zO/zh) * ∑ d ∈ D,(μ d:ℝ)*Y1 B x d ≤ (fHi i:ℝ) - QJ
        else
          -(420*(R:ℝ)*zO/zh) * ∑ d ∈ D,(μ d:ℝ)*Y1 B x d ≤ (fHi i:ℝ) - Vc)) := by
  rcases bp with ⟨okBp,ps⟩
  unfold zfO64 at hdef
  dsimp only at hdef hbp_thm
  have hbp_ok:okBp = true := by
    by_contra h; have hf := Bool.eq_false_iff.mpr h
    rw [hf] at hdef; simp at hdef; rw [hdef] at hok; exact Bool.false_ne_true hok
  have hlen_ok:Nat.beq (VF ps) zU_64 = true := by
    by_contra h; have hf := Bool.eq_false_iff.mpr h
    rw [hbp_ok,hf] at hdef; simp at hdef; rw [hdef] at hok; exact Bool.false_ne_true hok
  rw [hbp_ok,hlen_ok] at hdef; simp only [Bool.not_true,Bool.or_self,Bool.false_eq_true,↓reduceIte] at hdef
  have hlen:VF ps = zU_64 := Nat.eq_of_beq_eq_true hlen_ok
  cases hev_eq:JL64 (filterP != 0) fuel ps xW xlHiW j1W with
  | mk okEv rest =>
    rcases rest with ⟨gHi,nzJ⟩
    rw [hev_eq] at hdef; dsimp only at hdef
    have hev_ok:okEv = true := by
      by_contra h; have hf := Bool.eq_false_iff.mpr h
      rw [hf] at hdef; simp at hdef; rw [hdef] at hok; exact Bool.false_ne_true hok
    rw [hev_ok] at hdef; simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte] at hdef
    have hev_ok':(JL64 (filterP != 0) fuel ps
        (word (2^96) (VF ps) (fun k => B6f45.Tiles.edge (J0_64 + 2*(0+k))))
        (word (2^128) (VF ps) (fun k => Qu64 (0+k)))
        (word (2^96) (VF ps) (fun k => J0_64 + 2*(0+k) + 1))).1 = true := by
      have h1:(JL64 (filterP != 0) fuel ps xW xlHiW j1W).1 = true := by rw [hev_eq]; exact hev_ok
      simpa only [hlen,Nat.zero_add,← hX,← hH,← hJ] using h1
    obtain ⟨fHi,fNz,heHi,heNz,YX,hbd⟩ := znB64 filterP fuel ps 0 (by omega) (hbp_thm hbp_ok) hev_ok'
    have heHi':gHi = word (2^128) zU_64 fHi := by
      have h1:(JL64 (filterP != 0) fuel ps xW xlHiW j1W).2.1 = word (2^128) zU_64 fHi := by
        simpa only [hlen,Nat.zero_add,← hX,← hH,← hJ] using heHi
      rwa [hev_eq] at h1
    have heNz':nzJ = word (2^96) zU_64 fNz := by
      have h1:(JL64 (filterP != 0) fuel ps xW xlHiW j1W).2.2 = word (2^96) zU_64 fNz := by
        simpa only [hlen,Nat.zero_add,← hX,← hH,← hJ] using heNz
      rwa [hev_eq] at h1
    have KD:2^69 < 2^96 := Nat.pow_lt_pow_right (by decide) (by decide)
    have hshHi:VS 18 128 96 gHi = word (2^96) zU_64 fHi := by
      rw [heHi',Z9 (by decide +kernel:zU_64 ≤ 2^18) fHi,
        Pd 18 128 96 (by decide) (by decide) _ (fun i _ => by split_ifs with h; exact (YX i (by omega)).1.trans KD; exact Nat.two_pow_pos 96)]
      exact (Z9 (by decide +kernel:zU_64 ≤ 2^18) fHi).symm
    refine ⟨fHi,fNz,?_,?_,fun i hi => YX i (by omega),fun i hi => by simpa only [Nat.zero_add] using hbd i (by omega)⟩
    · rw [hdef]; exact hshHi
    · rw [hdef]; exact heNz'

theorem Fo64 {filterP ZJ fuel logsW lensW xW xlHiW j1W:ℕ}
    (hX:xW = word (2^96) zU_64 (fun i => B6f45.Tiles.edge (J0_64 + 2*i)))
    (hH:xlHiW = word (2^128) zU_64 Qu64)
    (hJ:j1W = word (2^96) zU_64 (fun i => J0_64 + 2*i + 1))
    {r:Bool × ℕ × ℕ}
    (hdef:r = IL64 filterP ZJ fuel logsW lensW xW xlHiW j1W)
    (hok:r.1 = true) :
    ∃ (fHi fNz:ℕ → ℕ),
      r.2.1 = word (2^96) zU_64 fHi ∧
      r.2.2 = word (2^96) zU_64 fNz ∧
      (∀ i < zU_64, fHi i < 2^69 ∧ fNz i < 2^37) ∧
      (∀ i < zU_64,
        let j := J0_64 + 2*i; let x := B6f45.Tiles.edge j; let D := YS filterP (x/B)
        fNz i = Jh D * (j+1) ∧
        (if filterP = 0 then
          (420*(R:ℝ)*zO/zh) * ∑ d ∈ D,(μ d:ℝ)*Y1 B x d ≤ (fHi i:ℝ) - QJ
        else
          -(420*(R:ℝ)*zO/zh) * ∑ d ∈ D,(μ d:ℝ)*Y1 B x d ≤ (fHi i:ℝ) - Vc)) :=
  Fo64_aux hX hH hJ (zmq64 filterP ZJ logsW lensW) hdef hok

noncomputable def zbg64:ℕ := zbD_64.val.2.1
noncomputable def zbi64:ℕ := zbD_64.val.2.2

theorem zhx64 :
    ∃ (fHi fNz:ℕ → ℕ),
      zbg64 = word (2^96) zU_64 fHi ∧ zbi64 = word (2^96) zU_64 fNz ∧
      (∀ i < zU_64, fHi i < 2^69 ∧ fNz i < 2^37) ∧
      (∀ i < zU_64,
        let j := J0_64 + 2*i; let x := B6f45.Tiles.edge j
        fNz i = Jh (VO B x)*(j+1) ∧
        (420*(R:ℝ)*zO/zh) * ∑ d ∈ VO B x,(μ d:ℝ)*Y1 B x d ≤ (fHi i:ℝ) - QJ) := by
  have h := Fo64 Uy64 J6_64 Pe64 zbD_64.property zox64
  simpa only [zbg64,zbi64,zmL,↓reduceIte] using h

noncomputable def K6_64 (p:ℕ):ℕ :=
  match p with
  | 37 => zbp_37.val.2.1
  | 41 => zbp_41.val.2.1
  | 43 => zbp_43.val.2.1
  | 47 => zbp_47.val.2.1
  | 53 => zbp_53.val.2.1
  | 59 => zbp_59.val.2.1
  | 61 => zbp_61.val.2.1
  | 67 => zbp_67.val.2.1
  | 71 => zbp_71.val.2.1
  | 73 => zbp_73.val.2.1
  | 79 => zbp_79.val.2.1
  | 83 => zbp_83.val.2.1
  | 89 => zbp_89.val.2.1
  | 97 => zbp_97.val.2.1
  | 101 => zbp_101.val.2.1
  | 103 => zbp_103.val.2.1
  | _ => 0
noncomputable def J5_64 (p:ℕ):ℕ :=
  match p with
  | 37 => zbp_37.val.2.2
  | 41 => zbp_41.val.2.2
  | 43 => zbp_43.val.2.2
  | 47 => zbp_47.val.2.2
  | 53 => zbp_53.val.2.2
  | 59 => zbp_59.val.2.2
  | 61 => zbp_61.val.2.2
  | 67 => zbp_67.val.2.2
  | 71 => zbp_71.val.2.2
  | 73 => zbp_73.val.2.2
  | 79 => zbp_79.val.2.2
  | 83 => zbp_83.val.2.2
  | 89 => zbp_89.val.2.2
  | 97 => zbp_97.val.2.2
  | 101 => zbp_101.val.2.2
  | 103 => zbp_103.val.2.2
  | _ => 0
theorem zgN64 {p:ℕ} (hp:JQ64 p = true) :
    ∃ (fHi fNz:ℕ → ℕ),
      K6_64 p = word (2^96) zU_64 fHi ∧ J5_64 p = word (2^96) zU_64 fNz ∧
      (∀ i < zU_64, fHi i < 2^69 ∧ fNz i < 2^37) ∧
      (∀ i < zU_64,
        let j := J0_64 + 2*i; let x := B6f45.Tiles.edge j
        fNz i = Jh (KB p B x)*(j+1) ∧
        -(420*(R:ℝ)*zO/zh) * ∑ d ∈ KB p B x,(μ d:ℝ)*Y1 B x d ≤ (fHi i:ℝ) - Vc) := by
  have hcases:p = 37 ∨ p = 41 ∨ p = 43 ∨ p = 47 ∨ p = 53 ∨ p = 59 ∨ p = 61 ∨ p = 67 ∨ p = 71 ∨ p = 73 ∨ p = 79 ∨ p = 83 ∨ p = 89 ∨ p = 97 ∨ p = 101 ∨ p = 103 := by
    simp only [JQ64,Bool.or_eq_true,beq_iff_eq] at hp; tauto
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h := Fo64 Uy64 J6_64 Pe64 zbp_37.property zmp_37
    simpa only [FA (by decide:0 < 37),if_neg (by decide:37 ≠ 0),K6_64,J5_64] using h
  · have h := Fo64 Uy64 J6_64 Pe64 zbp_41.property zmp_41
    simpa only [FA (by decide:0 < 41),if_neg (by decide:41 ≠ 0),K6_64,J5_64] using h
  · have h := Fo64 Uy64 J6_64 Pe64 zbp_43.property zmp_43
    simpa only [FA (by decide:0 < 43),if_neg (by decide:43 ≠ 0),K6_64,J5_64] using h
  · have h := Fo64 Uy64 J6_64 Pe64 zbp_47.property zmp_47
    simpa only [FA (by decide:0 < 47),if_neg (by decide:47 ≠ 0),K6_64,J5_64] using h
  · have h := Fo64 Uy64 J6_64 Pe64 zbp_53.property zmp_53
    simpa only [FA (by decide:0 < 53),if_neg (by decide:53 ≠ 0),K6_64,J5_64] using h
  · have h := Fo64 Uy64 J6_64 Pe64 zbp_59.property zmp_59
    simpa only [FA (by decide:0 < 59),if_neg (by decide:59 ≠ 0),K6_64,J5_64] using h
  · have h := Fo64 Uy64 J6_64 Pe64 zbp_61.property zmp_61
    simpa only [FA (by decide:0 < 61),if_neg (by decide:61 ≠ 0),K6_64,J5_64] using h
  · have h := Fo64 Uy64 J6_64 Pe64 zbp_67.property zmp_67
    simpa only [FA (by decide:0 < 67),if_neg (by decide:67 ≠ 0),K6_64,J5_64] using h
  · have h := Fo64 Uy64 J6_64 Pe64 zbp_71.property zmp_71
    simpa only [FA (by decide:0 < 71),if_neg (by decide:71 ≠ 0),K6_64,J5_64] using h
  · have h := Fo64 Uy64 J6_64 Pe64 zbp_73.property zmp_73
    simpa only [FA (by decide:0 < 73),if_neg (by decide:73 ≠ 0),K6_64,J5_64] using h
  · have h := Fo64 Uy64 J6_64 Pe64 zbp_79.property zmp_79
    simpa only [FA (by decide:0 < 79),if_neg (by decide:79 ≠ 0),K6_64,J5_64] using h
  · have h := Fo64 Uy64 J6_64 Pe64 zbp_83.property zmp_83
    simpa only [FA (by decide:0 < 83),if_neg (by decide:83 ≠ 0),K6_64,J5_64] using h
  · have h := Fo64 Uy64 J6_64 Pe64 zbp_89.property zmp_89
    simpa only [FA (by decide:0 < 89),if_neg (by decide:89 ≠ 0),K6_64,J5_64] using h
  · have h := Fo64 Uy64 J6_64 Pe64 zbp_97.property zmp_97
    simpa only [FA (by decide:0 < 97),if_neg (by decide:97 ≠ 0),K6_64,J5_64] using h
  · have h := Fo64 Uy64 J6_64 Pe64 zbp_101.property zmp_101
    simpa only [FA (by decide:0 < 101),if_neg (by decide:101 ≠ 0),K6_64,J5_64] using h
  · have h := Fo64 Uy64 J6_64 Pe64 zbp_103.property zmp_103
    simpa only [FA (by decide:0 < 103),if_neg (by decide:103 ≠ 0),K6_64,J5_64] using h
end RegTable64

end
