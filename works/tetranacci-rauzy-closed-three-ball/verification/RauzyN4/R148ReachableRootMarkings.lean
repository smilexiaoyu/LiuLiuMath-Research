import RauzyN4.R148MarkedNeighbourParents

/-! The literal 375 root-marking states describe actual descendants of
every valid original macro root. Outside membership is tested against the
entire original descendant address family at the given depth. -/

noncomputable section
namespace RauzyN4.R148ReachableRootMarkings
open Coloured R148CompleteMacroContexts R148MarkedNeighbourParents
open R148SteppedSurfaceProjection R148LiteralMacroVertexOracle
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000

abbrev StateId := Fin 375

private def cs : Fin 25 → Fin 15 → Context := ![![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14],![15,16,17,18,19,20,21,22,23,24,25,26,27,28,29],![30,31,0,1,2,3,4,5,6,7,8,17,18,19,20],![21,26,27,28,29,31,0,1,2,3,9,10,11,12,13],![17,18,19,22,23,24,26,30,0,1,4,5,6,9,10],![11,14,15,17,20,22,25,27,28,31,0,2,4,7,9],![12,14,16,18,19,21,23,26,27,29,30,31,0,1,3],![5,8,10,11,13,15,17,18,20,21,22,23,24,25,26],![27,30,31,31,0,3,6,9,10,12,13,14,15,16,17],![17,18,19,20,20,21,22,23,25,26,26,26,26,27,28],![29,30,30,31,31,31,31,0,1,2,4,4,5,6,7],![7,8,9,9,10,11,12,12,13,14,15,16,17,19,20],![20,20,20,21,21,21,22,22,22,22,23,23,24,25,25],![26,27,27,27,30,30,30,30,31,1,2,2,2,3,3],![4,4,5,5,6,7,7,8,9,11,12,12,12,12,13],![13,13,14,14,14,14,15,15,15,16,16,17,18,18,20],![20,20,20,20,22,23,23,25,25,25,25,26,26,26,29],![29,30,31,0,1,2,2,2,3,3,4,7,7,7,7],![7,7,9,10,10,12,12,12,12,12,14,15,15,16,16],![16,16,17,17,17,19,20,20,20,21,22,22,22,24,24],![25,26,30,31,3,4,8,9,9,9,11,12,12,12,13],![14,14,14,15,16,17,21,21,22,25,26,27,30,3,5],![6,7,9,13,13,14,16,17,20,22,23,25,26,6,7],![9,12,14,15,16,17,20,21,22,26,26,7,7,9,12],![13,14,20,22,22,7,12,14,14,20,26,7,12,22,14]]
private def os : Fin 25 → Fin 15 → ℕ := ![![5444517900143586074615815233323269095424,5444517879861176470964144809384607744000,5444517879861137785337921644850644516864,5444517879861118442524807810783850135552,8967646400053744697841982242816,8888418237539480360248471846912,3818125321636384099330383806464,3818125170520656665093923012608,3818125094962792939179599597056,1282819021319271719891685477888,15168421091042318395519143424,15168421090970260801481215492,15166003239331313018108513796,15164794313511698251494358532,5261254963341693488650944004],![309494806200172389056544260,309485361467207749277744644,103808807055861217681083504838856960638976,103787539407928620341490838775757021380608,92898503990977143169089578121096459190272,87453986120242127451499469730752002785280,87453903043492390743141397789304355291136,341617111732139225101323301553302405120,340287883736351891376781672609556201472,340287883736350682450962057980381503488,5516815412200101580283583852978176,22393642284702743003612312024664665952878592,22388197766831849531569840961551724084985856,87452568301227009004142331593500028567552,87452568301227008853026604159263567773696],![340282366931460970233349327035807301632,87452568301216492388229396366191226781696,5444517900143586008502684473148236103680,5444517879861176404851014049209574752256,5444517879861137719224790884675611525120,5444517879861118376411677050608817143808,8967646333940613937666949251072,8888418171426349600073438855168,3818125255523253339155350814720,3818125104407525904918890020864,3818125028849662179004566605312,103808807055861217619692740561551572860928,103787539407928620280100074498451633602560,92898503990977143107698813843791071412224,87453986120242127390108705453446615007232],![87453903043492390681750633511998967513088,22393642284702743003560365993353099855527936,22388197766831849531517894930240157987635200,87452568301227008952196300281933931216896,87452568301227008801080572847697470423040,87452568301216492355172830986103710285824,5444517900143585479597638391747972169728,5444517879861175875945967967809310818304,5444517879861137190319744803275347591168,5444517879861117847506630969208553209856,1282818992689924917494461369856,15168392461695515998295035392,15168392461623458404257107460,15165974609984510620884405764,15164765684164895854270250500],![103808807055861217166345558206065632346112,103787539407928619826752892142965693087744,92898503990977142654351631488305130897408,341617111732139199423455550949606555648,340287883736351865698913922005860352000,340287883736350656773094307376685654016,22393642284702743003107018810997613915013120,340282366931460954000214542171401879552,5444517900143518988677559587143363330048,5444517879861109385025889163204701978624,8967646107064108575113173925888,8888417944549844237519663529984,3818125028646747976601575489536,1282815365912466073606937251328,15164765684236672110770916864],![15164765684164614516732988932,5261245166967668844272188932,309485009826147744677789188,103808807055861170018238593235527818805248,87453986120242127238937637769396839514112,341617111732135572645996707062082437120,5516815412193254379467723788787712,22388197766831849531366576288603518535729152,87452568301227008800877658645294479310848,87452568301216486310543732912957836754944,5444517870735015415414065776639768264704,5444517879861109385025817105610664050688,8873562664078419674220840484864,3818125028646671415407910191104,202990763742719774208],![15164765684160110917105618436,4802675950910980,309485009821345077887663620,103787539407928611364271844092187181580288,92898503990977134191870583437526619389952,87453903043492390681695270533081283428352,340287883736350656773070382003665240064,22393642284700039342061219540477234227707904,22388197766831839627846262005561319342735360,87452568301227008800877658645294479310848,340282366920938463666288809834759323648,87452568298681185110087274109964430344192,72057731476881408,5444517870735015415414065776502329311232,5444517879861109385025817105464635162624],![8873562664078419674212250550272,3818125028646671415399285784576,202990763596690886144,202918706002652958212,15164765684160110770538941956,4802666790551044,288230376151711744,103786121910886231356329255266689304494080,87113615159756040024977851360371453984768,87453897526676978488440915219428933632000,324518553658482089762073704660992,340282691439492121945441851507336019968,340287883736350656773070382003665240064,24154071438991360,22300745198530623141535718272648361505980416],![22387857484464918689382798630953887574523904,202914202402991112192,0,87112285934295553891709456378671942074368,137438953472,5444517870987555183428211294987712724992,8462480813863735328112640,137438953472,202990763596656410624,15164765684160093324918652928,15164765684160110770538938368,4785083731308548,4802666790547460,309485009821345077887660032,0],![16696521124100923371614693732995156672512,16673835979125984709705355764156642361344,5784888831221102629373780127933676912640,1329227995793378353951857838791852032,1417821560942128850363659432409169920,8462480737302404222943232,324518553658426726783156020576256,340282691439492121945441622808917442560,23925373020413952,0,5784800237655953878877368326340059594752,22306529998768447455259938452692087846469632,22306529998770982756460394911495081252880384,2535301200456458802993406410752,0],![2545823690790384535330048966656,0,340282366931460954000214524579215835136,6044629098073145873530880,2535307245085556876139279941632,340282366920938463463374607431768211456,340282369456239663919833410425174622208,0,72057594037927936,9126093969611823386702372667392,0,76561339695104000,76561193665298432,76561193666215936,3818116566165934113003686330368],![3818116566165934113003687247872,3818116566165934112857623887872,0,76578931914706432,76578785851342848,4521191814336004,15164765481245908514113585152,15164765481245908514114506244,15164765481245908367514271744,4,4802666790125572,309485009821345077887238144,22685144974938661909337968838514311168,0,0],![310748374288564224,1417821560933666369626357028186226688,87453986120242118776456900466992616570880,0,87452568298681185110087274109964430344192,87453903043492382219214533230677060485120,0,22746696555429888,1334744811197109127281867409185570816,341617111732135572590656474840953782272,0,340282366920938463463374607431768211456,340287883736350656717729921084118007808,0,5516815412193254379467723788779520],![22300745198533326802581517543168741193285632,0,22300745198530623141535718272648361505980416,22388197766829304326645805546758325936324608,17592186044416,10522490333925732336642555904,340282366920938463463374625023954255872,340282366931460953797300339768410767360,2535301200456458802993406410752,5444517870735015415413993718908291383296,0,146028888064,8873554201597605810622951325696,5444517870735015415413993718908291383296,5444517879608569617011599529385213820928],![146029805568,8873562664078343113027175186432,0,8873562664078343113018584334336,0,137438953472,146063360000,0,146063363584,0,0,146565758976,146600234500,202914202549591346692,0],![202914202402991112192,202914202403024670212,0,9127227392,9160785412,17601346829828,0,17592186044416,17592186048004,0,9162882564,103808807055861170018238305005151667093504,0,87112285931760246646623899502532662132736,8462480737302404222943232],![88593565148750496411801593617317888,87113615159756040024977540611997165420544,87453986120242118776456589718618328006656,87453986120242127238937327021022550949888,341617111732135572590633728144398352384,324518553658426726783156020576256,324518553658482067244075567808512,8192,228698418585600,5516815412193254355313652349796352,5516815412193254355542350768373760,2535301200456458802993406410752,22387857484464918689382798630953887574523904,22393642284702574643261675999280227634118656,0],![87452568298681185110087274109964430344192,340282366920938463463374607431768211456,87112285934295547847080358305526068543488,72057594037927936,0,8873554201597605810476922437632,5444517870987555183428211294987712724992,5444517879861109385025817105464635162624,0,8873554201597605810476922437632,8873562664078343112881145380864,0,917504,8462480737302541662814208,3818116566165934112857623887872],![3818125028646671415399285784576,3818125028646671415399286702080,202990763605280820736,0,202914184810805067776,921092,202914202403025587716,15164765481245908367514271744,15164765684160093178352893952,15164765684160110770539859460,17592219602436,4,4785074604503044,3588,425476],![309485009821345068724781056,309485009821345068725202944,16673835979125984709705643994532794073088,87112285931760246646623899502532662132736,103786121910886231356329255266689304494080,87113615159756031562496803309592942477312,87452568298681185110087274109964430344192,87453897526676978488440915219428933632000,87453897526676978488441225967803222196224,87453902718973837023268543749925262852096,340282366920938463463374607431768211456,340282691439492121945441622808917442560,340282691439492121945464369505472872448,0,55340460919547232256],![228698418577408,22387857484462383388182342172150894168113152,340282366920938463666288792242573279232,87112285931760246646623899502532662132736,9126093969611823386556343779328,76561193665298432,8462480737302541661896704,76578923290296320,202914184810805067776,202990763596656410624,202914184810838622208,202914202402991112192,15164765684160110770538938368,15164765684160110917104697344,15164765684160110770538941952],![17592186044416,4802666790125572,4802675917352964,4785074604503040,421888,16673835979125984709705355764156642361344,324518553658426726783156020576256,1329227995793378353641109464503287808,324518553658482067015377149231104,24154071438983168,5784800237824313724220180043726340489216,87112285934295547847080358305526068543488,202914184810805067776,252539768014217576079421341696,76561193666215936],![8462480813863597889159168,3818116566165934112866247376896,76578785851342848,4,15164765481245908367547826176,4785074604081156,9162878976,16696521124100923371614405502619004960768,1329227995784915873214555434568908800,1334420292643450700555084253164994560,340282366920938463518714839652896866304,23925373020405760,22300745198530791501381061084365747786874880,137438953472,146062442496],![76578794475752960,146599313408,9160785408,4802666790125568,9162457088,22685144974938661909049738462362599424,1417821560933666369315608653897662464,87453902718973828560787806447521039908864,1334744811197109127259120712630140928,2703661045799270520379687305216,92897086169416200525501267828872721727488,8624406528,3818125028646671415261846831104,8624410112,34475524],![202914202403024670208,33558020,87453897526676970025960177917024710688768,55362978917684084736,341616787213581914163906944988377776128,8462480737302541661896704,202914202403024666624,17592219602432,4785083731308544,1329227995793378353641109464503287808,87112285934295547847080358305526068543488,8462480737302404223860736,15164765481245908367547826176,340282366920938463518714839652896866304,4802666790125568]]
private def nexts : Fin 25 → Fin 15 → Fin 7 → StateId := ![![![32,41,46,50,0,0,0],![32,41,46,50,0,0,0],![33,41,46,50,0,0,0],![33,41,46,50,0,0,0],![34,42,46,50,0,0,0],![34,42,46,50,0,0,0],![34,43,46,50,0,0,0],![35,43,46,50,0,0,0],![35,43,46,50,0,0,0],![36,44,47,50,0,0,0],![36,44,47,50,0,0,0],![36,44,47,50,0,0,0],![37,44,47,50,0,0,0],![38,44,48,50,0,0,0],![39,45,49,50,0,0,0]],![![39,45,49,50,0,0,0],![40,45,49,50,0,0,0],![0,0,0,0,9,0,0],![0,0,0,0,10,0,0],![0,0,0,0,11,0,0],![0,0,0,0,12,0,0],![0,0,0,0,13,0,0],![0,0,0,0,14,0,0],![0,0,0,0,15,0,0],![0,0,0,0,15,0,0],![0,0,0,0,16,0,0],![0,0,0,0,0,22,0],![0,0,0,0,0,23,0],![0,0,0,0,0,23,0],![0,0,0,0,0,24,0]],![![0,0,0,0,0,25,0],![0,0,0,0,0,0,30],![51,60,66,50,0,0,0],![51,60,66,50,0,0,0],![52,60,66,50,0,0,0],![52,60,66,50,0,0,0],![53,61,66,50,0,0,0],![53,61,66,50,0,0,0],![53,62,66,50,0,0,0],![54,62,66,50,0,0,0],![54,62,66,50,0,0,0],![0,0,0,0,55,0,0],![0,0,0,0,56,0,0],![0,0,0,0,57,0,0],![0,0,0,0,58,0,0]],![![0,0,0,0,59,0,0],![0,0,0,0,0,63,0],![0,0,0,0,0,64,0],![0,0,0,0,0,64,0],![0,0,0,0,0,65,0],![0,0,0,0,0,0,67],![68,78,66,84,0,0,0],![68,78,66,84,0,0,0],![69,78,66,84,0,0,0],![69,78,66,84,0,0,0],![70,79,82,50,0,0,0],![70,79,82,50,0,0,0],![70,79,82,50,0,0,0],![71,79,82,50,0,0,0],![72,79,83,50,0,0,0]],![![0,0,0,0,73,0,0],![0,0,0,0,74,0,0],![0,0,0,0,75,0,0],![0,0,0,0,76,0,0],![0,0,0,0,77,0,0],![0,0,0,0,77,0,0],![0,0,0,0,0,80,0],![0,0,0,0,0,81,0],![85,78,97,101,0,0,0],![85,78,97,101,0,0,0],![86,93,66,84,0,0,0],![86,93,66,84,0,0,0],![86,94,66,84,0,0,0],![87,79,98,50,0,0,0],![87,79,98,50,0,0,0]],![![87,79,98,50,0,0,0],![88,95,99,50,0,0,0],![88,95,99,50,0,0,0],![0,0,0,0,89,0,0],![0,0,0,0,90,0,0],![0,0,0,0,91,0,0],![0,0,0,0,92,0,0],![0,0,0,0,0,96,0],![0,0,0,0,0,96,0],![0,0,0,0,0,0,100],![102,111,119,122,0,0,0],![103,78,97,101,0,0,0],![86,112,66,84,0,0,0],![104,94,66,84,0,0,0],![87,113,120,123,0,0,0]],![![105,79,98,50,0,0,0],![88,114,99,50,0,0,0],![106,95,99,50,0,0,0],![0,0,0,0,107,0,0],![0,0,0,0,108,0,0],![0,0,0,0,109,0,0],![0,0,0,0,110,0,0],![0,0,0,0,0,115,0],![0,0,0,0,0,116,0],![0,0,0,0,0,117,0],![0,0,0,0,0,118,0],![0,0,0,0,0,0,121],![124,134,119,122,0,0,0],![102,111,144,122,0,0,0],![103,135,145,155,0,0,0]],![![86,136,147,156,0,0,0],![125,137,146,155,0,0,0],![87,138,148,154,0,0,0],![87,138,148,154,0,0,0],![126,139,149,153,0,0,0],![88,140,150,154,0,0,0],![0,0,0,0,127,0,0],![0,0,0,0,128,0,0],![0,0,0,0,129,0,0],![0,0,0,0,130,0,0],![0,0,0,0,131,0,0],![0,0,0,0,132,0,0],![0,0,0,0,110,0,0],![0,0,0,0,133,0,0],![0,0,0,0,0,141,0]],![![0,0,0,0,0,142,0],![0,0,0,0,0,143,0],![0,0,0,0,0,0,151],![0,0,0,0,0,0,152],![157,134,119,122,0,0,0],![158,177,144,122,0,0,0],![159,178,195,203,0,0,0],![160,179,197,122,0,0,0],![161,180,196,122,0,0,0],![162,182,198,101,0,0,0],![163,181,149,122,0,0,0],![164,184,99,84,0,0,0],![165,183,150,203,0,0,0],![166,185,99,84,0,0,0],![0,0,0,0,167,0,0]],![![0,0,0,0,168,0,0],![0,0,0,0,169,0,0],![0,0,0,0,170,0,0],![0,0,0,0,171,0,0],![0,0,0,0,172,0,0],![0,0,0,0,173,0,0],![0,0,0,0,174,0,0],![0,0,0,0,175,0,0],![0,0,0,0,176,0,0],![0,0,0,0,0,186,0],![0,0,0,0,0,187,0],![0,0,0,0,0,188,0],![0,0,0,0,0,189,0],![0,0,0,0,0,191,0],![0,0,0,0,0,190,0]],![![0,0,0,0,0,192,0],![0,0,0,0,0,193,0],![0,0,0,0,0,194,0],![0,0,0,0,0,0,200],![0,0,0,0,0,0,202],![0,0,0,0,0,0,199],![0,0,0,0,0,0,201],![157,134,144,122,0,0,0],![124,134,144,122,0,0,0],![204,236,97,101,0,0,0],![205,237,144,122,0,0,0],![207,238,252,257,0,0,0],![206,237,144,122,0,0,0],![207,178,251,203,0,0,0],![208,94,97,101,0,0,0]],![![209,94,253,84,0,0,0],![208,137,145,155,0,0,0],![160,179,196,122,0,0,0],![211,241,120,123,0,0,0],![210,179,196,122,0,0,0],![211,239,148,154,0,0,0],![212,242,198,101,0,0,0],![213,243,98,50,0,0,0],![214,240,149,122,0,0,0],![215,183,254,122,0,0,0],![216,183,254,122,0,0,0],![217,185,255,101,0,0,0],![0,0,0,0,218,0,0],![0,0,0,0,219,0,0],![0,0,0,0,220,0,0]],![![0,0,0,0,221,0,0],![0,0,0,0,222,0,0],![0,0,0,0,223,0,0],![0,0,0,0,224,0,0],![0,0,0,0,225,0,0],![0,0,0,0,226,0,0],![0,0,0,0,227,0,0],![0,0,0,0,228,0,0],![0,0,0,0,229,0,0],![0,0,0,0,230,0,0],![0,0,0,0,231,0,0],![0,0,0,0,232,0,0],![0,0,0,0,233,0,0],![0,0,0,0,234,0,0],![0,0,0,0,235,0,0]],![![0,0,0,0,0,244,0],![0,0,0,0,0,190,0],![0,0,0,0,0,245,0],![0,0,0,0,0,246,0],![0,0,0,0,0,247,0],![0,0,0,0,0,249,0],![0,0,0,0,0,248,0],![0,0,0,0,0,250,0],![0,0,0,0,0,0,256],![258,111,144,122,0,0,0],![259,134,144,122,0,0,0],![259,288,301,303,0,0,0],![204,289,97,101,0,0,0],![158,111,144,122,0,0,0],![103,287,145,155,0,0,0]],![![260,238,252,257,0,0,0],![262,112,66,84,0,0,0],![205,237,144,122,0,0,0],![261,136,146,155,0,0,0],![205,178,144,122,0,0,0],![263,178,119,122,0,0,0],![264,290,252,257,0,0,0],![263,178,144,122,0,0,0],![265,241,120,123,0,0,0],![160,179,196,122,0,0,0],![212,179,196,122,0,0,0],![212,291,198,101,0,0,0],![213,292,98,50,0,0,0],![105,293,98,50,0,0,0],![214,179,149,122,0,0,0]],![![163,180,149,122,0,0,0],![126,138,149,153,0,0,0],![266,183,254,122,0,0,0],![269,184,99,84,0,0,0],![270,114,99,50,0,0,0],![271,114,99,50,0,0,0],![266,183,254,122,0,0,0],![267,183,254,122,0,0,0],![268,140,254,153,0,0,0],![217,183,254,122,0,0,0],![106,294,99,50,0,0,0],![0,0,0,0,272,0,0],![0,0,0,0,273,0,0],![0,0,0,0,274,0,0],![0,0,0,0,277,0,0]],![![0,0,0,0,275,0,0],![0,0,0,0,278,0,0],![0,0,0,0,276,0,0],![0,0,0,0,279,0,0],![0,0,0,0,280,0,0],![0,0,0,0,281,0,0],![0,0,0,0,282,0,0],![0,0,0,0,285,0,0],![0,0,0,0,286,0,0],![0,0,0,0,283,0,0],![0,0,0,0,284,0,0],![0,0,0,0,0,295,0],![0,0,0,0,0,296,0],![0,0,0,0,0,297,0],![0,0,0,0,0,298,0]],![![0,0,0,0,0,299,0],![0,0,0,0,0,300,0],![0,0,0,0,0,0,302],![124,134,144,122,0,0,0],![157,134,144,122,0,0,0],![204,320,145,155,0,0,0],![158,177,144,122,0,0,0],![103,135,145,155,0,0,0],![259,134,144,122,0,0,0],![204,320,145,155,0,0,0],![261,136,325,155,0,0,0],![263,178,144,122,0,0,0],![264,178,251,203,0,0,0],![304,178,195,203,0,0,0],![208,137,145,155,0,0,0]],![![125,137,146,155,0,0,0],![104,137,147,156,0,0,0],![87,113,326,123,0,0,0],![160,179,196,122,0,0,0],![305,180,196,122,0,0,0],![213,239,148,154,0,0,0],![105,138,148,154,0,0,0],![212,240,196,122,0,0,0],![162,181,196,122,0,0,0],![105,139,148,154,0,0,0],![268,322,254,153,0,0,0],![215,183,254,122,0,0,0],![164,183,150,203,0,0,0],![306,140,254,153,0,0,0],![106,140,150,154,0,0,0]],![![217,321,254,122,0,0,0],![166,321,150,203,0,0,0],![0,0,0,0,307,0,0],![0,0,0,0,308,0,0],![0,0,0,0,309,0,0],![0,0,0,0,310,0,0],![0,0,0,0,311,0,0],![0,0,0,0,312,0,0],![0,0,0,0,313,0,0],![0,0,0,0,314,0,0],![0,0,0,0,315,0,0],![0,0,0,0,316,0,0],![0,0,0,0,317,0,0],![0,0,0,0,231,0,0],![0,0,0,0,318,0,0]],![![0,0,0,0,319,0,0],![0,0,0,0,0,323,0],![0,0,0,0,0,324,0],![0,0,0,0,0,0,327],![204,337,145,155,0,0,0],![206,237,144,122,0,0,0],![328,178,342,122,0,0,0],![210,179,197,122,0,0,0],![305,180,196,122,0,0,0],![161,180,196,122,0,0,0],![305,338,196,122,0,0,0],![329,180,196,122,0,0,0],![329,181,196,122,0,0,0],![329,182,198,101,0,0,0],![330,139,149,153,0,0,0]],![![267,183,254,122,0,0,0],![216,183,254,122,0,0,0],![165,184,99,84,0,0,0],![331,183,150,203,0,0,0],![166,183,150,203,0,0,0],![0,0,0,0,332,0,0],![0,0,0,0,333,0,0],![0,0,0,0,334,0,0],![0,0,0,0,335,0,0],![0,0,0,0,336,0,0],![0,0,0,0,0,339,0],![0,0,0,0,0,340,0],![0,0,0,0,0,341,0],![259,350,144,122,0,0,0],![207,237,251,203,0,0,0]],![![159,178,354,203,0,0,0],![208,94,355,101,0,0,0],![210,179,196,122,0,0,0],![343,179,149,122,0,0,0],![214,351,149,122,0,0,0],![344,183,254,122,0,0,0],![166,352,99,84,0,0,0],![0,0,0,0,345,0,0],![0,0,0,0,346,0,0],![0,0,0,0,347,0,0],![0,0,0,0,348,0,0],![0,0,0,0,349,0,0],![0,0,0,0,0,353,0],![205,178,119,122,0,0,0],![263,290,301,303,0,0,0]],![![211,241,326,123,0,0,0],![212,362,198,101,0,0,0],![357,114,99,50,0,0,0],![356,183,254,122,0,0,0],![217,352,255,101,0,0,0],![0,0,0,0,358,0,0],![0,0,0,0,359,0,0],![0,0,0,0,360,0,0],![0,0,0,0,361,0,0],![0,0,0,0,0,364,0],![0,0,0,0,0,363,0],![264,290,370,257,0,0,0],![125,137,325,155,0,0,0],![265,241,326,123,0,0,0],![213,369,148,154,0,0,0]],![![330,138,149,153,0,0,0],![365,322,254,153,0,0,0],![0,0,0,0,366,0,0],![0,0,0,0,368,0,0],![0,0,0,0,367,0,0],![328,178,342,122,0,0,0],![329,338,196,122,0,0,0],![371,322,254,153,0,0,0],![331,184,99,84,0,0,0],![0,0,0,0,372,0,0],![0,0,0,0,0,373,0],![304,178,354,203,0,0,0],![212,351,196,122,0,0,0],![0,0,0,0,374,0,0],![356,183,254,122,0,0,0]]]
private def br : Fin 25 → Fin 15 → ℕ := ![![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,4,4,4,4,0,0,0,0,0],![0,0,0,0,0,0,0,0,3,3,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,2,3,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,1,2,3],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,1,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,4,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,3,0,0,1,0,0,0,1,3],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,2,0,0,0,0,0,0],![0,0,0,0,0,0,1,3,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,1,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
private def fr : Fin 25 → Fin 15 → ℕ := ![![1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],![1,1,2,2,2,2,2,2,2,2,2,3,3,3,3],![3,4,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
private def ks : Fin 25 → Fin 15 → ℕ := ![![1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],![1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],![1,1,2,2,2,2,2,2,2,2,2,2,2,2,2],![2,2,2,2,2,2,3,3,3,3,2,2,2,2,2],![2,2,2,2,2,2,2,2,3,3,2,2,2,2,2],![2,2,2,2,2,2,2,2,2,2,3,3,2,2,2],![2,2,2,2,2,2,2,2,2,2,2,2,3,3,3],![2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],![2,2,0,2,2,3,2,2,2,2,2,2,2,2,0],![2,2,2,2,2,2,2,2,2,0,2,2,2,2,0],![2,0,2,2,2,2,3,0,2,2,0,2,2,2,2],![2,2,0,2,2,2,2,2,2,2,2,2,2,0,0],![2,2,2,0,2,2,0,2,2,2,0,2,2,0,2],![2,0,2,2,2,2,3,2,2,3,0,2,2,3,3],![2,2,0,2,0,2,2,0,2,0,0,2,2,2,0],![2,2,0,2,2,2,0,2,2,0,2,2,0,2,2],![2,2,2,2,2,2,2,2,3,2,2,2,2,2,0],![2,2,2,2,0,2,3,3,0,2,2,0,2,2,2],![2,2,2,0,2,2,2,2,2,2,2,2,2,2,2],![2,3,3,2,2,2,2,2,2,2,2,2,2,0,2],![2,2,2,2,2,2,2,3,2,2,2,2,2,2,2],![2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],![2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],![2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],![2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]]
private def page (s : StateId) : Fin 25 := ⟨s.val/15,by omega⟩
private def off (s : StateId) : Fin 15 := ⟨s.val%15,Nat.mod_lt _ (by decide +kernel)⟩
def rootState : Context → StateId := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31]
def context (s : StateId) : Context := cs (page s) (off s)
def outsideMask (s : StateId) : ℕ := os (page s) (off s)
def childState (s : StateId) (e : Fin 7) : StateId := nexts (page s) (off s) e
def fullRank (s : StateId) : ℕ := fr (page s) (off s)
def badRank (s : StateId) : ℕ := br (page s) (off s)
def kind (s : StateId) : ℕ := ks (page s) (off s)
def flag (s : StateId) (v : Neighbour) : Bool := (outsideMask s).testBit (4*v.1.val+v.2.val)

private def CorrectChild (s : StateId) (e : Fin 7) : Prop :=
  let d := childState s e
  let r := ruleIndex (context s) e
  context d=target r ∧ (∀ w∈witnesses r, flag d w.1=flag s w.2.1) ∧
  (kind d=1 → kind s=1 ∧ fullRank d<fullRank s) ∧
  (kind d=3 → kind s=3 → badRank d<badRank s)
private instance (s : StateId) (e : Fin 7) : Decidable (CorrectChild s e) := by
  unfold CorrectChild
  dsimp only
  infer_instance

def stateCheck (s : StateId) : Bool := decide (kind s≤3 ∧ badRank s≤4 ∧ fullRank s≤4 ∧
  (kind s=3 → 0<badRank s) ∧ (kind s=1 → 0<fullRank s) ∧
  ∀ e : Fin 7, edgeSource e=sourceColour (context s) → CorrectChild s e)

/-- The same child condition, using the given witness list directly. -/
private def childCheckList (s : StateId) (e : Fin 7) : Bool :=
  let d := childState s e
  let r := ruleIndex (context s) e
  decide (context d = target r) &&
    ((witnesses r).all (fun w => decide (flag d w.1 = flag s w.2.1)) &&
      (decide (kind d = 1 → kind s = 1 ∧ fullRank d < fullRank s) &&
        decide (kind d = 3 → kind s = 3 → badRank d < badRank s)))

private theorem childCheckList_sound (s : StateId) (e : Fin 7)
    (h : childCheckList s e = true) : CorrectChild s e := by
  simpa only [childCheckList,CorrectChild,Bool.and_eq_true_iff,
    List.all_eq_true,decide_eq_true_eq] using h

/-- Keep the original five bounds and the same guarded seven edge choices. -/
private def stateCheckList (s : StateId) : Bool :=
  decide (kind s ≤ 3 ∧ badRank s ≤ 4 ∧ fullRank s ≤ 4 ∧
    (kind s = 3 → 0 < badRank s) ∧ (kind s = 1 → 0 < fullRank s) ∧
    ∀ e : Fin 7, edgeSource e = sourceColour (context s) →
      childCheckList s e = true)

private theorem stateCheckList_sound (s : StateId)
    (h : stateCheckList s = true) : stateCheck s = true := by
  apply decide_eq_true
  obtain ⟨hkind,hbad,hfull,hbadpos,hfullpos,hchildren⟩ := of_decide_eq_true h
  exact ⟨hkind,hbad,hfull,hbadpos,hfullpos,fun e he =>
    childCheckList_sound s e (hchildren e he)⟩

private theorem cert_StateId_0 : stateCheck 0=true :=
  stateCheckList_sound 0 (by decide +kernel)
private theorem cert_StateId_1 : stateCheck 1=true :=
  stateCheckList_sound 1 (by decide +kernel)
private theorem cert_StateId_2 : stateCheck 2=true :=
  stateCheckList_sound 2 (by decide +kernel)
private theorem cert_StateId_3 : stateCheck 3=true :=
  stateCheckList_sound 3 (by decide +kernel)
private theorem cert_StateId_4 : stateCheck 4=true :=
  stateCheckList_sound 4 (by decide +kernel)
private theorem cert_StateId_5 : stateCheck 5=true :=
  stateCheckList_sound 5 (by decide +kernel)
private theorem cert_StateId_6 : stateCheck 6=true :=
  stateCheckList_sound 6 (by decide +kernel)
private theorem cert_StateId_7 : stateCheck 7=true :=
  stateCheckList_sound 7 (by decide +kernel)
private theorem cert_StateId_8 : stateCheck 8=true :=
  stateCheckList_sound 8 (by decide +kernel)
private theorem cert_StateId_9 : stateCheck 9=true :=
  stateCheckList_sound 9 (by decide +kernel)
private theorem cert_StateId_10 : stateCheck 10=true :=
  stateCheckList_sound 10 (by decide +kernel)
private theorem cert_StateId_11 : stateCheck 11=true :=
  stateCheckList_sound 11 (by decide +kernel)
private theorem cert_StateId_12 : stateCheck 12=true :=
  stateCheckList_sound 12 (by decide +kernel)
private theorem cert_StateId_13 : stateCheck 13=true :=
  stateCheckList_sound 13 (by decide +kernel)
private theorem cert_StateId_14 : stateCheck 14=true :=
  stateCheckList_sound 14 (by decide +kernel)
private theorem cert_StateId_15 : stateCheck 15=true :=
  stateCheckList_sound 15 (by decide +kernel)
private theorem cert_StateId_16 : stateCheck 16=true :=
  stateCheckList_sound 16 (by decide +kernel)
private theorem cert_StateId_17 : stateCheck 17=true :=
  stateCheckList_sound 17 (by decide +kernel)
private theorem cert_StateId_18 : stateCheck 18=true :=
  stateCheckList_sound 18 (by decide +kernel)
private theorem cert_StateId_19 : stateCheck 19=true :=
  stateCheckList_sound 19 (by decide +kernel)
private theorem cert_StateId_20 : stateCheck 20=true :=
  stateCheckList_sound 20 (by decide +kernel)
private theorem cert_StateId_21 : stateCheck 21=true :=
  stateCheckList_sound 21 (by decide +kernel)
private theorem cert_StateId_22 : stateCheck 22=true :=
  stateCheckList_sound 22 (by decide +kernel)
private theorem cert_StateId_23 : stateCheck 23=true :=
  stateCheckList_sound 23 (by decide +kernel)
private theorem cert_StateId_24 : stateCheck 24=true :=
  stateCheckList_sound 24 (by decide +kernel)
private theorem cert_StateId_25 : stateCheck 25=true :=
  stateCheckList_sound 25 (by decide +kernel)
private theorem cert_StateId_26 : stateCheck 26=true :=
  stateCheckList_sound 26 (by decide +kernel)
private theorem cert_StateId_27 : stateCheck 27=true :=
  stateCheckList_sound 27 (by decide +kernel)
private theorem cert_StateId_28 : stateCheck 28=true :=
  stateCheckList_sound 28 (by decide +kernel)
private theorem cert_StateId_29 : stateCheck 29=true :=
  stateCheckList_sound 29 (by decide +kernel)
private theorem cert_StateId_30 : stateCheck 30=true :=
  stateCheckList_sound 30 (by decide +kernel)
private theorem cert_StateId_31 : stateCheck 31=true :=
  stateCheckList_sound 31 (by decide +kernel)
private theorem cert_StateId_32 : stateCheck 32=true :=
  stateCheckList_sound 32 (by decide +kernel)
private theorem cert_StateId_33 : stateCheck 33=true :=
  stateCheckList_sound 33 (by decide +kernel)
private theorem cert_StateId_34 : stateCheck 34=true :=
  stateCheckList_sound 34 (by decide +kernel)
private theorem cert_StateId_35 : stateCheck 35=true :=
  stateCheckList_sound 35 (by decide +kernel)
private theorem cert_StateId_36 : stateCheck 36=true :=
  stateCheckList_sound 36 (by decide +kernel)
private theorem cert_StateId_37 : stateCheck 37=true :=
  stateCheckList_sound 37 (by decide +kernel)
private theorem cert_StateId_38 : stateCheck 38=true :=
  stateCheckList_sound 38 (by decide +kernel)
private theorem cert_StateId_39 : stateCheck 39=true :=
  stateCheckList_sound 39 (by decide +kernel)
private theorem cert_StateId_40 : stateCheck 40=true :=
  stateCheckList_sound 40 (by decide +kernel)
private theorem cert_StateId_41 : stateCheck 41=true :=
  stateCheckList_sound 41 (by decide +kernel)
private theorem cert_StateId_42 : stateCheck 42=true :=
  stateCheckList_sound 42 (by decide +kernel)
private theorem cert_StateId_43 : stateCheck 43=true :=
  stateCheckList_sound 43 (by decide +kernel)
private theorem cert_StateId_44 : stateCheck 44=true :=
  stateCheckList_sound 44 (by decide +kernel)
private theorem cert_StateId_45 : stateCheck 45=true :=
  stateCheckList_sound 45 (by decide +kernel)
private theorem cert_StateId_46 : stateCheck 46=true :=
  stateCheckList_sound 46 (by decide +kernel)
private theorem cert_StateId_47 : stateCheck 47=true :=
  stateCheckList_sound 47 (by decide +kernel)
private theorem cert_StateId_48 : stateCheck 48=true :=
  stateCheckList_sound 48 (by decide +kernel)
private theorem cert_StateId_49 : stateCheck 49=true :=
  stateCheckList_sound 49 (by decide +kernel)
private theorem cert_StateId_50 : stateCheck 50=true :=
  stateCheckList_sound 50 (by decide +kernel)
private theorem cert_StateId_51 : stateCheck 51=true :=
  stateCheckList_sound 51 (by decide +kernel)
private theorem cert_StateId_52 : stateCheck 52=true :=
  stateCheckList_sound 52 (by decide +kernel)
private theorem cert_StateId_53 : stateCheck 53=true :=
  stateCheckList_sound 53 (by decide +kernel)
private theorem cert_StateId_54 : stateCheck 54=true :=
  stateCheckList_sound 54 (by decide +kernel)
private theorem cert_StateId_55 : stateCheck 55=true :=
  stateCheckList_sound 55 (by decide +kernel)
private theorem cert_StateId_56 : stateCheck 56=true :=
  stateCheckList_sound 56 (by decide +kernel)
private theorem cert_StateId_57 : stateCheck 57=true :=
  stateCheckList_sound 57 (by decide +kernel)
private theorem cert_StateId_58 : stateCheck 58=true :=
  stateCheckList_sound 58 (by decide +kernel)
private theorem cert_StateId_59 : stateCheck 59=true :=
  stateCheckList_sound 59 (by decide +kernel)
private theorem cert_StateId_60 : stateCheck 60=true :=
  stateCheckList_sound 60 (by decide +kernel)
private theorem cert_StateId_61 : stateCheck 61=true :=
  stateCheckList_sound 61 (by decide +kernel)
private theorem cert_StateId_62 : stateCheck 62=true :=
  stateCheckList_sound 62 (by decide +kernel)
private theorem cert_StateId_63 : stateCheck 63=true :=
  stateCheckList_sound 63 (by decide +kernel)
private theorem cert_StateId_64 : stateCheck 64=true :=
  stateCheckList_sound 64 (by decide +kernel)
private theorem cert_StateId_65 : stateCheck 65=true :=
  stateCheckList_sound 65 (by decide +kernel)
private theorem cert_StateId_66 : stateCheck 66=true :=
  stateCheckList_sound 66 (by decide +kernel)
private theorem cert_StateId_67 : stateCheck 67=true :=
  stateCheckList_sound 67 (by decide +kernel)
private theorem cert_StateId_68 : stateCheck 68=true :=
  stateCheckList_sound 68 (by decide +kernel)
private theorem cert_StateId_69 : stateCheck 69=true :=
  stateCheckList_sound 69 (by decide +kernel)
private theorem cert_StateId_70 : stateCheck 70=true :=
  stateCheckList_sound 70 (by decide +kernel)
private theorem cert_StateId_71 : stateCheck 71=true :=
  stateCheckList_sound 71 (by decide +kernel)
private theorem cert_StateId_72 : stateCheck 72=true :=
  stateCheckList_sound 72 (by decide +kernel)
private theorem cert_StateId_73 : stateCheck 73=true :=
  stateCheckList_sound 73 (by decide +kernel)
private theorem cert_StateId_74 : stateCheck 74=true :=
  stateCheckList_sound 74 (by decide +kernel)
private theorem cert_StateId_75 : stateCheck 75=true :=
  stateCheckList_sound 75 (by decide +kernel)
private theorem cert_StateId_76 : stateCheck 76=true :=
  stateCheckList_sound 76 (by decide +kernel)
private theorem cert_StateId_77 : stateCheck 77=true :=
  stateCheckList_sound 77 (by decide +kernel)
private theorem cert_StateId_78 : stateCheck 78=true :=
  stateCheckList_sound 78 (by decide +kernel)
private theorem cert_StateId_79 : stateCheck 79=true :=
  stateCheckList_sound 79 (by decide +kernel)
private theorem cert_StateId_80 : stateCheck 80=true :=
  stateCheckList_sound 80 (by decide +kernel)
private theorem cert_StateId_81 : stateCheck 81=true :=
  stateCheckList_sound 81 (by decide +kernel)
private theorem cert_StateId_82 : stateCheck 82=true :=
  stateCheckList_sound 82 (by decide +kernel)
private theorem cert_StateId_83 : stateCheck 83=true :=
  stateCheckList_sound 83 (by decide +kernel)
private theorem cert_StateId_84 : stateCheck 84=true :=
  stateCheckList_sound 84 (by decide +kernel)
private theorem cert_StateId_85 : stateCheck 85=true :=
  stateCheckList_sound 85 (by decide +kernel)
private theorem cert_StateId_86 : stateCheck 86=true :=
  stateCheckList_sound 86 (by decide +kernel)
private theorem cert_StateId_87 : stateCheck 87=true :=
  stateCheckList_sound 87 (by decide +kernel)
private theorem cert_StateId_88 : stateCheck 88=true :=
  stateCheckList_sound 88 (by decide +kernel)
private theorem cert_StateId_89 : stateCheck 89=true :=
  stateCheckList_sound 89 (by decide +kernel)
private theorem cert_StateId_90 : stateCheck 90=true :=
  stateCheckList_sound 90 (by decide +kernel)
private theorem cert_StateId_91 : stateCheck 91=true :=
  stateCheckList_sound 91 (by decide +kernel)
private theorem cert_StateId_92 : stateCheck 92=true :=
  stateCheckList_sound 92 (by decide +kernel)
private theorem cert_StateId_93 : stateCheck 93=true :=
  stateCheckList_sound 93 (by decide +kernel)
private theorem cert_StateId_94 : stateCheck 94=true :=
  stateCheckList_sound 94 (by decide +kernel)
private theorem cert_StateId_95 : stateCheck 95=true :=
  stateCheckList_sound 95 (by decide +kernel)
private theorem cert_StateId_96 : stateCheck 96=true :=
  stateCheckList_sound 96 (by decide +kernel)
private theorem cert_StateId_97 : stateCheck 97=true :=
  stateCheckList_sound 97 (by decide +kernel)
private theorem cert_StateId_98 : stateCheck 98=true :=
  stateCheckList_sound 98 (by decide +kernel)
private theorem cert_StateId_99 : stateCheck 99=true :=
  stateCheckList_sound 99 (by decide +kernel)
private theorem cert_StateId_100 : stateCheck 100=true :=
  stateCheckList_sound 100 (by decide +kernel)
private theorem cert_StateId_101 : stateCheck 101=true :=
  stateCheckList_sound 101 (by decide +kernel)
private theorem cert_StateId_102 : stateCheck 102=true :=
  stateCheckList_sound 102 (by decide +kernel)
private theorem cert_StateId_103 : stateCheck 103=true :=
  stateCheckList_sound 103 (by decide +kernel)
private theorem cert_StateId_104 : stateCheck 104=true :=
  stateCheckList_sound 104 (by decide +kernel)
private theorem cert_StateId_105 : stateCheck 105=true :=
  stateCheckList_sound 105 (by decide +kernel)
private theorem cert_StateId_106 : stateCheck 106=true :=
  stateCheckList_sound 106 (by decide +kernel)
private theorem cert_StateId_107 : stateCheck 107=true :=
  stateCheckList_sound 107 (by decide +kernel)
private theorem cert_StateId_108 : stateCheck 108=true :=
  stateCheckList_sound 108 (by decide +kernel)
private theorem cert_StateId_109 : stateCheck 109=true :=
  stateCheckList_sound 109 (by decide +kernel)
private theorem cert_StateId_110 : stateCheck 110=true :=
  stateCheckList_sound 110 (by decide +kernel)
private theorem cert_StateId_111 : stateCheck 111=true :=
  stateCheckList_sound 111 (by decide +kernel)
private theorem cert_StateId_112 : stateCheck 112=true :=
  stateCheckList_sound 112 (by decide +kernel)
private theorem cert_StateId_113 : stateCheck 113=true :=
  stateCheckList_sound 113 (by decide +kernel)
private theorem cert_StateId_114 : stateCheck 114=true :=
  stateCheckList_sound 114 (by decide +kernel)
private theorem cert_StateId_115 : stateCheck 115=true :=
  stateCheckList_sound 115 (by decide +kernel)
private theorem cert_StateId_116 : stateCheck 116=true :=
  stateCheckList_sound 116 (by decide +kernel)
private theorem cert_StateId_117 : stateCheck 117=true :=
  stateCheckList_sound 117 (by decide +kernel)
private theorem cert_StateId_118 : stateCheck 118=true :=
  stateCheckList_sound 118 (by decide +kernel)
private theorem cert_StateId_119 : stateCheck 119=true :=
  stateCheckList_sound 119 (by decide +kernel)
private theorem cert_StateId_120 : stateCheck 120=true :=
  stateCheckList_sound 120 (by decide +kernel)
private theorem cert_StateId_121 : stateCheck 121=true :=
  stateCheckList_sound 121 (by decide +kernel)
private theorem cert_StateId_122 : stateCheck 122=true :=
  stateCheckList_sound 122 (by decide +kernel)
private theorem cert_StateId_123 : stateCheck 123=true :=
  stateCheckList_sound 123 (by decide +kernel)
private theorem cert_StateId_124 : stateCheck 124=true :=
  stateCheckList_sound 124 (by decide +kernel)
private theorem cert_StateId_125 : stateCheck 125=true :=
  stateCheckList_sound 125 (by decide +kernel)
private theorem cert_StateId_126 : stateCheck 126=true :=
  stateCheckList_sound 126 (by decide +kernel)
private theorem cert_StateId_127 : stateCheck 127=true :=
  stateCheckList_sound 127 (by decide +kernel)
private theorem cert_StateId_128 : stateCheck 128=true :=
  stateCheckList_sound 128 (by decide +kernel)
private theorem cert_StateId_129 : stateCheck 129=true :=
  stateCheckList_sound 129 (by decide +kernel)
private theorem cert_StateId_130 : stateCheck 130=true :=
  stateCheckList_sound 130 (by decide +kernel)
private theorem cert_StateId_131 : stateCheck 131=true :=
  stateCheckList_sound 131 (by decide +kernel)
private theorem cert_StateId_132 : stateCheck 132=true :=
  stateCheckList_sound 132 (by decide +kernel)
private theorem cert_StateId_133 : stateCheck 133=true :=
  stateCheckList_sound 133 (by decide +kernel)
private theorem cert_StateId_134 : stateCheck 134=true :=
  stateCheckList_sound 134 (by decide +kernel)
private theorem cert_StateId_135 : stateCheck 135=true :=
  stateCheckList_sound 135 (by decide +kernel)
private theorem cert_StateId_136 : stateCheck 136=true :=
  stateCheckList_sound 136 (by decide +kernel)
private theorem cert_StateId_137 : stateCheck 137=true :=
  stateCheckList_sound 137 (by decide +kernel)
private theorem cert_StateId_138 : stateCheck 138=true :=
  stateCheckList_sound 138 (by decide +kernel)
private theorem cert_StateId_139 : stateCheck 139=true :=
  stateCheckList_sound 139 (by decide +kernel)
private theorem cert_StateId_140 : stateCheck 140=true :=
  stateCheckList_sound 140 (by decide +kernel)
private theorem cert_StateId_141 : stateCheck 141=true :=
  stateCheckList_sound 141 (by decide +kernel)
private theorem cert_StateId_142 : stateCheck 142=true :=
  stateCheckList_sound 142 (by decide +kernel)
private theorem cert_StateId_143 : stateCheck 143=true :=
  stateCheckList_sound 143 (by decide +kernel)
private theorem cert_StateId_144 : stateCheck 144=true :=
  stateCheckList_sound 144 (by decide +kernel)
private theorem cert_StateId_145 : stateCheck 145=true :=
  stateCheckList_sound 145 (by decide +kernel)
private theorem cert_StateId_146 : stateCheck 146=true :=
  stateCheckList_sound 146 (by decide +kernel)
private theorem cert_StateId_147 : stateCheck 147=true :=
  stateCheckList_sound 147 (by decide +kernel)
private theorem cert_StateId_148 : stateCheck 148=true :=
  stateCheckList_sound 148 (by decide +kernel)
private theorem cert_StateId_149 : stateCheck 149=true :=
  stateCheckList_sound 149 (by decide +kernel)
private theorem cert_StateId_150 : stateCheck 150=true :=
  stateCheckList_sound 150 (by decide +kernel)
private theorem cert_StateId_151 : stateCheck 151=true :=
  stateCheckList_sound 151 (by decide +kernel)
private theorem cert_StateId_152 : stateCheck 152=true :=
  stateCheckList_sound 152 (by decide +kernel)
private theorem cert_StateId_153 : stateCheck 153=true :=
  stateCheckList_sound 153 (by decide +kernel)
private theorem cert_StateId_154 : stateCheck 154=true :=
  stateCheckList_sound 154 (by decide +kernel)
private theorem cert_StateId_155 : stateCheck 155=true :=
  stateCheckList_sound 155 (by decide +kernel)
private theorem cert_StateId_156 : stateCheck 156=true :=
  stateCheckList_sound 156 (by decide +kernel)
private theorem cert_StateId_157 : stateCheck 157=true :=
  stateCheckList_sound 157 (by decide +kernel)
private theorem cert_StateId_158 : stateCheck 158=true :=
  stateCheckList_sound 158 (by decide +kernel)
private theorem cert_StateId_159 : stateCheck 159=true :=
  stateCheckList_sound 159 (by decide +kernel)
private theorem cert_StateId_160 : stateCheck 160=true :=
  stateCheckList_sound 160 (by decide +kernel)
private theorem cert_StateId_161 : stateCheck 161=true :=
  stateCheckList_sound 161 (by decide +kernel)
private theorem cert_StateId_162 : stateCheck 162=true :=
  stateCheckList_sound 162 (by decide +kernel)
private theorem cert_StateId_163 : stateCheck 163=true :=
  stateCheckList_sound 163 (by decide +kernel)
private theorem cert_StateId_164 : stateCheck 164=true :=
  stateCheckList_sound 164 (by decide +kernel)
private theorem cert_StateId_165 : stateCheck 165=true :=
  stateCheckList_sound 165 (by decide +kernel)
private theorem cert_StateId_166 : stateCheck 166=true :=
  stateCheckList_sound 166 (by decide +kernel)
private theorem cert_StateId_167 : stateCheck 167=true :=
  stateCheckList_sound 167 (by decide +kernel)
private theorem cert_StateId_168 : stateCheck 168=true :=
  stateCheckList_sound 168 (by decide +kernel)
private theorem cert_StateId_169 : stateCheck 169=true :=
  stateCheckList_sound 169 (by decide +kernel)
private theorem cert_StateId_170 : stateCheck 170=true :=
  stateCheckList_sound 170 (by decide +kernel)
private theorem cert_StateId_171 : stateCheck 171=true :=
  stateCheckList_sound 171 (by decide +kernel)
private theorem cert_StateId_172 : stateCheck 172=true :=
  stateCheckList_sound 172 (by decide +kernel)
private theorem cert_StateId_173 : stateCheck 173=true :=
  stateCheckList_sound 173 (by decide +kernel)
private theorem cert_StateId_174 : stateCheck 174=true :=
  stateCheckList_sound 174 (by decide +kernel)
private theorem cert_StateId_175 : stateCheck 175=true :=
  stateCheckList_sound 175 (by decide +kernel)
private theorem cert_StateId_176 : stateCheck 176=true :=
  stateCheckList_sound 176 (by decide +kernel)
private theorem cert_StateId_177 : stateCheck 177=true :=
  stateCheckList_sound 177 (by decide +kernel)
private theorem cert_StateId_178 : stateCheck 178=true :=
  stateCheckList_sound 178 (by decide +kernel)
private theorem cert_StateId_179 : stateCheck 179=true :=
  stateCheckList_sound 179 (by decide +kernel)
private theorem cert_StateId_180 : stateCheck 180=true :=
  stateCheckList_sound 180 (by decide +kernel)
private theorem cert_StateId_181 : stateCheck 181=true :=
  stateCheckList_sound 181 (by decide +kernel)
private theorem cert_StateId_182 : stateCheck 182=true :=
  stateCheckList_sound 182 (by decide +kernel)
private theorem cert_StateId_183 : stateCheck 183=true :=
  stateCheckList_sound 183 (by decide +kernel)
private theorem cert_StateId_184 : stateCheck 184=true :=
  stateCheckList_sound 184 (by decide +kernel)
private theorem cert_StateId_185 : stateCheck 185=true :=
  stateCheckList_sound 185 (by decide +kernel)
private theorem cert_StateId_186 : stateCheck 186=true :=
  stateCheckList_sound 186 (by decide +kernel)
private theorem cert_StateId_187 : stateCheck 187=true :=
  stateCheckList_sound 187 (by decide +kernel)
private theorem cert_StateId_188 : stateCheck 188=true :=
  stateCheckList_sound 188 (by decide +kernel)
private theorem cert_StateId_189 : stateCheck 189=true :=
  stateCheckList_sound 189 (by decide +kernel)
private theorem cert_StateId_190 : stateCheck 190=true :=
  stateCheckList_sound 190 (by decide +kernel)
private theorem cert_StateId_191 : stateCheck 191=true :=
  stateCheckList_sound 191 (by decide +kernel)
private theorem cert_StateId_192 : stateCheck 192=true :=
  stateCheckList_sound 192 (by decide +kernel)
private theorem cert_StateId_193 : stateCheck 193=true :=
  stateCheckList_sound 193 (by decide +kernel)
private theorem cert_StateId_194 : stateCheck 194=true :=
  stateCheckList_sound 194 (by decide +kernel)
private theorem cert_StateId_195 : stateCheck 195=true :=
  stateCheckList_sound 195 (by decide +kernel)
private theorem cert_StateId_196 : stateCheck 196=true :=
  stateCheckList_sound 196 (by decide +kernel)
private theorem cert_StateId_197 : stateCheck 197=true :=
  stateCheckList_sound 197 (by decide +kernel)
private theorem cert_StateId_198 : stateCheck 198=true :=
  stateCheckList_sound 198 (by decide +kernel)
private theorem cert_StateId_199 : stateCheck 199=true :=
  stateCheckList_sound 199 (by decide +kernel)
private theorem cert_StateId_200 : stateCheck 200=true :=
  stateCheckList_sound 200 (by decide +kernel)
private theorem cert_StateId_201 : stateCheck 201=true :=
  stateCheckList_sound 201 (by decide +kernel)
private theorem cert_StateId_202 : stateCheck 202=true :=
  stateCheckList_sound 202 (by decide +kernel)
private theorem cert_StateId_203 : stateCheck 203=true :=
  stateCheckList_sound 203 (by decide +kernel)
private theorem cert_StateId_204 : stateCheck 204=true :=
  stateCheckList_sound 204 (by decide +kernel)
private theorem cert_StateId_205 : stateCheck 205=true :=
  stateCheckList_sound 205 (by decide +kernel)
private theorem cert_StateId_206 : stateCheck 206=true :=
  stateCheckList_sound 206 (by decide +kernel)
private theorem cert_StateId_207 : stateCheck 207=true :=
  stateCheckList_sound 207 (by decide +kernel)
private theorem cert_StateId_208 : stateCheck 208=true :=
  stateCheckList_sound 208 (by decide +kernel)
private theorem cert_StateId_209 : stateCheck 209=true :=
  stateCheckList_sound 209 (by decide +kernel)
private theorem cert_StateId_210 : stateCheck 210=true :=
  stateCheckList_sound 210 (by decide +kernel)
private theorem cert_StateId_211 : stateCheck 211=true :=
  stateCheckList_sound 211 (by decide +kernel)
private theorem cert_StateId_212 : stateCheck 212=true :=
  stateCheckList_sound 212 (by decide +kernel)
private theorem cert_StateId_213 : stateCheck 213=true :=
  stateCheckList_sound 213 (by decide +kernel)
private theorem cert_StateId_214 : stateCheck 214=true :=
  stateCheckList_sound 214 (by decide +kernel)
private theorem cert_StateId_215 : stateCheck 215=true :=
  stateCheckList_sound 215 (by decide +kernel)
private theorem cert_StateId_216 : stateCheck 216=true :=
  stateCheckList_sound 216 (by decide +kernel)
private theorem cert_StateId_217 : stateCheck 217=true :=
  stateCheckList_sound 217 (by decide +kernel)
private theorem cert_StateId_218 : stateCheck 218=true :=
  stateCheckList_sound 218 (by decide +kernel)
private theorem cert_StateId_219 : stateCheck 219=true :=
  stateCheckList_sound 219 (by decide +kernel)
private theorem cert_StateId_220 : stateCheck 220=true :=
  stateCheckList_sound 220 (by decide +kernel)
private theorem cert_StateId_221 : stateCheck 221=true :=
  stateCheckList_sound 221 (by decide +kernel)
private theorem cert_StateId_222 : stateCheck 222=true :=
  stateCheckList_sound 222 (by decide +kernel)
private theorem cert_StateId_223 : stateCheck 223=true :=
  stateCheckList_sound 223 (by decide +kernel)
private theorem cert_StateId_224 : stateCheck 224=true :=
  stateCheckList_sound 224 (by decide +kernel)
private theorem cert_StateId_225 : stateCheck 225=true :=
  stateCheckList_sound 225 (by decide +kernel)
private theorem cert_StateId_226 : stateCheck 226=true :=
  stateCheckList_sound 226 (by decide +kernel)
private theorem cert_StateId_227 : stateCheck 227=true :=
  stateCheckList_sound 227 (by decide +kernel)
private theorem cert_StateId_228 : stateCheck 228=true :=
  stateCheckList_sound 228 (by decide +kernel)
private theorem cert_StateId_229 : stateCheck 229=true :=
  stateCheckList_sound 229 (by decide +kernel)
private theorem cert_StateId_230 : stateCheck 230=true :=
  stateCheckList_sound 230 (by decide +kernel)
private theorem cert_StateId_231 : stateCheck 231=true :=
  stateCheckList_sound 231 (by decide +kernel)
private theorem cert_StateId_232 : stateCheck 232=true :=
  stateCheckList_sound 232 (by decide +kernel)
private theorem cert_StateId_233 : stateCheck 233=true :=
  stateCheckList_sound 233 (by decide +kernel)
private theorem cert_StateId_234 : stateCheck 234=true :=
  stateCheckList_sound 234 (by decide +kernel)
private theorem cert_StateId_235 : stateCheck 235=true :=
  stateCheckList_sound 235 (by decide +kernel)
private theorem cert_StateId_236 : stateCheck 236=true :=
  stateCheckList_sound 236 (by decide +kernel)
private theorem cert_StateId_237 : stateCheck 237=true :=
  stateCheckList_sound 237 (by decide +kernel)
private theorem cert_StateId_238 : stateCheck 238=true :=
  stateCheckList_sound 238 (by decide +kernel)
private theorem cert_StateId_239 : stateCheck 239=true :=
  stateCheckList_sound 239 (by decide +kernel)
private theorem cert_StateId_240 : stateCheck 240=true :=
  stateCheckList_sound 240 (by decide +kernel)
private theorem cert_StateId_241 : stateCheck 241=true :=
  stateCheckList_sound 241 (by decide +kernel)
private theorem cert_StateId_242 : stateCheck 242=true :=
  stateCheckList_sound 242 (by decide +kernel)
private theorem cert_StateId_243 : stateCheck 243=true :=
  stateCheckList_sound 243 (by decide +kernel)
private theorem cert_StateId_244 : stateCheck 244=true :=
  stateCheckList_sound 244 (by decide +kernel)
private theorem cert_StateId_245 : stateCheck 245=true :=
  stateCheckList_sound 245 (by decide +kernel)
private theorem cert_StateId_246 : stateCheck 246=true :=
  stateCheckList_sound 246 (by decide +kernel)
private theorem cert_StateId_247 : stateCheck 247=true :=
  stateCheckList_sound 247 (by decide +kernel)
private theorem cert_StateId_248 : stateCheck 248=true :=
  stateCheckList_sound 248 (by decide +kernel)
private theorem cert_StateId_249 : stateCheck 249=true :=
  stateCheckList_sound 249 (by decide +kernel)
private theorem cert_StateId_250 : stateCheck 250=true :=
  stateCheckList_sound 250 (by decide +kernel)
private theorem cert_StateId_251 : stateCheck 251=true :=
  stateCheckList_sound 251 (by decide +kernel)
private theorem cert_StateId_252 : stateCheck 252=true :=
  stateCheckList_sound 252 (by decide +kernel)
private theorem cert_StateId_253 : stateCheck 253=true :=
  stateCheckList_sound 253 (by decide +kernel)
private theorem cert_StateId_254 : stateCheck 254=true :=
  stateCheckList_sound 254 (by decide +kernel)
private theorem cert_StateId_255 : stateCheck 255=true :=
  stateCheckList_sound 255 (by decide +kernel)
private theorem cert_StateId_256 : stateCheck 256=true :=
  stateCheckList_sound 256 (by decide +kernel)
private theorem cert_StateId_257 : stateCheck 257=true :=
  stateCheckList_sound 257 (by decide +kernel)
private theorem cert_StateId_258 : stateCheck 258=true :=
  stateCheckList_sound 258 (by decide +kernel)
private theorem cert_StateId_259 : stateCheck 259=true :=
  stateCheckList_sound 259 (by decide +kernel)
private theorem cert_StateId_260 : stateCheck 260=true :=
  stateCheckList_sound 260 (by decide +kernel)
private theorem cert_StateId_261 : stateCheck 261=true :=
  stateCheckList_sound 261 (by decide +kernel)
private theorem cert_StateId_262 : stateCheck 262=true :=
  stateCheckList_sound 262 (by decide +kernel)
private theorem cert_StateId_263 : stateCheck 263=true :=
  stateCheckList_sound 263 (by decide +kernel)
private theorem cert_StateId_264 : stateCheck 264=true :=
  stateCheckList_sound 264 (by decide +kernel)
private theorem cert_StateId_265 : stateCheck 265=true :=
  stateCheckList_sound 265 (by decide +kernel)
private theorem cert_StateId_266 : stateCheck 266=true :=
  stateCheckList_sound 266 (by decide +kernel)
private theorem cert_StateId_267 : stateCheck 267=true :=
  stateCheckList_sound 267 (by decide +kernel)
private theorem cert_StateId_268 : stateCheck 268=true :=
  stateCheckList_sound 268 (by decide +kernel)
private theorem cert_StateId_269 : stateCheck 269=true :=
  stateCheckList_sound 269 (by decide +kernel)
private theorem cert_StateId_270 : stateCheck 270=true :=
  stateCheckList_sound 270 (by decide +kernel)
private theorem cert_StateId_271 : stateCheck 271=true :=
  stateCheckList_sound 271 (by decide +kernel)
private theorem cert_StateId_272 : stateCheck 272=true :=
  stateCheckList_sound 272 (by decide +kernel)
private theorem cert_StateId_273 : stateCheck 273=true :=
  stateCheckList_sound 273 (by decide +kernel)
private theorem cert_StateId_274 : stateCheck 274=true :=
  stateCheckList_sound 274 (by decide +kernel)
private theorem cert_StateId_275 : stateCheck 275=true :=
  stateCheckList_sound 275 (by decide +kernel)
private theorem cert_StateId_276 : stateCheck 276=true :=
  stateCheckList_sound 276 (by decide +kernel)
private theorem cert_StateId_277 : stateCheck 277=true :=
  stateCheckList_sound 277 (by decide +kernel)
private theorem cert_StateId_278 : stateCheck 278=true :=
  stateCheckList_sound 278 (by decide +kernel)
private theorem cert_StateId_279 : stateCheck 279=true :=
  stateCheckList_sound 279 (by decide +kernel)
private theorem cert_StateId_280 : stateCheck 280=true :=
  stateCheckList_sound 280 (by decide +kernel)
private theorem cert_StateId_281 : stateCheck 281=true :=
  stateCheckList_sound 281 (by decide +kernel)
private theorem cert_StateId_282 : stateCheck 282=true :=
  stateCheckList_sound 282 (by decide +kernel)
private theorem cert_StateId_283 : stateCheck 283=true :=
  stateCheckList_sound 283 (by decide +kernel)
private theorem cert_StateId_284 : stateCheck 284=true :=
  stateCheckList_sound 284 (by decide +kernel)
private theorem cert_StateId_285 : stateCheck 285=true :=
  stateCheckList_sound 285 (by decide +kernel)
private theorem cert_StateId_286 : stateCheck 286=true :=
  stateCheckList_sound 286 (by decide +kernel)
private theorem cert_StateId_287 : stateCheck 287=true :=
  stateCheckList_sound 287 (by decide +kernel)
private theorem cert_StateId_288 : stateCheck 288=true :=
  stateCheckList_sound 288 (by decide +kernel)
private theorem cert_StateId_289 : stateCheck 289=true :=
  stateCheckList_sound 289 (by decide +kernel)
private theorem cert_StateId_290 : stateCheck 290=true :=
  stateCheckList_sound 290 (by decide +kernel)
private theorem cert_StateId_291 : stateCheck 291=true :=
  stateCheckList_sound 291 (by decide +kernel)
private theorem cert_StateId_292 : stateCheck 292=true :=
  stateCheckList_sound 292 (by decide +kernel)
private theorem cert_StateId_293 : stateCheck 293=true :=
  stateCheckList_sound 293 (by decide +kernel)
private theorem cert_StateId_294 : stateCheck 294=true :=
  stateCheckList_sound 294 (by decide +kernel)
private theorem cert_StateId_295 : stateCheck 295=true :=
  stateCheckList_sound 295 (by decide +kernel)
private theorem cert_StateId_296 : stateCheck 296=true :=
  stateCheckList_sound 296 (by decide +kernel)
private theorem cert_StateId_297 : stateCheck 297=true :=
  stateCheckList_sound 297 (by decide +kernel)
private theorem cert_StateId_298 : stateCheck 298=true :=
  stateCheckList_sound 298 (by decide +kernel)
private theorem cert_StateId_299 : stateCheck 299=true :=
  stateCheckList_sound 299 (by decide +kernel)
private theorem cert_StateId_300 : stateCheck 300=true :=
  stateCheckList_sound 300 (by decide +kernel)
private theorem cert_StateId_301 : stateCheck 301=true :=
  stateCheckList_sound 301 (by decide +kernel)
private theorem cert_StateId_302 : stateCheck 302=true :=
  stateCheckList_sound 302 (by decide +kernel)
private theorem cert_StateId_303 : stateCheck 303=true :=
  stateCheckList_sound 303 (by decide +kernel)
private theorem cert_StateId_304 : stateCheck 304=true :=
  stateCheckList_sound 304 (by decide +kernel)
private theorem cert_StateId_305 : stateCheck 305=true :=
  stateCheckList_sound 305 (by decide +kernel)
private theorem cert_StateId_306 : stateCheck 306=true :=
  stateCheckList_sound 306 (by decide +kernel)
private theorem cert_StateId_307 : stateCheck 307=true :=
  stateCheckList_sound 307 (by decide +kernel)
private theorem cert_StateId_308 : stateCheck 308=true :=
  stateCheckList_sound 308 (by decide +kernel)
private theorem cert_StateId_309 : stateCheck 309=true :=
  stateCheckList_sound 309 (by decide +kernel)
private theorem cert_StateId_310 : stateCheck 310=true :=
  stateCheckList_sound 310 (by decide +kernel)
private theorem cert_StateId_311 : stateCheck 311=true :=
  stateCheckList_sound 311 (by decide +kernel)
private theorem cert_StateId_312 : stateCheck 312=true :=
  stateCheckList_sound 312 (by decide +kernel)
private theorem cert_StateId_313 : stateCheck 313=true :=
  stateCheckList_sound 313 (by decide +kernel)
private theorem cert_StateId_314 : stateCheck 314=true :=
  stateCheckList_sound 314 (by decide +kernel)
private theorem cert_StateId_315 : stateCheck 315=true :=
  stateCheckList_sound 315 (by decide +kernel)
private theorem cert_StateId_316 : stateCheck 316=true :=
  stateCheckList_sound 316 (by decide +kernel)
private theorem cert_StateId_317 : stateCheck 317=true :=
  stateCheckList_sound 317 (by decide +kernel)
private theorem cert_StateId_318 : stateCheck 318=true :=
  stateCheckList_sound 318 (by decide +kernel)
private theorem cert_StateId_319 : stateCheck 319=true :=
  stateCheckList_sound 319 (by decide +kernel)
private theorem cert_StateId_320 : stateCheck 320=true :=
  stateCheckList_sound 320 (by decide +kernel)
private theorem cert_StateId_321 : stateCheck 321=true :=
  stateCheckList_sound 321 (by decide +kernel)
private theorem cert_StateId_322 : stateCheck 322=true :=
  stateCheckList_sound 322 (by decide +kernel)
private theorem cert_StateId_323 : stateCheck 323=true :=
  stateCheckList_sound 323 (by decide +kernel)
private theorem cert_StateId_324 : stateCheck 324=true :=
  stateCheckList_sound 324 (by decide +kernel)
private theorem cert_StateId_325 : stateCheck 325=true :=
  stateCheckList_sound 325 (by decide +kernel)
private theorem cert_StateId_326 : stateCheck 326=true :=
  stateCheckList_sound 326 (by decide +kernel)
private theorem cert_StateId_327 : stateCheck 327=true :=
  stateCheckList_sound 327 (by decide +kernel)
private theorem cert_StateId_328 : stateCheck 328=true :=
  stateCheckList_sound 328 (by decide +kernel)
private theorem cert_StateId_329 : stateCheck 329=true :=
  stateCheckList_sound 329 (by decide +kernel)
private theorem cert_StateId_330 : stateCheck 330=true :=
  stateCheckList_sound 330 (by decide +kernel)
private theorem cert_StateId_331 : stateCheck 331=true :=
  stateCheckList_sound 331 (by decide +kernel)
private theorem cert_StateId_332 : stateCheck 332=true :=
  stateCheckList_sound 332 (by decide +kernel)
private theorem cert_StateId_333 : stateCheck 333=true :=
  stateCheckList_sound 333 (by decide +kernel)
private theorem cert_StateId_334 : stateCheck 334=true :=
  stateCheckList_sound 334 (by decide +kernel)
private theorem cert_StateId_335 : stateCheck 335=true :=
  stateCheckList_sound 335 (by decide +kernel)
private theorem cert_StateId_336 : stateCheck 336=true :=
  stateCheckList_sound 336 (by decide +kernel)
private theorem cert_StateId_337 : stateCheck 337=true :=
  stateCheckList_sound 337 (by decide +kernel)
private theorem cert_StateId_338 : stateCheck 338=true :=
  stateCheckList_sound 338 (by decide +kernel)
private theorem cert_StateId_339 : stateCheck 339=true :=
  stateCheckList_sound 339 (by decide +kernel)
private theorem cert_StateId_340 : stateCheck 340=true :=
  stateCheckList_sound 340 (by decide +kernel)
private theorem cert_StateId_341 : stateCheck 341=true :=
  stateCheckList_sound 341 (by decide +kernel)
private theorem cert_StateId_342 : stateCheck 342=true :=
  stateCheckList_sound 342 (by decide +kernel)
private theorem cert_StateId_343 : stateCheck 343=true :=
  stateCheckList_sound 343 (by decide +kernel)
private theorem cert_StateId_344 : stateCheck 344=true :=
  stateCheckList_sound 344 (by decide +kernel)
private theorem cert_StateId_345 : stateCheck 345=true :=
  stateCheckList_sound 345 (by decide +kernel)
private theorem cert_StateId_346 : stateCheck 346=true :=
  stateCheckList_sound 346 (by decide +kernel)
private theorem cert_StateId_347 : stateCheck 347=true :=
  stateCheckList_sound 347 (by decide +kernel)
private theorem cert_StateId_348 : stateCheck 348=true :=
  stateCheckList_sound 348 (by decide +kernel)
private theorem cert_StateId_349 : stateCheck 349=true :=
  stateCheckList_sound 349 (by decide +kernel)
private theorem cert_StateId_350 : stateCheck 350=true :=
  stateCheckList_sound 350 (by decide +kernel)
private theorem cert_StateId_351 : stateCheck 351=true :=
  stateCheckList_sound 351 (by decide +kernel)
private theorem cert_StateId_352 : stateCheck 352=true :=
  stateCheckList_sound 352 (by decide +kernel)
private theorem cert_StateId_353 : stateCheck 353=true :=
  stateCheckList_sound 353 (by decide +kernel)
private theorem cert_StateId_354 : stateCheck 354=true :=
  stateCheckList_sound 354 (by decide +kernel)
private theorem cert_StateId_355 : stateCheck 355=true :=
  stateCheckList_sound 355 (by decide +kernel)
private theorem cert_StateId_356 : stateCheck 356=true :=
  stateCheckList_sound 356 (by decide +kernel)
private theorem cert_StateId_357 : stateCheck 357=true :=
  stateCheckList_sound 357 (by decide +kernel)
private theorem cert_StateId_358 : stateCheck 358=true :=
  stateCheckList_sound 358 (by decide +kernel)
private theorem cert_StateId_359 : stateCheck 359=true :=
  stateCheckList_sound 359 (by decide +kernel)
private theorem cert_StateId_360 : stateCheck 360=true :=
  stateCheckList_sound 360 (by decide +kernel)
private theorem cert_StateId_361 : stateCheck 361=true :=
  stateCheckList_sound 361 (by decide +kernel)
private theorem cert_StateId_362 : stateCheck 362=true :=
  stateCheckList_sound 362 (by decide +kernel)
private theorem cert_StateId_363 : stateCheck 363=true :=
  stateCheckList_sound 363 (by decide +kernel)
private theorem cert_StateId_364 : stateCheck 364=true :=
  stateCheckList_sound 364 (by decide +kernel)
private theorem cert_StateId_365 : stateCheck 365=true :=
  stateCheckList_sound 365 (by decide +kernel)
private theorem cert_StateId_366 : stateCheck 366=true :=
  stateCheckList_sound 366 (by decide +kernel)
private theorem cert_StateId_367 : stateCheck 367=true :=
  stateCheckList_sound 367 (by decide +kernel)
private theorem cert_StateId_368 : stateCheck 368=true :=
  stateCheckList_sound 368 (by decide +kernel)
private theorem cert_StateId_369 : stateCheck 369=true :=
  stateCheckList_sound 369 (by decide +kernel)
private theorem cert_StateId_370 : stateCheck 370=true :=
  stateCheckList_sound 370 (by decide +kernel)
private theorem cert_StateId_371 : stateCheck 371=true :=
  stateCheckList_sound 371 (by decide +kernel)
private theorem cert_StateId_372 : stateCheck 372=true :=
  stateCheckList_sound 372 (by decide +kernel)
private theorem cert_StateId_373 : stateCheck 373=true :=
  stateCheckList_sound 373 (by decide +kernel)
private theorem cert_StateId_374 : stateCheck 374=true :=
  stateCheckList_sound 374 (by decide +kernel)

private theorem all_states (i : StateId) : stateCheck i=true := by
  fin_cases i
  · exact cert_StateId_0
  · exact cert_StateId_1
  · exact cert_StateId_2
  · exact cert_StateId_3
  · exact cert_StateId_4
  · exact cert_StateId_5
  · exact cert_StateId_6
  · exact cert_StateId_7
  · exact cert_StateId_8
  · exact cert_StateId_9
  · exact cert_StateId_10
  · exact cert_StateId_11
  · exact cert_StateId_12
  · exact cert_StateId_13
  · exact cert_StateId_14
  · exact cert_StateId_15
  · exact cert_StateId_16
  · exact cert_StateId_17
  · exact cert_StateId_18
  · exact cert_StateId_19
  · exact cert_StateId_20
  · exact cert_StateId_21
  · exact cert_StateId_22
  · exact cert_StateId_23
  · exact cert_StateId_24
  · exact cert_StateId_25
  · exact cert_StateId_26
  · exact cert_StateId_27
  · exact cert_StateId_28
  · exact cert_StateId_29
  · exact cert_StateId_30
  · exact cert_StateId_31
  · exact cert_StateId_32
  · exact cert_StateId_33
  · exact cert_StateId_34
  · exact cert_StateId_35
  · exact cert_StateId_36
  · exact cert_StateId_37
  · exact cert_StateId_38
  · exact cert_StateId_39
  · exact cert_StateId_40
  · exact cert_StateId_41
  · exact cert_StateId_42
  · exact cert_StateId_43
  · exact cert_StateId_44
  · exact cert_StateId_45
  · exact cert_StateId_46
  · exact cert_StateId_47
  · exact cert_StateId_48
  · exact cert_StateId_49
  · exact cert_StateId_50
  · exact cert_StateId_51
  · exact cert_StateId_52
  · exact cert_StateId_53
  · exact cert_StateId_54
  · exact cert_StateId_55
  · exact cert_StateId_56
  · exact cert_StateId_57
  · exact cert_StateId_58
  · exact cert_StateId_59
  · exact cert_StateId_60
  · exact cert_StateId_61
  · exact cert_StateId_62
  · exact cert_StateId_63
  · exact cert_StateId_64
  · exact cert_StateId_65
  · exact cert_StateId_66
  · exact cert_StateId_67
  · exact cert_StateId_68
  · exact cert_StateId_69
  · exact cert_StateId_70
  · exact cert_StateId_71
  · exact cert_StateId_72
  · exact cert_StateId_73
  · exact cert_StateId_74
  · exact cert_StateId_75
  · exact cert_StateId_76
  · exact cert_StateId_77
  · exact cert_StateId_78
  · exact cert_StateId_79
  · exact cert_StateId_80
  · exact cert_StateId_81
  · exact cert_StateId_82
  · exact cert_StateId_83
  · exact cert_StateId_84
  · exact cert_StateId_85
  · exact cert_StateId_86
  · exact cert_StateId_87
  · exact cert_StateId_88
  · exact cert_StateId_89
  · exact cert_StateId_90
  · exact cert_StateId_91
  · exact cert_StateId_92
  · exact cert_StateId_93
  · exact cert_StateId_94
  · exact cert_StateId_95
  · exact cert_StateId_96
  · exact cert_StateId_97
  · exact cert_StateId_98
  · exact cert_StateId_99
  · exact cert_StateId_100
  · exact cert_StateId_101
  · exact cert_StateId_102
  · exact cert_StateId_103
  · exact cert_StateId_104
  · exact cert_StateId_105
  · exact cert_StateId_106
  · exact cert_StateId_107
  · exact cert_StateId_108
  · exact cert_StateId_109
  · exact cert_StateId_110
  · exact cert_StateId_111
  · exact cert_StateId_112
  · exact cert_StateId_113
  · exact cert_StateId_114
  · exact cert_StateId_115
  · exact cert_StateId_116
  · exact cert_StateId_117
  · exact cert_StateId_118
  · exact cert_StateId_119
  · exact cert_StateId_120
  · exact cert_StateId_121
  · exact cert_StateId_122
  · exact cert_StateId_123
  · exact cert_StateId_124
  · exact cert_StateId_125
  · exact cert_StateId_126
  · exact cert_StateId_127
  · exact cert_StateId_128
  · exact cert_StateId_129
  · exact cert_StateId_130
  · exact cert_StateId_131
  · exact cert_StateId_132
  · exact cert_StateId_133
  · exact cert_StateId_134
  · exact cert_StateId_135
  · exact cert_StateId_136
  · exact cert_StateId_137
  · exact cert_StateId_138
  · exact cert_StateId_139
  · exact cert_StateId_140
  · exact cert_StateId_141
  · exact cert_StateId_142
  · exact cert_StateId_143
  · exact cert_StateId_144
  · exact cert_StateId_145
  · exact cert_StateId_146
  · exact cert_StateId_147
  · exact cert_StateId_148
  · exact cert_StateId_149
  · exact cert_StateId_150
  · exact cert_StateId_151
  · exact cert_StateId_152
  · exact cert_StateId_153
  · exact cert_StateId_154
  · exact cert_StateId_155
  · exact cert_StateId_156
  · exact cert_StateId_157
  · exact cert_StateId_158
  · exact cert_StateId_159
  · exact cert_StateId_160
  · exact cert_StateId_161
  · exact cert_StateId_162
  · exact cert_StateId_163
  · exact cert_StateId_164
  · exact cert_StateId_165
  · exact cert_StateId_166
  · exact cert_StateId_167
  · exact cert_StateId_168
  · exact cert_StateId_169
  · exact cert_StateId_170
  · exact cert_StateId_171
  · exact cert_StateId_172
  · exact cert_StateId_173
  · exact cert_StateId_174
  · exact cert_StateId_175
  · exact cert_StateId_176
  · exact cert_StateId_177
  · exact cert_StateId_178
  · exact cert_StateId_179
  · exact cert_StateId_180
  · exact cert_StateId_181
  · exact cert_StateId_182
  · exact cert_StateId_183
  · exact cert_StateId_184
  · exact cert_StateId_185
  · exact cert_StateId_186
  · exact cert_StateId_187
  · exact cert_StateId_188
  · exact cert_StateId_189
  · exact cert_StateId_190
  · exact cert_StateId_191
  · exact cert_StateId_192
  · exact cert_StateId_193
  · exact cert_StateId_194
  · exact cert_StateId_195
  · exact cert_StateId_196
  · exact cert_StateId_197
  · exact cert_StateId_198
  · exact cert_StateId_199
  · exact cert_StateId_200
  · exact cert_StateId_201
  · exact cert_StateId_202
  · exact cert_StateId_203
  · exact cert_StateId_204
  · exact cert_StateId_205
  · exact cert_StateId_206
  · exact cert_StateId_207
  · exact cert_StateId_208
  · exact cert_StateId_209
  · exact cert_StateId_210
  · exact cert_StateId_211
  · exact cert_StateId_212
  · exact cert_StateId_213
  · exact cert_StateId_214
  · exact cert_StateId_215
  · exact cert_StateId_216
  · exact cert_StateId_217
  · exact cert_StateId_218
  · exact cert_StateId_219
  · exact cert_StateId_220
  · exact cert_StateId_221
  · exact cert_StateId_222
  · exact cert_StateId_223
  · exact cert_StateId_224
  · exact cert_StateId_225
  · exact cert_StateId_226
  · exact cert_StateId_227
  · exact cert_StateId_228
  · exact cert_StateId_229
  · exact cert_StateId_230
  · exact cert_StateId_231
  · exact cert_StateId_232
  · exact cert_StateId_233
  · exact cert_StateId_234
  · exact cert_StateId_235
  · exact cert_StateId_236
  · exact cert_StateId_237
  · exact cert_StateId_238
  · exact cert_StateId_239
  · exact cert_StateId_240
  · exact cert_StateId_241
  · exact cert_StateId_242
  · exact cert_StateId_243
  · exact cert_StateId_244
  · exact cert_StateId_245
  · exact cert_StateId_246
  · exact cert_StateId_247
  · exact cert_StateId_248
  · exact cert_StateId_249
  · exact cert_StateId_250
  · exact cert_StateId_251
  · exact cert_StateId_252
  · exact cert_StateId_253
  · exact cert_StateId_254
  · exact cert_StateId_255
  · exact cert_StateId_256
  · exact cert_StateId_257
  · exact cert_StateId_258
  · exact cert_StateId_259
  · exact cert_StateId_260
  · exact cert_StateId_261
  · exact cert_StateId_262
  · exact cert_StateId_263
  · exact cert_StateId_264
  · exact cert_StateId_265
  · exact cert_StateId_266
  · exact cert_StateId_267
  · exact cert_StateId_268
  · exact cert_StateId_269
  · exact cert_StateId_270
  · exact cert_StateId_271
  · exact cert_StateId_272
  · exact cert_StateId_273
  · exact cert_StateId_274
  · exact cert_StateId_275
  · exact cert_StateId_276
  · exact cert_StateId_277
  · exact cert_StateId_278
  · exact cert_StateId_279
  · exact cert_StateId_280
  · exact cert_StateId_281
  · exact cert_StateId_282
  · exact cert_StateId_283
  · exact cert_StateId_284
  · exact cert_StateId_285
  · exact cert_StateId_286
  · exact cert_StateId_287
  · exact cert_StateId_288
  · exact cert_StateId_289
  · exact cert_StateId_290
  · exact cert_StateId_291
  · exact cert_StateId_292
  · exact cert_StateId_293
  · exact cert_StateId_294
  · exact cert_StateId_295
  · exact cert_StateId_296
  · exact cert_StateId_297
  · exact cert_StateId_298
  · exact cert_StateId_299
  · exact cert_StateId_300
  · exact cert_StateId_301
  · exact cert_StateId_302
  · exact cert_StateId_303
  · exact cert_StateId_304
  · exact cert_StateId_305
  · exact cert_StateId_306
  · exact cert_StateId_307
  · exact cert_StateId_308
  · exact cert_StateId_309
  · exact cert_StateId_310
  · exact cert_StateId_311
  · exact cert_StateId_312
  · exact cert_StateId_313
  · exact cert_StateId_314
  · exact cert_StateId_315
  · exact cert_StateId_316
  · exact cert_StateId_317
  · exact cert_StateId_318
  · exact cert_StateId_319
  · exact cert_StateId_320
  · exact cert_StateId_321
  · exact cert_StateId_322
  · exact cert_StateId_323
  · exact cert_StateId_324
  · exact cert_StateId_325
  · exact cert_StateId_326
  · exact cert_StateId_327
  · exact cert_StateId_328
  · exact cert_StateId_329
  · exact cert_StateId_330
  · exact cert_StateId_331
  · exact cert_StateId_332
  · exact cert_StateId_333
  · exact cert_StateId_334
  · exact cert_StateId_335
  · exact cert_StateId_336
  · exact cert_StateId_337
  · exact cert_StateId_338
  · exact cert_StateId_339
  · exact cert_StateId_340
  · exact cert_StateId_341
  · exact cert_StateId_342
  · exact cert_StateId_343
  · exact cert_StateId_344
  · exact cert_StateId_345
  · exact cert_StateId_346
  · exact cert_StateId_347
  · exact cert_StateId_348
  · exact cert_StateId_349
  · exact cert_StateId_350
  · exact cert_StateId_351
  · exact cert_StateId_352
  · exact cert_StateId_353
  · exact cert_StateId_354
  · exact cert_StateId_355
  · exact cert_StateId_356
  · exact cert_StateId_357
  · exact cert_StateId_358
  · exact cert_StateId_359
  · exact cert_StateId_360
  · exact cert_StateId_361
  · exact cert_StateId_362
  · exact cert_StateId_363
  · exact cert_StateId_364
  · exact cert_StateId_365
  · exact cert_StateId_366
  · exact cert_StateId_367
  · exact cert_StateId_368
  · exact cert_StateId_369
  · exact cert_StateId_370
  · exact cert_StateId_371
  · exact cert_StateId_372
  · exact cert_StateId_373
  · exact cert_StateId_374

private theorem state_sound (s : StateId) : kind s≤3 ∧ badRank s≤4 ∧ fullRank s≤4 ∧
    (kind s=3 → 0<badRank s) ∧ (kind s=1 → 0<fullRank s) ∧
    ∀ e : Fin 7, edgeSource e=sourceColour (context s) → CorrectChild s e :=
  of_decide_eq_true (all_states s)

theorem root_checked : ∀ c : Context, context (rootState c)=c ∧
    ∀ v : Neighbour, active c v=true → (flag (rootState c) v=true ↔ v≠(18,sourceColour c)) := by
  decide +kernel

theorem zero_carry_iff : ∀ k : Fin 37, Kernel.carryVector k=0 ↔ k=18 := by decide +kernel

private theorem equality_self (z : Z4) (i : Colour) (v : Neighbour) :
    wPlacement z v=(z,i) ↔ v=(18,i) := by
  constructor
  · intro h
    have e : z+Kernel.carryVector v.1=z := congrArg Prod.fst h
    have ev : Kernel.carryVector v.1=0 := add_left_cancel (show z+Kernel.carryVector v.1=z+0 by rwa [add_zero])
    have ei : v.2 = i := congrArg (fun q : Z4 × Colour => q.2) h
    exact Prod.ext ((zero_carry_iff _).mp ev) ei
  · rintro rfl
    simp [wPlacement,(zero_carry_iff 18).mpr rfl]

structure Describes (root : R148LiteralMacroVertexOracle.Address) (n : ℕ)
    (p : R148LiteralMacroVertexOracle.Address) (s : StateId) : Prop where
  colour : p.2=sourceColour (context s)
  height_mem : InInterval (context s) (height p.1)
  descendant : p∈tiles root n
  outside : ∀ v : Neighbour, active (context s) v=true →
    (flag s v=true ↔ wPlacement p.1 v∉tiles root n)

theorem initial (root : R148LiteralMacroVertexOracle.Address) (c : Context)
    (hc : sourceColour c=root.2) (hv : InInterval c (height root.1)) :
    Describes root 0 root (rootState c) := by
  have ec := (root_checked c).1
  refine ⟨by rw [ec,hc],by rwa [ec],by simp [tiles],?_⟩
  intro v ha
  rw [ec] at ha
  rw [(root_checked c).2 v ha,hc]
  change (v≠(18,root.2)) ↔ wPlacement root.1 v∉({root}:Finset _)
  rw [Finset.mem_singleton]
  simpa only [Prod.mk.eta] using (not_congr (equality_self root.1 root.2 v)).symm

theorem extend {root p : R148LiteralMacroVertexOracle.Address} {n : ℕ} {s : StateId}
    (hr : ValidFacet root.1 root.2) (hs : Describes root n p s)
    (e : Fin 7) (he : edgeSource e=p.2) :
    Describes root (n+1) (step p.1 e,edgeTarget e) (childState s e) := by
  let r := ruleIndex (context s) e
  have hsrc : edgeSource e=sourceColour (context s) := he.trans hs.colour
  obtain ⟨src,er⟩ := rule_binds (context s) e hsrc
  have src_r : source r = context s := src
  have hc := (state_sound s).2.2.2.2.2 e hsrc
  have target_eq : context (childState s e)=target r := hc.1
  have hv : InInterval (source r) (height p.1) := by
    rw [src_r]
    exact hs.height_mem
  have hcol : edgeTarget e=sourceColour (context (childState s e)) := by
    rw [target_eq,←er]
    exact (colours _).2
  have ht : InInterval (context (childState s e)) (height (step p.1 e)) := by
    rw [target_eq,height_step,←er]
    exact next_height r _ hv
  have hm : (step p.1 e,edgeTarget e) ∈ tiles root (n+1) := by
    exact Finset.mem_biUnion.mpr ⟨p,hs.descendant,(mem_outgoing_iff _ _).mpr ⟨e,he,rfl⟩⟩
  refine ⟨hcol,ht,hm,?_⟩
  intro v ha
  rw [target_eq] at ha
  obtain ⟨w,hw,ew⟩ := every_neighbour r v ha
  have hflags : flag (childState s e) w.1=flag s w.2.1 := hc.2.1 w hw
  have prop := witness_sound r w hw
  have oldactive : active (context s) w.2.1=true := by
    rw [← src_r]
    exact prop.2.1
  have mem := step_mem_iff root n hr (wPlacement p.1 w.2.1).1 w.2.2 (old_valid r w hw p.1 hv)
  rw [absolute_step r w hw p.1,er,prop.2.2.1] at mem
  rw [←ew,hflags,hs.outside w.2.1 oldactive]
  exact not_congr mem.symm

/-- Root initialisation and propagation cover every actual literal descendant. -/
theorem registered_descendant (root : R148LiteralMacroVertexOracle.Address) (hr : ValidFacet root.1 root.2) :
    ∀ n (p : R148LiteralMacroVertexOracle.Address), p∈tiles root n → ∃ s, Describes root n p s := by
  intro n
  induction n with
  | zero =>
    intro p hp
    have e : p=root := by simpa [tiles] using hp
    subst p
    obtain ⟨c,hc,hv⟩ := intervals_cover _ _ hr
    exact ⟨rootState c,initial root c hc hv⟩
  | succ n ih =>
    intro p hp
    obtain ⟨q,hq,hw⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨e,he,ep⟩ := (mem_outgoing_iff _ _).mp hw
    obtain ⟨s,hs⟩ := ih q hq
    subst p
    exact ⟨_,extend hr hs e he⟩

def MarkStep (s t : StateId) : Prop :=
  ∃ e : Fin 7, edgeSource e=sourceColour (context s) ∧ childState s e=t

private theorem full_before {s t : StateId} (h : MarkStep s t) (ht : kind t=1) :
    kind s=1 ∧ fullRank t<fullRank s := by
  obtain ⟨e,he,rfl⟩ := h
  exact ((state_sound s).2.2.2.2.2 e he).2.2.1 ht

private theorem bad_decrease {s t : StateId} (h : MarkStep s t) (hs : kind s=3) (ht : kind t=3) :
    badRank t<badRank s := by
  obtain ⟨e,he,rfl⟩ := h
  exact ((state_sound s).2.2.2.2.2 e he).2.2.2 ht hs

theorem proper_after_four {a b c d e : StateId}
    (ab : MarkStep a b) (bc : MarkStep b c) (cd : MarkStep c d) (de : MarkStep d e) : kind e≠1 := by
  intro he
  obtain ⟨hd,ed⟩ := full_before de he
  obtain ⟨hc,dc⟩ := full_before cd hd
  obtain ⟨hb,cb⟩ := full_before bc hc
  obtain ⟨_,ba⟩ := full_before ab hb
  have endpos := (state_sound e).2.2.2.2.1 he
  have startcap := (state_sound a).2.2.1
  omega

theorem good_within_four {a b c d e : StateId}
    (ab : MarkStep a b) (bc : MarkStep b c) (cd : MarkStep c d) (de : MarkStep d e) :
    kind a≠3 ∨ kind b≠3 ∨ kind c≠3 ∨ kind d≠3 ∨ kind e≠3 := by
  by_contra! h
  obtain ⟨ha,hb,hc,hd,he⟩ := h
  have h₁ := bad_decrease ab ha hb
  have h₂ := bad_decrease bc hb hc
  have h₃ := bad_decrease cd hc hd
  have h₄ := bad_decrease de hd he
  have endpos := (state_sound e).2.2.2.1 he
  have startcap := (state_sound a).2.1
  omega

end RauzyN4.R148ReachableRootMarkings

