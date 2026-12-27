module
-- Adapted from lukeivers/frankl-union-closed-4002-lean4 @ 5a66e6cc (Apache-2.0): imports renamed to Submission.Frankl4003.*.

public import Submission.Frankl4003.YZCertificateData

@[expose] public section

open YZCertCheck YZCertificateData

namespace YZCorners01

private def zLoList : List ℕ := [
  0, 11454690, 45162098, 108630684, 217549260, 397417916,
  686955929, 1143065607, 1847409801, 2914766341, 4503378748, 6827280230,
  10170414669, 14901948828, 21491528479, 30522202967, 42697418555, 58836429310,
  79850242628, 106687858656, 140241331266, 181200102441, 229853172700, 285855147770,
  347999254183, 414070135886, 480864172739, 544442827295, 600615406712, 645553747328,
  676373835681, 691523045093, 690886714775, 675628960733, 647856961260, 610220848308,
  565541524356, 516520196697, 465546779059, 414599432200, 365215375611, 318510358633,
  275226712982, 235794579627, 200395727333, 169023464296, 141535217009, 117696439553,
  97215858125, 79772714567, 65037131100, 52684713693, 42406530404, 33915486203,
  26949925137, 21275199902, 16683763808, 12994254872, 10049909982, 7716565845,
  5880479458, 4446066932, 3333684165, 2477526189, 1823669894, 1328282039,
  956030791, 678680677, 473856999, 323982088, 215409968, 137643856,
  82764437, 44903396, 19938445, 5270346, 0
]
private def zLoFn (a : Fin (76 + 1)) : ℕ := zLoList.getD a.val 0

private def recLogsList : List (ℕ × ℕ × ℕ) := [
  (24828686, 13099763963229, 10689510661253), (4332614686312, 8788810459445, 13374635661),
  (530357592353, 887854317066, 9601347422501), (1554474940983, 9012274393468, 237524212804),
  (5934255592147, 7280175131408, 3341835205), (29724475604, 10807255390418, 3531301642403),
  (5107526982307, 9904287859894, 6119675815), (2938055886678, 8310162537286, 54682832103),
  (6366826585198, 10522123422299, 1746058660), (5933580416727, 11214435399234, 2666009404),
  (392695660874, 15898864313634, 1124651406033), (5514006686678, 10524437894408, 4065051142),
  (6814460709592, 11212884739724, 1111902134), (7277951682474, 7758069006997, 1118504836),
  (7277530039638, 12026485359507, 697116475), (3608197796250, 9348196670916, 27564191937),
  (7757383610480, 12026222397990, 433653023), (4053161791, 9118826266113, 5537748952301),
  (818217402993, 12605729265073, 582000909975), (4713694977130, 13105678396761, 9014105431),
  (2329062435525, 14879635718688, 102461783192), (176112368134, 16598080398830, 1823397618236),
  (8775613900859, 13096840858555, 156518003), (8255902280208, 9898488753994, 310019695),
  (236150393, 23125372751855, 8351160158186), (3963838706320, 14796580492392, 19173086313),
  (8255853765326, 13096945590565, 261819438), (8256006462938, 8775871646720, 414194036),
  (6814600961481, 8776709522616, 1252700330), (2625127785657, 14852444310800, 75187937850),
  (3265829656603, 14816270298851, 38913011005), (2051016499124, 14914719708732, 137659265487),
  (7757427809614, 9898656150641, 477911257), (59496335421, 17627348475336, 2851441620459),
  (1792377311381, 14959105638122, 182198416517), (1337812003837, 13400066195956, 304381709318),
  (11165729708, 19277139414275, 4500484091755), (8775626935338, 11211944000705, 167977990),
  (686102327706, 15475229860287, 700242398786), (7277574217353, 9898919308227, 741363085),
  (1316134319, 21409975290350, 6633714763597), (294143055464, 1367390540322, 9734428702839),
  (1143135693951, 15160062204851, 383925752418), (115336579254, 16992225792457, 2217015111302),
  (970169890654, 15252228647812, 476454597858), (572316701985, 15605246361191, 830610793083),
  (323226637452, 16060850621051, 1286665879570), (134177841, 23688820371653, 8916411946910),
  (693459291285, 693459291285, 8072308597427), (475122713554, 15746722582460, 972355635447),
  (14777458935816, 14777458935816, 764296), (13096692870025, 14777460822980, 2434156),
  (12025796106851, 14777458885886, 6369911), (11211789993821, 14777467995639, 13896165),
  (10520409141104, 14777481436715, 27362664), (9898229979748, 14777503688333, 50646985),
  (9320778139113, 14777542290139, 89930365), (13096689284211, 13096689284211, 4104035),
  (12025815144010, 13096709976983, 8039632), (11211807432012, 13096717497116, 15565765),
  (10520412429146, 13096716798712, 29032440), (9898231646887, 13096737441750, 52316770),
  (9320783016838, 13096779268777, 91599793), (12025802318104, 12025802318104, 11975483),
  (11211793635536, 12025808876756, 19501732), (10520416361560, 12025825921905, 32968063),
  (9898236565884, 12025847569525, 56252257), (9320784338045, 12025885819642, 95535420),
  (11211811756950, 11211811756950, 27027626), (10520426544141, 11211820875267, 40494008),
  (9898242496650, 11211838292639, 63778248), (9320791253259, 11211877555316, 103061083),
  (10520434149868, 10520434149868, 53960407), (9898255596511, 10520457078267, 77244124),
  (9320804345572, 10520496365654, 116526445), (9898278892665, 9898278892665, 100527278),
  (9320828602936, 9898319165980, 139808549), (9320866934458, 9320866934458, 179088545),
  (8775702948486, 9320933841079, 244000330), (8775767893316, 8775767893316, 308908247),
  (264998847078, 16231877304120, 1457605304764), (216433767926, 16411185579454, 1636736913117),
  (401966167346, 1105879597947, 9472450710958), (419893726, 22550940158147, 7775719235747),
  (92833539036, 17198470685456, 2423005384593), (8775638429593, 10520561256678, 181442771),
  (177620662, 23409399541171, 8635949590304), (142779209537, 16791941102891, 2016996550678),
  (48647225338, 6655462316081, 3074863522623), (126598707112, 2135745630844, 7186982667642),
  (8255858060461, 12026055168359, 265754065), (7757467416780, 9321205410138, 517177654),
  (74452712418, 17410285804638, 2634586870538), (102038256, 23961212475081, 9190214167748),
  (23391238558, 18543539487012, 3767066951348), (37581534846, 18076215777168, 3299974745658),
  (8659738959, 19530075339315, 4753397827574), (220327180472, 1627170844151, 6677395207429),
  (3015548254, 20582058969601, 5805481401281), (60929355, 24471625069446, 9705826346723),
  (992195155, 21692175271389, 6916087180915)
]
private def recLogsFn (r : Fin 101) : ℕ × ℕ × ℕ := recLogsList.getD r.val (0, 0, 0)

private theorem nodeEnts_ok : checkAllNodeEnts band01 1000000000000 12 zLoFn = true := by
  decide +kernel

private theorem recLogs_ok : checkAllRecLogs band01 1000000000000 12 recLogsFn = true := by
  decide +kernel

private theorem rows_00_05 : CornerRowsValid band01 0 5 :=
  checkCornerRows_sound band01_wf (checkAllNodeEnts_sound band01_wf nodeEnts_ok).1 (checkAllNodeEnts_sound band01_wf nodeEnts_ok).2 (checkAllRecLogs_sound band01_wf recLogs_ok) 0 5 (by decide +kernel)

private theorem rows_05_10 : CornerRowsValid band01 5 10 :=
  checkCornerRows_sound band01_wf (checkAllNodeEnts_sound band01_wf nodeEnts_ok).1 (checkAllNodeEnts_sound band01_wf nodeEnts_ok).2 (checkAllRecLogs_sound band01_wf recLogs_ok) 5 5 (by decide +kernel)

private theorem rows_10_15 : CornerRowsValid band01 10 15 :=
  checkCornerRows_sound band01_wf (checkAllNodeEnts_sound band01_wf nodeEnts_ok).1 (checkAllNodeEnts_sound band01_wf nodeEnts_ok).2 (checkAllRecLogs_sound band01_wf recLogs_ok) 10 5 (by decide +kernel)

private theorem rows_15_20 : CornerRowsValid band01 15 20 :=
  checkCornerRows_sound band01_wf (checkAllNodeEnts_sound band01_wf nodeEnts_ok).1 (checkAllNodeEnts_sound band01_wf nodeEnts_ok).2 (checkAllRecLogs_sound band01_wf recLogs_ok) 15 5 (by decide +kernel)

private theorem rows_20_25 : CornerRowsValid band01 20 25 :=
  checkCornerRows_sound band01_wf (checkAllNodeEnts_sound band01_wf nodeEnts_ok).1 (checkAllNodeEnts_sound band01_wf nodeEnts_ok).2 (checkAllRecLogs_sound band01_wf recLogs_ok) 20 5 (by decide +kernel)

private theorem rows_25_30 : CornerRowsValid band01 25 30 :=
  checkCornerRows_sound band01_wf (checkAllNodeEnts_sound band01_wf nodeEnts_ok).1 (checkAllNodeEnts_sound band01_wf nodeEnts_ok).2 (checkAllRecLogs_sound band01_wf recLogs_ok) 25 5 (by decide +kernel)

private theorem rows_30_35 : CornerRowsValid band01 30 35 :=
  checkCornerRows_sound band01_wf (checkAllNodeEnts_sound band01_wf nodeEnts_ok).1 (checkAllNodeEnts_sound band01_wf nodeEnts_ok).2 (checkAllRecLogs_sound band01_wf recLogs_ok) 30 5 (by decide +kernel)

private theorem rows_35_40 : CornerRowsValid band01 35 40 :=
  checkCornerRows_sound band01_wf (checkAllNodeEnts_sound band01_wf nodeEnts_ok).1 (checkAllNodeEnts_sound band01_wf nodeEnts_ok).2 (checkAllRecLogs_sound band01_wf recLogs_ok) 35 5 (by decide +kernel)

private theorem rows_40_45 : CornerRowsValid band01 40 45 :=
  checkCornerRows_sound band01_wf (checkAllNodeEnts_sound band01_wf nodeEnts_ok).1 (checkAllNodeEnts_sound band01_wf nodeEnts_ok).2 (checkAllRecLogs_sound band01_wf recLogs_ok) 40 5 (by decide +kernel)

private theorem rows_45_50 : CornerRowsValid band01 45 50 :=
  checkCornerRows_sound band01_wf (checkAllNodeEnts_sound band01_wf nodeEnts_ok).1 (checkAllNodeEnts_sound band01_wf nodeEnts_ok).2 (checkAllRecLogs_sound band01_wf recLogs_ok) 45 5 (by decide +kernel)

private theorem rows_50_55 : CornerRowsValid band01 50 55 :=
  checkCornerRows_sound band01_wf (checkAllNodeEnts_sound band01_wf nodeEnts_ok).1 (checkAllNodeEnts_sound band01_wf nodeEnts_ok).2 (checkAllRecLogs_sound band01_wf recLogs_ok) 50 5 (by decide +kernel)

private theorem rows_55_60 : CornerRowsValid band01 55 60 :=
  checkCornerRows_sound band01_wf (checkAllNodeEnts_sound band01_wf nodeEnts_ok).1 (checkAllNodeEnts_sound band01_wf nodeEnts_ok).2 (checkAllRecLogs_sound band01_wf recLogs_ok) 55 5 (by decide +kernel)

private theorem rows_60_65 : CornerRowsValid band01 60 65 :=
  checkCornerRows_sound band01_wf (checkAllNodeEnts_sound band01_wf nodeEnts_ok).1 (checkAllNodeEnts_sound band01_wf nodeEnts_ok).2 (checkAllRecLogs_sound band01_wf recLogs_ok) 60 5 (by decide +kernel)

private theorem rows_65_70 : CornerRowsValid band01 65 70 :=
  checkCornerRows_sound band01_wf (checkAllNodeEnts_sound band01_wf nodeEnts_ok).1 (checkAllNodeEnts_sound band01_wf nodeEnts_ok).2 (checkAllRecLogs_sound band01_wf recLogs_ok) 65 5 (by decide +kernel)

private theorem rows_70_75 : CornerRowsValid band01 70 75 :=
  checkCornerRows_sound band01_wf (checkAllNodeEnts_sound band01_wf nodeEnts_ok).1 (checkAllNodeEnts_sound band01_wf nodeEnts_ok).2 (checkAllRecLogs_sound band01_wf recLogs_ok) 70 5 (by decide +kernel)

private theorem rows_75_76 : CornerRowsValid band01 75 76 :=
  checkCornerRows_sound band01_wf (checkAllNodeEnts_sound band01_wf nodeEnts_ok).1 (checkAllNodeEnts_sound band01_wf nodeEnts_ok).2 (checkAllRecLogs_sound band01_wf recLogs_ok) 75 1 (by decide +kernel)

theorem band01_corners_valid : BandCornersValid band01 := by
  apply bandCornersValid_of_rows
  have h_10 : CornerRowsValid band01 0 10 := cornerRowsValid_append rows_00_05 rows_05_10
  have h_15 : CornerRowsValid band01 0 15 := cornerRowsValid_append h_10 rows_10_15
  have h_20 : CornerRowsValid band01 0 20 := cornerRowsValid_append h_15 rows_15_20
  have h_25 : CornerRowsValid band01 0 25 := cornerRowsValid_append h_20 rows_20_25
  have h_30 : CornerRowsValid band01 0 30 := cornerRowsValid_append h_25 rows_25_30
  have h_35 : CornerRowsValid band01 0 35 := cornerRowsValid_append h_30 rows_30_35
  have h_40 : CornerRowsValid band01 0 40 := cornerRowsValid_append h_35 rows_35_40
  have h_45 : CornerRowsValid band01 0 45 := cornerRowsValid_append h_40 rows_40_45
  have h_50 : CornerRowsValid band01 0 50 := cornerRowsValid_append h_45 rows_45_50
  have h_55 : CornerRowsValid band01 0 55 := cornerRowsValid_append h_50 rows_50_55
  have h_60 : CornerRowsValid band01 0 60 := cornerRowsValid_append h_55 rows_55_60
  have h_65 : CornerRowsValid band01 0 65 := cornerRowsValid_append h_60 rows_60_65
  have h_70 : CornerRowsValid band01 0 70 := cornerRowsValid_append h_65 rows_65_70
  have h_75 : CornerRowsValid band01 0 75 := cornerRowsValid_append h_70 rows_70_75
  have h_76 : CornerRowsValid band01 0 76 := cornerRowsValid_append h_75 rows_75_76
  exact h_76

end YZCorners01

end
