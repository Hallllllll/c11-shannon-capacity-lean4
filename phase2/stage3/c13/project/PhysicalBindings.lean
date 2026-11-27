import Data
import Physical.Part1
import Physical.Part2
import Physical.Part3
import Physical.Part4
import Physical.Part5
import Physical.Part6
import Physical.Part7
import Physical.Part8
import Physical.Part9
import Physical.Part10
import Physical.Part11
import Physical.Part12
import Physical.Part13
import Physical.Part14
import Physical.Part15
import Physical.Part16
import Physical.Part17
import Physical.Part18
import Physical.Part19
import Physical.Part20
import Physical.Part21
import Physical.Part22
import Physical.Part23
import Physical.Part24
import PhysicalWitness

namespace OddCycle.Certificate

open CheckedTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Base0
private def byLabel : Array (List PhysicalFibre) := #[
  [],
  [],
  [],
  [],
  [],
  [fibre545, fibre929, fibre5581, fibre10233, fibre11616, fibre19734],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [fibre5, fibre58, fibre117, fibre196, fibre444, fibre475, fibre523, fibre602, fibre666, fibre723, fibre780, fibre824, fibre859, fibre971, fibre997, fibre1050, fibre1107, fibre1346, fibre1425, fibre1522, fibre1592, fibre1682, fibre1752, fibre1884, fibre1910, fibre1939, fibre2009, fibre2097, fibre2229, fibre2341, fibre2442, fibre2547, fibre2756, fibre2905, fibre3004, fibre3052, fibre3252, fibre3300, fibre3322, fibre3500, fibre3526, fibre3570, fibre3579, fibre3596, fibre3649, fibre3658, fibre3684, fibre3728, fibre3923, fibre3941, fibre3985, fibre4055, fibre4233, fibre4268, fibre4290, fibre4312, fibre4396, fibre4534, fibre4543, fibre4613, fibre4648, fibre4813, fibre4971, fibre4975, fibre5065, fibre5076, fibre5129, fibre5302, fibre5546, fibre5616, fibre5660, fibre5864, fibre6042, fibre6068, fibre6112, fibre6200, fibre6226, fibre6360, fibre6413, fibre6439, fibre6483, fibre6514, fibre6518, fibre6705, fibre6758, fibre6784, fibre6815, fibre6863, fibre6872, fibre6903, fibre7120, fibre7142, fibre7177, fibre7368, fibre7425, fibre7673, fibre7761, fibre7831, fibre7840, fibre7963, fibre7989, fibre8088, fibre8371, fibre8406, fibre8654, fibre8742, fibre8986, fibre9074, fibre9234, fibre9265, fibre9287, fibre9313, fibre9344, fibre9392, fibre9401, fibre9592, fibre9614, fibre9618, fibre9649, fibre9671, fibre9737, fibre9763, fibre9897, fibre10046, fibre10136, fibre10303, fibre10312, fibre10373, fibre10382, fibre10492, fibre10560, fibre10687, fibre10718, fibre10799, fibre10935, fibre11155, fibre11219, fibre11377, fibre11625, fibre11842, fibre11873, fibre11908, fibre11943, fibre12121, fibre12147, fibre12191, fibre12200, fibre12279, fibre12439, fibre12474, fibre12518, fibre12606, fibre12731, fibre12832, fibre12854, fibre12889, fibre12911, fibre13034, fibre13060, fibre13102, fibre13159, fibre13186, fibre13221, fibre13256, fibre13434, fibre13548, fibre13592, fibre13686, fibre13697, fibre13919, fibre14224, fibre14336, fibre14415, fibre14450, fibre14663, fibre14689, fibre14729, fibre14733, fibre14808, fibre14834, fibre14981, fibre15060, fibre15104, fibre15203, fibre15374, fibre15392, fibre15471, fibre15480, fibre15535, fibre15605, fibre15684, fibre15693, fibre15741, fibre15763, fibre15798, fibre15963, fibre15989, fibre16215, fibre16226, fibre16277, fibre16294, fibre16448, fibre16584, fibre16621, fibre16696, fibre16779, fibre16979, fibre17196, fibre17205, fibre17275, fibre17350, fibre17523, fibre17545, fibre17607, fibre17695, fibre17855, fibre17934, fibre17965, fibre18013, fibre18022, fibre18077, fibre18200, fibre18235, fibre18270, fibre18279, fibre18371, fibre18395, fibre18518, fibre18757, fibre18836, fibre18924, fibre19150, fibre19282, fibre19308, fibre19420, fibre19521, fibre19556, fibre19840, fibre19945, fibre19998, fibre20070, fibre20415, fibre20450, fibre20542, fibre20663, fibre20733, fibre20742, fibre20764, fibre20812, fibre20821, fibre20937, fibre21047, fibre21069, fibre21095, fibre21126, fibre21286, fibre21365, fibre21453, fibre21475, fibre21532, fibre21655, fibre21692, fibre21710, fibre21850, fibre21949, fibre22011, fibre22055, fibre22169, fibre22294, fibre22318, fibre22382, fibre22540, fibre22845, fibre22957, fibre23023, fibre23071, fibre23093, fibre23271, fibre23341, fibre23350, fibre23429, fibre23466, fibre23536, fibre23589, fibre23624, fibre23694, fibre23756, fibre23881, fibre23995, fibre24004, fibre24074, fibre24226, fibre24270, fibre24314, fibre24336, fibre24419, fibre24474, fibre24553, fibre24584, fibre24836, fibre24911, fibre24915, fibre25016, fibre25069, fibre25242, fibre25374, fibre25400, fibre25486, fibre25600, fibre25813, fibre25817, fibre25883, fibre26008, fibre26131, fibre26140, fibre26166, fibre26210, fibre26289, fibre26353, fibre26397, fibre26476, fibre26485, fibre26555, fibre26698, fibre26755, fibre26803, fibre26812, fibre26856, fibre27003, fibre27060, fibre27082, fibre27130, fibre27139, fibre27161, fibre27365, fibre27444, fibre27545, fibre27771, fibre27793, fibre27903, fibre27929, fibre28028, fibre28142, fibre28346],
  [],
  [fibre1186, fibre4758, fibre5421, fibre7221, fibre14472, fibre15135, fibre15352, fibre16474, fibre25095],
  [fibre466, fibre1129, fibre1155, fibre7063, fibre8584, fibre11526, fibre18340, fibre19003, fibre21396, fibre22992, fibre23668],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [fibre4358, fibre14114, fibre15921, fibre18766, fibre24801, fibre25791],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [fibre1443, fibre9719, fibre14371, fibre20316, fibre20406, fibre28524],
  [],
  [fibre60, fibre91, fibre148, fibre183, fibre218, fibre253, fibre308, fibre405, fibre431, fibre670, fibre732, fibre749, fibre850, fibre903, fibre1076, fibre1208, fibre1234, fibre1320, fibre1434, fibre1638, fibre1717, fibre1829, fibre1965, fibre1974, fibre2000, fibre2044, fibre2123, fibre2187, fibre2310, fibre2319, fibre2389, fibre2532, fibre2576, fibre2637, fibre2646, fibre2690, fibre2725, fibre2824, fibre2850, fibre2903, fibre2951, fibre2973, fibre2995, fibre3199, fibre3278, fibre3379, fibre3605, fibre3614, fibre3737, fibre3763, fibre3862, fibre3976, fibre4180, fibre4259, fibre4400, fibre4453, fibre4512, fibre4861, fibre4870, fibre4905, fibre4997, fibre5118, fibre5175, fibre5219, fibre5254, fibre5276, fibre5366, fibre5392, fibre5502, fibre5524, fibre5550, fibre5741, fibre5820, fibre5917, fibre5987, fibre6077, fibre6147, fibre6165, fibre6266, fibre6292, fibre6404, fibre6492, fibre6624, fibre6736, fibre6837, fibre6929, fibre7151, fibre7300, fibre7399, fibre7447, fibre7647, fibre7695, fibre7717, fibre7796, fibre7895, fibre7921, fibre7974, fibre8044, fibre8053, fibre8079, fibre8123, fibre8336, fibre8380, fibre8437, fibre8459, fibre8663, fibre8685, fibre8707, fibre8791, fibre8929, fibre8938, fibre9008, fibre9039, fibre9043, fibre9153, fibre9291, fibre9366, fibre9370, fibre9471, fibre9524, fibre9697, fibre9816, fibre9941, fibre10011, fibre10055, fibre10189, fibre10259, fibre10347, fibre10437, fibre10463, fibre10507, fibre10582, fibre10608, fibre10755, fibre10808, fibre10834, fibre10878, fibre10909, fibre10913, fibre11010, fibre11100, fibre11153, fibre11210, fibre11245, fibre11267, fibre11298, fibre11458, fibre11515, fibre11537, fibre11572, fibre11763, fibre11820, fibre11899, fibre12156, fibre12226, fibre12235, fibre12358, fibre12384, fibre12483, fibre12753, fibre12801, fibre12979, fibre13049, fibre13137, fibre13243, fibre13381, fibre13469, fibre13491, fibre13629, fibre13682, fibre13708, fibre13739, fibre13787, fibre13796, fibre13987, fibre14009, fibre14013, fibre14044, fibre14053, fibre14132, fibre14158, fibre14292, fibre14362, fibre14441, fibre14698, fibre14707, fibre14755, fibre14777, fibre14887, fibre14955, fibre15025, fibre15082, fibre15113, fibre15218, fibre15330, fibre15550, fibre15614, fibre15772, fibre16020, fibre16055, fibre16268, fibre16303, fibre16338, fibre16516, fibre16542, fibre16586, fibre16595, fibre16674, fibre16731, fibre16834, fibre16869, fibre16957, fibre17001, fibre17227, fibre17249, fibre17284, fibre17306, fibre17442, fibre17497, fibre17554, fibre17581, fibre17616, fibre17664, fibre17829, fibre17943, fibre17987, fibre18081, fibre18092, fibre18160, fibre18314, fibre18474, fibre18562, fibre18606, fibre18632, fibre18810, fibre18845, fibre18854, fibre18880, fibre19045, fibre19071, fibre19124, fibre19128, fibre19203, fibre19229, fibre19376, fibre19455, fibre19499, fibre19530, fibre19534, fibre19598, fibre19756, fibre19787, fibre19831, fibre19866, fibre19888, fibre20079, fibre20088, fibre20136, fibre20158, fibre20193, fibre20371, fibre20610, fibre20689, fibre20777, fibre20847, fibre20856, fibre20979, fibre21174, fibre21273, fibre21374, fibre21422, fibre21600, fibre21670, fibre21905, fibre21927, fibre21958, fibre22002, fibre22090, fibre22250, fibre22281, fibre22329, fibre22347, fibre22408, fibre22417, fibre22472, fibre22595, fibre22630, fibre22665, fibre22674, fibre22735, fibre22753, fibre22790, fibre22913, fibre22948, fibre23152, fibre23218, fibre23319, fibre23328, fibre23398, fibre23545, fibre23576, fibre23677, fibre23703, fibre23815, fibre23903, fibre23951, fibre24235, fibre24340, fibre24393, fibre24810, fibre24845, fibre24889, fibre24924, fibre24959, fibre25137, fibre25194, fibre25216, fibre25332, fibre25442, fibre25464, fibre25490, fibre25521, fibre25747, fibre25848, fibre25857, fibre25905, fibre25927, fibre26050, fibre26105, fibre26245, fibre26344, fibre26406, fibre26450, fibre26564, fibre26689, fibre26713, fibre26777, fibre26935, fibre27240, fibre27339, fibre27387, fibre27418, fibre27466, fibre27488, fibre27666, fibre27745, fibre27749, fibre27824, fibre27861, fibre27997, fibre28019, fibre28076, fibre28151, fibre28219, fibre28276, fibre28390, fibre28399, fibre28469],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [fibre1443, fibre9719, fibre14371, fibre20316, fibre20406, fibre28524],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [fibre5324, fibre5838, fibre9976, fibre16011, fibre24129, fibre24711]
]
def physicalFibres (a : A) := byLabel[a.val]?.getD []
private theorem rowAgreement : ∀ a, (physicalFibres a).map PhysicalFibre.syndrome = rows a := by decide
theorem physical_membership (a : A) (u : ShannonBounds.BaseC13.Code) :
    u ∈ ShannonBounds.BaseC13.Pre (rows a) ↔ u.val ∈ (physicalFibres a).flatMap PhysicalFibre.ids :=
  mem_pre_ids _ _ (rowAgreement a) u

theorem block_membership (a : A) (u : ShannonBounds.BaseC13.Code) :
    ShannonBounds.CapC13.codeEquiv u ∈ baseBlock.family.P a ↔
      u.val ∈ (physicalFibres a).flatMap PhysicalFibre.ids := by
  have hb : ∀ s ∈ rows a, s < 28561 := by
    intro s hs
    exact of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (hv a)).1 s hs)
  exact (C13Base.mem_block sep rows hv hi hc a u).trans
    ((ShannonBounds.BaseC13.mem_Pre hb u).symm.trans (physical_membership a u))
end Base0

namespace Base1
private def byLabel : Array (List PhysicalFibre) := #[
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [fibre4358, fibre14114, fibre15921, fibre18766, fibre24801, fibre25791],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [fibre5, fibre58, fibre117, fibre196, fibre444, fibre475, fibre523, fibre602, fibre666, fibre723, fibre780, fibre824, fibre859, fibre971, fibre997, fibre1050, fibre1107, fibre1346, fibre1425, fibre1522, fibre1592, fibre1682, fibre1752, fibre1884, fibre1910, fibre1939, fibre2009, fibre2097, fibre2229, fibre2341, fibre2442, fibre2547, fibre2756, fibre2905, fibre3004, fibre3052, fibre3252, fibre3300, fibre3322, fibre3500, fibre3526, fibre3570, fibre3579, fibre3596, fibre3649, fibre3658, fibre3684, fibre3728, fibre3923, fibre3941, fibre3985, fibre4055, fibre4233, fibre4268, fibre4290, fibre4312, fibre4396, fibre4534, fibre4543, fibre4613, fibre4648, fibre4813, fibre4971, fibre4975, fibre5065, fibre5076, fibre5129, fibre5302, fibre5546, fibre5616, fibre5660, fibre5864, fibre6042, fibre6068, fibre6112, fibre6200, fibre6226, fibre6360, fibre6413, fibre6439, fibre6483, fibre6514, fibre6518, fibre6705, fibre6758, fibre6784, fibre6815, fibre6863, fibre6872, fibre6903, fibre7120, fibre7142, fibre7177, fibre7368, fibre7425, fibre7673, fibre7761, fibre7831, fibre7840, fibre7963, fibre7989, fibre8088, fibre8371, fibre8406, fibre8654, fibre8742, fibre8986, fibre9074, fibre9234, fibre9265, fibre9287, fibre9313, fibre9344, fibre9392, fibre9401, fibre9592, fibre9614, fibre9618, fibre9649, fibre9671, fibre9737, fibre9763, fibre9897, fibre10046, fibre10136, fibre10303, fibre10312, fibre10373, fibre10382, fibre10492, fibre10560, fibre10687, fibre10718, fibre10799, fibre10935, fibre11155, fibre11219, fibre11377, fibre11625, fibre11842, fibre11873, fibre11908, fibre11943, fibre12121, fibre12147, fibre12191, fibre12200, fibre12279, fibre12439, fibre12474, fibre12518, fibre12606, fibre12731, fibre12832, fibre12854, fibre12889, fibre12911, fibre13034, fibre13060, fibre13102, fibre13159, fibre13186, fibre13221, fibre13256, fibre13434, fibre13548, fibre13592, fibre13686, fibre13697, fibre13919, fibre14224, fibre14336, fibre14415, fibre14450, fibre14663, fibre14689, fibre14729, fibre14733, fibre14808, fibre14834, fibre14981, fibre15060, fibre15104, fibre15203, fibre15374, fibre15392, fibre15471, fibre15480, fibre15535, fibre15605, fibre15684, fibre15693, fibre15741, fibre15763, fibre15798, fibre15963, fibre15989, fibre16215, fibre16226, fibre16277, fibre16294, fibre16448, fibre16584, fibre16621, fibre16696, fibre16779, fibre16979, fibre17196, fibre17205, fibre17275, fibre17350, fibre17523, fibre17545, fibre17607, fibre17695, fibre17855, fibre17934, fibre17965, fibre18013, fibre18022, fibre18077, fibre18200, fibre18235, fibre18270, fibre18279, fibre18371, fibre18395, fibre18518, fibre18757, fibre18836, fibre18924, fibre19150, fibre19282, fibre19308, fibre19420, fibre19521, fibre19556, fibre19840, fibre19945, fibre19998, fibre20070, fibre20415, fibre20450, fibre20542, fibre20663, fibre20733, fibre20742, fibre20764, fibre20812, fibre20821, fibre20937, fibre21047, fibre21069, fibre21095, fibre21126, fibre21286, fibre21365, fibre21453, fibre21475, fibre21532, fibre21655, fibre21692, fibre21710, fibre21850, fibre21949, fibre22011, fibre22055, fibre22169, fibre22294, fibre22318, fibre22382, fibre22540, fibre22845, fibre22957, fibre23023, fibre23071, fibre23093, fibre23271, fibre23341, fibre23350, fibre23429, fibre23466, fibre23536, fibre23589, fibre23624, fibre23694, fibre23756, fibre23881, fibre23995, fibre24004, fibre24074, fibre24226, fibre24270, fibre24314, fibre24336, fibre24419, fibre24474, fibre24553, fibre24584, fibre24836, fibre24911, fibre24915, fibre25016, fibre25069, fibre25242, fibre25374, fibre25400, fibre25486, fibre25600, fibre25813, fibre25817, fibre25883, fibre26008, fibre26131, fibre26140, fibre26166, fibre26210, fibre26289, fibre26353, fibre26397, fibre26476, fibre26485, fibre26555, fibre26698, fibre26755, fibre26803, fibre26812, fibre26856, fibre27003, fibre27060, fibre27082, fibre27130, fibre27139, fibre27161, fibre27365, fibre27444, fibre27545, fibre27771, fibre27793, fibre27903, fibre27929, fibre28028, fibre28142, fibre28346],
  [],
  [fibre466, fibre1129, fibre1155, fibre7063, fibre8584, fibre11526, fibre18340, fibre19003, fibre21396, fibre22992, fibre23668],
  [fibre1186, fibre4758, fibre5421, fibre7221, fibre14472, fibre15135, fibre15352, fibre16474, fibre25095],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [fibre545, fibre929, fibre5581, fibre10233, fibre11616, fibre19734],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [fibre5324, fibre5838, fibre9976, fibre16011, fibre24129, fibre24711],
  [],
  [fibre60, fibre91, fibre148, fibre183, fibre218, fibre253, fibre308, fibre405, fibre431, fibre670, fibre732, fibre749, fibre850, fibre903, fibre1076, fibre1208, fibre1234, fibre1320, fibre1434, fibre1638, fibre1717, fibre1829, fibre1965, fibre1974, fibre2000, fibre2044, fibre2123, fibre2187, fibre2310, fibre2319, fibre2389, fibre2532, fibre2576, fibre2637, fibre2646, fibre2690, fibre2725, fibre2824, fibre2850, fibre2903, fibre2951, fibre2973, fibre2995, fibre3199, fibre3278, fibre3379, fibre3605, fibre3614, fibre3737, fibre3763, fibre3862, fibre3976, fibre4180, fibre4259, fibre4400, fibre4453, fibre4512, fibre4861, fibre4870, fibre4905, fibre4997, fibre5118, fibre5175, fibre5219, fibre5254, fibre5276, fibre5366, fibre5392, fibre5502, fibre5524, fibre5550, fibre5741, fibre5820, fibre5917, fibre5987, fibre6077, fibre6147, fibre6165, fibre6266, fibre6292, fibre6404, fibre6492, fibre6624, fibre6736, fibre6837, fibre6929, fibre7151, fibre7300, fibre7399, fibre7447, fibre7647, fibre7695, fibre7717, fibre7796, fibre7895, fibre7921, fibre7974, fibre8044, fibre8053, fibre8079, fibre8123, fibre8336, fibre8380, fibre8437, fibre8459, fibre8663, fibre8685, fibre8707, fibre8791, fibre8929, fibre8938, fibre9008, fibre9039, fibre9043, fibre9153, fibre9291, fibre9366, fibre9370, fibre9471, fibre9524, fibre9697, fibre9816, fibre9941, fibre10011, fibre10055, fibre10189, fibre10259, fibre10347, fibre10437, fibre10463, fibre10507, fibre10582, fibre10608, fibre10755, fibre10808, fibre10834, fibre10878, fibre10909, fibre10913, fibre11010, fibre11100, fibre11153, fibre11210, fibre11245, fibre11267, fibre11298, fibre11458, fibre11515, fibre11537, fibre11572, fibre11763, fibre11820, fibre11899, fibre12156, fibre12226, fibre12235, fibre12358, fibre12384, fibre12483, fibre12753, fibre12801, fibre12979, fibre13049, fibre13137, fibre13243, fibre13381, fibre13469, fibre13491, fibre13629, fibre13682, fibre13708, fibre13739, fibre13787, fibre13796, fibre13987, fibre14009, fibre14013, fibre14044, fibre14053, fibre14132, fibre14158, fibre14292, fibre14362, fibre14441, fibre14698, fibre14707, fibre14755, fibre14777, fibre14887, fibre14955, fibre15025, fibre15082, fibre15113, fibre15218, fibre15330, fibre15550, fibre15614, fibre15772, fibre16020, fibre16055, fibre16268, fibre16303, fibre16338, fibre16516, fibre16542, fibre16586, fibre16595, fibre16674, fibre16731, fibre16834, fibre16869, fibre16957, fibre17001, fibre17227, fibre17249, fibre17284, fibre17306, fibre17442, fibre17497, fibre17554, fibre17581, fibre17616, fibre17664, fibre17829, fibre17943, fibre17987, fibre18081, fibre18092, fibre18160, fibre18314, fibre18474, fibre18562, fibre18606, fibre18632, fibre18810, fibre18845, fibre18854, fibre18880, fibre19045, fibre19071, fibre19124, fibre19128, fibre19203, fibre19229, fibre19376, fibre19455, fibre19499, fibre19530, fibre19534, fibre19598, fibre19756, fibre19787, fibre19831, fibre19866, fibre19888, fibre20079, fibre20088, fibre20136, fibre20158, fibre20193, fibre20371, fibre20610, fibre20689, fibre20777, fibre20847, fibre20856, fibre20979, fibre21174, fibre21273, fibre21374, fibre21422, fibre21600, fibre21670, fibre21905, fibre21927, fibre21958, fibre22002, fibre22090, fibre22250, fibre22281, fibre22329, fibre22347, fibre22408, fibre22417, fibre22472, fibre22595, fibre22630, fibre22665, fibre22674, fibre22735, fibre22753, fibre22790, fibre22913, fibre22948, fibre23152, fibre23218, fibre23319, fibre23328, fibre23398, fibre23545, fibre23576, fibre23677, fibre23703, fibre23815, fibre23903, fibre23951, fibre24235, fibre24340, fibre24393, fibre24810, fibre24845, fibre24889, fibre24924, fibre24959, fibre25137, fibre25194, fibre25216, fibre25332, fibre25442, fibre25464, fibre25490, fibre25521, fibre25747, fibre25848, fibre25857, fibre25905, fibre25927, fibre26050, fibre26105, fibre26245, fibre26344, fibre26406, fibre26450, fibre26564, fibre26689, fibre26713, fibre26777, fibre26935, fibre27240, fibre27339, fibre27387, fibre27418, fibre27466, fibre27488, fibre27666, fibre27745, fibre27749, fibre27824, fibre27861, fibre27997, fibre28019, fibre28076, fibre28151, fibre28219, fibre28276, fibre28390, fibre28399, fibre28469],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [fibre1443, fibre9719, fibre14371, fibre20316, fibre20406, fibre28524],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [fibre1443, fibre9719, fibre14371, fibre20316, fibre20406, fibre28524]
]
def physicalFibres (a : A) := byLabel[a.val]?.getD []
private theorem rowAgreement : ∀ a, (physicalFibres a).map PhysicalFibre.syndrome = rows a := by decide
theorem physical_membership (a : A) (u : ShannonBounds.BaseC13.Code) :
    u ∈ ShannonBounds.BaseC13.Pre (rows a) ↔ u.val ∈ (physicalFibres a).flatMap PhysicalFibre.ids :=
  mem_pre_ids _ _ (rowAgreement a) u

theorem block_membership (a : A) (u : ShannonBounds.BaseC13.Code) :
    ShannonBounds.CapC13.codeEquiv u ∈ baseBlock.family.P a ↔
      u.val ∈ (physicalFibres a).flatMap PhysicalFibre.ids := by
  have hb : ∀ s ∈ rows a, s < 28561 := by
    intro s hs
    exact of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (hv a)).1 s hs)
  exact (C13Base.mem_block sep rows hv hi hc a u).trans
    ((ShannonBounds.BaseC13.mem_Pre hb u).symm.trans (physical_membership a u))
end Base1

end OddCycle.Certificate
