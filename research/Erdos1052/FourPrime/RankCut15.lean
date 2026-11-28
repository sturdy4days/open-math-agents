import PrimeRows
import RankScalar

/-! Check the rounded bounds for 200 blocks of one hundred integers. -/
namespace UnitaryCost.RankCut15

def scenario : Scenario := ⟨true,true,true,true⟩

def values : Array ℕ := #[
  1000000000000, 1504557306098, 1543389116303, 1573675328001, 1595655214129, 1609384011007, 1620875667119, 1632924693898,
  1641247585167, 1644951019332, 1651455818108, 1657333294216, 1661416371117, 1666466686845, 1671141058296, 1675426198799,
  1678405767029, 1681235380950, 1683862178489, 1687183220357, 1689515264558, 1691751583016, 1693862527404, 1695862996130,
  1699678775017, 1701498088315, 1703827259484, 1705488768710, 1708699826122, 1710250917847, 1711241939694, 1711715400622,
  1712619502306, 1713945301076, 1715654072894, 1716477742951, 1717681353536, 1719992543487, 1720742837138, 1721467503853,
  1722872637299, 1724227757045, 1725216647901, 1726819520055, 1727751817755, 1728356631686, 1729237843849, 1730669787674,
  1730949674615, 1731494536259, 1733072775603, 1733585865719, 1734591250784, 1735081125582, 1735320318824, 1736018648963,
  1736926641254, 1737367796005, 1738014517546, 1738856143025, 1739062766815, 1740265205133, 1741050607649, 1741818921985,
  1742755631972, 1743122671774, 1743658757928, 1744183025246, 1744695609697, 1745364877124, 1745855968501, 1746016061204,
  1746172031976, 1746787607360, 1747086828184, 1747529735981, 1747819627355, 1748384256161, 1748800470770, 1748935150327,
  1749333546497, 1749594203820, 1749975572817, 1750350291775, 1750839804216, 1751318414630, 1751553330197, 1751897728762,
  1752237183542, 1752788766568, 1753113710336, 1753538445025, 1753954254983, 1754258973026, 1754557083035, 1754754220488,
  1754850975282, 1755134151284, 1755502790450, 1755775064798, 1756042310394, 1756042310394, 1756213540837, 1756379923614,
  1756543842834, 1756624053710, 1756860882339, 1757245959881, 1757321239856, 1757543849592, 1757833790417, 1758046621025,
  1758395133581, 1758531367209, 1758665385914, 1758861607635, 1759118841073, 1759244999585, 1759369233266, 1759671987982,
  1759849831127, 1760023226802, 1760136698158, 1760304257847, 1760522247279, 1760736204206, 1760998419121, 1761101418894,
  1761302309021, 1761400371983, 1761448136730, 1761588757092, 1761725575434, 1761859144065, 1761902717650, 1761988576856,
  1762114184280, 1762318450050, 1762399169062, 1762438692465, 1762592287647, 1762667090259, 1762739928196, 1762775221963,
  1762879661303, 1762981856602, 1763113394099, 1763177483089, 1763240497294, 1763362906613, 1763422233136, 1763538401914,
  1763622694005, 1763704794807, 1763811859260, 1763863476791, 1763888473889, 1764011555200, 1764082975382, 1764152489061,
  1764242689885, 1764307590793, 1764307590793, 1764348277425, 1764407178894, 1764464782014, 1764483024090, 1764553809268,
  1764588120837, 1764621268927, 1764716564003, 1764793022874, 1764807583976, 1764849767745, 1764876371277, 1764914830053,
  1764939284275, 1764962748963, 1764996223624, 1765028061420, 1765068474800, 1765096963780, 1765123998336, 1765158358307,
  1765190533009, 1765212698914, 1765247362968, 1765259998689, 1765271515981, 1765271515981, 1765276293410, 1765284911710,
  1765292631567, 1765306348673, 1765311958332, 1765324228214, 1765328273904, 1765329677166, 1765331939221, 1765336049895,
  1765336373233
]

def w (j : ℕ) := values.getD j 0

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def verifiedRow (j : ℕ) : Prop := rankRunList scenario (w j) (primeRow j) ≤ w (j+1)

instance (j : ℕ) : Decidable (verifiedRow j) := inferInstanceAs (Decidable (rankRunList scenario (w j) (primeRow j) ≤ w (j+1)))

theorem band0 : ∀ k : Fin 10, verifiedRow (0+k.val) := by decide +kernel
theorem band1 : ∀ k : Fin 10, verifiedRow (10+k.val) := by decide +kernel
theorem band2 : ∀ k : Fin 10, verifiedRow (20+k.val) := by decide +kernel
theorem band3 : ∀ k : Fin 10, verifiedRow (30+k.val) := by decide +kernel
theorem band4 : ∀ k : Fin 10, verifiedRow (40+k.val) := by decide +kernel
theorem band5 : ∀ k : Fin 10, verifiedRow (50+k.val) := by decide +kernel
theorem band6 : ∀ k : Fin 10, verifiedRow (60+k.val) := by decide +kernel
theorem band7 : ∀ k : Fin 10, verifiedRow (70+k.val) := by decide +kernel
theorem band8 : ∀ k : Fin 10, verifiedRow (80+k.val) := by decide +kernel
theorem band9 : ∀ k : Fin 10, verifiedRow (90+k.val) := by decide +kernel
theorem band10 : ∀ k : Fin 10, verifiedRow (100+k.val) := by decide +kernel
theorem band11 : ∀ k : Fin 10, verifiedRow (110+k.val) := by decide +kernel
theorem band12 : ∀ k : Fin 10, verifiedRow (120+k.val) := by decide +kernel
theorem band13 : ∀ k : Fin 10, verifiedRow (130+k.val) := by decide +kernel
theorem band14 : ∀ k : Fin 10, verifiedRow (140+k.val) := by decide +kernel
theorem band15 : ∀ k : Fin 10, verifiedRow (150+k.val) := by decide +kernel
theorem band16 : ∀ k : Fin 10, verifiedRow (160+k.val) := by decide +kernel
theorem band17 : ∀ k : Fin 10, verifiedRow (170+k.val) := by decide +kernel
theorem band18 : ∀ k : Fin 10, verifiedRow (180+k.val) := by decide +kernel
theorem band19 : ∀ k : Fin 10, verifiedRow (190+k.val) := by decide +kernel

theorem compressed (i : Fin 200) : rankRunList scenario (w i) (primeRow i) ≤ w (i.val+1) := by
  apply of_ten_bands (P:=verifiedRow)
  intro j
  fin_cases j
  · exact band0
  · exact band1
  · exact band2
  · exact band3
  · exact band4
  · exact band5
  · exact band6
  · exact band7
  · exact band8
  · exact band9
  · exact band10
  · exact band11
  · exact band12
  · exact band13
  · exact band14
  · exact band15
  · exact band16
  · exact band17
  · exact band18
  · exact band19

theorem verified (j : Fin 200) : rankRunList scenario (w j) (candidateBlock j) ≤ w (j.val+1) := by
  rw [← primeRows_certified j]
  exact compressed j

theorem certificate : (1000001/1000000:ℚ)*(∏ p ∈ Finset.range 20000, rankBonus scenario p)*base2^1039*charge^(limit scenario) < 2 := by
  have bound := rankJoin scenario w 200 (fun j hj => verified ⟨j,hj⟩)
  change (1000000000000:ℚ)*(∏ p ∈ Finset.range 20000, rankBonus scenario p) ≤ 1765336373233 at bound
  have ratio : (∏ p ∈ Finset.range 20000, rankBonus scenario p) ≤ 1765336373233/1000000000000 := by linarith
  have hN : 0 ≤ ∏ p ∈ Finset.range 20000, rankBonus scenario p :=
    Finset.prod_nonneg fun p _ => (by norm_num : (0:ℚ)≤1).trans (rankBonus_ge_one _ _)
  calc (1000001/1000000:ℚ)*(∏ p ∈ Finset.range 20000, rankBonus scenario p)*base2^1039*charge^(limit scenario) =
         ((1000001/1000000)*base2^1039)*(∏ p ∈ Finset.range 20000, rankBonus scenario p)*charge^(limit scenario) := by ring
       _ ≤ (10533228/10000000)*(1765336373233/1000000000000)*charge^(limit scenario) :=
         mul_le_mul_of_nonneg_right (mul_le_mul scalar1040 ratio hN (by norm_num)) (by norm_num [charge])
       _ < 2 := by decide +kernel

end UnitaryCost.RankCut15
