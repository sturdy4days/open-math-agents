import PrimeRows
import RankScalar

/-! Check the rounded bounds for 200 blocks of one hundred integers. -/
namespace UnitaryCost.RankCut7

def scenario : Scenario := ⟨true,true,true,false⟩

def values : Array ℕ := #[
  1000000000000, 1465316613631, 1513014532743, 1542704698338, 1564252010541, 1577710618598, 1588976113813, 1603345055677,
  1611517181812, 1615153530064, 1621540497568, 1627311506048, 1631320619992, 1637465029614, 1642058052593, 1646268618443,
  1649196333001, 1651976702918, 1655422100146, 1658687050315, 1660979706779, 1663178254288, 1665253545269, 1667893627199,
  1671646473568, 1673435781468, 1675726538303, 1677360644747, 1680518743136, 1682542753061, 1683517719138, 1684460427186,
  1685350133213, 1686654821809, 1688756983984, 1689567740992, 1691141392468, 1693416872134, 1694155572968, 1694869042830,
  1696252465506, 1697923302270, 1698897106816, 1700475525890, 1701393600652, 1702283727551, 1703436966435, 1704847545121,
  1705123256044, 1705659988148, 1707214679569, 1707720114187, 1708955747568, 1709676594647, 1709912285694, 1710600391096,
  1711495088841, 1712148628229, 1712998862994, 1713828374758, 1714032024563, 1715217155903, 1715991253935, 1716748509740,
  1717671737439, 1718033494351, 1718561864490, 1719078585905, 1719752068465, 1720411767519, 1721055943823, 1721213762396,
  1721367517591, 1721974348678, 1722418063726, 1722854717690, 1723282250196, 1723838952263, 1724249323697, 1724382112508,
  1724774915654, 1725160827357, 1725536870472, 1725906356418, 1726389032735, 1726860959274, 1727092594206, 1727432183188,
  1727766897425, 1728310777502, 1728631183376, 1729049986575, 1729562379090, 1729862859483, 1730156823739, 1730351219643,
  1730446628888, 1730819365992, 1731182898208, 1731451400598, 1731714943902, 1731714943902, 1731883802201, 1732047879991,
  1732209528353, 1732288628026, 1732522175744, 1732901918607, 1733050665265, 1733270200512, 1733556136929, 1733766028108,
  1734109727315, 1734244079404, 1734376247161, 1734569758841, 1734886883412, 1735011304084, 1735133826439, 1735432410692,
  1735607804037, 1735836583253, 1735948495259, 1736113752304, 1736328746076, 1736539762758, 1736849624990, 1736951212314,
  1737149347609, 1737246065820, 1737293175563, 1737431867580, 1737612093620, 1737743834041, 1737786811216, 1737871495230,
  1737995383411, 1738196853308, 1738276467485, 1738315449914, 1738466942773, 1738540721530, 1738648300841, 1738683112243,
  1738786124196, 1738920724392, 1739050466669, 1739113680974, 1739175835163, 1739296573843, 1739355090680, 1739469673992,
  1739552815667, 1739633795960, 1739739399200, 1739790312256, 1739839926200, 1739961329441, 1740031775892, 1740100341834,
  1740189312877, 1740253328938, 1740274331691, 1740314464093, 1740372563211, 1740448141145, 1740484166920, 1740553989343,
  1740587834238, 1740620531479, 1740714530439, 1740789949387, 1740818853126, 1740860463498, 1740886705413, 1740924641424,
  1740948763244, 1740971908980, 1741016200792, 1741047606025, 1741087470333, 1741115572250, 1741142239502, 1741176132643,
  1741207870207, 1741229734956, 1741263928049, 1741276392095, 1741287752908, 1741287752908, 1741292465429, 1741300966637,
  1741308581609, 1741322112349, 1741327645792, 1741339748971, 1741345830345, 1741347214543, 1741349445867, 1741353500698,
  1741353819644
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
  change (1000000000000:ℚ)*(∏ p ∈ Finset.range 20000, rankBonus scenario p) ≤ 1741353819644 at bound
  have ratio : (∏ p ∈ Finset.range 20000, rankBonus scenario p) ≤ 1741353819644/1000000000000 := by linarith
  have hN : 0 ≤ ∏ p ∈ Finset.range 20000, rankBonus scenario p :=
    Finset.prod_nonneg fun p _ => (by norm_num : (0:ℚ)≤1).trans (rankBonus_ge_one _ _)
  calc (1000001/1000000:ℚ)*(∏ p ∈ Finset.range 20000, rankBonus scenario p)*base2^1039*charge^(limit scenario) =
         ((1000001/1000000)*base2^1039)*(∏ p ∈ Finset.range 20000, rankBonus scenario p)*charge^(limit scenario) := by ring
       _ ≤ (10533228/10000000)*(1741353819644/1000000000000)*charge^(limit scenario) :=
         mul_le_mul_of_nonneg_right (mul_le_mul scalar1040 ratio hN (by norm_num)) (by norm_num [charge])
       _ < 2 := by decide +kernel

end UnitaryCost.RankCut7
