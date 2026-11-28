import PrimeRows
import RankScalar

/-! Check the rounded bounds for 200 blocks of one hundred integers. -/
namespace UnitaryCost.RankCut4

def scenario : Scenario := ⟨false,false,true,false⟩

def values : Array ℕ := #[
  1000000000000, 1301308839383, 1372358586704, 1411560143646, 1443635354853, 1468964418014, 1479453421147, 1499835870870,
  1513388109005, 1523755180077, 1532926453096, 1543999498011, 1549096856819, 1558424592663, 1563834799392, 1570796076174,
  1576371684475, 1582505700944, 1588249834370, 1592925513400, 1596568758567, 1600075616503, 1603405602924, 1607836478029,
  1612048121168, 1613773635793, 1616538358781, 1619701073638, 1623775572016, 1625731240697, 1627142784123, 1629867045775,
  1632479559821, 1634587273451, 1637848943898, 1639412130721, 1642458776069, 1644668751865, 1646457034439, 1647834131102,
  1649517502370, 1651462547178, 1652727264974, 1654874467210, 1656066720219, 1657224889461, 1659195090992, 1660843950161,
  1661910633147, 1662696896333, 1664969713014, 1665957675645, 1667643975529, 1668584249564, 1669042926507, 1670607514319,
  1671915081578, 1673186534775, 1674430881107, 1675849135067, 1676048271897, 1677399172030, 1678342999221, 1679453047411,
  1680714282818, 1681419399443, 1682110013778, 1683291602444, 1684117857679, 1684926348348, 1685715513142, 1686335135221,
  1686789267182, 1687682071069, 1688554381417, 1689265513930, 1689962688764, 1690780448322, 1691582843466, 1691973693062,
  1692614453472, 1693117809236, 1693732078454, 1694456318928, 1695166242581, 1695746251842, 1696312809852, 1696980498430,
  1697637662082, 1698172057841, 1698592168187, 1699313240179, 1700119482472, 1700414847690, 1700995262353, 1701377062291,
  1701564016215, 1702204178793, 1702740541442, 1703267498051, 1703698537194, 1704034215595, 1704365159307, 1704526629995,
  1704845094451, 1705078937202, 1705461414672, 1705910268639, 1706204204702, 1706491696267, 1706915015542, 1707190686523,
  1707665084420, 1707929702566, 1708255881250, 1708510431949, 1708822792197, 1709006094488, 1709307043769, 1709660104895,
  1709890589099, 1710172399897, 1710338380995, 1710608661513, 1710873156621, 1711184887277, 1711540599487, 1711790108428,
  1712081878569, 1712320196944, 1712506922202, 1712780540791, 1713002733470, 1713220190584, 1713433497030, 1713559085848,
  1713722147150, 1713960492680, 1714155616439, 1714269708824, 1714455850578, 1714601112343, 1714742662446, 1714845814745,
  1714980849978, 1715245289200, 1715405771878, 1715499616615, 1715652212255, 1715800920326, 1715887786887, 1716028733022,
  1716165407309, 1716325371944, 1716481787690, 1716582814345, 1716681103553, 1716872489142, 1716965240906, 1717055109408,
  1717186556310, 1717291813706, 1717373531849, 1717432841008, 1717528464855, 1717621412147, 1717675062362, 1717778518745,
  1717845323610, 1717893474986, 1718001517626, 1718075952500, 1718118515265, 1718200686464, 1718265866114, 1718341294831,
  1718412991181, 1718447227128, 1718512804973, 1718564492156, 1718633138230, 1718670166161, 1718705149375, 1718754993698,
  1718801542386, 1718844618665, 1718878372175, 1718902920347, 1718919684073, 1718924883685, 1718939385707, 1718960593566,
  1718968110839, 1718991862073, 1719003365422, 1719022673405, 1719032885911, 1719037279424, 1719040556888, 1719045344704,
  1719045818863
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
  change (1000000000000:ℚ)*(∏ p ∈ Finset.range 20000, rankBonus scenario p) ≤ 1719045818863 at bound
  have ratio : (∏ p ∈ Finset.range 20000, rankBonus scenario p) ≤ 1719045818863/1000000000000 := by linarith
  have hN : 0 ≤ ∏ p ∈ Finset.range 20000, rankBonus scenario p :=
    Finset.prod_nonneg fun p _ => (by norm_num : (0:ℚ)≤1).trans (rankBonus_ge_one _ _)
  calc (1000001/1000000:ℚ)*(∏ p ∈ Finset.range 20000, rankBonus scenario p)*base2^1039*charge^(limit scenario) =
         ((1000001/1000000)*base2^1039)*(∏ p ∈ Finset.range 20000, rankBonus scenario p)*charge^(limit scenario) := by ring
       _ ≤ (10533228/10000000)*(1719045818863/1000000000000)*charge^(limit scenario) :=
         mul_le_mul_of_nonneg_right (mul_le_mul scalar1040 ratio hN (by norm_num)) (by norm_num [charge])
       _ < 2 := by decide +kernel

end UnitaryCost.RankCut4
