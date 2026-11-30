import NineteenWindowBranches1052
import FreeUpper1052

/-! The available suppliers above the cutoff force both 607 and 3967. -/
namespace Erdos1052.RepeatedMassSieve.Nineteen
open Finset FablePrefixGap1052 SeventyNine
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

private def yes0 : List ℕ := [3, 5, 19, 7, 31, 223, 607, 8191, 16381, 19423, 63487]
private def no0 : List ℕ := [3967]
private def possible0 : List ℕ := [3, 5, 7, 19, 31, 223, 607, 8191, 16381, 19423, 63487]
private theorem survivors0 : survivors headRows yes0 no0=possible0 := by decide +kernel
private theorem upper0 : freeUpper 65536 possible0.toFinset (possibleFree possible0 yes0).toFinset ≤ 199999999/100000000 := by decide +kernel

private def yes1 : List ℕ := [3, 5, 19, 7, 31, 223, 607, 8191, 16381, 19423]
private def no1 : List ℕ := [3967, 63487]
private def possible1 : List ℕ := [3, 5, 7, 19, 31, 223, 607, 8191, 16381, 19423]
private theorem survivors1 : survivors headRows yes1 no1=possible1 := by decide +kernel
private theorem upper1 : freeUpper 65536 possible1.toFinset (possibleFree possible1 yes1).toFinset ≤ 199999999/100000000 := by decide +kernel

private def yes2 : List ℕ := [3, 5, 19, 7, 31, 223, 607, 8191, 16381, 37633]
private def no2 : List ℕ := [3967, 19423]
private def possible2 : List ℕ := [3, 5, 7, 19, 31, 223, 607, 8191, 16381, 37633]
private theorem survivors2 : survivors headRows yes2 no2=possible2 := by decide +kernel
private theorem upper2 : freeUpper 65536 possible2.toFinset (possibleFree possible2 yes2).toFinset ≤ 199999999/100000000 := by decide +kernel

private def yes3 : List ℕ := [3, 5, 19, 7, 31, 223, 607, 8191, 16381]
private def no3 : List ℕ := [3967, 19423, 37633]
private def possible3 : List ℕ := [3, 5, 7, 19, 31, 223, 607, 8191, 16381, 63487]
private theorem survivors3 : survivors headRows yes3 no3=possible3 := by decide +kernel
private theorem upper3 : freeUpper 65536 possible3.toFinset (possibleFree possible3 yes3).toFinset ≤ 199999999/100000000 := by decide +kernel

private def yes4 : List ℕ := [3, 5, 19, 7, 31, 223, 607, 8191, 19423]
private def no4 : List ℕ := [3967, 16381]
private def possible4 : List ℕ := [3, 5, 7, 19, 31, 223, 607, 8191, 19423, 63487]
private theorem survivors4 : survivors headRows yes4 no4=possible4 := by decide +kernel
private theorem upper4 : freeUpper 65536 possible4.toFinset (possibleFree possible4 yes4).toFinset ≤ 199999999/100000000 := by decide +kernel

private def yes5 : List ℕ := [3, 5, 19, 7, 31, 223, 607, 8191]
private def no5 : List ℕ := [3967, 16381, 19423]
private def possible5 : List ℕ := [3, 5, 7, 19, 31, 223, 607, 8191, 37633, 63487]
private theorem survivors5 : survivors headRows yes5 no5=possible5 := by decide +kernel
private theorem upper5 : freeUpper 65536 possible5.toFinset (possibleFree possible5 yes5).toFinset ≤ 199999999/100000000 := by decide +kernel

private def yes6 : List ℕ := [3, 5, 19, 7, 31, 223, 607]
private def no6 : List ℕ := [3967, 8191]
private def possible6 : List ℕ := [3, 5, 7, 19, 31, 223, 607, 19423, 37633, 63487]
private theorem survivors6 : survivors headRows yes6 no6=possible6 := by decide +kernel
private theorem upper6 : freeUpper 65536 possible6.toFinset (possibleFree possible6 yes6).toFinset ≤ 199999999/100000000 := by decide +kernel

private def yes7 : List ℕ := [3, 5, 19, 7, 31, 223, 991, 1783, 7927, 8191, 16381]
private def no7 : List ℕ := [607]
private def possible7 : List ℕ := [3, 5, 7, 19, 31, 223, 991, 1783, 7927, 8191, 16381]
private theorem survivors7 : survivors headRows yes7 no7=possible7 := by decide +kernel
private theorem upper7 : freeUpper 65536 possible7.toFinset (possibleFree possible7 yes7).toFinset ≤ 199999999/100000000 := by decide +kernel

private def yes8 : List ℕ := [3, 5, 19, 7, 31, 223, 991, 1783, 7927, 8191]
private def no8 : List ℕ := [607, 16381]
private def possible8 : List ℕ := [3, 5, 7, 19, 31, 223, 991, 1783, 7927, 8191]
private theorem survivors8 : survivors headRows yes8 no8=possible8 := by decide +kernel
private theorem upper8 : freeUpper 65536 possible8.toFinset (possibleFree possible8 yes8).toFinset ≤ 199999999/100000000 := by decide +kernel

private def yes9 : List ℕ := [3, 5, 19, 7, 31, 223, 991, 1783, 7927]
private def no9 : List ℕ := [607, 8191]
private def possible9 : List ℕ := [3, 5, 7, 19, 31, 223, 991, 1783, 7927]
private theorem survivors9 : survivors headRows yes9 no9=possible9 := by decide +kernel
private theorem upper9 : freeUpper 65536 possible9.toFinset (possibleFree possible9 yes9).toFinset ≤ 199999999/100000000 := by decide +kernel

private def yes10 : List ℕ := [3, 5, 19, 7, 31, 223, 991, 1783]
private def no10 : List ℕ := [607, 7927]
private def possible10 : List ℕ := [3, 5, 7, 19, 31, 223, 991, 1783, 8191, 16381, 37657]
private theorem survivors10 : survivors headRows yes10 no10=possible10 := by decide +kernel
private theorem upper10 : freeUpper 65536 possible10.toFinset (possibleFree possible10 yes10).toFinset ≤ 199999999/100000000 := by decide +kernel

private def yes11 : List ℕ := [3, 5, 19, 7, 31, 223, 991]
private def no11 : List ℕ := [607, 1783]
private def possible11 : List ℕ := [3, 5, 7, 19, 31, 223, 991, 7927, 8191, 16381, 37657]
private theorem survivors11 : survivors headRows yes11 no11=possible11 := by decide +kernel
private theorem upper11 : freeUpper 65536 possible11.toFinset (possibleFree possible11 yes11).toFinset ≤ 199999999/100000000 := by decide +kernel

private def yes12 : List ℕ := [3, 5, 19, 7, 31, 223]
private def no12 : List ℕ := [607, 991]
private def possible12 : List ℕ := [3, 5, 7, 19, 31, 223, 1783, 3967, 7933, 8191, 16381, 63463, 63487]
private theorem survivors12 : survivors headRows yes12 no12=possible12 := by decide +kernel
private theorem upper12 : freeUpper 65536 possible12.toFinset (possibleFree possible12 yes12).toFinset ≤ 199999999/100000000 := by decide +kernel

private def yes13 : List ℕ := [3, 5, 19, 7, 31, 433]
private def no13 : List ℕ := [223]
private def possible13 : List ℕ := [3, 5, 7, 19, 31, 433, 607, 1213, 3463, 8191, 16381, 16453, 19423]
private theorem survivors13 : survivors headRows yes13 no13=possible13 := by decide +kernel
private theorem upper13 : freeUpper 65536 possible13.toFinset (possibleFree possible13 yes13).toFinset ≤ 199999999/100000000 := by decide +kernel

private def yes14 : List ℕ := [3, 5, 19, 7, 31]
private def no14 : List ℕ := [223, 433]
private def possible14 : List ℕ := [3, 5, 7, 19, 31, 607, 991, 1063, 1213, 3583, 3967, 7927, 7933, 8191, 13873, 16381, 16981, 19423, 28663, 32983, 33961, 37633, 37657, 63463, 63487]
private theorem survivors14 : survivors headRows yes14 no14=possible14 := by decide +kernel
private theorem upper14 : freeUpper 65536 possible14.toFinset (possibleFree possible14 yes14).toFinset ≤ 199999999/100000000 := by decide +kernel

private def yes15 : List ℕ := [3, 5, 19, 7, 37, 127]
private def no15 : List ℕ := [31]
private def possible15 : List ℕ := [3, 5, 7, 19, 37, 127, 1777, 3583, 8191, 8287, 9397, 16381, 16573, 18793, 28447, 28663, 33151, 37591, 56893]
private theorem survivors15 : survivors headRows yes15 no15=possible15 := by decide +kernel
private theorem upper15 : freeUpper 65536 possible15.toFinset (possibleFree possible15 yes15).toFinset ≤ 199999999/100000000 := by decide +kernel

private def yes16 : List ℕ := [3, 5, 19, 7, 37]
private def no16 : List ℕ := [31, 127]
private def possible16 : List ℕ := [3, 5, 7, 19, 37, 223, 1783, 3583, 8191, 8287, 16381, 16573, 28663, 33151]
private theorem survivors16 : survivors headRows yes16 no16=possible16 := by decide +kernel
private theorem upper16 : freeUpper 65536 possible16.toFinset (possibleFree possible16 yes16).toFinset ≤ 199999999/100000000 := by decide +kernel

private def yes17 : List ℕ := [3, 5, 19, 7]
private def no17 : List ℕ := [31, 37]
private def possible17 : List ℕ := [3, 5, 7, 19, 127, 151, 223, 607, 1063, 1213, 1777, 1783, 2113, 3583, 4831, 8191, 9661, 16381, 16903, 16981, 19423, 28447, 28663, 33961, 56893]
private theorem survivors17 : survivors headRows yes17 no17=possible17 := by decide +kernel
private theorem upper17 : freeUpper 65536 possible17.toFinset (possibleFree possible17 yes17).toFinset ≤ 199999999/100000000 := by decide +kernel

private def yes18 : List ℕ := [3, 5, 19]
private def no18 : List ℕ := [7]
private def possible18 : List ℕ := [3, 5, 19, 31, 37, 61, 73, 127, 151, 487, 607, 991, 1213, 1951, 2293, 3967, 4513, 4831, 7873, 7927, 7933, 8191, 9343, 9397, 9661, 15493, 15583, 15607, 16381, 18541, 18793, 19423, 31231, 36037, 37087, 37447, 37591, 37633, 37657, 62983, 63463, 63487]
private theorem survivors18 : survivors headRows yes18 no18=possible18 := by decide +kernel
private theorem upper18 : freeUpper 65536 possible18.toFinset (possibleFree possible18 yes18).toFinset ≤ 199999999/100000000 := by decide +kernel

theorem forcedPairs {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : 3∈simples n)
    (h5 : 5∈simples n) (h19 : 19∈simples n) (hi : ∀r∈repeats n,65536<r)
    (near : 199999999/100000000<freeUpper 65536 (windowHead n 65536) (freeHead (windowHead n 65536))) :
    7∈simples n ∧ 31∈simples n ∧ 223∈simples n ∧ 607∈simples n ∧ 3967∈simples n := by
  classical
  have cv := Nineteen.cover hn h3 h5 h19 hi
  have eq : headRows.map Row.p=primes16 := by decide +kernel
  rw [←eq] at cv
  have branch (must ban : List ℕ) (yes : SimpleList n must) (no : ∀q∈ban,q∉simples n)
      (bounds : must.all (fun p=>decide (p≤65536))=true) :=
    freeHeadBound (by decide : 4≤65536) _ must (survivors_cover hn hi headRows cv headRowsDerived must ban yes no)
      (fun p hp=>mem_filter.mpr ⟨yes p hp,of_decide_eq_true (List.all_eq_true.mp bounds p hp)⟩)
  by_cases h7 : 7∈simples n
  · by_cases h31 : 31∈simples n
    · by_cases h223 : 223∈simples n
      · by_cases h607 : 607∈simples n
        · by_cases h3967 : 3967∈simples n
          · exact ⟨h7,h31,h223,h607,h3967⟩
          · by_cases h8191 : 8191∈simples n
            · by_cases h16381 : 16381∈simples n
              · by_cases h19423 : 19423∈simples n
                · by_cases h63487 : 63487∈simples n
                  · have h := branch yes0 no0 (by simp [SimpleList,yes0]; aesop) (by simp [no0]; aesop) (by decide)
                    rw [survivors0] at h
                    exact (not_lt_of_ge (h.trans upper0) near).elim
                  · have h := branch yes1 no1 (by simp [SimpleList,yes1]; aesop) (by simp [no1]; aesop) (by decide)
                    rw [survivors1] at h
                    exact (not_lt_of_ge (h.trans upper1) near).elim
                · by_cases h37633 : 37633∈simples n
                  · have h := branch yes2 no2 (by simp [SimpleList,yes2]; aesop) (by simp [no2]; aesop) (by decide)
                    rw [survivors2] at h
                    exact (not_lt_of_ge (h.trans upper2) near).elim
                  · have h := branch yes3 no3 (by simp [SimpleList,yes3]; aesop) (by simp [no3]; aesop) (by decide)
                    rw [survivors3] at h
                    exact (not_lt_of_ge (h.trans upper3) near).elim
              · by_cases h19423 : 19423∈simples n
                · have h := branch yes4 no4 (by simp [SimpleList,yes4]; aesop) (by simp [no4]; aesop) (by decide)
                  rw [survivors4] at h
                  exact (not_lt_of_ge (h.trans upper4) near).elim
                · have h := branch yes5 no5 (by simp [SimpleList,yes5]; aesop) (by simp [no5]; aesop) (by decide)
                  rw [survivors5] at h
                  exact (not_lt_of_ge (h.trans upper5) near).elim
            · have h := branch yes6 no6 (by simp [SimpleList,yes6]; aesop) (by simp [no6]; aesop) (by decide)
              rw [survivors6] at h
              exact (not_lt_of_ge (h.trans upper6) near).elim
        · by_cases h991 : 991∈simples n
          · by_cases h1783 : 1783∈simples n
            · by_cases h7927 : 7927∈simples n
              · by_cases h8191 : 8191∈simples n
                · by_cases h16381 : 16381∈simples n
                  · have h := branch yes7 no7 (by simp [SimpleList,yes7]; aesop) (by simp [no7]; aesop) (by decide)
                    rw [survivors7] at h
                    exact (not_lt_of_ge (h.trans upper7) near).elim
                  · have h := branch yes8 no8 (by simp [SimpleList,yes8]; aesop) (by simp [no8]; aesop) (by decide)
                    rw [survivors8] at h
                    exact (not_lt_of_ge (h.trans upper8) near).elim
                · have h := branch yes9 no9 (by simp [SimpleList,yes9]; aesop) (by simp [no9]; aesop) (by decide)
                  rw [survivors9] at h
                  exact (not_lt_of_ge (h.trans upper9) near).elim
              · have h := branch yes10 no10 (by simp [SimpleList,yes10]; aesop) (by simp [no10]; aesop) (by decide)
                rw [survivors10] at h
                exact (not_lt_of_ge (h.trans upper10) near).elim
            · have h := branch yes11 no11 (by simp [SimpleList,yes11]; aesop) (by simp [no11]; aesop) (by decide)
              rw [survivors11] at h
              exact (not_lt_of_ge (h.trans upper11) near).elim
          · have h := branch yes12 no12 (by simp [SimpleList,yes12]; aesop) (by simp [no12]; aesop) (by decide)
            rw [survivors12] at h
            exact (not_lt_of_ge (h.trans upper12) near).elim
      · by_cases h433 : 433∈simples n
        · have h := branch yes13 no13 (by simp [SimpleList,yes13]; aesop) (by simp [no13]; aesop) (by decide)
          rw [survivors13] at h
          exact (not_lt_of_ge (h.trans upper13) near).elim
        · have h := branch yes14 no14 (by simp [SimpleList,yes14]; aesop) (by simp [no14]; aesop) (by decide)
          rw [survivors14] at h
          exact (not_lt_of_ge (h.trans upper14) near).elim
    · by_cases h37 : 37∈simples n
      · by_cases h127 : 127∈simples n
        · have h := branch yes15 no15 (by simp [SimpleList,yes15]; aesop) (by simp [no15]; aesop) (by decide)
          rw [survivors15] at h
          exact (not_lt_of_ge (h.trans upper15) near).elim
        · have h := branch yes16 no16 (by simp [SimpleList,yes16]; aesop) (by simp [no16]; aesop) (by decide)
          rw [survivors16] at h
          exact (not_lt_of_ge (h.trans upper16) near).elim
      · have h := branch yes17 no17 (by simp [SimpleList,yes17]; aesop) (by simp [no17]; aesop) (by decide)
        rw [survivors17] at h
        exact (not_lt_of_ge (h.trans upper17) near).elim
  · have h := branch yes18 no18 (by simp [SimpleList,yes18]; aesop) (by simp [no18]; aesop) (by decide)
    rw [survivors18] at h
    exact (not_lt_of_ge (h.trans upper18) near).elim

#print axioms forcedPairs
end Erdos1052.RepeatedMassSieve.Nineteen

