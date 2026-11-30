import SimpleSupportCertificate1052
import NineteenCover1052

/-! A product near two forces five specific small primes on the 19 branch. -/
namespace Erdos1052.RepeatedMassSieve.Nineteen
open Finset FablePrefixGap1052 SeventyNine
set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

def headRows : List Row := [
  ⟨3, []⟩,
  ⟨5, [3]⟩,
  ⟨7, []⟩,
  ⟨13, [7]⟩,
  ⟨19, [5, 3]⟩,
  ⟨31, []⟩,
  ⟨37, [19, 5, 3]⟩,
  ⟨61, [31]⟩,
  ⟨73, [37, 19, 5, 3]⟩,
  ⟨103, [13, 7]⟩,
  ⟨127, []⟩,
  ⟨151, [19, 5, 3]⟩,
  ⟨181, [13, 7]⟩,
  ⟨223, [7]⟩,
  ⟨433, [31, 7]⟩,
  ⟨487, [61, 31]⟩,
  ⟨607, [19, 5, 3]⟩,
  ⟨727, [13, 7]⟩,
  ⟨823, [103, 13, 7]⟩,
  ⟨853, [61, 31, 7]⟩,
  ⟨991, [31]⟩,
  ⟨1021, [73, 37, 19, 7, 5, 3]⟩,
  ⟨1063, [19, 7, 5, 3]⟩,
  ⟨1213, [607, 19, 5, 3]⟩,
  ⟨1447, [181, 13, 7]⟩,
  ⟨1453, [727, 13, 7]⟩,
  ⟨1663, [13, 7]⟩,
  ⟨1777, [127, 7]⟩,
  ⟨1783, [223, 7]⟩,
  ⟨1951, [61, 31]⟩,
  ⟨2113, [151, 19, 7, 5, 3]⟩,
  ⟨2293, [37, 31, 19, 5, 3]⟩,
  ⟨2677, [103, 13, 7]⟩,
  ⟨3121, [223, 7]⟩,
  ⟨3301, [127, 13, 7]⟩,
  ⟨3457, [19, 13, 7, 5, 3]⟩,
  ⟨3463, [433, 31, 7]⟩,
  ⟨3583, [7]⟩,
  ⟨3847, [37, 19, 13, 7, 5, 3]⟩,
  ⟨3967, [31]⟩,
  ⟨4513, [61, 37, 31, 19, 5, 3]⟩,
  ⟨4831, [151, 19, 5, 3]⟩,
  ⟨5623, [37, 19, 5, 3]⟩,
  ⟨5641, [31, 13, 7]⟩,
  ⟨5737, [151, 19, 5, 3]⟩,
  ⟨5791, [181, 13, 7]⟩,
  ⟨6343, [61, 31, 13, 7]⟩,
  ⟨6733, [37, 19, 13, 7, 5, 3]⟩,
  ⟨6823, [853, 61, 31, 7]⟩,
  ⟨7591, [73, 37, 19, 13, 7, 5, 3]⟩,
  ⟨7621, [103, 37, 19, 13, 7, 5, 3]⟩,
  ⟨7873, [127, 31]⟩,
  ⟨7927, [991, 31]⟩,
  ⟨7933, [3967, 31]⟩,
  ⟨8167, [1021, 73, 37, 19, 7, 5, 3]⟩,
  ⟨8191, []⟩,
  ⟨8287, [37, 19, 7, 5, 3]⟩,
  ⟨9343, [73, 37, 19, 5, 3]⟩,
  ⟨9397, [127, 37, 19, 5, 3]⟩,
  ⟨9661, [4831, 151, 19, 5, 3]⟩,
  ⟨10177, [727, 13, 7]⟩,
  ⟨10711, [103, 13, 7]⟩,
  ⟨11173, [151, 37, 19, 5, 3]⟩,
  ⟨11257, [433, 31, 13, 7]⟩,
  ⟨11941, [853, 61, 31, 7]⟩,
  ⟨12487, [223, 7]⟩,
  ⟨13183, [103, 13, 7]⟩,
  ⟨13831, [19, 13, 7, 5, 3]⟩,
  ⟨13873, [991, 31, 7]⟩,
  ⟨14293, [1021, 73, 37, 19, 7, 5, 3]⟩,
  ⟨15241, [7621, 103, 37, 19, 13, 7, 5, 3]⟩,
  ⟨15313, [31, 19, 13, 7, 5, 3]⟩,
  ⟨15391, [37, 19, 13, 7, 5, 3]⟩,
  ⟨15493, [127, 61, 31]⟩,
  ⟨15583, [487, 61, 31]⟩,
  ⟨15607, [1951, 61, 31]⟩,
  ⟨16057, [37, 31, 19, 7, 5, 3]⟩,
  ⟨16333, [8167, 1021, 73, 37, 19, 7, 5, 3]⟩,
  ⟨16381, [8191]⟩,
  ⟨16453, [433, 31, 19, 7, 5, 3]⟩,
  ⟨16573, [8287, 37, 19, 7, 5, 3]⟩,
  ⟨16903, [2113, 151, 19, 7, 5, 3]⟩,
  ⟨16981, [1213, 607, 19, 7, 5, 3]⟩,
  ⟨18541, [127, 73, 37, 19, 5, 3]⟩,
  ⟨18793, [9397, 127, 37, 19, 5, 3]⟩,
  ⟨19417, [73, 37, 19, 7, 5, 3]⟩,
  ⟨19423, [607, 19, 5, 3]⟩,
  ⟨20341, [1453, 727, 13, 7]⟩,
  ⟨20353, [10177, 727, 13, 7]⟩,
  ⟨21397, [823, 103, 13, 7]⟩,
  ⟨22567, [31, 13, 7]⟩,
  ⟨23071, [103, 13, 7]⟩,
  ⟨23167, [181, 13, 7]⟩,
  ⟨24247, [433, 31, 7]⟩,
  ⟨24877, [1777, 127, 7]⟩,
  ⟨24967, [3121, 223, 7]⟩,
  ⟨26161, [127, 103, 13, 7]⟩,
  ⟨26407, [3301, 127, 13, 7]⟩,
  ⟨27271, [487, 61, 31, 7]⟩,
  ⟨27397, [103, 19, 13, 7, 5, 3]⟩,
  ⟨27481, [151, 19, 13, 7, 5, 3]⟩,
  ⟨28447, [127, 7]⟩,
  ⟨28663, [3583, 7]⟩,
  ⟨29581, [2113, 151, 19, 7, 5, 3]⟩,
  ⟨30133, [61, 31, 19, 13, 7, 5, 3]⟩,
  ⟨30367, [73, 37, 19, 13, 7, 5, 3]⟩,
  ⟨30781, [15391, 37, 19, 13, 7, 5, 3]⟩,
  ⟨31231, [61, 31]⟩,
  ⟨32413, [853, 61, 31, 19, 7, 5, 3]⟩,
  ⟨32941, [181, 13, 7]⟩,
  ⟨32983, [31, 19, 7, 5, 3]⟩,
  ⟨33151, [37, 19, 7, 5, 3]⟩,
  ⟨33961, [16981, 1213, 607, 19, 7, 5, 3]⟩,
  ⟨36037, [487, 61, 37, 31, 19, 5, 3]⟩,
  ⟨36061, [73, 37, 19, 13, 7, 5, 3]⟩,
  ⟨37087, [61, 31, 19, 5, 3]⟩,
  ⟨37447, [151, 31, 19, 5, 3]⟩,
  ⟨37591, [127, 37, 19, 5, 3]⟩,
  ⟨37633, [607, 31, 19, 5, 3]⟩,
  ⟨37657, [991, 31, 19, 5, 3]⟩,
  ⟨37813, [73, 37, 19, 7, 5, 3]⟩,
  ⟨38833, [19417, 73, 37, 19, 7, 5, 3]⟩,
  ⟨39367, [37, 19, 7, 5, 3]⟩,
  ⟨40543, [181, 13, 7]⟩,
  ⟨42793, [21397, 823, 103, 13, 7]⟩,
  ⟨43237, [1663, 13, 7]⟩,
  ⟨44383, [73, 37, 19, 5, 3]⟩,
  ⟨44701, [103, 31, 13, 7]⟩,
  ⟨44887, [181, 31, 13, 7]⟩,
  ⟨44917, [607, 37, 19, 5, 3]⟩,
  ⟨44983, [5623, 37, 19, 5, 3]⟩,
  ⟨45127, [5641, 31, 13, 7]⟩,
  ⟨46093, [1213, 607, 19, 5, 3]⟩,
  ⟨46141, [23071, 103, 13, 7]⟩,
  ⟨46327, [5791, 181, 13, 7]⟩,
  ⟨46591, [13, 7]⟩,
  ⟨48397, [3457, 19, 13, 7, 5, 3]⟩,
  ⟨48481, [3463, 433, 31, 7]⟩,
  ⟨50263, [103, 61, 31, 13, 7]⟩,
  ⟨50647, [487, 61, 31, 13, 7]⟩,
  ⟨52321, [26161, 127, 103, 13, 7]⟩,
  ⟨52813, [26407, 3301, 127, 13, 7]⟩,
  ⟨53353, [103, 37, 19, 13, 7, 5, 3]⟩,
  ⟨53857, [3847, 37, 19, 13, 7, 5, 3]⟩,
  ⟨54541, [27271, 487, 61, 31, 7]⟩,
  ⟨54583, [6823, 853, 61, 31, 7]⟩,
  ⟨55117, [127, 31, 7]⟩,
  ⟨55213, [1453, 727, 19, 13, 7, 5, 3]⟩,
  ⟨56893, [28447, 127, 7]⟩,
  ⟨59617, [2293, 37, 31, 19, 13, 7, 5, 3]⟩,
  ⟨60727, [7591, 73, 37, 19, 13, 7, 5, 3]⟩,
  ⟨60733, [30367, 73, 37, 19, 13, 7, 5, 3]⟩,
  ⟨60901, [823, 103, 37, 19, 13, 7, 5, 3]⟩,
  ⟨61441, [991, 31]⟩,
  ⟨61561, [30781, 15391, 37, 19, 13, 7, 5, 3]⟩,
  ⟨62983, [7873, 127, 31]⟩,
  ⟨63127, [607, 19, 13, 7, 5, 3]⟩,
  ⟨63463, [7933, 3967, 31]⟩,
  ⟨63487, [31]⟩,
  ⟨64231, [37, 31, 19, 7, 5, 3]⟩,
  ⟨65407, [73, 37, 19, 7, 5, 3]⟩]

theorem headRowsDerived : headRows.all (fun row=>derives 65536 [row.p] row.extra)=true := by decide +kernel

private def must0 : List ℕ := [3, 5, 19, 7, 31, 223]
private def ban0 : List ℕ := [607, 991]
private def pool0 : List ℕ := [3, 5, 7, 19, 31, 223, 1783, 3967, 7933, 8191, 16381, 63463, 63487]
private theorem poolEq0 : survivors headRows must0 ban0=pool0 := by decide +kernel
private theorem cap0 : upperValue 65536 pool0 ≤ 19999/10000 := by decide +kernel

private def must1 : List ℕ := [3, 5, 19, 7, 31, 433]
private def ban1 : List ℕ := [223]
private def pool1 : List ℕ := [3, 5, 7, 19, 31, 433, 607, 1213, 3463, 8191, 16381, 16453, 19423]
private theorem poolEq1 : survivors headRows must1 ban1=pool1 := by decide +kernel
private theorem cap1 : upperValue 65536 pool1 ≤ 19999/10000 := by decide +kernel

private def must2 : List ℕ := [3, 5, 19, 7, 31, 607]
private def ban2 : List ℕ := [223, 433]
private def pool2 : List ℕ := [3, 5, 7, 19, 31, 607, 991, 1213, 3583, 3967, 7927, 7933, 8191, 13873, 16381, 16981, 19423, 28663, 33961, 37633, 63463, 63487]
private theorem poolEq2 : survivors headRows must2 ban2=pool2 := by decide +kernel
private theorem cap2 : upperValue 65536 pool2 ≤ 19999/10000 := by decide +kernel

private def must3 : List ℕ := [3, 5, 19, 7, 31]
private def ban3 : List ℕ := [223, 433, 607]
private def pool3 : List ℕ := [3, 5, 7, 19, 31, 991, 1063, 3583, 3967, 7927, 7933, 8191, 13873, 16381, 28663, 32983, 37657, 63463, 63487]
private theorem poolEq3 : survivors headRows must3 ban3=pool3 := by decide +kernel
private theorem cap3 : upperValue 65536 pool3 ≤ 19999/10000 := by decide +kernel

private def must4 : List ℕ := [3, 5, 19, 7, 37, 127]
private def ban4 : List ℕ := [31]
private def pool4 : List ℕ := [3, 5, 7, 19, 37, 127, 1777, 3583, 8191, 8287, 9397, 16381, 16573, 18793, 28447, 28663, 33151, 37591, 56893]
private theorem poolEq4 : survivors headRows must4 ban4=pool4 := by decide +kernel
private theorem cap4 : upperValue 65536 pool4 ≤ 19999/10000 := by decide +kernel

private def must5 : List ℕ := [3, 5, 19, 7, 37]
private def ban5 : List ℕ := [31, 127]
private def pool5 : List ℕ := [3, 5, 7, 19, 37, 223, 1783, 3583, 8191, 8287, 16381, 16573, 28663, 33151]
private theorem poolEq5 : survivors headRows must5 ban5=pool5 := by decide +kernel
private theorem cap5 : upperValue 65536 pool5 ≤ 19999/10000 := by decide +kernel

private def must6 : List ℕ := [3, 5, 19, 7]
private def ban6 : List ℕ := [31, 37]
private def pool6 : List ℕ := [3, 5, 7, 19, 127, 151, 223, 607, 1063, 1213, 1777, 1783, 2113, 3583, 4831, 8191, 9661, 16381, 16903, 16981, 19423, 28447, 28663, 33961, 56893]
private theorem poolEq6 : survivors headRows must6 ban6=pool6 := by decide +kernel
private theorem cap6 : upperValue 65536 pool6 ≤ 19999/10000 := by decide +kernel

private def must7 : List ℕ := [3, 5, 19]
private def ban7 : List ℕ := [7]
private def pool7 : List ℕ := [3, 5, 19, 31, 37, 61, 73, 127, 151, 487, 607, 991, 1213, 1951, 2293, 3967, 4513, 4831, 7873, 7927, 7933, 8191, 9343, 9397, 9661, 15493, 15583, 15607, 16381, 18541, 18793, 19423, 31231, 36037, 37087, 37447, 37591, 37633, 37657, 62983, 63463, 63487]
private theorem poolEq7 : survivors headRows must7 ban7=pool7 := by decide +kernel
private theorem cap7 : upperValue 65536 pool7 ≤ 19999/10000 := by decide +kernel

theorem forcedPrimes {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : 3∈simples n)
    (h5 : 5∈simples n) (h19 : 19∈simples n) (hi : ∀r∈repeats n,65536<r)
    (near : 19999/10000<upperValue 65536 (windowHead n 65536).toList) :
    7∈simples n ∧ 31∈simples n ∧ 223∈simples n ∧ (607∈simples n ∨ 991∈simples n) := by
  classical
  have cv := Nineteen.cover hn h3 h5 h19 hi
  have eq : headRows.map Row.p=primes16 := by decide +kernel
  rw [←eq] at cv
  have branch (must ban : List ℕ) (yes : SimpleList n must) (no : ∀q∈ban,q∉simples n) :=
    headBound (by decide : 4≤65536) _ (survivors_cover hn hi headRows cv headRowsDerived must ban yes no)
  by_cases h7 : 7∈simples n
  · by_cases h31 : 31∈simples n
    · by_cases h223 : 223∈simples n
      · by_cases h607 : 607∈simples n
        · exact ⟨h7,h31,h223,by aesop⟩
        · by_cases h991 : 991∈simples n
          · exact ⟨h7,h31,h223,by aesop⟩
          · have h := branch must0 ban0 (by simp [SimpleList,must0]; aesop) (by simp [ban0]; aesop)
            rw [poolEq0] at h
            exact (not_lt_of_ge (h.trans cap0) near).elim
      · by_cases h433 : 433∈simples n
        · have h := branch must1 ban1 (by simp [SimpleList,must1]; aesop) (by simp [ban1]; aesop)
          rw [poolEq1] at h
          exact (not_lt_of_ge (h.trans cap1) near).elim
        · by_cases h607 : 607∈simples n
          · have h := branch must2 ban2 (by simp [SimpleList,must2]; aesop) (by simp [ban2]; aesop)
            rw [poolEq2] at h
            exact (not_lt_of_ge (h.trans cap2) near).elim
          · have h := branch must3 ban3 (by simp [SimpleList,must3]; aesop) (by simp [ban3]; aesop)
            rw [poolEq3] at h
            exact (not_lt_of_ge (h.trans cap3) near).elim
    · by_cases h37 : 37∈simples n
      · by_cases h127 : 127∈simples n
        · have h := branch must4 ban4 (by simp [SimpleList,must4]; aesop) (by simp [ban4]; aesop)
          rw [poolEq4] at h
          exact (not_lt_of_ge (h.trans cap4) near).elim
        · have h := branch must5 ban5 (by simp [SimpleList,must5]; aesop) (by simp [ban5]; aesop)
          rw [poolEq5] at h
          exact (not_lt_of_ge (h.trans cap5) near).elim
      · have h := branch must6 ban6 (by simp [SimpleList,must6]; aesop) (by simp [ban6]; aesop)
        rw [poolEq6] at h
        exact (not_lt_of_ge (h.trans cap6) near).elim
  · have h := branch must7 ban7 (by simp [SimpleList,must7]; aesop) (by simp [ban7]; aesop)
    rw [poolEq7] at h
    exact (not_lt_of_ge (h.trans cap7) near).elim

#print axioms forcedPrimes
end Erdos1052.RepeatedMassSieve.Nineteen

