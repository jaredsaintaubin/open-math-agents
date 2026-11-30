import SimpleSupportCertificate1052

/-! Nine cases for the small primes in the branch with supplier 79. -/
namespace Erdos1052.RepeatedMassSieve.SeventyNine
open Finset FablePrefixGap1052
set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

def rows : List Row := [
  ⟨3, []⟩,
  ⟨5, [3]⟩,
  ⟨7, []⟩,
  ⟨13, [7]⟩,
  ⟨31, []⟩,
  ⟨61, [31]⟩,
  ⟨79, [5, 3]⟩,
  ⟨103, [13, 7]⟩,
  ⟨127, []⟩,
  ⟨157, [79, 5, 3]⟩,
  ⟨181, [13, 7]⟩,
  ⟨223, [7]⟩,
  ⟨313, [157, 79, 5, 3]⟩,
  ⟨433, [31, 7]⟩,
  ⟨487, [61, 31]⟩,
  ⟨631, [79, 5, 3]⟩,
  ⟨727, [13, 7]⟩,
  ⟨823, [103, 13, 7]⟩,
  ⟨853, [61, 31, 7]⟩,
  ⟨991, [31]⟩,
  ⟨1447, [181, 13, 7]⟩,
  ⟨1453, [727, 13, 7]⟩,
  ⟨1663, [13, 7]⟩,
  ⟨1777, [127, 7]⟩,
  ⟨1783, [223, 7]⟩,
  ⟨1951, [61, 31]⟩,
  ⟨2053, [79, 13, 7, 5, 3]⟩,
  ⟨2503, [313, 157, 79, 5, 3]⟩,
  ⟨2677, [103, 13, 7]⟩,
  ⟨3121, [223, 7]⟩,
  ⟨3301, [127, 13, 7]⟩,
  ⟨3463, [433, 31, 7]⟩,
  ⟨3583, [7]⟩,
  ⟨3967, [31]⟩,
  ⟨4423, [79, 7, 5, 3]⟩,
  ⟨5023, [157, 79, 5, 3]⟩,
  ⟨5641, [31, 13, 7]⟩,
  ⟨5791, [181, 13, 7]⟩,
  ⟨6343, [61, 31, 13, 7]⟩,
  ⟨6823, [853, 61, 31, 7]⟩,
  ⟨7873, [127, 31]⟩,
  ⟨7927, [991, 31]⟩,
  ⟨7933, [3967, 31]⟩,
  ⟨8191, []⟩,
  ⟨9733, [157, 79, 31, 5, 3]⟩,
  ⟨10111, [79, 5, 3]⟩,
  ⟨10177, [727, 13, 7]⟩,
  ⟨10711, [103, 13, 7]⟩,
  ⟨11257, [433, 31, 13, 7]⟩,
  ⟨11941, [853, 61, 31, 7]⟩,
  ⟨12487, [223, 7]⟩,
  ⟨13183, [103, 13, 7]⟩,
  ⟨13873, [991, 31, 7]⟩,
  ⟨15493, [127, 61, 31]⟩,
  ⟨15583, [487, 61, 31]⟩,
  ⟨15607, [1951, 61, 31]⟩,
  ⟨16273, [103, 79, 13, 7, 5, 3]⟩,
  ⟨16381, [8191]⟩,
  ⟨20023, [2503, 313, 157, 79, 5, 3]⟩,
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
  ⟨28447, [127, 7]⟩,
  ⟨28573, [157, 79, 13, 7, 5, 3]⟩,
  ⟨28597, [181, 79, 13, 7, 5, 3]⟩,
  ⟨28663, [3583, 7]⟩,
  ⟨31231, [61, 31]⟩,
  ⟨32341, [157, 103, 79, 13, 7, 5, 3]⟩,
  ⟨32941, [181, 13, 7]⟩,
  ⟨39877, [157, 127, 79, 5, 3]⟩,
  ⟨40063, [313, 157, 79, 5, 3]⟩,
  ⟨40543, [181, 13, 7]⟩,
  ⟨42793, [21397, 823, 103, 13, 7]⟩,
  ⟨43237, [1663, 13, 7]⟩,
  ⟨44701, [103, 31, 13, 7]⟩,
  ⟨44887, [181, 31, 13, 7]⟩,
  ⟨45127, [5641, 31, 13, 7]⟩,
  ⟨46141, [23071, 103, 13, 7]⟩,
  ⟨46327, [5791, 181, 13, 7]⟩,
  ⟨46591, [13, 7]⟩,
  ⟨48481, [3463, 433, 31, 7]⟩,
  ⟨50263, [103, 61, 31, 13, 7]⟩,
  ⟨50647, [487, 61, 31, 13, 7]⟩,
  ⟨52321, [26161, 127, 103, 13, 7]⟩,
  ⟨52813, [26407, 3301, 127, 13, 7]⟩,
  ⟨53377, [2053, 79, 13, 7, 5, 3]⟩,
  ⟨54541, [27271, 487, 61, 31, 7]⟩,
  ⟨54583, [6823, 853, 61, 31, 7]⟩,
  ⟨55117, [127, 31, 7]⟩,
  ⟨56893, [28447, 127, 7]⟩,
  ⟨57193, [28597, 181, 79, 13, 7, 5, 3]⟩,
  ⟨61441, [991, 31]⟩,
  ⟨62983, [7873, 127, 31]⟩,
  ⟨63463, [7933, 3967, 31]⟩,
  ⟨63487, [31]⟩]

theorem rowsDerived : rows.all (fun row=>derives 65536 [row.p] row.extra)=true := by decide +kernel

def yes0 : List ℕ := [3, 5, 7, 13, 79, 631]
def no0 : List ℕ := []
def pool0 : List ℕ := [3, 5, 7, 13, 79, 631, 1663, 8191, 16381]
private theorem pool0_eq : survivors rows yes0 no0=pool0 := by decide +kernel
private theorem bound0 : upperValue 65536 pool0 ≤ 19999/10000 := by decide +kernel

def yes1 : List ℕ := [3, 5, 7, 13, 79]
def no1 : List ℕ := [631]
def pool1 : List ℕ := [3, 5, 7, 13, 79, 1663, 2053, 8191, 10111, 16381]
private theorem pool1_eq : survivors rows yes1 no1=pool1 := by decide +kernel
private theorem bound1 : upperValue 65536 pool1 ≤ 19999/10000 := by decide +kernel

def yes2 : List ℕ := [3, 5, 7, 31, 61, 79, 127, 157, 223]
def no2 : List ℕ := [13]
def pool2 : List ℕ := [3, 5, 7, 31, 61, 79, 127, 157, 223, 313, 487, 1783, 1951, 2503, 5023, 8191, 15493, 15583, 15607, 16381, 20023, 31231, 39877, 40063]
private theorem pool2_eq : survivors rows yes2 no2=pool2 := by decide +kernel
private theorem bound2 : upperValue 65536 pool2 ≤ 19999/10000 := by decide +kernel

def yes3 : List ℕ := [3, 5, 7, 31, 61, 79, 127, 157]
def no3 : List ℕ := [13, 223]
def pool3 : List ℕ := [3, 5, 7, 31, 61, 79, 127, 157, 313, 487, 853, 1777, 1951, 2503, 3583, 5023, 6823, 8191, 15493, 15583, 15607, 16381, 20023, 27271, 28447, 28663, 31231, 39877, 40063, 54541, 54583, 56893]
private theorem pool3_eq : survivors rows yes3 no3=pool3 := by decide +kernel
private theorem bound3 : upperValue 65536 pool3 ≤ 19999/10000 := by decide +kernel

def yes4 : List ℕ := [3, 5, 7, 31, 61, 79, 127]
def no4 : List ℕ := [13, 157]
def pool4 : List ℕ := [3, 5, 7, 31, 61, 79, 127, 223, 487, 631, 853, 1777, 1783, 1951, 3583, 4423, 6823, 8191, 10111, 15493, 15583, 15607, 16381, 27271, 28447, 28663, 31231, 54541, 54583, 56893]
private theorem pool4_eq : survivors rows yes4 no4=pool4 := by decide +kernel
private theorem bound4 : upperValue 65536 pool4 ≤ 19999/10000 := by decide +kernel

def yes5 : List ℕ := [3, 5, 7, 31, 61, 79]
def no5 : List ℕ := [13, 127]
def pool5 : List ℕ := [3, 5, 7, 31, 61, 79, 157, 223, 313, 487, 631, 853, 1783, 1951, 2503, 3583, 4423, 5023, 6823, 8191, 10111, 15583, 15607, 16381, 20023, 27271, 28663, 31231, 40063, 54541, 54583]
private theorem pool5_eq : survivors rows yes5 no5=pool5 := by decide +kernel
private theorem bound5 : upperValue 65536 pool5 ≤ 19999/10000 := by decide +kernel

def yes6 : List ℕ := [3, 5, 7, 31, 79]
def no6 : List ℕ := [13, 61]
def pool6 : List ℕ := [3, 5, 7, 31, 79, 127, 157, 223, 313, 433, 631, 991, 1777, 1783, 2503, 3463, 3583, 3967, 4423, 5023, 7873, 7927, 7933, 8191, 9733, 10111, 13873, 16381, 20023, 28447, 28663, 39877, 40063, 55117, 56893, 62983, 63463, 63487]
private theorem pool6_eq : survivors rows yes6 no6=pool6 := by decide +kernel
private theorem bound6 : upperValue 65536 pool6 ≤ 19999/10000 := by decide +kernel

def yes7 : List ℕ := [3, 5, 7, 79]
def no7 : List ℕ := [13, 31]
def pool7 : List ℕ := [3, 5, 7, 79, 127, 157, 223, 313, 631, 1777, 1783, 2503, 3583, 4423, 5023, 8191, 10111, 16381, 20023, 28447, 28663, 39877, 40063, 56893]
private theorem pool7_eq : survivors rows yes7 no7=pool7 := by decide +kernel
private theorem bound7 : upperValue 65536 pool7 ≤ 19999/10000 := by decide +kernel

def yes8 : List ℕ := [3, 5, 79]
def no8 : List ℕ := [7]
def pool8 : List ℕ := [3, 5, 31, 61, 79, 127, 157, 313, 487, 631, 991, 1951, 2503, 3967, 5023, 7873, 7927, 7933, 8191, 9733, 10111, 15493, 15583, 15607, 16381, 20023, 31231, 39877, 40063, 62983, 63463, 63487]
private theorem pool8_eq : survivors rows yes8 no8=pool8 := by decide +kernel
private theorem bound8 : upperValue 65536 pool8 ≤ 19999/10000 := by decide +kernel

theorem finiteBound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : 3∈simples n)
    (h5 : 5∈simples n) (h79 : 79∈simples n) (hi : ∀r∈repeats n,65536<r)
    (cover : Covers n 65536 (rows.map Row.p)) :
    upperValue 65536 (windowHead n 65536).toList ≤ 19999/10000 := by
  classical
  have branch (must ban : List ℕ) (yes : SimpleList n must) (no : ∀q∈ban,q∉simples n) :=
    headBound (by decide : 4≤65536) _ (survivors_cover hn hi rows cover rowsDerived must ban yes no)
  by_cases h7 : 7∈simples n
  · by_cases h13 : 13∈simples n
    · by_cases h631 : 631∈simples n
      · have h := branch yes0 no0 (by simp [SimpleList,yes0]; aesop) (by simp [no0])
        rw [pool0_eq] at h
        exact h.trans bound0
      · have h := branch yes1 no1 (by simp [SimpleList,yes1]; aesop) (by simp [no1]; aesop)
        rw [pool1_eq] at h
        exact h.trans bound1
    · by_cases h31 : 31∈simples n
      · by_cases h61 : 61∈simples n
        · by_cases h127 : 127∈simples n
          · by_cases h157 : 157∈simples n
            · by_cases h223 : 223∈simples n
              · have h := branch yes2 no2 (by simp [SimpleList,yes2]; aesop) (by simp [no2]; aesop)
                rw [pool2_eq] at h
                exact h.trans bound2
              · have h := branch yes3 no3 (by simp [SimpleList,yes3]; aesop) (by simp [no3]; aesop)
                rw [pool3_eq] at h
                exact h.trans bound3
            · have h := branch yes4 no4 (by simp [SimpleList,yes4]; aesop) (by simp [no4]; aesop)
              rw [pool4_eq] at h
              exact h.trans bound4
          · have h := branch yes5 no5 (by simp [SimpleList,yes5]; aesop) (by simp [no5]; aesop)
            rw [pool5_eq] at h
            exact h.trans bound5
        · have h := branch yes6 no6 (by simp [SimpleList,yes6]; aesop) (by simp [no6]; aesop)
          rw [pool6_eq] at h
          exact h.trans bound6
      · have h := branch yes7 no7 (by simp [SimpleList,yes7]; aesop) (by simp [no7]; aesop)
        rw [pool7_eq] at h
        exact h.trans bound7
  · have h := branch yes8 no8 (by simp [SimpleList,yes8]; aesop) (by simp [no8]; aesop)
    rw [pool8_eq] at h
    exact h.trans bound8

#print axioms finiteBound
end Erdos1052.RepeatedMassSieve.SeventyNine

