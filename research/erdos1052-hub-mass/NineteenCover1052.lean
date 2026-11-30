import SimpleSupportCover1052
import TrialPrime1052

/-! Finite lists covering the small simple primes when 5 and 19 supply 3 and 5. -/
namespace Erdos1052.RepeatedMassSieve.Nineteen
open Finset FablePrefixGap1052
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

def primes1 : List ℕ := []
def primes2 : List ℕ := [3]
def primes3 : List ℕ := [3, 5, 7]
def primes4 : List ℕ := [3, 5, 7, 13]
def primes5 : List ℕ := [3, 5, 7, 13, 19, 31]
def primes6 : List ℕ := [3, 5, 7, 13, 19, 31, 37, 61]
def primes7 : List ℕ := [3, 5, 7, 13, 19, 31, 37, 61, 73, 103, 127]
def primes8 : List ℕ := [3, 5, 7, 13, 19, 31, 37, 61, 73, 103, 127, 151, 181, 223]
def primes9 : List ℕ := [3, 5, 7, 13, 19, 31, 37, 61, 73, 103, 127, 151, 181, 223, 433, 487]
def primes10 : List ℕ := [3, 5, 7, 13, 19, 31, 37, 61, 73, 103, 127, 151, 181, 223, 433, 487, 607, 727, 823, 853, 991, 1021]
def primes11 : List ℕ := [3, 5, 7, 13, 19, 31, 37, 61, 73, 103, 127, 151, 181, 223, 433, 487, 607, 727, 823, 853, 991, 1021, 1063, 1213, 1447, 1453, 1663, 1777, 1783, 1951]
def primes12 : List ℕ := [3, 5, 7, 13, 19, 31, 37, 61, 73, 103, 127, 151, 181, 223, 433, 487, 607, 727, 823, 853, 991, 1021, 1063, 1213, 1447, 1453, 1663, 1777, 1783, 1951, 2113, 2293, 2677, 3121, 3301, 3457, 3463, 3583, 3847, 3967]
def primes13 : List ℕ := [3, 5, 7, 13, 19, 31, 37, 61, 73, 103, 127, 151, 181, 223, 433, 487, 607, 727, 823, 853, 991, 1021, 1063, 1213, 1447, 1453, 1663, 1777, 1783, 1951, 2113, 2293, 2677, 3121, 3301, 3457, 3463, 3583, 3847, 3967, 4513, 4831, 5623, 5641, 5737, 5791, 6343, 6733, 6823, 7591, 7621, 7873, 7927, 7933, 8167, 8191]
def primes14 : List ℕ := [3, 5, 7, 13, 19, 31, 37, 61, 73, 103, 127, 151, 181, 223, 433, 487, 607, 727, 823, 853, 991, 1021, 1063, 1213, 1447, 1453, 1663, 1777, 1783, 1951, 2113, 2293, 2677, 3121, 3301, 3457, 3463, 3583, 3847, 3967, 4513, 4831, 5623, 5641, 5737, 5791, 6343, 6733, 6823, 7591, 7621, 7873, 7927, 7933, 8167, 8191, 8287, 9343, 9397, 9661, 10177, 10711, 11173, 11257, 11941, 12487, 13183, 13831, 13873, 14293, 15241, 15313, 15391, 15493, 15583, 15607, 16057, 16333, 16381]
def primes15 : List ℕ := [3, 5, 7, 13, 19, 31, 37, 61, 73, 103, 127, 151, 181, 223, 433, 487, 607, 727, 823, 853, 991, 1021, 1063, 1213, 1447, 1453, 1663, 1777, 1783, 1951, 2113, 2293, 2677, 3121, 3301, 3457, 3463, 3583, 3847, 3967, 4513, 4831, 5623, 5641, 5737, 5791, 6343, 6733, 6823, 7591, 7621, 7873, 7927, 7933, 8167, 8191, 8287, 9343, 9397, 9661, 10177, 10711, 11173, 11257, 11941, 12487, 13183, 13831, 13873, 14293, 15241, 15313, 15391, 15493, 15583, 15607, 16057, 16333, 16381, 16453, 16573, 16903, 16981, 18541, 18793, 19417, 19423, 20341, 20353, 21397, 22567, 23071, 23167, 24247, 24877, 24967, 26161, 26407, 27271, 27397, 27481, 28447, 28663, 29581, 30133, 30367, 30781, 31231, 32413]
def primes16 : List ℕ := [3, 5, 7, 13, 19, 31, 37, 61, 73, 103, 127, 151, 181, 223, 433, 487, 607, 727, 823, 853, 991, 1021, 1063, 1213, 1447, 1453, 1663, 1777, 1783, 1951, 2113, 2293, 2677, 3121, 3301, 3457, 3463, 3583, 3847, 3967, 4513, 4831, 5623, 5641, 5737, 5791, 6343, 6733, 6823, 7591, 7621, 7873, 7927, 7933, 8167, 8191, 8287, 9343, 9397, 9661, 10177, 10711, 11173, 11257, 11941, 12487, 13183, 13831, 13873, 14293, 15241, 15313, 15391, 15493, 15583, 15607, 16057, 16333, 16381, 16453, 16573, 16903, 16981, 18541, 18793, 19417, 19423, 20341, 20353, 21397, 22567, 23071, 23167, 24247, 24877, 24967, 26161, 26407, 27271, 27397, 27481, 28447, 28663, 29581, 30133, 30367, 30781, 31231, 32413, 32941, 32983, 33151, 33961, 36037, 36061, 37087, 37447, 37591, 37633, 37657, 37813, 38833, 39367, 40543, 42793, 43237, 44383, 44701, 44887, 44917, 44983, 45127, 46093, 46141, 46327, 46591, 48397, 48481, 50263, 50647, 52321, 52813, 53353, 53857, 54541, 54583, 55117, 55213, 56893, 59617, 60727, 60733, 60901, 61441, 61561, 62983, 63127, 63463, 63487, 64231, 65407]

private theorem checked {qs ds : List ℕ} {X k : ℕ}
    (ok : (extensions qs X k).all (fun p=>decide (p≤X → Erdos1052.TrialPrime.check p=true → p∈ds))=true) :
    (extensions qs X k).all (fun p=>decide (p≤X → p.Prime → p∈ds))=true := by
  simp only [List.all_eq_true,decide_eq_true_eq] at ok ⊢
  exact fun p hp le pr=>ok p hp le (Erdos1052.TrialPrime.check_of_prime pr)

theorem cover {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : 3∈simples n)
    (h5 : 5∈simples n) (h19 : 19∈simples n) (hi : ∀r∈repeats n,65536<r) :
    Covers n 65536 primes16 := by
  have c1 : Covers n 2 primes1 := by
    intro p hp le
    have ⟨prime,odd⟩ := simple_prime hp
    have := prime.two_le
    omega
  have c2 : Covers n 4 primes2 := coverStepWith (k:=2) hn h3 h5 h19 (by decide)
    (fun r hr=>(by decide : 2≤65536).trans_lt (hi r hr)) (by decide) (by decide)
    primes1 primes2 c1 (by
      rintro p (rfl|rfl) h
      · omega
      · omega) (checked (by decide +kernel))
  have c3 : Covers n 8 primes3 := coverStepWith (k:=3) hn h3 h5 h19 (by decide)
    (fun r hr=>(by decide : 4≤65536).trans_lt (hi r hr)) (by decide) (by decide)
    primes2 primes3 c2 (by
      rintro p (rfl|rfl) h
      · decide
      · omega) (checked (by decide +kernel))
  have c4 : Covers n 16 primes4 := coverStepWith (k:=4) hn h3 h5 h19 (by decide)
    (fun r hr=>(by decide : 8≤65536).trans_lt (hi r hr)) (by decide) (by decide)
    primes3 primes4 c3 (by
      rintro p (rfl|rfl) h
      · decide
      · omega) (checked (by decide +kernel))
  have c5 : Covers n 32 primes5 := coverStepWith (k:=5) hn h3 h5 h19 (by decide)
    (fun r hr=>(by decide : 16≤65536).trans_lt (hi r hr)) (by decide) (by decide)
    primes4 primes5 c4 (by
      rintro p (rfl|rfl) h
      · decide
      · decide) (checked (by decide +kernel))
  have c6 : Covers n 64 primes6 := coverStepWith (k:=6) hn h3 h5 h19 (by decide)
    (fun r hr=>(by decide : 32≤65536).trans_lt (hi r hr)) (by decide) (by decide)
    primes5 primes6 c5 (by
      rintro p (rfl|rfl) h
      · decide
      · decide) (checked (by decide +kernel))
  have c7 : Covers n 128 primes7 := coverStepWith (k:=7) hn h3 h5 h19 (by decide)
    (fun r hr=>(by decide : 64≤65536).trans_lt (hi r hr)) (by decide) (by decide)
    primes6 primes7 c6 (by
      rintro p (rfl|rfl) h
      · decide
      · decide) (checked (by decide +kernel))
  have c8 : Covers n 256 primes8 := coverStepWith (k:=8) hn h3 h5 h19 (by decide)
    (fun r hr=>(by decide : 128≤65536).trans_lt (hi r hr)) (by decide) (by decide)
    primes7 primes8 c7 (by
      rintro p (rfl|rfl) h
      · decide
      · decide) (checked (by decide +kernel))
  have c9 : Covers n 512 primes9 := coverStepWith (k:=9) hn h3 h5 h19 (by decide)
    (fun r hr=>(by decide : 256≤65536).trans_lt (hi r hr)) (by decide) (by decide)
    primes8 primes9 c8 (by
      rintro p (rfl|rfl) h
      · decide
      · decide) (checked (by decide +kernel))
  have c10 : Covers n 1024 primes10 := coverStepWith (k:=10) hn h3 h5 h19 (by decide)
    (fun r hr=>(by decide : 512≤65536).trans_lt (hi r hr)) (by decide) (by decide)
    primes9 primes10 c9 (by
      rintro p (rfl|rfl) h
      · decide
      · decide) (checked (by decide +kernel))
  have c11 : Covers n 2048 primes11 := coverStepWith (k:=11) hn h3 h5 h19 (by decide)
    (fun r hr=>(by decide : 1024≤65536).trans_lt (hi r hr)) (by decide) (by decide)
    primes10 primes11 c10 (by
      rintro p (rfl|rfl) h
      · decide
      · decide) (checked (by decide +kernel))
  have c12 : Covers n 4096 primes12 := coverStepWith (k:=12) hn h3 h5 h19 (by decide)
    (fun r hr=>(by decide : 2048≤65536).trans_lt (hi r hr)) (by decide) (by decide)
    primes11 primes12 c11 (by
      rintro p (rfl|rfl) h
      · decide
      · decide) (checked (by decide +kernel))
  have c13 : Covers n 8192 primes13 := coverStepWith (k:=13) hn h3 h5 h19 (by decide)
    (fun r hr=>(by decide : 4096≤65536).trans_lt (hi r hr)) (by decide) (by decide)
    primes12 primes13 c12 (by
      rintro p (rfl|rfl) h
      · decide
      · decide) (checked (by decide +kernel))
  have c14 : Covers n 16384 primes14 := coverStepWith (k:=14) hn h3 h5 h19 (by decide)
    (fun r hr=>(by decide : 8192≤65536).trans_lt (hi r hr)) (by decide) (by decide)
    primes13 primes14 c13 (by
      rintro p (rfl|rfl) h
      · decide
      · decide) (checked (by decide +kernel))
  have c15 : Covers n 32768 primes15 := coverStepWith (k:=15) hn h3 h5 h19 (by decide)
    (fun r hr=>(by decide : 16384≤65536).trans_lt (hi r hr)) (by decide) (by decide)
    primes14 primes15 c14 (by
      rintro p (rfl|rfl) h
      · decide
      · decide) (checked (by decide +kernel))
  have c16 : Covers n 65536 primes16 := coverStepWith (k:=16) hn h3 h5 h19 (by decide)
    (fun r hr=>(by decide : 32768≤65536).trans_lt (hi r hr)) (by decide) (by decide)
    primes15 primes16 c15 (by
      rintro p (rfl|rfl) h
      · decide
      · decide) (checked (by decide +kernel))
  exact c16

#print axioms cover
end Erdos1052.RepeatedMassSieve.Nineteen

