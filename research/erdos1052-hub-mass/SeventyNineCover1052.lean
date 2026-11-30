import SimpleSupportCover1052
import TrialPrime1052

/-! Finite lists covering the small simple primes when 5 and 79 supply 3 and 5. -/
namespace Erdos1052.RepeatedMassSieve.SeventyNine
open Finset FablePrefixGap1052
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

def primes1 : List ℕ := []
def primes2 : List ℕ := [3]
def primes3 : List ℕ := [3, 5, 7]
def primes4 : List ℕ := [3, 5, 7, 13]
def primes5 : List ℕ := [3, 5, 7, 13, 31]
def primes6 : List ℕ := [3, 5, 7, 13, 31, 61]
def primes7 : List ℕ := [3, 5, 7, 13, 31, 61, 79, 103, 127]
def primes8 : List ℕ := [3, 5, 7, 13, 31, 61, 79, 103, 127, 157, 181, 223]
def primes9 : List ℕ := [3, 5, 7, 13, 31, 61, 79, 103, 127, 157, 181, 223, 313, 433, 487]
def primes10 : List ℕ := [3, 5, 7, 13, 31, 61, 79, 103, 127, 157, 181, 223, 313, 433, 487, 631, 727, 823, 853, 991]
def primes11 : List ℕ := [3, 5, 7, 13, 31, 61, 79, 103, 127, 157, 181, 223, 313, 433, 487, 631, 727, 823, 853, 991, 1447, 1453, 1663, 1777, 1783, 1951]
def primes12 : List ℕ := [3, 5, 7, 13, 31, 61, 79, 103, 127, 157, 181, 223, 313, 433, 487, 631, 727, 823, 853, 991, 1447, 1453, 1663, 1777, 1783, 1951, 2053, 2503, 2677, 3121, 3301, 3463, 3583, 3967]
def primes13 : List ℕ := [3, 5, 7, 13, 31, 61, 79, 103, 127, 157, 181, 223, 313, 433, 487, 631, 727, 823, 853, 991, 1447, 1453, 1663, 1777, 1783, 1951, 2053, 2503, 2677, 3121, 3301, 3463, 3583, 3967, 4423, 5023, 5641, 5791, 6343, 6823, 7873, 7927, 7933, 8191]
def primes14 : List ℕ := [3, 5, 7, 13, 31, 61, 79, 103, 127, 157, 181, 223, 313, 433, 487, 631, 727, 823, 853, 991, 1447, 1453, 1663, 1777, 1783, 1951, 2053, 2503, 2677, 3121, 3301, 3463, 3583, 3967, 4423, 5023, 5641, 5791, 6343, 6823, 7873, 7927, 7933, 8191, 9733, 10111, 10177, 10711, 11257, 11941, 12487, 13183, 13873, 15493, 15583, 15607, 16273, 16381]
def primes15 : List ℕ := [3, 5, 7, 13, 31, 61, 79, 103, 127, 157, 181, 223, 313, 433, 487, 631, 727, 823, 853, 991, 1447, 1453, 1663, 1777, 1783, 1951, 2053, 2503, 2677, 3121, 3301, 3463, 3583, 3967, 4423, 5023, 5641, 5791, 6343, 6823, 7873, 7927, 7933, 8191, 9733, 10111, 10177, 10711, 11257, 11941, 12487, 13183, 13873, 15493, 15583, 15607, 16273, 16381, 20023, 20341, 20353, 21397, 22567, 23071, 23167, 24247, 24877, 24967, 26161, 26407, 27271, 28447, 28573, 28597, 28663, 31231, 32341]
def primes16 : List ℕ := [3, 5, 7, 13, 31, 61, 79, 103, 127, 157, 181, 223, 313, 433, 487, 631, 727, 823, 853, 991, 1447, 1453, 1663, 1777, 1783, 1951, 2053, 2503, 2677, 3121, 3301, 3463, 3583, 3967, 4423, 5023, 5641, 5791, 6343, 6823, 7873, 7927, 7933, 8191, 9733, 10111, 10177, 10711, 11257, 11941, 12487, 13183, 13873, 15493, 15583, 15607, 16273, 16381, 20023, 20341, 20353, 21397, 22567, 23071, 23167, 24247, 24877, 24967, 26161, 26407, 27271, 28447, 28573, 28597, 28663, 31231, 32341, 32941, 39877, 40063, 40543, 42793, 43237, 44701, 44887, 45127, 46141, 46327, 46591, 48481, 50263, 50647, 52321, 52813, 53377, 54541, 54583, 55117, 56893, 57193, 61441, 62983, 63463, 63487]

private theorem checked {qs ds : List ℕ} {X k : ℕ}
    (ok : (extensions qs X k).all (fun p=>decide (p≤X → Erdos1052.TrialPrime.check p=true → p∈ds))=true) :
    (extensions qs X k).all (fun p=>decide (p≤X → p.Prime → p∈ds))=true := by
  simp only [List.all_eq_true,decide_eq_true_eq] at ok ⊢
  exact fun p hp le pr=>ok p hp le (Erdos1052.TrialPrime.check_of_prime pr)

theorem cover {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : 3∈simples n)
    (h5 : 5∈simples n) (h79 : 79∈simples n) (hi : ∀r∈repeats n,65536<r) :
    Covers n 65536 primes16 := by
  have c1 : Covers n 2 primes1 := by
    intro p hp le
    have ⟨prime,odd⟩ := simple_prime hp
    have := prime.two_le
    omega
  have c2 : Covers n 4 primes2 := coverStep (k:=2) hn h3 h5 h79
    (fun r hr=>(by decide : 2≤65536).trans_lt (hi r hr)) (by decide) (by decide)
    primes1 primes2 c1 (by
      rintro p (rfl|rfl) h
      · omega
      · omega) (checked (by decide +kernel))
  have c3 : Covers n 8 primes3 := coverStep (k:=3) hn h3 h5 h79
    (fun r hr=>(by decide : 4≤65536).trans_lt (hi r hr)) (by decide) (by decide)
    primes2 primes3 c2 (by
      rintro p (rfl|rfl) h
      · decide
      · omega) (checked (by decide +kernel))
  have c4 : Covers n 16 primes4 := coverStep (k:=4) hn h3 h5 h79
    (fun r hr=>(by decide : 8≤65536).trans_lt (hi r hr)) (by decide) (by decide)
    primes3 primes4 c3 (by
      rintro p (rfl|rfl) h
      · decide
      · omega) (checked (by decide +kernel))
  have c5 : Covers n 32 primes5 := coverStep (k:=5) hn h3 h5 h79
    (fun r hr=>(by decide : 16≤65536).trans_lt (hi r hr)) (by decide) (by decide)
    primes4 primes5 c4 (by
      rintro p (rfl|rfl) h
      · decide
      · omega) (checked (by decide +kernel))
  have c6 : Covers n 64 primes6 := coverStep (k:=6) hn h3 h5 h79
    (fun r hr=>(by decide : 32≤65536).trans_lt (hi r hr)) (by decide) (by decide)
    primes5 primes6 c5 (by
      rintro p (rfl|rfl) h
      · decide
      · omega) (checked (by decide +kernel))
  have c7 : Covers n 128 primes7 := coverStep (k:=7) hn h3 h5 h79
    (fun r hr=>(by decide : 64≤65536).trans_lt (hi r hr)) (by decide) (by decide)
    primes6 primes7 c6 (by
      rintro p (rfl|rfl) h
      · decide
      · decide) (checked (by decide +kernel))
  have c8 : Covers n 256 primes8 := coverStep (k:=8) hn h3 h5 h79
    (fun r hr=>(by decide : 128≤65536).trans_lt (hi r hr)) (by decide) (by decide)
    primes7 primes8 c7 (by
      rintro p (rfl|rfl) h
      · decide
      · decide) (checked (by decide +kernel))
  have c9 : Covers n 512 primes9 := coverStep (k:=9) hn h3 h5 h79
    (fun r hr=>(by decide : 256≤65536).trans_lt (hi r hr)) (by decide) (by decide)
    primes8 primes9 c8 (by
      rintro p (rfl|rfl) h
      · decide
      · decide) (checked (by decide +kernel))
  have c10 : Covers n 1024 primes10 := coverStep (k:=10) hn h3 h5 h79
    (fun r hr=>(by decide : 512≤65536).trans_lt (hi r hr)) (by decide) (by decide)
    primes9 primes10 c9 (by
      rintro p (rfl|rfl) h
      · decide
      · decide) (checked (by decide +kernel))
  have c11 : Covers n 2048 primes11 := coverStep (k:=11) hn h3 h5 h79
    (fun r hr=>(by decide : 1024≤65536).trans_lt (hi r hr)) (by decide) (by decide)
    primes10 primes11 c10 (by
      rintro p (rfl|rfl) h
      · decide
      · decide) (checked (by decide +kernel))
  have c12 : Covers n 4096 primes12 := coverStep (k:=12) hn h3 h5 h79
    (fun r hr=>(by decide : 2048≤65536).trans_lt (hi r hr)) (by decide) (by decide)
    primes11 primes12 c11 (by
      rintro p (rfl|rfl) h
      · decide
      · decide) (checked (by decide +kernel))
  have c13 : Covers n 8192 primes13 := coverStep (k:=13) hn h3 h5 h79
    (fun r hr=>(by decide : 4096≤65536).trans_lt (hi r hr)) (by decide) (by decide)
    primes12 primes13 c12 (by
      rintro p (rfl|rfl) h
      · decide
      · decide) (checked (by decide +kernel))
  have c14 : Covers n 16384 primes14 := coverStep (k:=14) hn h3 h5 h79
    (fun r hr=>(by decide : 8192≤65536).trans_lt (hi r hr)) (by decide) (by decide)
    primes13 primes14 c13 (by
      rintro p (rfl|rfl) h
      · decide
      · decide) (checked (by decide +kernel))
  have c15 : Covers n 32768 primes15 := coverStep (k:=15) hn h3 h5 h79
    (fun r hr=>(by decide : 16384≤65536).trans_lt (hi r hr)) (by decide) (by decide)
    primes14 primes15 c14 (by
      rintro p (rfl|rfl) h
      · decide
      · decide) (checked (by decide +kernel))
  have c16 : Covers n 65536 primes16 := coverStep (k:=16) hn h3 h5 h79
    (fun r hr=>(by decide : 32768≤65536).trans_lt (hi r hr)) (by decide) (by decide)
    primes15 primes16 c15 (by
      rintro p (rfl|rfl) h
      · decide
      · decide) (checked (by decide +kernel))
  exact c16

#print axioms cover
end Erdos1052.RepeatedMassSieve.SeventyNine

