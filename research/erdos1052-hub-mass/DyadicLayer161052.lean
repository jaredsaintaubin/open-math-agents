import DyadicHeads1052

/-! Check all transitions from the cutoff $2^{16}$. -/
namespace Erdos1052.RepeatedMassSieve.Dyadic

set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

private def rows16g0 : List RowData := [
  ⟨[3, 5, 7, 19, 31, 223, 607, 3967, 7933], [131071], [(77695, 5), (114175, 5), (126927, 3)]⟩,
  ⟨[3, 5, 7, 19, 31, 223, 607, 3967, 7933, 19423], [131071], [(77691, 3), (114175, 5), (126927, 3)]⟩,
  ⟨[3, 5, 7, 19, 31, 223, 607, 3967, 7933, 19423, 63463], [131071], [(77691, 3), (114175, 5), (126925, 5)]⟩,
  ⟨[3, 5, 7, 19, 31, 223, 607, 3967, 7933, 63463], [131071], [(77695, 5), (114175, 5), (126925, 5)]⟩]

private theorem rows16g0_checked : rows16g0.all (verifies 65536 heads17)=true := by decide +kernel

private def rows16g1 : List RowData := [
  ⟨[3, 5, 7, 19, 31, 223, 607, 3967, 8191], [126943, 131071], [(77695, 5), (114175, 5), (131055, 3)]⟩,
  ⟨[3, 5, 7, 19, 31, 223, 607, 3967, 8191, 16381], [126943, 131071], [(77695, 5), (114175, 5), (131047, 7)]⟩,
  ⟨[3, 5, 7, 19, 31, 223, 607, 3967, 8191, 19423], [126943, 131071], [(77691, 3), (114175, 5), (131055, 3)]⟩]

private theorem rows16g1_checked : rows16g1.all (verifies 65536 heads17)=true := by decide +kernel

private def rowData16 := rows16g0 ++ rows16g1

private theorem heads16_eq : rowData16.map RowData.head=heads16 := by decide +kernel

private theorem checked16 : rowData16.all (verifies 65536 heads17)=true := by
  simp only [rowData16, List.all_append, rows16g0_checked, rows16g1_checked, Bool.and_self]

theorem layer16 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hi : ∀r∈FablePrefixGap1052.repeats n,65536<r)
    (near : (2*(marginScale:ℚ)-1)/marginScale < bareUpper 131072 (windowHead n 131072)
      (freeHead (windowHead n 131072))) (old : hit n 65536 heads16) :
    hit n 131072 heads17 :=
  step hn hi near rowData16 heads17 checked16 (heads16_eq ▸ old)

#print axioms layer16
end Erdos1052.RepeatedMassSieve.Dyadic
