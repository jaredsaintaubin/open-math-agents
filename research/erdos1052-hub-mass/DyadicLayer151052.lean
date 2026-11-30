import DyadicHeads1052

/-! Check all transitions from the cutoff $2^{15}$. -/
namespace Erdos1052.RepeatedMassSieve.Dyadic

set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

private def rows15g0 : List RowData := [
  ⟨[3, 5, 7, 19, 31, 223, 607, 3967], [], [(38847, 3), (57087, 3), (63471, 3), (65535, 3)]⟩,
  ⟨[3, 5, 7, 19, 31, 223, 607, 3967, 7933], [63463], [(38847, 3), (57087, 3), (65535, 3)]⟩,
  ⟨[3, 5, 7, 19, 31, 223, 607, 3967, 7933, 19423], [63463], [(38845, 5), (57087, 3), (65535, 3)]⟩,
  ⟨[3, 5, 7, 19, 31, 223, 607, 3967, 8191], [], [(38847, 3), (57087, 3), (63471, 3), (65527, 7), (65535, 3)]⟩]

private theorem rows15g0_checked : rows15g0.all (verifies 32768 heads16)=true := by decide +kernel

private def rows15g1 : List RowData := [
  ⟨[3, 5, 7, 19, 31, 223, 607, 3967, 8191, 16381], [], [(38847, 3), (57087, 3), (63471, 3), (65523, 3), (65535, 3)]⟩,
  ⟨[3, 5, 7, 19, 31, 223, 607, 3967, 8191, 19423], [], [(38845, 5), (57087, 3), (63471, 3), (65527, 7), (65535, 3)]⟩,
  ⟨[3, 5, 7, 19, 31, 223, 607, 3967, 19423], [], [(38845, 5), (57087, 3), (63471, 3), (65535, 3)]⟩]

private theorem rows15g1_checked : rows15g1.all (verifies 32768 heads16)=true := by decide +kernel

private def rowData15 := rows15g0 ++ rows15g1

private theorem heads15_eq : rowData15.map RowData.head=heads15 := by decide +kernel

private theorem checked15 : rowData15.all (verifies 32768 heads16)=true := by
  simp only [rowData15, List.all_append, rows15g0_checked, rows15g1_checked, Bool.and_self]

theorem layer15 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hi : ∀r∈FablePrefixGap1052.repeats n,32768<r)
    (near : (2*(marginScale:ℚ)-1)/marginScale < bareUpper 65536 (windowHead n 65536)
      (freeHead (windowHead n 65536))) (old : hit n 32768 heads15) :
    hit n 65536 heads16 :=
  step hn hi near rowData15 heads16 checked15 (heads15_eq ▸ old)

#print axioms layer15
end Erdos1052.RepeatedMassSieve.Dyadic
