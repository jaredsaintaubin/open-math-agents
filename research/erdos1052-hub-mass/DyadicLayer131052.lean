import DyadicHeads1052

/-! Check all transitions from the cutoff $2^{13}$. -/
namespace Erdos1052.RepeatedMassSieve.Dyadic

set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

private def rows13g0 : List RowData := [
  ⟨[3, 5, 7, 19, 31, 223, 607, 3967], [], [(9711, 3), (14271, 3), (15867, 3), (16383, 3)]⟩,
  ⟨[3, 5, 7, 19, 31, 223, 607, 3967, 7933], [], [(9711, 3), (14271, 3), (15865, 5), (16383, 3)]⟩,
  ⟨[3, 5, 7, 19, 31, 223, 607, 3967, 8191], [16381], [(9711, 3), (14271, 3), (15867, 3), (16383, 3)]⟩]

private theorem rows13g0_checked : rows13g0.all (verifies 8192 heads14)=true := by decide +kernel

private def rowData13 := rows13g0

private theorem heads13_eq : rowData13.map RowData.head=heads13 := by decide +kernel

private theorem checked13 : rowData13.all (verifies 8192 heads14)=true := by
  simp only [rowData13, rows13g0_checked]

theorem layer13 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hi : ∀r∈FablePrefixGap1052.repeats n,8192<r)
    (near : (2*(marginScale:ℚ)-1)/marginScale < bareUpper 16384 (windowHead n 16384)
      (freeHead (windowHead n 16384))) (old : hit n 8192 heads13) :
    hit n 16384 heads14 :=
  step hn hi near rowData13 heads14 checked13 (heads13_eq ▸ old)

#print axioms layer13
end Erdos1052.RepeatedMassSieve.Dyadic
