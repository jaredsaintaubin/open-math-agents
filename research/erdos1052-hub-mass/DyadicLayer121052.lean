import DyadicHeads1052

/-! Check all transitions from the cutoff $2^{12}$. -/
namespace Erdos1052.RepeatedMassSieve.Dyadic

set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

private def rows12g0 : List RowData := [
  ⟨[3, 5, 7, 19, 31, 223, 607, 3967], [7933, 8191], [(4855, 5), (7135, 5)]⟩]

private theorem rows12g0_checked : rows12g0.all (verifies 4096 heads13)=true := by decide +kernel

private def rowData12 := rows12g0

private theorem heads12_eq : rowData12.map RowData.head=heads12 := by decide +kernel

private theorem checked12 : rowData12.all (verifies 4096 heads13)=true := by
  simp only [rowData12, rows12g0_checked]

theorem layer12 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hi : ∀r∈FablePrefixGap1052.repeats n,4096<r)
    (near : (2*(marginScale:ℚ)-1)/marginScale < bareUpper 8192 (windowHead n 8192)
      (freeHead (windowHead n 8192))) (old : hit n 4096 heads12) :
    hit n 8192 heads13 :=
  step hn hi near rowData12 heads13 checked12 (heads12_eq ▸ old)

#print axioms layer12
end Erdos1052.RepeatedMassSieve.Dyadic
