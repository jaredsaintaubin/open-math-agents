import DyadicHeads1052

/-! Check all transitions from the cutoff $2^{38}$. -/
namespace Erdos1052.RepeatedMassSieve.Dyadic

set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

private def rows38g0 : List RowData := [
  ⟨[3, 5, 7, 19, 31, 223, 607, 3967, 8191, 19423, 126943, 131071, 155383, 524287, 4194271, 16248703, 33554167, 233803903, 2079833983, 2147483647], [478830393343], [(325861147683, 3), (325861769215, 5), (532437499647, 3), (549751472127, 3), (549754765311, 3), (549755813631, 3), (549755813887, 7)]⟩]

private theorem rows38g0_checked : rows38g0.all (verifies 274877906944 heads39)=true := by decide +kernel

private def rowData38 := rows38g0

private theorem heads38_eq : rowData38.map RowData.head=heads38 := by decide +kernel

private theorem checked38 : rowData38.all (verifies 274877906944 heads39)=true := by
  simp only [rowData38, rows38g0_checked]

theorem layer38 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hi : ∀r∈FablePrefixGap1052.repeats n,274877906944<r)
    (near : (2*(marginScale:ℚ)-1)/marginScale < bareUpper 549755813888 (windowHead n 549755813888)
      (freeHead (windowHead n 549755813888))) (old : hit n 274877906944 heads38) :
    hit n 549755813888 heads39 :=
  step hn hi near rowData38 heads39 checked38 (heads38_eq ▸ old)

#print axioms layer38
end Erdos1052.RepeatedMassSieve.Dyadic
