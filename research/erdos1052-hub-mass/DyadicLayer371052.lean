import DyadicHeads1052

/-! Check all transitions from the cutoff $2^{37}$. -/
namespace Erdos1052.RepeatedMassSieve.Dyadic

set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

private def rows37g0 : List RowData := [
  ⟨[3, 5, 7, 19, 31, 223, 607, 3967, 8191, 19423, 126943, 131071, 155383, 524287, 4194271, 16248703, 33554167, 233803903, 1073733343], [], [(162930573841, 7), (162930884607, 3), (239415196671, 3), (266218749951, 3), (274875735807, 3), (274877382655, 5), (274877906943, 3)]⟩,
  ⟨[3, 5, 7, 19, 31, 223, 607, 3967, 8191, 19423, 126943, 131071, 155383, 524287, 4194271, 16248703, 33554167, 233803903, 2079833983, 2147483647], [], [(162930573841, 7), (162930884607, 3), (239415196671, 3), (266218749823, 13), (274875736063, 79), (274877382655, 5), (274877906815, 5), (274877906943, 3)]⟩]

private theorem rows37g0_checked : rows37g0.all (verifies 137438953472 heads38)=true := by decide +kernel

private def rowData37 := rows37g0

private theorem heads37_eq : rowData37.map RowData.head=heads37 := by decide +kernel

private theorem checked37 : rowData37.all (verifies 137438953472 heads38)=true := by
  simp only [rowData37, rows37g0_checked]

theorem layer37 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hi : ∀r∈FablePrefixGap1052.repeats n,137438953472<r)
    (near : (2*(marginScale:ℚ)-1)/marginScale < bareUpper 274877906944 (windowHead n 274877906944)
      (freeHead (windowHead n 274877906944))) (old : hit n 137438953472 heads37) :
    hit n 274877906944 heads38 :=
  step hn hi near rowData37 heads38 checked37 (heads37_eq ▸ old)

#print axioms layer37
end Erdos1052.RepeatedMassSieve.Dyadic
