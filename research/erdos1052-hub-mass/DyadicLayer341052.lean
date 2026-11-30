import DyadicHeads1052

/-! Check all transitions from the cutoff $2^{34}$. -/
namespace Erdos1052.RepeatedMassSieve.Dyadic

set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

private def rows34g0 : List RowData := [
  ⟨[3, 5, 7, 19, 31, 223, 607, 3967, 8191, 19423, 126943, 131071, 155383, 524287, 4194271, 16248703, 33554167, 233803903, 1073733343], [], [(20366360575, 5), (29926899583, 7), (33277343743, 7), (34359466975, 5), (34359672831, 3), (34359738367, 31)]⟩,
  ⟨[3, 5, 7, 19, 31, 223, 607, 3967, 8191, 19423, 126943, 131071, 155383, 524287, 4194271, 16248703, 33554167, 233803903, 2079833983], [], [(20366360575, 5), (29926899583, 7), (33277343727, 3), (34359467007, 3), (34359672831, 3), (34359738367, 31)]⟩,
  ⟨[3, 5, 7, 19, 31, 223, 607, 3967, 8191, 19423, 126943, 131071, 155383, 524287, 4194271, 16248703, 33554167, 233803903, 2079833983, 2147483647], [], [(20366360575, 5), (29926899583, 7), (33277343727, 3), (34359467007, 3), (34359672831, 3), (34359738351, 3), (34359738367, 31)]⟩,
  ⟨[3, 5, 7, 19, 31, 223, 607, 3967, 8191, 19423, 126943, 131071, 155383, 524287, 4194271, 16248703, 33554167, 233803903, 2079833983, 5091590143], [], [(20366360571, 3), (29926899583, 7), (33277343727, 3), (34359467007, 3), (34359672831, 3), (34359738367, 31)]⟩]

private theorem rows34g0_checked : rows34g0.all (verifies 17179869184 heads35)=true := by decide +kernel

private def rows34g1 : List RowData := [
  ⟨[3, 5, 7, 19, 31, 223, 607, 3967, 8191, 19423, 126943, 131071, 155383, 524287, 4194271, 16248703, 33554167, 233803903, 2147483647], [], [(20366360575, 5), (29926899583, 7), (33277343743, 7), (34359467007, 3), (34359672831, 3), (34359738351, 3), (34359738367, 31)]⟩,
  ⟨[3, 5, 7, 19, 31, 223, 607, 3967, 8191, 19423, 126943, 131071, 155383, 524287, 4194271, 16248703, 33554167, 233803903, 2147483647, 5091590143], [], [(20366360571, 3), (29926899583, 7), (33277343743, 7), (34359467007, 3), (34359672831, 3), (34359738351, 3), (34359738367, 31)]⟩]

private theorem rows34g1_checked : rows34g1.all (verifies 17179869184 heads35)=true := by decide +kernel

private def rowData34 := rows34g0 ++ rows34g1

private theorem heads34_eq : rowData34.map RowData.head=heads34 := by decide +kernel

private theorem checked34 : rowData34.all (verifies 17179869184 heads35)=true := by
  simp only [rowData34, List.all_append, rows34g0_checked, rows34g1_checked, Bool.and_self]

theorem layer34 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hi : ∀r∈FablePrefixGap1052.repeats n,17179869184<r)
    (near : (2*(marginScale:ℚ)-1)/marginScale < bareUpper 34359738368 (windowHead n 34359738368)
      (freeHead (windowHead n 34359738368))) (old : hit n 17179869184 heads34) :
    hit n 34359738368 heads35 :=
  step hn hi near rowData34 heads35 checked34 (heads34_eq ▸ old)

#print axioms layer34
end Erdos1052.RepeatedMassSieve.Dyadic
