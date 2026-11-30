import DyadicHeads1052

/-! Check all transitions from the cutoff $2^{36}$. -/
namespace Erdos1052.RepeatedMassSieve.Dyadic

set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

private def rows36g0 : List RowData := [
  ⟨[3, 5, 7, 19, 31, 223, 607, 3967, 8191, 19423, 126943, 131071, 155383, 524287, 4194271, 16248703, 33554167, 233803903, 1073733343], [], [(81465442303, 7), (119707598335, 5), (133109374975, 5), (137437867903, 7), (137438691327, 3), (137438953471, 223)]⟩,
  ⟨[3, 5, 7, 19, 31, 223, 607, 3967, 8191, 19423, 126943, 131071, 155383, 524287, 4194271, 16248703, 33554167, 233803903, 2079833983, 2147483647], [], [(81465442303, 7), (119707598335, 5), (133109374911, 3), (137437868031, 3), (137438691327, 3), (137438953407, 3), (137438953471, 223)]⟩]

private theorem rows36g0_checked : rows36g0.all (verifies 68719476736 heads37)=true := by decide +kernel

private def rowData36 := rows36g0

private theorem heads36_eq : rowData36.map RowData.head=heads36 := by decide +kernel

private theorem checked36 : rowData36.all (verifies 68719476736 heads37)=true := by
  simp only [rowData36, rows36g0_checked]

theorem layer36 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hi : ∀r∈FablePrefixGap1052.repeats n,68719476736<r)
    (near : (2*(marginScale:ℚ)-1)/marginScale < bareUpper 137438953472 (windowHead n 137438953472)
      (freeHead (windowHead n 137438953472))) (old : hit n 68719476736 heads36) :
    hit n 137438953472 heads37 :=
  step hn hi near rowData36 heads37 checked36 (heads36_eq ▸ old)

#print axioms layer36
end Erdos1052.RepeatedMassSieve.Dyadic
