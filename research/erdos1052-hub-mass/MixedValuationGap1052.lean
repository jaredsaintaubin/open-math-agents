import MixedIndexRecipients1052

/-! Shared recipient valuations must be widely separated when source indices have a large common divisor. -/
namespace Erdos1052.MixedBox
open PrimitiveSmooth1052

theorem asymmetricGcd {p q r k e f L M : ℕ} (pp : p.Prime) (qp : q.Prime) (diff : p≠q)
    (rp : r.Prime) (r2 : r≠2) (ep : 0<e) (fp : 0<f) (kp : 0<k)
    (pd : r^k∣p^e+1) (qd : r^k∣q^f+1) (pm : p^e≤(r^k)^L) (qm : q^f≤(r^k)^M) :
    e.gcd f < 2*(2*L+1)*(2*M+1) := by
  let c := 2*L+1
  let h := 2*M+1
  let a := e/c
  let b := f/h
  have cp : 0<c := Nat.succ_pos _
  have hp : 0<h := Nat.succ_pos _
  have ea : e < (a+1)*c := (Nat.div_lt_iff_lt_mul cp).mp (Nat.lt_succ_self _)
  have fb : f < (b+1)*h := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  by_contra! big
  have prod : e*f < (a+1)*(b+1)*(c*h) := calc
    e*f < ((a+1)*c)*f := Nat.mul_lt_mul_of_pos_right ea fp
    _ ≤ ((a+1)*c)*((b+1)*h) := Nat.mul_le_mul_left _ fb.le
    _ = _ := by ring
  have low := Nat.mul_le_mul_right (e.lcm f) big
  change 2*c*h*e.lcm f ≤ _ at low
  rw [Nat.gcd_mul_lcm] at low
  have room : 2*e.lcm f < (a+1)*(b+1) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=c*h)
    nlinarith only [prod,low]
  have clash := mixedBox pp qp diff rp r2 ep fp kp pd qd room
  have left : (p^a)^(c*h) ≤ (r^k)^(L*h) := by
    rw [pow_mul (p^a) c h,pow_mul (r^k) L h,←pow_mul p a c]
    exact Nat.pow_le_pow_left ((Nat.pow_le_pow_right pp.pos (Nat.div_mul_le_self ..)).trans pm) _
  have right : (q^b)^(c*h) ≤ (r^k)^(M*c) := by
    rw [Nat.mul_comm c h,pow_mul (q^b) h c,pow_mul (r^k) M c,←pow_mul q b h]
    exact Nat.pow_le_pow_left ((Nat.pow_le_pow_right qp.pos (Nat.div_mul_le_self ..)).trans qm) _
  have combined := (Nat.pow_le_pow_left clash (c*h))
  rw [mul_pow] at combined
  have mid := combined.trans (Nat.mul_le_mul left right)
  rw [←pow_add] at mid
  have ex : L*h+M*c < c*h := by dsimp [c,h]; nlinarith
  exact (Nat.not_le_of_lt (Nat.pow_lt_pow_right (Nat.one_lt_pow kp.ne' rp.one_lt) ex)) mid

theorem valuationGap {p q r i j e f H D : ℕ} (pp : p.Prime) (qp : q.Prime) (diff : p≠q)
    (rp : r.Prime) (r2 : r≠2) (ep : 0<e) (fp : 0<f) (ip : 0 < i) (jp : 0<j)
    (pd : r^i∣p^e+1) (qd : r^j∣q^f+1) (pm : p^e≤(r^i)^H) (qm : q^f≤(r^j)^H)
    (ij : i≤D*j) (ji : j≤D*i) : e.gcd f < 2*(2*H+1)*(2*(D*H)+1) := by
  rcases le_total i j with le|le
  · apply asymmetricGcd pp qp diff rp r2 ep fp ip pd ((pow_dvd_pow _ le).trans qd) pm
    exact qm.trans (by rw [←pow_mul,←pow_mul]; apply Nat.pow_le_pow_right rp.pos;
                       simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using Nat.mul_le_mul_right H ji)
  · rw [Nat.gcd_comm]
    apply asymmetricGcd qp pp diff.symm rp r2 fp ep jp qd ((pow_dvd_pow _ le).trans pd) qm
    exact pm.trans (by rw [←pow_mul,←pow_mul]; apply Nat.pow_le_pow_right rp.pos;
                       simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using Nat.mul_le_mul_right H ij)

#print axioms valuationGap
end Erdos1052.MixedBox