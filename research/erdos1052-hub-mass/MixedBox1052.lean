import EqualExponent1052

/-! The shared-prime box argument with different exponents, using their least common multiple. -/
namespace Erdos1052.MixedBox
private theorem readLeft {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q) (a b : ℕ) :
    (p^a*q^b).factorization p=a := by
  rw [Nat.factorization_mul (pow_pos pp.pos _).ne' (pow_pos qp.pos _).ne',Finsupp.add_apply,
    Nat.factorization_pow_self pp,qp.factorization_pow,Finsupp.single_apply,if_neg ne.symm,add_zero]

/-- The residue classes of the small products are distinct roots in a cyclic unit group. -/
theorem mixedBox {p q r k e f a b : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (rp : r.Prime) (r2 : r≠2) (ep : 0<e) (fp : 0<f) (kp : 0<k)
    (pd : r^k∣p^e+1) (qd : r^k∣q^f+1) (room : 2*e.lcm f < (a+1)*(b+1)) :
    r^k ≤ p^a*q^b := by
  classical
  by_contra! small
  let M := r^k
  let : NeZero M := ⟨(pow_pos rp.pos k).ne'⟩
  let : IsCyclic (ZMod M)ˣ := ZMod.isCyclic_units_of_prime_pow r rp r2 k
  have rm : r∣M := dvd_pow_self _ kp.ne'
  have cop (x t : ℕ) (tp : 0<t) (d : M∣x^t+1) : x.Coprime M := by
    have no : ¬r∣x := fun h=>rp.not_dvd_one ((Nat.dvd_add_right (h.trans (dvd_pow_self _ tp.ne'))).mp (rm.trans d))
    exact (rp.coprime_iff_not_dvd.mpr no).symm.pow_right _
  let u := ZMod.unitOfCoprime p (cop p e ep pd)
  let v := ZMod.unitOfCoprime q (cop q f fp qd)
  have root (x t : ℕ) (tp : 0<t) (d : M∣x^t+1) : (ZMod.unitOfCoprime x (cop x t tp d))^(2*t)=1 := by
    apply Units.ext
    have h := (ZMod.natCast_eq_zero_iff ..).mpr d
    change ((x^t+1:ℕ):ZMod M)=0 at h
    push_cast at h ⊢
    have neg : (x:ZMod M)^t = -1 := eq_neg_of_add_eq_zero_left h
    rw [ZMod.coe_unitOfCoprime,mul_comm,pow_mul,neg]
    norm_num
  let N := 2*e.lcm f
  have up : u^N=1 := orderOf_dvd_iff_pow_eq_one.mp
    ((orderOf_dvd_of_pow_eq_one (root p e ep pd)).trans (Nat.mul_dvd_mul_left 2 (Nat.dvd_lcm_left e f)))
  have vp : v^N=1 := orderOf_dvd_iff_pow_eq_one.mp
    ((orderOf_dvd_of_pow_eq_one (root q f fp qd)).trans (Nat.mul_dvd_mul_left 2 (Nat.dvd_lcm_right e f)))
  let S := Finset.range (a+1) ×ˢ Finset.range (b+1)
  let T := Finset.univ.filter (fun z : (ZMod M)ˣ=>z^N=1)
  let zmap := fun ij : ℕ×ℕ=>u^ij.1*v^ij.2
  have inc : Set.MapsTo zmap S T := by
    intro ij _
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    dsimp only [zmap]
    rw [mul_pow,←pow_mul,←pow_mul,mul_comm ij.1,mul_comm ij.2,pow_mul u N ij.1,pow_mul v N ij.2,
      up,vp,one_pow,one_pow,one_mul]
  have bound (ij : ℕ×ℕ) (hi : ij∈S) : p^ij.1*q^ij.2 < M := by
    obtain ⟨i,j⟩ := Finset.mem_product.mp hi
    exact (Nat.mul_le_mul (Nat.pow_le_pow_right pp.pos (Nat.le_of_lt_succ (Finset.mem_range.mp i)))
      (Nat.pow_le_pow_right qp.pos (Nat.le_of_lt_succ (Finset.mem_range.mp j)))).trans_lt small
  have inj : Set.InjOn zmap (S:Set (ℕ×ℕ)) := by
    intro x hx y hy he
    have z := congrArg Units.val he
    change ↑(u^x.1*v^x.2) = (↑(u^y.1*v^y.2):ZMod M) at z
    simp only [u,v,Units.val_mul,Units.val_pow_eq_pow_val,ZMod.coe_unitOfCoprime,←Nat.cast_pow,←Nat.cast_mul] at z
    have mo := (ZMod.natCast_eq_natCast_iff ..).mp z
    change (p^x.1*q^x.2)%M=(p^y.1*q^y.2)%M at mo
    rw [Nat.mod_eq_of_lt (bound x hx),Nat.mod_eq_of_lt (bound y hy)] at mo
    apply Prod.ext
    · exact (readLeft pp qp ne ..).symm.trans ((congrArg (fun t : ℕ=>t.factorization p) mo).trans (readLeft pp qp ne ..))
    · rw [mul_comm (p^x.1),mul_comm (p^y.1)] at mo
      exact (readLeft qp pp ne.symm ..).symm.trans ((congrArg (fun t : ℕ=>t.factorization q) mo).trans (readLeft qp pp ne.symm ..))
  have count := Finset.card_le_card_of_injOn zmap inc inj
  have cap : T.card≤N := IsCyclic.card_pow_eq_one_le (by dsimp [N]; positivity)
  exact (Nat.not_le.mpr room) (by simpa [S] using count.trans cap)


/-- If the same prime power controls both component sizes, their exponents
have bounded gcd. The bound does not depend on either prime base. -/
theorem pairGcd {p q r k e f L : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (rp : r.Prime) (r2 : r≠2) (ep : 0<e) (fp : 0<f) (kp : 0<k)
    (pd : r^k∣p^e+1) (qd : r^k∣q^f+1)
    (pm : p^e≤(r^k)^L) (qm : q^f≤(r^k)^L) :
    e.gcd f < 2*(2*L+1)^2 := by
  let c := 2*L+1
  have cp : 0<c := Nat.succ_pos _
  let a := e/c
  let b := f/c
  have ea : e < (a+1)*c := (Nat.div_lt_iff_lt_mul cp).mp (Nat.lt_succ_self _)
  have fb : f < (b+1)*c := (Nat.div_lt_iff_lt_mul cp).mp (Nat.lt_succ_self _)
  by_contra! large
  have id := Nat.gcd_mul_lcm e f
  have prod : e*f < (a+1)*(b+1)*c^2 := calc
    e*f < ((a+1)*c)*f := Nat.mul_lt_mul_of_pos_right ea fp
    _ ≤ ((a+1)*c)*((b+1)*c) := Nat.mul_le_mul_left _ fb.le
    _ = _ := by ring
  have room : 2*e.lcm f < (a+1)*(b+1) := by
    have low := Nat.mul_le_mul_right (e.lcm f) large
    change 2*c^2*e.lcm f ≤ _ at low
    rw [id] at low
    apply Nat.lt_of_mul_lt_mul_right (a:=c^2)
    nlinarith only [low,prod]
  have collide := mixedBox pp qp ne rp r2 ep fp kp pd qd room
  have small : (p^a*q^b)^c ≤ (r^k)^(2*L) := by
    rw [mul_pow,←pow_mul,←pow_mul,show 2*L=L+L by omega,pow_add]
    exact Nat.mul_le_mul ((Nat.pow_le_pow_right pp.pos (Nat.div_mul_le_self ..)).trans pm)
      ((Nat.pow_le_pow_right qp.pos (Nat.div_mul_le_self ..)).trans qm)
  have inc := Nat.pow_le_pow_left collide c
  have impossible := inc.trans small
  exact (Nat.not_le_of_lt (Nat.pow_lt_pow_right (Nat.one_lt_pow kp.ne' rp.one_lt) (by dsimp [c]; omega : 2*L<c))) impossible

/-- Each component can have a different valuation at the common prime. -/
theorem comparableGcd {p q r i j e f H D : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (rp : r.Prime) (r2 : r≠2) (ep : 0<e) (fp : 0<f) (ip : 0 < i) (jp : 0<j)
    (pd : r^i∣p^e+1) (qd : r^j∣q^f+1)
    (pm : p^e≤(r^i)^H) (qm : q^f≤(r^j)^H)
    (pq : p^e≤(q^f)^D) (qp' : q^f≤(p^e)^D) (dp : 0<D) :
    e.gcd f < 2*(2*(H*D)+1)^2 := by
  have large (x : ℕ) : x^H≤(x^H)^D := Nat.le_self_pow dp.ne' _
  rcases le_total i j with ij|ji
  · apply pairGcd pp qp ne rp r2 ep fp ip pd ((pow_dvd_pow r ij).trans qd)
    · rw [pow_mul]; exact pm.trans (large _)
    · rw [pow_mul]; exact qp'.trans (Nat.pow_le_pow_left pm _)
  · apply pairGcd pp qp ne rp r2 ep fp jp ((pow_dvd_pow r ji).trans pd) qd
    · rw [pow_mul]; exact pq.trans (Nat.pow_le_pow_left qm _)
    · rw [pow_mul]; exact qm.trans (large _)

#print axioms mixedBox
#print axioms pairGcd
#print axioms comparableGcd
end Erdos1052.MixedBox