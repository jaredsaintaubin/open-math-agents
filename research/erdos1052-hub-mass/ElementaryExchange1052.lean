import Mathlib

/-! Classify exact abundance exchanges in which one prime power is added
and the exponent of one existing prime is raised. -/
namespace Erdos1052.ComponentExchange

theorem exchangeShapes {p d e : ℕ} (base : 2≤p) (dp : 0<d) (dv : p^d-1∣p^e+1) :
    (p=2 ∧ (d=1 ∨ d=2)) ∨ (p=3 ∧ d=1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero dp.ne'
  have per := Nat.modEq_sub (Nat.pow_pos (by omega : 0<p) (n:=k+1) : 1≤p^(k+1))
  have rem : p^e ≡ p^(e%(k+1)) [MOD p^(k+1)-1] := by
    calc
      p^e = (p^(k+1))^(e/(k+1))*p^(e%(k+1)) := by
        rw [←pow_mul,←pow_add,Nat.div_add_mod]
      _ ≡ 1^(e/(k+1))*p^(e%(k+1)) [MOD p^(k+1)-1] :=
        (per.pow (e/(k+1))).mul_right _
      _ = _ := by simp
  have smallDv : p^(k+1)-1 ∣ p^(e%(k+1))+1 := ((rem.add_right 1).dvd_iff (dvd_refl _)).mp dv
  have upper := Nat.le_of_dvd (Nat.succ_pos _) smallDv
  have rlt := Nat.mod_lt e (by omega : 0<k+1)
  have le := Nat.pow_le_pow_right (by omega : 0<p) (by omega : e%(k+1)≤k)
  have pos : 1≤p^k := Nat.pow_pos (by omega)
  rw [pow_succ] at upper
  have diff : p^k*p≤p^k+2 := by omega
  have ple : p≤3 := by
    by_contra! contrary
    nlinarith [Nat.mul_le_mul_left (p^k) (show 4≤p by omega)]
  rcases (show p=2 ∨ p=3 by omega) with rfl|rfl
  · refine Or.inl ⟨rfl,?_⟩
    by_contra! no
    have low := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤k by omega)
    omega
  · refine Or.inr ⟨rfl,?_⟩
    by_contra no
    have low := Nat.pow_le_pow_right (by decide : 0<3) (show 1≤k by omega)
    omega

theorem binaryTwoOdd {e : ℕ} (dv : 3∣2^e+1) : e%2=1 := by
  by_contra bad
  have ev : e=2*(e/2) := by omega
  have cong : 2^e ≡ 1 [MOD 3] := by
    calc
      2^e = (2^2)^(e/2) := congrArg (2^·) ev |>.trans (pow_mul ..)
      _ ≡ 1^(e/2) [MOD 3] := (by decide : 2^2 ≡ 1 [MOD 3]).pow _
      _ = 1 := by simp
  have impossible : 3∣1+1 := ((cong.add_right 1).dvd_iff (dvd_refl _)).mp dv
  omega

theorem ternaryEven {e q h : ℕ} (qp : q.Prime) (odd : q≠2)
    (eq : 2*q^h=3^e+1) : e%2=0 := by
  by_contra bad
  have ev : e=2*(e/2)+1 := by omega
  have cong : 3^e ≡ 3 [MOD 4] := by
    calc
      3^e = (3^2)^(e/2)*3 := by conv_lhs => rw [ev,pow_succ,pow_mul]
      _ ≡ 1^(e/2)*3 [MOD 4] := ((by decide : 3^2 ≡ 1 [MOD 4]).pow _).mul_right _
      _ = 3 := by simp
  have four : 4∣3^e+1 := ((cong.add_right 1).dvd_iff (dvd_refl _)).mpr (by decide)
  rw [←eq] at four
  have two : 2∣q^h := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) four
  have := Nat.prime_two.dvd_of_dvd_pow two
  exact odd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two qp).mp this).symm

theorem binaryBarrier {b q h s : ℕ} (res : b%18=9) (qp : q.Prime)
    (scale : s=1 ∨ s=3) (eq : s*q^h=2^b+1) : False := by
  have form : b=18*(b/18)+9 := by omega
  have cong : 2^b ≡ 512 [MOD 513] := by
    calc
      2^b = (2^18)^(b/18)*2^9 := by conv_lhs => rw [form,pow_add,pow_mul]
      _ ≡ 1^(b/18)*2^9 [MOD 513] := ((by decide : 2^18 ≡ 1 [MOD 513]).pow _).mul_right _
      _ = 512 := by simp
  have all : 513∣2^b+1 := ((cong.add_right 1).dvd_iff (dvd_refl _)).mpr (by decide)
  rw [←eq] at all
  have large : 57∣q^h := by
    rcases scale with rfl|rfl
    · simpa using (dvd_trans (by decide : 57∣513) all)
    · exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3) ((by decide : 3*57∣513).trans all)
  have three := Nat.prime_three.dvd_of_dvd_pow ((by decide : 3∣57).trans large)
  have nn := (by decide : Nat.Prime 19).dvd_of_dvd_pow ((by decide : 19∣57).trans large)
  have e3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three qp).mp three
  have e19 := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 19) qp).mp nn
  omega

#print axioms exchangeShapes
#print axioms binaryBarrier
end Erdos1052.ComponentExchange

