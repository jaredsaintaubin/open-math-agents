import Mathlib

/-! A bounded trial division check with an explicit square-root cutoff. -/
namespace Erdos1052.TrialPrime

def trial (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, d => if p<d*d then true else decide (¬ d∣p) && trial p k (d+1)

theorem trial_sound {p k d q : ℕ} (ok : trial p k d=true) (lo : d≤q) (hi : q<d+k)
    (sq : q*q≤p) : ¬q∣p := by
  induction k generalizing d with
  | zero => omega
  | succ k ih =>
    have db : d*d≤p := (Nat.mul_le_mul lo lo).trans sq
    simp only [trial,if_neg (not_lt.mpr db),Bool.and_eq_true,decide_eq_true_eq] at ok
    by_cases eq : q=d
    · exact eq ▸ ok.1
    · exact ih ok.2 (by omega) (by omega)

def check (p : ℕ) := decide (2≤p) && trial p 256 2

theorem prime_of_check {p : ℕ} (le : p≤65536) (ok : check p=true) : p.Prime := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  by_contra np
  have sq := Nat.minFac_sq_le_self (by omega : 0<p) np
  rw [pow_two] at sq
  have lo := (Nat.minFac_prime (by omega : p≠1)).two_le
  have hi : p.minFac<2+256 := by nlinarith only [le,sq]
  exact trial_sound ok.2 lo hi sq (Nat.minFac_dvd p)

theorem trial_of_prime {p : ℕ} (pr : p.Prime) (k d : ℕ) (lo : 2≤d) : trial p k d=true := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih =>
    simp only [trial]
    split
    · rfl
    · rename_i ge
      have lt : d<p := by nlinarith only [lo,not_lt.mp ge]
      have nod : ¬d∣p := fun dv=>((Nat.dvd_prime pr).mp dv).elim (by omega) (by omega)
      simp [nod,ih (d+1) (by omega)]

theorem check_of_prime {p : ℕ} (pr : p.Prime) : check p=true := by
  simp [check,pr.two_le,trial_of_prime pr 256 2 (by decide)]

#print axioms prime_of_check
end Erdos1052.TrialPrime

