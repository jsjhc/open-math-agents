/-
Research recovery replay for jsjhc, 2026-11-29.
This file proves local and conditional helpers, NOT the full Erdos1052 target.
Validation: Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
The Erdos1052 definitions below are unchanged from the pinned upstream file.
Independent exact-definition validation only; no original OMAReductions CI claim.

Provenance: product-formula replay notes276688/276745/276781/276828/276858/
276896/276923 (helpers credited there to adammcarter; related ayutaz note233229).
Finite-roster observation: sn31122 note331379, formal replay335498.
Ledger/kernel code345810/345856, actual source accounting355773/355812,
actual-exponent root code367442 and final integration367714.
Copying these into one file does not claim first discovery or close the open bound.

Remaining: handle the repeated-root branch and turn a one-step simple-root descent
into a uniform bound. The child is not proved 1 modulo256, so descent cannot just
be iterated. Preserve the correction:128 dividing e does NOT force the fixed
factor65537^128+1; exponent256 is an algebraic counterexample (note346165).

Replay from the pinned .oma/formal-conjectures directory:
  lake env lean -DwarningAsError=true /path/to/Erdos1052RootLedger.lean
Only propext, Classical.choice and Quot.sound are allowed in the audits.
-/
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Finset.Basic
open scoped BigOperators
open scoped Classical
namespace Erdos1052
 def properUnitaryDivisors (n : ℕ) : Finset ℕ :=
  {d ∈ Finset.Ico 1 n | d ∣ n ∧ d.Coprime (n / d)}
 def IsUnitaryPerfect (n : ℕ) : Prop :=
  ∑ i ∈ properUnitaryDivisors n, i = n ∧ 0 < n
end Erdos1052
namespace OMA653Bridge
theorem mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]


theorem self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩


theorem proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n = (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
    Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩


theorem sum_udiv_eq_sum_proper_add {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  rw [proper_eq_erase, Finset.sum_erase_add _ _ (self_mem_udiv hn)]


theorem sum_udiv_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  refine ⟨hpos, ?_⟩
  rw [sum_udiv_eq_sum_proper_add hpos.ne', hs]
  ring


theorem factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')


theorem ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero


theorem factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _


theorem primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]


theorem ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega


theorem eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]


theorem sum_udiv_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)


theorem prod_primeFactors_pow_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
  (eq_ppart_of_mem_udiv (self_mem_udiv hn)).symm


theorem prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect h
  rw [← sum_udiv_eq_prod hpos.ne']
  exact hs



end OMA653Bridge
namespace OMALedger
lemma pair_source_dvd {n r s : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : r ∈ n.primeFactors) (hs : s ∈ n.primeFactors) (hrs : r ≠ s)
    (her : n.factorization r = 1) (hes : n.factorization s = 1) :
    (r+1)*(s+1) ∣ 2*n := by
  have hd := Finset.prod_dvd_prod_of_subset ({r,s} : Finset ℕ) n.primeFactors
    (fun p => 1+p^n.factorization p) (by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact hr
      · exact hs)
  rw [OMA653Bridge.prod_eq_two_mul hn] at hd
  simpa [Finset.prod_pair hrs, her, hes, Nat.add_comm] using hd
lemma source_unique {n q r s : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hq2 : q ≠ 2) (heq : n.factorization q ≤ 1)
    (hr : r ∈ n.primeFactors) (hs : s ∈ n.primeFactors) (hrs : r ≠ s)
    (her : n.factorization r = 1) (hes : n.factorization s = 1)
    (hqs : q ∣ s+1) : ¬ q ∣ r+1 := by
  intro hqr
  have hd : q^2 ∣ 2*n := by
    rw [pow_two]
    exact (Nat.mul_dvd_mul hqr hqs).trans (pair_source_dvd hn hr hs hrs her hes)
  have hn0 := hn.2.ne'
  have hval := (hq.pow_dvd_iff_le_factorization (by omega : 2*n ≠ 0)).mp hd
  rw [Nat.factorization_mul (by omega : 2 ≠ 0) hn0] at hval
  simp only [Finsupp.add_apply] at hval
  have hfact : Nat.factorization 2 q = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hh
    have := Nat.le_of_dvd (by omega : 0 < 2) hh
    have := hq.two_le
    omega
  omega
end OMALedger

namespace OMATerminal
lemma prime_not_terminal (r a b c d : ℕ) (hr : r.Prime)
    (hmod : r % 256 = 1) (ha : a ≤ 1) (hb : b ≤ 1)
    (hc : c ≤ 1) (hd : d ≤ 1)
    (h : r + 1 = 2 * 223^a * 607^b * 3967^c * 8191^d) : False := by
  have hr2 := hr.two_le
  have hbad : r ≠ 64987393 := by
    intro heq
    subst r
    have hdiv : 149 ∣ 64987393 := ⟨436157, by norm_num⟩
    have := (Nat.dvd_prime hr).mp hdiv
    norm_num at this
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;>
    norm_num at h <;> omega
lemma not_divisor_terminal (r : ℕ) (hr : r.Prime)
    (hmod : r % 256 = 1) : ¬ (r+1)/2 ∣ 223*607*3967*8191 := by
  intro hdvd
  obtain ⟨u, v, hu, hv, huv⟩ := exists_dvd_and_dvd_of_dvd_mul hdvd
  obtain ⟨w, x, hw, hx, hwx⟩ := exists_dvd_and_dvd_of_dvd_mul hu
  obtain ⟨y, z, hy, hz, hyz⟩ := exists_dvd_and_dvd_of_dvd_mul hw
  have p223 : Nat.Prime 223 := by norm_num
  have p607 : Nat.Prime 607 := by norm_num
  have p3967 : Nat.Prime 3967 := by norm_num
  have p8191 : Nat.Prime 8191 := by norm_num
  obtain ⟨a, ha, ha'⟩ := (Nat.dvd_prime_pow p223 (m := 1)).mp (by simpa using hy)
  obtain ⟨b, hb, hb'⟩ := (Nat.dvd_prime_pow p607 (m := 1)).mp (by simpa using hz)
  obtain ⟨c, hc, hc'⟩ := (Nat.dvd_prime_pow p3967 (m := 1)).mp (by simpa using hx)
  obtain ⟨d, hd, hd'⟩ := (Nat.dvd_prime_pow p8191 (m := 1)).mp (by simpa using hv)
  have heq : r+1 = 2*223^a*607^b*3967^c*8191^d := by
    rw [hwx, hyz, ha', hb', hc', hd'] at huv
    have h2 : r+1 = 2*((r+1)/2) := by omega
    rw [huv] at h2
    simpa only [mul_assoc] using h2
  exact prime_not_terminal r a b c d hr hmod ha hb hc hd heq
lemma not_dvd_roster (r : ℕ) (hr : r.Prime) (hmod : r % 256 = 1) :
    ¬ r+1 ∣ 2*(223*607*3967*8191) := by
  intro h
  have h2 : r+1 = 2*((r+1)/2) := by omega
  apply not_divisor_terminal r hr hmod
  apply Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < 2)
  rwa [← h2]
end OMATerminal
namespace OMATerminal
lemma successor_escape (n r : ℕ) (hn : n ≠ 0) (hr : r.Prime)
    (hm : r % 256 = 1) (hdiv : r+1 ∣ 2*n)
    (hexcl : ∀ q ∈ ({3,5,7,19,31} : Finset ℕ), ¬ q ∣ r+1)
    (hsimple : ∀ q ∈ ({223,607,3967,8191} : Finset ℕ), n.factorization q ≤ 1) :
    ∃ q : ℕ, q.Prime ∧ q ∣ r+1 ∧ q ∣ n ∧
      q ∉ ({2,3,5,7,19,31,223,607,3967,8191} : Finset ℕ) := by
  by_contra hnew
  have h2 : r+1 = 2*((r+1)/2) := by omega
  have hM0 : (r+1)/2 ≠ 0 := by omega
  have hMn : (r+1)/2 ∣ n := by
    apply Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < 2)
    rwa [← h2]
  apply not_divisor_terminal r hr hm
  apply (Nat.factorization_prime_le_iff_dvd hM0 (by norm_num)).mp
  intro q hq
  by_cases hqM : q ∣ (r+1)/2
  · have hqr : q ∣ r+1 := hqM.trans ⟨2, by omega⟩
    have hqn := hqM.trans hMn
    have hroster : q ∈ ({2,3,5,7,19,31,223,607,3967,8191} : Finset ℕ) := by
      by_contra hh
      exact hnew ⟨q, hq, hqr, hqn, hh⟩
    have hodd : q ≠ 2 := by
      intro heq
      subst q
      obtain ⟨k, hk⟩ := hqM
      omega
    have hnot : q ∉ ({3,5,7,19,31} : Finset ℕ) := fun hh => hexcl q hh hqr
    have hallowed : q ∈ ({223,607,3967,8191} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hroster hnot ⊢
      tauto
    have hqP : q ∣ 223*607*3967*8191 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hallowed
      rcases hallowed with rfl | rfl | rfl | rfl <;> norm_num
    have hb := (Nat.factorization_le_iff_dvd hM0 hn).mpr hMn q
    exact (hb.trans (hsimple q hallowed)).trans
      ((hq.dvd_iff_one_le_factorization (by norm_num)).mp hqP)
  · simp [Nat.factorization_eq_zero_of_not_dvd hqM]
end OMATerminal
namespace OMATerminal
lemma simple_below_kernel (n B : ℕ) (S : Finset ℕ) (hn : n ≠ 0)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hB : ∀ p ∈ S, B ≤ p) (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2)
    (hqlt : q < B) : n.factorization q ≤ 1 := by
  by_contra h
  have hd : q^2 ∣ n := (hq.pow_dvd_iff_le_factorization hn).mpr (by omega)
  have hm := (hS q).mpr ⟨hq, hq2, hd⟩
  have := hB q hm
  omega
lemma successor_escape_of_kernel (n r : ℕ) (S : Finset ℕ)
    (hn : n ≠ 0) (hr : r.Prime) (hm : r % 256 = 1) (hdiv : r+1 ∣ 2*n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hB : ∀ p ∈ S, 25000 ≤ p)
    (hexcl : ∀ q ∈ ({3,5,7,19,31} : Finset ℕ), ¬ q ∣ r+1)
    (hsmall : ∀ q, q.Prime → q ∣ n → q < 5057 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607 ∨ q=3967) :
    ∃ q : ℕ, q.Prime ∧ q ∣ r+1 ∧ q ∣ n ∧ 5057 ≤ q ∧ q ≠ 8191 ∧ q < r := by
  have hs : ∀ q ∈ ({223,607,3967,8191} : Finset ℕ), n.factorization q ≤ 1 := by
    intro q hq
    apply simple_below_kernel n 25000 S hn hS hB q
    all_goals
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> norm_num
  obtain ⟨q,hq,hqr,hqn,hout⟩ := successor_escape n r hn hr hm hdiv hexcl hs
  have hnot : q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ≠ 7 ∧ q ≠ 19 ∧ q ≠ 31 ∧
      q ≠ 223 ∧ q ≠ 607 ∧ q ≠ 3967 ∧ q ≠ 8191 := by simpa using hout
  have hge : 5057 ≤ q := by
    by_contra hlt
    have := hsmall q hq hqn (by omega)
    tauto
  have hdM : q ∣ (r+1)/2 := by
    have h2 : r+1 = 2*((r+1)/2) := by omega
    rw [h2] at hqr
    rcases hq.dvd_mul.mp hqr with hh | hh
    · have := Nat.le_of_dvd (by omega : 0 < 2) hh
      omega
    · exact hh
  have hlt : q < r := by
    have hr2 := hr.two_le
    have := Nat.le_of_dvd (by omega : 0 < (r+1)/2) hdM
    omega
  exact ⟨q,hq,hqr,hqn,hge,hnot.2.2.2.2.2.2.2.2.2,hlt⟩
end OMATerminal
namespace OMALedger
lemma actual_successor_escape (n r : ℕ) (S : Finset ℕ)
    (hn : Erdos1052.IsUnitaryPerfect n) (hr : r.Prime) (hrn : r ∣ n)
    (her : n.factorization r = 1) (hm : r % 256 = 1)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hB : ∀ p ∈ S, 25000 ≤ p)
    (hfixed : ∀ p ∈ ({5,19,223,607,3967} : Finset ℕ), p ∣ n)
    (hsmall : ∀ q, q.Prime → q ∣ n → q < 5057 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607 ∨ q=3967) :
    ∃ q : ℕ, q.Prime ∧ q ∣ r+1 ∧ q ∣ n ∧ 5057 ≤ q ∧ q ≠ 8191 ∧ q < r := by
  have hn0 := hn.2.ne'
  have hrPF : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr,hrn,hn0⟩
  have hdiv : r+1 ∣ 2*n := by
    have hd : (1+r^n.factorization r) ∣ ∏ p ∈ n.primeFactors, (1+p^n.factorization p) :=
      Finset.dvd_prod_of_mem _ hrPF
    rw [OMA653Bridge.prod_eq_two_mul hn, her] at hd
    simpa [Nat.add_comm] using hd
  have hexcl : ∀ q ∈ ({3,5,7,19,31} : Finset ℕ), ¬ q ∣ r+1 := by
    intro q hq
    have hsource : ∃ s ∈ ({5,19,223,607,3967} : Finset ℕ),
        s.Prime ∧ s ≠ 2 ∧ s < 25000 ∧ r ≠ s ∧ q ∣ s+1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · refine ⟨5, by simp, by norm_num, by norm_num, by norm_num, ?_, by norm_num⟩
        intro hh; subst r; norm_num at hm
      · refine ⟨19, by simp, by norm_num, by norm_num, by norm_num, ?_, by norm_num⟩
        intro hh; subst r; norm_num at hm
      · refine ⟨223, by simp, by norm_num, by norm_num, by norm_num, ?_, by norm_num⟩
        intro hh; subst r; norm_num at hm
      · refine ⟨607, by simp, by norm_num, by norm_num, by norm_num, ?_, by norm_num⟩
        intro hh; subst r; norm_num at hm
      · refine ⟨3967, by simp, by norm_num, by norm_num, by norm_num, ?_, by norm_num⟩
        intro hh; subst r; norm_num at hm
    obtain ⟨s,hs, hsp,hs2,hslt,hrs,hqs⟩ := hsource
    have hsn := hfixed s hs
    have hsPF : s ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hsp,hsn,hn0⟩
    have hes : n.factorization s = 1 := le_antisymm
      (OMATerminal.simple_below_kernel n 25000 S hn0 hS hB s hsp hs2 hslt)
      ((hsp.dvd_iff_one_le_factorization hn0).mp hsn)
    have hqp : q.Prime := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
    have hq2 : q ≠ 2 := by
      intro hh
      subst q
      norm_num at hq
    have hqlt : q < 25000 := by simp_all; omega
    exact source_unique hn hqp hq2
      (OMATerminal.simple_below_kernel n 25000 S hn0 hS hB q hqp hq2 hqlt)
      hrPF hsPF hrs her hes hqs
  exact OMATerminal.successor_escape_of_kernel n r S hn0 hr hm hdiv hS hB hexcl hsmall
end OMALedger

namespace OMARoot
lemma prime_root_mod256 (a e p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (he : 128 ∣ e) (hd : p ∣ a^e+1) : p % 256 = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, rfl⟩ := he
  have hz : (a : ZMod p)^(128*k)+1=0 := by
    have hh := (ZMod.natCast_eq_zero_iff (a^(128*k)+1) p).mpr hd
    simpa using hh
  let y : ZMod p := (a : ZMod p)^k
  have hy : y^128 = -1 := by
    dsimp [y]
    rw [← pow_mul, Nat.mul_comm k 128]
    exact eq_neg_of_add_eq_zero_left hz
  have hneg : (-1 : ZMod p) ≠ 1 := by
    simpa [neg_one_eq_one_iff, ringChar.eq (ZMod p) p] using hp2
  have hnot : ¬ y^(2^7) = 1 := by
    change y^128 ≠ 1
    rw [hy]
    exact hneg
  have hfin : y^(2^(7+1)) = 1 := by
    change y^(128*2) = 1
    rw [pow_mul, hy]
    norm_num
  have hord : orderOf y = 256 := orderOf_eq_prime_pow hnot hfin
  have hunit : IsUnit y :=
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨256, by omega, hfin⟩).isUnit
  obtain ⟨u, hu⟩ := hunit
  have hcard : orderOf y ∣ p-1 := by
    have hh : orderOf u ∣ Fintype.card (ZMod p)ˣ := orderOf_dvd_card
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp] at hh
    rw [← hu, orderOf_units]
    exact hh
  rw [hord] at hcard
  have hp1 := hp.one_lt
  obtain ⟨t, ht⟩ := hcard
  omega
lemma exists_actual_root (e : ℕ) (he0 : 0 < e) (he : 128 ∣ e) :
    ∃ p : ℕ, p.Prime ∧ p ∣ 65537^e+1 ∧ p % 256 = 1 := by
  let M := (65537^e+1)/2
  have hmod : (65537^e+1)%4 = 2 := by
    norm_num [Nat.add_mod, Nat.pow_mod]
  have hpow : 65537 ≤ 65537^e := by
    simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 65537) he0
  have hM1 : M ≠ 1 := by dsimp [M]; omega
  have hMN : M ∣ 65537^e+1 := ⟨2, by dsimp [M]; omega⟩
  have hp := Nat.minFac_prime hM1
  have hd := Nat.minFac_dvd M
  have hp2 : M.minFac ≠ 2 := by
    intro hh
    rw [hh] at hd
    obtain ⟨k, hk⟩ := hd
    dsimp [M] at hk
    omega
  exact ⟨M.minFac, hp, hd.trans hMN,
    prime_root_mod256 65537 e M.minFac hp hp2 he (hd.trans hMN)⟩
end OMARoot
namespace OMARoot
lemma actual_root_dichotomy (n : ℕ) (S : Finset ℕ)
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hB : ∀ p ∈ S, 25000 ≤ p) (h65537 : 65537 ∈ S)
    (he : 128 ∣ n.factorization 65537)
    (hfixed : ∀ p ∈ ({5,19,223,607,3967} : Finset ℕ), p ∣ n)
    (hsmall : ∀ q, q.Prime → q ∣ n → q < 5057 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607 ∨ q=3967) :
    ∃ r : ℕ, r.Prime ∧ r ∣ 65537^(n.factorization 65537)+1 ∧ r ∣ n ∧
      r ≠ 65537 ∧ r % 256 = 1 ∧ (r ∈ S ∨
        ∃ q : ℕ, q.Prime ∧ q ∣ r+1 ∧ q ∣ n ∧ 5057 ≤ q ∧ q ≠ 8191 ∧ q < r) := by
  have hn0 := hn.2.ne'
  obtain ⟨hp,hp2,hsq⟩ := (hS 65537).mp h65537
  have hep := (hp.pow_dvd_iff_le_factorization hn0).mp hsq
  obtain ⟨r,hr,hrpow,hrmod⟩ := exists_actual_root (n.factorization 65537) (by omega) he
  have hr2 : r ≠ 2 := by intro hh; subst r; norm_num at hrmod
  have hbase : 65537 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hp,(dvd_pow_self 65537 (by omega : 2 ≠ 0)).trans hsq,hn0⟩
  have hfactor : 65537^(n.factorization 65537)+1 ∣ 2*n := by
    have hd : (1+65537^(n.factorization 65537)) ∣
        ∏ p ∈ n.primeFactors, (1+p^n.factorization p) := Finset.dvd_prod_of_mem _ hbase
    rw [OMA653Bridge.prod_eq_two_mul hn] at hd
    simpa [Nat.add_comm] using hd
  have hrn : r ∣ n := by
    rcases hr.dvd_mul.mp (hrpow.trans hfactor) with hh | hh
    · have := Nat.le_of_dvd (by omega : 0 < 2) hh
      have := hr.two_le
      omega
    · exact hh
  have hne : r ≠ 65537 := by
    intro hh
    subst r
    have hd : 65537 ∣ 65537^(n.factorization 65537) :=
      dvd_pow_self 65537 (by omega : n.factorization 65537 ≠ 0)
    have hd1 : 65537 ∣ 1 := (Nat.dvd_add_iff_right hd).mpr hrpow
    norm_num at hd1
  refine ⟨r,hr,hrpow,hrn,hne,hrmod,?_⟩
  by_cases hmem : r ∈ S
  · exact Or.inl hmem
  · right
    have hv : n.factorization r = 1 := by
      have hlo := (hr.dvd_iff_one_le_factorization hn0).mp hrn
      have hhi : n.factorization r ≤ 1 := by
        by_contra hh
        have hd := (hr.pow_dvd_iff_le_factorization hn0).mpr (by omega : 2 ≤ n.factorization r)
        exact hmem ((hS r).mpr ⟨hr,hr2,hd⟩)
      omega
    exact OMALedger.actual_successor_escape n r S hn hr hrn hv hrmod hS hB hfixed hsmall
end OMARoot
#print axioms OMARoot.prime_root_mod256
#print axioms OMARoot.exists_actual_root
#print axioms OMARoot.actual_root_dichotomy
