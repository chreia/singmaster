module

public import Pascal.Packet.Curve

/-!
# The top residue class of a univariate polynomial

Over the prime field, extracting exponents congruent to p−1 commutes
with translation. Multiplication by the (p−1)-st power at a chosen
node then preserves the value there.
-/

@[expose] public section

namespace Singmaster.Packet

open Polynomial
open Singmaster.Products (translate translate_apply translate_X_sub_C)

variable {p : ℕ} [Fact p.Prime]

def TopClass (F G : (ZMod p)[X]) : Prop :=
  ∀ (x : ZMod p) (n : ℕ), (translate x G).coeff n =
    (translate x F).coeff (n*p+(p-1))

private theorem prime_power (x : ZMod p) : x^p = x := by
  change frobenius (ZMod p) p x = x
  have h := map_natCast (frobenius (ZMod p) p) x.val
  simpa using h

private theorem top_step {F G : (ZMod p)[X]} (h : TopClass F G) :
    TopClass (X^p * F) (X * G) := by
  intro x n
  have ht : translate x X = X + C x := by rw [translate_apply, X_comp]
  have hp := (Fact.out : p.Prime).pos
  rw [map_mul, map_mul, map_pow, ht, add_pow_char, ← map_pow, prime_power,
    add_mul, add_mul, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, h]
  congr 1
  cases n with
  | zero =>
    rw [coeff_X_mul_zero, zero_mul, zero_add, coeff_X_pow_mul', ite_eq_right (by omega)]
  | succ n =>
    rw [coeff_X_mul, Nat.succ_mul, Nat.add_right_comm, coeff_X_pow_mul, h]

private theorem top_small (k : ℕ) (hk : k < p) (a : ZMod p) :
    ∃ G, TopClass (C a * X^k) G := by
  refine ⟨if k = p-1 then C a else 0, ?_⟩
  intro x n
  have ht : translate x X = X + C x := by rw [translate_apply, X_comp]
  have hc : translate x (C a) = C a := by rw [translate_apply, C_comp]
  have hd : ((X+C x)^k).natDegree = k := by rw [natDegree_pow, natDegree_X_add_C, Nat.mul_one]
  rw [map_mul, hc, map_pow, ht, coeff_C_mul]
  by_cases he : k = p-1
  · rw [ite_eq_left he, hc, coeff_C]
    cases n with
    | zero =>
      have h := ((monic_X_add_C x).pow k).coeff_natDegree
      rw [hd] at h
      simp [← he, h]
    | succ n =>
      rw [coeff_eq_zero_of_natDegree_lt (by rw [hd, Nat.succ_mul]; omega)]
      simp
  · rw [ite_eq_right he, map_zero, coeff_zero, coeff_eq_zero_of_natDegree_lt (by rw [hd]; omega),
      mul_zero]

theorem top_exists (F : (ZMod p)[X]) : ∃ G, TopClass F G := by
  induction F using Polynomial.induction_on' with
  | add F H hf hh =>
    obtain ⟨G,hg⟩ := hf
    obtain ⟨J,hj⟩ := hh
    refine ⟨G+J, fun x n => ?_⟩
    rw [map_add (translate x), map_add (translate x), coeff_add, coeff_add, hg, hj]
  | monomial k a =>
    rw [← C_mul_X_pow_eq_monomial]
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases hk : k < p
      · exact top_small k hk a
      · have hp := (Fact.out : p.Prime).pos
        obtain ⟨G,hg⟩ := ih (k-p) (by omega)
        refine ⟨X*G, ?_⟩
        have h := top_step hg
        rwa [← mul_assoc, mul_comm (X^p), mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega)] at h

theorem TopClass.degree {F G : (ZMod p)[X]} (h : TopClass F G) {D : ℕ}
    (hd : F.natDegree ≤ p-1+D*p) : G.natDegree ≤ D := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  have he := h 0 n
  simp [translate_apply] at he
  rw [he]
  apply coeff_eq_zero_of_natDegree_lt
  have ht := Nat.mul_lt_mul_of_pos_right hn (Fact.out : p.Prime).pos
  omega

theorem TopClass.value {F G : (ZMod p)[X]} {t : ZMod p}
    (h : TopClass ((X-C t)^(p-1)*F) G) : G.eval t = F.eval t := by
  have he := h t 0
  rw [map_mul, map_pow, translate_X_sub_C, zero_mul, coeff_X_pow_mul] at he
  simpa [coeff_zero_eq_eval_zero, translate_apply] using he

theorem top_lift (F : (ZMod p)[X]) (t : ZMod p) {D : ℕ} (hd : F.natDegree ≤ D*p) :
    ∃ G, G.natDegree ≤ D ∧ G.eval t = F.eval t ∧ TopClass ((X-C t)^(p-1)*F) G := by
  obtain ⟨G,hg⟩ := top_exists ((X-C t)^(p-1)*F)
  refine ⟨G,hg.degree ?_,hg.value,hg⟩
  apply natDegree_mul_le.trans
  rw [natDegree_pow, natDegree_X_sub_C, Nat.mul_one]
  exact Nat.add_le_add_left hd _

end Singmaster.Packet

