module

public import Pascal.Products.Main
public import Pascal.Products.Primes

/-!
# The ordinary matrices at all selected simulation primes

For the prescribed height H the number of rows is at most 2^H. Prime
powers are taken after the targets and the ordinary parameters have
been fixed.
-/

@[expose] public section

namespace Singmaster.Products

variable {H t n m n' m' M N L k u J C D e r a v R A p s : ℕ}

theorem probe_card_polynomial (hM : 0 < M) (hN : 0 < N) (he : 0 < e)
    (hH : 3 ≤ H) (h₀ : M ≤ 2*H) (h₁ : N ≤ 2*H)
    (h₂ : e ≤ H) (h₃ : D+C+2 ≤ H) (hu : L*u ≤ 2*H) :
    Nat.card (Probe M N e L u C D) ≤ H^19 := by
  have h₂H : 2*H ≤ H^2 := by
    rw [sq]
    exact Nat.mul_le_mul_right H (by omega)
  have hW : (D+C+2)*(L*u)+1 ≤ H^3 := by
    have hv := Nat.mul_le_mul h₃ hu
    have hx : 1 ≤ H^2 := Nat.one_le_pow _ _ (by omega)
    have hy := Nat.mul_le_mul_right (H^2) hH
    linarith only [hv, hx, hy]
  have hm := Nat.mul_le_mul (h₀.trans h₂H) (h₁.trans h₂H)
  apply (probe_card_upper hM hN he).trans
  apply (Nat.mul_le_mul (by omega : 2 ≤ H) (Nat.mul_le_mul
    (Nat.mul_le_mul hm (Nat.pow_le_pow_left h₂ 2)) (Nat.pow_le_pow_left hW 4))).trans
  exact le_of_eq (by ring)

theorem probe_card_pow (h : Left t n m) (h' : Left t n' m')
    (he : 0 < e) (hH : 3 ≤ H) (hl : bits t ≤ H)
    (ht : expThreshold 84 ≤ H) (h₂ : e ≤ H) (h₃ : D+C+2 ≤ H)
    (hu : L*u ≤ 2*H) (r : ℕ) :
    Nat.card (Probe (m+m/r) (m'+m'/r) e L u C D) ≤ 2^H := by
  have hm : m ≤ H := h.index_le_log2.trans ((Nat.le_succ _).trans hl)
  have hm' : m' ≤ H := h'.index_le_log2.trans ((Nat.le_succ _).trans hl)
  apply (probe_card_polynomial (Nat.add_pos_left h.1.1 _) (Nat.add_pos_left h'.1.1 _)
    he hH (by have := Nat.div_le_self m r; omega)
    (by have := Nat.div_le_self m' r; omega) h₂ h₃ hu).trans
  exact (Nat.pow_le_pow_left (Nat.le_succ H) 19).trans
    ((Nat.pow_le_pow_right (Nat.succ_pos _) (by decide : 19 ≤ 84)).trans
      (pow_succ_le_two_pow ht))

/-- Every prime in the finite family supplies one admissible helper grid. -/
theorem OrdinarySystem.simulations {h : Left t n m} {h' : Left t n' m'}
    (data : OrdinarySystem h h' r ((A*7)*s) v e L k u J C D a R)
    (hs : 0 < s) (he : 0 < e) (hH : 3 ≤ H) (hl : bits t ≤ H)
    (hA : H ≤ bits t ^ A) (ht : expThreshold 84 ≤ H)
    (h₂ : e ≤ H) (h₃ : D+C+2 ≤ H) (hu : L*u ≤ 2*H) :
    let M := m+m/r
    let N := m'+m'/r
    let g := targetGrid h h' (Nat.div_le_self m r) (Nat.div_le_self m' r) ℤ
    Nat.card (Probe M N e L u C D) ≤ 2^H ∧ H^3 ≤ (simulationPrimes H t).card ∧
      ∀ p ∈ simulationPrimes H t, p.Prime ∧ H^6 ≤ p ∧ p ≤ H^7 ∧
        ∃ (hp : 0 < p^s) (hc : (p^s).Coprime t),
          OrdinaryHelper g
            (helperGrid h h' (Nat.div_le_self m r) (Nat.div_le_self m' r) ℤ hp hc)
            M N e L k u J C D v t (p^s) := by
  have hval : 0 < t := h.1.2.2 ▸ Nat.choose_pos h.1.2.1.le
  have hH' : 2 ≤ H := by omega
  refine ⟨probe_card_pow h h' he hH hl ht h₂ h₃ hu r,
    simulationPrimes_lower hH' ht hval hl, ?_⟩
  intro p hp
  obtain ⟨hprime,hlo,hhi,_⟩ := mem_simulationPrimes hH' hp
  obtain ⟨hql,hqu,hc⟩ := simulation_modulus hH' hl hA hs hp
  exact ⟨hprime,hlo,hhi,Nat.pow_pos hprime.pos,hc,data.2.2.2 _ hql hqu hc⟩

end Singmaster.Products
