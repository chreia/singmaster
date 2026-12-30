module

public import Pascal.Decoder.OrdinaryJets

/-!
# Evaluation in the product of the ordinary and Witt jets

The translated diagonal generators are differences of a p-th power
of a good-block base increment and an ordinary increment.
-/

@[expose] public section

namespace Singmaster.Decoder

open Contact Graph MvPolynomial
open Products (shift)

variable {K ι : Type} [Field K] [DecidableEq ι]
variable {p J : ℕ} [Fact p.Prime] [CharP K p] {j : ι} {bad : Finset ι}

/-- The ordinary center records the Frobenius powers of the four bases. -/
def Matches (a : Fin 4 → W p K) (z : Fin 4 → K) : Prop :=
  ∀ i, (a i).lo ^ p = z i

abbrev ProductJet (K : Type) [Field K] (p J : ℕ) (bad : Finset ι) :=
  OrdinaryJet (WittJets K p J bad) J

/-- First translate the ordinary variables, then evaluate all coefficients
in the Witt jets, and finally truncate the ordinary variables. -/
noncomputable def probe (a : Fin 4 → W p K) (z : Fin 4 → K) (J : ℕ) (bad : Finset ι) :
    Mix ι K →+* ProductJet K p J bad :=
  (oCut _ J).comp ((map (wProbe a J bad)).comp (shift (C ∘ z)))

noncomputable def constProbe (K : Type) [Field K] (p J : ℕ) (bad : Finset ι) :
    Pool ι K →+* ProductJet K p J bad :=
  ((oCut _ J).comp C).comp (cut K p J bad)

variable {a : Fin 4 → W p K} {z : Fin 4 → K}

theorem probe_C (a : Fin 4 → W p K) (z : Fin 4 → K) (J : ℕ) (bad : Finset ι)
    (u : Pool ι K) :
    probe a z J bad (C u) = constProbe K p J bad (poolShift a bad u) := by
  rw [probe, RingHom.comp_apply, RingHom.comp_apply, Products.shift_C, map_C]
  rfl

theorem probe_X (a : Fin 4 → W p K) (z : Fin 4 → K) (J : ℕ) (bad : Finset ι)
    (i : Fin 4) :
    probe a z J bad (X i) = oCut _ J (X i) + constProbe K p J bad (C (z i)) := by
  rw [probe, RingHom.comp_apply, RingHom.comp_apply, Products.shift_X, map_add, map_X, map_C,
    map_add, Function.comp_apply, wProbe, RingHom.comp_apply, poolShift_C]
  rfl

theorem probe_wIn (a : Fin 4 → W p K) (z : Fin 4 → K) (J : ℕ) (hj : j ∉ bad)
    (f : Jet K) :
    probe a z J bad (wIn j f) = constProbe K p J bad (place j (wShift a f)) := by
  rw [wIn, RingHom.comp_apply, probe_C, poolShift_place a hj]

theorem probe_diag (h : Matches a z) (J : ℕ) (hj : j ∉ bad) (i : Fin 4) :
    probe a z J bad (wIn j (X (baseSlot i)) ^ p - X i) =
      constProbe K p J bad (X (j,baseSlot i) ^ p) - oCut _ J (X i) := by
  rw [map_sub, map_pow, probe_wIn a z J hj, wShift_base, map_add, place_C, place_X, probe_X,
    ← map_pow, add_pow_char, ← map_pow, h, map_add, add_comm (oCut _ J (X i)),
    add_sub_add_left_eq_sub]

theorem probe_at (h : Matches a z) (J m n L : ℕ) (hj : j ∉ bad) :
    (frame K p m n L j).At J a (probe a z J bad) := by
  constructor
  · let φ : WittJets K p J bad →+* ProductJet K p J bad := (oCut _ J).comp C
    have hw := map_nil φ (cut_nil K p J (Fact.out : p.Prime).pos hj)
    rw [Ideal.map_map] at hw
    have ho := oCut_nil (WittJets K p J bad) J
    change ∀ g ∈ diagonalIdeal K p j ^ (2 * J + 1), probe a z J bad g = 0
    unfold diagonalIdeal
    apply span_nil hw ho
    rintro _ ⟨i, rfl⟩
    rw [probe_diag h J hj]
    apply Ideal.sub_mem
    · apply (le_sup_left : Ideal.map (φ.comp (cut K p J bad))
        (orderIdeal K (localWeight p j) p) ≤ _)
      apply Ideal.mem_map_of_mem
      have hx : (X (j, baseSlot i) : Pool ι K) ∈ orderIdeal K (localWeight p j) 1 := by
        simpa [localWeight] using orderIdeal.mem_X K (localWeight p j) (j, baseSlot i)
      simpa only [Nat.mul_one] using
        orderIdeal.power (localWeight p j) 1 p (Ideal.pow_mem_pow hx p)
    · apply (le_sup_right : Ideal.map (oCut (WittJets K p J bad) J)
        (orderIdeal _ (fun _ : Fin 4 => 1) 1) ≤ _)
      exact Ideal.mem_map_of_mem _ (orderIdeal.mem_X _ _ _)
  · intro f hf
    change probe a z J bad (wIn j f) = 0
    rw [probe_wIn a z J hj, constProbe, RingHom.comp_apply, cut_place hj hf, map_zero]

theorem probe_eq {f g : Mix ι K} :
    probe a z J bad f = probe a z J bad g ↔ ∀ i : Products.Jet J,
      wProbe a J bad ((shift (C ∘ z) f).coeff i.1) =
        wProbe a J bad ((shift (C ∘ z) g).coeff i.1) := by
  simp only [probe, RingHom.comp_apply, oCut_eq, coeff_map]

end Singmaster.Decoder
