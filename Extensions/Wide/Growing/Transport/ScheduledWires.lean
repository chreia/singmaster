module

public import Pascal.Transport.ScheduledWires
public import Wide.Growing.Transport.ScheduledBank

/-!
# Integral bounds for the varying target and helper wires
-/

@[expose] public section

noncomputable section

namespace Singmaster.Products.Plan.BankReady

open Prices Transport Packet

variable {σ : Plan} {t j g : ℕ} {m m' : ℕ}
  (z : σ.BankReady t j g) (s : σ.Family t m m')

include s

theorem main_rowsWide (l : Label σ m m') (y : z.Wire) :
    ∑ x, (z.mainNumWide s l y x).natAbs ≤ z.mainBound := by
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (bits t^3)
  let _ : Fact p.Prime := ⟨hpr⟩
  have hn := z.nodes_le.trans hp
  have h₁ := z.grid.pass.target_rowsWide z.grid.common.route (Fin σ.blocks) z.grid.common_dvd
    (z.grid.prefix_estimate hn) (fun _ => z.grid.target_estimate hn)
    (z.padded_denominatorWide s hp) (z.target_capWide s) l y
  rw [channel_count, Nat.mul_comm _ σ.channels] at h₁
  exact h₁

theorem aux_rowsWide (ℓ : Sample t) (l : Label σ m m') (y : z.Wire) :
    ∑ x, (z.auxNumWide s ℓ l y x).natAbs ≤ z.auxBound := by
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (bits t^3)
  let _ : Fact p.Prime := ⟨hpr⟩
  have h₁ := z.grid.pass.helper_rowsWide z.grid.common.route (Fin σ.blocks) z.grid.common_dvd
    (z.grid.prefix_estimate (z.nodes_le.trans hp)) (z.at_helper hp ℓ)
    (z.target_capWide s) (z.helper_capWide s ℓ) (s.shift_congruent ℓ) l y
  rw [channel_count, Nat.mul_comm _ σ.channels] at h₁
  exact h₁

theorem main_entryWide (l : Label σ m m') (y x : z.Wire) :
    (z.mainNumWide s l y x).natAbs ≤ z.mainBound :=
  (Finset.single_le_sum (f := fun k => (z.mainNumWide s l y k).natAbs)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)).trans (z.main_rowsWide s l y)

theorem aux_entryWide (ℓ : Sample t) (l : Label σ m m') (y x : z.Wire) :
    (z.auxNumWide s ℓ l y x).natAbs ≤ z.auxBound :=
  (Finset.single_le_sum (f := fun k => (z.auxNumWide s ℓ l y k).natAbs)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)).trans (z.aux_rowsWide s ℓ l y)

theorem congruentWide (ℓ : Sample t) (l : Label σ m m') (y x : z.Wire) :
    z.auxNumWide s ℓ l y x ≡ z.mainNumWide s l y x [ZMOD (ℓ.val : ℤ)] := by
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (bits t^3)
  let _ : Fact p.Prime := ⟨hpr⟩
  exact z.grid.pass.helper_congruentWide z.grid.common.route (Fin σ.blocks)
    (z.target_coprime ℓ) (z.at_helper hp ℓ) (z.target_capWide s) (z.helper_capWide s ℓ)
    (s.shift_congruent ℓ) l y x

end Singmaster.Products.Plan.BankReady
