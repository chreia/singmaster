module

public import Pascal.Products.RankOver

/-!
# Uniformly small helper data

An arbitrarily large power of the helper height can be absorbed into
the common binomial value once the upper index outgrows the corresponding
power of the modulus and the longer window.
-/

@[expose] public section

namespace Singmaster.Products

open Singmaster.Majority

variable {A B : Type*} {n m n' m' r b b' R q e a t H M N L k u J C D : ℕ}

theorem Window.of_far (hr : 0 < r) (hm : 4 ≤ m) (hl : r ≤ m) (hf : m^(2*r) ≤ n) :
    Window n m (m/r) r := by
  refine ⟨hr, hl, Nat.div_mul_le_self _ _, ?_⟩
  apply le_trans _ hf
  rw [pow_mul, sq]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hm) _

theorem Window.power_transfer (w : Window n m b r) (h : Left t n m)
    {x d v : ℕ} (hx : 0 < x) (hd : x^d ≤ n) (hv : v*r ≤ d*(m*(r-1))) :
    x^v ≤ t := by
  apply (Nat.pow_le_pow_iff_left w.pos.ne').mp
  rw [← pow_mul]
  apply (Nat.pow_le_pow_right hx hv).trans
  rw [pow_mul]
  exact (Nat.pow_le_pow_left (hd.trans (Nat.le_add_right n _)) _).trans (w.slope h)

theorem Window.helperBase_le (w : Window n m b r) (h : Left t n m)
    (hr : 2 ≤ r) (hR : R ≤ 2*m)
    (hf : (R+q^2+1)^(4*e*a) ≤ n) : helperBase R q e ^ a ≤ t := by
  rw [helperBase, ← Nat.pow_mul]
  apply w.power_transfer h (Nat.succ_pos _) hf
  have h₁ : r ≤ 2*(r-1) := by omega
  have h₂ := Nat.mul_le_mul (Nat.mul_le_mul_right a (Nat.mul_le_mul_right e hR)) h₁
  linarith only [h₂]

theorem Window.target_small (w : Window n m b r) (h : Left t n m)
    (ha : 2*a+1 ≤ r) (i : Fin (b+1)) :
    ((targetRow h w.le i).x + 1)^a ≤ t ∧ ((targetRow h w.le i).v + 1)^a ≤ t := by
  obtain ⟨hx,hv⟩ := w.short_bounds h ha i
  exact ⟨(Nat.pow_le_pow_right (Nat.succ_pos _)
    (Nat.le_mul_of_pos_left a (Nat.succ_pos _))).trans hx, hv⟩

theorem Center.helper_small (c : Center t M) (hM : 0 < M) (hMR : M ≤ R)
    (hq : 0 < q) (hcop : q.Coprime t) (he : 0 < e) (hf : helperBase R q e ^ a ≤ t) :
    let f := c.lift hM hq hcop
    (f.x+1)^a ≤ t ∧ (f.v+1)^a ≤ t := by
  obtain ⟨hx,hv⟩ := c.helper_bounds hM hMR hq hcop he
  have hpow {p x : ℕ} (hp : 0 < p) (hh : (x+1)^p ≤ helperBase R q e) :
      (x+1)^a ≤ t := by
    have hu : x+1 ≤ helperBase R q e := by
      apply le_trans _ hh
      exact le_trans (le_of_eq (pow_one _).symm) (Nat.pow_le_pow_right (Nat.succ_pos _) hp)
    exact (Nat.pow_le_pow_left hu a).trans hf
  exact ⟨hpow hM hx, hpow he hv⟩

theorem Center.grid_small (c : A → Center t M) (f : B → Center t N)
    (hc : ∀ i, ((c i).x+1)^a ≤ H ∧ ((c i).v+1)^a ≤ H)
    (hf : ∀ i, ((f i).x+1)^a ≤ H ∧ ((f i).v+1)^a ≤ H)
    (i : A × B) (j : Fin 4) :
    (((grid ℤ c f).point i j).natAbs+1)^a ≤ H := by
  rw [grid_intCast, Int.natAbs_natCast]
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hj with rfl | rfl | rfl | rfl
  · exact (hc i.1).1
  · exact (hf i.2).1
  · exact (hc i.1).2
  · exact (hf i.2).2

theorem target_centers_small (h : Left t n m) (h' : Left t n' m')
    (w : Window n m b r) (w' : Window n' m' b' r)
    (ha : 2*a+1 ≤ r) (i : Fin (b+1) × Fin (b'+1)) (j : Fin 4) :
    (((targetGrid h h' w.le w'.le ℤ).point i j).natAbs+1)^a ≤ t :=
  Center.grid_small _ _ (w.target_small h ha) (w'.target_small h' ha) i j

theorem helper_centers_small (h : Left t n m) (h' : Left t n' m')
    (hb : b ≤ m) (hb' : b' ≤ m') (hq : 0 < q) (hcop : q.Coprime t)
    (he : 0 < e) (hf : helperBase (max (m+b) (m'+b')) q e ^ a ≤ t)
    (i : Fin (b+1) × Fin (b'+1)) (j : Fin 4) :
    (((helperGrid h h' hb hb' ℤ hq hcop).point i j).natAbs+1)^a ≤ t :=
  Center.grid_small _ _
    (fun i => (targetRow h hb i).helper_small (by have := h.1.1; omega)
      (le_max_left _ _) hq hcop he hf)
    (fun i => (targetRow h' hb' i).helper_small (by have := h'.1.1; omega)
      (le_max_right _ _) hq hcop he hf) i j

theorem power_absorb {x d : ℕ} (hx : x ≤ H^d) (hf : H^a ≤ t) : x^a ≤ t^d := by
  apply (Nat.pow_le_pow_left hx _).trans
  rw [pow_right_comm]
  exact Nat.pow_le_pow_left hf _

theorem Grid.HelperEstimates.absorb [Fintype A] [Fintype B]
    [Fintype (Probe M N e L u C D)] {g : Grid A B ℤ}
    (h : g.HelperEstimates M N e L k u J C D H) (hf : H^a ≤ t) :
    let F := fun i : (A × B) × Jet J => g.firstEntry M N e L u C D i
    let G := fun i : (A × B) × Jet J => g.secondEntry M N e L k u C D i
    g.interpolationMax J ^ a ≤ t^(3*(J+1)) ∧
    entryMax F ^ a ≤ t^(D*(L*u)) ∧ entryMax G ^ a ≤ t^((D+C+2)*(L*u)) := by
  obtain ⟨h₀,h₁,h₂⟩ := h.matrix_bounds g
  exact ⟨power_absorb h₀ hf, power_absorb h₁ hf, power_absorb h₂ hf⟩

end Singmaster.Products
