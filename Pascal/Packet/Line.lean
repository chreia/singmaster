module

public import Pascal.Packet.Residue
public import Pascal.Packet.Sections
public import Pascal.Packet.Reduction

/-!
# Elementary packet lines

Starting from any vector in a packet at an elementary translate,
construct an ordinary low-degree polynomial curve through it. The
degree and aperture bounds hold for every order of Taylor coefficient.
-/

@[expose] public section

namespace Singmaster.Packet

open Singmaster.Graph Polynomial
open Singmaster.Products (translate)

variable {p A D N : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
/-- Multiplying a curve by a common polynomial mixes only lower Taylor orders. -/
theorem sample_factor {K : Type*} [CommRing K] (S : Submodule K (Ambient p N → K))
    (F : K[X]) (v : Ambient p N → K[X]) (n : ℕ)
    (h : ∀ k ≤ n, sample k v ∈ S) :
    (fun j => (F * v j).coeff n) ∈ S := by
  have he : (fun j => (F * v j).coeff n) =
      ∑ k ∈ Finset.antidiagonal n, F.coeff k.1 • sample k.2 v := by
    funext j
    simp only [coeff_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sample]
  rw [he]
  apply S.sum_mem
  intro k hk
  exact S.smul_mem _ (h k.2 ((Finset.mem_antidiagonal.mp hk) ▸ Nat.le_add_left _ _))

theorem packet_line (g : Upper p (ZMod p)) (i : Bool) (t : W p (ZMod p))
    {v : Ambient p (D*p) → ZMod p} (hv : v ∈ packet (D*p) A (g * Upper.axis i t)) :
    ∃ w : Ambient p (D*p) → Polynomial (ZMod p),
      (∀ j, (w j).natDegree ≤ D) ∧
      (∀ j, (w j).eval t.lo = v j) ∧
      ∀ (x : W p (ZMod p)) (d : ℕ),
        (fun j => (translate x.lo (w j)).coeff d) ∈ packet (D*p) (A+(d+1)*p) (g * Upper.axis i x) := by
  rw [axis_packet _ _ g i (a := t) (b := W.teich p t.lo) rfl] at hv
  obtain ⟨u,rfl⟩ := mem_packet.mp hv
  have hu : embed u ∈ packet (D*p) A 1 := by
    rw [packet_one]
    exact ⟨u,rfl⟩
  let F := curve g i (embed u)
  choose w hd he ht using fun j => top_lift (F j) t.lo (curve_degree g i (embed u) j)
  refine ⟨w, hd, ?_, ?_⟩
  · intro j
    exact (he j).trans (congrFun (curve_eval g i (embed u) t.lo) j)
  · intro x d
    let n := d*p+(p-1)
    have hz : (fun j => (translate x.lo (w j)).coeff d) =
        (fun j => (translate x.lo ((X-C t.lo)^(p-1)) * translate x.lo (F j)).coeff n) := by
      funext j
      rw [ht j, map_mul]
    rw [hz]
    apply sample_factor _ _ (translate x.lo ∘ F)
    intro k hk
    have hk' : A+k ≤ A+(d+1)*p := by
      rw [Nat.succ_mul]
      dsimp [n] at hk
      omega
    exact packet_mono _ hk' (curve_sample g i hu x k)

/-- Integer mask version using the same coordinate convention as the transport. -/
theorem mask_line (g : Transport.Mask) (i : Bool) (t : ℤ)
    {v : Ambient p (D*p) → ZMod p}
    (hv : v ∈ packet (D*p) A (reduceMask p (ZMod p) (g * Transport.Mask.axis i t))) :
    ∃ w : Ambient p (D*p) → Polynomial (ZMod p),
      (∀ j, (w j).natDegree ≤ D) ∧
      (∀ j, (w j).eval (t : ZMod p) = v j) ∧
      ∀ (x : ℤ) (d : ℕ),
        (fun j => (translate (x : ZMod p) (w j)).coeff d) ∈
          packet (D*p) (A+(d+1)*p) (reduceMask p (ZMod p) (g * Transport.Mask.axis i x)) := by
  rw [map_mul, reduce_axis] at hv
  obtain ⟨w,hd,he,ht⟩ := packet_line _ _ _ hv
  refine ⟨w,hd,by simpa only [cast_lo] using he,?_⟩
  intro x d
  simpa only [cast_lo, map_mul, reduce_axis] using ht x d

end Singmaster.Packet

