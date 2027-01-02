module
public import Resonant.Rotary.Action
public import Resonant.Away.Upper

@[expose] public noncomputable section
namespace Corner.Rotary
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open PairAxes (Axes standard)
variable {k j n m : ℕ} {x y z : E (k+1+j)} {a b c : E (k+1)} {e w : E (j+1)}
  {p q : Field (k+1)} {d : Data (k+1)} {D : Set (E (k+1))}
  {r s t h R : ℝ} {v : Normal}
open Rotation (ray dir)
variable {g : E (k+1+j) ≃ₗᵢ[ℝ] E (k+1+j)}
    {U Y : Family (k+1+j)} {u u' : Field (k+1+j)}
    {A : Data n} {f l : Field n} {a₀ b₀ : E n} {F : Set (E (k+1+j))}

def Above (A : Data n) (f : Field n) := ∀ a ∈ A.closed, A.p a < f a

lemma unique (hd : Geometry A) (hf : Solves A h f) (hl : Solves A h l)
    (hp : Above A f) (hp' : Above A l) : Same A f l := by
  intro a ha
  have hw := Nonlinear.sub_classical hf.2.1 hl.2.1
  obtain ⟨z,hz,hm⟩ := hd.compact.exists_isMaxOn ⟨a,ha⟩ (Nonlinear.classical_cont hw).abs
  have ht := Zoom.peak_product hd hz hw (fun _ h => hm h)
  have he : h^3*Lap (f-l) z = (f z-l z) * (f z-A.p z + (l z-A.p z)) := by
    have h₁ := Zoom.solves_closed hd hf hz
    have h₂ := Zoom.solves_closed hd hl hz
    rw [F] at h₁ h₂
    rw [show Lap (f-l) z = Lap f z - Lap l z from (hf.2.1.1 _ hz).laplacian_sub (hl.2.1.1 _ hz)]
    linarith only [h₁,h₂]
  have hq : f z-l z = 0 := by
    by_contra hne
    have hu := mul_pos (sq_pos_of_ne_zero hne)
      (add_pos (sub_pos.mpr (hp _ hz)) (sub_pos.mpr (hp' _ hz)))
    rw [sq,mul_assoc,← he,mul_left_comm] at hu
    exact (mul_nonpos_of_nonneg_of_nonpos (pow_pos hf.1 3).le ht).not_gt hu
  have hle : |f a-l a| ≤ |f z-l z| := hm ha
  rw [hq,abs_zero,abs_nonpos_iff] at hle
  exact sub_eq_zero.mp hle

def Fixed (d : Data (k+1)) (j : ℕ) (r : ℝ) (u : Field (k+1+j)) :=
  ∀ x ∈ (rotated d j r).closed, ∀ y ∈ (rotated d j r).closed,
    quotient (k+1) j x = quotient (k+1) j y → u x = u y

lemma fixed (hd : Geometry d) (hp : HalfSpace d) (ha : Geometry (rotated d j r))
    (hu : Solves (rotated d j r) h u) (he : Above (rotated d j r) u) :
    Fixed d j r u := by
  intro x hx y _ hxy
  obtain ⟨g,hg,hf⟩ := transitive hxy
  have hh : Above (rotated d j r) (u ∘ g) := by
    intro z hz
    have h₀ := he _ (hg.closed hp hz)
    change d.p (quotient (k+1) j (g z)) < u (g z) at h₀
    rw [hg z] at h₀
    exact h₀
  exact (unique ha hu (hg.solves hd hp hu) he hh hx).trans (congrArg u hf)

end Corner.Rotary
